import Lean.Replay
import Lean.Compiler.LCNF.EmitC
import Lean.Meta.Constructions.CasesOn
import Lean.Meta.ProdN
import Consensus.Verifier.TailFold
import Consensus.Verifier.Audit
import ConsensusSim.Runtime

/-! Independent declaration-only acceptance. This program's search path contains
only the frozen organizer build and pinned dependencies. Candidate .olean parts
are read as data: their entries, IR, plugins and initializers are never imported.
The pinned Lean compacted-data reader and kernel remain trusted native code.

Optional code generation reconstructs layouts and recursors from the accepted
kernel declarations. Earlier candidate compiler state and C are never imported. -/
open Lean Meta

private def readParts (file : System.FilePath) : IO (Array (ModuleData × CompactedRegion)) := do
  let mut files := #[file]
  for level in #[OLeanLevel.server, OLeanLevel.private] do
    let path := level.adjustFileName file
    if ← path.pathExists then files := files.push path
  readModuleDataParts files

/-- Names reserved by the pinned compiler's predictable auxiliary generators.
Rejecting them in retained kernel data prevents collisions within fresh codegen. -/
private def reservedCompilerName : Name → Bool
  | .anonymous => false
  | .num parent _ => reservedCompilerName parent
  | .str parent component =>
    #["_unsafe_rec", "_redArg", "_boxed", "_at_"].contains component ||
    #["_closed_", "_lam_", "_elam_", "_boxed_const_"].any (fun (stem : String) => component.startsWith stem) ||
    reservedCompilerName parent

/-- Reject name-based reuse of trusted compiler auxiliaries not present in the kernel map. -/
private def requireFreshCompilerName (name : Name) : CoreM Unit := do
  let env ← getEnv
  if env.contains name || (IR.findEnvDecl env name).isSome ||
      (← Compiler.LCNF.getBaseDecl? name).isSome ||
      (← Compiler.LCNF.getMonoDecl? name).isSome ||
      (← Compiler.LCNF.getImpureSignature? name).isSome ||
      (Compiler.getImplementedBy? env name).isSome ||
      (← Compiler.CSimp.replaceConstant? env (mkConst name)).isSome then
    throwError "compiler name collision: {name}"

private def checkCasesOn (indName : Name) : MetaM Unit := do
  let expected ← ofExceptKernelException (mkCasesOnImp (← getEnv).toKernelEnv indName)
  let .defnDecl expected := expected | throwError "expected casesOn definition"
  let actual ← getConstInfoDefn expected.name
  unless actual.levelParams == expected.levelParams &&
      actual.type == expected.type && actual.value == expected.value do
    throwError "noncanonical casesOn: {expected.name}"
  unless isCasesOnRecursor (← getEnv) expected.name do
    modifyEnv fun env => markAuxRecursor env expected.name

private def buildRecursor (name : Name) : MetaM Name := do
  let r ← getConstInfoRec name
  unless r.numMotives == 1 do throwError "unsupported multiple-motive recursor: {name}"
  let indName := r.getMajorInduct
  checkCasesOn indName
  let us := r.levelParams.map Level.param
  let value ← forallBoundedTelescope r.type (some (r.getMajorIdx + 1)) fun xs _ => do
    let common := xs.extract 0 r.getFirstIndexIdx
    let mut alts := #[]
    for rule in r.rules do
      alts := alts.push (rule.rhs.beta common)
    let args := xs.extract 0 r.numParams ++
      #[xs[r.numParams]!] ++
      xs.extract r.getFirstIndexIdx (r.getMajorIdx + 1) ++ alts
    mkLambdaFVars xs (mkAppN (mkConst (mkCasesOnName indName) us) args)
  let implName := Compiler.mkUnsafeRecName name
  requireFreshCompilerName implName
  addDecl (.defnDecl {
    name := implName
    levelParams := r.levelParams
    type := r.type
    value
    hints := .opaque
    safety := .unsafe
  })
  return implName


/-- The only installed candidate ABI export is constructed by the organizer. -/
private def addSession : MetaM Name := do
  let name := `ConsensusSim.Adapter.sessionNew
  requireFreshCompilerName name
  let (type, value) := Consensus.Verifier.expectedBinding
  addDecl (.defnDecl {
    name := name
    levelParams := []
    type := type
    value := value
    hints := .regular 0
    safety := .safe
  })
  match exportAttr.setParam (← getEnv) name `sim_session_new with
  | .ok env => setEnv env
  | .error err => throwError err
  logInfo "audited adapter binding sim_session_new (organizer-constructed)"
  return name

/-- Conservative kernel-body closure, stopping at independently trusted compiled code. -/
def Consensus.Verifier.compileReplayedClosure (root : Name) : CoreM Json := do
  let mut pending := [root]
  let mut seen : NameSet := {}
  let mut defs := #[]
  let mut recs := #[]
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := (← getEnv).find? name | throwError "missing dependency {name}"
    if (← Compiler.LCNF.getImpureSignature? name).isSome then continue
    if let some replacement ← Compiler.CSimp.replaceConstant? (← getEnv)
        (mkConst name (ci.levelParams.map Level.param)) then
      pending := replacement.getUsedConstants.toList ++ pending
      continue
    match ci with
    | .defnInfo d =>
      if ← MetaM.run' <| isProp d.type <||> isTypeFormerType d.type then continue
      if isCasesOnLike (← getEnv) name then continue
      if d.safety != .safe then throwError "unchecked dependency {name}"
      defs := defs.push name
      pending := d.value.getUsedConstants.toList ++ pending
    | .recInfo r =>
      recs := recs.push name
      for rule in r.rules do
        pending := rule.rhs.getUsedConstants.toList ++ pending
    | .axiomInfo _ | .opaqueInfo _ =>
      unless ← MetaM.run' <| isProp ci.type <||> isTypeFormerType ci.type do
        throwError "unchecked executable dependency {name}"
    | _ => pure ()
  let impls ← MetaM.run' <| recs.mapM buildRecursor
  Compiler.compile impls
  Compiler.compile defs
  return Json.mkObj [("definitions", toJson defs.size),
    ("recursors", toJson (recs.map Name.toString)), ("references", toJson seen.size)]

/-- Organizer policy: retain sharing across candidate function boundaries. Automatic
instance specialization can move a memoized constructor into each callback. Apply
this conservative policy to every accepted definition, independently of candidate
attributes. It changes optimization only; imported declarations and reconstructed
recursors retain the pinned compiler policy. -/
def Consensus.Verifier.preserveCandidateSharing
    (constants : Std.HashMap Name ConstantInfo) : CoreM Nat := do
  let mut count := 0
  for (name, ci) in constants do
    if let .defnInfo d := ci then
      unless d.safety == .safe do throwError "unchecked compiler-policy target {name}"
      Compiler.nospecializeAttr.setTag name
      count := count + 1
  return count

/-- Narrow proof-only witness catalog: raw pre-replay trusted declarations only. -/
private def closedMonomorphic (e : Expr) : Bool :=
  !e.hasFVar && !e.hasMVar && !e.hasLooseBVars && !e.hasLevelParam

private def trustedWitnesses (trusted : Environment) : Std.HashMap Expr Name :=
  trusted.checked.get.constants.fold (init := {}) fun catalog name ci =>
    match ci with
    | .defnInfo d =>
      if d.safety == .safe && d.levelParams.isEmpty &&
          closedMonomorphic d.type && closedMonomorphic d.value then
        match catalog[d.type]? with
        | none => catalog.insert d.type name
        | some previous => if Name.lt name previous then catalog.insert d.type name else catalog
      else catalog
    | _ => catalog

/-- An optional shape-driven optimization of checked list recursion. Inspect raw
replayed theorem types only: no candidate equation/CSimp extension is consulted.
Ineligible shapes are skipped. Failure after insertion aborts the accepting run,
so no partially checked helper or replacement can survive a caught exception. -/
private def installSemanticRewrite (trusted : Environment) (constants : Std.HashMap Name ConstantInfo)
    (witnesses : Std.HashMap Expr Name) (thm : TheoremVal) : MetaM (Option Json) := do
  forallTelescope thm.type fun xs conclusion => do
    let some (_, lhs, rhs) := conclusion.eq? | return none
    let .const f us := lhs.getAppFn | return none
    let args := lhs.getAppArgs
    -- Exact ordered, distinct subsequence; literals/reordering/duplication fail.
    unless xs.filter args.contains == args do return none
    let some (.defnInfo d) := constants[f]? | return none
    unless d.safety == .safe && d.levelParams == thm.levelParams &&
        us == d.levelParams.map Level.param do return none
    unless d.value.getUsedConstants.contains ``List.brecOn do return none
    let eligible ← forallTelescope d.type fun params _ => do
      if params.size != args.size then return false
      let mut hasList := false
      for x in params do
        if (← whnf (← inferType x)).isAppOf ``List then hasList := true
      return hasList
    unless eligible do return none
    if (← Compiler.CSimp.replaceConstant? (← getEnv) (mkConst f us)).isSome then return none
    let mut proofArgs := #[]
    let mut selectedWitnesses : Array (Name × Expr) := #[]
    for x in xs do
      if args.contains x then
        proofArgs := proofArgs.push x
      else
        let type ← inferType x
        unless closedMonomorphic type do return none
        if rhs.containsFVar x.fvarId! then return none
        for arg in args do
          if (← inferType arg).containsFVar x.fvarId! then return none
        let some name := witnesses[type]? | return none
        proofArgs := proofArgs.push (mkConst name)
        selectedWitnesses := selectedWitnesses.push (name, type)
    let value ← mkLambdaFVars args rhs
    if value.hasFVar || value.hasMVar || value.hasLooseBVars then return none
    for n in value.getUsedConstants do
      unless trusted.contains n do return none
    unless ← isDefEq (← inferType value) d.type do return none
    -- Candidate declarations in this organizer namespace are rejected before replay.
    let g := `Consensus.Verifier.Semantic ++ f ++ `replacement
    let eqName := `Consensus.Verifier.Semantic ++ f ++ `equality
    for n in #[g, Compiler.mkUnsafeRecName g, eqName, Compiler.mkUnsafeRecName eqName] do requireFreshCompilerName n
    -- Each proof-only assumption is discharged before any helper is inserted.
    for (name, type) in selectedWitnesses do
      checkWithKernel (mkApp (mkLambda `h .default type (mkBVar 0)) (mkConst name))
      discard <| Consensus.Verifier.auditAxioms name
    let mut proof := mkAppN (mkConst thm.name us) proofArgs
    for x in args.reverse do
      proof ← mkFunExt (← mkLambdaFVars #[x] proof)
    if proof.hasFVar || proof.hasMVar || proof.hasLooseBVars then
      throwError "open semantic equality proof: {thm.name}"
    let expected ← mkEq (mkConst f us) (mkConst g us)
    -- AddDecl invokes the kernel for this fresh safe computational body.
    addDecl (.defnDecl {
      name := g
      levelParams := d.levelParams
      type := d.type
      value := value
      hints := .opaque
      safety := .safe})
    checkWithKernel (mkApp (mkLambda `h .default expected (mkBVar 0)) proof)
    addDecl (.thmDecl {name := eqName, levelParams := d.levelParams, type := expected, value := proof})
    discard <| Consensus.Verifier.auditAxioms g
    discard <| Consensus.Verifier.auditAxioms eqName
    Compiler.nospecializeAttr.setTag g
    Compiler.CSimp.add eqName .global
    return some <| Json.mkObj [("source", toJson f.toString), ("lemma", toJson thm.name.toString),
      ("helper", toJson g.toString),
      ("witnesses", toJson (selectedWitnesses.map (fun (name, _) => name.toString)))]

/-- Deterministic, cycle-free replacements: every closed RHS refers exclusively to
pre-replay trusted constants; at most one theorem is selected for each function. -/
def Consensus.Verifier.installSemanticRewrites (trusted : Environment) (constants : Std.HashMap Name ConstantInfo) : MetaM (Array Json) := do
  let witnesses := trustedWitnesses trusted
  let mut results := #[]
  for (_, ci) in constants.toArray.qsort (fun a b => Name.lt a.1 b.1) do
    if let .thmInfo thm := ci then
      if let some result ← installSemanticRewrite trusted constants witnesses thm then results := results.push result
  return results

namespace Consensus.Verifier.TailFold

/-- Small raw-term reducer. No matcher, equation, simplifier or recursion extension is read.
Only checked safe definitions and kernel recursor rules are unfolded. Every result used
as a rewrite is checked again by the kernel; this reducer is proof search, not a new axiom. -/
def head : Nat → Expr → MetaM Expr
| 0, _ => throwError "tail-fold reduction budget"
| fuel + 1, e => do
  let e := e.consumeMData
  let b := e.headBeta
  if b != e then return ← head fuel b
  if let .letE _ _ value body _ := e then
    return ← head fuel (body.instantiate1 value)
  if let .proj ind idx value := e.getAppFn then
    let value' ← head fuel value
    if let .const ctor _ := value'.getAppFn then
      if let some (.ctorInfo ci) := (← getEnv).checked.get.find? ctor then
        if ci.induct == ind && ci.numParams + idx < value'.getAppNumArgs then
          return ← head fuel (mkAppN value'.getAppArgs[ci.numParams + idx]! e.getAppArgs)
    return mkAppN (.proj ind idx value') e.getAppArgs
  let .const name levels := e.getAppFn | return e
  if #[``List.brecOn, ``ite, ``dite, ``cond].contains name then return e
  let some ci := (← getEnv).checked.get.find? name | throwError "missing checked declaration {name}"
  match ci with
  | .defnInfo d =>
    unless d.safety == .safe do throwError "unchecked unfolding {name}"
    return ← head fuel ((d.value.instantiateLevelParams d.levelParams levels).beta e.getAppArgs)
  | .recInfo r =>
    let args := e.getAppArgs
    unless r.getMajorIdx < args.size do return e
    let major ← head fuel args[r.getMajorIdx]!
    let .const ctor _ := major.getAppFn | return e
    let some rule := r.rules.find? (·.ctor == ctor) | return e
    unless levels.length == r.levelParams.length && major.getAppNumArgs >= rule.nfields do return e
    let rhs := rule.rhs.instantiateLevelParams r.levelParams levels
    let applied := mkAppN rhs (args.extract 0 (r.numParams + r.numMotives + r.numMinors) ++
      major.getAppArgs.extract (major.getAppNumArgs - rule.nfields) major.getAppNumArgs ++
      args.extract (r.getMajorIdx + 1) args.size)
    return ← head fuel applied
  | _ => return e

private def closed (e : Expr) : Bool := !e.hasFVar && !e.hasMVar && !e.hasLooseBVars

private def kernelAs (type proof : Expr) : MetaM Unit :=
  checkWithKernel (mkApp (mkLambda `h .default type (mkBVar 0)) proof)

/-- Unsupported arbitrary-major typing returns none before any declaration insertion. -/
private def kernelHasType (type value : Expr) : MetaM Bool := do
  let checked ← instantiateExprMVars (mkApp (mkLambda `h .default type (mkBVar 0)) value)
  return (Kernel.check (← getEnv) (← getLCtx) checked).isOk

private def fields (state : Expr) (size : Nat) : Array Expr :=
  if size <= 1 then #[state]
  else #[.proj ``Prod 0 state] ++ fields (.proj ``Prod 1 state) (size - 1)

private def fresh (name : Name) : CoreM Unit := do
  let env ← getEnv
  if env.contains name || (IR.findEnvDecl env name).isSome ||
      (← Compiler.LCNF.getBaseDecl? name).isSome ||
      (← Compiler.LCNF.getMonoDecl? name).isSome ||
      (← Compiler.LCNF.getImpureSignature? name).isSome ||
      (Compiler.getImplementedBy? env name).isSome ||
      (← Compiler.CSimp.replaceConstant? env (mkConst name)).isSome then
    throwError "tail-fold compiler collision {name}"

/-- Computational expressions may use accepted safe candidate dependencies, but
not this function (even transitively), unsafe code, or existing replacement sources.
This separate transformation does not alter the semantic-lemma trusted-RHS rule. -/
private def acyclic (trusted : Environment) (source : Name) (value : Expr) : CoreM Bool := do
  let mut todo := value.getUsedConstants.toList
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if name == source then return false
    if seen.contains name || trusted.contains name then continue
    seen := seen.insert name
    let some ci := (← getEnv).checked.get.find? name | return false
    if (← Compiler.CSimp.replaceConstant? (← getEnv)
        (mkConst name (ci.levelParams.map Level.param))).isSome then return false
    todo := ci.type.getUsedConstants.toList ++ todo
    match ci with
    | .defnInfo d =>
      unless d.safety == .safe do return false
      todo := d.value.getUsedConstants.toList ++ todo
    | .thmInfo d => todo := d.value.getUsedConstants.toList ++ todo
    | .inductInfo d => todo := d.ctors ++ todo
    | .recInfo d =>
      for rule in d.rules do todo := rule.rhs.getUsedConstants.toList ++ todo
    | .ctorInfo _ => pure ()
    | _ => return false
  return true

/-- Inspect the RAW recursor declaration, not its instantiated levels. Only the
independent motive-sort parameter's position may change, even when two actual
universe arguments happen to be equal. -/
private def eliminationSlot (r : RecursorVal) : MetaM (Option Nat) :=
  forallBoundedTelescope r.type (some r.numParams) fun params rest => do
    let .forallE _ motiveType _ _ := rest | return none
    let .forallE _ majorType (.sort (.param name)) _ := motiveType | return none
    let some index := r.levelParams.toArray.findIdx? (· == name) | return none
    unless (r.levelParams.filter (· == name)).length == 1 do return none
    if (collectLevelParams {} majorType).params.contains name then return none
    for param in params do
      if (collectLevelParams {} (← inferType param)).params.contains name then return none
    return some index

/-- Check captures through local declaration types and let values too. A free
variable whose type hides the recursive tail is not an independent selector. -/
private def clearTyped (forbidden : Array Expr) (e : Expr) : MetaM Bool := do
  let mut todo := [e, ← inferType e]
  let mut seen : FVarIdSet := {}
  while !todo.isEmpty do
    let value := todo.head!
    todo := todo.tail!
    if value.hasMVar || value.hasLooseBVars then return false
    for id in (collectFVars {} value).fvarIds do
      if forbidden.any (fun x => x.fvarId! == id) then return false
      if seen.contains id then continue
      seen := seen.insert id
      let decl ← id.getDecl
      todo := decl.type :: todo
      if let some value := decl.value? then todo := value :: todo
  return true

/-- Proof-producing exclusive branches. The same original decider/scrutinee is retained. -/
def factor : Nat → Expr → Expr → Expr → Expr → Nat → Array Expr → Expr →
    MetaM (Option (Expr × Expr))
| 0, _, _, _, _, _, _, _ => return none
| fuel + 1, stateTy, resultTy, k, ih, count, forbidden, expression => do
  let expression ← head 128 expression
  let args := expression.getAppArgs
  let clear := clearTyped forbidden
  if expression.getAppFn == ih then
    unless args.size == count && (← args.allM clear) do return none
    let state := (← mkProdMkN args .zero).1
    let proof ← mkEqRefl expression
    kernelAs (← mkEq expression (mkApp k state)) proof
    return some (state, proof)
  let .const name _ := expression.getAppFn | return none
  let su ← getLevel stateTy
  let ru ← getLevel resultTy
  if name == ``ite && args.size == 5 then
    unless (← clear args[1]!) && (← clear args[2]!) do return none
    let some (a, ha) ← factor fuel stateTy resultTy k ih count forbidden args[3]! | return none
    let some (b, hb) ← factor fuel stateTy resultTy k ih count forbidden args[4]! | return none
    let selector := mkAppN (mkConst ``ite [su]) #[stateTy, args[1]!, args[2]!, a, b]
    let proof := mkAppN (mkConst ``Consensus.Verifier.TailFold.factorIte [su, ru])
      #[stateTy, resultTy, k, args[1]!, args[2]!, args[3]!, args[4]!, a, b, ha, hb]
    kernelAs (← mkEq expression (mkApp k selector)) proof
    return some (selector, proof)
  if name == ``cond && args.size == 4 then
    unless ← clear args[1]! do return none
    let some (a, ha) ← factor fuel stateTy resultTy k ih count forbidden args[2]! | return none
    let some (b, hb) ← factor fuel stateTy resultTy k ih count forbidden args[3]! | return none
    let selector := mkAppN (mkConst ``cond [su]) #[stateTy, args[1]!, a, b]
    let proof := mkAppN (mkConst ``Consensus.Verifier.TailFold.factorCond [su, ru])
      #[stateTy, resultTy, k, args[1]!, args[2]!, args[3]!, a, b, ha, hb]
    kernelAs (← mkEq expression (mkApp k selector)) proof
    return some (selector, proof)
  if name == ``dite && args.size == 5 then
    unless (← clear args[1]!) && (← clear args[2]!) do return none
    let some (a, ha) ← withLocalDeclD `positive args[1]! fun h => do
      let some (a, ha) ← factor fuel stateTy resultTy k ih count forbidden (mkApp args[3]! h) | return none
      return some (← mkLambdaFVars #[h] a, ← mkLambdaFVars #[h] ha)
      | return none
    let some (b, hb) ← withLocalDeclD `negative (mkApp (mkConst ``Not) args[1]!) fun h => do
      let some (b, hb) ← factor fuel stateTy resultTy k ih count forbidden (mkApp args[4]! h) | return none
      return some (← mkLambdaFVars #[h] b, ← mkLambdaFVars #[h] hb)
      | return none
    let selector := mkAppN (mkConst ``dite [su]) #[stateTy, args[1]!, args[2]!, a, b]
    let proof := mkAppN (mkConst ``Consensus.Verifier.TailFold.factorDite [su, ru])
      #[stateTy, resultTy, k, args[1]!, args[2]!, args[3]!, args[4]!, a, b, ha, hb]
    kernelAs (← mkEq expression (mkApp k selector)) proof
    return some (selector, proof)
  let some (.recInfo r) := (← getEnv).checked.get.find? name | return none
  unless !r.isUnsafe && r.numMotives == 1 && r.numIndices == 0 && r.all.length == 1 &&
      args.size >= r.getMajorIdx + 1 && r.numMinors == r.rules.length do return none
  let some (.inductInfo ind) := (← getEnv).checked.get.find? r.getMajorInduct | return none
  unless !ind.isUnsafe && !ind.isRec && ind.numIndices == 0 && ind.numNested == 0 &&
      ind.all.length == 1 && ind.numParams == r.numParams &&
      r.rules.map (·.ctor) == ind.ctors do return none
  let originalLevels := expression.getAppFn.constLevels!
  unless originalLevels.length == r.levelParams.length do return none
  let some slot ← eliminationSlot r | return none
  let parameters := args.extract 0 r.numParams
  let major := args[r.getMajorIdx]!
  let trailing := args.extract (r.getMajorIdx + 1) args.size
  -- propose supplies forbidden[0] as the exact typed abstract below local.
  let below := forbidden[0]!
  unless ih == .proj ``PProd 0 below && below.isFVar do return none
  if (trailing.filter (· == below)).size > 1 then return none
  unless ← trailing.allM (fun value => if value == below then pure true else clear value) do return none
  let originalAt := fun value => mkAppN expression.getAppFn (args.set! r.getMajorIdx value)
  unless (← parameters.allM clear) && (← clear major) && (← clear stateTy) &&
      (← clear resultTy) do return none
  withLocalDeclD `constructorMajor (← inferType major) fun z => do
    -- This is stronger than checking at the original major: the exact immutable
    -- trailing vector must type-check for arbitrary z, without transport/casts.
    unless ← kernelHasType resultTy (originalAt z) do return none
    let selectorMotive ← mkLambdaFVars #[z] stateTy
    let mut selectors := #[]
    let mut proofs := #[]
    for i in [:r.rules.length] do
      let rule := r.rules[i]!
      let some (.ctorInfo ctor) := (← getEnv).checked.get.find? rule.ctor | return none
      unless ctor.induct == ind.name && ctor.numParams == r.numParams &&
          ctor.numFields == rule.nfields do return none
      let minor := args[r.getFirstMinorIdx + i]!
      let branch ← forallBoundedTelescope (← inferType minor) (some rule.nfields) fun fields _remaining => do
        unless fields.size == rule.nfields && (← fields.allM clear) do return none
        let applied := mkAppN minor (fields ++ trailing)
        unless ← kernelHasType resultTy applied do return none
        let some (selector, proof) ← factor fuel stateTy resultTy k ih count forbidden applied | return none
        return some (← mkLambdaFVars fields selector, ← mkLambdaFVars fields proof)
      let some (selector, proof) := branch | return none
      selectors := selectors.push selector
      proofs := proofs.push proof
    let selectorLevels := (originalLevels.toArray.set! slot su).toList
    let selectorArgs := parameters ++ #[selectorMotive] ++ selectors
    let selectorAt := fun value => mkAppN (mkConst name selectorLevels) (selectorArgs.push value)
    let proofMotive ← mkLambdaFVars #[z] (← mkEq (originalAt z) (mkApp k (selectorAt z)))
    let proofLevels := (originalLevels.toArray.set! slot .zero).toList
    let proof := mkAppN (mkConst name proofLevels) (parameters ++ #[proofMotive] ++ proofs ++ #[major])
    let selector := selectorAt major
    unless ← clear selector do return none
    kernelAs (← mkEq expression (mkApp k selector)) proof
    return some (selector, proof)

structure Proposal where
  name : Name
  levels : List Name
  type : Expr
  value : Expr
  nilType : Expr
  nilProof : Expr
  consType : Expr
  consProof : Expr
  pointwiseProof : Expr
  stateCount : Nat
  deriving Inhabited

/-- Immediate tail subset with checked exclusive Bool and simple constructor branches. `none` is returned before environment mutation. -/
def propose (trusted : Environment) (d : DefinitionVal) : MetaM (Option Proposal) := do
  unless d.safety == .safe do return none
  if (← Compiler.CSimp.replaceConstant? (← getEnv)
      (mkConst d.name (d.levelParams.map Level.param))).isSome then return none
  forallTelescope d.type fun params resultType => do
    let body := d.value.beta params
    unless body.getAppFn.isConstOf ``List.brecOn do return none
    let ba := body.getAppArgs
    unless ba.size > 4 do return none
    let elem := ba[0]!
    let list := ba[2]!
    let states := ba.extract 4 ba.size
    unless list.isFVar && params.contains list &&
        states.all (fun s => s.isFVar && params.contains s && s != list) &&
        params.filter states.contains == states do return none
    -- Exact full argument partition, nondependent state and result.
    let forbidden := states.push list
    if forbidden.any (fun x => ba[1]!.containsFVar x.fvarId! ||
        ba[3]!.containsFVar x.fvarId!) then return none
    for p in params do
      let ty ← inferType p
      if forbidden.any (fun x => ty.containsFVar x.fvarId!) then return none
    if forbidden.any (fun x => resultType.containsFVar x.fvarId!) then return none
    if forbidden.any (fun x => elem.containsFVar x.fvarId!) then return none
    let stateTypes ← states.mapM inferType
    for ty in stateTypes do
      if (← getDecLevel? ty).isNone then return none
    let stateTy ← mkProdN stateTypes .zero
    let fixed := params.filter fun p => !forbidden.contains p
    let us := d.levelParams.map Level.param
    let source := mkConst d.name us
    let applySource := fun (xs : Expr) (ss : Array Expr) =>
      mkAppN source (params.map fun p =>
        if p == list then xs else
        match states.findIdx? (· == p) with
        | some idx => ss[idx]!
        | none => p)
    let elemLevel ← getDecLevel elem
    let stateLevel ← getDecLevel stateTy
    let resultLevel ← getLevel resultType
    let nil := mkApp (mkConst ``List.nil [elemLevel]) elem
    withLocalDeclD `head elem fun x => do
    withLocalDeclD `tail (← inferType list) fun xs =>
    withLocalDeclD `packedState stateTy fun packed => do
      let cons := mkApp3 (mkConst ``List.cons [elemLevel]) elem x xs
      let f := ba[3]!
      let nilBelowTy ← inferType (mkApp f nil)
      let .forallE _ nilBelowTy _ _ := (← head 128 nilBelowTy) | return none
      -- Unit below value is discovered from its exact checked type, not a guessed ABI.
      let nilBelowTy ← head 128 nilBelowTy
      unless nilBelowTy.isConstOf ``PUnit do return none
      let nilBelow := mkConst ``PUnit.unit nilBelowTy.constLevels!
      unless ← isDefEq (← inferType nilBelow) nilBelowTy do return none
      let nilValue ← head 128 (mkAppN f (#[nil, nilBelow] ++ states))
      if nilValue.containsFVar list.fvarId! then return none
      let consBelowTy ← inferType (mkApp f cons)
      let .forallE _ consBelowTy _ _ := (← head 128 consBelowTy) | return none
      withLocalDeclD `below consBelowTy fun below => do
        let ih := Expr.proj ``PProd 0 below
        -- Infer the projection and all applications, checking the actual accepted layout.
        let ihType ← inferType ih
        unless ← isDefEq ihType (← mkForallFVars states resultType) do return none
        let consValue ← head 128 (mkAppN f (#[cons, below] ++ states))
        let packedFields := fields packed states.size
        let k ← mkLambdaFVars #[packed] (mkAppN ih packedFields)
        let some (packedNext, factoringProof) ← factor 128 stateTy resultType k ih states.size
          #[below, xs, list] consValue | return none
        let step ← mkLambdaFVars #[packed, x] (packedNext.replaceFVars states packedFields)
        let finish ← mkLambdaFVars #[packed] (nilValue.replaceFVars states packedFields)
        let bodyF ← mkLambdaFVars #[xs, packed] (applySource xs packedFields)
        let nilEq ← mkEq (applySource nil packedFields) (mkApp finish packed)
        let consEq ← mkEq (applySource cons packedFields)
          (mkApp2 bodyF xs (mkApp2 step packed x))
        let nilProof ← mkLambdaFVars #[packed] (← mkEqRefl (applySource nil packedFields))
        let actualBelow := mkAppN (mkConst ``List.brecOn.go body.getAppFn.constLevels!)
          #[elem, ba[1]!, xs, f]
        let consProof ← mkLambdaFVars #[x, xs, packed]
          ((factoringProof.replaceFVar below actualBelow).replaceFVars states packedFields)
        let nilType ← mkForallFVars #[packed] nilEq
        let consType ← mkForallFVars #[x, xs, packed] consEq
        -- Kernel conversion establishes both equations from raw bodies before any helper insertion.
        kernelAs nilType nilProof
        kernelAs consType consProof
        let packedInput := (← mkProdMkN states .zero).1
        let fold := mkAppN (mkConst ``List.foldl [stateLevel, elemLevel]) #[stateTy, elem, step, packedInput, list]
        let replacement := mkApp finish fold
        let value ← mkLambdaFVars params replacement
        unless closed value && (← acyclic trusted d.name value) do return none
        unless ← isDefEq (← inferType value) d.type do return none
        let pointwise := mkAppN (mkConst ``Consensus.Verifier.TailFold.correct [elemLevel, stateLevel, resultLevel])
          #[elem, stateTy, resultType, bodyF, step, finish, nilProof, consProof, list, packedInput]
        let mut equality := pointwise
        for p in params.reverse do equality ← mkFunExt (← mkLambdaFVars #[p] equality)
        unless closed equality do throwError "open tail-fold equality {d.name}"
        return some {
          name := d.name, levels := d.levelParams, type := d.type, value,
          nilType := ← mkForallFVars fixed nilType,
          nilProof := ← mkLambdaFVars fixed nilProof,
          consType := ← mkForallFVars fixed consType,
          consProof := ← mkLambdaFVars fixed consProof,
          pointwiseProof := equality, stateCount := states.size }

def install (proposal : Proposal) : MetaM Json := do
  let p := proposal
  let helper := `Consensus.Verifier.TailFold ++ p.name ++ `replacement
  let nilName := `Consensus.Verifier.TailFold ++ p.name ++ `nil
  let consName := `Consensus.Verifier.TailFold ++ p.name ++ `cons
  let eqName := `Consensus.Verifier.TailFold ++ p.name ++ `equality
  for name in #[helper, nilName, consName, eqName] do
    fresh name
    fresh (Compiler.mkUnsafeRecName name)
  let equality ← mkEq (mkConst p.name (p.levels.map Level.param)) (mkConst helper (p.levels.map Level.param))
  -- No optional catch/skip after this point.
  addDecl (.defnDecl {
    name := helper
    levelParams := p.levels
    type := p.type
    value := p.value
    safety := .safe
    hints := .opaque})
  for (name, type, proof) in #[(nilName, p.nilType, p.nilProof),
      (consName, p.consType, p.consProof), (eqName, equality, p.pointwiseProof)] do
    unless closed type && closed proof do throwError "open generated equation {name}"
    kernelAs type proof
    addDecl (.thmDecl {name, levelParams := p.levels, type, value := proof})
    discard <| Consensus.Verifier.auditAxioms name
  discard <| Consensus.Verifier.auditAxioms helper
  Compiler.nospecializeAttr.setTag helper
  Compiler.CSimp.add eqName .global
  return Json.mkObj [("source", toJson p.name.toString), ("state_fields", toJson p.stateCount),
    ("helper", toJson helper.toString)]

def installAll (trusted : Environment) (constants : Std.HashMap Name ConstantInfo) : MetaM (Array Json) := do
  let mut rows := #[]
  for (_, ci) in constants.toArray.qsort (fun a b => Name.lt a.1 b.1) do
    let .defnInfo d := ci | continue
    unless d.value.getUsedConstants.contains ``List.brecOn do continue
    let saved ← saveState
    let proposal ← propose trusted d
    match proposal with
    | none =>
      modifyThe Core.State fun _ => saved.core.toState
      set saved.meta
      logInfo m!"TAIL-SKIP {d.name}: outside supported independent-state tail tree"
    | some proposal =>
      rows := rows.push (← install proposal)
  return rows

end Consensus.Verifier.TailFold

namespace Consensus.Verifier.EarlyReturn

/-- Small raw-term reducer. No matcher, equation, simplifier or recursion extension is read.
Only checked safe definitions and kernel recursor rules are unfolded. Every result used
as a rewrite is checked again by the kernel; this reducer is proof search, not a new axiom. -/
def head : Nat → Expr → MetaM Expr
| 0, _ => throwError "tail-fold reduction budget"
| fuel + 1, e => do
  let e := e.consumeMData
  let b := e.headBeta
  if b != e then return ← head fuel b
  if let .letE _ _ value body _ := e then
    return ← head fuel (body.instantiate1 value)
  if let .proj ind idx value := e.getAppFn then
    let value' ← head fuel value
    if let .const ctor _ := value'.getAppFn then
      if let some (.ctorInfo ci) := (← getEnv).checked.get.find? ctor then
        if ci.induct == ind && ci.numParams + idx < value'.getAppNumArgs then
          return ← head fuel (mkAppN value'.getAppArgs[ci.numParams + idx]! e.getAppArgs)
    return mkAppN (.proj ind idx value') e.getAppArgs
  let .const name levels := e.getAppFn | return e
  if #[``List.brecOn, ``ite, ``dite, ``cond].contains name then return e
  let some ci := (← getEnv).checked.get.find? name | throwError "missing checked declaration {name}"
  match ci with
  | .defnInfo d =>
    unless d.safety == .safe do throwError "unchecked unfolding {name}"
    return ← head fuel ((d.value.instantiateLevelParams d.levelParams levels).beta e.getAppArgs)
  | .recInfo r =>
    let args := e.getAppArgs
    unless r.getMajorIdx < args.size do return e
    let major ← head fuel args[r.getMajorIdx]!
    let .const ctor _ := major.getAppFn | return e
    let some rule := r.rules.find? (·.ctor == ctor) | return e
    unless levels.length == r.levelParams.length && major.getAppNumArgs >= rule.nfields do return e
    let rhs := rule.rhs.instantiateLevelParams r.levelParams levels
    let applied := mkAppN rhs (args.extract 0 (r.numParams + r.numMotives + r.numMinors) ++
      major.getAppArgs.extract (major.getAppNumArgs - rule.nfields) major.getAppNumArgs ++
      args.extract (r.getMajorIdx + 1) args.size)
    return ← head fuel applied
  | _ => return e

private def closed (e : Expr) : Bool := !e.hasFVar && !e.hasMVar && !e.hasLooseBVars

private def kernelAs (type proof : Expr) : MetaM Unit :=
  checkWithKernel (mkApp (mkLambda `h .default type (mkBVar 0)) proof)

/-- Unsupported arbitrary-major typing returns none before any declaration insertion. -/
private def kernelHasType (type value : Expr) : MetaM Bool := do
  let checked ← instantiateExprMVars (mkApp (mkLambda `h .default type (mkBVar 0)) value)
  return (Kernel.check (← getEnv) (← getLCtx) checked).isOk

private def fields (state : Expr) (size : Nat) : Array Expr :=
  if size <= 1 then #[state]
  else #[.proj ``Prod 0 state] ++ fields (.proj ``Prod 1 state) (size - 1)

private def fresh (name : Name) : CoreM Unit := do
  let env ← getEnv
  if env.contains name || (IR.findEnvDecl env name).isSome ||
      (← Compiler.LCNF.getBaseDecl? name).isSome ||
      (← Compiler.LCNF.getMonoDecl? name).isSome ||
      (← Compiler.LCNF.getImpureSignature? name).isSome ||
      (Compiler.getImplementedBy? env name).isSome ||
      (← Compiler.CSimp.replaceConstant? env (mkConst name)).isSome then
    throwError "tail-fold compiler collision {name}"

/-- Computational expressions may use accepted safe candidate dependencies, but
not this function (even transitively), unsafe code, or existing replacement sources.
This separate transformation does not alter the semantic-lemma trusted-RHS rule. -/
private def acyclic (trusted : Environment) (source : Name) (value : Expr) : CoreM Bool := do
  let mut todo := value.getUsedConstants.toList
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if name == source then return false
    if seen.contains name || trusted.contains name then continue
    seen := seen.insert name
    let some ci := (← getEnv).checked.get.find? name | return false
    if (← Compiler.CSimp.replaceConstant? (← getEnv)
        (mkConst name (ci.levelParams.map Level.param))).isSome then return false
    todo := ci.type.getUsedConstants.toList ++ todo
    match ci with
    | .defnInfo d =>
      unless d.safety == .safe do return false
      todo := d.value.getUsedConstants.toList ++ todo
    | .thmInfo d => todo := d.value.getUsedConstants.toList ++ todo
    | .inductInfo d => todo := d.ctors ++ todo
    | .recInfo d =>
      for rule in d.rules do todo := rule.rhs.getUsedConstants.toList ++ todo
    | .ctorInfo _ => pure ()
    | _ => return false
  return true

/-- Inspect the RAW recursor declaration, not its instantiated levels. Only the
independent motive-sort parameter's position may change, even when two actual
universe arguments happen to be equal. -/
private def eliminationSlot (r : RecursorVal) : MetaM (Option Nat) :=
  forallBoundedTelescope r.type (some r.numParams) fun params rest => do
    let .forallE _ motiveType _ _ := rest | return none
    let .forallE _ majorType (.sort (.param name)) _ := motiveType | return none
    let some index := r.levelParams.toArray.findIdx? (· == name) | return none
    unless (r.levelParams.filter (· == name)).length == 1 do return none
    if (collectLevelParams {} majorType).params.contains name then return none
    for param in params do
      if (collectLevelParams {} (← inferType param)).params.contains name then return none
    return some index

/-- Check captures through local declaration types and let values too. A free
variable whose type hides the recursive tail is not an independent selector. -/
private def clearTyped (forbidden : Array Expr) (e : Expr) : MetaM Bool := do
  let mut todo := [e, ← inferType e]
  let mut seen : FVarIdSet := {}
  while !todo.isEmpty do
    let value := todo.head!
    todo := todo.tail!
    if value.hasMVar || value.hasLooseBVars then return false
    for id in (collectFVars {} value).fvarIds do
      if forbidden.any (fun x => x.fvarId! == id) then return false
      if seen.contains id then continue
      seen := seen.insert id
      let decl ← id.getDecl
      todo := decl.type :: todo
      if let some value := decl.value? then todo := value :: todo
  return true

def factor : Nat → Expr → Expr → Expr → Expr → Array Expr → Expr →
    MetaM (Option (Expr × Expr))
| 0, _, _, _, _, _, _ => return none
| fuel + 1, stateTy, resultTy, k, ih, forbidden, expression => do
  let expression ← head 128 expression
  let args := expression.getAppArgs
  let clear := clearTyped forbidden
  let some resultLevel ← getDecLevel? resultTy | return none
  let actionTy ← mkArrow (mkConst ``Unit) resultTy
  if expression == ih then
    let selector := mkApp (mkConst ``Option.none [resultLevel]) actionTy
    let proof ← mkEqRefl expression
    kernelAs (← mkEq expression (mkApp k selector)) proof
    return some (selector, proof)
  if ← clear expression then
    let action ← withLocalDeclD `unit (mkConst ``Unit) fun unit => mkLambdaFVars #[unit] expression
    let selector := mkApp2 (mkConst ``Option.some [resultLevel]) actionTy action
    let proof ← mkEqRefl expression
    kernelAs (← mkEq expression (mkApp k selector)) proof
    return some (selector, proof)
  let .const name _ := expression.getAppFn | return none
  let su ← getLevel stateTy
  let ru ← getLevel resultTy
  if name == ``ite && args.size == 5 then
    unless (← clear args[1]!) && (← clear args[2]!) do return none
    let some (a, ha) ← factor fuel stateTy resultTy k ih forbidden args[3]! | return none
    let some (b, hb) ← factor fuel stateTy resultTy k ih forbidden args[4]! | return none
    let selector := mkAppN (mkConst ``ite [su]) #[stateTy, args[1]!, args[2]!, a, b]
    let proof := mkAppN (mkConst ``Consensus.Verifier.TailFold.factorIte [su, ru])
      #[stateTy, resultTy, k, args[1]!, args[2]!, args[3]!, args[4]!, a, b, ha, hb]
    kernelAs (← mkEq expression (mkApp k selector)) proof
    return some (selector, proof)
  if name == ``cond && args.size == 4 then
    unless ← clear args[1]! do return none
    let some (a, ha) ← factor fuel stateTy resultTy k ih forbidden args[2]! | return none
    let some (b, hb) ← factor fuel stateTy resultTy k ih forbidden args[3]! | return none
    let selector := mkAppN (mkConst ``cond [su]) #[stateTy, args[1]!, a, b]
    let proof := mkAppN (mkConst ``Consensus.Verifier.TailFold.factorCond [su, ru])
      #[stateTy, resultTy, k, args[1]!, args[2]!, args[3]!, a, b, ha, hb]
    kernelAs (← mkEq expression (mkApp k selector)) proof
    return some (selector, proof)
  if name == ``dite && args.size == 5 then
    unless (← clear args[1]!) && (← clear args[2]!) do return none
    let some (a, ha) ← withLocalDeclD `positive args[1]! fun h => do
      let some (a, ha) ← factor fuel stateTy resultTy k ih forbidden (mkApp args[3]! h) | return none
      return some (← mkLambdaFVars #[h] a, ← mkLambdaFVars #[h] ha)
      | return none
    let some (b, hb) ← withLocalDeclD `negative (mkApp (mkConst ``Not) args[1]!) fun h => do
      let some (b, hb) ← factor fuel stateTy resultTy k ih forbidden (mkApp args[4]! h) | return none
      return some (← mkLambdaFVars #[h] b, ← mkLambdaFVars #[h] hb)
      | return none
    let selector := mkAppN (mkConst ``dite [su]) #[stateTy, args[1]!, args[2]!, a, b]
    let proof := mkAppN (mkConst ``Consensus.Verifier.TailFold.factorDite [su, ru])
      #[stateTy, resultTy, k, args[1]!, args[2]!, args[3]!, args[4]!, a, b, ha, hb]
    kernelAs (← mkEq expression (mkApp k selector)) proof
    return some (selector, proof)
  let some (.recInfo r) := (← getEnv).checked.get.find? name | return none
  unless !r.isUnsafe && r.numMotives == 1 && r.numIndices == 0 && r.all.length == 1 &&
      args.size >= r.getMajorIdx + 1 && r.numMinors == r.rules.length do return none
  let some (.inductInfo ind) := (← getEnv).checked.get.find? r.getMajorInduct | return none
  unless !ind.isUnsafe && !ind.isRec && ind.numIndices == 0 && ind.numNested == 0 &&
      ind.all.length == 1 && ind.numParams == r.numParams &&
      r.rules.map (·.ctor) == ind.ctors do return none
  let originalLevels := expression.getAppFn.constLevels!
  unless originalLevels.length == r.levelParams.length do return none
  let some slot ← eliminationSlot r | return none
  let parameters := args.extract 0 r.numParams
  let major := args[r.getMajorIdx]!
  let trailing := args.extract (r.getMajorIdx + 1) args.size
  -- propose supplies forbidden[0] as the exact typed abstract below local.
  let below := forbidden[0]!
  unless ih == .proj ``PProd 0 below && below.isFVar do return none
  if (trailing.filter (· == below)).size > 1 then return none
  unless ← trailing.allM (fun value => if value == below then pure true else clear value) do return none
  let originalAt := fun value => mkAppN expression.getAppFn (args.set! r.getMajorIdx value)
  unless (← parameters.allM clear) && (← clear major) && (← clear stateTy) &&
      (← clear resultTy) do return none
  withLocalDeclD `constructorMajor (← inferType major) fun z => do
    -- This is stronger than checking at the original major: the exact immutable
    -- trailing vector must type-check for arbitrary z, without transport/casts.
    unless ← kernelHasType resultTy (originalAt z) do return none
    let selectorMotive ← mkLambdaFVars #[z] stateTy
    let mut selectors := #[]
    let mut proofs := #[]
    for i in [:r.rules.length] do
      let rule := r.rules[i]!
      let some (.ctorInfo ctor) := (← getEnv).checked.get.find? rule.ctor | return none
      unless ctor.induct == ind.name && ctor.numParams == r.numParams &&
          ctor.numFields == rule.nfields do return none
      let minor := args[r.getFirstMinorIdx + i]!
      let branch ← forallBoundedTelescope (← inferType minor) (some rule.nfields) fun fields _remaining => do
        unless fields.size == rule.nfields && (← fields.allM clear) do return none
        let applied := mkAppN minor (fields ++ trailing)
        unless ← kernelHasType resultTy applied do return none
        let some (selector, proof) ← factor fuel stateTy resultTy k ih forbidden applied | return none
        return some (← mkLambdaFVars fields selector, ← mkLambdaFVars fields proof)
      let some (selector, proof) := branch | return none
      selectors := selectors.push selector
      proofs := proofs.push proof
    let selectorLevels := (originalLevels.toArray.set! slot su).toList
    let selectorArgs := parameters ++ #[selectorMotive] ++ selectors
    let selectorAt := fun value => mkAppN (mkConst name selectorLevels) (selectorArgs.push value)
    let proofMotive ← mkLambdaFVars #[z] (← mkEq (originalAt z) (mkApp k (selectorAt z)))
    let proofLevels := (originalLevels.toArray.set! slot .zero).toList
    let proof := mkAppN (mkConst name proofLevels) (parameters ++ #[proofMotive] ++ proofs ++ #[major])
    let selector := selectorAt major
    unless ← clear selector do return none
    kernelAs (← mkEq expression (mkApp k selector)) proof
    return some (selector, proof)

structure Proposal where
  name : Name
  levels : List Name
  type : Expr
  value : Expr
  nilType : Expr
  nilProof : Expr
  consType : Expr
  consProof : Expr
  pointwiseProof : Expr
  stateCount : Nat
  deriving Inhabited


/-- Zero-state recurrence only. No declarations are inserted by proposal construction. -/
def propose (trusted : Environment) (d : DefinitionVal) : MetaM (Option Proposal) := do
  unless d.safety == .safe do return none
  if (← Compiler.CSimp.replaceConstant? (← getEnv)
      (mkConst d.name (d.levelParams.map Level.param))).isSome then return none
  forallTelescope d.type fun params resultType => do
    let body := d.value.beta params
    unless body.getAppFn.isConstOf ``List.brecOn do return none
    let ba := body.getAppArgs
    unless ba.size == 4 do return none
    let elem := ba[0]!
    let list := ba[2]!
    unless list.isFVar && params.contains list do return none
    if ba[1]!.containsFVar list.fvarId! || ba[3]!.containsFVar list.fvarId! ||
        resultType.containsFVar list.fvarId! || elem.containsFVar list.fvarId! then return none
    for p in params do
      if (← inferType p).containsFVar list.fvarId! then return none
    let some resultLevel ← getDecLevel? resultType | return none
    let elemLevel ← getDecLevel elem
    let actionTy ← mkArrow (mkConst ``Unit) resultType
    let choiceTy := mkApp (mkConst ``Option [resultLevel]) actionTy
    let fixed := params.filter (· != list)
    let us := d.levelParams.map Level.param
    let source := mkConst d.name us
    let applySource := fun xs => mkAppN source (params.map fun p => if p == list then xs else p)
    let nil := mkApp (mkConst ``List.nil [elemLevel]) elem
    withLocalDeclD `head elem fun x => do
    withLocalDeclD `tail (← inferType list) fun xs => do
      let cons := mkApp3 (mkConst ``List.cons [elemLevel]) elem x xs
      let f := ba[3]!
      let nilBelowTy ← inferType (mkApp f nil)
      let .forallE _ nilBelowTy _ _ := (← head 128 nilBelowTy) | return none
      let nilBelowTy ← head 128 nilBelowTy
      unless nilBelowTy.isConstOf ``PUnit do return none
      let nilBelow := mkConst ``PUnit.unit nilBelowTy.constLevels!
      unless ← isDefEq (← inferType nilBelow) nilBelowTy do return none
      let nilValue ← head 128 (mkApp2 f nil nilBelow)
      if nilValue.containsFVar list.fvarId! then return none
      let consBelowTy ← inferType (mkApp f cons)
      let .forallE _ consBelowTy _ _ := (← head 128 consBelowTy) | return none
      withLocalDeclD `below consBelowTy fun below => do
        let ih := Expr.proj ``PProd 0 below
        unless ← isDefEq (← inferType ih) resultType do return none
        kernelAs resultType ih
        let continuation ← withLocalDeclD `unit (mkConst ``Unit) fun unit =>
          mkLambdaFVars #[unit] ih
        let k := mkApp2 (mkConst ``Consensus.Verifier.EarlyReturn.resolve [resultLevel]) resultType continuation
        let consValue ← head 128 (mkApp2 f cons below)
        let some (selected, factoringProof) ← factor 128 choiceTy resultType k ih
          #[below, xs, list] consValue | return none
        unless ← clearTyped #[below, xs, list] selected do return none
        let step ← mkLambdaFVars #[x] selected
        let done ← withLocalDeclD `unit (mkConst ``Unit) fun unit =>
          mkLambdaFVars #[unit] nilValue
        let bodyF ← mkLambdaFVars #[xs] (applySource xs)
        let nilEq ← mkEq (applySource nil) (mkApp done (mkConst ``Unit.unit))
        let tailContinuation ← withLocalDeclD `unit (mkConst ``Unit) fun unit =>
          mkLambdaFVars #[unit] (applySource xs)
        let consEq ← mkEq (applySource cons)
          (mkAppN (mkConst ``Consensus.Verifier.EarlyReturn.resolve [resultLevel])
            #[resultType, tailContinuation, mkApp step x])
        let nilProof ← mkEqRefl (applySource nil)
        let actualBelow := mkAppN (mkConst ``List.brecOn.go body.getAppFn.constLevels!)
          #[elem, ba[1]!, xs, f]
        let consProof ← mkLambdaFVars #[x, xs] (factoringProof.replaceFVar below actualBelow)
        let consType ← mkForallFVars #[x, xs] consEq
        kernelAs nilEq nilProof
        kernelAs consType consProof
        let replacement := mkAppN (mkConst ``Consensus.Verifier.EarlyReturn.firstOr [elemLevel, resultLevel])
          #[elem, resultType, step, done, list]
        let value ← mkLambdaFVars params replacement
        unless closed value && (← acyclic trusted d.name value) do return none
        unless ← isDefEq (← inferType value) d.type do return none
        let pointwise := mkAppN (mkConst ``Consensus.Verifier.EarlyReturn.correct [elemLevel, resultLevel])
          #[elem, resultType, bodyF, step, done, nilProof, consProof, list]
        let mut equality := pointwise
        for p in params.reverse do equality ← mkFunExt (← mkLambdaFVars #[p] equality)
        unless closed equality do throwError "open early-return equality {d.name}"
        return some {
          name := d.name, levels := d.levelParams, type := d.type, value,
          nilType := ← mkForallFVars fixed nilEq,
          nilProof := ← mkLambdaFVars fixed nilProof,
          consType := ← mkForallFVars fixed consType,
          consProof := ← mkLambdaFVars fixed consProof,
          pointwiseProof := equality, stateCount := 0 }

def install (proposal : Proposal) : MetaM Json := do
  let p := proposal
  let helper := `Consensus.Verifier.EarlyReturn ++ p.name ++ `replacement
  let nilName := `Consensus.Verifier.EarlyReturn ++ p.name ++ `nil
  let consName := `Consensus.Verifier.EarlyReturn ++ p.name ++ `cons
  let eqName := `Consensus.Verifier.EarlyReturn ++ p.name ++ `equality
  for name in #[helper, nilName, consName, eqName] do
    fresh name
    fresh (Compiler.mkUnsafeRecName name)
  let equality ← mkEq (mkConst p.name (p.levels.map Level.param)) (mkConst helper (p.levels.map Level.param))
  -- No optional catch/skip after this point.
  addDecl (.defnDecl {
    name := helper
    levelParams := p.levels
    type := p.type
    value := p.value
    safety := .safe
    hints := .opaque})
  for (name, type, proof) in #[(nilName, p.nilType, p.nilProof),
      (consName, p.consType, p.consProof), (eqName, equality, p.pointwiseProof)] do
    unless closed type && closed proof do throwError "open generated equation {name}"
    kernelAs type proof
    addDecl (.thmDecl {name, levelParams := p.levels, type, value := proof})
    discard <| Consensus.Verifier.auditAxioms name
  discard <| Consensus.Verifier.auditAxioms helper
  Compiler.nospecializeAttr.setTag helper
  Compiler.CSimp.add eqName .global
  return Json.mkObj [("source", toJson p.name.toString), ("state_fields", toJson p.stateCount),
    ("helper", toJson helper.toString)]

def installAll (trusted : Environment) (constants : Std.HashMap Name ConstantInfo) : MetaM (Array Json) := do
  let mut rows := #[]
  for (_, ci) in constants.toArray.qsort (fun a b => Name.lt a.1 b.1) do
    let .defnInfo d := ci | continue
    unless d.value.getUsedConstants.contains ``List.brecOn do continue
    let saved ← saveState
    let proposal ← propose trusted d
    match proposal with
    | none =>
      modifyThe Core.State fun _ => saved.core.toState
      set saved.meta
      logInfo m!"EARLY-SKIP {d.name}: outside supported zero-state early-return tree"
    | some proposal =>
      rows := rows.push (← install proposal)
  return rows

end Consensus.Verifier.EarlyReturn

private def reconstruct (trusted : Environment)
    (constants : Std.HashMap Name ConstantInfo) : CoreM Json := do
  -- Set the policy before any specialization information or fresh IR is generated.
  let sharingCount ← Consensus.Verifier.preserveCandidateSharing constants
  -- Install the checked tail pass first: its conservative dependency-cycle guard
  -- rejects pre-existing candidate replacements. The separate semantic pass keeps
  -- its strict pre-replay trusted-RHS rule unchanged.
  let tailFolds ← MetaM.run' <| Consensus.Verifier.TailFold.installAll trusted constants
  let earlyReturns ← MetaM.run' <| Consensus.Verifier.EarlyReturn.installAll trusted constants
  let semanticRewrites ← MetaM.run' <| Consensus.Verifier.installSemanticRewrites trusted constants
  let mut inds := #[]
  for (name, ci) in constants.toArray.qsort (fun a b => Name.lt a.1 b.1) do
    if let .inductInfo ind := ci then
      inds := inds.push name
      unless ← MetaM.run' <| isPropFormerType ind.type do
        MetaM.run' <| checkCasesOn name
  -- The compiler has three layout passes across the whole group. Definitions
  -- must be a separate group, or this API can silently omit their code.
  Compiler.compile inds
  let root ← MetaM.run' addSession
  let report ← Consensus.Verifier.compileReplayedClosure root
  -- Every emitted closed value can run at module initialization, even if an
  -- optimizer removed its caller. Audit all fresh declarations as well as ABI roots.
  Consensus.Verifier.auditExecutableClosure (← Compiler.LCNF.getLocalImpureDecls)
  return report.setObjVal! "specialization_policy" (toJson "candidate-definitions-nospecialize")
    |>.setObjVal! "nospecialize_definitions" (toJson sharingCount)
    |>.setObjVal! "tail_fold_rewrites" (toJson tailFolds)
    |>.setObjVal! "nospecialize_tail_helpers" (toJson tailFolds.size)
    |>.setObjVal! "early_return_rewrites" (toJson earlyReturns)
    |>.setObjVal! "nospecialize_early_helpers" (toJson earlyReturns.size)
    |>.setObjVal! "semantic_rewrites" (toJson semanticRewrites)
    |>.setObjVal! "nospecialize_semantic_helpers" (toJson semanticRewrites.size)

unsafe def main (args : List String) : IO UInt32 := do
  let (input, candidates, allowed, output, codegen) ← match args with
    | [input, candidates, allowed, output] => pure (input, candidates, allowed, output, none)
    | [input, candidates, allowed, output, cfile] => pure (input, candidates, allowed, output, some cfile)
    | _ => throw <| IO.userError "usage: Replay modules.txt candidate-lib trusted-modules.txt report.json [output.c]"
  initSearchPath (← findSysroot)
  let modules := ((← IO.FS.readFile input).splitOn "\n").filter (!·.isEmpty) |>.toArray.map String.toName
  let mut allowedImports : NameSet := {}
  for name in (← IO.FS.readFile allowed).splitOn "\n" do
    if !name.isEmpty then allowedImports := allowedImports.insert name.toName
  let mut imports : Array Import := #[{ module := `Consensus }, { module := `ConsensusSim.Runtime },
    { module := `Consensus.Verifier.TailFold }]
  let mut loaded : Array (Name × ModuleData) := #[]
  let mut regions : Array CompactedRegion := #[]
  for module in modules do
    unless Consensus.Verifier.isCandidateModule module do
      throw <| IO.userError s!"unexpected candidate module {module}"
    let file := (candidates : System.FilePath) / (module.toString.replace "." "/" ++ ".olean")
    let parts ← readParts file
    if h : parts.size = 0 then throw <| IO.userError "empty module data" else
    let data := parts[parts.size-1].1
    unless data.constNames == data.constants.map (·.name) do
      throw <| IO.userError s!"inconsistent declaration inventory in {module}"
    loaded := loaded.push (module, data)
    regions := regions ++ parts.map (·.2)
    for imp in data.imports do
      if Consensus.Verifier.isCandidateModule imp.module then
        unless modules.contains imp.module do
          throw <| IO.userError s!"unlisted candidate import {imp.module}"
      else
        imports := imports.push imp
  -- Check raw import names BEFORE any candidate-selected trusted module is
  -- imported or initialized. Disk presence alone is not proof of pinned origin.
  for imp in imports do
    unless allowedImports.contains imp.module do
      throw <| IO.userError s!"unowned trusted import {imp.module}"
  -- The pinned data-only importer determines the exact transitive closure.
  -- No extension entries/initializers run, and its regions are freed before
  -- the initialized import. Do not let references to preview escape this call.
  withImportModules imports {} fun preview => do
    for name in preview.header.moduleNames do
      unless allowedImports.contains name do
        throw <| IO.userError s!"unowned transitive trusted import {name}"
  enableInitializersExecution
  let trusted ← importModules imports {} 0 (loadExts := true)
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut skipped : Array Name := #[]
  let mut ownership : Std.HashMap Name Name := {}
  for (module, data) in loaded do
    for name in data.constNames, ci in data.constants do
      match Consensus.Verifier.auditReplayedNamespace trusted module name with
      | .error err => throw <| IO.userError err
      | .ok _ => pure ()
      if let some existing := trusted.find? name then
        unless existing == ci do
          throw <| IO.userError s!"candidate changes trusted declaration {name}"
        continue
      if ownership.contains name then
        if constants[name]? == some ci then continue
        throw <| IO.userError s!"conflicting candidate declaration {name}"
      ownership := ownership.insert name module
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped.push name
        continue
      if ci matches .opaqueInfo _ then
        throw <| IO.userError s!"candidate opaque {name}"
      if ci matches .axiomInfo _ then
        throw <| IO.userError s!"candidate axiom {name}"
      constants := constants.insert name ci
  let namesAction : CoreM Unit := constants.toArray.forM fun (name, _) => do
    requireFreshCompilerName name
    if reservedCompilerName name then throwError "reserved executable name {name}"
  let _ ← namesAction.toIO
    { fileName := "<compiler-names>", fileMap := default } { env := trusted }
  let kernel ← trusted.toKernelEnv.replay constants
  let env := (Environment.ofKernelEnv kernel).setMainModule `ConsensusSim.Adapter |>.setModulePackage (some "consensus-fast")
  let action : CoreM (Option Json) := do
    MetaM.run' Consensus.Verifier.auditReplayedRoots
    logInfo m!"audited organizer namespaces of {modules.size} candidate modules"
    if let some cfile := codegen then
      let result ← reconstruct trusted constants
      IO.FS.writeFile cfile (← Compiler.LCNF.emitC `ConsensusSim.Adapter)
      return some result
    return none
  let (generated, state) ← action.toIO
    { fileName := "<independent-replay>", fileMap := default
      options := maxRecDepth.set (maxHeartbeats.set {} 20000000) 10000 } { env }
  for message in state.messages.toList do IO.println (← message.toString)
  if state.messages.hasErrors then throw <| IO.userError "replay/codegen audit failed"
  let mut graph : Std.HashMap Name (Array Import) := {}
  for name in trusted.header.moduleNames, data in trusted.header.moduleData do
    graph := graph.insert name data.imports
  for (name, data) in loaded do graph := graph.insert name data.imports
  let mut pending := [`ConsensusCandidate.Protocol, `ConsensusSim.Runtime]
  let mut closure : NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if closure.contains name then continue
    closure := closure.insert name
    let some children := graph[name]? |
      throw <| IO.userError s!"missing import inventory for {name}"
    pending := children.toList.map (·.module) ++ pending
  let report := Json.mkObj [
    ("schema_version", toJson (1 : Nat)),
    ("modules", toJson (modules.map Name.toString)),
    ("trusted_imports", toJson (trusted.header.moduleNames.map Name.toString)),
    ("regenerated_code", toJson generated),
    ("runtime_imports", toJson (closure.toArray.qsort Name.lt |>.map Name.toString)),
    ("replayed_declarations", toJson constants.size),
    ("skipped_unchecked", toJson (skipped.map Name.toString)),
    ("extraction_method", toJson (if codegen.isSome then "replayed-kernel-codegen" else "kernel-replay-only"))]
  IO.FS.writeFile output (report.compress ++ "\n")
  IO.println s!"independently replayed {constants.size} declarations; exact certificate/protocol identity accepted"
  -- Retain regions for the duration of all kernel and audit operations.
  discard <| pure regions.size
  return 0
