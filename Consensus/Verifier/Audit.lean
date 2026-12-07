import Lean
import Consensus.Verifier.TailFold

/-! Maintainer audit: inspect kernel declarations directly, ignoring cached axiom summaries.
This runs Lean code and is not a sandbox for adversarial elaborators or initializers.

`verifier/Challenge.lean.in` runs the five commands without arguments below on every graded
submission. Each fixes in this file what it checks and reports it in one `audited ...` line;
the verifier requires all five reports. `audit_decl` remains for organizer-owned tests. -/
namespace Consensus.Verifier
open Lean Elab Command Term Meta

private partial def dependencies (env : Environment) (pending : List Name)
    (seen axioms : NameSet) : Except String NameSet := do
  match pending with
  | [] => return axioms
  | name :: rest =>
    if seen.contains name then return ← dependencies env rest seen axioms
    let seen := seen.insert name
    let some info := env.checked.get.find? name
      | throw s!"missing kernel declaration: {name}"
    let types := info.type.getUsedConstants.toList
    match info with
    | .axiomInfo _ => dependencies env (types ++ rest) seen (axioms.insert name)
    | .defnInfo v => dependencies env (v.value.getUsedConstants.toList ++ types ++ rest) seen axioms
    | .thmInfo v => dependencies env (v.value.getUsedConstants.toList ++ types ++ rest) seen axioms
    | .opaqueInfo v => dependencies env (v.value.getUsedConstants.toList ++ types ++ rest) seen axioms
    | .inductInfo v => dependencies env (v.ctors ++ types ++ rest) seen axioms
    | _ => dependencies env (types ++ rest) seen axioms

/-- The axioms that `name` depends on; throws if one is not permitted. -/
def auditAxioms (name : Name) : CoreM (Array Name) := do
  let axs ← match dependencies (← getEnv) [name] {} {} with
    | .ok axs => pure axs.toArray
    | .error err => throwError "{err}"
  for ax in axs do
    unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwError "forbidden axiom in {name}: {ax}"
  return axs

/-- Throws unless `name` has no universe parameters and its type is definitionally `expected`.
The kernel checks the type as well: `(fun h : expected => h) name` is well typed only if the
type of `name` is definitionally `expected`. -/
private def auditType (name : Name) (expected : Expr) : CommandElabM Unit := do
  let some info := (← getEnv).find? name
    | throwError "missing required declaration {name}"
  unless info.levelParams.isEmpty do
    throwError "unexpected universe parameters on {name}"
  liftTermElabM do
    unless ← isDefEq info.type expected do
      throwError "declaration type mismatch for {name}\nactual: {info.type}\nrequired: {expected}"
    checkWithKernel (mkApp (mkLambda `h BinderInfo.default expected (mkBVar 0)) (Lean.mkConst name))

elab "audit_decl " id:ident " : " expected:term : command => do
  let name ← resolveGlobalConstNoOverload id
  liftTermElabM do
    let ty ← elabType expected
    let info ← getConstInfo name
    unless info.levelParams.isEmpty do
      throwError "unexpected universe parameters on {name}"
    unless ← isDefEq info.type ty do
      throwError "declaration type mismatch for {name}\nactual: {info.type}\nrequired: {ty}"
  let axs ← liftCoreM <| auditAxioms name
  logInfo m!"audited {name}; axioms: {axs}"

/-- The declarations every submission provides, with their exact types: the certified
submission, its certificate, and the protocol that the adapter instantiates. -/
def requiredDeclarations : Array (Name × Expr) :=
  #[(`Consensus.Challenge.submission, Lean.mkConst `Consensus.Submission),
    (`Consensus.Challenge.certificate,
      mkApp (Lean.mkConst `Consensus.Certificate) (Lean.mkConst `Consensus.Challenge.submission)),
    (`ConsensusCandidate.protocol, Lean.mkConst `Consensus.Submission)]

/-- Checks the exact type and the axioms of every required declaration. -/
elab "audit_required_declarations" : command => do
  let mut axioms : NameSet := {}
  for (name, expected) in requiredDeclarations do
    auditType name expected
    for ax in ← liftCoreM <| auditAxioms name do
      axioms := axioms.insert ax
  logInfo m!"audited required declarations {requiredDeclarations.map (·.1)}; axioms: {axioms.toArray.qsort Name.lt}"

/-- Compare the exact root declarations without elaborating candidate-controlled notation.
The application of an identity lambda makes the kernel check `Eq lhs rhs` against
`Eq.refl lhs`; checking the reflexivity proof alone would not check `rhs`.
This still trusts the imported environment; it is not independent kernel replay. -/
elab "audit_protocol_identity" : command => do
  liftTermElabM do
    let lhs := Lean.mkConst `Consensus.Challenge.submission
    let rhs := Lean.mkConst `ConsensusCandidate.protocol
    unless ← isDefEq lhs rhs do
      throwError "certified submission differs from exported protocol"
    let equality ← mkEq lhs rhs
    let proof ← mkEqRefl lhs
    checkWithKernel (mkApp (mkLambda `h BinderInfo.default equality (mkBVar 0)) proof)
  logInfo "audited certified/exported protocol identity"

/-- The module that declares `name`, if it is imported. -/
private def moduleOf (env : Environment) (name : Name) : Option Name :=
  (env.getModuleIdxFor? name).bind fun idx => env.header.moduleNames[idx.toNat]?

/-- The term that `sim_session_new` must run: the runtime's session constructor applied to the
root protocol that `audit_protocol_identity` binds to the certificate, and the five parameters
of the scenario. The sixth argument, the seed, is unused. -/
def expectedBinding : Expr × Expr :=
  let word := Lean.mkConst ``UInt64
  let params := #[`n, `q, `w, `m, `samples, `seed]
  let call := mkAppN (Lean.mkConst `ConsensusSim.Runtime.sessionOf)
    #[Lean.mkConst `ConsensusCandidate.protocol, mkBVar 5, mkBVar 4, mkBVar 3, mkBVar 2, mkBVar 1]
  (params.foldr (fun x body => mkForall x BinderInfo.default word body)
      (Lean.mkConst `ConsensusSim.Runtime.Session),
    params.foldr (fun x body => mkLambda x BinderInfo.default word body) call)

/-- `ConsensusSim.Adapter.sessionNew` is declared by the module `ConsensusSim.Adapter`,
exported as `sim_session_new`, a safe definition, and its type and value are exactly
`expectedBinding` (up to the names of bound variables). -/
elab "audit_adapter_binding" : command => do
  let env ← getEnv
  let binding := `ConsensusSim.Adapter.sessionNew
  let some info := env.find? binding
    | throwError "missing adapter binding {binding}"
  unless moduleOf env binding == some `ConsensusSim.Adapter do
    throwError "{binding} is not declared by the module ConsensusSim.Adapter"
  unless getExportNameFor? env binding == some `sim_session_new do
    throwError "{binding} is not exported as sim_session_new"
  let .defnInfo d := info
    | throwError "{binding} is not a definition"
  unless d.levelParams.isEmpty && d.safety == .safe do
    throwError "{binding} has universe parameters or is not a safe definition"
  let (type, value) := expectedBinding
  unless d.type == type do
    throwError "the adapter binding has the type{indentExpr d.type}\nrequired:{indentExpr type}"
  unless d.value == value do
    throwError "the adapter binding is{indentExpr d.value}\nrequired:{indentExpr value}"
  logInfo "audited adapter binding sim_session_new"

/-- Organizer namespaces in which candidate modules may not declare anything. -/
def organizerNamespaces : Array Name := #[`Consensus, `ConsensusSim]

/-- The exceptions: the required exports and the declarations Lean generates under them. -/
def candidateExports : Array Name := #[`Consensus.Challenge.submission, `Consensus.Challenge.certificate]

/-- The modules of a submission: `Solution` and every `ConsensusCandidate.*` module. -/
def isCandidateModule (module : Name) : Bool :=
  module == `Solution || module.getRoot == `ConsensusCandidate

/-- No candidate module declares a name in an organizer namespace, other than the required
exports and what Lean generates under them, and the reserved names (such as equation lemmas)
that Lean realizes for organizer declarations. Private and hygienic names count by their
user-facing name. -/
elab "audit_organizer_namespaces" : command => do
  let env ← getEnv
  let mut candidates : Nat := 0
  for module in env.header.moduleNames, data in env.header.moduleData do
    unless isCandidateModule module do continue
    candidates := candidates + 1
    for name in data.constNames do
      let user := privateToUserName name.eraseMacroScopes
      unless organizerNamespaces.contains user.getRoot do continue
      if candidateExports.any (·.isPrefixOf user) || isReservedName env name then continue
      throwError "candidate module {module} declares {user} in an organizer namespace"
  if candidates == 0 then
    throwError "no candidate module is imported"
  logInfo m!"audited organizer namespaces of {candidates} candidate modules"

/-! ### Executable closure

The simulator runs the C that the compiler emits for the protocol. That code agrees with the
certified kernel term to the extent that the compiler and runtime are correct, except where a
function's compiled code does not come from its own kernel definition: an `@[extern]`
implementation in C, an `@[implemented_by]` replacement, an `unsafe` definition (which the
kernel does not check), an `opaque` constant with an implementation, or a value computed by an
`[init]` function when the program starts. `audit_executable_closure` finds every such
primitive in the compiled code reachable from the 17 functions of the simulator ABI and
accepts only the reviewed primitives of `reviewedPrimitives`. -/

/-- The functions of the simulator ABI, the roots of the executable closure. -/
def abiEntryPoints : Array Name :=
  #[`ConsensusSim.Adapter.sessionNew] ++
    #[`nodeInit, `addValidVote, `propose, `handleMsg, `localStep, `send, `asksActivate, `asksDeal,
      `asksReconstruct, `asksCallEval, `crhCallEval, `asksDelivDeal, `asksDelivEval, `crhDelivEval,
      `tryReturn, `markReturned].map (`ConsensusSim.Runtime ++ ·)

/-- How a function of the closure gets its compiled code, when not from its own kernel
definition. -/
inductive PrimitiveKind where
  | extern | implementedBy | unsafeDef | opaqueImpl | initValue
  deriving BEq, Inhabited

def PrimitiveKind.describe : PrimitiveKind → String
  | .extern => "external implementation"
  | .implementedBy => "implemented_by replacement"
  | .unsafeDef => "unsafe definition"
  | .opaqueImpl => "opaque implementation"
  | .initValue => "value computed at initialization"

/-- The functions that a compiled body calls or partially applies. -/
private partial def calledFunctions : IR.FnBody → Array Name → Array Name
  | .vdecl _ _ e b, acc =>
    let acc := match e with
      | .fap f _ | .pap f _ => acc.push f
      | _ => acc
    calledFunctions b acc
  | .jdecl _ _ v b, acc => calledFunctions b (calledFunctions v acc)
  | .case _ _ _ alts, acc => alts.foldl (fun acc alt => calledFunctions alt.body acc) acc
  | b, acc => if b.isTerminal then acc else calledFunctions b.body acc

/-- The kernel constant whose definition a compiled function comes from: the function itself,
or the nearest prefix of an auxiliary name such as `f._lambda_1`, `f._closed_2` or
`f._at_.g._spec_3`. -/
private partial def baseConstant (env : Environment) (name : Name) : Name :=
  if env.contains name || name.isAnonymous then name else baseConstant env name.getPrefix

/-- Every compiled function reachable from `roots`, with the function that first reached it,
in the order found. A function without compiled code is reported as missing. -/
private def executableClosure (env : Environment) (roots : Array Name) :
    Array (Name × Name) × Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut order : Array (Name × Name) := #[]
  let mut missing : Array Name := #[]
  let mut pending : List (Name × Name) := roots.toList.map (·, Name.anonymous)
  while true do
    match pending with
    | [] => break
    | (name, parent) :: rest =>
      pending := rest
      if seen.contains name then continue
      seen := seen.insert name
      order := order.push (name, parent)
      if let some initFn := getInitFnNameFor? env name then
        pending := (initFn, name) :: pending
      match IR.findEnvDecl env name with
      | some (.fdecl (body := body) ..) =>
        pending := (calledFunctions body #[]).toList.map (·, name) ++ pending
      | some (.extern ..) => pure ()
      | none => missing := missing.push name
  return (order, missing)

/-- The primitive kind of a constant of the kernel closure, if its compiled code is not compiled
from its own kernel definition. -/
private def kernelPrimitiveKind (env : Environment) (name : Name) : Option PrimitiveKind :=
  if (Compiler.getImplementedBy? env name).isSome then some .implementedBy
  else if isExtern env name then some .extern
  else if hasInitAttr env name then some .initValue
  else match env.find? name with
    | some (.opaqueInfo _) => some .opaqueImpl
    | some info => if info.isUnsafe then some .unsafeDef else none
    | none => none

/-- Every constant that the kernel definitions of `roots` reference, transitively through the
values of definitions. Compiled code is generated from these values, and the compiler may inline
a function whose code then appears in no compiled function of its own, so this
over-approximation also finds a replaced or external function used only through inlined code.
Theorems, types and constructors are not entered, nor primitives: a primitive is checked by its
name, and its implementation is what was reviewed. -/
private def kernelClosure (env : Environment) (roots : Array Name) : Array (Name × Name) := Id.run do
  let mut seen : NameSet := {}
  let mut order : Array (Name × Name) := #[]
  let mut pending : List (Name × Name) := roots.toList.map (·, Name.anonymous)
  while true do
    match pending with
    | [] => break
    | (name, parent) :: rest =>
      pending := rest
      if seen.contains name then continue
      seen := seen.insert name
      order := order.push (name, parent)
      let value? := match env.find? name with
        | some (.defnInfo v) => if (kernelPrimitiveKind env name).isNone then some v.value else none
        | _ => none
      if let some value := value? then
        pending := value.getUsedConstants.toList.map (·, name) ++ pending
  return order

/-- `implemented_by` replacements of all imported modules: implementation ↦ replaced function. -/
private def implementations (env : Environment) : NameMap Name := Id.run do
  let mut map : NameMap Name := {}
  for idx in [0:env.header.moduleNames.size] do
    for (decl, impl) in Compiler.implementedByAttr.ext.getModuleEntries env idx do
      map := map.insert impl decl
  return map

/-- The primitive kind of a compiled function, if its code is not compiled from its own kernel
definition, with the constant that the primitive provides. -/
private def primitiveKind (env : Environment) (impls : NameMap Name) (name : Name) :
    Option (PrimitiveKind × Name) :=
  let base := baseConstant env name
  if let some (.extern ..) := IR.findEnvDecl env name then some (.extern, base)
  else if let some replaced := impls.find? base then some (.implementedBy, replaced)
  else if hasInitAttr env base || (getInitFnNameFor? env name).isSome then some (.initValue, base)
  else match env.find? base with
    | some info =>
      if info.isUnsafe then some (.unsafeDef, base)
      else if info matches .opaqueInfo _ then some (.opaqueImpl, base)
      else none
    | none => none

/-- Namespaces whose primitives in the Lean toolchain's core library `Init` were reviewed:
operations on numbers, characters, Booleans, arrays, byte arrays, lists, options and strings.
They are functions of their arguments; their compiled implementations are part of the Lean
runtime. `IO`, `ST`, `BaseIO`, `EIO`, `Task`, `Thunk`, `Float` and every other namespace are
not reviewed. See `docs/grader.md#executable-primitives`. -/
def reviewedNamespaces : Array Name :=
  #[`Nat, `Int, `UInt8, `UInt16, `UInt32, `UInt64, `USize, `Fin, `Char, `Bool,
    `Array, `Subarray, `ByteArray, `List, `Option, `String, `Substring]

/-- Reviewed primitives outside those namespaces: `panicCore`, which ends the node's process
where the kernel term returns `default`; the word size of the platform; and `mixHash`, which
combines two hashes. -/
def reviewedConstants : Array Name := #[`panicCore, `System.Platform.getNumBits, `mixHash]

/-- The module that declares `name`, or `none` for the current file. -/
private def moduleName? (env : Environment) (name : Name) : Option Name :=
  (env.getModuleIdxFor? name).bind fun idx => env.header.moduleNames[idx.toNat]?

/-- A reviewed primitive is declared by a module of `Init` and is one of `reviewedConstants`
or in one of `reviewedNamespaces`; private names count by their user-facing name. -/
def isReviewedPrimitive (env : Environment) (name : Name) : Bool :=
  let user := privateToUserName name
  (moduleName? env name).any (·.getRoot == `Init) &&
    (reviewedConstants.contains user || reviewedNamespaces.contains user.getRoot)

/-- Every compiled function reachable from the simulator ABI has compiled code, and every one
whose code does not come from its own kernel definition is a reviewed primitive. No candidate
module declares an initializer: code that would run when the node's program starts. -/
def auditExecutableClosure (additionalRoots : Array Name := #[]) : CoreM Unit := do
  let env ← getEnv
  for module in env.header.moduleNames, data in env.header.moduleData do
    unless isCandidateModule module do continue
    for name in data.constNames do
      if (getInitFnNameFor? env name).isSome || isIOUnitInitFn env name then
        throwError "candidate module {module} declares the initializer {privateToUserName name}"
  let (closure, missing) := executableClosure env (abiEntryPoints ++ additionalRoots)
  unless missing.isEmpty do
    throwError "no compiled code for {missing} in the executable closure of the simulator ABI"
  let impls := implementations env
  let mut primitives : NameSet := {}
  let mut rejected : Array MessageData := #[]
  let mut found : Array (PrimitiveKind × Name × Name) := #[]
  for (name, parent) in closure do
    if let some (kind, provided) := primitiveKind env impls name then
      found := found.push (kind, provided, parent)
  let kernel := kernelClosure env (closure.map fun (name, _) => baseConstant env name)
  for (name, parent) in kernel do
    if let some kind := kernelPrimitiveKind env name then
      found := found.push (kind, name, parent)
  for (kind, provided, parent) in found do
    if primitives.contains provided then continue
    primitives := primitives.insert provided
    unless isReviewedPrimitive env provided do
      let module := (moduleName? env provided).getD `unknown
      rejected := rejected.push m!"{provided} ({kind.describe}, module {module}), reached from {parent}"
  unless rejected.isEmpty do
    throwError m!"unreviewed primitives in the executable closure of the simulator ABI:{indentD (MessageData.joinSep rejected.toList Format.line)}"
  logInfo m!"audited executable closure of the simulator ABI: {closure.size} compiled functions, {kernel.size} kernel constants, {primitives.size} reviewed primitives"

elab "audit_executable_closure" : command => do
  liftCoreM (auditExecutableClosure #[])

/-- Additional acceptance gate on a declaration-only replay environment. This does
not use candidate extension state or IR and does not assert extraction equivalence. -/
def auditReplayedRoots : MetaM Unit := do
  let mut axioms : NameSet := {}
  for (name, expected) in requiredDeclarations do
    let some info := (← getEnv).find? name
      | throwError "missing required declaration {name}"
    unless info.levelParams.isEmpty do
      throwError "unexpected universe parameters on {name}"
    checkWithKernel (mkApp (mkLambda `h BinderInfo.default expected (mkBVar 0)) (Lean.mkConst name))
    for ax in ← auditAxioms name do
      axioms := axioms.insert ax
  logInfo m!"audited required declarations {requiredDeclarations.map (·.1)}; axioms: {axioms.toArray.qsort Name.lt}"
  let lhs := Lean.mkConst `Consensus.Challenge.submission
  let rhs := Lean.mkConst `ConsensusCandidate.protocol
  let equality ← mkEq lhs rhs
  let proof ← mkEqRefl lhs
  checkWithKernel (mkApp (mkLambda `h BinderInfo.default equality (mkBVar 0)) proof)
  logInfo "audited certified/exported protocol identity"

/-- Namespace checks over explicit module ownership supplied by the replay reader.
No candidate module extension is imported to establish ownership. -/
def auditReplayedNamespace (env : Environment) (module name : Name) : Except String Unit := do
  let user := privateToUserName name.eraseMacroScopes
  if organizerNamespaces.contains user.getRoot &&
      !(candidateExports.any (·.isPrefixOf user)) && !isReservedName env name then
    throw s!"candidate module {module} declares {user} in an organizer namespace"

end Consensus.Verifier
