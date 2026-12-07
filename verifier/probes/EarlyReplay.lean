import Replay
open Lean Meta

unsafe def runEarlyFixture (args : List String) : IO UInt32 := do
  let (input, output, mode, trustedModule) ← match args with
    | [input, output, mode] => pure (input, output, mode, `FixtureTrusted)
    | [input, output, mode, trustedModule] => pure (input, output, mode, trustedModule.toName)
    | _ => throw <| IO.userError "input output mode [trustedModule]"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let trusted ← importModules #[{module := trustedModule}] {} 0 (loadExts := true)
  let file : System.FilePath := input
  let mut files := #[file]
  for level in #[OLeanLevel.server, OLeanLevel.private] do
    let path := level.adjustFileName file
    if ← path.pathExists then files := files.push path
  let parts ← readModuleDataParts files
  if h : parts.size = 0 then throw <| IO.userError "empty fixture" else
  let data := parts[parts.size-1].1
  let mut constants := {}
  for ci in data.constants do
    if trusted.contains ci.name then throw <| IO.userError s!"collision {ci.name}"
    if ci.isUnsafe || ci.isPartial then continue
    constants := constants.insert ci.name ci
  let kernel ← trusted.toKernelEnv.replay constants
  let env := (Environment.ofKernelEnv kernel).setMainModule `EarlyRebuilt
  let action : CoreM Unit := do
    discard <| Consensus.Verifier.preserveCandidateSharing constants
    if mode.startsWith "guard-" && mode != "guard-primitive" then
      MetaM.run' do
        let target := if mode == "guard-universe" then `universal else
          if mode == "guard-constructor-universe" then `universeConstructor else `amber
        let some (.defnInfo d) := constants[target]? | throwError "missing guard fixture"
        let some p ← Consensus.Verifier.EarlyReturn.propose trusted d | throwError "missing guard proposal"
        if mode == "guard-collision" then
          let name := `Consensus.Verifier.EarlyReturn.amber.replacement._unsafe_rec
          addDecl (.defnDecl {
            name
            levelParams := []
            type := mkConst ``Nat
            value := mkNatLit 0
            safety := .safe
            hints := .opaque})
          discard <| Consensus.Verifier.EarlyReturn.install p
        else if mode == "guard-equation" then
          discard <| Consensus.Verifier.EarlyReturn.install {p with nilProof := p.consProof}
        else if mode == "guard-cons-equation" then
          discard <| Consensus.Verifier.EarlyReturn.install {p with consProof := p.nilProof}
        else if mode == "guard-replacement" then
          let value ← forallTelescope p.type fun xs _ => mkLambdaFVars xs (mkNatLit 0)
          discard <| Consensus.Verifier.EarlyReturn.install {p with value}
        else if mode == "guard-universe" || mode == "guard-constructor-universe" then
          discard <| Consensus.Verifier.EarlyReturn.install {p with levels := []}
        else throwError "unknown guard"
        throwError "negative guard unexpectedly accepted"
    let results ← if mode == "policy" then
      MetaM.run' (Consensus.Verifier.EarlyReturn.installAll trusted constants) else pure #[]
    logInfo m!"REWRITES {Json.compress (toJson results)}"
    let renamed := constants.contains `umber
    -- Rebuild layouts and validate only canonical casesOn bodies, as production does.
    let mut inds := #[]
    for (name, ci) in constants.toArray.qsort (fun a b => Name.lt a.1 b.1) do
      if let .inductInfo ind := ci then
        inds := inds.push name
        unless ← MetaM.run' <| isPropFormerType ind.type do
          MetaM.run' do
            let expected ← ofExceptKernelException (mkCasesOnImp (← getEnv).toKernelEnv name)
            let .defnDecl expected := expected | throwError "expected canonical casesOn"
            let actual ← getConstInfoDefn expected.name
            unless actual.levelParams == expected.levelParams && actual.type == expected.type &&
                actual.value == expected.value do throwError "noncanonical fixture casesOn"
            modifyEnv fun env => markAuxRecursor env expected.name
    Compiler.compile inds
    for (root, original, renamedName) in #[(`fixtureAmber, `amber, `umber),
        (`fixtureCobalt, `cobalt, `ochre),
        (`fixtureIndigo, `indigo, `sienna),
        (`fixtureCoral, `coral, `teal),
        (`fixtureJade, `jade, `violet),
        (`fixtureSaffron, `saffron, `scarlet),
        (`fixturePearl, `pearl, `silver),
        (`fixtureTrailing, `trailingMajor, `trailingRenamed),
        (`fixtureChartreuse, `chartreuse, `vermillion)] do
      let target := if renamed then renamedName else original
      let d ← getConstInfoDefn target
      addDecl (.defnDecl {
        name := root
        levelParams := d.levelParams
        type := d.type
        value := mkConst target (d.levelParams.map Level.param)
        safety := .safe
        hints := .opaque})
      Compiler.nospecializeAttr.setTag root
      discard <| Consensus.Verifier.compileReplayedClosure root
    -- Unit-only safe aliases satisfy the fixed root names of the actual production
    -- IR gate. They do not claim to implement/test the simulator ABI or its binding.
    let fixture ← getConstInfoDefn `fixtureAmber
    for name in Consensus.Verifier.abiEntryPoints do
      addDecl (.defnDecl {
        name
        levelParams := fixture.levelParams
        type := fixture.type
        value := mkConst fixture.name
        safety := .safe
        hints := .opaque})
      Compiler.nospecializeAttr.setTag name
      Compiler.compile #[name]
    if mode == "guard-primitive" then
      let name := `unreachableUncheckedFixture
      addDecl (.defnDecl {
        name
        levelParams := []
        type := mkConst ``Nat
        value := mkNatLit 0
        safety := .unsafe
        hints := .opaque})
      Compiler.compile #[name]
    let fresh ← Compiler.LCNF.getLocalImpureDecls
    Consensus.Verifier.auditExecutableClosure fresh
    logInfo m!"FULL-FRESH-IR {fresh.size}"
    if mode == "guard-primitive" then throwError "negative guard unexpectedly accepted"
    IO.FS.writeFile output (← Compiler.LCNF.emitC `EarlyRebuilt)
  let (_, state) ← action.toIO
    {fileName := "<early-return-fixture>", fileMap := default,
      options := maxRecDepth.set (maxHeartbeats.set {} 2000000) 10000} {env}
  for message in state.messages.toList do IO.println (← message.toString)
  if state.messages.hasErrors then throw <| IO.userError "early-return fixture failed"
  discard <| pure parts.size
  return 0
