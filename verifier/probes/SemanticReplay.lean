import Replay

/-! Authored fixture exercising the production checked-equality gate. Candidate
metadata/IR/unsafe bodies are never imported. Some tests intentionally bypass the
upstream source/namespace gates to exercise the downstream proof/collision checks. -/
open Lean Meta

unsafe def runSemanticProbe (input output : String) (applyPolicy : Bool) (filterName : String := "amber")
    (equalName : String := "cobalt") (trustedModule : String := "Init") : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let trusted ← importModules #[{module := trustedModule.toName}] {} 0 (loadExts := true)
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
  let env := (Environment.ofKernelEnv kernel).setMainModule `SemanticRebuilt
  let action : CoreM Unit := do
    discard <| Consensus.Verifier.preserveCandidateSharing constants
    let results ← if applyPolicy then MetaM.run' (Consensus.Verifier.installSemanticRewrites trusted constants) else pure #[]
    logInfo m!"REWRITES {Json.compress (toJson results)}"
    if applyPolicy && results.size != 3 then throwError "expected exactly three rewrites"
    -- Fixed organizer fixture entry points retain stable native names in both variants.
    for (root, target) in #[(`fixtureFilter, filterName.toName), (`fixtureEqual, equalName.toName)] do
      let d ← getConstInfoDefn target
      addDecl (.defnDecl {
        name := root
        levelParams := d.levelParams
        type := d.type
        value := mkConst target (d.levelParams.map Level.param)
        hints := .opaque
        safety := .safe})
      Compiler.nospecializeAttr.setTag root
    for root in #[`fixtureFilter, `fixtureEqual] do
      discard <| Consensus.Verifier.compileReplayedClosure root
    IO.FS.writeFile output (← Compiler.LCNF.emitC `SemanticRebuilt)
  let (_, state) ← action.toIO
    {fileName := "<semantic-fixture>", fileMap := default,
      options := maxRecDepth.set (maxHeartbeats.set {} 2000000) 10000} {env}
  for message in state.messages.toList do IO.println (← message.toString)
  if state.messages.hasErrors then throw <| IO.userError "semantic fixture failed"
  discard <| pure parts.size
