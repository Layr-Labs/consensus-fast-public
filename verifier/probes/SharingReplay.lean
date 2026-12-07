import Replay

/-! Uses the production policy on declaration-only replay of an authored fixture.
The fixture's extension entries, compiler IR and unsafe helpers are never loaded. -/
open Lean

unsafe def runSharingProbe (input output : String) (applyPolicy : Bool) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let trusted ← importModules #[{ module := `SharingTrusted }] {} 0 (loadExts := true)
  let file : System.FilePath := input
  let mut files := #[file]
  for level in #[OLeanLevel.server, OLeanLevel.private] do
    let path := level.adjustFileName file
    if ← path.pathExists then files := files.push path
  let parts ← readModuleDataParts files
  if h : parts.size = 0 then throw <| IO.userError "empty fixture data" else
  let data := parts[parts.size-1].1
  let mut constants := {}
  for ci in data.constants do
    if trusted.contains ci.name then throw <| IO.userError s!"fixture collision {ci.name}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError "unchecked fixture"
    constants := constants.insert ci.name ci
  let kernel ← trusted.toKernelEnv.replay constants
  let env := (Environment.ofKernelEnv kernel).setMainModule `SharingRebuilt
  let action : CoreM Unit := do
    if applyPolicy then
      let count ← Consensus.Verifier.preserveCandidateSharing constants
      unless count == 2 do throwError "expected two fixture definitions, got {count}"
    Compiler.compile #[`sharingRead, `sharingFactory]
    IO.FS.writeFile output (← Compiler.LCNF.emitC `SharingRebuilt)
  let (_, state) ← action.toIO
    { fileName := "<sharing-replay>", fileMap := default } { env }
  for message in state.messages.toList do IO.println (← message.toString)
  if state.messages.hasErrors then throw <| IO.userError "sharing fixture codegen failed"
  discard <| pure parts.size
