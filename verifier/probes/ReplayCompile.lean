import Lean
import Lean.Replay
import Lean.Compiler.LCNF.EmitC

/-! Prototype of declaration-only replay and compilation. Candidate module data is
read, never imported. Its persistent extension entries and IR are not consumed. -/
open Lean

unsafe def main (args : List String) : IO UInt32 := do
  let [input, output] := args |
    throw <| IO.userError "usage: Replay candidate.olean output.c"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let trusted ← importModules #[{ module := `Init }] {} 0 (loadExts := true)
  let file : System.FilePath := input
  let mut files := #[file]
  for level in #[OLeanLevel.server, OLeanLevel.private] do
    let path := level.adjustFileName file
    if ← path.pathExists then files := files.push path
  let parts ← readModuleDataParts files
  if h : parts.size = 0 then throw <| IO.userError "empty module data" else
  let data := parts[parts.size-1].1
  let mut constants := {}
  for name in data.constNames, ci in data.constants do
    if trusted.contains name then throw <| IO.userError s!"trusted collision: {name}"
    if ci.isUnsafe || ci.isPartial then continue
    if ci matches .axiomInfo _ then throw <| IO.userError s!"candidate axiom: {name}"
    constants := constants.insert name ci
  let kernel ← trusted.toKernelEnv.replay constants
  let env := (Environment.ofKernelEnv kernel).setMainModule `ReplayCandidate
  let action : CoreM Unit := do
    for name in data.constNames do
      if let some (.inductInfo _) := constants[name]? then Compiler.compile #[name]
    Compiler.compile (data.constNames.filter fun name =>
      match constants[name]? with
      | some (.defnInfo _) => true
      | _ => false)
    let code ← Compiler.LCNF.emitC `ReplayCandidate
    IO.FS.writeFile output code
  let (_, state) ← action.toIO
    { fileName := "<replay>", fileMap := default
      options := maxHeartbeats.set {} 4000000 } { env }
  for message in state.messages.toList do IO.println (← message.toString)
  if state.messages.hasErrors then return 1
  IO.println s!"replayed and compiled {data.constNames.size} declarations"
  return 0
