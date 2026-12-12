import LeanChecker

/- Replay a single named module with the same function used by leanchecker.
   Run one process per module to bound the number of open Mathlib imports. -/
#eval show IO Unit from do
  let some name ← IO.getEnv "A337121_REPLAY_MODULE"
    | throw <| IO.userError "Set A337121_REPLAY_MODULE to a compiled Lean module name."
  replayFromImports name.toName
  IO.println s!"replaying {name}"
