import LeanChecker

/- Replay a single named module with the same function used by leanchecker.
   Run one process per module to bound the number of open Mathlib imports. -/
#eval show IO Unit from do
  let some name ← IO.getEnv "FIXED_BLOCK_REPLAY_MODULE"
    | throw <| IO.userError "Set FIXED_BLOCK_REPLAY_MODULE to a compiled Lean module name."
  replayFromImports name.toName
  IO.println s!"replaying {name}"
