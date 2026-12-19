import LeanNative.Driver.CountdownBeforeLowering

open Lean LeanNative.Countdown BeforeLowering

-- A separate elaboration reuses the already initialized test header. No nested imports.
run_cmd do
  let initial ← getEnv
  let src := "def leaf (x : UInt64) := x * 8\n" ++
    "def loop : Nat → UInt64 → UInt64\n" ++
    "  | 0, a => a\n" ++
    "  | n+1, a => loop n (leaf a + n.toUInt64)\n"
  let observeFile := fun code => capture code "probe.lean" initial #[`loop]
  let some table ← observeFile src | throwError "expected observation"
  let (live, msgs) ← Lean.Elab.process src initial {} (some "probe.lean")
  if msgs.hasErrors then throwError "ordinary elaboration failed"
  unless (lookup live table `loop 0).isSome do throwError "snapshot mismatch"
  for bad in [#[], table ++ table, table.map fun s => { s with module := `Other }] do
    if (lookup live bad `loop 0).isSome then throwError "bad table accepted"
  if (lookup live table `loop 1).isSome || (lookup live table `leaf 0).isSome then
    throwError "wrong parameter accepted"
  let some unrelated ← observeFile (src ++ "def unrelated := 1\n") | throwError "unrelated edit"
  unless (lookup live unrelated `loop 0).isSome do throwError "unrelated declaration invalidated loop"
  let some mutated ← observeFile (src.replace "x * 8" "x * 9") | throwError "mutated helper"
  if (lookup live mutated `loop 0).isSome then throwError "stale dependency accepted"
  for bad in ["import Lean\n" ++ src, src ++ "#exit\n", src ++ "def broken :=\n"] do
    if (← observeFile bad).isSome then throwError "unsupported file accepted"
