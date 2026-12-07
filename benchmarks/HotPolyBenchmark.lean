/-!
# Canonical Hot-Cone Benchmark Fixture for `lean-native optimize`

Contains:
- `hotStep`: call-cone leaf multiplying by 8 (`* 8 -> <<< 3`), adding `0` (`+ 0 -> copy`),
  and double-XORing (`(z ^^^ k) ^^^ k -> copy z`).
- `hotCone`: calls `hotStep` inside an arithmetic cone, exercises all 4 default passes
  (`InlineCases`, `UnboxScalarTuple`, `PerceusReuse`, `WordPeephole`), and prints
  `"<work_units> <error_count> <digest>"` over 2,000,000 iterations for differential A/B equivalence.
-/

def hotStep (x k : UInt64) : UInt64 :=
  let a := x * 8
  let b := a + 0
  let c := b ^^^ k
  c ^^^ k

@[noinline] def hotCone (x k : UInt64) : UInt64 :=
  let s := hotStep x k
  (s * 4) + (x - x)

def runLoop : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n + 1, acc =>
    let next := hotCone (acc + n.toUInt64) 0x9E3779B97F4A7C15
    runLoop n (acc ^^^ next)

def main : IO Unit := do
  let iters : Nat := 2000000
  let digest := runLoop iters 1
  let errCount : Nat := if digest == 0 then 1 else 0
  IO.println s!"{iters} {errCount} {digest}"
