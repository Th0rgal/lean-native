/-!
# Allocation and RC stress benchmark (`benchmarks/workloads/AllocRcBench.lean`)

Prints `"<work_units> <error_count> <digest>"`; `error_count` is `0` when the final digest
matches the reference value and `1` otherwise.

- `hotStep` / `hotCone` / `runLoop` form the straight-line `i64` hot cone sampled by FastCheck
  (`WordPeephole` and the congruence DAG rewrite it).
- `stageFlag`, `stagePair` and `stageLoop` allocate a short-lived record, a flat `UInt32 × UInt32`
  pair and a `List.range` fold on every iteration, driving the `___boxed` re-box wrappers where
  `PerceusReuse` fuses `rcDec` + `alloc` into `.reuse`. They fold their checksums through `mixN`.
-/

def mixN (acc x : UInt64) : UInt64 :=
  (acc ^^^ (x + 0x9E3779B97F4A7C15)) * 0xBF58476D1CE4E5B9

structure Flag where
  tag : UInt32
  val : UInt64

@[noinline] def mkFlag (x : UInt64) : Flag :=
  if x % 2 == 0 then { tag := 1, val := x + 1 } else { tag := 2, val := x + 2 }

@[noinline] def sumFlag (f : Flag) : UInt64 := f.tag.toUInt64 + f.val

def stageFlag (n : Nat) (x acc : UInt64) : UInt64 :=
  match n with
  | 0 => acc
  | k + 1 =>
    let f := mkFlag (x + k.toUInt64)
    stageFlag k (x + 1) (mixN acc (sumFlag f))

@[noinline] def pairStep (x : UInt64) : UInt64 :=
  let p : UInt32 × UInt32 := (x.toUInt32, x.toUInt32 * 3 + 7)
  p.1.toUInt64 + p.2.toUInt64

def stagePair (n : Nat) (x acc : UInt64) : UInt64 :=
  match n with
  | 0 => acc
  | k + 1 => stagePair k (x + 0x10001) (mixN acc (pairStep x))

def stageLoop (n : Nat) (x acc : UInt64) : UInt64 :=
  match n with
  | 0 => acc
  | k + 1 =>
    let r := (List.range 4).foldl (fun a i => if i % 2 == 0 then mixN a x else a * 3 + x) acc
    stageLoop k (x + 0x10001) (r + 1)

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
  let flagIters : Nat := 6000
  let a := stageFlag flagIters 1 0
  let b := stagePair flagIters 5 0
  let c := stageLoop 800 0x9ABCDEF0 0
  let hotIters : Nat := 16000000
  let h := runLoop hotIters 1
  let digest := mixN (mixN (mixN a b) c) h
  let workUnits := flagIters * 2 + 800 + hotIters
  let errCount : Nat := if digest == 16837391766592355134 then 0 else 1
  IO.println s!"{workUnits} {errCount} {digest}"
