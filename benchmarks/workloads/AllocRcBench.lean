/-!
# Allocation and RC stress benchmark (`benchmarks/workloads/AllocRcBench.lean`)

Prints `"<work_units> <error_count> <digest>"`; `error_count` is `0` when the final digest
matches the reference value and `1` otherwise.

Each work unit constructs and consumes a Flag, a UInt64 pair or a Cell. The
noinline helpers keep the producer/consumer boundary visible to the Lean compiler.
At source level the pair suggests two scalar boxes and a tuple, while Flag and
Cell each suggest one record. These are estimates, not measured allocations.
The companion tests count static LNIR0 sites, including boxed wrappers that
direct calls may never execute.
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
    let f := mkFlag x
    stageFlag k (x + 1) (mixN acc (sumFlag f))

@[noinline] def mkPair (a b : UInt64) : UInt64 × UInt64 := (a, b)

@[noinline] def sumPair (p : UInt64 × UInt64) : UInt64 := p.1 + p.2

def stagePair (n : Nat) (x acc : UInt64) : UInt64 :=
  match n with
  | 0 => acc
  | k + 1 =>
    let p := mkPair x (x + 0x10001)
    stagePair k (x + 0x10001) (mixN acc (sumPair p))

inductive Cell where
  | mk : UInt64 → UInt64 → Cell

@[noinline] def mkCell (a b : UInt64) : Cell := Cell.mk a b

@[noinline] def sumCell (c : Cell) : UInt64 :=
  match c with
  | .mk a b => a + b

def stageCell (n : Nat) (x acc : UInt64) : UInt64 :=
  match n with
  | 0 => acc
  | k + 1 =>
    let c := mkCell x (x + k.toUInt64)
    stageCell k (x + 0x10001) (mixN acc (sumCell c))

def main : IO Unit := do
  let flagIters : Nat := 500000
  let pairIters : Nat := 500000
  let cellIters : Nat := 500000
  let a := stageFlag flagIters 1 0
  let b := stagePair pairIters 5 0
  let c := stageCell cellIters 0x9ABCDEF0 0
  let digest := mixN (mixN a b) c
  let workUnits := flagIters + pairIters + cellIters
  let errCount : Nat := if digest == 8005872901762873048 then 0 else 1
  IO.println s!"{workUnits} {errCount} {digest}"
