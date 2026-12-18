import LeanNative.Dataflow.Hardware

namespace LeanNative.Dataflow

inductive ForkPolicy where
  | Inline | Guarded | Always
  deriving DecidableEq, Repr

def tauForkNs (h : HardwareProfile) := max 30000 h.spawnOverheadNs

/-- Minimum work per worker, rounded up. Zero-cost work is handled by Inline. -/
def crossElements (h : HardwareProfile) :=
  (tauForkNs h + h.elemCostNs - 1) / h.elemCostNs

/-- Bounds are on the smallest independent job. Unknown lower bounds need
a runtime guard. Always requires a statically sufficient lower bound. -/
def forkPolicy (h : HardwareProfile) (workers lo hi : Nat) : ForkPolicy :=
  if workers < 2 || workers > h.cpuCores || h.elemCostNs == 0 ||
      hi < crossElements h || hi < lo then .Inline
  else if crossElements h ≤ lo then .Always
  else .Guarded

def ForkPolicy.allows (h : HardwareProfile) (actual : Nat) : ForkPolicy → Bool
  | .Inline => false
  | .Guarded => decide (crossElements h ≤ actual)
  | .Always => true

def forkChunks (h : HardwareProfile) (n w : Nat) : Bool :=
  let work := n * h.elemCostNs
  n > 4096 && (forkPolicy h w 0 n).allows h (n / w) &&
    (work + w - 1) / w + (w - 1) * h.spawnOverheadNs < work

/-- Largest power of two strictly below n, for n ≥ 2. -/
def canonicalSplit (n : Nat) := 2 ^ (n - 1).log2

end LeanNative.Dataflow
