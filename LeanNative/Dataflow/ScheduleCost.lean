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

private def profitable (h : HardwareProfile) (n w largest : Nat) : Bool :=
  let work := n * h.elemCostNs
  n > 4096 &&
    largest * h.elemCostNs + (w - 1) * h.spawnOverheadNs < work

def forkChunks (h : HardwareProfile) (n w : Nat) : Bool :=
  (forkPolicy h w 0 n).allows h (n / w) && profitable h n w ((n + w - 1) / w)

/-- Each phase dispatches all but the caller's chunk. Between the totals
and local scans, twoPhaseScan scans one total per worker in order. -/
def forkScan (h : HardwareProfile) (n w : Nat) : Bool :=
  let largest := (n + w - 1) / w
  let phase := largest * h.elemCostNs + (w - 1) * h.spawnOverheadNs
  (forkPolicy h w 0 n).allows h (n / w) && n > 4096 &&
    2 * phase + w * h.elemCostNs < n * h.elemCostNs

/-- A core processes whole elements, including the last partial wave. -/
def gpuCostNs (h : HardwareProfile) (n : Nat) : Nat :=
  ((n + h.gpuCores - 1) / h.gpuCores) * h.elemCostNs + h.spawnOverheadNs

/-- Largest power of two strictly below n, for n ≥ 2. -/
def canonicalSplit (n : Nat) := 2 ^ (n - 1).log2

/-- Smallest subtree assigned to one worker. Below that frontier the
canonical fold keeps splitting inline. Fail closed if a budget cannot split. -/
def treeQuantum : Nat → Nat → Nat → Nat
  | 0, w, n => if w = 1 then n else 0
  | d+1, w, n =>
    if w = 1 then n else if w < 2 || n < 2 then 0 else
    let k := canonicalSplit n
    min (treeQuantum d (w / 2) k) (treeQuantum d (w - w / 2) (n - k))

/-- Maximum job on the same worker frontier as treeQuantum. A one-worker
subtree counts in full, even when its arithmetic leaves are singletons. -/
def treeLargest : Nat → Nat → Nat → Nat
  | 0, _, n => n
  | d+1, w, n =>
    if w < 2 || n < 2 then n else
    let k := canonicalSplit n
    max (treeLargest d (w / 2) k) (treeLargest d (w - w / 2) (n - k))

def forkTree (h : HardwareProfile) (n w : Nat) : Bool :=
  let q := treeQuantum 64 w n
  (forkPolicy h w q q).allows h q && profitable h n w (treeLargest 64 w n)

end LeanNative.Dataflow
