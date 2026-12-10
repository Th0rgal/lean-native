import LeanNative.IR.Types

/-!
# SIMD Lane Choice (`LeanNative.Backend.SimdChoose`)

Step 1 of the SIMD shape only: the arithmetic of *when* a vector op is worth
emitting, and branch-free lane helpers for a future F2Simd-shaped lowering.
This module emits nothing.
-/

namespace LeanNative.Backend.SimdChoose

open LeanNative.IR

/-- Scalar ops saved by running `ops` operations in groups of `n` lanes: one
vector op replaces `n` scalar ops, saving `n - 1` per op. -/
def expectedPayoff (ops n : Nat) : Nat := ops * (n - 1)

/-- First saturation-bounded prefix count whose payoff reaches `threshold`,
or `saturation` when no prefix does. The search stops at `saturation`. -/
def chooseLanes (saturation threshold count lanes : Nat) : Nat :=
  if saturation ≤ count then saturation
  else if threshold ≤ expectedPayoff count lanes then count
  else chooseLanes saturation threshold (count + 1) lanes
termination_by saturation - count

theorem simdChoice_le_saturation (saturation threshold count lanes : Nat) :
    chooseLanes saturation threshold count lanes ≤ saturation := by
  unfold chooseLanes
  split
  · exact Nat.le_refl _
  · split
    · omega
    · exact simdChoice_le_saturation saturation threshold (count + 1) lanes
termination_by saturation - count

theorem simdPayoff_mono_ops {ops₁ ops₂ n : Nat} (h : ops₁ ≤ ops₂) :
    expectedPayoff ops₁ n ≤ expectedPayoff ops₂ n :=
  Nat.mul_le_mul_right _ h

/-- Broadcast `v` to every lane (total, branch-free over lane lists). -/
def splat (v : BitVec 64) (n : Nat) : List (BitVec 64) := List.replicate n v

/-- `Bool`-indexed lane choice: `select true = xs`, `select false = ys`.
Evaluated without a runtime branch on the lane payload. -/
def select (b : Bool) (xs ys : List (BitVec 64)) : List (BitVec 64) :=
  cond b xs ys

/-- Swap the two halves of a lane list. -/
def swap (xs : List (BitVec 64)) : List (BitVec 64) :=
  xs.drop (xs.length / 2) ++ xs.take (xs.length / 2)

/-- Decidable branch-free check: `mask` is the byte-reverse permutation at
every 16-byte alignment (`vpshufb` bswap control), so an emitter can select
the bswap sequence without branching. -/
def select_bswap_vpshufb (mask : List Nat) : Bool :=
  mask.length % 16 == 0 &&
  (List.range mask.length).all fun i => mask.getD i 0 == (i / 16 * 16 + (15 - i % 16))

end LeanNative.Backend.SimdChoose
