import LeanNative.Semantics.HeapAndPrim

/-!
# Mutant-Refutation Vectors for the Guard Surface (`LeanNative.Proofs.Passes.GuardVectorProofs`)

Mutant-refutation vectors for the guard surface (LN-A5): each planted mutant agrees with the
reference on a friendly input, differs at a concrete witness, and the full evaluator refutes it —
every conjunct closed by `decide`.
-/

namespace LeanNative.Proofs.Passes

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics

/-! ## 1. OR-weakened conjunction -/

/-- Weakened conjunction checker: evaluates both conjuncts but joins them with `||` instead of
    `&&`, so a single true conjunct is enough to pass. -/
def orConj (g1 g2 : GuardCond) (env : VarEnv) (h : Heap) : Option Bool :=
  match evalGuard g1 env h, evalGuard g2 env h with
  | some a, some b => some (a || b)
  | _, _ => none

/-- Left conjunct of the concrete witness: `v0 <ᵤ v1` at `.i64`. -/
def conjLeft : GuardCond := .wordUlt .i64 0 1

/-- Right conjunct of the concrete witness: `v2 = v3` at `.i64`. -/
def conjRight : GuardCond := .wordEq .i64 2 3

/-- Both conjuncts true: `0 ↦ 1`, `1 ↦ 2`, `2 ↦ 5`, `3 ↦ 5`. -/
def conjEnvBoth : VarEnv :=
  [(0, .word .i64 1#64), (1, .word .i64 2#64), (2, .word .i64 5#64), (3, .word .i64 5#64)]

/-- Left true, right false: rebinding `3 ↦ 6` makes `v2 = v3` false. -/
def conjEnvRightFalse : VarEnv :=
  [(0, .word .i64 1#64), (1, .word .i64 2#64), (2, .word .i64 5#64), (3, .word .i64 6#64)]

/-- The OR-weakened mutant agrees with `evalGuard` while both conjuncts hold, answers
    `some true` at the divergence witness, and the reference evaluator rejects that witness. -/
theorem orConj_refuted :
    orConj conjLeft conjRight conjEnvBoth {} =
      evalGuard (.conj conjLeft conjRight) conjEnvBoth {} ∧
    orConj conjLeft conjRight conjEnvRightFalse {} = some true ∧
    evalGuard (.conj conjLeft conjRight) conjEnvRightFalse {} = some false :=
  ⟨by decide, by decide, by decide⟩

/-! ## 2. Lax unique-object guard -/

/-- Mutant that treats every evaluable object operand as uniquely referenced: it runs the real
    uniqueness guard but forces the answer to `true` whenever evaluation succeeds. -/
def laxUniqueGuard (v : VarId) (env : VarEnv) (h : Heap) : Option Bool :=
  match evalGuard (.isUniqueObj v) env h with
  | some _ => some true
  | none => none

/-- One live cell at address 0 with `rc = 1`. -/
def uniqueHeapRc1 : Heap :=
  { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := [] })], nextAddr := 1 }

/-- The same cell after one reference-count increment (`rc = 2`): the shared divergence witness. -/
def uniqueHeapRc2 : Heap :=
  { cells := [(0, { rc := 2, tag := 0, objs := [], scalars := [] })], nextAddr := 1 }

/-- Variable 0 bound to the pointer at address 0. -/
def uniqueEnv : VarEnv := [(0, .ptr 0)]

/-- `heapRcInc` is exactly the step between the two heap literals (`rc 1 → rc 2`). -/
theorem uniqueHeapRc2_eq_rcInc : heapRcInc uniqueHeapRc1 (.ptr 0) 1 = some uniqueHeapRc2 := by
  decide

/-- The lax-unique mutant agrees with `evalGuard (.isUniqueObj 0)` on the `rc = 1` cell,
    answers `some true` on the shared `rc = 2` cell, and the reference evaluator rejects it there. -/
theorem laxUniqueGuard_refuted :
    laxUniqueGuard 0 uniqueEnv uniqueHeapRc1 = evalGuard (.isUniqueObj 0) uniqueEnv uniqueHeapRc1 ∧
    laxUniqueGuard 0 uniqueEnv uniqueHeapRc2 = some true ∧
    evalGuard (.isUniqueObj 0) uniqueEnv uniqueHeapRc2 = some false :=
  ⟨by decide, by decide, by decide⟩

/-! ## 3. Zero-extension in place of sign-extension -/

/-- Mutant conversion that zero-extends where the reference sign-extends. -/
def zextAsSext (args : List Val) (h : Heap) : Option Val :=
  evalPrimOp (.zext .i8 .i64) args h

/-- The zext-for-sext mutant agrees with the reference on a non-negative byte (`0x01`), answers
    `0xFF` at the `0xFF` witness, and the reference sign-fills the same witness to the maximum
    64-bit word. -/
theorem zextAsSext_refuted :
    zextAsSext [.word .i8 0x01#64] {} = evalPrimOp (.sext .i8 .i64) [.word .i8 0x01#64] {} ∧
    zextAsSext [.word .i8 0xFF#64] {} = some (.word .i64 0xFF#64) ∧
    evalPrimOp (.sext .i8 .i64) [.word .i8 0xFF#64] {} = some (.word .i64 0xFFFFFFFFFFFFFFFF#64) :=
  ⟨by decide, by decide, by decide⟩

end LeanNative.Proofs.Passes
