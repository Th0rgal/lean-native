import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.Transform.WordPeephole
import LeanNative.Semantics.HeapAndPrim
import LeanNative.Semantics.OmniEval
import LeanNative.Semantics.Equiv

/-!
# Word peephole soundness, first slice (`LeanNative.Proofs.Passes.WordPeepholeSound`)

Mission `e3ec93f8-d9f3-4bc5-906c-5d7ed38017e1`.

## `exactPow2Shift?` / `litThenOp` — not proved (fallback)

The hardest rule was tried first and fails for `ScalarTy.i64`.
`evalPrimOp (.shl .i64)` shifts by `b &&& s.shiftMask64` (`63` for `i64`),
while `x * (1 <<< k)` is a full 64-bit product. Those agree only for `k < 63`.

Smallest counterexample: `k = 63`, `x = 1#64`.

* `exactPow2Shift? .i64 (1#64 <<< 63) = some 63`
  (`cc = 0x8000000000000000`, which is `(1#64) <<< 63`).
* `rewriteOp` therefore emits `litThenOp (word i64 63) (shl i64)`.
* `evalPrimOp (.mul .i64) [1, 1 <<< 63] = 1 <<< 63 = 0x8000000000000000`.
* `evalPrimOp (.shl .i64) [1, 63] = 1 <<< (63 &&& 63) = 1 <<< 0 = 1`.

So `x * 2^63 = x <<< 63` is false under `s.clamp` on `i64`, and
`litThenOp` stays out of the proved fragment. The same gap is `k = 64`
on a narrower type whose shift mask is not the width, but `63` is the
smallest `i64` witness.

## Proved fragment

`.lit` constant folding and `.op .copy` only, on `ScalarTy.i64`:
`x + 0`, `x - 0`, `x * 0`, `x * 1`, `x &&& 0`, `x ^^^ x`.
One positive trace: `add0Src` (add of literal `0`) is rewritten to `copy`
and the two programs are related by `RefinesOn`.
-/

namespace LeanNative.Proofs.Passes.WordPeepholeSound

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform.WordPeephole
open LeanNative.Semantics

private theorem scalarTy_beq_self (s : ScalarTy) : (s == s) = true := by
  cases s <;> rfl

private theorem clamp_i64 (x : BitVec 64) : ScalarTy.i64.clamp x = x := by
  change x &&& BitVec.allOnes 64 = x
  exact BitVec.and_allOnes

private theorem lookup_bind_ne (env : VarEnv) {x y : VarId} (hxy : x ≠ y) (v : Val) :
    (env.bind x v).lookup? y = env.lookup? y := by
  unfold VarEnv.bind VarEnv.lookup?
  have h1 : (x == y) = false := beq_false_of_ne hxy
  simp only [List.find?_cons, h1]
  congr 1
  induction env with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.filter_cons]
    by_cases hpx : p.1 == x
    · have hpne : (p.1 != x) = false := by simp [bne, hpx]
      have hpy : (p.1 == y) = false := by
        have : p.1 = x := eq_of_beq hpx
        rw [this]; exact h1
      simp [hpne, hpy, ih]
    · have hpne : (p.1 != x) = true := by simp [bne, hpx]
      simp only [hpne, List.find?_cons]
      cases hpy : p.1 == y <;> simp [hpy, ih]

private theorem i64_word (x : BitVec 64) (h : Heap) :
    evalPrimOp (.copy) [.word .i64 x] h = some (.word .i64 x) := by
  simp [evalPrimOp, valWellFormed]

/-- `x + 0` on `i64` evaluates as copying `x`. -/
theorem evalPrimOp_i64_add_zero (x : BitVec 64) (h : Heap) :
    evalPrimOp (.add .i64) [.word .i64 x, .word .i64 0#64] h =
      evalPrimOp .copy [.word .i64 x] h := by
  simp [evalPrimOp, scalarTy_beq_self, clamp_i64, valWellFormed, BitVec.add_zero]

/-- `x - 0` on `i64` evaluates as copying `x`. -/
theorem evalPrimOp_i64_sub_zero (x : BitVec 64) (h : Heap) :
    evalPrimOp (.sub .i64) [.word .i64 x, .word .i64 0#64] h =
      evalPrimOp .copy [.word .i64 x] h := by
  simp [evalPrimOp, scalarTy_beq_self, clamp_i64, valWellFormed, BitVec.sub_zero]

/-- `x * 0` on `i64` evaluates as the literal `0`. -/
theorem evalPrimOp_i64_mul_zero (x : BitVec 64) (h : Heap) :
    evalPrimOp (.mul .i64) [.word .i64 x, .word .i64 0#64] h =
      some (evalLit (.word .i64 0#64)) := by
  simp [evalPrimOp, evalLit, scalarTy_beq_self, clamp_i64, BitVec.mul_zero]

/-- `x * 1` on `i64` evaluates as copying `x`. -/
theorem evalPrimOp_i64_mul_one (x : BitVec 64) (h : Heap) :
    evalPrimOp (.mul .i64) [.word .i64 x, .word .i64 1#64] h =
      evalPrimOp .copy [.word .i64 x] h := by
  simp [evalPrimOp, scalarTy_beq_self, clamp_i64, valWellFormed, BitVec.mul_one]

/-- `x &&& 0` on `i64` evaluates as the literal `0`. -/
theorem evalPrimOp_i64_and_zero (x : BitVec 64) (h : Heap) :
    evalPrimOp (.band .i64) [.word .i64 x, .word .i64 0#64] h =
      some (evalLit (.word .i64 0#64)) := by
  simp [evalPrimOp, evalLit, scalarTy_beq_self, clamp_i64, BitVec.and_zero]

/-- `x ^^^ x` on `i64` evaluates as the literal `0`. -/
theorem evalPrimOp_i64_xor_self (x : BitVec 64) (h : Heap) :
    evalPrimOp (.bxor .i64) [.word .i64 x, .word .i64 x] h =
      some (evalLit (.word .i64 0#64)) := by
  simp [evalPrimOp, evalLit, scalarTy_beq_self, clamp_i64, BitVec.xor_self]

theorem rewriteOp_i64_add_zero (wenv : WordEnv) (a b : VarId)
    (h : lookupConst? wenv b .i64 = some 0#64)
    (hMiss : lookupConst? wenv a .i64 = none) :
    rewriteOp wenv (.add .i64) [a, b] = .op .copy [a] := by
  simp [rewriteOp, h, hMiss]

theorem rewriteOp_i64_sub_zero (wenv : WordEnv) (a b : VarId)
    (hne : a ≠ b) (h : lookupConst? wenv b .i64 = some 0#64)
    (hMiss : lookupConst? wenv a .i64 = none) :
    rewriteOp wenv (.sub .i64) [a, b] = .op .copy [a] := by
  have hbeq : (a == b) = false := beq_false_of_ne hne
  simp [rewriteOp, h, hbeq, hMiss]

theorem rewriteOp_i64_mul_zero (wenv : WordEnv) (a b : VarId)
    (h : lookupConst? wenv b .i64 = some 0#64)
    (hMiss : lookupConst? wenv a .i64 = none) :
    rewriteOp wenv (.mul .i64) [a, b] = .lit (.word .i64 0#64) := by
  simp [rewriteOp, h, hMiss]

theorem rewriteOp_i64_mul_one (wenv : WordEnv) (a b : VarId)
    (h : lookupConst? wenv b .i64 = some 1#64)
    (hMiss : lookupConst? wenv a .i64 = none) :
    rewriteOp wenv (.mul .i64) [a, b] = .op .copy [a] := by
  simp [rewriteOp, h, hMiss]

theorem rewriteOp_i64_and_zero (wenv : WordEnv) (a b : VarId)
    (hne : a ≠ b) (h : lookupConst? wenv b .i64 = some 0#64)
    (hMiss : lookupConst? wenv a .i64 = none) :
    rewriteOp wenv (.band .i64) [a, b] = .lit (.word .i64 0#64) := by
  have hbeq : (a == b) = false := beq_false_of_ne hne
  simp [rewriteOp, h, hbeq, hMiss]

theorem rewriteOp_i64_xor_self (wenv : WordEnv) (a : VarId) :
    rewriteOp wenv (.bxor .i64) [a, a] = .lit (.word .i64 0#64) := by
  simp [rewriteOp]

/-! ## Positive trace: `x + 0` rewrites to `copy x`. -/

def add0Src : Code :=
  .letLit 1 (.scalar .i64) (.word .i64 0#64)
    (.letOp 2 (.scalar .i64) (.add .i64) [0, 1]
      (.ret 2))

def add0Opt : Code :=
  .letLit 1 (.scalar .i64) (.word .i64 0#64)
    (.letOp 2 (.scalar .i64) .copy [0]
      (.ret 2))

private theorem add0_rewritten :
    (peepholeCode [] 3 add0Src).1 = add0Opt := by
  rfl

/-- The two-instruction add-zero and the peephole copy are related by `RefinesOn`. -/
theorem add0_refines (prog : ProgEnv) :
    RefinesOn prog prog
      (fun roots env _ =>
        roots = [] ∧ ∃ x : BitVec 64, env.lookup? 0 = some (.word .i64 x))
      add0Src add0Opt := by
  intro roots env heap Q ⟨hRoots, x, hx⟩ _ hEval
  subst hRoots
  unfold add0Src at hEval
  cases hEval with
  | letLit hAdd =>
    cases hAdd with
    | letOp hArgs hOp hRet =>
      have h0 : (env.bind 1 (evalLit (.word .i64 0#64))).lookup? 0 = some (.word .i64 x) := by
        rw [lookup_bind_ne _ (by decide)]; exact hx
      have h1 : (env.bind 1 (evalLit (.word .i64 0#64))).lookup? 1 = some (.word .i64 0#64) := rfl
      simp [h0, h1] at hArgs
      subst hArgs
      simp [evalPrimOp, clamp_i64, scalarTy_beq_self, BitVec.add_zero] at hOp
      subst hOp
      cases hRet with
      | ret hR hWf hQ =>
        have h2 : ((env.bind 1 (evalLit (.word .i64 0#64))).bind 2 (.word .i64 x)).lookup? 2 =
            some (.word .i64 x) := rfl
        rw [h2] at hR
        injection hR with ev
        subst ev
        unfold add0Opt
        apply OmniEval.letLit
        apply OmniEval.letOp (argVals := [.word .i64 x]) (v := .word .i64 x)
        · have h0' : (env.bind 1 (evalLit (.word .i64 0#64))).lookup? 0 = some (.word .i64 x) := h0
          simp [h0']
        · exact i64_word x heap
        · exact OmniEval.ret rfl hWf hQ

end LeanNative.Proofs.Passes.WordPeepholeSound
