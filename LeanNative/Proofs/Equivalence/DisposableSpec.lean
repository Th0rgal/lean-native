import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.Semantics.HeapAndPrim
import LeanNative.Semantics.OmniEval
import LeanNative.Semantics.Equiv
import LeanNative.Proofs.WP

/-!
# Mode 2 Equivalence: Disposable Intermediate Specification `Phi` (`LeanNative.Proofs.Equivalence.DisposableSpec`)

Implements Tacit Research's Disposable Intermediate Specification pattern:
- An untrusted search engine or proof author proposes an intermediate relational specification
  `Phi : VarEnv → Heap → Val → Heap → Prop`.
- Prove independently:
  1. `SatisfiesOn progRef Admitted cRef Phi` (`cRef |= Phi`)
  2. `SatisfiesOn progOpt Admitted cOpt Phi` (`cOpt |= Phi`)
  3. `PhiDetObsOn Admitted Phi` (`Phi` uniquely determines `observe roots v h'`)
- Then `equiv_of_disposable_spec` proves `EquivOn progRef progOpt Admitted cRef cOpt`
  (`RefinesOn` in BOTH directions) in the pure Lean 4 kernel (`0 sorryAx`),
  with `Phi` completely erased from the final theorem statement — **`Phi` never enters the TCB**!
-/

namespace LeanNative.Proofs.Equivalence

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics

/-- Observational determinism of an intermediate relational specification `Phi` on `Admitted` inputs:
    any two outcomes `(v1, h1)` and `(v2, h2)` satisfying `Phi env h` have identical observable projection. -/
def PhiDetObsOn (Admitted : List Addr → VarEnv → Heap → Prop)
    (Phi : VarEnv → Heap → Val → Heap → Prop) : Prop :=
  ∀ roots env h v1 h1 v2 h2,
    Admitted roots env h →
    Phi env h v1 h1 →
    Phi env h v2 h2 →
    ObsEquiv roots v1 h1 v2 h2

/-- Forward refinement via a disposable intermediate specification `Phi` (`Phi` does not appear in the conclusion!). -/
theorem refines_of_disposable_spec
    {progRef progOpt : ProgEnv}
    {Admitted : List Addr → VarEnv → Heap → Prop}
    {cRef cOpt : Code}
    (Phi : VarEnv → Heap → Val → Heap → Prop)
    (hSerRef : ExternSerial progRef)
    (hDetRef : ExternDet progRef)
    (hRefPhi : SatisfiesOn progRef Admitted cRef Phi)
    (hOptPhi : SatisfiesOn progOpt Admitted cOpt Phi)
    (hPhiDet : PhiDetObsOn Admitted Phi) :
    RefinesOn progRef progOpt Admitted cRef cOpt := by
  intro roots env h Q hAdm hObs hEvalRef
  have hRefSat : OmniEval progRef env [] h cRef (Phi env h) := hRefPhi roots env h hAdm
  have hBoth : OmniEval progRef env [] h cRef (fun v h' => Q v h' ∧ Phi env h v h') :=
    OmniEval.conj hDetRef hEvalRef hRefSat
  obtain ⟨vRef, hRef', hQRef, hPhiRef⟩ := OmniEval.nonempty hSerRef hBoth
  have hOptSat : OmniEval progOpt env [] h cOpt (Phi env h) := hOptPhi roots env h hAdm
  exact OmniEval.mono hOptSat fun vOpt hOpt' hPhiOpt =>
    hObs vRef hRef' vOpt hOpt' (hPhiDet roots env h vRef hRef' vOpt hOpt' hAdm hPhiRef hPhiOpt) hQRef

/-- Master Disposable-Specification Equivalence Theorem (`Ref |= Phi` & `Opt |= Phi` => `Ref ~ Opt`):
    `Phi` is completely eliminated from the `EquivOn` conclusion and never enters the TCB! -/
theorem equiv_of_disposable_spec
    {progRef progOpt : ProgEnv}
    {Admitted : List Addr → VarEnv → Heap → Prop}
    {cRef cOpt : Code}
    (Phi : VarEnv → Heap → Val → Heap → Prop)
    (hSerRef : ExternSerial progRef)
    (hDetRef : ExternDet progRef)
    (hSerOpt : ExternSerial progOpt)
    (hDetOpt : ExternDet progOpt)
    (hRefPhi : SatisfiesOn progRef Admitted cRef Phi)
    (hOptPhi : SatisfiesOn progOpt Admitted cOpt Phi)
    (hPhiDet : PhiDetObsOn Admitted Phi) :
    EquivOn progRef progOpt Admitted cRef cOpt :=
  ⟨ refines_of_disposable_spec Phi hSerRef hDetRef hRefPhi hOptPhi hPhiDet
  , refines_of_disposable_spec Phi hSerOpt hDetOpt hOptPhi hRefPhi hPhiDet ⟩

/-! ## Non-Vacuous Call-Free Kernel Witness + Guarded Fast-Path Composition -/

/-- Reference kernel: `(a + b)^2 - (a - b)^2` computed via 4 arithmetic ops + 2 multiplications. -/
def diffSquaresRefCode : Code :=
  .letOp 2 (.scalar .i64) (.add .i64) [0, 1]
    (.letOp 3 (.scalar .i64) (.mul .i64) [2, 2]
      (.letOp 4 (.scalar .i64) (.sub .i64) [0, 1]
        (.letOp 5 (.scalar .i64) (.mul .i64) [4, 4]
          (.letOp 6 (.scalar .i64) (.sub .i64) [3, 5]
            (.ret 6)))))

/-- Radically restructured optimized kernel: `(a * b) <<< 2` (1 multiply + 1 shift, 0 subtractions!). -/
def diffSquaresOptCode : Code :=
  .letOp 10 (.scalar .i64) (.mul .i64) [0, 1]
    (.letLit 11 (.scalar .i64) (.word .i64 2#64)
      (.letOp 12 (.scalar .i64) (.shl .i64) [10, 11]
        (.ret 12)))

/-- Guarded fast-path variant combining `RefinesOn.guard_intro` with `diffSquaresOptCode` when `b ≠ 0`
    and returning `0` immediately when `b == 0`! -/
def diffSquaresGuardedCode : Code :=
  .guard (.nonZero .i64 1)
    diffSquaresOptCode
    (.letLit 20 (.scalar .i64) (.word .i64 0#64) (.ret 20))

def AdmittedPair64 (roots : List Addr) (env : VarEnv) (h : Heap) : Prop :=
  roots = [] ∧
  ∃ a b : BitVec 64,
    env.lookup? 0 = some (.word .i64 a) ∧
    env.lookup? 1 = some (.word .i64 b) ∧
    h = {}

/-- Disposable intermediate specification `Phi` (erased once `diffSquares_equiv_via_phi` is proved). -/
private def diffSquaresPhi (env : VarEnv) (h : Heap) (v : Val) (h' : Heap) : Prop :=
  ∃ a b : BitVec 64,
    env.lookup? 0 = some (.word .i64 a) ∧
    env.lookup? 1 = some (.word .i64 b) ∧
    v = .word .i64 (4#64 * a * b) ∧
    h' = h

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

private theorem diffSquares_algebra_ref (a b : BitVec 64) :
    (a + b) * (a + b) - (a - b) * (a - b) = 4#64 * a * b := by
  grind

private theorem diffSquares_algebra_opt (a b : BitVec 64) :
    (a * b) <<< (2#64 &&& 63#64) = 4#64 * a * b := by
  have h2 : (2#64 &&& 63#64) = (2 : BitVec 64) := by decide
  rw [h2]
  have hsh : (a * b) <<< (2 : BitVec 64) = BitVec.ofNat 64 ((a * b).toNat <<< 2) := rfl
  rw [hsh]
  have h4 : (4#64 : BitVec 64) = BitVec.ofNat 64 4 := rfl
  rw [h4]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 4 < 2^64 from by decide)]
  rw [Nat.shiftLeft_eq]
  have hpow : (2:Nat)^2 = 4 := rfl
  rw [hpow]
  have hL : (a.toNat * b.toNat % 2^64) * 4 % 2^64 = a.toNat * b.toNat * 4 % 2^64 := by
    rw [← Nat.mod_mul_mod (a.toNat * b.toNat) 4 (2^64)]
  have hR : (4 * a.toNat % 2^64 * b.toNat) % 2^64 = a.toNat * b.toNat * 4 % 2^64 := by
    rw [Nat.mod_mul_mod (4 * a.toNat) b.toNat (2^64), Nat.mul_assoc 4 a.toNat b.toNat,
        Nat.mul_comm 4 (a.toNat * b.toNat)]
  rw [hL, hR]

theorem diffSquares_equiv_via_phi :
    EquivOn {} {} AdmittedPair64 diffSquaresRefCode diffSquaresOptCode := by
  apply equiv_of_disposable_spec diffSquaresPhi
    (ExternSerial.empty []) (ExternDet.empty [])
    (ExternSerial.empty []) (ExternDet.empty [])
  · intro roots env h ⟨_, a, b, ha, hb, hHeap⟩
    subst hHeap
    unfold diffSquaresRefCode
    apply OmniEval.letOp (argVals := [.word .i64 a, .word .i64 b]) (v := .word .i64 (a + b))
    · simp [ha, hb]
    · simp [evalPrimOp, clamp_i64, scalarTy_beq_self]
    · apply OmniEval.letOp (argVals := [.word .i64 (a + b), .word .i64 (a + b)]) (v := .word .i64 ((a + b) * (a + b)))
      · have h2 : (env.bind 2 (.word .i64 (a + b))).lookup? 2 = some (.word .i64 (a + b)) := rfl
        simp [h2]
      · simp [evalPrimOp, clamp_i64, scalarTy_beq_self]
      · apply OmniEval.letOp (argVals := [.word .i64 a, .word .i64 b]) (v := .word .i64 (a - b))
        · have ha' : ((env.bind 2 (.word .i64 (a + b))).bind 3 (.word .i64 ((a + b) * (a + b)))).lookup? 0 = some (.word .i64 a) := by
            rw [lookup_bind_ne _ (by decide), lookup_bind_ne _ (by decide)]; exact ha
          have hb' : ((env.bind 2 (.word .i64 (a + b))).bind 3 (.word .i64 ((a + b) * (a + b)))).lookup? 1 = some (.word .i64 b) := by
            rw [lookup_bind_ne _ (by decide), lookup_bind_ne _ (by decide)]; exact hb
          simp [ha', hb']
        · simp [evalPrimOp, clamp_i64, scalarTy_beq_self]
        · apply OmniEval.letOp (argVals := [.word .i64 (a - b), .word .i64 (a - b)]) (v := .word .i64 ((a - b) * (a - b)))
          · have h4 : (((env.bind 2 (.word .i64 (a + b))).bind 3 (.word .i64 ((a + b) * (a + b)))).bind 4 (.word .i64 (a - b))).lookup? 4 =
                some (.word .i64 (a - b)) := rfl
            simp [h4]
          · simp [evalPrimOp, clamp_i64, scalarTy_beq_self]
          · apply OmniEval.letOp
              (argVals := [.word .i64 ((a + b) * (a + b)), .word .i64 ((a - b) * (a - b))])
              (v := .word .i64 ((a + b) * (a + b) - (a - b) * (a - b)))
            · have h3 : ((((env.bind 2 (.word .i64 (a + b))).bind 3 (.word .i64 ((a + b) * (a + b)))).bind 4 (.word .i64 (a - b))).bind 5 (.word .i64 ((a - b) * (a - b)))).lookup? 3 =
                  some (.word .i64 ((a + b) * (a + b))) := by
                rw [lookup_bind_ne _ (by decide), lookup_bind_ne _ (by decide)]; rfl
              have h5 : ((((env.bind 2 (.word .i64 (a + b))).bind 3 (.word .i64 ((a + b) * (a + b)))).bind 4 (.word .i64 (a - b))).bind 5 (.word .i64 ((a - b) * (a - b)))).lookup? 5 =
                  some (.word .i64 ((a - b) * (a - b))) := rfl
              simp [h3, h5]
            · simp [evalPrimOp, clamp_i64, scalarTy_beq_self]
            · apply OmniEval.ret rfl rfl
              refine ⟨a, b, ha, hb, ?_, rfl⟩
              rw [diffSquares_algebra_ref]
  · intro roots env h ⟨_, a, b, ha, hb, hHeap⟩
    subst hHeap
    unfold diffSquaresOptCode
    apply OmniEval.letOp (argVals := [.word .i64 a, .word .i64 b]) (v := .word .i64 (a * b))
    · simp [ha, hb]
    · simp [evalPrimOp, clamp_i64, scalarTy_beq_self]
    · apply OmniEval.letLit
      apply OmniEval.letOp (argVals := [.word .i64 (a * b), .word .i64 2#64]) (v := .word .i64 ((a * b) <<< (2#64 &&& 63#64)))
      · have h10 : ((env.bind 10 (.word .i64 (a * b))).bind 11 (evalLit (.word .i64 2#64))).lookup? 10 =
            some (.word .i64 (a * b)) := by
          rw [lookup_bind_ne _ (by decide)]; rfl
        have h11 : ((env.bind 10 (.word .i64 (a * b))).bind 11 (evalLit (.word .i64 2#64))).lookup? 11 =
            some (.word .i64 2#64) := rfl
        simp [h10, h11]
      · simp [evalPrimOp, clamp_i64, ScalarTy.shiftMask64, scalarTy_beq_self]
      · apply OmniEval.ret rfl rfl
        refine ⟨a, b, ha, hb, ?_, rfl⟩
        rw [diffSquares_algebra_opt]
  · intro roots env h v1 h1 v2 h2 _ ⟨a1, b1, ha1, hb1, hv1, hh1⟩ ⟨a2, b2, ha2, hb2, hv2, hh2⟩
    rw [ha1] at ha2; injection ha2 with ea; injection ea with _ ea'; subst ea'
    rw [hb1] at hb2; injection hb2 with eb; injection eb with _ eb'; subst eb'
    subst hv1 hv2 hh1 hh2
    rfl

end LeanNative.Proofs.Equivalence
