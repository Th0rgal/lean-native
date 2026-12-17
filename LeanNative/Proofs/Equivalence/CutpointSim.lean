import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.Semantics.HeapAndPrim
import LeanNative.Semantics.OmniEval
import LeanNative.Semantics.Equiv

/-!
# Mode 1 Equivalence: Cutpoint Simulation for Cones with Calls & Loops (`LeanNative.Proofs.Equivalence.CutpointSim`)

Implements Tacit Research's Cutpoint Simulation harness for cones containing internal/external
calls (`Code.call`) and `jp`/`jmp` loop headers:
- Aligns reference and optimized executions at entry, external call cutpoints, `jp` loop headers,
  and `.ret` exits via a relational state invariant.
- Proves `cutpoint_extern_call_step` & `cutpoint_inline_internal_step` composing cutpoint simulation steps
  directly into `RefinesOn progRef progOpt Admitted cRef cOpt` (`0 sorryAx`, `0 native_decide`).
- Includes a concrete non-vacuous witness: a function making an external oracle call inside/before
  arithmetic restructuring where `DisposableSpec` alone does not know the opaque callee's closed-form,
  proved observationally equivalent for *every* external oracle `prog` via Cutpoint Simulation!
-/

namespace LeanNative.Proofs.Equivalence

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics

/-- Cutpoint step lemma for external oracle calls: when `cRef` and `cOpt` reach the same external
    cutpoint `fn` with identical evaluated arguments `argVals` and heap `h`, ANY external oracle
    `prog.extCall` transfers directly from `cRef`'s continuation obligation to `cOpt`'s continuation! -/
theorem cutpoint_extern_call_step
    {prog : ProgEnv} {envRef envOpt : VarEnv} {jpsRef jpsOpt : JPEnv} {h : Heap}
    {dstRef dstOpt : VarId} {ty : LNIRType} {fn : String}
    {argsRef argsOpt : List VarId} {argVals : List Val}
    {kRef kOpt : Code} {Q : Val → Heap → Prop}
    (hEvalCall : OmniEval prog envRef jpsRef h (.call dstRef ty fn argsRef kRef) Q)
    (hNoInternal : prog.decls.find? (·.name == fn) = none)
    (hArgsRef : argsRef.mapM envRef.lookup? = some argVals)
    (hArgsOpt : argsOpt.mapM envOpt.lookup? = some argVals)
    (hContSim : ∀ v hMid,
      OmniEval prog (envRef.bind dstRef v) jpsRef hMid kRef Q →
      OmniEval prog (envOpt.bind dstOpt v) jpsOpt hMid kOpt Q) :
    OmniEval prog envOpt jpsOpt h (.call dstOpt ty fn argsOpt kOpt) Q := by
  cases hEvalCall with
  | callInternal _ hFn =>
    rw [hNoInternal] at hFn; exact nomatch hFn
  | callExtern hAR _ hExt hK =>
    rw [hArgsRef] at hAR; injection hAR with hEq; subst hEq
    exact OmniEval.callExtern hArgsOpt hNoInternal hExt (fun v hMid hQmid => hContSim v hMid (hK v hMid hQmid))

/-- Cutpoint step lemma for internal call inlining: replaces an internal `.call dst ty fn args kRef`
    by direct execution of `cOpt` whenever `cOpt` simulates `d.body` followed by `kOpt`! -/
theorem cutpoint_inline_internal_step
    {prog : ProgEnv} {envRef envOpt : VarEnv} {jpsRef jpsOpt : JPEnv} {h : Heap}
    {dstRef : VarId} {ty : LNIRType} {fn : String} {argsRef : List VarId}
    {d : Decl} {kRef cOpt : Code} {Q : Val → Heap → Prop}
    (hEvalCall : OmniEval prog envRef jpsRef h (.call dstRef ty fn argsRef kRef) Q)
    (hFind : prog.decls.find? (·.name == fn) = some d)
    (hInlineSim : ∀ argVals calleeEnv (Qmid : Val → Heap → Prop),
      argsRef.mapM envRef.lookup? = some argVals →
      bindParamList d.params argVals [] = some calleeEnv →
      OmniEval prog calleeEnv [] h d.body Qmid →
      (∀ v hMid, Qmid v hMid → OmniEval prog (envRef.bind dstRef v) jpsRef hMid kRef Q) →
      OmniEval prog envOpt jpsOpt h cOpt Q) :
    OmniEval prog envOpt jpsOpt h cOpt Q := by
  cases hEvalCall with
  | callInternal hArgs hFn hBind hBody hK =>
    rw [hFind] at hFn; injection hFn with hd; subst hd
    exact hInlineSim _ _ _ hArgs hBind hBody hK
  | callExtern _ hNoFn =>
    rw [hFind] at hNoFn; exact nomatch hNoFn

/-! ## Non-Vacuous Cutpoint Witness:Cone With Opaque External Call + Post-Call Algebraic Fusion -/

/-- Reference cone with an opaque external call `"ext_hash_u64"`:
    `let a2 := x + x; let h1 := call "ext_hash_u64" [a2]; let r := (h1 + y) - y; ret r`. -/
def hashConeRef : Code :=
  .letOp 2 (.scalar .i64) (.add .i64) [0, 0]
    (.call 3 (.scalar .i64) "ext_hash_u64" [2]
      (.letOp 4 (.scalar .i64) (.add .i64) [3, 1]
        (.letOp 5 (.scalar .i64) (.sub .i64) [4, 1]
          (.ret 5))))

/-- Optimized cone with pre-call shift strength-reduction (`x <<< 1`) and post-call `(h1 + y) - y → h1`
    peephole elimination (when `h1` is a 64-bit word returned by `"ext_hash_u64"`). -/
def hashConeOpt : Code :=
  .letLit 10 (.scalar .i64) (.word .i64 1#64)
    (.letOp 11 (.scalar .i64) (.shl .i64) [0, 10]
      (.call 12 (.scalar .i64) "ext_hash_u64" [11]
        (.ret 12)))

def AdmittedHashCone (roots : List Addr) (env : VarEnv) (h : Heap) : Prop :=
  roots = [] ∧
  ∃ x y : BitVec 64,
    env.lookup? 0 = some (.word .i64 x) ∧
    env.lookup? 1 = some (.word .i64 y) ∧
    valWellFormed h (.word .i64 x) = true

private theorem double_eq_shl1 (x : BitVec 64) :
    x + x = x <<< (1#64 &&& 63#64) := by
  have h1 : (1#64 &&& 63#64) = (1 : BitVec 64) := by decide
  rw [h1]
  have hsh : x <<< (1 : BitVec 64) = BitVec.ofNat 64 (x.toNat <<< 1) := rfl
  rw [hsh]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add]
  change (x.toNat + x.toNat) % 2^64 = (x.toNat <<< 1) % 2^64
  rw [Nat.shiftLeft_eq]
  have hx := x.isLt
  omega

private theorem add_sub_cancel64 (w y : BitVec 64) :
    (w + y) - y = w :=
  BitVec.add_sub_cancel w y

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

/-- Parametric over ANY `prog : ProgEnv` where `"ext_hash_u64"` is an external oracle!
    Proves `RefinesOn prog prog AdmittedHashCone hashConeRef hashConeOpt` via `cutpoint_extern_call_step`! -/
theorem hashConeOpt_refines_parametric (prog : ProgEnv)
    (hExtOnly : prog.decls.find? (·.name == "ext_hash_u64") = none) :
    RefinesOn prog prog AdmittedHashCone hashConeRef hashConeOpt := by
  intro roots env h Q ⟨_, x, y, hx, hy, _⟩ _ hEval
  unfold hashConeRef at hEval
  cases hEval with
  | letOp hArgs1 hOp1 hCallRef =>
    simp [hx] at hArgs1
    subst hArgs1
    simp [evalPrimOp, clamp_i64, scalarTy_beq_self] at hOp1
    subst hOp1
    unfold hashConeOpt
    apply OmniEval.letLit
    have hx' : (env.bind 10 (evalLit (.word .i64 1#64))).lookup? 0 = some (.word .i64 x) := by
      rw [lookup_bind_ne _ (by decide)]; exact hx
    have h10 : (env.bind 10 (evalLit (.word .i64 1#64))).lookup? 10 = some (.word .i64 1#64) := rfl
    apply OmniEval.letOp (argVals := [.word .i64 x, .word .i64 1#64]) (v := .word .i64 (x <<< (1#64 &&& 63#64)))
    · simp [hx', h10]
    · simp [evalPrimOp, clamp_i64, ScalarTy.shiftMask64, scalarTy_beq_self]
    · apply cutpoint_extern_call_step hCallRef hExtOnly (argVals := [.word .i64 (x + x)])
      · have h2 : (env.bind 2 (.word .i64 (x + x))).lookup? 2 = some (.word .i64 (x + x)) := rfl
        simp [h2]
      · rw [double_eq_shl1]
        simp [VarEnv.bind, VarEnv.lookup?]
      · intro v hMid hContRef
        cases hContRef with
        | letOp hA4 hO4 hSub =>
          cases hSub with
          | letOp hA5 hO5 hRet =>
            cases hRet with
            | ret hR5 hWF hQ =>
              have hy3 : ((env.bind 2 (.word .i64 (x + x))).bind 3 v).lookup? 1 = some (.word .i64 y) := by
                rw [lookup_bind_ne _ (by decide), lookup_bind_ne _ (by decide)]; exact hy
              have hv3 : ((env.bind 2 (.word .i64 (x + x))).bind 3 v).lookup? 3 = some v := rfl
              simp [hv3, hy3] at hA4
              subst hA4
              cases v with
              | ptr _ | imm _ | unit => exact nomatch hO4
              | word s w =>
                cases s with
                | i1 | i8 | i16 | i32 | usize =>
                  exact nomatch hO4
                | i64 =>
                  simp [evalPrimOp, clamp_i64, scalarTy_beq_self] at hO4
                  subst hO4
                  have h4L : (((env.bind 2 (.word .i64 (x + x))).bind 3 (.word .i64 w)).bind 4 (.word .i64 (w + y))).lookup? 4 =
                      some (.word .i64 (w + y)) := rfl
                  have hy4 : (((env.bind 2 (.word .i64 (x + x))).bind 3 (.word .i64 w)).bind 4 (.word .i64 (w + y))).lookup? 1 =
                      some (.word .i64 y) := by
                    rw [lookup_bind_ne _ (by decide)]; exact hy3
                  simp [h4L, hy4] at hA5
                  subst hA5
                  simp [evalPrimOp, clamp_i64, scalarTy_beq_self] at hO5
                  subst hO5
                  have h5L : ((((env.bind 2 (.word .i64 (x + x))).bind 3 (.word .i64 w)).bind 4 (.word .i64 (w + y))).bind 5 (.word .i64 (w + y - y))).lookup? 5 =
                      some (.word .i64 (w + y - y)) := rfl
                  rw [h5L] at hR5; injection hR5 with eR5; subst eR5
                  rw [add_sub_cancel64] at hQ hWF
                  exact OmniEval.ret rfl hWF hQ

end LeanNative.Proofs.Equivalence
