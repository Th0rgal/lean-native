import LeanNative.Proofs.Lowering.ObjAllocEnv

/-!
# Track B (object lowering 19/n): the call simulation for object code

`CallSimO` is the object analogue of `CallSim`, the call hypothesis of the tree simulation.
Arguments relate through `VRel φ` (`TysO`), and the caller's heap satisfies `HeapMemS φ h` and the
side conditions `HInv h`. The callee may change the heap. It returns a result `v` in `Qmid v h'`
with `HeapMemS φ' h'` over the returned memory, `HInv h'`, a non-shrinking `nextAddr`, a `φ'` that
agrees with `φ` on old addresses, and `VRel φ' ty v lv`. `CallSimO.none` is the call-free case.

`call_env_step` is the code-level step for a lowered non-shim call. It starts from
`lower_call_inv`'s output and re-establishes `EnvLLO`, `HeapMemS`, `HInv` and `EnvPtrs`.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Proofs.Passes.HeapRename

/-- Pointwise `VRel φ` against a list of types. -/
def TysO (φ : AddrMap) : List LNIRType → List Val → List LLVMVal → Prop
  | [], [], [] => True
  | t :: ts, v :: vs, a :: as => VRel φ t v a ∧ TysO φ ts vs as
  | _, _, _ => False

/-- The heap side conditions the object simulation carries. -/
def HInv (h : Heap) : Prop := PtrsBelow h ∧ RcBound h ∧ KeysNodup h ∧ h.cells.length ≤ decFuel

/-- **Object call hypothesis.** `R` simulates every call to a callee `f` with `ok f` whose signature
    is in `L`. -/
def CallSimO (R : RunCall) (prog : ProgEnv) (ok : String → Bool)
    (L : List (String × List LNIRType × LNIRType)) : Prop :=
  ∀ (φ : AddrMap) σ r ty f f' pTys rTy tys vals h Qmid lvs, ok f = true → L.find? (·.1 == f) = some (f', pTys, rTy) →
    pTys.map llvmTypeOfLNIR = tys.map llvmTypeOfLNIR → llvmTypeOfLNIR rTy = llvmTypeOfLNIR ty →
    HeapMemS φ h σ.mem → HInv h → TysO φ tys vals lvs → CallSem prog f vals h Qmid →
    ∃ lv mem' v h' φ', R σ (some r) .ccc (llvmTypeOfLNIR ty) f lvs = .inr (bindReg { σ with mem := mem' } r lv) ∧
      Qmid v h' ∧ HeapMemS φ' h' mem' ∧ HInv h' ∧ h.nextAddr ≤ h'.nextAddr ∧
      (∀ b, b < h.nextAddr → φ' b = φ b) ∧ VRel φ' ty v lv ∧ (∀ c, v = .ptr c → c < h'.nextAddr)

theorem CallSimO.none (R : RunCall) (prog : ProgEnv) (L : List (String × List LNIRType × LNIRType)) :
    CallSimO R prog (fun _ => false) L := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; cases h

/-- The lowered arguments relate to the source arguments. -/
theorem argsO_rel {φ st env σ} (hE : EnvLLO φ st env σ) : ∀ (args : List VarId) vals argPairs,
    args.mapM env.lookup? = some vals → args.mapM (argPairOf st) = some argPairs →
    ∃ tys, TysO φ tys vals (argPairs.map fun p => evalTypedOperand σ p.1 p.2) ∧
      argPairs.map (·.1) = tys.map llvmTypeOfLNIR
  | [], vals, argPairs, h1, h2 => by
    simp at h1 h2; subst h1; subst h2; exact ⟨[], trivial, rfl⟩
  | a :: rest, vals, argPairs, h1, h2 => by
    simp only [List.mapM_cons, bind, Option.bind] at h1 h2
    cases hv : env.lookup? a with
    | none => simp [hv] at h1
    | some v =>
      cases hvs : rest.mapM env.lookup? with
      | none => simp [hv, hvs] at h1
      | some vs =>
        simp [hv, hvs] at h1; subst h1
        cases hp : argPairOf st a with
        | none => simp [hp] at h2
        | some p =>
          cases hps : rest.mapM (argPairOf st) with
          | none => simp [hp, hps] at h2
          | some ps =>
            simp [hp, hps] at h2; subst h2
            obtain ⟨tys, ht, he⟩ := argsO_rel hE rest vs ps hvs hps
            simp only [argPairOf, bind, Option.bind] at hp
            cases hl : st.lookupVar? a with
            | none => simp [hl] at hp
            | some q =>
              obtain ⟨vTy, op⟩ := q
              simp [hl] at hp; subst hp
              obtain ⟨v', e1, e2, e4⟩ := hE a vTy op hl
              rw [hv] at e1; cases e1
              refine ⟨vTy :: tys, ⟨?_, ht⟩, by simp [he]⟩
              show VRel φ vTy v (evalTypedOperand σ (llvmTypeOfLNIR vTy) op)
              rw [evalTyped_old σ _ e4]; exact e2

/-- **A lowered non-shim call, at the code level.** -/
theorem call_env_step {R : RunCall} {prog : ProgEnv} {ok : String → Bool} {L : List (String × List LNIRType × LNIRType)}
    (hC : CallSimO R prog ok L) {φ : AddrMap} {st st1 : LowerState} {env : VarEnv} {σ : ExecState} {dst : VarId}
    {ty : LNIRType} {f f' : String} {args : List VarId} {argPairs : List (LLVMType × Operand)}
    {pTys : List LNIRType} {rTy : LNIRType} {vals : List Val} {h : Heap} {Qmid : Val → Heap → Prop}
    (hE : EnvLLO φ st env σ) (hP : EnvPtrs env h.nextAddr) (H : HeapMemS φ h σ.mem) (hI : HInv h)
    (hok : ok f = true) (hL : L.find? (·.1 == f) = some (f', pTys, rTy))
    (hap : args.mapM (argPairOf st) = some argPairs) (hpt : pTys.map llvmTypeOfLNIR = argPairs.map (·.1))
    (hrt : llvmTypeOfLNIR rTy = llvmTypeOfLNIR ty)
    (h1 : st1.nextTmp = st.nextTmp + 1) (hT : st1.varTys = st.varTys) (hO : st1.varOps = st.varOps)
    (hav : args.mapM env.lookup? = some vals) (hcs : CallSem prog f vals h Qmid) :
    ∃ σ' v h' φ', execInstrsBy R σ [.call (some (varReg dst st.nextTmp)) (llvmTypeOfLNIR ty) f argPairs] = .inr σ' ∧
      Qmid v h' ∧ HeapMemS φ' h' σ'.mem ∧ HInv h' ∧
      EnvLLO φ' (st1.bindVar dst ty (.reg (varReg dst st.nextTmp))) (env.bind dst v) σ' ∧
      EnvPtrs (env.bind dst v) h'.nextAddr ∧ σ'.globals = σ.globals := by
  obtain ⟨tys, htl, htys⟩ := argsO_rel hE args vals argPairs hav hap
  obtain ⟨lv, mem', v, h', φ', hR, hQ, H', hI', hle, hag, hvr, hvp⟩ :=
    hC φ σ (varReg dst st.nextTmp) ty f f' pTys rTy tys vals h Qmid _ hok hL (hpt.trans htys) hrt H hI htl hcs
  refine ⟨bindReg { σ with mem := mem' } (varReg dst st.nextTmp) lv, v, h', φ',
    by simp only [execInstrsBy, stepInstrBy]; rw [hR], hQ, H', hI', ?_, ?_, rfl⟩
  · have hE1 := ((hE.agree hag hP).mem mem').bindFresh (d := dst) (ty := ty) (v := v) (lv := lv) hvr
    exact hE1.congr (by simp [LowerState.bindVar, LowerState.freshVarReg, hT])
      (by simp [LowerState.bindVar, LowerState.freshVarReg, hO])
      (by simp [LowerState.bindVar, LowerState.freshVarReg, h1])
  · exact (hP.mono hle).bind hvp

end LeanNative.Proofs.Lowering.ObjRel
