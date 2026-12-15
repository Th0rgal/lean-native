import LeanNative.Proofs.Lowering.LowerJPBlocks
import LeanNative.Proofs.Lowering.LowerCallMod

/-!
# Track B: Forward Simulation for DAG Join Points & Default `cases` Arms (`LowerJPDag`)

Proves end-to-end `LNIR0 → LLVMAst` lowering soundness for `jCode` (extending `tCode` and `tCodeD`
with non-recursive lexically scoped `.jp` / `.jmp` join points and scalar `.cases` with default arms):

1. `jCode_sim`: structural induction on `sizeOf c` threading the read-only register frame invariant
   `FrameInv`, the `ToDrain` continuation into `drainDeferredJPs`, and the join-point environment
   relation `JPCtxSim`.
2. `jCode_decl_sim` and `jCode_execFn`: whole-declaration simulation through `lowerDeclToFn`
   (`lowerCodeCFG` → `drainDeferredJPs` → `attachJPPhis`) and `execFn`, with `LabelsNodup`
   discharged unconditionally by `jCode_decl_labels`.
3. `callModJOK`, `callsimJ_ind`, and `lower_sim_callJ_closed`: decidable module-level check and
   closed interprocedural simulation theorem with no external call or label hypothesis.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR LeanNative.Proofs.Passes.ModRefines

/-! ## 1. `JPEntry` projections, `execBlockBy_withPhis`, and `ToDrain` -/

def JPEntry.params : JPEntry → List Param
  | .mk _ ps _ _ _ => ps

def JPEntry.capEnv : JPEntry → VarEnv
  | .mk _ _ ce _ _ => ce

def JPEntry.capJps : JPEntry → List JPEntry
  | .mk _ _ _ cj _ => cj

def JPEntry.body : JPEntry → Code
  | .mk _ _ _ _ b => b

theorem execBlockBy_withPhis (R : RunCall) (fn : LLVMFn) (k : Nat) (σ_in : ExecState)
    (b : LLVMBlock) (hph : b.phis = []) (phis : List PhiNode) :
    execBlockBy R fn (k + 1) σ_in { b with phis := phis } =
    execBlockBy R fn (k + 1) (commitPhis σ_in (evalPhis σ_in σ_in.prevBlock phis)) b := by
  rw [execBlockBy.eq_2, execBlockBy.eq_2, hph]
  rfl

private theorem find_uid_map_pres2 {jps : List JPInfo} (f : JPInfo → JPInfo)
    (hf : ∀ j ∈ jps, (f j).uid = j.uid) (u : Nat) :
    (jps.map f).find? (·.uid == u) = (jps.find? (·.uid == u)).map f := by
  induction jps with
  | nil => rfl
  | cons j js ih =>
    have h1 := hf j (by simp)
    by_cases he : (j.uid == u) = true
    · have he' : ((f j).uid == u) = true := by rw [h1]; exact he
      simp [List.find?, he, he']
    · have he0 : (j.uid == u) = false := Bool.eq_false_iff.2 he
      have he' : ((f j).uid == u) = false := by rw [h1]; exact he0
      simp [List.find?, he0, he', ih (fun x hx => hf x (by simp [hx]))]

theorem drain_mono_blocks_inc {cl tp rt codeFuel} :
    ∀ budget {st st2 : LowerState},
      JPStateWF cl tp st →
      drainDeferredJPs rt budget codeFuel st = some st2 →
      (∀ b ∈ st.blocks, b ∈ st2.blocks) ∧
      (∀ u p, p ∈ incomingOf st.allJps u → p ∈ incomingOf st2.allJps u)
  | 0, _, _, _, hd => by simp [drainDeferredJPs] at hd
  | budget + 1, st, st2, hwf, hd => by
    unfold drainDeferredJPs at hd
    cases hfind : st.allJps.find? (fun i => !i.incoming.isEmpty && !i.elaborated) with
    | none =>
      simp only [hfind, Option.some.injEq] at hd
      subst hd
      exact ⟨fun _ h => h, fun _ _ h => h⟩
    | some info =>
      simp only [hfind, List.forIn_pure_yield_eq_foldl] at hd
      simp only [pure, bind, Option.bind] at hd
      have hbodyEq :
          List.foldl (fun (b : LowerState) (a : Param) =>
            b.bindVar a.id a.ty (.reg (jpPhiReg info.uid a.id)))
            { st with
              allJps := List.map (fun j => if j.uid == info.uid then { j with elaborated := true } else j) st.allJps
              varTys := info.capVars, varOps := info.capOps, activeJps := info.capActiveJps }
            info.params = jpBodySt st info := rfl
      rw [hbodyEq] at hd
      cases hl : lowerCodeCFG rt codeFuel (jpLabel info.uid) [] [] (jpBodySt st info) info.body with
      | none => rw [hl] at hd; cases hd
      | some stAfter =>
        rw [hl] at hd
        dsimp only at hd
        obtain ⟨hwfA, _⟩ := drain_step_wf hwf hfind hl
        obtain ⟨sub2, inc2⟩ := drain_mono_blocks_inc budget hwfA hd
        have himem : info ∈ st.allJps := List.mem_of_find?_eq_some hfind
        obtain ⟨_, _, act, hbody⟩ := hwf.1.2 info himem
        let mark := fun j : JPInfo => if j.uid == info.uid then { j with elaborated := true } else j
        have hmuid : ∀ j ∈ st.allJps, (mark j).uid = j.uid := by
          intro j _; dsimp only [mark]; split <;> rfl
        have fp := jpParamsFold_pres info.uid info.params
          { st with allJps := st.allJps.map mark, varTys := info.capVars, varOps := info.capOps,
                    activeJps := info.capActiveJps }
        have htblB : JPTblOK cl tp (jpBodySt st info) := by
          refine ⟨?_, ?_⟩
          · have e1 : (jpBodySt st info).allJps = st.allJps.map mark := fp.1
            have e2 : (jpBodySt st info).nextJpUid = st.nextJpUid := fp.2.2.2.2.1
            show (jpBodySt st info).allJps.map (·.uid) = List.range (jpBodySt st info).nextJpUid
            rw [e1, e2, List.map_map]
            have hmc : List.map ((fun x : JPInfo => x.uid) ∘ mark) st.allJps = st.allJps.map (·.uid) :=
              List.map_congr_left hmuid
            exact hmc.trans hwf.1.1
          · intro j' hj'
            rw [show (jpBodySt st info).allJps = st.allJps.map mark from fp.1] at hj'
            obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
            have hjok := hwf.1.2 j hj
            dsimp only [mark]; split <;> exact hjok
        obtain ⟨_, _, _, _, _, _, _, _, X, hX, _, _, hincA⟩ :=
          jCode_cfg_inv cl tp rt codeFuel act (jpLabel info.uid) [] (jpBodySt st info) info.body
            stAfter htblB hbody hl
        have hbb : (jpBodySt st info).blocks = st.blocks := fp.2.1
        have hbj : (jpBodySt st info).allJps = st.allJps.map mark := fp.1
        rw [hbb] at hX
        refine ⟨fun b hb => sub2 b (by rw [hX]; exact List.mem_append_left _ hb), ?_⟩
        intro u p hp
        obtain ⟨Δ, e, _⟩ := hincA u
        have hincM : incomingOf (jpBodySt st info).allJps u = incomingOf st.allJps u := by
          rw [hbj]
          unfold incomingOf
          rw [find_uid_map_pres2 mark hmuid u]
          cases st.allJps.find? (·.uid == u) with
          | none => rfl
          | some j => simp only [Option.map_some]; dsimp only [mark]; split <;> rfl
        rw [hincM] at e
        exact inc2 u p (by rw [e]; exact List.mem_append_left _ hp)

/-- Witness that intermediate lowering state `st'` flows monotonically into a `drainDeferredJPs`
    start state `stTop` producing `st2`. -/
def ToDrain (cl : String → Bool) (tp : LNIRType → Bool) (rt : LLVMType) (codeFuel : Nat)
    (st' st2 : LowerState) : Prop :=
  ∃ stTop topB,
    st'.nextTmp ≤ stTop.nextTmp ∧ st'.nextJpUid ≤ stTop.nextJpUid ∧
    stTop.localSigs = st'.localSigs ∧ stTop.externSigs = st'.externSigs ∧
    (∀ b ∈ st'.blocks, b ∈ stTop.blocks) ∧
    (∀ u p, p ∈ incomingOf st'.allJps u → p ∈ incomingOf stTop.allJps u) ∧
    (∀ j ∈ st'.allJps, ∃ jT ∈ stTop.allJps, JPCoreEq jT j ∧ jT.elaborated = j.elaborated) ∧
    JPStateWF cl tp stTop ∧
    drainDeferredJPs rt topB codeFuel stTop = some st2

theorem ToDrain.of_direct {cl tp rt codeFuel budget} {st' st2 : LowerState}
    (hwf : JPStateWF cl tp st')
    (hd : drainDeferredJPs rt budget codeFuel st' = some st2) :
    ToDrain cl tp rt codeFuel st' st2 :=
  ⟨st', budget, Nat.le_refl _, Nat.le_refl _, rfl, rfl, fun _ h => h, fun _ _ h => h,
   fun j hj => ⟨j, hj, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, hwf, hd⟩

theorem ToDrain.of_cfgStep {cl tp rt codeFuel lbl} {sA sB st' st2 : LowerState}
    (hbEq : sB.blocks = sA.blocks) (hjEq : sB.allJps = sA.allJps)
    (htEq : sA.nextTmp ≤ sB.nextTmp) (hnjEq : sA.nextJpUid ≤ sB.nextJpUid)
    (hlsEq : sB.localSigs = sA.localSigs) (hesEq : sB.externSigs = sA.externSigs)
    (hs : CFGStep cl tp lbl sB st')
    (htd : ToDrain cl tp rt codeFuel st' st2) :
    ToDrain cl tp rt codeFuel sA st2 := by
  obtain ⟨t1, _, nj1, ls1, es1, _, hold1, _, X, hX, _, _, hinc1⟩ := hs
  obtain ⟨stTop, topB, tT, njT, lsT, esT, subT, incT, holdT, hwfT, hdT⟩ := htd
  refine ⟨stTop, topB, by omega, by omega,
    lsT.trans (ls1.trans hlsEq), esT.trans (es1.trans hesEq),
    ?_, ?_, ?_, hwfT, hdT⟩
  · intro b hb
    exact subT b (by rw [hX, hbEq]; exact List.mem_append_left _ hb)
  · intro u p hp
    obtain ⟨Δ, e, _⟩ := hinc1 u
    rw [hjEq] at e
    exact incT u p (by rw [e]; exact List.mem_append_left _ hp)
  · intro j hj
    obtain ⟨j', hj', hc1, he1⟩ := hold1 j (hjEq ▸ hj)
    obtain ⟨jT, hjT, hcT, heT⟩ := holdT j' hj'
    exact ⟨jT, hjT, hcT.trans hc1, heT.trans he1⟩

theorem ToDrain.sub_st2 {cl tp rt codeFuel} {st' st2 : LowerState}
    (htd : ToDrain cl tp rt codeFuel st' st2) :
    (∀ b ∈ st'.blocks, b ∈ st2.blocks) ∧
    (∀ u p, p ∈ incomingOf st'.allJps u → p ∈ incomingOf st2.allJps u) ∧
    (∀ j ∈ st'.allJps, ∃ j2 ∈ st2.allJps, JPCoreEq j2 j) := by
  obtain ⟨stTop, topB, _, _, _, _, subT, incT, holdT, hwfT, hdT⟩ := htd
  obtain ⟨sub2, inc2⟩ := drain_mono_blocks_inc topB hwfT hdT
  obtain ⟨_, _, _, _, _, _, hold2, _⟩ := drain_inv topB hwfT hdT
  refine ⟨fun b hb => sub2 b (subT b hb), fun u p hp => inc2 u p (incT u p hp), ?_⟩
  intro j hj
  obtain ⟨jT, hjT, hcT, _⟩ := holdT j hj
  obtain ⟨j2, hj2, hc2, _⟩ := hold2 jT hjT
  exact ⟨j2, hj2, hc2.trans hcT⟩

/-! ## 2. Frame invariant `FrameInv` and instruction preservation -/

/-- Read-only register frame invariant preserved by writes outside `RegBelowJ nt nj`. -/
def FrameInv (nt nj : Nat) (Pσ : ExecState → Prop) : Prop :=
  (∀ τ p, Pσ τ → Pσ { τ with prevBlock := p }) ∧
  (∀ τ m, Pσ τ → Pσ { τ with mem := m }) ∧
  (∀ τ r lv, (∀ r0, RegBelowJ nt nj r0 → r ≠ r0) → Pσ τ → Pσ (bindReg τ r lv))

theorem FrameInv.mono {nt nt' nj nj' : Nat} {Pσ : ExecState → Prop}
    (h : FrameInv nt nj Pσ) (ht : nt ≤ nt') (hj : nj ≤ nj') :
    FrameInv nt' nj' Pσ := by
  refine ⟨h.1, h.2.1, fun τ r lv hfr hp => h.2.2 τ r lv (fun r0 hr0 => hfr r0 ?_) hp⟩
  rcases hr0 with hr | ⟨u, p, hu, rfl⟩
  · exact Or.inl (hr.mono ht)
  · exact Or.inr ⟨u, p, by omega, rfl⟩

theorem frameInv_agreeBelow (nt uid : Nat) (σ_cap : ExecState) :
    FrameInv nt (uid + 1) (AgreeBelow nt uid σ_cap) := by
  refine ⟨fun _ _ h => h, fun _ _ h => h, ?_⟩
  intro τ r lv hfr hag r0 hr0
  have hr0' : RegBelowJ nt (uid + 1) r0 := by
    rcases hr0 with hr | ⟨u, p, hu, rfl⟩
    · exact Or.inl hr
    · exact Or.inr ⟨u, p, by omega, rfl⟩
  have hne : r0 ≠ r := (hfr r0 hr0').symm
  have hb : (r0 == r) = false := Bool.eq_false_iff.2 (fun e => hne (eq_of_beq e))
  have h0 := hag r0 hr0
  simp only [lookupReg] at h0 ⊢
  simp [bindReg, List.lookup, hb, h0]

theorem FrameInv.and {nt nj : Nat} {P Q : ExecState → Prop}
    (hP : FrameInv nt nj P) (hQ : FrameInv nt nj Q) :
    FrameInv nt nj (fun τ => P τ ∧ Q τ) :=
  ⟨fun τ p ⟨hp, hq⟩ => ⟨hP.1 τ p hp, hQ.1 τ p hq⟩,
   fun τ m ⟨hp, hq⟩ => ⟨hP.2.1 τ m hp, hQ.2.1 τ m hq⟩,
   fun τ r lv hfr ⟨hp, hq⟩ => ⟨hP.2.2 τ r lv hfr hp, hQ.2.2 τ r lv hfr hq⟩⟩

/-- Destination register of a scalar instruction lies at or above `nt`. -/
def InstrFreshAbove (nt : Nat) : LLVMInstr → Prop
  | .add r _ _ _ _ | .sub r _ _ _ _ | .mul r _ _ _ _
  | .udiv r _ _ _ _ | .urem r _ _ _
  | .shl r _ _ _ _ | .lshr r _ _ _ _
  | .and_ r _ _ _ | .or_ r _ _ _ | .xor r _ _ _
  | .icmp r _ _ _ _ | .select r _ _ _ _ | .zext r _ _ _ =>
    (∃ d k, nt ≤ k ∧ r = varReg d k) ∨ (∃ k, nt ≤ k ∧ r = tmpReg k)
  | _ => False

theorem stepInstrBy_preserves_frame {R : RunCall} {nt nj : Nat} {Pσ : ExecState → Prop}
    (hF : FrameInv nt nj Pσ) {τ τ' : ExecState} {i : LLVMInstr}
    (hi : InstrFreshAbove nt i) (hp : Pσ τ)
    (hst : stepInstrBy R τ i = .inr τ') : Pσ τ' := by
  have freshOf : ∀ r, ((∃ d k, nt ≤ k ∧ r = varReg d k) ∨ (∃ k, nt ≤ k ∧ r = tmpReg k)) →
      ∀ r0, RegBelowJ nt nj r0 → r ≠ r0 := by
    intro r hr r0 hr0
    rcases hr with ⟨d, k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · refine varReg_freshJ (nj := nj) ?_ d
      rcases hr0 with h0 | ⟨u, p, hu, rfl⟩
      · exact Or.inl (h0.mono hk)
      · exact Or.inr ⟨u, p, hu, rfl⟩
    · refine tmpReg_freshJ (nj := nj) ?_
      rcases hr0 with h0 | ⟨u, p, hu, rfl⟩
      · exact Or.inl (h0.mono hk)
      · exact Or.inr ⟨u, p, hu, rfl⟩
  cases i <;> try (simp [InstrFreshAbove] at hi)
  case add r _ _ _ _ | sub r _ _ _ _ | mul r _ _ _ _
     | and_ r _ _ _ | or_ r _ _ _ | xor r _ _ _ =>
    simp only [stepInstrBy, binResult] at hst
    repeat' (split at hst)
    all_goals (cases hst; try exact hF.2.2 τ r _ (freshOf r hi) hp)
  case udiv r _ _ _ _ | urem r _ _ _ =>
    simp only [stepInstrBy, divOrRem] at hst
    repeat' (split at hst)
    all_goals (cases hst; try exact hF.2.2 τ r _ (freshOf r hi) hp)
  case shl r _ _ _ _ | lshr r _ _ _ _ =>
    simp only [stepInstrBy, shiftResult] at hst
    repeat' (split at hst)
    all_goals (cases hst; try exact hF.2.2 τ r _ (freshOf r hi) hp)
  case icmp r _ _ _ _ | select r _ _ _ _ | zext r _ _ _ =>
    simp only [stepInstrBy] at hst
    repeat' (split at hst)
    all_goals (cases hst; try exact hF.2.2 τ r _ (freshOf r hi) hp)

theorem execInstrsBy_preserves_frame {R : RunCall} {nt nj : Nat} {Pσ : ExecState → Prop}
    (hF : FrameInv nt nj Pσ) :
    ∀ (ins : List LLVMInstr) {τ τ' : ExecState},
      (∀ i ∈ ins, InstrFreshAbove nt i) → Pσ τ →
      execInstrsBy R τ ins = .inr τ' → Pσ τ'
  | [], _, _, _, hp, hx => by cases hx; exact hp
  | i :: rest, τ, τ', hi, hp, hx => by
    simp only [execInstrsBy] at hx
    cases hst : stepInstrBy R τ i with
    | inl o => rw [hst] at hx; cases hx
    | inr τ1 =>
      rw [hst] at hx
      exact execInstrsBy_preserves_frame hF rest (fun j hj => hi j (by simp [hj]))
        (stepInstrBy_preserves_frame hF (hi i (by simp)) hp hst) hx

theorem lowerPrimOp_freshAbove {st : LowerState} {d ty op args ins st1}
    (hok : opOK op args = true) (hl : lowerPrimOp st d ty op args = some (ins, st1)) :
    ∀ i ∈ ins, InstrFreshAbove st.nextTmp i := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
  · cases op <;> simp [opOK] at hok
  · cases op <;> simp [opOK] at hok
    case not =>
      cases ha : st.lookupVar? a <;> simp [lowerPrimOp, ha, LowerState.freshVarReg] at hl
      obtain ⟨-, rfl, -⟩ := hl
      intro i hi; simp at hi; subst hi
      exact Or.inl ⟨d, st.nextTmp, Nat.le_refl _, rfl⟩
    case copy =>
      cases ha : st.lookupVar? a <;> simp [lowerPrimOp, ha] at hl
      obtain ⟨-, rfl, -⟩ := hl; simp
    case zext =>
      cases ha : st.lookupVar? a <;> simp [lowerPrimOp, ha, LowerState.freshVarReg] at hl
      obtain ⟨-, hl⟩ := hl
      split at hl
      · simp at hl; obtain ⟨rfl, -⟩ := hl; simp
      · split at hl <;> simp at hl
        obtain ⟨rfl, -⟩ := hl
        intro i hi; simp at hi; subst hi
        exact Or.inl ⟨d, st.nextTmp, Nat.le_refl _, rfl⟩
  · cases op <;> simp [opOK, isBin] at hok
    case add | sub | mul | band | bor | bxor =>
      obtain ⟨_, _, _, _, _, rfl, _⟩ := lowerPrimOp_bin rfl hl
      intro i hi; simp at hi; subst hi
      dsimp only [binInstr, InstrFreshAbove]
      exact Or.inl ⟨d, st.nextTmp, Nat.le_refl _, rfl⟩
    case shl | lshr =>
      cases ha : st.lookupVar? a <;> cases hb : st.lookupVar? b <;>
        simp [lowerPrimOp, ha, hb, emitSafeShift, LowerState.freshTmp] at hl
      obtain ⟨-, rfl, -⟩ := hl
      intro i hi; simp at hi
      rcases hi with rfl | rfl
      · exact Or.inr ⟨st.nextTmp, Nat.le_refl _, rfl⟩
      · exact Or.inr ⟨st.nextTmp + 1, Nat.le_succ _, rfl⟩
    case udiv | urem =>
      cases ha : st.lookupVar? a <;> cases hb : st.lookupVar? b <;>
        simp [lowerPrimOp, ha, hb, emitSafeDivRem, LowerState.freshTmp] at hl
      obtain ⟨-, rfl, -⟩ := hl
      intro i hi; simp at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact Or.inr ⟨st.nextTmp, Nat.le_refl _, rfl⟩
      · exact Or.inr ⟨st.nextTmp + 1, by omega, rfl⟩
      · exact Or.inr ⟨st.nextTmp + 1 + 1, by omega, rfl⟩
      · exact Or.inr ⟨st.nextTmp + 1 + 1 + 1, by omega, rfl⟩
    case eq | ne | ult | ule =>
      cases ha : st.lookupVar? a <;> cases hb : st.lookupVar? b <;>
        simp [lowerPrimOp, ha, hb, emitCmpToTy] at hl
      obtain ⟨-, hl⟩ := hl
      split at hl <;> simp [LowerState.freshTmp] at hl
      obtain ⟨rfl, -⟩ := hl
      intro i hi; simp at hi; subst hi
      exact Or.inr ⟨st.nextTmp, Nat.le_refl _, rfl⟩
  · cases op <;> simp [opOK] at hok

theorem lowerGuardCond_freshAbove {st : LowerState} {g cop ins st1}
    (hg : gSimple g = true) (hl : lowerGuardCond st g = some (cop, ins, st1)) :
    ∀ i ∈ ins, InstrFreshAbove st.nextTmp i := by
  cases g <;> try (simp [gSimple] at hg)
  case constBool =>
    simp [lowerGuardCond] at hl; obtain ⟨-, rfl, -⟩ := hl; simp
  case wordEq s a b' | wordUlt s a b' =>
    cases ha : st.lookupVar? a <;> cases hb : st.lookupVar? b' <;>
      simp [lowerGuardCond, ha, hb, LowerState.freshTmp] at hl
    obtain ⟨-, -, rfl, -⟩ := hl
    intro i hi; simp at hi; subst hi
    exact Or.inr ⟨st.nextTmp, Nat.le_refl _, rfl⟩
  case nonZero s a =>
    cases ha : st.lookupVar? a <;>
      simp [lowerGuardCond, ha, LowerState.freshTmp] at hl
    obtain ⟨-, -, rfl, -⟩ := hl
    intro i hi; simp at hi; subst hi
    exact Or.inr ⟨st.nextTmp, Nat.le_refl _, rfl⟩

theorem commitPhis_preserves_frame {nt nj uid : Nat} {Pσ : ExecState → Prop}
    (hF : FrameInv nt nj Pσ) (huid : nj ≤ uid) :
    ∀ (binds : List (Param × Operand)) (σ_jmp σ : ExecState),
      Pσ σ →
      Pσ (commitPhis σ (binds.map fun (p, op) => (jpPhiReg uid p.id, evalOperand σ_jmp op)))
  | [], _, σ, hp => hp
  | (p, _) :: rest, σ_jmp, σ, hp => by
    simp only [List.map_cons, commitPhis]
    refine commitPhis_preserves_frame hF huid rest σ_jmp _ (hF.2.2 σ (jpPhiReg uid p.id) _ ?_ hp)
    intro r0 hr0
    refine jpPhiReg_freshJ (nt := nt) ?_ p.id
    rcases hr0 with h0 | ⟨u, q, hu, rfl⟩
    · exact Or.inl h0
    · exact Or.inr ⟨u, q, by omega, rfl⟩

/-! ## 3. Join-point environment simulation `JPCtxSim` and `recordJump` inversion -/

/-- Semantic continuation contract for a single active join point `(id, ptys, bf, uid, je)`. -/
def JPEntrySim (rt : LLVMType) (R : RunCall) (prog : ProgEnv) (fn : LLVMFn)
    (tp : LNIRType → Bool) (st2 : LowerState) (Pσ : ExecState → Prop)
    (id : JoinPointId) (ptys : List LNIRType) (bf uid : Nat) (je : JPEntry) : Prop :=
  je.id = id ∧
  (JPEntry.params je).map (·.ty) = ptys ∧
  (∃ info2 ∈ st2.allJps, info2.uid = uid ∧ info2.params = JPEntry.params je) ∧
  ∀ σ_jmp predLbl argOps argVals env' h' Q' nt_jmp nj_jmp,
    Pσ σ_jmp →
    (predLbl, argOps) ∈ incomingOf st2.allJps uid →
    (JPEntry.params je).length = argOps.length →
    (∀ op ∈ argOps, OpOldJ nt_jmp nj_jmp op) →
    TysLL ((JPEntry.params je).map (·.ty)) argVals (argOps.map (evalOperand σ_jmp)) →
    bindParamList (JPEntry.params je) argVals (JPEntry.capEnv je) = some env' →
    OmniEval prog env' (je :: (JPEntry.capJps je).filter (·.id != id)) h' (JPEntry.body je) Q' →
    ∃ phiBlk lv mem' v ty,
      findBlock fn (jpLabel uid) = some phiBlk ∧
      (∀ k, bf ≤ k →
        execBlockBy R fn (k + 1) { σ_jmp with prevBlock := some predLbl } phiBlk =
          .returned (some lv) mem') ∧
      Q' v h' ∧ ValLL ty v lv ∧ llvmTypeOfLNIR ty = rt ∧ tp ty = true ∧ ValNorm v

/-- Synchronized active join-point context across `active`, `jf`, `ajps`, and `J : JPEnv`. -/
def JPCtxSim (rt : LLVMType) (R : RunCall) (prog : ProgEnv) (fn : LLVMFn)
    (tp : LNIRType → Bool) (st2 : LowerState) (Pσ : ExecState → Prop)
    (active : List (JoinPointId × List LNIRType))
    (jf : List (JoinPointId × Nat))
    (ajps : List (JoinPointId × Nat)) (J : JPEnv) : Prop :=
  ∀ id idA ptys, active.find? (·.1 == id) = some (idA, ptys) →
    ∃ idF bf idS uid je,
      jf.find? (·.1 == id) = some (idF, bf) ∧
      ajps.find? (·.1 == id) = some (idS, uid) ∧
      J.find? (·.id == id) = some je ∧
      JPEntrySim rt R prog fn tp st2 Pσ id ptys bf uid je

theorem JPCtxSim.mono_P {rt R prog fn tp st2} {Pσ Pσ' : ExecState → Prop}
    {active jf ajps J}
    (hJ : JPCtxSim rt R prog fn tp st2 Pσ active jf ajps J)
    (himp : ∀ τ, Pσ' τ → Pσ τ) :
    JPCtxSim rt R prog fn tp st2 Pσ' active jf ajps J := by
  intro id idA ptys hact
  obtain ⟨idF, bf, idS, uid, je, hf1, hf2, hf3, e1, e2, e3, e4⟩ := hJ id idA ptys hact
  exact ⟨idF, bf, idS, uid, je, hf1, hf2, hf3, e1, e2, e3,
    fun σ_jmp predLbl argOps argVals env' h' Q' nt_jmp nj_jmp hp' =>
      e4 σ_jmp predLbl argOps argVals env' h' Q' nt_jmp nj_jmp (himp σ_jmp hp')⟩

private theorem find_filter_neq {α} (key : α → JoinPointId) (id0 id : JoinPointId)
    (hne : (id0 == id) = false) :
    ∀ l : List α, (l.filter (fun x => key x != id0)).find? (fun x => key x == id) =
      l.find? (fun x => key x == id)
  | [] => rfl
  | x :: xs => by
    cases hk : key x == id0 with
    | false =>
      have hkNE : (key x != id0) = true := by simp [bne, hk]
      simp [List.filter, hkNE, List.find?, find_filter_neq key id0 id hne xs]
    | true =>
      have hkNE : (key x != id0) = false := by simp [bne, hk]
      have hkId : (key x == id) = false := by
        rw [eq_of_beq hk]
        exact hne
      simp only [List.filter, hkNE, find_filter_neq key id0 id hne xs]
      simp [List.find?, hkId]

theorem JPCtxSim.for_body {rt R prog fn tp st2 Pσ active jf ajps} {J : JPEnv}
    (id0 : JoinPointId) (uid0 : Nat) (je0 : JPEntry) (hje0 : je0.id = id0)
    (hJ : JPCtxSim rt R prog fn tp st2 Pσ active jf ajps J) :
    JPCtxSim rt R prog fn tp st2 Pσ
      (active.filter (·.1 != id0))
      (jf.filter (·.1 != id0))
      ((id0, uid0) :: ajps.filter (·.1 != id0))
      (je0 :: J.filter (·.id != id0)) := by
  intro id idA ptys hact
  have hmem := List.mem_of_find?_eq_some hact
  have hbeq : ((idA, ptys).1 == id) = true :=
    List.find?_some (p := fun x : JoinPointId × List LNIRType => x.1 == id) hact
  have hactEq : idA = id := eq_of_beq hbeq
  have hflt : (idA != id0) = true := (List.mem_filter.1 hmem).2
  have hne : (id0 == id) = false := by
    subst hactEq
    cases h : id0 == idA
    · rfl
    · have e : idA = id0 := (eq_of_beq h).symm
      subst e; simp at hflt
  rw [find_filter_neq Prod.fst id0 id hne] at hact
  obtain ⟨idF, bf, idS, uid, je, hf1, hf2, hf3, hsim⟩ := hJ id idA ptys hact
  refine ⟨idF, bf, idS, uid, je, ?_, ?_, ?_, hsim⟩
  · rw [find_filter_neq Prod.fst id0 id hne]; exact hf1
  · rw [List.find?_cons, hne, find_filter_neq Prod.fst id0 id hne]; exact hf2
  · rw [List.find?_cons, show (je0.id == id) = false by rw [hje0]; exact hne,
        find_filter_neq JPEntry.id id0 id hne]
    exact hf3

theorem JPCtxSim.push_k {rt R prog fn tp st2 Pσ active jf ajps} {J : JPEnv}
    (id0 : JoinPointId) (ptys0 : List LNIRType) (bf0 uid0 : Nat) (je0 : JPEntry)
    (hje0 : je0.id = id0)
    (hJ : JPCtxSim rt R prog fn tp st2 Pσ active jf ajps J)
    (hsim0 : JPEntrySim rt R prog fn tp st2 Pσ id0 ptys0 bf0 uid0 je0) :
    JPCtxSim rt R prog fn tp st2 Pσ
      ((id0, ptys0) :: active.filter (·.1 != id0))
      ((id0, bf0) :: jf.filter (·.1 != id0))
      ((id0, uid0) :: ajps.filter (·.1 != id0))
      (je0 :: J.filter (·.id != id0)) := by
  intro id idA ptys hact
  by_cases he : (id0 == id) = true
  · have hid : id0 = id := eq_of_beq he
    subst hid
    simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hact
    obtain ⟨rfl, rfl⟩ := hact
    exact ⟨id0, bf0, id0, uid0, je0, by simp, by simp, by simp [hje0], hsim0⟩
  · have hne : (id0 == id) = false := Bool.eq_false_iff.2 he
    simp only [List.find?_cons, hne] at hact
    rw [find_filter_neq Prod.fst id0 id hne] at hact
    obtain ⟨idF, bf, idS, uid, je, hf1, hf2, hf3, hsim⟩ := hJ id idA ptys hact
    refine ⟨idF, bf, idS, uid, je, ?_, ?_, ?_, hsim⟩
    · simp only [List.find?_cons, hne]
      rw [find_filter_neq Prod.fst id0 id hne]; exact hf1
    · rw [List.find?_cons, hne, find_filter_neq Prod.fst id0 id hne]; exact hf2
    · rw [List.find?_cons, show (je0.id == id) = false by rw [hje0]; exact hne,
          find_filter_neq JPEntry.id id0 id hne]
      exact hf3

private theorem jmpArgs_rel {tp : LNIRType → Bool}
    (hInj : ∀ a b, tp a = true → tp b = true → llvmTypeOfLNIR a = llvmTypeOfLNIR b → a = b)
    {st : LowerState} {env : VarEnv} {σ : ExecState}
    (hE : EnvLLJ st env σ) (hV : VarTy st tp) :
    ∀ (ps : List Param) (args : List VarId) (vals : List Val) (ops : List Operand),
      (∀ p ∈ ps, tp p.ty = true) →
      ps.length = args.length →
      args.mapM env.lookup? = some vals →
      (ps.zip args).mapM (fun (p, v) => do
        let (vTy, op) ← st.lookupVar? v
        if llvmTypeOfLNIR vTy == llvmTypeOfLNIR p.ty then some op else none) = some ops →
      ps.length = ops.length ∧
      (∀ op ∈ ops, OpOldJ st.nextTmp st.nextJpUid op) ∧
      TysLL (ps.map (·.ty)) vals (ops.map (evalOperand σ))
  | [], [], vals, ops, _, _, hv, ho => by
    simp at hv ho
    subst hv; subst ho
    exact ⟨rfl, by simp, trivial⟩
  | [], _ :: _, _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _ => by simp at hlen
  | p :: ps, a :: args, vals, ops, hps, hlen, hv, ho => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [List.mapM_cons] at hv
    simp only [List.zip_cons_cons] at ho
    rw [List.mapM_cons] at ho
    cases hva : env.lookup? a with
    | none => simp [hva, bind, Option.bind] at hv
    | some v =>
      simp only [hva, bind, Option.bind] at hv
      cases hvr : args.mapM env.lookup? with
      | none => simp [hvr] at hv
      | some vs =>
        simp only [hvr, pure, Option.some.injEq] at hv
        subst hv
        cases hla : st.lookupVar? a with
        | none => simp [hla, bind, Option.bind] at ho
        | some pair =>
          obtain ⟨vTy, op⟩ := pair
          by_cases htyB : (llvmTypeOfLNIR vTy == llvmTypeOfLNIR p.ty) = true
          · simp only [hla, htyB, ite_true, bind, Option.bind] at ho
            split at ho
            · simp at ho
            · rename_i opsRest hrest
              simp only [pure, Option.some.injEq] at ho
              subst ho
              obtain ⟨hlenR, hopsR, htlR⟩ := jmpArgs_rel hInj hE hV ps args vs opsRest
                (fun q hq => hps q (by simp [hq])) hlen hvr hrest
              obtain ⟨v', e1, e2, e3, e4⟩ := hE a vTy op hla
              rw [hva] at e1; cases e1
              have hvTyEq : vTy = p.ty := hInj vTy p.ty (hV a vTy op hla) (hps p (by simp))
                (eq_of_beq htyB)
              subst hvTyEq
              refine ⟨by simp [hlenR], ?_, ⟨e2, e3, htlR⟩⟩
              intro o ho'
              rcases List.mem_cons.1 ho' with rfl | ho'
              · exact e4
              · exact hopsR o ho'
          · have htyNe : llvmTypeOfLNIR vTy ≠ llvmTypeOfLNIR p.ty :=
              fun h => htyB (beq_iff_eq.2 h)
            simp [hla, htyNe, bind, Option.bind] at ho

/-! ## 4. Forward simulation for `jCode` (`altsJ_sim`, `jCode_sim`, `jCode_decl_sim`, `jCode_execFn`) -/

/-- Statement of `jCode_sim` for a single AST `c`, parameterized for strong induction on `sizeOf c`. -/
def JCodeSimAt (rt : LLVMType) (R : RunCall) (prog : ProgEnv) (fn : LLVMFn)
    (cl : String → Bool) (tp : LNIRType → Bool)
    (L E : List (String × List LNIRType × LNIRType))
    (codeFuel : Nat) (st2 : LowerState) (c : Code) : Prop :=
  ∀ active jf fuel lbl acc st st' (Pσ : ExecState → Prop) env J h Q σ0 σ,
    JPTblOK cl tp st →
    jCode cl tp active c = true →
    lowerCodeCFG rt fuel lbl [] acc st c = some st' →
    ToDrain cl tp rt codeFuel st' st2 →
    execInstrsBy R σ0 acc = .inr σ →
    EnvLLJ st env σ →
    FrameInv st.nextTmp st.nextJpUid Pσ →
    Pσ σ →
    JPCtxSim rt R prog fn tp st2 Pσ active jf st.activeJps J →
    OmniEval prog env J h c Q →
    st.localSigs = L → st.externSigs = E → VarTy st tp →
    ∃ blk lv mem' v ty,
      blk ∈ st'.blocks ∧ blk.label = lbl ∧ blk.phis = [] ∧
      (∀ k, jFuel jf c ≤ k → execBlockBy R fn (k + 1) σ0 blk = .returned (some lv) mem') ∧
      Q v h ∧ ValLL ty v lv ∧ llvmTypeOfLNIR ty = rt ∧ tp ty = true ∧ ValNorm v

private theorem sizeOf_mem_alts {a : Alt Code} :
    ∀ {alts : List (Alt Code)}, a ∈ alts → sizeOf a < sizeOf alts
  | _ :: _, .head _ => by simp; omega
  | _ :: tl, .tail _ h => by have := sizeOf_mem_alts h; simp; omega

theorem altsJ_sim (rt : LLVMType) (R : RunCall) (prog : ProgEnv) (fn : LLVMFn)
    (cl : String → Bool) (tp : LNIRType → Bool)
    (L E : List (String × List LNIRType × LNIRType))
    (codeFuel : Nat) (st2 : LowerState)
    (hWF2 : JPStateWF cl tp st2)
    (hAttach : attachJPPhis st2 = some fn.blocks)
    (active : List (JoinPointId × List LNIRType))
    (jf : List (JoinPointId × Nat))
    (dflt : Option Code) (hd : dflt.all (jCode cl tp active) = true)
    (sop : Operand) (st0 : LowerState) (s : ScalarTy)
    (Pσ : ExecState → Prop) (env : VarEnv) (J : JPEnv) (h : Heap) (Q : Val → Heap → Prop)
    (v : BitVec 64) (hv : s.clamp v = v)
    (hsop : OpOldJ st0.nextTmp st0.nextJpUid sop) (hV0 : VarTy st0 tp)
    (hJ0 : JPCtxSim rt R prog fn tp st2 Pσ active jf st0.activeJps J)
    (HD : ∀ dc, dflt = some dc → JCodeSimAt rt R prog fn cl tp L E codeFuel st2 dc) :
    ∀ alts,
      (∀ s' bv b, Alt.litAlt (.word s' bv) b ∈ alts →
        JCodeSimAt rt R prog fn cl tp L E codeFuel st2 b) →
      ∀ rem lbl ins cur st' σ0 σ env' br,
        JPTblOK cl tp cur →
        wAlts (jCode cl tp active) alts = true →
        lowerCodeCFG.emitScalarAlts rt dflt sop st0.varTys st0.varOps st0.activeJps s
          (intWidthOfScalar s) rem lbl [] ins cur alts = some st' →
        ToDrain cl tp rt codeFuel st' st2 →
        execInstrsBy R σ0 ins = .inr σ →
        EnvLLJ st0 env σ →
        FrameInv cur.nextTmp cur.nextJpUid Pσ →
        Pσ σ →
        st0.nextTmp ≤ cur.nextTmp → st0.nextJpUid ≤ cur.nextJpUid →
        evalOperand σ sop = .bits (intWidthOfScalar s) (tr s v) →
        matchCases (.word s v) h env alts dflt = some (env', br) →
        OmniEval prog env' J h br Q →
        cur.localSigs = L → cur.externSigs = E →
        ∃ blk lv mem' v' ty,
          blk ∈ st'.blocks ∧ blk.label = lbl ∧ blk.phis = [] ∧
          (∀ k, jAltsFuel jf alts (match dflt with | some c => jFuel jf c | none => 1) ≤ k →
            execBlockBy R fn (k + 1) σ0 blk = .returned (some lv) mem') ∧
          Q v' h ∧ ValLL ty v' lv ∧ llvmTypeOfLNIR ty = rt ∧ tp ty = true ∧ ValNorm v' := by
  have hAt := attachJPPhis_inv hWF2 hAttach
  have hFn : FnHas fn fn.blocks := fnHas_of_nodup hAt.2.1
  intro alts
  induction alts with
  | nil =>
    intro _ rem lbl ins cur st' σ0 σ env' br htbl _ hl htd hx hE hFr hP hnt hnj _ hm hO hcL hcX
    rcases rem with _ | rf
    · simp [lowerCodeCFG.emitScalarAlts] at hl
    · cases dflt with
      | none => simp [matchCases] at hm
      | some dc =>
        simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        simp only [lowerCodeCFG.emitScalarAlts] at hl
        let sReset : LowerState :=
          { cur with varTys := st0.varTys, varOps := st0.varOps, activeJps := st0.activeJps }
        have htblR : JPTblOK cl tp sReset := ⟨htbl.1, htbl.2⟩
        have hER : EnvLLJ sReset env σ := hE.congr rfl rfl hnt hnj
        exact HD dc rfl active jf rf lbl ins sReset st' Pσ env J h Q σ0 σ
          htblR (by simpa using hd) hl htd hx hER hFr hP hJ0 hO hcL hcX (hV0.congr rfl rfl)
  | cons alt more ih =>
    intro HB rem lbl ins cur st' σ0 σ env' br htbl ht hl htd hx hE hFr hP hnt hnj hs hm hO hcL hcX
    rcases rem with _ | rf
    · simp [lowerCodeCFG.emitScalarAlts] at hl
    · cases alt with
      | ctorAlt => simp [wAlts] at ht
      | litAlt l b =>
        cases l with
        | imm => simp [wAlts] at ht
        | unit => simp [wAlts] at ht
        | word s' bv =>
          simp only [wAlts, Bool.and_eq_true] at ht
          by_cases hss : ¬ s' = s
          · simp [lowerCodeCFG.emitScalarAlts, hss] at hl
          · have hss : s' = s := Decidable.of_not_not hss
            subst hss
            simp [lowerCodeCFG.emitScalarAlts] at hl
            obtain ⟨s5, h5, h6⟩ := Option.bind_eq_some_iff.1 hl
            let cmpBlk := cBlk lbl ins cur.nextTmp sop s' bv cur.freshTmp.2.freshBlk.1
              cur.freshTmp.2.freshBlk.2.freshBlk.1
            let sHit : LowerState :=
              hitSt (cur.freshTmp.2.freshBlk.2.freshBlk.2.addBlock cmpBlk)
                st0.varTys st0.varOps st0.activeJps
            have htblHit : JPTblOK cl tp sHit := ⟨htbl.1, htbl.2⟩
            have hs5 := jCode_cfg_inv cl tp rt rf active _ [] sHit b s5 htblHit ht.1 h5
            have hs6 := altsJ_cfg_inv cl tp rt active dflt hd sop st0.varTys st0.varOps
              st0.activeJps s' (intWidthOfScalar s') (rf + 1)
              (fun rf0 _ => jCode_cfg_inv cl tp rt rf0) more rf _ [] s5 st'
              (Nat.le_succ _) hs5.2.2.2.2.2.1 ht.2 h6
            have htd5 : ToDrain cl tp rt codeFuel s5 st2 :=
              ToDrain.of_cfgStep rfl rfl (Nat.le_refl _) (Nat.le_refl _) rfl rfl hs6 htd
            have hsub5 : ∀ x ∈ s5.blocks, x ∈ st'.blocks := by
              obtain ⟨_, _, _, _, _, _, _, _, X2, hX2, _⟩ := hs6
              exact fun x hx5 => by rw [hX2]; exact List.mem_append_left _ hx5
            have hL : cmpBlk ∈ st'.blocks := by
              obtain ⟨_, _, _, _, _, _, _, _, X1, hX1, _⟩ := hs5
              exact hsub5 _ (by rw [hX1]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
            have hstep := cases_cmp R σ (tmpReg cur.nextTmp) bv v sop hv hs
            let bitVal := LLVMVal.bits .i1
              (if (evalLit (Lit.word s' bv).normalized == Val.word s' v) then 1#1 else 0#1)
            have hcx : execInstrsBy R σ0 (ins ++ [LLVMInstr.icmp (tmpReg cur.nextTmp) .eq
                (.int (intWidthOfScalar s')) sop (constWordOp s' bv)]) =
                .inr (bindReg σ (tmpReg cur.nextTmp) bitVal) := by
              rw [execInstrsBy_append, hx]
              simp only [execInstrsBy, hstep]
              rfl
            have hE1 : EnvLLJ st0 env { bindReg σ (tmpReg cur.nextTmp) bitVal with prevBlock := some lbl } :=
              (hE.frameTmp (lv := bitVal) hnt).prev (some lbl)
            have hP1 : Pσ { bindReg σ (tmpReg cur.nextTmp) bitVal with prevBlock := some lbl } := by
              refine hFr.1 _ (some lbl) (hFr.2.2 σ (tmpReg cur.nextTmp) bitVal ?_ hP)
              exact fun r0 hr0 => tmpReg_freshJ hr0
            simp only [matchCases] at hm
            by_cases ht0 : (evalLit (Lit.word s' bv).normalized == Val.word s' v) = true
            · simp only [ht0, ↓reduceIte] at hm
              simp only [Option.some.injEq, Prod.mk.injEq] at hm
              obtain ⟨rfl, rfl⟩ := hm
              have hEh : EnvLLJ sHit env { bindReg σ (tmpReg cur.nextTmp) bitVal with prevBlock := some lbl } :=
                hE1.congr rfl rfl
                  (by simp [sHit, hitSt, LowerState.addBlock, LowerState.freshTmp, LowerState.freshBlk]; omega)
                  hnj
              have hFrHit : FrameInv sHit.nextTmp sHit.nextJpUid Pσ :=
                hFr.mono (by simp [sHit, hitSt, LowerState.addBlock, LowerState.freshTmp, LowerState.freshBlk])
                  (Nat.le_refl _)
              obtain ⟨blk, lv, mem', v', ty, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ :=
                HB s' bv b (by simp) active jf rf _ [] sHit s5 Pσ env J h Q _ _
                  htblHit ht.1 h5 htd5 rfl hEh hFrHit hP1 hJ0 hO hcL hcX (hV0.congr rfl rfl)
              refine ⟨cmpBlk, lv, mem', v', ty, hL, rfl, rfl, ?_, b5, b6, b7, b8, b9⟩
              intro k hk
              simp only [jAltsFuel, Nat.max_def] at hk
              obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
              have hbSt2 : blk ∈ st2.blocks := htd.sub_st2.1 blk (hsub5 blk b1)
              have hbFn : blk ∈ fn.blocks :=
                hAt.2.2.1 blk hbSt2 (fun u => by rw [b2]; exact blkLabel_ne_jpLabel _ u)
              have hfb : findBlock fn cur.freshTmp.2.freshBlk.1 = some blk := b2 ▸ hFn blk hbFn
              have hb4 := b4 j (by split at hk <;> split at hk <;> omega)
              simp only [bitVal, ht0, bindReg] at hb4
              rw [execBlockBy.eq_2]
              simp [cmpBlk, cBlk, evalPhis, commitPhis, hcx, bitVal, ht0, hfb, evalOperand, lookupReg, bindReg]
              exact hb4
            · have ht1 : (evalLit (Lit.word s' bv).normalized == Val.word s' v) = false :=
                Bool.eq_false_iff.2 ht0
              simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hm
              have hsH : evalOperand { bindReg σ (tmpReg cur.nextTmp) bitVal with prevBlock := some lbl } sop =
                  .bits (intWidthOfScalar s') (tr s' v) := by
                rw [evalOperand_prevJ _ _ hsop,
                    evalOperand_bindReg_oldJ _ (hsop.mono hnt hnj) (fun r hr => tmpReg_freshJ hr)]
                exact hs
              obtain ⟨t5, _, nj5, ls5, es5, htbl5, _, _⟩ := hs5
              have hnt5 : st0.nextTmp ≤ s5.nextTmp := by
                simp [sHit, hitSt, LowerState.addBlock, LowerState.freshTmp, LowerState.freshBlk] at t5
                omega
              have hnj5 : st0.nextJpUid ≤ s5.nextJpUid := Nat.le_trans hnj nj5
              have hFr5 : FrameInv s5.nextTmp s5.nextJpUid Pσ :=
                hFr.mono (by simp [sHit, hitSt, LowerState.addBlock, LowerState.freshTmp, LowerState.freshBlk] at t5; omega) nj5
              obtain ⟨blk, lv, mem', v', ty, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ :=
                ih (fun s'' bv'' b'' hm'' => HB s'' bv'' b'' (List.mem_cons_of_mem _ hm''))
                  rf _ [] s5 st' _ _ env' br htbl5 ht.2 h6 htd rfl hE1 hFr5 hP1 hnt5 hnj5
                  hsH hm hO (ls5.trans hcL) (es5.trans hcX)
              refine ⟨cmpBlk, lv, mem', v', ty, hL, rfl, rfl, ?_, b5, b6, b7, b8, b9⟩
              intro k hk
              simp only [jAltsFuel, Nat.max_def] at hk
              obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
              have hbSt2 : blk ∈ st2.blocks := htd.sub_st2.1 blk b1
              have hbFn : blk ∈ fn.blocks :=
                hAt.2.2.1 blk hbSt2 (fun u => by rw [b2]; exact blkLabel_ne_jpLabel _ u)
              have hfb : findBlock fn cur.freshTmp.2.freshBlk.2.freshBlk.1 = some blk := b2 ▸ hFn blk hbFn
              have hb4 := b4 j (by split at hk <;> split at hk <;> omega)
              simp only [bitVal, ht1, bindReg] at hb4
              rw [execBlockBy.eq_2]
              simp [cmpBlk, cBlk, evalPhis, commitPhis, hcx, bitVal, ht1, hfb, evalOperand, lookupReg, bindReg]
              exact hb4

/-- **Forward simulation for `jCode`**, proved by strong induction on `sizeOf c`. -/
theorem jCode_sim (rt : LLVMType) (R : RunCall) (prog : ProgEnv) (fn : LLVMFn)
    (cl : String → Bool) (tp : LNIRType → Bool)
    (hInj : ∀ a b, tp a = true → tp b = true → llvmTypeOfLNIR a = llvmTypeOfLNIR b → a = b)
    (L E : List (String × List LNIRType × LNIRType))
    (HC : CallSim R prog tp cl L ∧ CallSim R prog tp cl E)
    (codeFuel : Nat) (st2 : LowerState)
    (hWF2 : JPStateWF cl tp st2)
    (hAttach : attachJPPhis st2 = some fn.blocks) :
    ∀ c, JCodeSimAt rt R prog fn cl tp L E codeFuel st2 c := by
  have hAt := attachJPPhis_inv hWF2 hAttach
  have hFn : FnHas fn fn.blocks := fnHas_of_nodup hAt.2.1
  intro c
  induction hsz : sizeOf c using Nat.strongRecOn generalizing c with
  | ind sz IH =>
    subst hsz
    intro active jf fuel lbl acc st st' Pσ env J h Q σ0 σ htbl hc hl htd hx hE hFr hP hJ hO hL hX hV
    rcases fuel with _ | n
    · simp [lowerCodeCFG] at hl
    cases c
    case ret x =>
      cases hxv : st.lookupVar? x with
      | none => simp [lowerCodeCFG, hxv] at hl
      | some p =>
        obtain ⟨ty, op⟩ := p
        simp [lowerCodeCFG, hxv, LowerState.addBlock] at hl
        obtain ⟨hty, rfl⟩ := hl
        cases hO with
        | ret hv _ hQ =>
          obtain ⟨v', h1, h2, h3, h4⟩ := hE x ty op hxv
          rw [hv] at h1; cases h1
          refine ⟨{ label := lbl, phis := [], body := acc, term := .ret (some (rt, op)) },
            evalTypedOperand σ rt op, σ.mem, _, ty, by simp, rfl, rfl, ?_, hQ, ?_, hty,
            hV x ty op hxv, h3⟩
          · intro k _; simp [execBlockBy, evalPhis, commitPhis, hx]
          · rw [evalTypedOperand_of_opOldJ σ rt h4]; exact h2
    case letLit dst ty lit k =>
      have ihK := IH (sizeOf k) (by simp; omega) k rfl
      cases lit with
      | word s bv =>
        by_cases hty : ty = .scalar s
        · subst hty
          simp [lowerCodeCFG] at hl
          simp only [jCode, Bool.and_eq_true] at hc
          cases hO with
          | letLit hk =>
            have hE' := EnvLLJ.bindConst (d := dst) (ty := .scalar s) (op := constWordOp s bv)
              (v := evalLit (.word s bv)) hE
              (by simp [evalLit, ValLL, evalOperand, constWordOp, BitVec.ofNat_toNat])
              (by simp [evalLit, ValNorm, clamp_idem]) ⟨_, _, rfl⟩
            exact ihK active jf n lbl acc (st.bindVar _ _ _) st' Pσ _ J h Q σ0 σ
              htbl hc.2 hl htd hx hE' hFr hP hJ hk hL hX (hV.bind hc.1)
        · simp [lowerCodeCFG, hty] at hl
      | unit =>
        by_cases hty : ty = .unit
        · subst hty
          simp [lowerCodeCFG] at hl
          simp only [jCode, Bool.and_eq_true] at hc
          cases hO with
          | letLit hk =>
            have hE' := EnvLLJ.bindConst (d := dst) (ty := .unit) (op := .constInt .i8 0)
              (v := evalLit .unit) hE
              (by simp [evalLit, ValLL, evalOperand])
              (by simp [evalLit, ValNorm]) ⟨_, _, rfl⟩
            exact ihK active jf n lbl acc (st.bindVar _ _ _) st' Pσ _ J h Q σ0 σ
              htbl hc.2 hl htd hx hE' hFr hP hJ hk hL hX (hV.bind hc.1)
        · simp [lowerCodeCFG, hty] at hl
      | imm _ => simp [jCode] at hc
    case letOp dst ty op args k =>
      have ihK := IH (sizeOf k) (by simp; omega) k rfl
      simp only [jCode, Bool.and_eq_true] at hc
      obtain ⟨⟨hc1, htp⟩, hc2⟩ := hc
      cases hp : lowerPrimOp st dst ty op args with
      | none => simp [lowerCodeCFG, hp] at hl
      | some p =>
        obtain ⟨ins, st1⟩ := p
        simp [lowerCodeCFG, hp] at hl
        cases hO with
        | letOp hargs hprim hk =>
          obtain ⟨s1, _, s3, s4, s5, s6, _, s8, hst⟩ := op_stepJ hc1 hp
          obtain ⟨σ', hins, hE'⟩ := hst R env σ h _ _ hE hargs hprim
          have hx' : execInstrsBy R σ0 (acc ++ ins) = .inr σ' := by
            rw [execInstrsBy_append, hx]; simp [hins]
          have hP' : Pσ σ' :=
            execInstrsBy_preserves_frame hFr ins (lowerPrimOp_freshAbove hc1 hp) hP hins
          have htbl1 : JPTblOK cl tp st1 := ⟨by rw [s3, s8]; exact htbl.1, by rw [s3]; exact htbl.2⟩
          have hV1 : VarTy st1 tp := by
            obtain ⟨o, e1, e2⟩ := lowerPrimOp_vt hc1 hp
            exact (hV.bind (o := o) htp).congr e1 e2
          exact ihK active jf n lbl _ st1 st' Pσ _ J h Q σ0 σ'
            htbl1 hc2 hl htd hx' hE' (hFr.mono s1 (s8 ▸ Nat.le_refl _)) hP'
            (s6 ▸ hJ) hk (s4.trans hL) (s5.trans hX) hV1
    case call dst ty f args k =>
      have ihK := IH (sizeOf k) (by simp; omega) k rfl
      simp only [jCode, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨hcl, htp⟩, hu⟩, hf⟩, hk⟩ := hc
      obtain ⟨argPairs, f', pTys, rTy, st1, hap, hsig, hpt, hrt, h1, _, h3, h4, h5, h6, h7, _, h9, h10, hl'⟩ :=
        lower_call_invJ hu hf hl
      let stB := st1.bindVar dst ty (.reg (varReg dst st.nextTmp))
      have cont : ∀ vals Qmid, args.mapM env.lookup? = some vals → CallSem prog f vals h Qmid →
          (∀ v hMid, Qmid v hMid → OmniEval prog (env.bind dst v) J hMid k Q) →
          ∃ blk lv mem' v ty', blk ∈ st'.blocks ∧ blk.label = lbl ∧ blk.phis = [] ∧
            (∀ k', jFuel jf k ≤ k' → execBlockBy R fn (k' + 1) σ0 blk = .returned (some lv) mem') ∧
            Q v h ∧ ValLL ty' v lv ∧ llvmTypeOfLNIR ty' = rt ∧ tp ty' = true ∧ ValNorm v := by
        intro vals Qmid hargs hsem hk'
        obtain ⟨tys, htl, htys, hTt⟩ := args_relJ hE hV args vals argPairs hargs hap
        obtain ⟨lv, mem', v, hR, hQm, hvl, hvn⟩ : ∃ lv mem' v,
            R σ (some (varReg dst st.nextTmp)) .ccc (llvmTypeOfLNIR ty) f
              (argPairs.map fun p => evalTypedOperand σ p.1 p.2) =
              .inr (bindReg { σ with mem := mem' } (varReg dst st.nextTmp) lv) ∧
            Qmid v h ∧ ValLL ty v lv ∧ ValNorm v := by
          rcases hsig with hs | hs
          · rw [hL] at hs
            exact HC.1 _ _ _ _ _ _ _ _ _ _ _ _ hcl hs (hpt.trans htys) hrt hTt htp htl hsem
          · rw [hX] at hs
            exact HC.2 _ _ _ _ _ _ _ _ _ _ _ _ hcl hs (hpt.trans htys) hrt hTt htp htl hsem
        have hE' := call_envJ (d := dst) (ty := ty) (mem' := mem') hE h1 h10 h6 h7 hvl hvn
        have hx' : execInstrsBy R σ0
            (acc ++ [.call (some (varReg dst st.nextTmp)) (llvmTypeOfLNIR ty) f argPairs]) =
            .inr (bindReg { σ with mem := mem' } (varReg dst st.nextTmp) lv) := by
          rw [execInstrsBy_append, hx]; simp only [execInstrsBy, stepInstrBy]; rw [hR]
        have hP' : Pσ (bindReg { σ with mem := mem' } (varReg dst st.nextTmp) lv) :=
          hFr.2.2 _ (varReg dst st.nextTmp) lv (fun r0 hr0 => varReg_freshJ hr0 dst) (hFr.2.1 σ mem' hP)
        have htblB : JPTblOK cl tp stB :=
          ⟨by show st1.allJps.map _ = List.range st1.nextJpUid; rw [h3, h10]; exact htbl.1,
           by show ∀ info ∈ st1.allJps, _; rw [h3]; exact htbl.2⟩
        have hJB : JPCtxSim rt R prog fn tp st2 Pσ active jf stB.activeJps J := by
          show JPCtxSim rt R prog fn tp st2 Pσ active jf st1.activeJps J
          rw [h9]; exact hJ
        exact ihK active jf n lbl _ stB st' Pσ _ J h Q σ0 _
          htblB hk hl' htd hx' hE'
          (hFr.mono (show st.nextTmp ≤ stB.nextTmp by show st.nextTmp ≤ st1.nextTmp; omega)
            (show st.nextJpUid ≤ stB.nextJpUid by show st.nextJpUid ≤ st1.nextJpUid; omega))
          hP' hJB (hk' v h hQm) (h4.trans hL) (h5.trans hX) ((hV.congr h6 h7).bind htp)
      cases hO with
      | callInternal a b c d e => exact cont _ _ a (Or.inl ⟨_, _, b, c, d⟩) e
      | callExtern a b c e => exact cont _ _ a (Or.inr ⟨b, c⟩) e
    case guard g f r =>
      have ihF := IH (sizeOf f) (by simp; omega) f rfl
      have ihR := IH (sizeOf r) (by simp; omega) r rfl
      simp only [jCode, Bool.and_eq_true] at hc
      obtain ⟨⟨hg, hf⟩, hr⟩ := hc
      obtain ⟨cop, cins, st1, st5, hgc, h5, h6⟩ := lower_guard_inv hl
      obtain ⟨hs1, hn1⟩ := guard_struct hg hgc
      have hj1 : st1.allJps = st.allJps := (congrArg LowerState.allJps hs1 :)
      have hnj1 : st1.nextJpUid = st.nextJpUid := (congrArg LowerState.nextJpUid hs1 :)
      have hl1 : st1.localSigs = L := (congrArg LowerState.localSigs hs1 :).trans hL
      have hx1 : st1.externSigs = E := (congrArg LowerState.externSigs hs1 :).trans hX
      have ha1 : st1.activeJps = st.activeJps := (congrArg LowerState.activeJps hs1 :)
      have hvt : (gSt4 st1 lbl acc cins cop).varTys = st.varTys := (congrArg LowerState.varTys hs1 :)
      have hvo : (gSt4 st1 lbl acc cins cop).varOps = st.varOps := (congrArg LowerState.varOps hs1 :)
      have htbl4 : JPTblOK cl tp (gSt4 st1 lbl acc cins cop) :=
        ⟨by show st1.allJps.map _ = List.range st1.nextJpUid; rw [hj1, hnj1]; exact htbl.1,
         by show ∀ info ∈ st1.allJps, _; rw [hj1]; exact htbl.2⟩
      have hs5 := jCode_cfg_inv cl tp rt n active _ [] _ f st5 htbl4 hf h5
      have hs6 := jCode_cfg_inv cl tp rt n active _ [] _ r st'
        ⟨by exact hs5.2.2.2.2.2.1.1, by exact hs5.2.2.2.2.2.1.2⟩ hr h6
      have htd5 : ToDrain cl tp rt codeFuel st5 st2 :=
        ToDrain.of_cfgStep rfl rfl (Nat.le_refl _) (Nat.le_refl _) rfl rfl hs6 htd
      have hsub5 : ∀ b ∈ st5.blocks, b ∈ st'.blocks := by
        obtain ⟨_, _, _, _, _, _, _, _, X2, hX2, _⟩ := hs6
        exact fun b hb => by rw [hX2]; exact List.mem_append_left _ hb
      have hC : gBlk st1 lbl acc cins cop ∈ st'.blocks := by
        obtain ⟨_, _, _, _, _, _, _, _, X1, hX1, _⟩ := hs5
        exact hsub5 _ (by rw [hX1]; simp [gSt4, LowerState.addBlock])
      have run : ∀ (b : Bool) (σc : ExecState) (lblT : BlockLabel) (stT' : LowerState) (bfT : Nat),
          execInstrsBy R σ cins = .inr σc →
          evalOperand σc cop = .bits .i1 (if b then 1#1 else 0#1) →
          lblT = (if b then st1.freshBlk.1 else st1.freshBlk.2.freshBlk.1) →
          bfT ≤ Nat.max (jFuel jf f) (jFuel jf r) →
          (∃ blk lv mem' v ty, blk ∈ stT'.blocks ∧ blk.label = lblT ∧ blk.phis = [] ∧
            (∀ k, bfT ≤ k → execBlockBy R fn (k + 1) { σc with prevBlock := some lbl } blk =
              .returned (some lv) mem') ∧
            Q v h ∧ ValLL ty v lv ∧ llvmTypeOfLNIR ty = rt ∧ tp ty = true ∧ ValNorm v) →
          (∀ x ∈ stT'.blocks, x ∈ st'.blocks) →
          ∃ blk lv mem' v ty, blk ∈ st'.blocks ∧ blk.label = lbl ∧ blk.phis = [] ∧
            (∀ k, jFuel jf (.guard g f r) ≤ k →
              execBlockBy R fn (k + 1) σ0 blk = .returned (some lv) mem') ∧
            Q v h ∧ ValLL ty v lv ∧ llvmTypeOfLNIR ty = rt ∧ tp ty = true ∧ ValNorm v := by
        intro b σc lblT stT' bfT hcx hco hlT hbf ⟨blk, lv, mem', v, ty, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ hsubT
        refine ⟨gBlk st1 lbl acc cins cop, lv, mem', v, ty, hC, rfl, rfl, ?_, b5, b6, b7, b8, b9⟩
        intro k hk
        simp only [jFuel] at hk
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hbSt2 : blk ∈ st2.blocks := htd.sub_st2.1 blk (hsubT blk b1)
        have hbFn : blk ∈ fn.blocks := hAt.2.2.1 blk hbSt2 (fun u => by
          rw [b2, hlT]; cases b <;> exact blkLabel_ne_jpLabel _ u)
        have hfb : findBlock fn lblT = some blk := b2 ▸ hFn blk hbFn
        have hcx' : execInstrsBy R σ0 (acc ++ cins) = .inr σc := by
          rw [execInstrsBy_append, hx]; exact hcx
        have hb4 := b4 j (by omega)
        rw [execBlockBy.eq_2]
        cases b <;> simp [hlT] at hfb <;>
          simp [gBlk, evalPhis, commitPhis, hcx', hco, hfb, hb4]
      have hJ4 : JPCtxSim rt R prog fn tp st2 Pσ active jf (gSt4 st1 lbl acc cins cop).activeJps J := by
        show JPCtxSim rt R prog fn tp st2 Pσ active jf st1.activeJps J
        rw [ha1]; exact hJ
      cases hO with
      | guardTrue hge hk =>
        obtain ⟨σc, hcx, hco, hEc, _⟩ := guard_simJ (R := R) hg hgc hE hge
        have hPc : Pσ { σc with prevBlock := some lbl } :=
          hFr.1 σc (some lbl) (execInstrsBy_preserves_frame hFr cins (lowerGuardCond_freshAbove hg hgc) hP hcx)
        have hE4 : EnvLLJ (gSt4 st1 lbl acc cins cop) env { σc with prevBlock := some lbl } :=
          (hEc.congr rfl rfl (Nat.le_refl _) (Nat.le_refl _)).prev _
        have hFr4 : FrameInv (gSt4 st1 lbl acc cins cop).nextTmp (gSt4 st1 lbl acc cins cop).nextJpUid Pσ :=
          hFr.mono hn1 (show st.nextJpUid ≤ st1.nextJpUid by rw [hnj1]; exact Nat.le_refl _)
        exact run true σc _ st5 (jFuel jf f) hcx hco rfl (Nat.le_max_left _ _)
          (ihF active jf n _ [] _ st5 Pσ env J h Q _ _
            htbl4 hf h5 htd5 rfl hE4 hFr4 hPc hJ4 hk hl1 hx1 (hV.congr hvt hvo)) hsub5
      | guardFalse hge hk =>
        obtain ⟨σc, hcx, hco, hEc, _⟩ := guard_simJ (R := R) hg hgc hE hge
        have hPc : Pσ { σc with prevBlock := some lbl } :=
          hFr.1 σc (some lbl) (execInstrsBy_preserves_frame hFr cins (lowerGuardCond_freshAbove hg hgc) hP hcx)
        obtain ⟨t5, _, nj5, ls5, es5, htbl5, _, _⟩ := hs5
        let s6 := gSt6 st5 (gSt4 st1 lbl acc cins cop)
        have hE6 : EnvLLJ s6 env { σc with prevBlock := some lbl } :=
          (hEc.congr (st' := s6) rfl rfl t5 nj5).prev _
        have hFr6 : FrameInv s6.nextTmp s6.nextJpUid Pσ :=
          hFr.mono (Nat.le_trans hn1 t5) (by show st.nextJpUid ≤ st5.nextJpUid; rw [← hnj1]; exact nj5)
        exact run false σc _ st' (jFuel jf r) hcx hco rfl (Nat.le_max_right _ _)
          (ihR active jf n _ [] s6 st' Pσ env J h Q _ _
            ⟨htbl5.1, htbl5.2⟩ hr h6 htd rfl hE6 hFr6 hPc hJ4 hk
            (ls5.trans hl1) (es5.trans hx1) (hV.congr hvt hvo)) (fun x hx => hx)
    case cases scrut alts d =>
      obtain ⟨hc', hd⟩ :
          ((!alts.isEmpty) = true ∧ wAlts (jCode cl tp active) alts = true) ∧
          d.all (jCode cl tp active) = true := by
        cases d <;> simp_all [jCode, jAlts_w]
      cases hsv : st.lookupVar? scrut with
      | none => simp [lowerCodeCFG, hsv] at hl
      | some p =>
        obtain ⟨sty, sop⟩ := p
        obtain ⟨v0, h1, h2, h3, h4⟩ := hE scrut _ _ hsv
        cases sty with
        | scalar s =>
          obtain ⟨a, rfl, ha⟩ := valLL_scalar h2
          simp [lowerCodeCFG, hsv] at hl
          cases hO with
          | cases hl1 hm hk =>
            rw [h1] at hl1; cases hl1
            have HD : ∀ dc, d = some dc → JCodeSimAt rt R prog fn cl tp L E codeFuel st2 dc := by
              intro dc hdc; subst hdc
              exact IH (sizeOf dc) (by simp; omega) dc rfl
            have HB : ∀ s' bv b, Alt.litAlt (.word s' bv) b ∈ alts →
                JCodeSimAt rt R prog fn cl tp L E codeFuel st2 b := by
              intro s' bv b hmb
              have hlt := sizeOf_mem_alts hmb
              exact IH (sizeOf b) (by simp at hlt ⊢; omega) b rfl
            obtain ⟨blk, lv, mem', v', ty, b1, b2, b3, b4, b5⟩ :=
              altsJ_sim rt R prog fn cl tp L E codeFuel st2 hWF2 hAttach
                active jf d hd sop st s Pσ env J h Q a h3 h4 hV hJ HD alts HB
                n lbl acc st st' σ0 σ _ _ htbl hc'.2 hl htd hx hE hFr hP
                (Nat.le_refl _) (Nat.le_refl _) ha hm hk hL hX
            exact ⟨blk, lv, mem', v', ty, b1, b2, b3,
              fun k' hk' => b4 k' (by cases d <;> simpa [jFuel] using hk'), b5⟩
        | unit => simp [lowerCodeCFG, hsv] at hl
        | obj => simp [ValLL] at h2
    case jp id ps body k =>
      have ihB := IH (sizeOf body) (by simp; omega) body rfl
      have ihK := IH (sizeOf k) (by simp; omega) k rfl
      simp only [jCode, Bool.and_eq_true, List.all_eq_true] at hc
      obtain ⟨⟨⟨hndPs, hpsTy⟩, hbody⟩, hk⟩ := hc
      simp only [lowerCodeCFG, bind, Option.bind] at hl
      cases hr : st.registerJP id ps body with
      | none => simp [hr] at hl
      | some st1 =>
        simp only [hr] at hl
        cases hO with
        | jp hkO =>
          let uid := st.nextJpUid
          let nextAct := (id, uid) :: st.activeJps.filter (·.1 != id)
          let info0 : JPInfo :=
            { uid := uid, origId := id, params := ps, body := body,
              capVars := st.varTys, capOps := st.varOps, capActiveJps := nextAct }
          have hst1Eq : st1 =
              { st with activeJps := nextAct, allJps := st.allJps ++ [info0], nextJpUid := uid + 1 } := by
            unfold LowerState.registerJP at hr
            simp only [hndPs, Bool.not_true, Bool.false_eq_true, ite_false, Option.some.injEq] at hr
            exact hr.symm
          obtain ⟨htbl1, _, _, _, _, _, _, _, _, _⟩ :=
            registerJP_step htbl hpsTy ⟨_, hbody⟩ hr
          have hsK := jCode_cfg_inv cl tp rt n _ lbl acc st1 k st' htbl1 hk hl
          have htd1 : ToDrain cl tp rt codeFuel st1 st2 :=
            ToDrain.of_cfgStep rfl rfl (Nat.le_refl _) (Nat.le_refl _) rfl rfl hsK htd
          obtain ⟨stTop, topB, tTop, njTop, lsTop, esTop, _, _, holdTop, hwfTop, hdTop⟩ := htd1
          have hi0Mem : info0 ∈ st1.allJps := by rw [hst1Eq]; simp
          obtain ⟨infoTop, hiTop, hcTop, heTop⟩ := holdTop info0 hi0Mem
          have helabTop : infoTop.elaborated = false := heTop
          obtain ⟨_, _, _, _, _, _, holdD2, _⟩ := drain_inv topB hwfTop hdTop
          obtain ⟨info2, hi2, hc20, _⟩ := holdD2 infoTop hiTop
          have hc2 : JPCoreEq info2 info0 := hc20.trans hcTop
          have hu2 : info2.uid = uid := hc2.1
          have ho2 : info2.origId = id := hc2.2.1
          have hp2 : info2.params = ps := hc2.2.2.1
          have hb2 : info2.body = body := hc2.2.2.2.1
          have hcv2 : info2.capVars = st.varTys := hc2.2.2.2.2.1
          have hco2 : info2.capOps = st.varOps := hc2.2.2.2.2.2.1
          have hca2 : info2.capActiveJps = nextAct := hc2.2.2.2.2.2.2
          let Pσ' : ExecState → Prop := fun τ => Pσ τ ∧ AgreeBelow st.nextTmp uid σ τ
          have hFr' : FrameInv st1.nextTmp st1.nextJpUid Pσ' := by
            rw [hst1Eq]
            exact (hFr.mono (Nat.le_refl _) (Nat.le_succ _)).and (frameInv_agreeBelow st.nextTmp uid σ)
          have hP' : Pσ' σ := ⟨hP, fun _ _ => rfl⟩
          let je0 := JPEntry.mk id ps env J body
          let shadowed := active.filter (·.1 != id)
          let jfSh := jf.filter (·.1 != id)
          let bf0 := jFuel jfSh body
          have hEntry0 : JPEntrySim rt R prog fn tp st2 Pσ' id (ps.map (·.ty)) bf0 uid je0 := by
            refine ⟨rfl, rfl, ⟨info2, hi2, hu2, hp2⟩, ?_⟩
            intro σ_jmp predLbl argOps argVals env' h' Q' nt_jmp nj_jmp
              ⟨hPjmp, hAgJmp⟩ hmInc hlenOps hopsOld htlArgs hbindP hObody
            have hfu2 := (find_uid_of_mem hWF2.1.1 hi2).1
            have hmIncInfo2 : (predLbl, argOps) ∈ info2.incoming := by
              have hmInc' : (predLbl, argOps) ∈ incomingOf st2.allJps info2.uid := by
                rw [hu2]; exact hmInc
              simpa [incomingOf, hfu2] using hmInc'
            have hneInc2 : (incomingOf st2.allJps infoTop.uid).isEmpty = false := by
              have huTop : infoTop.uid = info2.uid := hcTop.1.trans hu2.symm
              rw [huTop]
              simp only [incomingOf, hfu2]
              cases hlist : info2.incoming with
              | nil => rw [hlist] at hmIncInfo2; simp at hmIncInfo2
              | cons _ _ => rfl
            obtain ⟨remB, stD, infoD, stAfter, hwfD, tD, njD, lsD, esD, hcD_top, hlBody, hwfAfter, hdAfter⟩ :=
              drain_elaborates_of_false topB hwfTop hdTop hiTop helabTop hneInc2
            have hcD0 : JPCoreEq infoD info0 := hcD_top.trans hcTop
            have hcD2 : JPCoreEq infoD info2 :=
              ⟨hcD0.1.trans hu2.symm, hcD0.2.1.trans ho2.symm,
               hcD0.2.2.1.trans hp2.symm, hcD0.2.2.2.1.trans hb2.symm,
               hcD0.2.2.2.2.1.trans hcv2.symm,
               hcD0.2.2.2.2.2.1.trans hco2.symm,
               hcD0.2.2.2.2.2.2.trans hca2.symm⟩
            have hlBody0 : lowerCodeCFG rt codeFuel (jpLabel uid) [] [] (jpBodySt stD infoD) body =
                some stAfter := by
              have huTop0 : infoTop.uid = uid := hcTop.1
              have hbTop0 : infoTop.body = body := hcTop.2.2.2.1
              simpa only [huTop0, hbTop0] using hlBody
            have hntCapD : st.nextTmp ≤ stD.nextTmp := by
              have : st1.nextTmp = st.nextTmp := by rw [hst1Eq]
              omega
            have hnjCapD : uid < stD.nextJpUid := by
              have : st1.nextJpUid = uid + 1 := by rw [hst1Eq]
              omega
            have hndInc2 : (info2.incoming.map Prod.fst).Nodup := by
              have hsub2 := hWF2.2.2.2.2 info2.uid
              simp only [incomingOf, hfu2] at hsub2
              exact hWF2.2.2.1.sublist hsub2
            have hndPs2 : hasNoDupNat (info2.params.map (·.id)) = true := by rw [hp2]; exact hndPs
            have hpsTy2 : ∀ p ∈ info2.params, tp p.ty = true := by rw [hp2]; exact hpsTy
            have hlenOps2 : info2.params.length = argOps.length := by
              rw [hp2]; exact hlenOps
            have htlArgs2 : TysLL (info2.params.map (·.ty)) argVals (argOps.map (evalOperand σ_jmp)) := by
              rw [hp2]; exact htlArgs
            have hbindP2 : bindParamList info2.params argVals env = some env' := by
              rw [hp2]; exact hbindP
            have hAgJmp2 : AgreeBelow st.nextTmp info2.uid σ σ_jmp := by
              rw [hu2]; exact hAgJmp
            have hnjCapD2 : info2.uid < stD.nextJpUid := by
              rw [hu2]; exact hnjCapD
            obtain ⟨hEnvBody, hVarTyBody⟩ := commitJPPhis_env (tp := tp)
              (stCap := st) (stD := stD) (infoD := infoD) (info2 := info2)
              hcD2 hndInc2 hmIncInfo2 hndPs2 hpsTy2
              hlenOps2 hopsOld htlArgs2 hbindP2
              hE hV hAgJmp2 hu2.symm hcv2.symm hco2.symm
              hntCapD hnjCapD2
            let σ_in := { σ_jmp with prevBlock := some predLbl }
            let σ_jp := commitPhis σ_in (evalPhis σ_in σ_in.prevBlock (jpPhisOf info2))
            have hPjp : Pσ σ_jp := by
              show Pσ (commitPhis σ_in (evalPhis σ_in (some predLbl) (jpPhisOf info2)))
              rw [evalPhis_jpPhisOf σ_jmp hndInc2 hmIncInfo2 hlenOps2 hopsOld]
              exact commitPhis_preserves_frame hFr (by rw [hu2]; exact Nat.le_refl uid)
                (info2.params.zip argOps) σ_jmp σ_in (hFr.1 σ_jmp (some predLbl) hPjmp)
            let markD := fun j : JPInfo => if j.uid == infoD.uid then { j with elaborated := true } else j
            have hmuidD : ∀ j ∈ stD.allJps, (markD j).uid = j.uid := by
              intro j _; dsimp only [markD]; split <;> rfl
            have fpD := jpParamsFold_pres infoD.uid infoD.params
              { stD with allJps := stD.allJps.map markD, varTys := infoD.capVars,
                         varOps := infoD.capOps, activeJps := infoD.capActiveJps }
            have htblBody : JPTblOK cl tp (jpBodySt stD infoD) := by
              refine ⟨?_, ?_⟩
              · have e1 : (jpBodySt stD infoD).allJps = stD.allJps.map markD := fpD.1
                have e2 : (jpBodySt stD infoD).nextJpUid = stD.nextJpUid := fpD.2.2.2.2.1
                show (jpBodySt stD infoD).allJps.map (·.uid) = List.range (jpBodySt stD infoD).nextJpUid
                rw [e1, e2, List.map_map]
                have hmc : List.map ((fun x : JPInfo => x.uid) ∘ markD) stD.allJps = stD.allJps.map (·.uid) :=
                  List.map_congr_left hmuidD
                exact hmc.trans hwfD.1.1
              · intro j' hj'
                rw [show (jpBodySt stD infoD).allJps = stD.allJps.map markD from fpD.1] at hj'
                obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
                have hjok := hwfD.1.2 j hj
                dsimp only [markD]; split <;> exact hjok
            have haBody : (jpBodySt stD infoD).activeJps = nextAct := by
              have hfoldAct : ∀ (l : List Param) (s : LowerState),
                  (l.foldl (fun (a : LowerState) (p : Param) =>
                    a.bindVar p.id p.ty (.reg (jpPhiReg infoD.uid p.id))) s).activeJps = s.activeJps := by
                intro l; induction l with
                | nil => intro _; rfl
                | cons _ tl ihl => intro s; exact ihl _
              unfold jpBodySt
              rw [hfoldAct]
              exact hcD0.2.2.2.2.2.2
            have hJBody : JPCtxSim rt R prog fn tp st2 Pσ shadowed jfSh (jpBodySt stD infoD).activeJps
                (je0 :: J.filter (·.id != id)) := by
              rw [haBody]
              exact hJ.for_body id uid je0 rfl
            have hFrBody : FrameInv (jpBodySt stD infoD).nextTmp (jpBodySt stD infoD).nextJpUid Pσ := by
              have e1 : (jpBodySt stD infoD).nextTmp = stD.nextTmp := fpD.2.2.1
              have e2 : (jpBodySt stD infoD).nextJpUid = stD.nextJpUid := fpD.2.2.2.2.1
              rw [e1, e2]
              exact hFr.mono hntCapD (Nat.le_of_lt hnjCapD)
            have hlsBody : (jpBodySt stD infoD).localSigs = L := by
              have e1 : (jpBodySt stD infoD).localSigs = stD.localSigs := fpD.2.2.2.2.2.1
              have e2 : st1.localSigs = st.localSigs := by rw [hst1Eq]
              exact e1.trans (lsD.trans (lsTop.trans (e2.trans hL)))
            have hesBody : (jpBodySt stD infoD).externSigs = E := by
              have e1 : (jpBodySt stD infoD).externSigs = stD.externSigs := fpD.2.2.2.2.2.2
              have e2 : st1.externSigs = st.externSigs := by rw [hst1Eq]
              exact e1.trans (esD.trans (esTop.trans (e2.trans hX)))
            obtain ⟨rawBlk, lv, mem', v, ty, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ :=
              ihB shadowed jfSh codeFuel (jpLabel uid) [] (jpBodySt stD infoD) stAfter
                Pσ env' (je0 :: J.filter (·.id != id)) h' Q' σ_jp σ_jp
                htblBody hbody hlBody0 (ToDrain.of_direct hwfAfter hdAfter)
                rfl hEnvBody hFrBody hPjp hJBody hObody hlsBody hesBody hVarTyBody
            have hrawSt2 : rawBlk ∈ st2.blocks :=
              (drain_mono_blocks_inc remB hwfAfter hdAfter).1 rawBlk b1
            have hphiMem : { rawBlk with phis := jpPhisOf info2 } ∈ fn.blocks :=
              (hAt.2.2.2 rawBlk hrawSt2 info2 hi2 (by rw [hu2]; exact b2)).1
            have hfb : findBlock fn (jpLabel uid) = some { rawBlk with phis := jpPhisOf info2 } := by
              have := hFn { rawBlk with phis := jpPhisOf info2 } hphiMem
              simpa [b2] using this
            refine ⟨{ rawBlk with phis := jpPhisOf info2 }, lv, mem', v, ty, hfb, ?_, b5, b6, b7, b8, b9⟩
            intro k' hk'
            rw [execBlockBy_withPhis R fn k' σ_in rawBlk b3 (jpPhisOf info2)]
            exact b4 k' hk'
          -- Now step into continuation `k` using `ihK`:
          have hJK : JPCtxSim rt R prog fn tp st2 Pσ'
              ((id, ps.map (·.ty)) :: shadowed)
              ((id, bf0) :: jfSh)
              st1.activeJps
              (je0 :: J.filter (·.id != id)) := by
            have ha1 : st1.activeJps = nextAct := by rw [hst1Eq]
            rw [ha1]
            exact (hJ.mono_P (fun _ hp => hp.1)).push_k id (ps.map (·.ty)) bf0 uid je0 rfl hEntry0
          have hE1 : EnvLLJ st1 env σ := by
            rw [hst1Eq]
            exact hE.congr rfl rfl (Nat.le_refl _) (Nat.le_succ _)
          have hV1 : VarTy st1 tp := by rw [hst1Eq]; exact hV.congr rfl rfl
          have hls1 : st1.localSigs = L := by rw [hst1Eq]; exact hL
          have hes1 : st1.externSigs = E := by rw [hst1Eq]; exact hX
          exact ihK _ _ n lbl acc st1 st' Pσ' env (je0 :: J.filter (·.id != id)) h Q σ0 σ
            htbl1 hk hl htd hx hE1 hFr' hP' hJK hkO hls1 hes1 hV1
    case jmp id args =>
      simp only [jCode] at hc
      cases hact : active.find? (·.1 == id) with
      | none => simp [hact] at hc
      | some actPair =>
        obtain ⟨idA, ptys⟩ := actPair
        simp only [hact, beq_iff_eq] at hc
        simp only [lowerCodeCFG, bind, Option.bind] at hl
        cases hr : st.recordJump id lbl args with
        | none => simp [hr] at hl
        | some jmpPair =>
          obtain ⟨targetLbl, st1⟩ := jmpPair
          simp only [hr, Option.some.injEq] at hl
          subst hl
          cases hO with
          | @jmp _ _ _ _ _ argVals paramsO capEnvO capJpsO bodyO env' _ hargsO hfindJO hbindO hObody =>
            obtain ⟨idF, bf, idS, uid, je, hjf, hajp, hJfind,
              hjeId, hjePtys, ⟨info2, hi2, hu2, hp2⟩, hCont⟩ := hJ id idA ptys hact
            rw [hfindJO] at hJfind
            cases hJfind
            -- Invert `st.recordJump id lbl args = some (targetLbl, st1)`:
            unfold LowerState.recordJump at hr
            simp only [hajp, bind, Option.bind] at hr
            cases hfi : st.allJps.find? (·.uid == uid) with
            | none => simp [hfi] at hr
            | some info =>
              simp only [hfi] at hr
              split at hr
              · simp at hr
              · split at hr
                · simp at hr
                · rename_i argOps hmapOps
                  simp only [Option.some.injEq, Prod.mk.injEq] at hr
                  obtain ⟨rfl, rfl⟩ := hr
                  have himem : info ∈ st.allJps := List.mem_of_find?_eq_some hfi
                  have hiUid : info.uid = uid :=
                    eq_of_beq (List.find?_some (p := fun j : JPInfo => j.uid == uid) hfi)
                  -- Connect `info ∈ st.allJps` to `info2 ∈ st2.allJps` so `info.params = paramsO`:
                  let upd := fun j : JPInfo =>
                    if j.uid == uid then { j with incoming := j.incoming ++ [(lbl, argOps)] } else j
                  have huidUpd : ∀ j ∈ st.allJps, (upd j).uid = j.uid := by
                    intro j _; dsimp only [upd]; split <;> rfl
                  have hupdMem : upd info ∈ (({ st with allJps := st.allJps.map upd }.addBlock
                      { label := lbl, phis := [], body := acc, term := .br (jpLabel uid) })).allJps :=
                    List.mem_map_of_mem himem
                  obtain ⟨info2', hi2', hc2'⟩ := htd.sub_st2.2.2 (upd info) hupdMem
                  have hcoreUpd : JPCoreEq (upd info) info := by
                    dsimp only [upd]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                  have hc2Info : JPCoreEq info2' info := hc2'.trans hcoreUpd
                  have heqInfo2 : info2' = info2 :=
                    eq_of_mem_uid hWF2.1.1 hi2' hi2 ((hc2Info.1.trans hiUid).trans hu2.symm)
                  subst heqInfo2
                  have hparamsEq : info.params = paramsO := hc2Info.2.2.1.symm.trans hp2
                  have hpsTy : ∀ p ∈ info.params, tp p.ty = true := (htbl.2 info himem).2.1
                  have hlenPsArgs : info.params.length = args.length := by
                    have hpm : paramsO.map (·.ty) = ptys := hjePtys
                    rw [hparamsEq, ← hc, ← hpm, List.length_map]
                  obtain ⟨hlenOps, hopsOld, htlArgs⟩ :=
                    jmpArgs_rel hInj hE hV info.params args argVals argOps hpsTy hlenPsArgs hargsO hmapOps
                  have hmInc1 : (lbl, argOps) ∈
                      incomingOf (({ st with allJps := st.allJps.map upd }.addBlock
                        { label := lbl, phis := [], body := acc, term := .br (jpLabel uid) })).allJps uid := by
                    simp only [LowerState.addBlock, incomingOf]
                    rw [find_uid_map_pres2 upd huidUpd uid, hfi]
                    dsimp only [Option.map, upd]
                    simp [hiUid]
                  have hmInc2 : (lbl, argOps) ∈ incomingOf st2.allJps uid :=
                    htd.sub_st2.2.1 uid (lbl, argOps) hmInc1
                  rw [hparamsEq] at hlenOps htlArgs
                  obtain ⟨phiBlk, lv, mem', v, ty, hfb, hexPhi, hQv, hvl, htyRt, htpTy, hvn⟩ :=
                    hCont σ lbl argOps argVals env' h Q st.nextTmp st.nextJpUid
                      hP hmInc2 hlenOps hopsOld htlArgs hbindO hObody
                  refine ⟨{ label := lbl, phis := [], body := acc, term := .br (jpLabel uid) },
                    lv, mem', v, ty, by simp [LowerState.addBlock], rfl, rfl, ?_,
                    hQv, hvl, htyRt, htpTy, hvn⟩
                  intro k hk
                  simp only [jFuel, hjf] at hk
                  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
                  rw [execBlockBy.eq_2]
                  simp [evalPhis, commitPhis, hx, hfb, hexPhi j (by omega)]
    all_goals simp [jCode] at hc

/-- **Declaration-level simulation for `jCode`** (`lowerDeclToFn` with `drainDeferredJPs` and
    `attachJPPhis`, with `LabelsNodup` discharged automatically). -/
theorem jCode_decl_sim {cl tp localSigs ext fuel d fn exts vals args env prog h Q}
    (R : RunCall) (mem : ByteMem) (globals : List (GlobalSym × BitVec 64))
    (hInj : ∀ a b, tp a = true → tp b = true → llvmTypeOfLNIR a = llvmTypeOfLNIR b → a = b)
    (HC : CallSim R prog tp cl localSigs ∧ CallSim R prog tp cl ext)
    (hjc : jCode cl tp [] d.body = true)
    (hpt : ∀ p ∈ d.params, tp p.ty = true)
    (hl : lowerDeclToFn localSigs d fuel ext = some (fn, exts))
    (hA : ArgsLL d.params vals args) (hN : ArgsNorm vals)
    (hb : bindParamList d.params vals [] = some env)
    (hO : OmniEval prog env [] h d.body Q) :
    ∃ entry rest σ lv mem' v ty,
      fn.blocks = entry :: rest ∧
      bindArgs { mem := mem, globals := globals } fn.params args = some σ ∧
      (∀ k, jFuel [] d.body ≤ k → execBlockBy R fn (k + 1) σ entry = .returned (some lv) mem') ∧
      Q v h ∧ ValLL ty v lv ∧ llvmTypeOfLNIR ty = llvmTypeOfLNIR d.retTy ∧
      tp ty = true ∧ ValNorm v := by
  simp only [lowerDeclToFn, List.forIn_pure_yield_eq_foldl] at hl
  split at hl
  · simp at hl
  · have hE0 : EnvLL ({ localSigs := localSigs, externSigs := ext } : LowerState) []
        { mem := mem, globals := globals } := by
      intro x ty op hx; simp [LowerState.lookupVar?] at hx
    obtain ⟨ps', σ, h1, h2, h3, _, _⟩ := paramLoop_inv d.params vals args
      ({ localSigs := localSigs, externSigs := ext } : LowerState) [] [] env _ hA hN hE0 hb
    have hfold : List.foldl (fun (b : LowerState × List LLVMParam) (a : Param) =>
        ((b.fst.freshVarReg a.id).snd.bindVar a.id a.ty (Operand.reg (b.fst.freshVarReg a.id).fst),
          b.snd ++ [({ name := (b.fst.freshVarReg a.id).fst, ty := llvmTypeOfLNIR a.ty } : LLVMParam)]))
        (({ localSigs := localSigs, externSigs := ext } : LowerState), ([] : List LLVMParam)) d.params =
        d.params.foldl paramStep ({ localSigs := localSigs, externSigs := ext }, []) := rfl
    rw [hfold] at hl
    simp only [pure, bind, Option.bind] at hl
    cases fuel with
    | zero =>
      have hz : lowerCodeCFG (llvmTypeOfLNIR d.retTy) 0 "entry" [] []
          (d.params.foldl paramStep ({ localSigs := localSigs, externSigs := ext }, [])).1 d.body = none := rfl
      rw [hz] at hl; cases hl
    | succ f =>
      let st0 := (d.params.foldl paramStep ({ localSigs := localSigs, externSigs := ext }, [])).1
      cases hst1 : lowerCodeCFG (llvmTypeOfLNIR d.retTy) (f + 1) "entry" [] [] st0 d.body with
      | none => rw [hst1] at hl; cases hl
      | some st1 =>
        rw [hst1] at hl
        dsimp only at hl
        cases hd : drainDeferredJPs (llvmTypeOfLNIR d.retTy) (f + 1) (f + 1) st1 with
        | none => rw [hd] at hl; cases hl
        | some st2 =>
          rw [hd] at hl
          dsimp only at hl
          cases ha : attachJPPhis st2 with
          | none => rw [ha] at hl; cases hl
          | some finalBlocks =>
            rw [ha] at hl
            simp only [Option.some.injEq, Prod.mk.injEq] at hl
            obtain ⟨rfl, rfl⟩ := hl
            obtain ⟨hb0, hj0, hnb0, hnj0, ha0⟩ :=
              paramFold_presJ d.params ({ localSigs := localSigs, externSigs := ext }, [])
            have htbl0 : JPTblOK cl tp st0 :=
              ⟨by rw [hj0, hnj0]; rfl, fun _ hx => by rw [hj0] at hx; simp at hx⟩
            have hs1 := jCode_cfg_inv cl tp _ (f + 1) [] "entry" [] st0 d.body st1 htbl0 hjc hst1
            obtain ⟨hwf1, _⟩ := entry_wf_of_cfg hb0 hj0 hnb0 hnj0 hs1
            obtain ⟨hwf2, _⟩ := drain_inv (f + 1) hwf1 hd
            have hAt := attachJPPhis_inv hwf2 ha
            let fnOut : LLVMFn :=
              { name := d.name, retTy := llvmTypeOfLNIR d.retTy,
                params := (d.params.foldl paramStep ({ localSigs := localSigs, externSigs := ext }, [])).2,
                blocks := finalBlocks, cc := .ccc }
            have hFn : FnHas fnOut finalBlocks := fnHas_of_nodup (fn := fnOut) hAt.2.1
            have hJ0 : JPCtxSim (llvmTypeOfLNIR d.retTy) R prog fnOut tp st2 (fun _ => True) [] []
                st0.activeJps [] := by
              intro id _ _ hx; simp at hx
            have hFr0 : FrameInv st0.nextTmp st0.nextJpUid (fun _ => True) :=
              ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
            obtain ⟨blk, lv, mem', v, ty, b1, b2, _, b4, b5, b6, b7, b8, b9⟩ :=
              jCode_sim (llvmTypeOfLNIR d.retTy) R prog fnOut cl tp hInj localSigs ext HC
                (f + 1) st2 hwf2 ha d.body [] [] (f + 1) "entry" [] st0 st1 (fun _ => True)
                env [] h Q σ σ htbl0 hjc hst1 (ToDrain.of_direct hwf1 hd) rfl h3.toJ
                hFr0 trivial hJ0 hO
                (paramFold_sigs d.params _).1 (paramFold_sigs d.params _).2
                (paramFold_varTy d.params _ (fun x ty op hx => by simp [LowerState.lookupVar?] at hx) hpt)
            -- Show `finalBlocks = blk :: rest`:
            obtain ⟨_, more, t, rest1, hsh1, _⟩ := lowerCodeCFG_shape (jCode_lf [] d.body hjc) hst1
            rw [hb0, List.nil_append] at hsh1
            have hsub12 := (drain_mono_blocks_inc (f + 1) hwf1 hd).1
            have hhdSt2 : { label := "entry", phis := [], body := [] ++ more, term := t } ∈ st2.blocks :=
              hsub12 _ (by rw [hsh1]; exact List.mem_cons_self ..)
            have hhdFn : { label := "entry", phis := [], body := [] ++ more, term := t } ∈ finalBlocks :=
              hAt.2.2.1 _ hhdSt2 (fun u => entry_ne_jpLabel u)
            have hblkFn : blk ∈ finalBlocks :=
              hAt.2.2.1 blk (hsub12 blk b1) (fun u => by rw [b2]; exact entry_ne_jpLabel u)
            have hfind1 := hFn _ hhdFn
            have hfind2 := hFn _ hblkFn
            rw [b2] at hfind2
            dsimp only at hfind1
            rw [hfind1] at hfind2
            cases hfind2
            have hdPfx : ∀ bdg {sA sB : LowerState},
                JPStateWF cl tp sA →
                drainDeferredJPs (llvmTypeOfLNIR d.retTy) bdg (f + 1) sA = some sB →
                ∃ extra, sB.blocks = sA.blocks ++ extra := by
              intro bdg
              induction bdg with
              | zero => intro _ _ _ hx; simp [drainDeferredJPs] at hx
              | succ bdg ihBdg =>
                intro sA sB hwfA hx
                unfold drainDeferredJPs at hx
                cases hfd : sA.allJps.find? (fun i => !i.incoming.isEmpty && !i.elaborated) with
                | none => simp [hfd] at hx; subst hx; exact ⟨[], by simp⟩
                | some inf =>
                  simp only [hfd, List.forIn_pure_yield_eq_foldl] at hx
                  simp only [pure, bind, Option.bind] at hx
                  have hbEq : List.foldl (fun (b : LowerState) (a : Param) =>
                      b.bindVar a.id a.ty (.reg (jpPhiReg inf.uid a.id)))
                      { sA with
                        allJps := List.map (fun j => if j.uid == inf.uid then { j with elaborated := true } else j) sA.allJps
                        varTys := inf.capVars, varOps := inf.capOps, activeJps := inf.capActiveJps }
                      inf.params = jpBodySt sA inf := rfl
                  rw [hbEq] at hx
                  cases hlc : lowerCodeCFG (llvmTypeOfLNIR d.retTy) (f + 1) (jpLabel inf.uid) [] []
                      (jpBodySt sA inf) inf.body with
                  | none => rw [hlc] at hx; cases hx
                  | some sAfter =>
                    rw [hlc] at hx
                    dsimp only at hx
                    obtain ⟨hwfAf, _⟩ := drain_step_wf hwfA hfd hlc
                    obtain ⟨ex2, hex2⟩ := ihBdg hwfAf hx
                    have him : inf ∈ sA.allJps := List.mem_of_find?_eq_some hfd
                    obtain ⟨_, _, actI, hbI⟩ := hwfA.1.2 inf him
                    obtain ⟨_, mI, tI, ex1, hex1, _⟩ := lowerCodeCFG_shape (jCode_lf actI inf.body hbI) hlc
                    have hbbI : (jpBodySt sA inf).blocks = sA.blocks :=
                      (jpParamsFold_pres inf.uid inf.params _).2.1
                    rw [hbbI] at hex1
                    exact ⟨({ label := jpLabel inf.uid, phis := [], body := [] ++ mI, term := tI } :: ex1) ++ ex2,
                      by rw [hex2, hex1, List.append_assoc]⟩
            obtain ⟨extra, hextra⟩ := hdPfx (f + 1) hwf1 hd
            rw [hsh1, List.cons_append] at hextra
            have hlblEq : finalBlocks.map (·.label) = st2.blocks.map (·.label) := hAt.1
            rw [hextra, List.map_cons] at hlblEq
            cases hfb : finalBlocks with
            | nil => rw [hfb] at hlblEq; simp at hlblEq
            | cons hdBlk restFn =>
              rw [hfb, List.map_cons, List.cons.injEq] at hlblEq
              have hhdMem : hdBlk ∈ finalBlocks := by rw [hfb]; exact List.mem_cons_self ..
              have hfindHd := hFn hdBlk hhdMem
              rw [hlblEq.1] at hfindHd
              dsimp only at hfindHd
              rw [hfind1] at hfindHd
              cases hfindHd
              exact ⟨_, restFn, σ, lv, mem', v, ty, rfl, by simpa [h1] using h2,
                by simpa only [fnOut, hfb] using b4, b5, b6, b7, b8, b9⟩

/-- `jCode_decl_sim` lifted through `execFn`. -/
theorem jCode_execFn {cl tp localSigs ext fuel d fn exts vals args env prog h Q} (ll : LLVMModule)
    (mem0 : ByteMem) (globals : List (GlobalSym × BitVec 64)) (k : Nat) (hk : jFuel [] d.body ≤ k)
    (hg : initGlobals ll = some (mem0, globals))
    (hInj : ∀ a b, tp a = true → tp b = true → llvmTypeOfLNIR a = llvmTypeOfLNIR b → a = b)
    (HC : CallSim (runCallWith ll (k + 1)) prog tp cl localSigs ∧
          CallSim (runCallWith ll (k + 1)) prog tp cl ext)
    (hjc : jCode cl tp [] d.body = true)
    (hpt : ∀ p ∈ d.params, tp p.ty = true)
    (hl : lowerDeclToFn localSigs d fuel ext = some (fn, exts))
    (hA : ArgsLL d.params vals args) (hN : ArgsNorm vals)
    (hb : bindParamList d.params vals [] = some env)
    (hO : OmniEval prog env [] h d.body Q) :
    ∃ lv v ty,
      execFn ll fn args (k + 1) = .returned (some lv) ∧ Q v h ∧ ValLL ty v lv ∧
      llvmTypeOfLNIR ty = llvmTypeOfLNIR d.retTy := by
  obtain ⟨entry, rest, σ, lv, mem', v, ty, hfb, hbind, hex, hQ, hv, ht, _, _⟩ :=
    jCode_decl_sim (runCallWith ll (k + 1)) mem0 globals hInj HC hjc hpt hl hA hN hb hO
  refine ⟨lv, v, ty, ?_, hQ, hv, ht⟩
  simp [execFn, hg, hfb, hbind, execBlock, hex k hk, calleeResToOutcome]

/-! ## 5. Interprocedural module theorem (`callModJOK`, `callsimJ_ind`, `lower_sim_callJ_closed`) -/

mutual
/-- All types bound inside `jCode` (including `cases` default arms and `.jp` parameters/bodies). -/
def cTysJ : Code → List LNIRType
  | .letLit _ t _ k => t :: cTysJ k
  | .letOp _ t _ _ k => t :: cTysJ k
  | .call _ t _ _ k => t :: cTysJ k
  | .guard _ f r => cTysJ f ++ cTysJ r
  | .cases _ alts none => aTysJ alts
  | .cases _ alts (some c) => aTysJ alts ++ cTysJ c
  | .jp _ ps body k => ps.map (·.ty) ++ cTysJ body ++ cTysJ k
  | _ => []

def aTysJ : List (Alt Code) → List LNIRType
  | [] => []
  | .litAlt _ b :: r => cTysJ b ++ aTysJ r
  | .ctorAlt _ _ _ b :: r => cTysJ b ++ aTysJ r
end

/-- All types mentioned in signatures, join-point parameters, and bodies of `m`. -/
def modTysJ (m : Module) : List LNIRType :=
  m.decls.flatMap fun d => d.retTy :: d.params.map (·.ty) ++ cTysJ d.body

mutual
/-- All callees mentioned in `jCode` (including `cases` default arms and `.jp` bodies). -/
def cCalleesJ : Code → List String
  | .letLit _ _ _ k => cCalleesJ k
  | .letOp _ _ _ _ k => cCalleesJ k
  | .call _ _ f _ k => f :: cCalleesJ k
  | .guard _ f r => cCalleesJ f ++ cCalleesJ r
  | .cases _ alts none => aCalleesJ alts
  | .cases _ alts (some c) => aCalleesJ alts ++ cCalleesJ c
  | .jp _ _ body k => cCalleesJ body ++ cCalleesJ k
  | _ => []

def aCalleesJ : List (Alt Code) → List String
  | [] => []
  | .litAlt _ b :: r => cCalleesJ b ++ aCalleesJ r
  | .ctorAlt _ _ _ b :: r => cCalleesJ b ++ aCalleesJ r
end

/-- Topological call order for `jCode` modules (untrusted; checked by `callModJOK`). -/
def topoJ (m : Module) : List String :=
  (List.range (m.decls.length + 1)).foldl (fun acc _ =>
    acc ++ ((m.decls.filter fun d => !acc.contains d.name &&
      (cCalleesJ d.body).all (acc.contains ·)).map (·.name)).eraseDups) []

/-- **Decidable call- and join-point-admitting module fragment.** -/
def callModJOK (m : Module) : Bool :=
  lfModule m && tyInj (modTysJ m) && m.decls.all fun d =>
    jCode (before (topoJ m) d.name) (fun t => decide (t ∈ modTysJ m)) [] d.body &&
    decide (jFuel [] d.body ≤ 4096) &&
    d.params.all (fun p => decide (p.ty ∈ modTysJ m)) && decide (d.retTy ∈ modTysJ m) &&
    decide ((topoJ m).idxOf d.name < (topoJ m).length) && !d.name.startsWith "llvm."

/-- `CallSim` discharged by induction along `topoJ m`. -/
theorem callsimJ_ind (ext : ExtOracle) {m ll} (hchk : callModJOK m = true)
    (hl : lowerModuleFrag m = some ll) :
    ∀ i k, 4097 * i ≤ k → CallSim (runCallWith ll k) (progOf ext m)
      (fun t => decide (t ∈ modTysJ m))
      (fun f => decide ((topoJ m).idxOf f < i)) (sigsOf m) := by
  simp only [callModJOK, Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨⟨hlf, hinj⟩, hall⟩ := hchk
  have hInjTp : ∀ a b, decide (a ∈ modTysJ m) = true → decide (b ∈ modTysJ m) = true →
      llvmTypeOfLNIR a = llvmTypeOfLNIR b → a = b :=
    fun _ _ ha hb he => tyInj_eq hinj (of_decide_eq_true ha) (of_decide_eq_true hb) he
  intro i
  induction i with
  | zero => intro k _ σ r ty f f' pTys rTy tys vals h Qmid lvs ho; simp at ho
  | succ i ih =>
    intro k hk σ r ty f f' pTys rTy tys vals h Qmid lvs ho hfind hpt hrt hT hty htl hsem
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨d, hd, rfl, rfl⟩ := sigs_find hfind
    have hdm : d ∈ m.decls := List.mem_of_find?_eq_some hd
    have hname : d.name = f := by simpa using List.find?_some hd
    obtain ⟨⟨⟨⟨⟨hjc, hjf⟩, hps⟩, hret⟩, _⟩, hllvm⟩ := hall d hdm
    have hjf' : jFuel [] d.body ≤ 4096 := of_decide_eq_true hjf
    rcases hsem with ⟨d', env, hd', hb, hO⟩ | ⟨hd', _⟩
    · have hd'' : m.decls.find? (·.name == f) = some d' := hd'
      rw [hd] at hd''; cases hd''
      have htys : tys = d.params.map (·.ty) :=
        map_inj hinj _ _ (fun t ht => by simpa using hT t ht)
          (fun t ht => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht; simpa using hps p hp) hpt.symm
      subst htys
      obtain ⟨hA, hN⟩ := tys_args d.params vals lvs htl
      have hty' : ty = d.retTy := tyInj_eq hinj (by simpa using hty) (by simpa using hret) hrt.symm
      obtain ⟨fn, e, hfn, hle⟩ := fn_of_decl hl hlf hdm
      have hext : m.externSigs = [] := by
        simp only [lfModule, Bool.and_eq_true, List.isEmpty_iff] at hlf; exact hlf.1
      have HC' : CallSim (runCallWith ll k') (progOf ext m) (fun t => decide (t ∈ modTysJ m))
          (before (topoJ m) d.name) (sigsOf m) ∧
          CallSim (runCallWith ll k') (progOf ext m) (fun t => decide (t ∈ modTysJ m))
          (before (topoJ m) d.name) m.externSigs := by
        refine ⟨CallSim.mono ?_ (ih k' (by omega)), by rw [hext]; exact CallSim.nil _ _ _ _⟩
        intro g hg
        simp only [before, decide_eq_true_eq] at hg ⊢
        simp only [decide_eq_true_eq] at ho
        rw [← hname] at ho; omega
      obtain ⟨entry, rest, σc, lv, mem', v, ty', hfb, hbind, hex, hQ, hv, hlt, htp', hvn⟩ :=
        jCode_decl_sim (runCallWith ll k') σ.mem σ.globals hInjTp HC' hjc hps hle hA hN hb hO
      have : ty' = d.retTy := tyInj_eq hinj (by simpa using htp') (by simpa using hret) hlt
      subst this; subst hty'
      refine ⟨lv, mem', v, ?_, hQ, hv, hvn⟩
      obtain ⟨hi1, hi2⟩ := intrinsic_none (f := d.name) (by simpa using hllvm) lvs
      have hcc := lowerDeclToFn_cc hle
      subst hname
      simp [runCallWith, hi1, hi2, hfn, hcc, hfb, hbind, hex k' (by omega)]
    · have hd'' : m.decls.find? (·.name == f) = none := hd'
      rw [hd] at hd''; cases hd''

/-- **Closed module-level simulation for `callModJOK` modules (DAG join points, default `cases`
    arms, and internal calls).** -/
theorem lower_sim_callJ_closed (ext : ExtOracle) {m ll} (hchk : callModJOK m = true)
    (hl : lowerModuleFrag m = some ll) :
    ∀ d fn vals args env h Q, m.decls.find? (·.name == d.name) = some d →
      ll.fns.find? (·.name == d.name) = some fn → ArgsLL d.params vals args → ArgsNorm vals →
      bindParamList d.params vals [] = some env → OmniEval (progOf ext m) env [] h d.body Q →
      ∀ k, 4097 * (topoJ m).length + 4096 ≤ k →
        ∃ lv v ty, execFn ll fn args (k + 1) = .returned (some lv) ∧
        Q v h ∧ ValLL ty v lv ∧ llvmTypeOfLNIR ty = llvmTypeOfLNIR d.retTy := by
  intro d fn vals args env h Q hd hfn hA hN hb hO k hk
  simp only [callModJOK, Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨⟨hlf, hinj⟩, hall⟩ := hchk
  have hInjTp : ∀ a b, decide (a ∈ modTysJ m) = true → decide (b ∈ modTysJ m) = true →
      llvmTypeOfLNIR a = llvmTypeOfLNIR b → a = b :=
    fun _ _ ha hb he => tyInj_eq hinj (of_decide_eq_true ha) (of_decide_eq_true hb) he
  have hraw := hl
  rw [lowerModuleFrag_accepts hlf] at hraw
  simp only [lowerModuleChecked, Option.bind] at hraw
  cases ha : assembleModule m with
  | none => simp [ha] at hraw
  | some l0 =>
    simp only [ha] at hraw
    have e := verify_eq hraw
    rw [e] at hfn ⊢
    obtain ⟨hgl, hnds, hsrc, _⟩ := assemble_inv ha
    have hdm : d ∈ m.decls := List.mem_of_find?_eq_some hd
    have hfm : fn ∈ l0.fns := List.mem_of_find?_eq_some hfn
    have hname : fn.name = d.name := by simpa using List.find?_some hfn
    obtain ⟨d', hd', _, hle⟩ := hsrc fn hfm
    have heqD : d' = d := eq_of_name _ hnds d' hd' d hdm (by rw [← lowerDeclToFn_name hle, hname])
    subst heqD
    obtain ⟨⟨⟨⟨⟨hjc, hjf⟩, hps⟩, _⟩, _⟩, _⟩ := hall d' hdm
    have hjf' : jFuel [] d'.body ≤ k := by
      have := of_decide_eq_true hjf
      omega
    have hg : initGlobals l0 = some ({}, []) := by simp [initGlobals, initGlobalsAux, hgl]
    have hext : m.externSigs = [] := by
      simp only [lfModule, Bool.and_eq_true, List.isEmpty_iff] at hlf; exact hlf.1
    have HCk : CallSim (runCallWith l0 (k + 1)) (progOf ext m) (fun t => decide (t ∈ modTysJ m))
        (before (topoJ m) d'.name) (sigsOf m) ∧
        CallSim (runCallWith l0 (k + 1)) (progOf ext m) (fun t => decide (t ∈ modTysJ m))
        (before (topoJ m) d'.name) m.externSigs := by
      have hcs := callsimJ_ind ext
        (by
          simp only [callModJOK, Bool.and_eq_true, List.all_eq_true]
          exact ⟨⟨hlf, hinj⟩, hall⟩)
        hl (topoJ m).length (k + 1) (by omega)
      rw [e] at hcs
      refine ⟨CallSim.mono ?_ hcs, by rw [hext]; exact CallSim.nil _ _ _ _⟩
      intro g hg
      have hord := (hall d' hdm).1.2
      simp only [before, decide_eq_true_eq] at hg hord ⊢
      omega
    exact jCode_execFn l0 {} [] k hjf' hg hInjTp HCk hjc hps hle hA hN hb hO

end LeanNative.Proofs.Lowering.LowerSim
