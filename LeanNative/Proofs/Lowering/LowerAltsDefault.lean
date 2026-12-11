import LeanNative.Proofs.Lowering.LowerTree

/-!
# Track B: scalar `cases` with a default arm (the alternative chain)

`emitScalarAlts` lowers a scalar `cases` as a chain of compare blocks. With a default arm, the last
miss block holds the lowered default instead of `unreachable`. This file proves the chain lemma
again, for **any** code predicate `ok` that has a structure bound (`HS`) and a simulation (`HT`),
and for any `dflt : Option Code` with `dflt.all ok`. `tree_sim` then needs to be extended over the
larger predicate. `alts_sim` is the `ok := tCode cl tp`, `dflt := none` instance.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR

/-- Word-literal alternatives whose bodies satisfy `ok`. -/
def wAlts (ok : Code → Bool) : List (Alt Code) → Bool
  | [] => true
  | .litAlt (.word _ _) b :: r => ok b && wAlts ok r
  | _ :: _ => false

/-- `TSim` over an arbitrary code predicate. -/
def TSimG (rt : LLVMType) (R : RunCall) (prog : ProgEnv) (J : JPEnv) (fn : LLVMFn) (ok : Code → Bool)
    (tp : LNIRType → Bool) (L E : List (String × List LNIRType × LNIRType)) (f : Nat) : Prop :=
  ∀ lbl acc st c st' env h Q σ0 σ, ok c = true →
    lowerCodeCFG rt f lbl [] acc st c = some st' → execInstrsBy R σ0 acc = .inr σ →
    EnvLL st env σ → OmniEval prog env J h c Q → FnHas fn st'.blocks → st.localSigs = L → st.externSigs = E → VarTy st tp →
    ∃ blk lv mem' v ty, blk ∈ st'.blocks ∧ blk.label = lbl ∧ blk.phis = [] ∧
      (∀ k, f ≤ k → execBlockBy R fn (k + 1) σ0 blk = .returned (some lv) mem') ∧
      Q v h ∧ ValLL ty v lv ∧ llvmTypeOfLNIR ty = rt ∧ tp ty = true ∧ ValNorm v

theorem altsD_struct (ok : Code → Bool) (rt : LLVMType) (dflt : Option Code) (hd : dflt.all ok = true)
    (sop : Operand) (sv so sj) (s : ScalarTy) (w : IntWidth) (N : Nat)
    (HS : ∀ rf < N, ∀ lbl acc st c st', ok c = true → lowerCodeCFG rt rf lbl [] acc st c = some st' → SRes st st') :
    ∀ alts rem lbl ins cur st', rem ≤ N → wAlts ok alts = true →
      lowerCodeCFG.emitScalarAlts rt dflt sop sv so sj s w rem lbl [] ins cur alts = some st' → SRes cur st' := by
  intro alts
  induction alts with
  | nil =>
    intro rem lbl ins cur st' hr _ hl
    rcases rem with _ | rf
    · simp [lowerCodeCFG.emitScalarAlts] at hl
    cases dflt with
    | none =>
      simp [lowerCodeCFG.emitScalarAlts, LowerState.addBlock] at hl
      subst hl
      exact ⟨Nat.le_refl _, rfl, rfl, rfl, _, rfl⟩
    | some dc =>
      simp only [lowerCodeCFG.emitScalarAlts] at hl
      exact HS rf (by omega) lbl ins { cur with varTys := sv, varOps := so, activeJps := sj } dc st' (by simpa using hd) hl
  | cons alt more ih =>
    intro rem lbl ins cur st' hr ht hl
    rcases rem with _ | rf
    · simp [lowerCodeCFG.emitScalarAlts] at hl
    cases alt with
    | ctorAlt => simp [wAlts] at ht
    | litAlt l b =>
      cases l with
      | imm => simp [wAlts] at ht
      | unit => simp [wAlts] at ht
      | word s' bv =>
        simp only [wAlts, Bool.and_eq_true] at ht
        by_cases hs : s' = s
        · subst hs
          simp [lowerCodeCFG.emitScalarAlts] at hl
          obtain ⟨s5, h5, h6⟩ := Option.bind_eq_some_iff.1 hl
          obtain ⟨a1, a2, l1, x1, r1, e1⟩ := HS rf (by omega) _ _ _ b s5 ht.1 h5
          obtain ⟨b1, b2, l2, x2, r2, e2⟩ := ih rf _ _ _ _ (by omega) ht.2 h6
          refine ⟨Nat.le_trans (Nat.le_succ _) (Nat.le_trans a1 b1), b2.trans a2, l2.trans l1, x2.trans x1, ?_⟩
          rw [e2, e1]
          simp only [LowerState.addBlock, LowerState.freshTmp, LowerState.freshBlk, List.append_assoc]
          exact ⟨_, rfl⟩
        · simp [lowerCodeCFG.emitScalarAlts, hs] at hl

/-- **The chain lemma with a default arm.** -/
theorem altsD_sim (ok : Code → Bool) (rt : LLVMType) (R : RunCall) (prog : ProgEnv) (J : JPEnv) (fn : LLVMFn)
    (tp : LNIRType → Bool) (L E : List (String × List LNIRType × LNIRType)) (dflt : Option Code)
    (hd : dflt.all ok = true)
    (sop : Operand) (st0 : LowerState) (sj) (s : ScalarTy) (N : Nat) (env : VarEnv) (h : Heap) (Q)
    (v : BitVec 64) (hv : s.clamp v = v) (hsop : OpOld st0.nextTmp sop) (hV0 : VarTy st0 tp)
    (HS : ∀ rf < N, ∀ lbl acc st c st', ok c = true → lowerCodeCFG rt rf lbl [] acc st c = some st' → SRes st st')
    (HT : ∀ rf < N, TSimG rt R prog J fn ok tp L E rf) :
    ∀ alts rem lbl ins cur st' σ0 σ env' br, rem ≤ N → wAlts ok alts = true →
      lowerCodeCFG.emitScalarAlts rt dflt sop st0.varTys st0.varOps sj s (intWidthOfScalar s) rem lbl [] ins cur alts
        = some st' →
      execInstrsBy R σ0 ins = .inr σ → EnvLL st0 env σ → st0.nextTmp ≤ cur.nextTmp →
      evalOperand σ sop = .bits (intWidthOfScalar s) (tr s v) →
      matchCases (.word s v) h env alts dflt = some (env', br) → OmniEval prog env' J h br Q →
      FnHas fn st'.blocks → cur.localSigs = L → cur.externSigs = E →
      ∃ blk lv mem' v ty, blk ∈ st'.blocks ∧ blk.label = lbl ∧ blk.phis = [] ∧
        (∀ k, rem ≤ k → execBlockBy R fn (k + 1) σ0 blk = .returned (some lv) mem') ∧
        Q v h ∧ ValLL ty v lv ∧ llvmTypeOfLNIR ty = rt ∧ tp ty = true ∧ ValNorm v := by
  intro alts
  induction alts with
  | nil =>
    intro rem lbl ins cur st' σ0 σ env' br hr _ hl hx hE hn _ hm hO hF hcL hcX
    rcases rem with _ | rf
    · simp [lowerCodeCFG.emitScalarAlts] at hl
    cases dflt with
    | none => simp [matchCases] at hm
    | some dc =>
      simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      simp only [lowerCodeCFG.emitScalarAlts] at hl
      have hE' := hE.congr (st' := { cur with varTys := st0.varTys, varOps := st0.varOps, activeJps := sj })
        rfl rfl hn
      obtain ⟨blk, lv, mem', v', ty, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ :=
        HT rf (by omega) lbl ins _ dc st' env h Q σ0 σ (by simpa using hd) hl hx hE' hO hF hcL hcX
          (hV0.congr rfl rfl)
      exact ⟨blk, lv, mem', v', ty, b1, b2, b3, fun k hk => b4 k (by omega), b5, b6, b7, b8, b9⟩
  | cons alt more ih =>
    intro rem lbl ins cur st' σ0 σ env' br hr ht hl hx hE hn hs hm hO hF hcL hcX
    rcases rem with _ | rf
    · simp [lowerCodeCFG.emitScalarAlts] at hl
    cases alt with
    | ctorAlt => simp [wAlts] at ht
    | litAlt l b =>
      cases l with
      | imm => simp [wAlts] at ht
      | unit => simp [wAlts] at ht
      | word s' bv =>
        simp only [wAlts, Bool.and_eq_true] at ht
        by_cases hss : ¬ s' = s
        · simp [lowerCodeCFG.emitScalarAlts, hss] at hl
        have hss : s' = s := Decidable.of_not_not hss
        subst hss
        simp [lowerCodeCFG.emitScalarAlts] at hl
        obtain ⟨s5, h5, h6⟩ := Option.bind_eq_some_iff.1 hl
        obtain ⟨a1, -, l1, x1, r1, e1⟩ := HS rf (by omega) _ _ _ b s5 ht.1 h5
        obtain ⟨-, -, -, -, r2, e2⟩ := altsD_struct ok rt dflt hd sop _ _ _ s' _ N HS more rf _ _ _ _ (by omega) ht.2 h6
        have hsub5 : ∀ x ∈ s5.blocks, x ∈ st'.blocks := fun x hx => by rw [e2]; simp [hx]
        have hF5 : FnHas fn s5.blocks := fun x hx => hF x (hsub5 x hx)
        have hL : cBlk lbl ins cur.nextTmp sop s' bv cur.freshTmp.snd.freshBlk.fst
            cur.freshTmp.snd.freshBlk.snd.freshBlk.fst ∈ st'.blocks :=
          hsub5 _ (by rw [e1]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
        have hstep := cases_cmp R σ (tmpReg cur.nextTmp) bv v sop hv hs
        have hcx : execInstrsBy R σ0 (ins ++ [LLVMInstr.icmp (tmpReg cur.nextTmp) .eq (.int (intWidthOfScalar s'))
            sop (constWordOp s' bv)]) = .inr (bindReg σ (tmpReg cur.nextTmp) (.bits .i1
              (if (evalLit (Lit.word s' bv).normalized == Val.word s' v) then 1#1 else 0#1))) := by
          rw [execInstrsBy_append, hx]; simp [execInstrsBy, hstep]
        have hE1 := (hE.frameTmp (lv := .bits .i1
              (if (evalLit (Lit.word s' bv).normalized == Val.word s' v) then 1#1 else 0#1)) hn).prev (some lbl)
        simp only [matchCases] at hm
        by_cases ht0 : (evalLit (Lit.word s' bv).normalized == Val.word s' v) = true
        · rw [if_pos ht0] at hm
          simp only [Option.some.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          have hEh := hE1.congr (st' := hitSt (cur.freshTmp.snd.freshBlk.snd.freshBlk.snd.addBlock
              (cBlk lbl ins cur.nextTmp sop s' bv cur.freshTmp.snd.freshBlk.fst
                cur.freshTmp.snd.freshBlk.snd.freshBlk.fst)) st0.varTys st0.varOps sj) rfl rfl
            (by simp [hitSt, LowerState.addBlock, LowerState.freshTmp, LowerState.freshBlk]; omega)
          obtain ⟨blk, lv, mem', v', ty, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ :=
            HT rf (by omega) _ [] _ _ s5 env h Q _ _ ht.1 h5 rfl hEh hO hF5 hcL hcX (hV0.congr rfl rfl)
          refine ⟨_, lv, mem', v', ty, hL, rfl, rfl, ?_, b5, b6, b7, b8, b9⟩
          intro k hk
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          have hfb : findBlock fn _ = some blk := b2 ▸ hF blk (hsub5 blk b1)
          rw [execBlockBy.eq_2]
          have hb4 := b4 j (by omega)
          simp only [ht0, if_true, bindReg] at hb4
          simp [cBlk, evalPhis, commitPhis, hcx, ht0, hfb, evalOperand, lookupReg, bindReg]
          exact hb4
        · rw [if_neg ht0] at hm
          have ht1 : (evalLit (Lit.word s' bv).normalized == Val.word s' v) = false := by simpa using ht0
          have hsH : evalOperand { bindReg σ (tmpReg cur.nextTmp) (.bits .i1
              (if (evalLit (Lit.word s' bv).normalized == Val.word s' v) then 1#1 else 0#1)) with
              prevBlock := some lbl } sop = .bits (intWidthOfScalar s') (tr s' v) := by
            rw [evalOperand_prev _ _ hsop, evalOperand_bindReg_old _ hsop (fun r hr => tmpReg_fresh (hr.mono hn))]
            exact hs
          have hn5 : st0.nextTmp ≤ s5.nextTmp := by
            simp [LowerState.addBlock, LowerState.freshTmp, LowerState.freshBlk] at a1; omega
          obtain ⟨blk, lv, mem', v', ty, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ :=
            ih rf _ [] s5 st' _ _ env' br (by omega) ht.2 h6 rfl hE1 hn5 hsH hm hO hF
              (l1.trans hcL) (x1.trans hcX)
          refine ⟨_, lv, mem', v', ty, hL, rfl, rfl, ?_, b5, b6, b7, b8, b9⟩
          intro k hk
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          have hfb : findBlock fn _ = some blk := b2 ▸ hF blk b1
          have hb4 := b4 j (by omega)
          simp only [ht1, bindReg] at hb4
          rw [execBlockBy.eq_2]
          simp [cBlk, evalPhis, commitPhis, hcx, ht1, hfb, evalOperand, lookupReg, bindReg]
          exact hb4

end LeanNative.Proofs.Lowering.LowerSim
