import LeanNative.Proofs.Lowering.LowerAltsDefault

/-!
# Track B: the tree simulation with default arms (`tCodeD`)

`tCodeD` is `tCode` plus scalar `cases` with a default arm. `treeD_sim` restates `tree_sim` over
this larger fragment. The proof is `tree_sim`'s, with `alts_sim` replaced by the default-aware
`altsD_sim`. `tCode_tCodeD` shows the fragment only grows.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR

mutual
/-- `tCode` plus scalar `cases` with a default arm. -/
def tCodeD (cl : String → Bool) (tp : LNIRType → Bool) : Code → Bool
  | .ret _ => true
  | .letLit _ ty (.word _ _) k => tp ty && tCodeD cl tp k
  | .letLit _ ty .unit k => tp ty && tCodeD cl tp k
  | .letOp _ ty op args k => opOK op args && tp ty && tCodeD cl tp k
  | .guard g f r => gSimple g && tCodeD cl tp f && tCodeD cl tp r
  | .cases _ alts none => !alts.isEmpty && tAltsD cl tp alts
  | .cases _ alts (some c) => !alts.isEmpty && tAltsD cl tp alts && tCodeD cl tp c
  | .call _ ty f _ k => cl f && tp ty && ty != .unit && !f.startsWith "lean_native_rt_" && tCodeD cl tp k
  | _ => false

def tAltsD (cl : String → Bool) (tp : LNIRType → Bool) : List (Alt Code) → Bool
  | [] => true
  | .litAlt (.word _ _) b :: r => tCodeD cl tp b && tAltsD cl tp r
  | _ :: _ => false
end

theorem tAltsD_w {cl tp} : ∀ alts, tAltsD cl tp alts = wAlts (tCodeD cl tp) alts
  | [] => rfl
  | .litAlt (.word _ _) b :: r => by simp [tAltsD, wAlts, tAltsD_w r]
  | .litAlt (.imm _) _ :: _ => rfl
  | .litAlt .unit _ :: _ => rfl
  | .ctorAlt .. :: _ => rfl

mutual
theorem tCode_tCodeD {cl tp} : ∀ c, tCode cl tp c = true → tCodeD cl tp c = true
  | .ret _, _ => rfl
  | .letLit _ _ (.word _ _) k, h => by simp only [tCode, tCodeD, Bool.and_eq_true] at h ⊢; exact ⟨h.1, tCode_tCodeD k h.2⟩
  | .letLit _ _ .unit k, h => by simp only [tCode, tCodeD, Bool.and_eq_true] at h ⊢; exact ⟨h.1, tCode_tCodeD k h.2⟩
  | .letOp _ _ _ _ k, h => by simp only [tCode, tCodeD, Bool.and_eq_true] at h ⊢; exact ⟨h.1, tCode_tCodeD k h.2⟩
  | .guard _ f r, h => by
    simp only [tCode, tCodeD, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, tCode_tCodeD f h.1.2⟩, tCode_tCodeD r h.2⟩
  | .cases _ alts none, h => by
    simp only [tCode, tCodeD, Bool.and_eq_true] at h ⊢; exact ⟨h.1, tAlts_tAltsD alts h.2⟩
  | .call _ _ _ _ k, h => by simp only [tCode, tCodeD, Bool.and_eq_true] at h ⊢; exact ⟨h.1, tCode_tCodeD k h.2⟩
  | .letLit _ _ (.imm _) _, h | .alloc .., h | .reuse .., h | .rcInc .., h | .rcDec .., h
  | .cases _ _ (some _), h | .jp .., h | .jmp .., h | .unreachable, h => by simp [tCode] at h

theorem tAlts_tAltsD {cl tp} : ∀ alts, tAlts cl tp alts = true → tAltsD cl tp alts = true
  | [], _ => rfl
  | .litAlt (.word _ _) b :: r, h => by
    simp only [tAlts, tAltsD, Bool.and_eq_true] at h ⊢; exact ⟨tCode_tCodeD b h.1, tAlts_tAltsD r h.2⟩
  | .litAlt (.imm _) _ :: _, h | .litAlt .unit _ :: _, h | .ctorAlt .. :: _, h => by simp [tAlts] at h
end

theorem treeD_struct (cl : String → Bool) (tp : LNIRType → Bool) (rt : LLVMType) : ∀ fuel lbl acc st c st', tCodeD cl tp c = true →
    lowerCodeCFG rt fuel lbl [] acc st c = some st' → SRes st st' := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel IH =>
    rcases fuel with _ | n
    · intro lbl acc st c st' _ hl; simp [lowerCodeCFG] at hl
    have ih := IH n (Nat.lt_succ_self n)
    intro lbl acc st c st' hc hl
    cases c
    case ret x =>
      cases hxv : st.lookupVar? x with
      | none => simp [lowerCodeCFG, hxv] at hl
      | some p =>
        obtain ⟨ty, op⟩ := p
        simp [lowerCodeCFG, hxv, LowerState.addBlock] at hl
        obtain ⟨-, rfl⟩ := hl
        exact ⟨Nat.le_refl _, rfl, rfl, rfl, _, rfl⟩
    case letLit dst ty lit k =>
      cases lit with
      | word s bv =>
        by_cases hty : ty = .scalar s
        · subst hty; simp [lowerCodeCFG] at hl; simp only [tCodeD, Bool.and_eq_true] at hc
          exact ih lbl acc (st.bindVar _ _ _) k st' hc.2 hl
        · simp [lowerCodeCFG, hty] at hl
      | unit =>
        by_cases hty : ty = .unit
        · subst hty; simp [lowerCodeCFG] at hl; simp only [tCodeD, Bool.and_eq_true] at hc
          exact ih lbl acc (st.bindVar _ _ _) k st' hc.2 hl
        · simp [lowerCodeCFG, hty] at hl
      | imm t => simp [tCodeD] at hc
    case letOp dst ty op args k =>
      simp only [tCodeD, Bool.and_eq_true] at hc
      obtain ⟨⟨hc1, htp⟩, hc2⟩ := hc
      have hc : opOK op args = true ∧ tCodeD cl tp k = true := ⟨hc1, hc2⟩
      cases hp : lowerPrimOp st dst ty op args with
      | none => simp [lowerCodeCFG, hp] at hl
      | some p =>
        obtain ⟨ins, st1⟩ := p
        simp [lowerCodeCFG, hp] at hl
        obtain ⟨s1, s2, s3, s4, s5, -⟩ := op_step hc.1 hp
        obtain ⟨h1, h2, h4, h5, rest, h3⟩ := ih lbl _ _ k st' hc.2 hl
        exact ⟨Nat.le_trans s1 h1, h2.trans s3, h4.trans s4, h5.trans s5, rest, by rw [h3, s2]⟩
    case call dst ty f args k =>
      simp only [tCodeD, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨-, -⟩, hu⟩, hf⟩, hk⟩ := hc
      obtain ⟨_, _, _, _, st1, _, _, _, _, h1, h2, h3, h4, h5, _, _, _, hl2⟩ := lower_call_inv hu hf hl
      obtain ⟨a1, a2, a3, a4, rest, e⟩ := ih lbl _ _ k st' hk hl2
      refine ⟨Nat.le_trans (show st.nextTmp ≤ st1.nextTmp by omega) a1, a2.trans h3, a3.trans h4, a4.trans h5, rest, ?_⟩
      rw [e]; exact congrArg (· ++ rest) h2
    case guard g f r =>
      simp [tCodeD] at hc
      obtain ⟨⟨hg, hf⟩, hr⟩ := hc
      obtain ⟨cop, cins, st1, st5, hgc, h5, h6⟩ := lower_guard_inv hl
      obtain ⟨hs1, hn1⟩ := guard_struct hg hgc
      obtain ⟨a1, a2, l1, x1, r1, e1⟩ := ih _ _ _ f st5 hf h5
      obtain ⟨b1, b2, l2, x2, r2, e2⟩ := ih _ _ _ r st' hr h6
      have hb1 : st1.blocks = st.blocks := (congrArg LowerState.blocks hs1 :)
      have hj1 : st1.allJps = st.allJps := (congrArg LowerState.allJps hs1 :)
      simp only [gSt4, LowerState.addBlock, LowerState.freshBlk] at a1 a2 e1 b1 b2 e2
      refine ⟨Nat.le_trans hn1 (Nat.le_trans a1 b1), by rw [b2, a2, hj1],
        l2.trans (l1.trans (congrArg LowerState.localSigs hs1 :)),
        x2.trans (x1.trans (congrArg LowerState.externSigs hs1 :)), [gBlk st1 lbl acc cins cop] ++ r1 ++ r2, ?_⟩
      rw [e2, e1, hb1]; simp
    case cases scrut alts d =>
      obtain ⟨hc, hd⟩ : ((!alts.isEmpty) = true ∧ wAlts (tCodeD cl tp) alts = true) ∧ d.all (tCodeD cl tp) = true := by
        cases d <;> simp_all [tCodeD, tAltsD_w]
      cases hsv : st.lookupVar? scrut with
      | none => simp [lowerCodeCFG, hsv] at hl
      | some p =>
        obtain ⟨sty, sop⟩ := p
        cases sty with
        | scalar s =>
          simp [lowerCodeCFG, hsv] at hl
          exact altsD_struct (tCodeD cl tp) rt d hd sop _ _ _ s _ n (fun rf hrf => IH rf (by omega)) alts n _ _ _ _
            (Nat.le_refl _) hc.2 hl
        | unit => simp [lowerCodeCFG, hsv] at hl
        | obj =>
          rcases alts with _ | ⟨a, more⟩
          · simp at hc
          rcases n with _ | m <;> rcases a with _ | ⟨l, _⟩ <;> (try cases l) <;>
            first | (simp [wAlts] at hc; done) | (simp [lowerCodeCFG, hsv, lowerCodeCFG.emitObjAlts] at hl; done)
    all_goals simp [tCodeD] at hc

/-- The tree simulation: starting the lowered block `lbl` in a state whose `acc` prefix computes
    `σ`, execution returns a value related to every `LNIR0` result. -/
theorem treeD_sim (rt : LLVMType) (R : RunCall) (prog : ProgEnv) (J : JPEnv) (fn : LLVMFn) (cl : String → Bool) (tp : LNIRType → Bool)
    (L E : List (String × List LNIRType × LNIRType))
    (HC : CallSim R prog tp cl L ∧ CallSim R prog tp cl E) :
    ∀ fuel lbl acc st c st' env h Q σ0 σ, tCodeD cl tp c = true →
      lowerCodeCFG rt fuel lbl [] acc st c = some st' → execInstrsBy R σ0 acc = .inr σ →
      EnvLL st env σ → OmniEval prog env J h c Q → FnHas fn st'.blocks → st.localSigs = L →
      st.externSigs = E → VarTy st tp →
      ∃ blk lv mem' v ty, blk ∈ st'.blocks ∧ blk.label = lbl ∧ blk.phis = [] ∧
        (∀ k, fuel ≤ k → execBlockBy R fn (k + 1) σ0 blk = .returned (some lv) mem') ∧
        Q v h ∧ ValLL ty v lv ∧ llvmTypeOfLNIR ty = rt ∧ tp ty = true ∧ ValNorm v := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel IH =>
    rcases fuel with _ | n
    · intro lbl acc st c st' env h Q σ0 σ _ hl; simp [lowerCodeCFG] at hl
    have ih := IH n (Nat.lt_succ_self n)
    intro lbl acc st c st' env h Q σ0 σ hc hl hx hE hO hF hL hX hV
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
            evalTypedOperand σ rt op, σ.mem, _, ty, by simp, rfl, rfl, ?_, hQ, ?_, hty, hV x ty op hxv, h3⟩
          · intro k _; simp [execBlockBy, evalPhis, commitPhis, hx]
          · rcases h4 with ⟨r, rfl, -⟩ | ⟨w, b, rfl⟩ <;> exact h2
    case letLit dst ty lit k =>
      cases lit with
      | word s bv =>
        by_cases hty : ty = .scalar s
        · subst hty
          simp [lowerCodeCFG] at hl
          simp only [tCodeD, Bool.and_eq_true] at hc
          cases hO with
          | letLit hk =>
            have hE' := EnvLL.bindConst (d := dst) (ty := .scalar s) (op := constWordOp s bv)
              (v := evalLit (.word s bv)) hE
              (by simp [evalLit, ValLL, evalOperand, constWordOp, BitVec.ofNat_toNat])
              (by simp [evalLit, ValNorm, clamp_idem]) ⟨_, _, rfl⟩
            obtain ⟨blk, lv, mem', v, ty', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
              ih lbl acc (st.bindVar _ _ _) k st' _ h Q σ0 σ hc.2 hl hx hE' hk hF hL hX (hV.bind hc.1)
            exact ⟨blk, lv, mem', v, ty', a1, a2, a3, fun j hj => a4 j (by omega), a5, a6, a7, a8, a9⟩
        · simp [lowerCodeCFG, hty] at hl
      | unit =>
        by_cases hty : ty = .unit
        · subst hty
          simp [lowerCodeCFG] at hl
          simp only [tCodeD, Bool.and_eq_true] at hc
          cases hO with
          | letLit hk =>
            have hE' := EnvLL.bindConst (d := dst) (ty := .unit) (op := .constInt .i8 0)
              (v := evalLit .unit) hE (by simp [evalLit, ValLL, evalOperand]) (by simp [evalLit, ValNorm])
              ⟨_, _, rfl⟩
            obtain ⟨blk, lv, mem', v, ty', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
              ih lbl acc (st.bindVar _ _ _) k st' _ h Q σ0 σ hc.2 hl hx hE' hk hF hL hX (hV.bind hc.1)
            exact ⟨blk, lv, mem', v, ty', a1, a2, a3, fun j hj => a4 j (by omega), a5, a6, a7, a8, a9⟩
        · simp [lowerCodeCFG, hty] at hl
      | imm t => simp [tCodeD] at hc
    case letOp dst ty op args k =>
      simp only [tCodeD, Bool.and_eq_true] at hc
      obtain ⟨⟨hc1, htp⟩, hc2⟩ := hc
      have hc : opOK op args = true ∧ tCodeD cl tp k = true := ⟨hc1, hc2⟩
      cases hp : lowerPrimOp st dst ty op args with
      | none => simp [lowerCodeCFG, hp] at hl
      | some p =>
        obtain ⟨ins, st1⟩ := p
        simp [lowerCodeCFG, hp] at hl
        cases hO with
        | letOp hargs hprim hk =>
          obtain ⟨-, -, -, s4, s5, hst⟩ := op_step hc.1 hp
          obtain ⟨σ', hins, hE'⟩ := hst R env σ h _ _ hE hargs hprim
          have hx' : execInstrsBy R σ0 (acc ++ ins) = .inr σ' := by
            rw [execInstrsBy_append, hx]; simp [hins]
          obtain ⟨blk, lv', mem', v, ty', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
            ih lbl _ _ k st' _ h Q σ0 _ hc.2 hl hx' hE' hk hF (s4.trans hL) (s5.trans hX)
              (by obtain ⟨o, e1, e2⟩ := lowerPrimOp_vt hc.1 hp; exact (hV.bind (o := o) htp).congr e1 e2)
          exact ⟨blk, lv', mem', v, ty', a1, a2, a3, fun j hj => a4 j (by omega), a5, a6, a7, a8, a9⟩
    case call dst ty f args k =>
      simp only [tCodeD, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨hcl, htp⟩, hu⟩, hf⟩, hk⟩ := hc
      obtain ⟨argPairs, f', pTys, rTy, st1, hap, hsig, hpt, hrt, h1, h2, h3, h4, h5, h6, h7, -, hl'⟩ :=
        lower_call_inv hu hf hl
      have cont : ∀ vals Qmid, args.mapM env.lookup? = some vals → CallSem prog f vals h Qmid →
          (∀ v hMid, Qmid v hMid → OmniEval prog (env.bind dst v) J hMid k Q) →
          ∃ blk lv mem' v ty, blk ∈ st'.blocks ∧ blk.label = lbl ∧ blk.phis = [] ∧
            (∀ k, n + 1 ≤ k → execBlockBy R fn (k + 1) σ0 blk = .returned (some lv) mem') ∧
            Q v h ∧ ValLL ty v lv ∧ llvmTypeOfLNIR ty = rt ∧ tp ty = true ∧ ValNorm v := by
        intro vals Qmid hargs hsem hk'
        obtain ⟨tys, htl, htys, hTt⟩ := args_rel hE hV args vals argPairs hargs hap
        obtain ⟨lv, mem', v, hR, hQm, hvl, hvn⟩ : ∃ lv mem' v,
            R σ (some (varReg dst st.nextTmp)) .ccc (llvmTypeOfLNIR ty) f
              (argPairs.map fun p => evalTypedOperand σ p.1 p.2) =
              .inr (bindReg { σ with mem := mem' } (varReg dst st.nextTmp) lv) ∧
            Qmid v h ∧ ValLL ty v lv ∧ ValNorm v := by
          rcases hsig with hs | hs
          · rw [hL] at hs; exact HC.1 _ _ _ _ _ _ _ _ _ _ _ _ hcl hs (hpt.trans htys) hrt hTt htp htl hsem
          · rw [hX] at hs; exact HC.2 _ _ _ _ _ _ _ _ _ _ _ _ hcl hs (hpt.trans htys) hrt hTt htp htl hsem
        have hE' := call_env (d := dst) (ty := ty) (mem' := mem') hE h1 h6 h7 hvl hvn
        have hx' : execInstrsBy R σ0 (acc ++ [.call (some (varReg dst st.nextTmp)) (llvmTypeOfLNIR ty) f argPairs]) =
            .inr (bindReg { σ with mem := mem' } (varReg dst st.nextTmp) lv) := by
          rw [execInstrsBy_append, hx]; simp only [execInstrsBy, stepInstrBy]; rw [hR]
        obtain ⟨blk, lv', mem'', v', ty', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
          ih lbl _ _ k st' _ h Q σ0 _ hk hl' hx' hE' (hk' v h hQm) hF (h4.trans hL) (h5.trans hX)
            ((hV.congr h6 h7).bind htp)
        exact ⟨blk, lv', mem'', v', ty', a1, a2, a3, fun j hj => a4 j (by omega), a5, a6, a7, a8, a9⟩
      cases hO with
      | callInternal a b c d e => exact cont _ _ a (Or.inl ⟨_, _, b, c, d⟩) e
      | callExtern a b c e => exact cont _ _ a (Or.inr ⟨b, c⟩) e
    case guard g f r =>
      have hc0 := hc
      simp [tCodeD] at hc
      obtain ⟨⟨hg, hf⟩, hr⟩ := hc
      obtain ⟨cop, cins, st1, st5, hgc, h5, h6⟩ := lower_guard_inv hl
      obtain ⟨hs1, hn1⟩ := guard_struct hg hgc
      obtain ⟨-, -, -, -, r1, e1⟩ := treeD_struct cl tp rt n _ _ _ f st5 hf h5
      obtain ⟨-, -, -, -, r2, e2⟩ := treeD_struct cl tp rt n _ _ _ r st' hr h6
      obtain ⟨a1, -, l1, x1, -⟩ := treeD_struct cl tp rt n _ _ _ f st5 hf h5
      have hl1 : st1.localSigs = L := (congrArg LowerState.localSigs hs1 :).trans hL
      have hx1 : st1.externSigs = E := (congrArg LowerState.externSigs hs1 :).trans hX
      have hsub5 : ∀ b ∈ st5.blocks, b ∈ st'.blocks := fun b hb => by rw [e2]; simp [hb]
      have hF5 : FnHas fn st5.blocks := fun b hb => hF b (hsub5 b hb)
      have hC : gBlk st1 lbl acc cins cop ∈ st'.blocks := hsub5 _ (by rw [e1]; simp [gSt4, LowerState.addBlock])
      have hvt : (gSt4 st1 lbl acc cins cop).varTys = st.varTys := (congrArg LowerState.varTys hs1 :)
      have hvo : (gSt4 st1 lbl acc cins cop).varOps = st.varOps := (congrArg LowerState.varOps hs1 :)
      have hnt : (gSt4 st1 lbl acc cins cop).nextTmp = st1.nextTmp := rfl
      -- the branch
      have run : ∀ (b : Bool) (σc : ExecState) (lblT : BlockLabel) (stT stT' : LowerState) (cT : Code),
          evalGuard g env h = some b → execInstrsBy R σ cins = .inr σc →
          evalOperand σc cop = .bits .i1 (if b then 1#1 else 0#1) →
          lblT = (if b then st1.freshBlk.1 else st1.freshBlk.2.freshBlk.1) →
          (∃ blk lv mem' v ty, blk ∈ stT'.blocks ∧ blk.label = lblT ∧ blk.phis = [] ∧
            (∀ k, n ≤ k → execBlockBy R fn (k + 1) { σc with prevBlock := some lbl } blk = .returned (some lv) mem') ∧
            Q v h ∧ ValLL ty v lv ∧ llvmTypeOfLNIR ty = rt ∧ tp ty = true ∧ ValNorm v) →
          (∀ b ∈ stT'.blocks, b ∈ st'.blocks) →
          ∃ blk lv mem' v ty, blk ∈ st'.blocks ∧ blk.label = lbl ∧ blk.phis = [] ∧
            (∀ k, n + 1 ≤ k → execBlockBy R fn (k + 1) σ0 blk = .returned (some lv) mem') ∧
            Q v h ∧ ValLL ty v lv ∧ llvmTypeOfLNIR ty = rt ∧ tp ty = true ∧ ValNorm v := by
        intro b σc lblT stT stT' cT _ hcx hco hlT ⟨blk, lv, mem', v, ty, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ hsubT
        refine ⟨gBlk st1 lbl acc cins cop, lv, mem', v, ty, hC, rfl, rfl, ?_, b5, b6, b7, b8, b9⟩
        intro k hk
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hfb : findBlock fn lblT = some blk := b2 ▸ hF blk (hsubT blk b1)
        have hcx' : execInstrsBy R σ0 (acc ++ cins) = .inr σc := by rw [execInstrsBy_append, hx]; exact hcx
        have hb4 := b4 j (by omega)
        rw [execBlockBy.eq_2]
        cases b <;> simp [hlT] at hfb <;>
          simp [gBlk, evalPhis, commitPhis, hcx', hco, hfb, hb4]
      cases hO with
      | guardTrue hge hk =>
        obtain ⟨σc, hcx, hco, hEc, -⟩ := guard_sim (R := R) hg hgc hE hge
        have hE4 : EnvLL (gSt4 st1 lbl acc cins cop) env { σc with prevBlock := some lbl } :=
          (hEc.congr rfl rfl (Nat.le_refl _)).prev _
        exact run true σc _ st5 st5 f hge hcx hco rfl
          (ih _ [] _ f st5 env h Q _ _ hf h5 rfl hE4 hk hF5 hl1 hx1 (hV.congr hvt hvo)) hsub5
      | guardFalse hge hk =>
        obtain ⟨σc, hcx, hco, hEc, -⟩ := guard_sim (R := R) hg hgc hE hge
        have hE6 : EnvLL (gSt6 st5 (gSt4 st1 lbl acc cins cop)) env { σc with prevBlock := some lbl } :=
          (EnvLL.congr (st' := gSt6 st5 (gSt4 st1 lbl acc cins cop)) hEc rfl rfl a1).prev _
        exact run false σc _ st' st' r hge hcx hco rfl
          (ih _ [] (gSt6 st5 (gSt4 st1 lbl acc cins cop)) r st' env h Q _ _ hr h6 rfl hE6 hk hF
            (l1.trans hl1) (x1.trans hx1) (hV.congr hvt hvo)) (fun b hb => hb)
    case cases scrut alts d =>
      obtain ⟨hc, hd⟩ : ((!alts.isEmpty) = true ∧ wAlts (tCodeD cl tp) alts = true) ∧ d.all (tCodeD cl tp) = true := by
        cases d <;> simp_all [tCodeD, tAltsD_w]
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
            obtain ⟨blk, lv, mem', v, ty, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
              altsD_sim (tCodeD cl tp) rt R prog J fn tp L E d hd sop st _ s n env h Q a h3 h4 hV
                  (fun rf _ => treeD_struct cl tp rt rf) (fun rf hrf => IH rf (by omega))
                alts n lbl acc st st' σ0 σ _ _ (Nat.le_refl _) hc.2 hl hx hE (Nat.le_refl _) ha hm hk hF hL hX
            exact ⟨blk, lv, mem', v, ty, a1, a2, a3, fun k hk => a4 k (by omega), a5, a6, a7, a8, a9⟩
        | unit => simp [lowerCodeCFG, hsv] at hl
        | obj => simp [ValLL] at h2
    all_goals simp [tCodeD] at hc

end LeanNative.Proofs.Lowering.LowerSim
