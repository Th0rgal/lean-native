import LeanNative.Proofs.Lowering.LowerGuard

/-!
# Track B: the simulation for tree-shaped code

`tCode` is straight-line scalar code extended with guards whose conditions satisfy `gSimple`, so
the lowered control flow is a tree of blocks. `tree_sim` composes `EnvLL`, `guard_sim` and the
binary-op lemmas over `execBlockBy`. It assumes that `fn` resolves every emitted label to its
own block (`FnHas`).
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR

/-- Tree-shaped scalar code. -/
def tCode : Code → Bool
  | .ret _ => true
  | .letLit _ _ (.word _ _) k => tCode k
  | .letLit _ _ .unit k => tCode k
  | .letOp _ _ op [_, _] k => isBin op && tCode k
  | .guard g f r => gSimple g && tCode f && tCode r
  | _ => false

/-- `fn` resolves the label of every block in `bs` to that block. -/
def FnHas (fn : LLVMFn) (bs : List LLVMBlock) : Prop := ∀ b ∈ bs, findBlock fn b.label = some b

theorem execInstrsBy_append (R : RunCall) (σ : ExecState) (l1 l2 : List LLVMInstr) :
    execInstrsBy R σ (l1 ++ l2) =
      match execInstrsBy R σ l1 with
      | .inl o => .inl o
      | .inr σ' => execInstrsBy R σ' l2 := by
  induction l1 generalizing σ with
  | nil => rfl
  | cons i t ih =>
    simp only [List.cons_append, execInstrsBy]
    cases stepInstrBy R σ i with
    | inl o => rfl
    | inr σ1 => exact ih σ1

theorem evalOperand_prev {n op} (σ : ExecState) (p : Option BlockLabel) (hop : OpOld n op) :
    evalOperand { σ with prevBlock := p } op = evalOperand σ op := by
  rcases hop with ⟨r, rfl, -⟩ | ⟨w, b, rfl⟩ <;> rfl

theorem EnvLL.prev {st env σ} (p : Option BlockLabel) (hE : EnvLL st env σ) :
    EnvLL st env { σ with prevBlock := p } := by
  intro x ty op h
  obtain ⟨v, h1, h2, h3, h4⟩ := hE x ty op h
  exact ⟨v, h1, by rw [evalOperand_prev σ p h4]; exact h2, h3, h4⟩

theorem EnvLL.congr {st st' env σ} (hE : EnvLL st env σ) (ht : st'.varTys = st.varTys)
    (ho : st'.varOps = st.varOps) (hn : st.nextTmp ≤ st'.nextTmp) : EnvLL st' env σ := by
  intro x ty op h
  have : st'.lookupVar? x = st.lookupVar? x := by simp [LowerState.lookupVar?, ht, ho]
  obtain ⟨v, h1, h2, h3, h4⟩ := hE x ty op (this ▸ h)
  exact ⟨v, h1, h2, h3, h4.mono hn⟩

/-- The guard's branch block. -/
def gBlk (st1 : LowerState) (lbl : BlockLabel) (acc cins : List LLVMInstr) (cop : Operand) : LLVMBlock :=
  { label := lbl, phis := [], body := acc ++ cins, term := .condBr cop st1.freshBlk.1 st1.freshBlk.2.freshBlk.1 }

/-- The state the fallback branch starts from. -/
def gSt6 (st5 st4 : LowerState) : LowerState :=
  { st5 with varTys := st4.varTys, varOps := st4.varOps, activeJps := st4.activeJps }

/-- The state after the guard's branch block is emitted. -/
def gSt4 (st1 : LowerState) (lbl : BlockLabel) (acc cins : List LLVMInstr) (cop : Operand) : LowerState :=
  (st1.freshBlk.2.freshBlk.2).addBlock (gBlk st1 lbl acc cins cop)

theorem lower_guard_inv {rt n lbl acc st g f r st'}
    (hl : lowerCodeCFG rt (n + 1) lbl [] acc st (.guard g f r) = some st') :
    ∃ cop cins st1 st5, lowerGuardCond st g = some (cop, cins, st1) ∧
      lowerCodeCFG rt n st1.freshBlk.1 [] [] (gSt4 st1 lbl acc cins cop) f = some st5 ∧
      lowerCodeCFG rt n st1.freshBlk.2.freshBlk.1 [] []
        { st5 with varTys := (gSt4 st1 lbl acc cins cop).varTys, varOps := (gSt4 st1 lbl acc cins cop).varOps,
                   activeJps := (gSt4 st1 lbl acc cins cop).activeJps } r = some st' := by
  simp only [lowerCodeCFG, bind, Option.bind] at hl
  cases hg : lowerGuardCond st g with
  | none => simp [hg] at hl
  | some x =>
    obtain ⟨cop, cins, st1⟩ := x
    simp only [hg] at hl
    cases h5 : lowerCodeCFG rt n st1.freshBlk.1 [] [] (gSt4 st1 lbl acc cins cop) f with
    | none => simp only [gSt4, gBlk] at h5; simp [h5] at hl
    | some st5 =>
      simp only [gSt4, gBlk] at h5
      simp only [h5] at hl
      exact ⟨cop, cins, st1, st5, rfl, h5, hl⟩

/-- Lowering tree code only appends blocks, keeps `allJps` and advances the temporary counter. -/
theorem tree_struct (rt : LLVMType) : ∀ fuel lbl acc st c st', tCode c = true →
    lowerCodeCFG rt fuel lbl [] acc st c = some st' →
    st.nextTmp ≤ st'.nextTmp ∧ st'.allJps = st.allJps ∧ ∃ rest, st'.blocks = st.blocks ++ rest := by
  intro fuel
  induction fuel with
  | zero => intro lbl acc st c st' _ hl; simp [lowerCodeCFG] at hl
  | succ n ih =>
    intro lbl acc st c st' hc hl
    cases c
    case ret x =>
      cases hxv : st.lookupVar? x with
      | none => simp [lowerCodeCFG, hxv] at hl
      | some p =>
        obtain ⟨ty, op⟩ := p
        simp [lowerCodeCFG, hxv, LowerState.addBlock] at hl
        obtain ⟨-, rfl⟩ := hl
        exact ⟨Nat.le_refl _, rfl, _, rfl⟩
    case letLit dst ty lit k =>
      cases lit with
      | word s bv =>
        by_cases hty : ty = .scalar s
        · subst hty; simp [lowerCodeCFG] at hl; simp [tCode] at hc
          exact ih lbl acc (st.bindVar _ _ _) k st' hc hl
        · simp [lowerCodeCFG, hty] at hl
      | unit =>
        by_cases hty : ty = .unit
        · subst hty; simp [lowerCodeCFG] at hl; simp [tCode] at hc
          exact ih lbl acc (st.bindVar _ _ _) k st' hc hl
        · simp [lowerCodeCFG, hty] at hl
      | imm t => simp [tCode] at hc
    case letOp dst ty op args k =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp [tCode] at hc
      cases hp : lowerPrimOp st dst ty op [a, b] with
      | none => simp [lowerCodeCFG, hp] at hl
      | some p =>
        obtain ⟨ins, st1⟩ := p
        simp [lowerCodeCFG, hp] at hl
        obtain ⟨oa, ob, -, -, rfl, rfl, rfl⟩ := lowerPrimOp_bin hc.1 hp
        obtain ⟨h1, h2, h3⟩ := ih lbl _ _ k st' hc.2 hl
        exact ⟨Nat.le_trans (Nat.le_succ _) h1, h2, h3⟩
    case guard g f r =>
      simp [tCode] at hc
      obtain ⟨⟨hg, hf⟩, hr⟩ := hc
      obtain ⟨cop, cins, st1, st5, hgc, h5, h6⟩ := lower_guard_inv hl
      obtain ⟨hs1, hn1⟩ := guard_struct hg hgc
      obtain ⟨a1, a2, r1, e1⟩ := ih _ _ _ f st5 hf h5
      obtain ⟨b1, b2, r2, e2⟩ := ih _ _ _ r st' hr h6
      have hb1 : st1.blocks = st.blocks := (congrArg LowerState.blocks hs1 :)
      have hj1 : st1.allJps = st.allJps := (congrArg LowerState.allJps hs1 :)
      simp only [gSt4, LowerState.addBlock, LowerState.freshBlk] at a1 a2 e1 b1 b2 e2
      refine ⟨Nat.le_trans hn1 (Nat.le_trans a1 b1), by rw [b2, a2, hj1],
        [gBlk st1 lbl acc cins cop] ++ r1 ++ r2, ?_⟩
      rw [e2, e1, hb1]; simp
    all_goals simp [tCode] at hc

/-- The tree simulation: starting the lowered block `lbl` in a state whose `acc` prefix computes
    `σ`, execution returns a value related to every `LNIR0` result. -/
theorem tree_sim (rt : LLVMType) (R : RunCall) (prog : ProgEnv) (J : JPEnv) (fn : LLVMFn) :
    ∀ fuel lbl acc st c st' env h Q σ0 σ, tCode c = true →
      lowerCodeCFG rt fuel lbl [] acc st c = some st' → execInstrsBy R σ0 acc = .inr σ →
      EnvLL st env σ → OmniEval prog env J h c Q → FnHas fn st'.blocks →
      ∃ blk lv mem' v ty, blk ∈ st'.blocks ∧ blk.label = lbl ∧ blk.phis = [] ∧
        (∀ k, fuel ≤ k → execBlockBy R fn (k + 1) σ0 blk = .returned (some lv) mem') ∧
        Q v h ∧ ValLL ty v lv ∧ llvmTypeOfLNIR ty = rt := by
  intro fuel
  induction fuel with
  | zero => intro lbl acc st c st' env h Q σ0 σ _ hl; simp [lowerCodeCFG] at hl
  | succ n ih =>
    intro lbl acc st c st' env h Q σ0 σ hc hl hx hE hO hF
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
          obtain ⟨v', h1, h2, -, h4⟩ := hE x ty op hxv
          rw [hv] at h1; cases h1
          refine ⟨{ label := lbl, phis := [], body := acc, term := .ret (some (rt, op)) },
            evalTypedOperand σ rt op, σ.mem, _, ty, by simp, rfl, rfl, ?_, hQ, ?_, hty⟩
          · intro k _; simp [execBlockBy, evalPhis, commitPhis, hx]
          · rcases h4 with ⟨r, rfl, -⟩ | ⟨w, b, rfl⟩ <;> exact h2
    case letLit dst ty lit k =>
      cases lit with
      | word s bv =>
        by_cases hty : ty = .scalar s
        · subst hty
          simp [lowerCodeCFG] at hl
          simp [tCode] at hc
          cases hO with
          | letLit hk =>
            have hE' := EnvLL.bindConst (d := dst) (ty := .scalar s) (op := constWordOp s bv)
              (v := evalLit (.word s bv)) hE
              (by simp [evalLit, ValLL, evalOperand, constWordOp, BitVec.ofNat_toNat])
              (by simp [evalLit, ValNorm, clamp_idem]) ⟨_, _, rfl⟩
            obtain ⟨blk, lv, mem', v, ty', a1, a2, a3, a4, a5, a6, a7⟩ :=
              ih lbl acc (st.bindVar _ _ _) k st' _ h Q σ0 σ hc hl hx hE' hk hF
            exact ⟨blk, lv, mem', v, ty', a1, a2, a3, fun j hj => a4 j (by omega), a5, a6, a7⟩
        · simp [lowerCodeCFG, hty] at hl
      | unit =>
        by_cases hty : ty = .unit
        · subst hty
          simp [lowerCodeCFG] at hl
          simp [tCode] at hc
          cases hO with
          | letLit hk =>
            have hE' := EnvLL.bindConst (d := dst) (ty := .unit) (op := .constInt .i8 0)
              (v := evalLit .unit) hE (by simp [evalLit, ValLL, evalOperand]) (by simp [evalLit, ValNorm])
              ⟨_, _, rfl⟩
            obtain ⟨blk, lv, mem', v, ty', a1, a2, a3, a4, a5, a6, a7⟩ :=
              ih lbl acc (st.bindVar _ _ _) k st' _ h Q σ0 σ hc hl hx hE' hk hF
            exact ⟨blk, lv, mem', v, ty', a1, a2, a3, fun j hj => a4 j (by omega), a5, a6, a7⟩
        · simp [lowerCodeCFG, hty] at hl
      | imm t => simp [tCode] at hc
    case letOp dst ty op args k =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp [tCode] at hc
      cases hp : lowerPrimOp st dst ty op [a, b] with
      | none => simp [lowerCodeCFG, hp] at hl
      | some p =>
        obtain ⟨ins, st1⟩ := p
        simp [lowerCodeCFG, hp] at hl
        obtain ⟨oa, ob, hla, hlb, rfl, rfl, rfl⟩ := lowerPrimOp_bin hc.1 hp
        obtain ⟨a', hea, hA⟩ := envWord hE hla
        obtain ⟨b', heb, hB⟩ := envWord hE hlb
        cases hO with
        | letOp hargs hprim hk =>
          simp [hea, heb] at hargs
          subst hargs
          obtain ⟨c, lv, hev, hstep, hvl⟩ :=
            bin_sim (R := R) (dst := varReg dst st.nextTmp) hc.1 h hA hB
          rw [hev] at hprim; cases hprim
          have hE' := EnvLL.bindFresh (d := dst) hE hvl (bin_norm hc.1 h hev)
          have hx' : execInstrsBy R σ0
              (acc ++ [binInstr op (varReg dst st.nextTmp) (intWidthOfScalar (binScalar op)) oa ob]) =
              .inr (bindReg σ (varReg dst st.nextTmp) lv) := by
            rw [execInstrsBy_append, hx]; simp [execInstrsBy, hstep]
          obtain ⟨blk, lv', mem', v, ty', a1, a2, a3, a4, a5, a6, a7⟩ :=
            ih lbl _ _ k st' _ h Q σ0 _ hc.2 hl hx' hE' hk hF
          exact ⟨blk, lv', mem', v, ty', a1, a2, a3, fun j hj => a4 j (by omega), a5, a6, a7⟩
    case guard g f r =>
      have hc0 := hc
      simp [tCode] at hc
      obtain ⟨⟨hg, hf⟩, hr⟩ := hc
      obtain ⟨cop, cins, st1, st5, hgc, h5, h6⟩ := lower_guard_inv hl
      obtain ⟨hs1, hn1⟩ := guard_struct hg hgc
      obtain ⟨-, -, r1, e1⟩ := tree_struct rt n _ _ _ f st5 hf h5
      obtain ⟨-, -, r2, e2⟩ := tree_struct rt n _ _ _ r st' hr h6
      obtain ⟨a1, -, -⟩ := tree_struct rt n _ _ _ f st5 hf h5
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
            Q v h ∧ ValLL ty v lv ∧ llvmTypeOfLNIR ty = rt) →
          (∀ b ∈ stT'.blocks, b ∈ st'.blocks) →
          ∃ blk lv mem' v ty, blk ∈ st'.blocks ∧ blk.label = lbl ∧ blk.phis = [] ∧
            (∀ k, n + 1 ≤ k → execBlockBy R fn (k + 1) σ0 blk = .returned (some lv) mem') ∧
            Q v h ∧ ValLL ty v lv ∧ llvmTypeOfLNIR ty = rt := by
        intro b σc lblT stT stT' cT _ hcx hco hlT ⟨blk, lv, mem', v, ty, b1, b2, b3, b4, b5, b6, b7⟩ hsubT
        refine ⟨gBlk st1 lbl acc cins cop, lv, mem', v, ty, hC, rfl, rfl, ?_, b5, b6, b7⟩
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
          (ih _ [] _ f st5 env h Q _ _ hf h5 rfl hE4 hk hF5) hsub5
      | guardFalse hge hk =>
        obtain ⟨σc, hcx, hco, hEc, -⟩ := guard_sim (R := R) hg hgc hE hge
        have hE6 : EnvLL (gSt6 st5 (gSt4 st1 lbl acc cins cop)) env { σc with prevBlock := some lbl } :=
          (EnvLL.congr (st' := gSt6 st5 (gSt4 st1 lbl acc cins cop)) hEc rfl rfl a1).prev _
        exact run false σc _ st' st' r hge hcx hco rfl
          (ih _ [] (gSt6 st5 (gSt4 st1 lbl acc cins cop)) r st' env h Q _ _ hr h6 rfl hE6 hk hF) (fun b hb => hb)
    all_goals simp [tCode] at hc
