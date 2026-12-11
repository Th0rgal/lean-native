import LeanNative.Proofs.Lowering.LowerCall

/-!
# Track B: the simulation for tree-shaped code

`tCode` is straight-line scalar code extended with guards whose conditions satisfy `gSimple`, and
with scalar `cases` on word literals that have no default. The lowered control flow is therefore a
tree of blocks. `tree_sim` composes `EnvLL`, `guard_sim`, the per-op `OpStep` contracts
(`op_step`) and the literal-comparison chain (`alts_sim`) over `execBlockBy`. It assumes that `fn`
resolves every emitted label to its own block (`FnHas`).
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR

mutual
/-- Tree-shaped scalar code. Calls to non-shim callees `f` with `cl f` and a non-unit result are
    admitted as well, and every bound type satisfies `tp`. -/
def tCode (cl : String → Bool) (tp : LNIRType → Bool) : Code → Bool
  | .ret _ => true
  | .letLit _ ty (.word _ _) k => tp ty && tCode cl tp k
  | .letLit _ ty .unit k => tp ty && tCode cl tp k
  | .letOp _ ty op args k => opOK op args && tp ty && tCode cl tp k
  | .guard g f r => gSimple g && tCode cl tp f && tCode cl tp r
  | .cases _ alts none => !alts.isEmpty && tAlts cl tp alts
  | .call _ ty f _ k => cl f && tp ty && ty != .unit && !f.startsWith "lean_native_rt_" && tCode cl tp k
  | _ => false

/-- Word-literal alternatives with tree-shaped bodies. -/
def tAlts (cl : String → Bool) (tp : LNIRType → Bool) : List (Alt Code) → Bool
  | [] => true
  | .litAlt (.word _ _) b :: r => tCode cl tp b && tAlts cl tp r
  | _ :: _ => false
end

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

theorem call_env {st st1 : LowerState} {env σ d ty v lv mem'} (hE : EnvLL st env σ)
    (h1 : st1.nextTmp = st.nextTmp + 1) (hT : st1.varTys = st.varTys) (hO : st1.varOps = st.varOps)
    (hv : ValLL ty v lv) (hn : ValNorm v) :
    EnvLL (st1.bindVar d ty (.reg (varReg d st.nextTmp))) (env.bind d v)
      (bindReg { σ with mem := mem' } (varReg d st.nextTmp) lv) := by
  have hEm : EnvLL st env { σ with mem := mem' } := by
    intro x t op h
    obtain ⟨w, e1, e2, e3, e4⟩ := hE x t op h
    exact ⟨w, e1, by rw [evalOperand_mem σ mem' e4]; exact e2, e3, e4⟩
  exact (EnvLL.bindFresh (d := d) hEm hv hn).congr (by simp [LowerState.bindVar, LowerState.freshVarReg, hT])
    (by simp [LowerState.bindVar, LowerState.freshVarReg, hO])
    (by simp [LowerState.bindVar, LowerState.freshVarReg, h1])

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
abbrev SRes (st st' : LowerState) : Prop :=
  st.nextTmp ≤ st'.nextTmp ∧ st'.allJps = st.allJps ∧ st'.localSigs = st.localSigs ∧
    st'.externSigs = st.externSigs ∧ ∃ rest, st'.blocks = st.blocks ++ rest

theorem alts_struct (cl : String → Bool) (tp : LNIRType → Bool) (rt : LLVMType) (sop : Operand) (sv so sj) (s : ScalarTy) (w : IntWidth) (N : Nat)
    (HS : ∀ rf < N, ∀ lbl acc st c st', tCode cl tp c = true → lowerCodeCFG rt rf lbl [] acc st c = some st' → SRes st st') :
    ∀ alts rem lbl phis ins cur st', rem ≤ N → tAlts cl tp alts = true →
      lowerCodeCFG.emitScalarAlts rt none sop sv so sj s w rem lbl phis ins cur alts = some st' → SRes cur st' := by
  intro alts
  induction alts with
  | nil =>
    intro rem lbl phis ins cur st' _ _ hl
    rcases rem with _ | rf
    · simp [lowerCodeCFG.emitScalarAlts] at hl
    · simp [lowerCodeCFG.emitScalarAlts, LowerState.addBlock] at hl
      subst hl
      exact ⟨Nat.le_refl _, rfl, rfl, rfl, _, rfl⟩
  | cons alt more ih =>
    intro rem lbl phis ins cur st' hr ht hl
    rcases rem with _ | rf
    · simp [lowerCodeCFG.emitScalarAlts] at hl
    cases alt with
    | ctorAlt => simp [tAlts] at ht
    | litAlt l b =>
      cases l with
      | imm => simp [tAlts] at ht
      | unit => simp [tAlts] at ht
      | word s' bv =>
        simp only [tAlts, Bool.and_eq_true] at ht
        by_cases hs : s' = s
        · subst hs
          simp [lowerCodeCFG.emitScalarAlts] at hl
          obtain ⟨s5, h5, h6⟩ := Option.bind_eq_some_iff.1 hl
          obtain ⟨a1, a2, l1, x1, r1, e1⟩ := HS rf (by omega) _ _ _ b s5 ht.1 h5
          obtain ⟨b1, b2, l2, x2, r2, e2⟩ := ih rf _ _ _ _ _ (by omega) ht.2 h6
          refine ⟨Nat.le_trans (Nat.le_succ _) (Nat.le_trans a1 b1), b2.trans a2, l2.trans l1, x2.trans x1, ?_⟩
          rw [e2, e1]
          simp only [LowerState.addBlock, LowerState.freshTmp, LowerState.freshBlk, List.append_assoc]
          exact ⟨_, rfl⟩
        · simp [lowerCodeCFG.emitScalarAlts, hs] at hl

theorem tree_struct (cl : String → Bool) (tp : LNIRType → Bool) (rt : LLVMType) : ∀ fuel lbl acc st c st', tCode cl tp c = true →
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
        · subst hty; simp [lowerCodeCFG] at hl; simp only [tCode, Bool.and_eq_true] at hc
          exact ih lbl acc (st.bindVar _ _ _) k st' hc.2 hl
        · simp [lowerCodeCFG, hty] at hl
      | unit =>
        by_cases hty : ty = .unit
        · subst hty; simp [lowerCodeCFG] at hl; simp only [tCode, Bool.and_eq_true] at hc
          exact ih lbl acc (st.bindVar _ _ _) k st' hc.2 hl
        · simp [lowerCodeCFG, hty] at hl
      | imm t => simp [tCode] at hc
    case letOp dst ty op args k =>
      simp only [tCode, Bool.and_eq_true] at hc
      obtain ⟨⟨hc1, htp⟩, hc2⟩ := hc
      have hc : opOK op args = true ∧ tCode cl tp k = true := ⟨hc1, hc2⟩
      cases hp : lowerPrimOp st dst ty op args with
      | none => simp [lowerCodeCFG, hp] at hl
      | some p =>
        obtain ⟨ins, st1⟩ := p
        simp [lowerCodeCFG, hp] at hl
        obtain ⟨s1, s2, s3, s4, s5, -⟩ := op_step hc.1 hp
        obtain ⟨h1, h2, h4, h5, rest, h3⟩ := ih lbl _ _ k st' hc.2 hl
        exact ⟨Nat.le_trans s1 h1, h2.trans s3, h4.trans s4, h5.trans s5, rest, by rw [h3, s2]⟩
    case call dst ty f args k =>
      simp only [tCode, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨-, -⟩, hu⟩, hf⟩, hk⟩ := hc
      obtain ⟨_, _, _, _, st1, _, _, _, _, h1, h2, h3, h4, h5, _, _, _, hl2⟩ := lower_call_inv hu hf hl
      obtain ⟨a1, a2, a3, a4, rest, e⟩ := ih lbl _ _ k st' hk hl2
      refine ⟨Nat.le_trans (show st.nextTmp ≤ st1.nextTmp by omega) a1, a2.trans h3, a3.trans h4, a4.trans h5, rest, ?_⟩
      rw [e]; exact congrArg (· ++ rest) h2
    case guard g f r =>
      simp [tCode] at hc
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
      cases d with
      | some _ => simp [tCode] at hc
      | none =>
        simp only [tCode, Bool.and_eq_true] at hc
        cases hsv : st.lookupVar? scrut with
        | none => simp [lowerCodeCFG, hsv] at hl
        | some p =>
          obtain ⟨sty, sop⟩ := p
          cases sty with
          | scalar s =>
            simp [lowerCodeCFG, hsv] at hl
            exact alts_struct cl tp rt sop _ _ _ s _ n (fun rf hrf => IH rf (by omega)) alts n _ _ _ _ _
              (Nat.le_refl _) hc.2 hl
          | unit => simp [lowerCodeCFG, hsv] at hl
          | obj =>
            rcases alts with _ | ⟨a, more⟩
            · simp at hc
            rcases n with _ | m <;>
              cases a <;> simp [tAlts] at hc <;> rename_i l _ <;> cases l <;> simp [tAlts] at hc <;>
              simp [lowerCodeCFG, hsv, lowerCodeCFG.emitObjAlts] at hl
    all_goals simp [tCode] at hc

/-- The tree-simulation conclusion at fuel `f`, as a hypothesis for the alternative loop. -/
def TSim (rt : LLVMType) (R : RunCall) (prog : ProgEnv) (J : JPEnv) (fn : LLVMFn) (cl : String → Bool) (tp : LNIRType → Bool)
    (L E : List (String × List LNIRType × LNIRType))
    (f : Nat) : Prop :=
  ∀ lbl acc st c st' env h Q σ0 σ, tCode cl tp c = true →
    lowerCodeCFG rt f lbl [] acc st c = some st' → execInstrsBy R σ0 acc = .inr σ →
    EnvLL st env σ → OmniEval prog env J h c Q → FnHas fn st'.blocks → st.localSigs = L → st.externSigs = E → VarTy st tp →
    ∃ blk lv mem' v ty, blk ∈ st'.blocks ∧ blk.label = lbl ∧ blk.phis = [] ∧
      (∀ k, f ≤ k → execBlockBy R fn (k + 1) σ0 blk = .returned (some lv) mem') ∧
      Q v h ∧ ValLL ty v lv ∧ llvmTypeOfLNIR ty = rt ∧ tp ty = true ∧ ValNorm v

def cBlk (lbl : BlockLabel) (ins : List LLVMInstr) (n : Nat) (sop : Operand) (s : ScalarTy) (bv : BitVec 64) (hit miss : BlockLabel) : LLVMBlock := { label := lbl, phis := [], body := ins ++ [.icmp (tmpReg n) .eq (.int (intWidthOfScalar s)) sop (constWordOp s bv)], term := .condBr (.reg (tmpReg n)) hit miss }

def hitSt (st : LowerState) (sv : List (VarId × LNIRType)) (so : List (VarId × Operand)) (sj : List (JoinPointId × Nat)) : LowerState := { st with varTys := sv, varOps := so, activeJps := sj }

theorem alts_sim (rt : LLVMType) (R : RunCall) (prog : ProgEnv) (J : JPEnv) (fn : LLVMFn) (cl : String → Bool) (tp : LNIRType → Bool)
    (L E : List (String × List LNIRType × LNIRType))
    (sop : Operand) (st0 : LowerState) (sj) (s : ScalarTy) (N : Nat) (env : VarEnv) (h : Heap) (Q)
    (v : BitVec 64) (hv : s.clamp v = v) (hsop : OpOld st0.nextTmp sop) (hV0 : VarTy st0 tp)
    (HT : ∀ rf < N, TSim rt R prog J fn cl tp L E rf) :
    ∀ alts rem lbl ins cur st' σ0 σ env' br, rem ≤ N → tAlts cl tp alts = true →
      lowerCodeCFG.emitScalarAlts rt none sop st0.varTys st0.varOps sj s (intWidthOfScalar s) rem lbl [] ins cur alts
        = some st' →
      execInstrsBy R σ0 ins = .inr σ → EnvLL st0 env σ → st0.nextTmp ≤ cur.nextTmp →
      evalOperand σ sop = .bits (intWidthOfScalar s) (tr s v) →
      matchCases (.word s v) h env alts none = some (env', br) → OmniEval prog env' J h br Q →
      FnHas fn st'.blocks → cur.localSigs = L → cur.externSigs = E →
      ∃ blk lv mem' v ty, blk ∈ st'.blocks ∧ blk.label = lbl ∧ blk.phis = [] ∧
        (∀ k, rem ≤ k → execBlockBy R fn (k + 1) σ0 blk = .returned (some lv) mem') ∧
        Q v h ∧ ValLL ty v lv ∧ llvmTypeOfLNIR ty = rt ∧ tp ty = true ∧ ValNorm v := by
  intro alts
  induction alts with
  | nil => intro rem lbl ins cur st' σ0 σ env' br _ _ _ _ _ _ _ hm; simp [matchCases] at hm
  | cons alt more ih =>
    intro rem lbl ins cur st' σ0 σ env' br hr ht hl hx hE hn hs hm hO hF hcL hcX
    rcases rem with _ | rf
    · simp [lowerCodeCFG.emitScalarAlts] at hl
    cases alt with
    | ctorAlt => simp [tAlts] at ht
    | litAlt l b =>
      cases l with
      | imm => simp [tAlts] at ht
      | unit => simp [tAlts] at ht
      | word s' bv =>
        simp only [tAlts, Bool.and_eq_true] at ht
        by_cases hss : ¬ s' = s
        · simp [lowerCodeCFG.emitScalarAlts, hss] at hl
        have hss : s' = s := Decidable.of_not_not hss
        subst hss
        simp [lowerCodeCFG.emitScalarAlts] at hl
        obtain ⟨s5, h5, h6⟩ := Option.bind_eq_some_iff.1 hl
        have HS : ∀ rf < N, ∀ lbl acc st c st', tCode cl tp c = true →
            lowerCodeCFG rt rf lbl [] acc st c = some st' → SRes st st' :=
          fun rf _ => tree_struct cl tp rt rf
        obtain ⟨a1, -, l1, x1, r1, e1⟩ := tree_struct cl tp rt rf _ _ _ b s5 ht.1 h5
        obtain ⟨-, -, -, -, r2, e2⟩ := alts_struct cl tp rt sop _ _ _ s' _ N HS more rf _ _ _ _ _ (by omega) ht.2 h6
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

/-- The tree simulation: starting the lowered block `lbl` in a state whose `acc` prefix computes
    `σ`, execution returns a value related to every `LNIR0` result. -/
theorem tree_sim (rt : LLVMType) (R : RunCall) (prog : ProgEnv) (J : JPEnv) (fn : LLVMFn) (cl : String → Bool) (tp : LNIRType → Bool)
    (L E : List (String × List LNIRType × LNIRType))
    (HC : CallSim R prog tp cl L ∧ CallSim R prog tp cl E) :
    ∀ fuel lbl acc st c st' env h Q σ0 σ, tCode cl tp c = true →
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
          simp only [tCode, Bool.and_eq_true] at hc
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
          simp only [tCode, Bool.and_eq_true] at hc
          cases hO with
          | letLit hk =>
            have hE' := EnvLL.bindConst (d := dst) (ty := .unit) (op := .constInt .i8 0)
              (v := evalLit .unit) hE (by simp [evalLit, ValLL, evalOperand]) (by simp [evalLit, ValNorm])
              ⟨_, _, rfl⟩
            obtain ⟨blk, lv, mem', v, ty', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
              ih lbl acc (st.bindVar _ _ _) k st' _ h Q σ0 σ hc.2 hl hx hE' hk hF hL hX (hV.bind hc.1)
            exact ⟨blk, lv, mem', v, ty', a1, a2, a3, fun j hj => a4 j (by omega), a5, a6, a7, a8, a9⟩
        · simp [lowerCodeCFG, hty] at hl
      | imm t => simp [tCode] at hc
    case letOp dst ty op args k =>
      simp only [tCode, Bool.and_eq_true] at hc
      obtain ⟨⟨hc1, htp⟩, hc2⟩ := hc
      have hc : opOK op args = true ∧ tCode cl tp k = true := ⟨hc1, hc2⟩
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
      simp only [tCode, Bool.and_eq_true] at hc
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
      simp [tCode] at hc
      obtain ⟨⟨hg, hf⟩, hr⟩ := hc
      obtain ⟨cop, cins, st1, st5, hgc, h5, h6⟩ := lower_guard_inv hl
      obtain ⟨hs1, hn1⟩ := guard_struct hg hgc
      obtain ⟨-, -, -, -, r1, e1⟩ := tree_struct cl tp rt n _ _ _ f st5 hf h5
      obtain ⟨-, -, -, -, r2, e2⟩ := tree_struct cl tp rt n _ _ _ r st' hr h6
      obtain ⟨a1, -, l1, x1, -⟩ := tree_struct cl tp rt n _ _ _ f st5 hf h5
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
      cases d with
      | some _ => simp [tCode] at hc
      | none =>
        simp only [tCode, Bool.and_eq_true] at hc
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
                alts_sim rt R prog J fn cl tp L E sop st _ s n env h Q a h3 h4 hV (fun rf hrf => IH rf (by omega))
                  alts n lbl acc st st' σ0 σ _ _ (Nat.le_refl _) hc.2 hl hx hE (Nat.le_refl _) ha hm hk hF hL hX
              exact ⟨blk, lv, mem', v, ty, a1, a2, a3, fun k hk => a4 k (by omega), a5, a6, a7, a8, a9⟩
          | unit => simp [lowerCodeCFG, hsv] at hl
          | obj => simp [ValLL] at h2
    all_goals simp [tCode] at hc
