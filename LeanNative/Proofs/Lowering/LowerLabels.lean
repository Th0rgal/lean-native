import LeanNative.Proofs.Lowering.LowerTreeMod

/-!
# Track B: `LabelsNodup` discharged

Lowering a tree-shaped body emits one block for its start label plus blocks labelled
`blkLabel n` for the counter values it allocated, each exactly once (`tree_labels`, `LP`). Since
`blkLabel` is injective and `"entry"` is never a `blkLabel`, every function that `lowerDeclToFn`
emits for a `tCode` body has distinct block labels (`tree_decl_labels`). The module theorem
`lower_sim_tree_closed` is therefore `lower_sim_tree` without the `LabelsNodup` hypothesis.
-/
namespace LeanNative.Proofs.Lowering.LowerSim
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR LeanNative.Proofs.Passes.ModRefines

theorem blkLabel_inj {a b : Nat} (h : blkLabel a = blkLabel b) : a = b := by
  have := congrArg String.toList h
  simp [blkLabel, LeanNative.Backend.TargetIR.ppInt] at this
  exact natDigits_inj this

/-- `X` has distinct labels: `lbl` and fresh labels `blkLabel n` with `lo ≤ n < hi`. -/
def LP (X : List LLVMBlock) (lbl : String) (lo hi : Nat) : Prop :=
  (X.map (·.label)).Nodup ∧ ∀ b ∈ X, b.label = lbl ∨ ∃ n, b.label = blkLabel n ∧ lo ≤ n ∧ n < hi

theorem LP_one (b : LLVMBlock) (lo hi : Nat) : LP [b] b.label lo hi :=
  ⟨by simp, fun x hx => by simp at hx; exact Or.inl (hx ▸ rfl)⟩

theorem LP_combine {lbl : String} {N m1 m2 : Nat} {X1 X2 : List LLVMBlock} (b0 : LLVMBlock)
    (hb0 : b0.label = lbl) (H : ∀ n, lbl = blkLabel n → n < N)
    (h1 : LP X1 (blkLabel N) (N + 2) m1) (h2 : LP X2 (blkLabel (N + 1)) m1 m2)
    (hm : N + 2 ≤ m1) (hm2 : m1 ≤ m2) : LP (b0 :: (X1 ++ X2)) lbl N m2 := by
  have k1 : ∀ b ∈ X1, ∃ n, b.label = blkLabel n ∧ (n = N ∨ (N + 2 ≤ n ∧ n < m1)) := by
    intro b hb
    rcases h1.2 b hb with e | ⟨n, e, a, c⟩
    · exact ⟨N, e, Or.inl rfl⟩
    · exact ⟨n, e, Or.inr ⟨a, c⟩⟩
  have k2 : ∀ b ∈ X2, ∃ n, b.label = blkLabel n ∧ (n = N + 1 ∨ (m1 ≤ n ∧ n < m2)) := by
    intro b hb
    rcases h2.2 b hb with e | ⟨n, e, a, c⟩
    · exact ⟨N + 1, e, Or.inl rfl⟩
    · exact ⟨n, e, Or.inr ⟨a, c⟩⟩
  refine ⟨?_, ?_⟩
  · simp only [List.map_cons, List.map_append, List.nodup_cons, List.nodup_append]
    refine ⟨?_, h1.1, h2.1, ?_⟩
    · intro hm'
      simp only [List.mem_append, List.mem_map] at hm'
      rcases hm' with ⟨b, hb, e⟩ | ⟨b, hb, e⟩
      · obtain ⟨n, e', hn⟩ := k1 b hb
        have := H n (by rw [← hb0, ← e, e'])
        omega
      · obtain ⟨n, e', hn⟩ := k2 b hb
        have := H n (by rw [← hb0, ← e, e'])
        omega
    · intro a ha c hc hac
      simp only [List.mem_map] at ha hc
      obtain ⟨b, hb, rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hc
      obtain ⟨n, e, hn⟩ := k1 b hb
      obtain ⟨n', e', hn'⟩ := k2 b' hb'
      have := blkLabel_inj (e.symm.trans (hac.trans e'))
      omega
  · intro b hb
    simp only [List.mem_cons, List.mem_append] at hb
    rcases hb with rfl | hb | hb
    · exact Or.inl hb0
    · obtain ⟨n, e, hn⟩ := k1 b hb; exact Or.inr ⟨n, e, by omega, by omega⟩
    · obtain ⟨n, e, hn⟩ := k2 b hb; exact Or.inr ⟨n, e, by omega, by omega⟩

/-- The label claim for one lowering run, as a hypothesis for the alternative loop. -/
def TLab (cl : String → Bool) (tp : LNIRType → Bool) (rt : LLVMType) (f : Nat) : Prop :=
  ∀ lbl acc st c st', tCode cl tp c = true → lowerCodeCFG rt f lbl [] acc st c = some st' →
    (∀ n, lbl = blkLabel n → n < st.nextBlk) →
    ∃ X, st'.blocks = st.blocks ++ X ∧ st.nextBlk ≤ st'.nextBlk ∧ LP X lbl st.nextBlk st'.nextBlk

theorem alts_labels (cl : String → Bool) (tp : LNIRType → Bool) (rt : LLVMType) (sop : Operand) (sv so sj) (s : ScalarTy) (w : IntWidth) (N : Nat)
    (HS : ∀ rf < N, TLab cl tp rt rf) :
    ∀ alts rem lbl phis ins cur st', rem ≤ N → tAlts cl tp alts = true →
      (∀ n, lbl = blkLabel n → n < cur.nextBlk) →
      lowerCodeCFG.emitScalarAlts rt none sop sv so sj s w rem lbl phis ins cur alts = some st' →
      ∃ X, st'.blocks = cur.blocks ++ X ∧ cur.nextBlk ≤ st'.nextBlk ∧ LP X lbl cur.nextBlk st'.nextBlk := by
  intro alts
  induction alts with
  | nil =>
    intro rem lbl phis ins cur st' _ _ _ hl
    rcases rem with _ | rf
    · simp [lowerCodeCFG.emitScalarAlts] at hl
    · simp [lowerCodeCFG.emitScalarAlts, LowerState.addBlock] at hl
      subst hl
      exact ⟨_, rfl, Nat.le_refl _, LP_one _ _ _⟩
  | cons alt more ih =>
    intro rem lbl phis ins cur st' hr ht H hl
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
          obtain ⟨X1, e1, l1, p1⟩ := HS rf (by omega) _ _ _ b s5 ht.1 h5 (fun n hn => by
            have := blkLabel_inj hn
            simp [LowerState.addBlock, LowerState.freshTmp, LowerState.freshBlk] at this ⊢; omega)
          obtain ⟨X2, e2, l2, p2⟩ := ih rf _ _ _ _ _ (by omega) ht.2 (fun n hn => by
            have := blkLabel_inj hn
            simp [LowerState.addBlock, LowerState.freshTmp, LowerState.freshBlk] at this l1 ⊢; omega) h6
          simp only [LowerState.addBlock, LowerState.freshTmp, LowerState.freshBlk] at e1 l1 p1
          refine ⟨_ :: (X1 ++ X2), by rw [e2, e1]; simp; exact rfl, by omega, ?_⟩
          exact LP_combine _ rfl H p1 p2 (by omega) l2
        · simp [lowerCodeCFG.emitScalarAlts, hs] at hl

theorem tree_labels (cl : String → Bool) (tp : LNIRType → Bool) (rt : LLVMType) : ∀ fuel, TLab cl tp rt fuel := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel IH =>
    rcases fuel with _ | n
    · intro lbl acc st c st' _ hl; simp [lowerCodeCFG] at hl
    have ih := IH n (Nat.lt_succ_self n)
    intro lbl acc st c st' hc hl H
    cases c
    case ret x =>
      cases hxv : st.lookupVar? x with
      | none => simp [lowerCodeCFG, hxv] at hl
      | some p =>
        obtain ⟨ty, op⟩ := p
        simp [lowerCodeCFG, hxv, LowerState.addBlock] at hl
        obtain ⟨-, rfl⟩ := hl
        exact ⟨_, rfl, Nat.le_refl _, LP_one _ _ _⟩
    case letLit dst ty lit k =>
      cases lit with
      | word s bv =>
        by_cases hty : ty = .scalar s
        · subst hty; simp [lowerCodeCFG] at hl; simp only [tCode, Bool.and_eq_true] at hc
          exact ih lbl acc (st.bindVar _ _ _) k st' hc.2 hl H
        · simp [lowerCodeCFG, hty] at hl
      | unit =>
        by_cases hty : ty = .unit
        · subst hty; simp [lowerCodeCFG] at hl; simp only [tCode, Bool.and_eq_true] at hc
          exact ih lbl acc (st.bindVar _ _ _) k st' hc.2 hl H
        · simp [lowerCodeCFG, hty] at hl
      | imm t => simp [tCode] at hc
    case letOp dst ty op args k =>
      simp only [tCode, Bool.and_eq_true] at hc
      obtain ⟨⟨hc1, -⟩, hc2⟩ := hc
      have hc : opOK op args = true ∧ tCode cl tp k = true := ⟨hc1, hc2⟩
      cases hp : lowerPrimOp st dst ty op args with
      | none => simp [lowerCodeCFG, hp] at hl
      | some p =>
        obtain ⟨ins, st1⟩ := p
        simp [lowerCodeCFG, hp] at hl
        obtain ⟨hb, hn⟩ := lowerPrimOp_pres hp
        obtain ⟨X, e, l, q⟩ := ih lbl _ _ k st' hc.2 hl (by rw [hn]; exact H)
        rw [hn] at l q
        exact ⟨X, by rw [e, hb], l, q⟩
    case call dst ty f args k =>
      simp only [tCode, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨-, -⟩, hu⟩, hf⟩, hk⟩ := hc
      obtain ⟨_, _, _, _, st1, _, _, _, _, _, h2, _, _, _, _, _, hn, hl2⟩ := lower_call_inv hu hf hl
      obtain ⟨X, e, l, q⟩ := ih lbl _ _ k st' hk hl2 (by intro m hm; rw [show (st1.bindVar dst ty _).nextBlk = st.nextBlk from hn]; exact H m hm)
      rw [show (st1.bindVar dst ty _).nextBlk = st.nextBlk from hn] at l q
      exact ⟨X, by rw [e]; exact congrArg (· ++ X) h2, l, q⟩
    case guard g f r =>
      simp [tCode] at hc
      obtain ⟨⟨hg, hf⟩, hr⟩ := hc
      obtain ⟨cop, cins, st1, st5, hgc, h5, h6⟩ := lower_guard_inv hl
      obtain ⟨hs1, -⟩ := guard_struct hg hgc
      have hb1 : st1.blocks = st.blocks := (congrArg LowerState.blocks hs1 :)
      have hn1 : st1.nextBlk = st.nextBlk := (congrArg LowerState.nextBlk hs1 :)
      obtain ⟨X1, e1, l1, p1⟩ := ih _ _ _ f st5 hf h5 (fun m hm => by
        have := blkLabel_inj hm
        simp [gSt4, LowerState.addBlock, LowerState.freshBlk] at this ⊢; omega)
      obtain ⟨X2, e2, l2, p2⟩ := ih _ _ _ r st' hr h6 (fun m hm => by
        have := blkLabel_inj hm
        simp [gSt4, LowerState.addBlock, LowerState.freshBlk] at this l1 ⊢; omega)
      simp only [gSt4, LowerState.addBlock, LowerState.freshBlk] at e1 l1 p1 e2 l2 p2
      rw [hn1] at l1 p1 p2
      refine ⟨gBlk st1 lbl acc cins cop :: (X1 ++ X2), by rw [e2, e1, hb1]; simp, by omega, ?_⟩
      exact LP_combine _ rfl H p1 p2 (by omega) l2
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
            exact alts_labels cl tp rt sop _ _ _ s _ n (fun rf hrf => IH rf (by omega)) alts n _ _ _ _ _
              (Nat.le_refl _) hc.2 H hl
          | unit => simp [lowerCodeCFG, hsv] at hl
          | obj =>
            rcases alts with _ | ⟨a, more⟩
            · simp at hc
            rcases n with _ | m <;>
              cases a <;> simp [tAlts] at hc <;> rename_i l _ <;> cases l <;> simp [tAlts] at hc <;>
              simp [lowerCodeCFG, hsv, lowerCodeCFG.emitObjAlts] at hl
    all_goals simp [tCode] at hc

theorem entry_ne (n : Nat) : "entry" ≠ blkLabel n := by
  intro h
  have := congrArg (fun s => s.toList.head?) h
  simp [blkLabel] at this

theorem paramFold_pres : ∀ (ps : List Param) (b : LowerState × List LLVMParam),
    (ps.foldl paramStep b).1.blocks = b.1.blocks ∧ (ps.foldl paramStep b).1.allJps = b.1.allJps
  | [], _ => ⟨rfl, rfl⟩
  | p :: ps, b => paramFold_pres ps (paramStep b p)

/-- **`LabelsNodup` discharged** for every declaration with a tree-shaped body. -/
theorem tree_decl_labels {cl tp localSigs ext fuel d fn exts} (htc : tCode cl tp d.body = true)
    (hl : lowerDeclToFn localSigs d fuel ext = some (fn, exts)) : LabelsNodup fn := by
  simp only [lowerDeclToFn, List.forIn_pure_yield_eq_foldl] at hl
  split at hl
  · simp at hl
  · have hfold : List.foldl (fun (b : LowerState × List LLVMParam) (a : Param) =>
        ((b.fst.freshVarReg a.id).snd.bindVar a.id a.ty (Operand.reg (b.fst.freshVarReg a.id).fst),
          b.snd ++ [({ name := (b.fst.freshVarReg a.id).fst, ty := llvmTypeOfLNIR a.ty } : LLVMParam)]))
        (({ localSigs := localSigs, externSigs := ext } : LowerState), ([] : List LLVMParam)) d.params =
        d.params.foldl paramStep ({ localSigs := localSigs, externSigs := ext }, []) := rfl
    rw [hfold] at hl
    simp only [pure, bind, Option.bind] at hl
    split at hl
    · simp at hl
    · rename_i st1 hst1
      obtain ⟨-, hj, -⟩ := tree_struct cl tp _ fuel "entry" [] _ d.body st1 htc hst1
      obtain ⟨hb0, hj0'⟩ := paramFold_pres d.params ({ localSigs := localSigs, externSigs := ext }, [])
      have hj0 : st1.allJps = [] := by rw [hj, hj0']
      obtain ⟨X, e, -, lp⟩ := tree_labels cl tp _ fuel "entry" [] _ d.body st1 htc hst1
        (fun n hn => absurd hn (entry_ne n))
      cases fuel with
      | zero => simp [lowerCodeCFG] at hst1
      | succ f =>
        dsimp only at hl
        simp only [drain_nil _ _ _ _ hj0, attach_nil _ hj0, Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        unfold LabelsNodup
        simp only
        rw [e, hb0]
        simpa using lp.1

/-- Every function emitted for a module whose bodies are in `tCode cl` has distinct labels. -/
theorem frag_labels (cl : String → Bool) (tp : LNIRType → Bool) {m ll}
    (hfrag : (lfModule m && m.decls.all (fun d => tCode cl tp d.body)) = true)
    (hl : lowerModuleFrag m = some ll) : ∀ fn ∈ ll.fns, LabelsNodup fn := by
  simp only [Bool.and_eq_true, List.all_eq_true] at hfrag
  rw [lowerModuleFrag_accepts hfrag.1] at hl
  simp only [lowerModuleChecked, Option.bind] at hl
  cases ha : assembleModule m with
  | none => simp [ha] at hl
  | some l0 =>
    simp only [ha] at hl
    rw [verify_eq hl]
    obtain ⟨-, -, hsrc, -⟩ := assemble_inv ha
    intro fn hfm
    obtain ⟨d, hd, e, hle⟩ := hsrc fn hfm
    exact tree_decl_labels (hfrag.2 d hd) hle

/-- **The module-level simulation for tree-shaped modules, with no checked condition.** -/
theorem lower_sim_tree_closed (ext : ExtOracle) {m ll} (hfrag : tModule m = true)
    (hl : lowerModuleFrag m = some ll) :
    ∀ d fn vals args env h Q, m.decls.find? (·.name == d.name) = some d →
      ll.fns.find? (·.name == d.name) = some fn → ArgsLL d.params vals args → ArgsNorm vals →
      bindParamList d.params vals [] = some env → OmniEval (progOf ext m) env [] h d.body Q →
      ∀ k, 4096 ≤ k → ∃ lv v ty, execFn ll fn args (k + 1) = .returned (some lv) ∧ Q v h ∧
        ValLL ty v lv ∧ llvmTypeOfLNIR ty = llvmTypeOfLNIR d.retTy :=
  lower_sim_tree ext hfrag hl (frag_labels (fun _ => false) (fun _ => true) hfrag hl)
