import LeanNative.Proofs.Lowering.LowerTree

/-!
# Track B: whole functions with a tree-shaped body

`tree_decl_sim` and `tree_execFn` lift `tree_sim` to `lowerDeclToFn` and `execFn`. They rest on
one checked condition on the emitted function: its block labels are pairwise distinct
(`LabelsNodup`). That condition is decidable, and `findBlock` needs it to resolve each label to
its own block.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR

theorem isBin_lfOp {op} (h : isBin op = true) : lfOp op = true := by
  cases op <;> simp [isBin] at h <;> rfl

theorem opOK_lfOp {op args} (h : opOK op args = true) : lfOp op = true := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> cases op <;> simp [opOK, isBin] at h <;> rfl

theorem gSimple_lfGuard {g} (h : gSimple g = true) : lfGuard g = true := by
  cases g <;> simp [gSimple] at h <;> rfl

mutual
theorem tCode_lf {cl : String → Bool} {tp : LNIRType → Bool} : ∀ c, tCode cl tp c = true → lfCode c = true
  | .ret _, _ => by simp [lfCode]
  | .letLit _ _ (.word _ _) k, h => by simp only [tCode, Bool.and_eq_true] at h; simp [lfCode, tCode_lf k h.2]
  | .letLit _ _ .unit k, h => by simp only [tCode, Bool.and_eq_true] at h; simp [lfCode, tCode_lf k h.2]
  | .letOp _ _ op _ k, h => by
    simp only [tCode, Bool.and_eq_true] at h; simp [lfCode, opOK_lfOp h.1.1, tCode_lf k h.2]
  | .guard g f r, h => by
    simp [tCode] at h
    simp [lfCode, gSimple_lfGuard h.1.1, tCode_lf f h.1.2, tCode_lf r h.2]
  | .cases _ alts none, h => by
    simp only [tCode, Bool.and_eq_true] at h
    simp [lfCode, lfOpt, h.1, tAlts_lf alts h.2]
  | .cases _ _ (some _), h => by simp [tCode] at h
  | .letLit _ _ (.imm _) _, h => by simp [tCode] at h
  | .call _ _ f _ k, h => by
    simp only [tCode, Bool.and_eq_true] at h
    simp only [lfCode, Bool.and_eq_true]; exact ⟨h.1.2, tCode_lf k h.2⟩
  | .alloc .., h | .reuse .., h | .rcInc .., h | .rcDec .., h
  | .jp .., h | .jmp .., h | .unreachable, h => by simp [tCode] at h

theorem tAlts_lf {cl : String → Bool} {tp : LNIRType → Bool} : ∀ alts, tAlts cl tp alts = true → lfAlts alts = true
  | [], _ => by simp [lfAlts]
  | .litAlt (.word _ _) b :: r, h => by
    simp only [tAlts, Bool.and_eq_true] at h
    simp [lfAlts, lfAlt, tCode_lf b h.1, tAlts_lf r h.2]
  | .litAlt (.imm _) _ :: _, h => by simp [tAlts] at h
  | .litAlt .unit _ :: _, h => by simp [tAlts] at h
  | .ctorAlt .. :: _, h => by simp [tAlts] at h
end

/-- The checked condition: block labels are pairwise distinct. -/
def LabelsNodup (fn : LLVMFn) : Prop := (fn.blocks.map (·.label)).Nodup

theorem find_of_nodup : ∀ (l : List LLVMBlock), (l.map (·.label)).Nodup → ∀ b ∈ l,
    l.find? (fun x => x.label == b.label) = some b
  | [], _, b, hb => by simp at hb
  | x :: t, hnd, b, hb => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hb with rfl | hb'
    · simp
    · have hne : x.label ≠ b.label := fun e => hnd.1 (e ▸ List.mem_map_of_mem hb')
      have hb2 : (x.label == b.label) = false := Bool.eq_false_iff.2 (fun e => hne (eq_of_beq e))
      rw [List.find?_cons, hb2]
      exact find_of_nodup t hnd.2 b hb'

theorem fnHas_of_nodup {fn : LLVMFn} (h : LabelsNodup fn) : FnHas fn fn.blocks :=
  fun b hb => find_of_nodup _ h b hb

/-- A declaration with a tree-shaped body: the lowered function's entry block returns a value
    related to every `LNIR0` result, once the block fuel reaches the lowering fuel. -/
theorem paramFold_sigs : ∀ (ps : List Param) (b : LowerState × List LLVMParam),
    (ps.foldl paramStep b).1.localSigs = b.1.localSigs ∧ (ps.foldl paramStep b).1.externSigs = b.1.externSigs
  | [], _ => ⟨rfl, rfl⟩
  | p :: ps, b => paramFold_sigs ps (paramStep b p)

theorem paramFold_varTy {tp : LNIRType → Bool} : ∀ (ps : List Param) (b : LowerState × List LLVMParam),
    VarTy b.1 tp → (∀ p ∈ ps, tp p.ty = true) → VarTy (ps.foldl paramStep b).1 tp
  | [], _, hb, _ => hb
  | p :: ps, b, hb, hp => paramFold_varTy ps (paramStep b p)
      ((hb.congr (st' := (b.1.freshVarReg p.id).2) rfl rfl).bind (hp p (by simp)))
      (fun q hq => hp q (by simp [hq]))

theorem tree_decl_sim {cl tp localSigs ext fuel d fn exts vals args env prog h Q} (R : RunCall)
    (mem : ByteMem) (globals : List (GlobalSym × BitVec 64))
    (HC : CallSim R prog tp cl localSigs ∧ CallSim R prog tp cl ext)
    (htc : tCode cl tp d.body = true) (hpt : ∀ p ∈ d.params, tp p.ty = true) (hl : lowerDeclToFn localSigs d fuel ext = some (fn, exts))
    (hnd : LabelsNodup fn)
    (hA : ArgsLL d.params vals args) (hN : ArgsNorm vals)
    (hb : bindParamList d.params vals [] = some env) (hO : OmniEval prog env [] h d.body Q) :
    ∃ entry rest σ lv mem' v ty, fn.blocks = entry :: rest ∧
      bindArgs { mem := mem, globals := globals } fn.params args = some σ ∧
      (∀ k, fuel ≤ k → execBlockBy R fn (k + 1) σ entry = .returned (some lv) mem') ∧ Q v h ∧
      ValLL ty v lv ∧ llvmTypeOfLNIR ty = llvmTypeOfLNIR d.retTy ∧ tp ty = true ∧ ValNorm v := by
  simp only [lowerDeclToFn, List.forIn_pure_yield_eq_foldl] at hl
  split at hl
  · simp at hl
  · have hE0 : EnvLL ({ localSigs := localSigs, externSigs := ext } : LowerState) [] { mem := mem, globals := globals } := by
      intro x ty op hx; simp [LowerState.lookupVar?] at hx
    obtain ⟨ps', σ, h1, h2, h3, h4, h5⟩ := paramLoop_inv d.params vals args
      ({ localSigs := localSigs, externSigs := ext } : LowerState) [] [] env _ hA hN hE0 hb
    have hfold : List.foldl (fun (b : LowerState × List LLVMParam) (a : Param) =>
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
      have hj0 : st1.allJps = [] := by rw [hj]; exact h5
      obtain ⟨-, more, t, rest, hsh, -⟩ := lowerCodeCFG_shape (tCode_lf _ htc) hst1
      cases fuel with
      | zero => simp [lowerCodeCFG] at hst1
      | succ f =>
        dsimp only at hl
        simp only [drain_nil _ _ _ _ hj0, attach_nil _ hj0, Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        have hF : FnHas _ st1.blocks := fnHas_of_nodup hnd
        obtain ⟨blk, lv, mem', v, ty, b1, b2, -, b4, b5, b6, b7, b8, b9⟩ :=
          tree_sim _ R prog [] _ cl tp localSigs ext HC (f + 1) "entry" [] _ d.body st1 env h Q σ σ htc hst1 rfl h3 hO hF
            (paramFold_sigs d.params _).1 (paramFold_sigs d.params _).2
            (paramFold_varTy d.params _ (fun x ty op h => by simp [LowerState.lookupVar?] at h) hpt)
        rw [h4] at hsh
        simp only [List.nil_append] at hsh
        have hhd := hF _ (by rw [hsh]; exact List.mem_cons_self ..)
        have hblk := hF _ b1
        rw [b2] at hblk
        simp only at hhd
        rw [hhd] at hblk
        cases hblk
        exact ⟨_, rest, σ, lv, mem', v, ty, hsh, by simpa [h1] using h2, b4, b5, b6, b7, b8, b9⟩

/-- `tree_decl_sim` through `execFn`. -/
theorem tree_execFn {cl tp localSigs ext fuel d fn exts vals args env prog h Q} (ll : LLVMModule)
    (mem0 : ByteMem) (globals : List (GlobalSym × BitVec 64)) (k : Nat) (hk : fuel ≤ k)
    (hg : initGlobals ll = some (mem0, globals))
    (HC : CallSim (runCallWith ll (k + 1)) prog tp cl localSigs ∧ CallSim (runCallWith ll (k + 1)) prog tp cl ext)
    (htc : tCode cl tp d.body = true) (hpt : ∀ p ∈ d.params, tp p.ty = true) (hl : lowerDeclToFn localSigs d fuel ext = some (fn, exts))
    (hnd : LabelsNodup fn) (hA : ArgsLL d.params vals args) (hN : ArgsNorm vals)
    (hb : bindParamList d.params vals [] = some env) (hO : OmniEval prog env [] h d.body Q) :
    ∃ lv v ty, execFn ll fn args (k + 1) = .returned (some lv) ∧ Q v h ∧ ValLL ty v lv ∧
      llvmTypeOfLNIR ty = llvmTypeOfLNIR d.retTy := by
  obtain ⟨entry, rest, σ, lv, mem', v, ty, hfb, hbind, hex, hQ, hv, ht, -, -⟩ :=
    tree_decl_sim (runCallWith ll (k + 1)) mem0 globals HC htc hpt hl hnd hA hN hb hO
  refine ⟨lv, v, ty, ?_, hQ, hv, ht⟩
  simp [execFn, hg, hfb, hbind, execBlock, hex k hk, calleeResToOutcome]
