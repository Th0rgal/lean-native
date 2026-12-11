import LeanNative.Proofs.Lowering.ObjSim
import LeanNative.Proofs.Lowering.LowerTreeFn

/-!
# Track B (object lowering 24/n): whole functions with a straight-line object body

`obj_decl_sim` lifts `obj_sim` (#215) to `lowerDeclToFn`. Parameters may be objects: the
parameter loop (`paramLoopO_inv`) establishes `EnvLLO` from `TysO`-related arguments, and
`EnvPtrs` from pointer arguments below `h.nextAddr`. `obj_execFn` states the result through
`execFn` with the runtime-shim oracle.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim

/-- Every pointer among `vals` is below `n`. -/
def ValsBelow (vals : List Val) (n : Nat) : Prop := ∀ c, Val.ptr c ∈ vals → c < n

theorem paramLoopO_inv (φ : AddrMap) (n : Nat) : ∀ (ps : List Param) vals args (st : LowerState) acc env env' σ,
    TysO φ (ps.map (·.ty)) vals args → ValsBelow vals n → EnvLLO φ st env σ → EnvPtrs env n →
    bindParamList ps vals env = some env' →
    ∃ ps' σ', (ps.foldl paramStep (st, acc)).2 = acc ++ ps' ∧ bindArgs σ ps' args = some σ' ∧
      EnvLLO φ (ps.foldl paramStep (st, acc)).1 env' σ' ∧ EnvPtrs env' n ∧
      (ps.foldl paramStep (st, acc)).1.blocks = st.blocks ∧
      (ps.foldl paramStep (st, acc)).1.allJps = st.allJps ∧ σ'.mem = σ.mem
  | [], vals, args, st, acc, env, env', σ, hA, _, hE, hP, hb => by
    cases vals <;> cases args <;> simp [TysO] at hA
    simp [bindParamList] at hb; subst hb
    exact ⟨[], σ, by simp, rfl, hE, hP, rfl, rfl, rfl⟩
  | p :: ps, vals, args, st, acc, env, env', σ, hA, hV, hE, hP, hb => by
    cases vals with
    | nil => simp [TysO] at hA
    | cons v vs =>
      cases args with
      | nil => simp [TysO] at hA
      | cons a as =>
        obtain ⟨hv, hA'⟩ := hA
        have hE' := EnvLLO.bindFresh (d := p.id) hE hv
        have hP' : EnvPtrs (env.bind p.id v) n := hP.bind (fun c hc => hV c (by simp [hc]))
        obtain ⟨ps', σ', h1, h2, h3, hP2, h4, h5, h6⟩ :=
          paramLoopO_inv φ n ps vs as (paramStep (st, acc) p).1 (paramStep (st, acc) p).2 _ env' _
            hA' (fun c hc => hV c (by simp [hc])) hE' hP' hb
        refine ⟨{ name := varReg p.id st.nextTmp, ty := llvmTypeOfLNIR p.ty } :: ps', σ', ?_, ?_, h3, hP2, h4, h5,
          h6.trans rfl⟩
        · simp only [List.foldl_cons]; refine h1.trans ?_; simp [paramStep, LowerState.freshVarReg]
        · simpa [bindArgs] using h2

/-- **A declaration whose body is in the straight-line object fragment.** Its lowered function
    is one `ret` block. Run under the runtime-shim oracle from any memory related to the entry
    heap, it returns a value `VRel`-related to every `LNIR0` result, with the final heap related to
    the final memory. -/
theorem obj_decl_sim {localSigs ext fuel d fn exts vals args env prog h Q} {oracle : Oracle}
    (hS : ObjShims oracle) {mod_ : LLVMModule} (hM : NoShimFns mod_) (k : Nat) (ok : String → Bool)
    (HC : CallSimO (RC oracle mod_ k) prog ok localSigs ∧ CallSimO (RC oracle mod_ k) prog ok ext)
    (hMF : MemFrame (RC oracle mod_ k) ok) (φ : AddrMap) (mem : ByteMem) (globals : List (GlobalSym × BitVec 64))
    (hsc : sCodeO ok d.body = true) (hl : lowerDeclToFn localSigs d fuel ext = some (fn, exts))
    (hA : TysO φ (d.params.map (·.ty)) vals args) (hV : ValsBelow vals h.nextAddr)
    (H : HeapMemS φ h mem) (hI : HInv h) (hR : mem.nextAlloc + allocBudget d.body < 2 ^ 63)
    (hb : bindParamList d.params vals [] = some env) (hO : OmniEval prog env [] h d.body Q) :
    ∃ entry σ lv mem' v ty h' φ', fn.blocks = [entry] ∧
      bindArgs { mem := mem, globals := globals } fn.params args = some σ ∧
      (∀ j, execBlockBy (RC oracle mod_ k) fn (j + 1) σ entry = .returned (some lv) mem') ∧ Q v h' ∧
      VRel φ' ty v lv ∧ HeapMemS φ' h' mem' ∧ llvmTypeOfLNIR ty = llvmTypeOfLNIR d.retTy := by
  simp only [lowerDeclToFn, List.forIn_pure_yield_eq_foldl] at hl
  split at hl
  · simp at hl
  · have hE0 : EnvLLO φ ({ localSigs := localSigs, externSigs := ext } : LowerState) []
        { mem := mem, globals := globals } := by
      intro x ty op hx; simp [LowerState.lookupVar?] at hx
    have hP0 : EnvPtrs [] h.nextAddr := by intro x c hx; simp [VarEnv.lookup?] at hx
    obtain ⟨ps', σ, h1, h2, h3, hP, h4, h5, h6⟩ := paramLoopO_inv φ h.nextAddr d.params vals args
      ({ localSigs := localSigs, externSigs := ext } : LowerState) [] [] env _ hA hV hE0 hP0 hb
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
      obtain ⟨more, op, ty, v, σ', h', φ', hbl, hx, hQ, hv, H', ht, hj⟩ :=
        obj_sim _ hS hM k prog [] ok localSigs ext HC hMF fuel "entry" [] _ d.body st1 env h Q σ φ hsc hst1
          h3 hP (by rw [h6]; exact H) hI (by rw [h6]; exact hR)
          (paramFold_sigs d.params _).1 (paramFold_sigs d.params _).2 hO
      have hj0 : st1.allJps = [] := by rw [hj, h5]
      cases fuel with
      | zero => simp [lowerCodeCFG] at hst1
      | succ f =>
        dsimp only at hl
        simp only [drain_nil _ _ _ _ hj0, attach_nil _ hj0, Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        rw [h4] at hbl
        refine ⟨{ label := "entry", phis := [], body := more, term := .ret (some (llvmTypeOfLNIR d.retTy, op)) },
          σ, evalTypedOperand σ' (llvmTypeOfLNIR d.retTy) op, σ'.mem, v, ty, h', φ', by simp [hbl], by simpa [h1] using h2, ?_, hQ, ?_, H', ht⟩
        · intro j; simp [execBlockBy, evalPhis, commitPhis, hx]
        · exact hv

/-- `obj_decl_sim` through `execFn` with the runtime-shim oracle. -/
theorem obj_execFn {localSigs ext fuel d fn exts vals args env prog h Q} {oracle : Oracle}
    (hS : ObjShims oracle) {ll : LLVMModule} (hM : NoShimFns ll) (k : Nat) (ok : String → Bool)
    (HC : CallSimO (RC oracle ll k) prog ok localSigs ∧ CallSimO (RC oracle ll k) prog ok ext)
    (hMF : MemFrame (RC oracle ll k) ok) (φ : AddrMap) (mem0 : ByteMem) (globals : List (GlobalSym × BitVec 64))
    (hg : initGlobals ll = some (mem0, globals))
    (hsc : sCodeO ok d.body = true) (hl : lowerDeclToFn localSigs d fuel ext = some (fn, exts))
    (hA : TysO φ (d.params.map (·.ty)) vals args) (hV : ValsBelow vals h.nextAddr)
    (H : HeapMemS φ h mem0) (hI : HInv h) (hR : mem0.nextAlloc + allocBudget d.body < 2 ^ 63)
    (hb : bindParamList d.params vals [] = some env) (hO : OmniEval prog env [] h d.body Q) :
    ∃ lv v ty h' φ', execFn ll fn args (k + 1) oracle = .returned (some lv) ∧ Q v h' ∧ VRel φ' ty v lv ∧
      llvmTypeOfLNIR ty = llvmTypeOfLNIR d.retTy := by
  obtain ⟨entry, σ, lv, mem', v, ty, h', φ', hfb, hbind, hex, hQ, hv, -, ht⟩ :=
    obj_decl_sim hS hM k ok HC hMF φ mem0 globals hsc hl hA hV H hI hR hb hO
  refine ⟨lv, v, ty, h', φ', ?_, hQ, hv, ht⟩
  have := hex k
  simp [execFn, hg, hfb, hbind, execBlock, calleeResToOutcome, this]

end LeanNative.Proofs.Lowering.ObjRel
