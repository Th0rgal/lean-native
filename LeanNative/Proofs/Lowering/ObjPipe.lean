import LeanNative.Proofs.Lowering.ObjDecl
import LeanNative.Proofs.Lowering.PipeLowerDecl

/-!
# Track B (object lowering 26/n): end to end for one call-free object declaration

`pipeline_lower_sim_fn_obj` is the object analogue of `pipeline_lower_sim_fn` (#167). Track A's
`pipeOwnOK` refinement is applied to the source module. The optimized module is restricted to the
callee closure `T` of `fn` (`closedB`), lowered with the default `lowerModuleChecked`, and the
optimized body of `fn` must be in the straight-line object fragment `sCodeO` with no calls
admitted (`ok := fun _ => false`). The run is then simulated by `obj_execFn` under any oracle
satisfying `ObjShims`. The Boolean `pipeLowerFnObjOK` checks every syntactic condition. It accepts
only code covered by proven clauses: the i32 box/unbox, `projObj`, `projScalar`, `alloc` and
`dec` shims, and the scalar ops of `opL`.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Transform LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.Own
open LeanNative.Proofs.Passes.InlOwn LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.ValNorm

/-- `fn_of_decl` for the default lowering `lowerModuleChecked`. -/
theorem fn_of_declC {m ll d} (hl : lowerModuleChecked m = some ll) (hd : d ∈ m.decls) :
    ∃ fn e, ll.fns.find? (·.name == d.name) = some fn ∧ lowerDeclToFn (sigsOf m) d 4096 m.externSigs = some (fn, e) := by
  simp only [lowerModuleChecked, Option.bind] at hl
  cases ha : assembleModule m with
  | none => simp [ha] at hl
  | some l0 =>
    simp only [ha] at hl
    rw [verify_eq hl]
    obtain ⟨-, hnds, hsrc, hall⟩ := assemble_inv ha
    obtain ⟨⟨fn, e⟩, hx, hmem⟩ := hall d hd
    cases hf : l0.fns.find? (·.name == d.name) with
    | none =>
      have := List.find?_eq_none.1 hf fn hmem
      simp [lowerDeclToFn_name hx] at this
    | some fn' =>
      have hm' := List.mem_of_find?_eq_some hf
      have hn' : fn'.name = d.name := by simpa using List.find?_some hf
      obtain ⟨d', hd', e', hle'⟩ := hsrc fn' hm'
      have : d' = d := eq_of_name _ hnds d' hd' d hd (by rw [← lowerDeclToFn_name hle', hn'])
      subst this
      exact ⟨fn', e', rfl, hle'⟩

/-- No lowered function is named like a runtime shim. -/
def noShimNames (ll : LLVMModule) : Bool := ll.fns.all fun f => !f.name.startsWith "lean_native_rt_"

theorem noShimFns_of {ll : LLVMModule} (h : noShimNames ll = true) : NoShimFns ll := by
  intro sym hs
  rw [List.find?_eq_none]
  intro f hf hn
  have := List.all_eq_true.mp h f hf
  simp only [beq_iff_eq] at hn
  rw [hn, hs] at this
  simp at this

/-- **The per-declaration object check.** -/
def pipeLowerFnObjOK (extSig : Sig) (m : Module) (S : List String) (fn : String) : Bool :=
  let T := closeOver fn (optimizeModule m).1
  S.contains fn && T.contains fn && pipeOwnOK extSig m S && closedB T (optimizeModule m).1 &&
    (match lowerModuleChecked (subOf (optimizeModule m).1 T) with
      | some ll => noShimNames ll
      | none => false) &&
    (match (optimizeModule m).1.decls.find? (·.name == fn) with
      | some d => sCodeO (fun _ => false) d.body
      | none => false)

/-- **End to end for one call-free object declaration `fn`.** -/
theorem pipeline_lower_sim_fn_obj {ext : ExtOracle} {extSig : Sig} {m : Module} (S : List String) (fn : String)
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hE : ExtOwnSig extSig ext) (hD : ∀ m, ExternDet (progOf ext m))
    (hC : pipeLowerFnObjOK extSig m S fn = true) {oracle : Oracle} (hS : ObjShims oracle) :
    ∃ ll, lowerModuleChecked (subOf (optimizeModule m).1 (closeOver fn (optimizeModule m).1)) = some ll ∧
    ∀ d roots env h Q vals args (φ : AddrMap), m.decls.find? (·.name == fn) = some d →
      pipeOwnAdm fn d.params roots env h → ObsClosed roots Q →
      bindParamList d.params vals [] = some env → TysO φ (d.params.map (·.ty)) vals args →
      ValsBelow vals h.nextAddr → OmniEval (progOf ext m) env [] h d.body Q →
      ∃ d' llfn, (optimizeModule m).1.decls.find? (·.name == fn) = some d' ∧ d'.params = d.params ∧
        ll.fns.find? (·.name == fn) = some llfn ∧
        ∀ mem0 globals, initGlobals ll = some (mem0, globals) → HeapMemS φ h mem0 → HInv h →
          mem0.nextAlloc + allocBudget d'.body < 2 ^ 63 →
          ∀ k, ∃ lv v ty h' φ', execFn ll llfn args (k + 1) oracle = .returned (some lv) ∧ Q v h' ∧
            VRel φ' ty v lv ∧ llvmTypeOfLNIR ty = llvmTypeOfLNIR d'.retTy := by
  simp only [pipeLowerFnObjOK, Bool.and_eq_true] at hC
  obtain ⟨⟨⟨⟨⟨hSf, hT⟩, hA⟩, hcl⟩, hL⟩, hB⟩ := hC
  cases hl : lowerModuleChecked (subOf (optimizeModule m).1 (closeOver fn (optimizeModule m).1)) with
  | none => simp [hl] at hL
  | some ll =>
    simp only [hl] at hL
    refine ⟨ll, rfl, ?_⟩
    intro d roots env h Q vals args φ hd hAd hQ hb hTy hV hO
    obtain ⟨d', hd', hps, hR⟩ := optimizeModule_modRefinesOn_own S hX hN hE hD hA fn d hd (by simpa using hSf)
    have hO' := hR roots env h Q hAd hQ hO
    have hname : d'.name = fn := by simpa using List.find?_some hd'
    subst hname
    have hr : rcode ((closeOver d'.name (optimizeModule m).1).contains ·) d'.body = true := by
      have := List.all_eq_true.mp hcl d'.name (by simpa using hT)
      rw [hd'] at this; exact this
    have hO2 := omni_restrict hcl hO' hr
    have hds : (subOf (optimizeModule m).1 (closeOver d'.name (optimizeModule m).1)).decls.find?
        (·.name == d'.name) = some d' := by
      rw [find_sub hT]; exact hd'
    obtain ⟨llfn, e, hll, hlow⟩ := fn_of_declC hl (List.mem_of_find?_eq_some hds)
    rw [hd'] at hB
    refine ⟨d', llfn, hd', hps, hll, fun mem0 globals hg H hI hRm k => ?_⟩
    have hM := noShimFns_of hL
    obtain ⟨lv, v, ty, h', φ', hx, hQ', hv, ht⟩ :=
      obj_execFn hS hM k (fun _ => false) ⟨CallSimO.none _ _ _, CallSimO.none _ _ _⟩
        (fun _ _ _ _ _ _ h => by cases h) φ mem0 globals hg hB hlow (hps ▸ hTy) hV H hI hRm (hps ▸ hb) hO2
    exact ⟨lv, v, ty, h', φ', hx, hQ', hv, ht⟩

/-- **The same, from any memory related to the entry heap.** The lowered function, run as a block
    under the runtime-shim oracle from any `mem` with `HeapMemS φ h mem` (for instance, the
    memory of a caller), returns a value related to the source result, with the final heap
    related to the final memory. -/
theorem pipeline_lower_sim_fn_obj_mem {ext : ExtOracle} {extSig : Sig} {m : Module} (S : List String) (fn : String)
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hE : ExtOwnSig extSig ext) (hD : ∀ m, ExternDet (progOf ext m))
    (hC : pipeLowerFnObjOK extSig m S fn = true) {oracle : Oracle} (hS : ObjShims oracle) :
    ∃ ll, lowerModuleChecked (subOf (optimizeModule m).1 (closeOver fn (optimizeModule m).1)) = some ll ∧
    ∀ d roots env h Q vals args (φ : AddrMap), m.decls.find? (·.name == fn) = some d →
      pipeOwnAdm fn d.params roots env h → ObsClosed roots Q →
      bindParamList d.params vals [] = some env → TysO φ (d.params.map (·.ty)) vals args →
      ValsBelow vals h.nextAddr → OmniEval (progOf ext m) env [] h d.body Q →
      ∃ d' llfn, (optimizeModule m).1.decls.find? (·.name == fn) = some d' ∧ d'.params = d.params ∧
        ll.fns.find? (·.name == fn) = some llfn ∧
        ∀ (k : Nat) mem globals, HeapMemS φ h mem → HInv h → mem.nextAlloc + allocBudget d'.body < 2 ^ 63 →
          ∃ entry σ lv mem' v ty h' φ', llfn.blocks = [entry] ∧
            bindArgs { mem := mem, globals := globals } llfn.params args = some σ ∧
            (∀ j, execBlockBy (RC oracle ll k) llfn (j + 1) σ entry = .returned (some lv) mem') ∧
            Q v h' ∧ VRel φ' ty v lv ∧ HeapMemS φ' h' mem' ∧ llvmTypeOfLNIR ty = llvmTypeOfLNIR d'.retTy := by
  simp only [pipeLowerFnObjOK, Bool.and_eq_true] at hC
  obtain ⟨⟨⟨⟨⟨hSf, hT⟩, hA⟩, hcl⟩, hL⟩, hB⟩ := hC
  cases hl : lowerModuleChecked (subOf (optimizeModule m).1 (closeOver fn (optimizeModule m).1)) with
  | none => simp [hl] at hL
  | some ll =>
    simp only [hl] at hL
    refine ⟨ll, rfl, ?_⟩
    intro d roots env h Q vals args φ hd hAd hQ hb hTy hV hO
    obtain ⟨d', hd', hps, hR⟩ := optimizeModule_modRefinesOn_own S hX hN hE hD hA fn d hd (by simpa using hSf)
    have hO' := hR roots env h Q hAd hQ hO
    have hname : d'.name = fn := by simpa using List.find?_some hd'
    subst hname
    have hr : rcode ((closeOver d'.name (optimizeModule m).1).contains ·) d'.body = true := by
      have := List.all_eq_true.mp hcl d'.name (by simpa using hT)
      rw [hd'] at this; exact this
    have hO2 := omni_restrict hcl hO' hr
    have hds : (subOf (optimizeModule m).1 (closeOver d'.name (optimizeModule m).1)).decls.find?
        (·.name == d'.name) = some d' := by
      rw [find_sub hT]; exact hd'
    obtain ⟨llfn, e, hll, hlow⟩ := fn_of_declC hl (List.mem_of_find?_eq_some hds)
    rw [hd'] at hB
    refine ⟨d', llfn, hd', hps, hll, fun k mem globals H hI hRm => ?_⟩
    exact obj_decl_sim hS (noShimFns_of hL) k (fun _ => false) ⟨CallSimO.none _ _ _, CallSimO.none _ _ _⟩
      (fun _ _ _ _ _ _ h => by cases h) φ mem globals hB hlow (hps ▸ hTy) hV H hI hRm (hps ▸ hb) hO2

end LeanNative.Proofs.Lowering.ObjRel
