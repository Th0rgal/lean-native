import LeanNative.Proofs.Lowering.LowerCallWit
import LeanNative.Proofs.Passes.InlComp

/-!
# Track D, step 1: optimizer + lowering, end to end (`PipeLower`)

This file composes Track A and Track B for the real pipeline `lowerModuleFrag (optimizeModule m).1`:

* Track A: `optimizeModule_modRefinesOn_own` (#145). For every declaration in `S`,
  `ModRefinesOn (· ∈ S) ext pipeOwnAdm m (optimizeModule m).1` holds under the checked condition `pipeOwnOK`.
* Track B: `lower_sim_call_closed` (#162). Every `OmniEval` run of a declaration of a module that
  passes `callModOK` is matched by the lowered LLVM function.

Every condition on a module is one Boolean, `pipeLowerOK extSig m S`. That Boolean evaluates the
optimizer and the lowering, so `callModOK (optimizeModule m).1` and the success of
`lowerModuleFrag (optimizeModule m).1` are both checked, not assumed.

What is transferred: `RefinesOn` keeps the observation predicate `Q` itself, provided `Q` is
`ObsClosed roots` and the configuration satisfies `pipeOwnAdm`. So the LLVM result is related by
`ValLL` to an `LNIR0` value `v` that satisfies the same `Q` as the source run, at the same entry heap `h`.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Transform LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.Own LeanNative.Proofs.Passes.InlOwn
open LeanNative.Proofs.Passes.ValNorm LeanNative.Proofs.Passes.HeapRename

/-- **The checked fragment of the composed pipeline**: Track A's `pipeOwnOK` on the source module,
    and Track B's `callModOK` plus successful lowering on the *optimized* module. -/
def pipeLowerOK (extSig : Sig) (m : Module) (S : List String) : Bool :=
  pipeOwnOK extSig m S && callModOK (optimizeModule m).1 && (lowerModuleFrag (optimizeModule m).1).isSome

/-- **End-to-end: source `LNIR0` → `optimizeModule` → `lowerModuleFrag` → LLVM.**
    If `fn ∈ S` runs under `OmniEval` in the *source* module with postcondition `Q`, then the
    lowered *optimized* function returns a value `lv` related by `ValLL` to some `v` with `Q v h`.
    The hypotheses are the oracle assumptions of #145 (`hX hN hE hD`), the checked Boolean, and
    the run's own preconditions: admission, `ObsClosed`, parameter binding and argument relations. -/
theorem pipeline_lower_sim {ext : ExtOracle} {extSig : Sig} {m : Module} (S : List String)
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hE : ExtOwnSig extSig ext) (hD : ∀ m, ExternDet (progOf ext m))
    (hC : pipeLowerOK extSig m S = true) :
    ∃ ll, lowerModuleFrag (optimizeModule m).1 = some ll ∧
    ∀ fn d roots env h Q vals args, m.decls.find? (·.name == fn) = some d → fn ∈ S →
      pipeOwnAdm fn d.params roots env h → ObsClosed roots Q →
      bindParamList d.params vals [] = some env → ArgsLL d.params vals args → ArgsNorm vals →
      OmniEval (progOf ext m) env [] h d.body Q →
      ∃ d' llfn, (optimizeModule m).1.decls.find? (·.name == fn) = some d' ∧ d'.params = d.params ∧
        ll.fns.find? (·.name == fn) = some llfn ∧
        ∀ k, 4097 * (topo (optimizeModule m).1).length + 4096 ≤ k → ∃ lv v ty,
          execFn ll llfn args (k + 1) = .returned (some lv) ∧ Q v h ∧ ValLL ty v lv ∧
          llvmTypeOfLNIR ty = llvmTypeOfLNIR d'.retTy := by
  simp only [pipeLowerOK, Bool.and_eq_true] at hC
  obtain ⟨⟨hA, hM⟩, hL⟩ := hC
  obtain ⟨ll, hl⟩ := Option.isSome_iff_exists.mp hL
  refine ⟨ll, hl, ?_⟩
  intro fn d roots env h Q vals args hd hS hAd hQ hb hAL hAN hO
  obtain ⟨d', hd', hps, hR⟩ := optimizeModule_modRefinesOn_own S hX hN hE hD hA fn d hd hS
  have hO' := hR roots env h Q hAd hQ hO
  have hname : d'.name = fn := by simpa using List.find?_some hd'
  subst hname
  have hlf : lfModule (optimizeModule m).1 = true := by
    have hc := hM
    simp only [callModOK, Bool.and_eq_true] at hc
    exact hc.1.1
  obtain ⟨llfn, -, hll, -⟩ := fn_of_decl hl hlf (List.mem_of_find?_eq_some hd')
  refine ⟨d', llfn, hd', hps, hll, fun k hk => ?_⟩
  exact lower_sim_call_closed ext hM hl d' llfn vals args env h Q hd' hll (hps ▸ hAL) hAN (hps ▸ hb) hO' k hk

/-! ## Non-vacuity: optimization changes the code, and the result still lowers -/

set_option maxRecDepth 65536 in
/-- `callWitModule` (`g a b := a + b`, `f x := y := g x x; ret y`) passes the full check. -/
theorem callWit_pipeLowerOK : pipeLowerOK (fun _ _ => ([], false)) callWitModule ["g", "f"] = true := by
  unfold pipeLowerOK; rw [← optimizeModuleCore_eq]; decide

/-- The optimizer really rewrites `f`: `g` is inlined, so the call becomes copies and an add. -/
theorem callWit_optimized_body : (optimizeModule callWitModule).1.decls.map (·.body) =
    [.letOp 2 (.scalar .i64) (.add .i64) [0, 1] (.ret 2),
     .letOp 3 (.scalar .i64) .copy [0] (.letOp 4 (.scalar .i64) .copy [0]
       (.letOp 5 (.scalar .i64) (.add .i64) [3, 4] (.letOp 1 (.scalar .i64) .copy [5] (.ret 1))))] := by
  rw [← optimizeModuleCore_eq]; rfl

theorem callWit_changed : (optimizeModule callWitModule).1.decls.map (·.body) ≠ callWitModule.decls.map (·.body) := by
  rw [callWit_optimized_body]; simp [callWitModule, callWitF, witG]

/-- **Non-vacuity of `pipeline_lower_sim`**: it applies to `callWitModule` (with the extern-free
    oracle), whose optimized form differs from the source and still lowers. -/
theorem callWit_pipeline_lower_sim :
    ∃ ll, lowerModuleFrag (optimizeModule callWitModule).1 = some ll ∧
    ∀ fn d roots env h Q vals args, callWitModule.decls.find? (·.name == fn) = some d → fn ∈ ["g", "f"] →
      pipeOwnAdm fn d.params roots env h → ObsClosed roots Q →
      bindParamList d.params vals [] = some env → ArgsLL d.params vals args → ArgsNorm vals →
      OmniEval (progOf (fun _ _ _ _ => False) callWitModule) env [] h d.body Q →
      ∃ d' llfn, (optimizeModule callWitModule).1.decls.find? (·.name == fn) = some d' ∧
        d'.params = d.params ∧ ll.fns.find? (·.name == fn) = some llfn ∧
        ∀ k, 4097 * (topo (optimizeModule callWitModule).1).length + 4096 ≤ k → ∃ lv v ty,
          execFn ll llfn args (k + 1) = .returned (some lv) ∧ Q v h ∧ ValLL ty v lv ∧
          llvmTypeOfLNIR ty = llvmTypeOfLNIR d'.retTy :=
  pipeline_lower_sim (ext := fun _ _ _ _ => False) ["g", "f"] LeanNative.Proofs.Passes.UnboxSim.extRename_false
    LeanNative.Proofs.Passes.WordPeepholePass.extNorm_false (fun _ _ _ _ _ hF _ => hF.elim) (fun _ _ _ _ _ _ hF _ => hF.elim)
    callWit_pipeLowerOK

/-! ## Non-vacuity of the run-level hypotheses: `f 3` through the whole chain -/

/-- The entry configuration `x = 3`, empty heap, no roots, is admitted by `pipeOwnAdm`. -/
theorem callWit_adm : pipeOwnAdm "f" callWitF.params [] (VarEnv.bind [] 0 (.word .i64 3#64)) {} := by
  refine ⟨⟨⟨⟨fun c hc => by simp at hc, by simp [KeysNodup], fun a ha => by simp [Heap.isLive, Heap.lookup?] at ha,
    fun a o ho => by simp [Heap.lookup?] at ho⟩, fun x a hx => ?_, by simp, [],
    ⟨fun c hc => by simp at hc, by simp [KeysNodup], fun a => by simp [ownedVals, callWitF, pc, refs, refsL, rcOf, Heap.lookup?]⟩,
    by simp, ?_, ?_, ?_⟩, fun c o ho => by simp [Heap.lookup?] at ho, ?_, ?_⟩, ?_⟩
  all_goals (try simp [VarEnv.bind, VarEnv.lookup?, callWitF, LeanNative.Proofs.Passes.UnboxSim.unboxAdm, HeapWF, KeysNodup, Heap.lookup?, Heap.isLive, EnvNorm, HeapNorm, ValNorm, CellsPos] at *)
  · exact fun x h e => h e.symm
  · simp [LeanNative.Proofs.Passes.ValNorm.ValNorm, ScalarTy.clamp]; decide

theorem callWit_omni :
    OmniEval (progOf (fun _ _ _ _ => False) callWitModule) (VarEnv.bind [] 0 (.word .i64 3#64)) [] {} callWitF.body
      (fun v _ => v = .word .i64 6#64) := by
  refine OmniEval.callInternal (d := witG) (argVals := [.word .i64 3#64, .word .i64 3#64])
    (Qmid := fun v _ => v = .word .i64 6#64) rfl rfl rfl ?_ ?_
  · exact OmniEval.letOp (argVals := [.word .i64 3#64, .word .i64 3#64]) rfl rfl
      (OmniEval.ret (v := .word .i64 6#64) rfl rfl rfl)
  · intro v hm hv; subst hv
    exact OmniEval.ret (v := .word .i64 6#64) rfl rfl rfl

/-- **The chain fires on a concrete run.** The source run of `f 3` (which calls `g 3 3`) yields 6.
    The lowered, *optimized* `f` (where `g` is inlined) returns `i64 6` at every fuel above the bound. -/
theorem callWit_end_to_end :
    ∃ ll llfn, lowerModuleFrag (optimizeModule callWitModule).1 = some ll ∧
      ll.fns.find? (·.name == "f") = some llfn ∧
      ∀ k, 4097 * (topo (optimizeModule callWitModule).1).length + 4096 ≤ k →
        execFn ll llfn [.bits .i64 3] (k + 1) = .returned (some (.bits .i64 6)) := by
  obtain ⟨ll, hl, H⟩ := callWit_pipeline_lower_sim
  obtain ⟨d', llfn, -, -, hll, hk⟩ := H "f" callWitF [] _ {} _ [.word .i64 3#64] [.bits .i64 3] rfl
    (by simp) callWit_adm (LeanNative.Proofs.Passes.AiPccJoinProofs.obsClosed_word 6#64) rfl
    ⟨⟨rfl, rfl⟩, trivial⟩ (fun v hv => by simp at hv; subst hv; show ScalarTy.clamp _ _ = _; decide) callWit_omni
  refine ⟨ll, llfn, hl, hll, fun k hk' => ?_⟩
  obtain ⟨lv, v, ty, hx, hq, hv, -⟩ := hk k hk'
  subst hq
  cases ty with
  | scalar s => obtain ⟨rfl, rfl⟩ := hv; exact hx
  | _ => simp [ValLL] at hv

end LeanNative.Proofs.Lowering.LowerSim
