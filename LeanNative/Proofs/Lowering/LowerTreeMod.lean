import LeanNative.Proofs.Lowering.LowerTreeFn
import LeanNative.Proofs.Lowering.LowerReject

/-!
# Track B: the module-level simulation for tree-shaped modules

`tModule` is `lfModule` with every body in `tCode`. `lower_sim_tree` lifts `tree_execFn` through
`lowerModuleFrag`: `assembleModule` lowers every declaration, and since declaration names are
distinct, `find?` by name returns exactly that declaration's function. Its only checked condition
is `LabelsNodup` on the emitted functions.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR LeanNative.Proofs.Passes.ModRefines

/-- Tree-shaped scalar modules. -/
def tModule (m : Module) : Bool := lfModule m && m.decls.all (fun d => tCode (fun _ => false) (fun _ => true) d.body)

/-- Tree-shaped scalar modules whose bodies may also make internal calls. -/
def tcModule (m : Module) : Bool := lfModule m && m.decls.all (fun d => tCode (fun _ => true) (fun _ => true) d.body)

theorem loop_mem (lower : Decl → Option (LLVMFn × List String))
    (G : LLVMFn × List String → List LLVMFn × List String → Option (List String)) :
    ∀ (ds : List Decl) (init res : List LLVMFn × List String),
      forIn (m := Option) ds init (fun d s => do
        let x ← lower d
        let s1 ← G x s
        pure (ForInStep.yield (s.1 ++ [x.1], s1))) = some res →
      (∀ fn ∈ init.1, fn ∈ res.1) ∧
      (∀ fn ∈ res.1, fn ∈ init.1 ∨ ∃ d ∈ ds, ∃ e, lower d = some (fn, e)) ∧
      ∀ d ∈ ds, ∃ x, lower d = some x ∧ x.1 ∈ res.1
  | [], init, res, h => by
    simp at h; subst h; exact ⟨fun _ hf => hf, fun fn hf => Or.inl hf, by simp⟩
  | d :: ds, init, res, h => by
    simp only [List.forIn_cons] at h
    cases hl : lower d with
    | none => simp [hl] at h
    | some x =>
      cases hg : G x init with
      | none => simp [hl, hg] at h
      | some s1 =>
        simp [hl, hg] at h
        obtain ⟨h0, h1, h2⟩ := loop_mem lower G ds _ res h
        refine ⟨fun fn hf => h0 fn (by simp [hf]), fun fn hf => ?_, fun d' hd' => ?_⟩
        · rcases h1 fn hf with h3 | ⟨d'', hd'', e, he⟩
          · simp at h3
            rcases h3 with h3 | rfl
            · exact Or.inl h3
            · exact Or.inr ⟨d, by simp, x.2, by simp [hl]⟩
          · exact Or.inr ⟨d'', by simp [hd''], e, he⟩
        · rcases List.mem_cons.1 hd' with rfl | hd''
          · exact ⟨x, hl, h0 _ (by simp)⟩
          · exact h2 d' hd''

theorem lowerDeclToFn_name {L E d fuel fn e} (h : lowerDeclToFn L d fuel E = some (fn, e)) :
    fn.name = d.name := by
  simp only [lowerDeclToFn, List.forIn_pure_yield_eq_foldl] at h
  split at h
  · simp at h
  · simp only [bind, Option.bind, pure] at h
    split at h
    · simp at h
    · dsimp only at h
      split at h
      · simp at h
      · dsimp only at h
        split at h
        · simp at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]

theorem eq_of_name : ∀ (ds : List Decl), hasNoDupStr (ds.map (·.name)) = true →
    ∀ d ∈ ds, ∀ d' ∈ ds, d.name = d'.name → d = d'
  | [], _, d, hd, _, _, _ => by simp at hd
  | x :: t, h, d, hd, d', hd', he => by
    simp only [List.map_cons, hasNoDupStr, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hx : ∀ y ∈ t, y.name ≠ x.name := fun y hy e => by
      have : (t.map (·.name)).contains x.name = true := by
        simp only [List.contains_iff_mem, List.mem_map]; exact ⟨y, hy, e⟩
      rw [h.1] at this; cases this
    rcases List.mem_cons.1 hd with h1 | hd <;> rcases List.mem_cons.1 hd' with h2 | hd'
    · exact h1.trans h2.symm
    · rw [h1] at he; exact absurd he.symm (hx _ hd')
    · rw [h2] at he; exact absurd he (hx _ hd)
    · exact eq_of_name t h.2 d hd d' hd' he

/-- The signature table `assembleModule` passes to `lowerDeclToFn`. -/
def sigsOf (m : Module) : List (String × List LNIRType × LNIRType) :=
  m.decls.map fun d => (d.name, d.params.map (·.ty), d.retTy)

theorem assemble_inv {m ll} (h : assembleModule m = some ll) :
    ll.globals = [] ∧ hasNoDupStr (m.decls.map (·.name)) = true ∧
    (∀ fn ∈ ll.fns, ∃ d ∈ m.decls, ∃ e, lowerDeclToFn (sigsOf m) d 4096 m.externSigs = some (fn, e)) ∧
    ∀ d ∈ m.decls, ∃ x, lowerDeclToFn (sigsOf m) d 4096 m.externSigs = some x ∧ x.1 ∈ ll.fns := by
  simp only [assembleModule] at h
  split at h
  · simp at h
  · rename_i hnd
    simp only [bind, Option.bind] at h
    split at h
    · simp at h
    · rename_i res hres
      dsimp only at h
      split at h
      · simp at h
      · simp only [Option.some.injEq] at h
        subst h
        obtain ⟨-, h1, h2⟩ := loop_mem _ _ m.decls _ res hres
        refine ⟨rfl, by simpa using hnd, fun fn hf => ?_, h2⟩
        rcases h1 fn hf with h3 | h3
        · simp at h3
        · exact h3

theorem verify_eq {a b : LLVMModule} (h : verifyModuleRoundtrip a = some b) : b = a := by
  simp only [verifyModuleRoundtrip] at h
  split at h
  · split at h
    · simp at h; exact h.symm
    · simp at h
  · simp at h

/-- The module-level simulation, parametric in the call hypothesis. Every declaration of a module
    in `tCode cl`
    lowered by `lowerModuleFrag` runs, on `ValLL`-related normalized arguments, to a value
    related to every `LNIR0` result. The only checked condition is that each emitted function's
    block labels are distinct. -/
theorem lower_sim_gen (ext : ExtOracle) (cl : String → Bool) (tp : LNIRType → Bool) (B : Nat)
    (hB : 4096 ≤ B) {m ll}
    (hfrag : (lfModule m && m.decls.all (fun d => tCode cl tp d.body)) = true)
    (hl : lowerModuleFrag m = some ll) (hnd : ∀ fn ∈ ll.fns, LabelsNodup fn)
    (hpt : ∀ d ∈ m.decls, ∀ p ∈ d.params, tp p.ty = true)
    (HC : ∀ k, B ≤ k → CallSim (runCallWith ll (k + 1)) (progOf ext m) tp cl (sigsOf m) ∧
      CallSim (runCallWith ll (k + 1)) (progOf ext m) tp cl m.externSigs) :
    ∀ d fn vals args env h Q, m.decls.find? (·.name == d.name) = some d →
      ll.fns.find? (·.name == d.name) = some fn → ArgsLL d.params vals args → ArgsNorm vals →
      bindParamList d.params vals [] = some env → OmniEval (progOf ext m) env [] h d.body Q →
      ∀ k, B ≤ k → ∃ lv v ty, execFn ll fn args (k + 1) = .returned (some lv) ∧ Q v h ∧
        ValLL ty v lv ∧ llvmTypeOfLNIR ty = llvmTypeOfLNIR d.retTy := by
  intro d fn vals args env h Q hd hfn hA hN hb hO k hk
  simp only [Bool.and_eq_true, List.all_eq_true] at hfrag
  rw [lowerModuleFrag_accepts hfrag.1] at hl
  simp only [lowerModuleChecked, Option.bind] at hl
  cases ha : assembleModule m with
  | none => simp [ha] at hl
  | some l0 =>
    simp only [ha] at hl
    have e := verify_eq hl
    rw [e] at hnd hfn HC ⊢
    obtain ⟨hgl, hnds, hsrc, -⟩ := assemble_inv ha
    have hdm : d ∈ m.decls := List.mem_of_find?_eq_some hd
    have hfm : fn ∈ l0.fns := List.mem_of_find?_eq_some hfn
    have hname : fn.name = d.name := by simpa using List.find?_some hfn
    obtain ⟨d', hd', e', hle⟩ := hsrc fn hfm
    have : d' = d := eq_of_name _ hnds d' hd' d hdm (by rw [← lowerDeclToFn_name hle, hname])
    subst this
    have hg : initGlobals l0 = some ({}, []) := by simp [initGlobals, initGlobalsAux, hgl]
    exact tree_execFn l0 {} [] k (Nat.le_trans hB hk) hg (HC k hk) (hfrag.2 d' hdm) (hpt d' hdm) hle (hnd fn hfm) hA hN hb hO

/-- **The module-level simulation for tree-shaped modules.** Every declaration of a `tModule`
    lowered by `lowerModuleFrag` runs, on `ValLL`-related normalized arguments, to a value
    related to every `LNIR0` result. The only checked condition is that each emitted function's
    block labels are distinct. -/
theorem lower_sim_tree (ext : ExtOracle) {m ll} (hfrag : tModule m = true)
    (hl : lowerModuleFrag m = some ll) (hnd : ∀ fn ∈ ll.fns, LabelsNodup fn) :
    ∀ d fn vals args env h Q, m.decls.find? (·.name == d.name) = some d →
      ll.fns.find? (·.name == d.name) = some fn → ArgsLL d.params vals args → ArgsNorm vals →
      bindParamList d.params vals [] = some env → OmniEval (progOf ext m) env [] h d.body Q →
      ∀ k, 4096 ≤ k → ∃ lv v ty, execFn ll fn args (k + 1) = .returned (some lv) ∧ Q v h ∧
        ValLL ty v lv ∧ llvmTypeOfLNIR ty = llvmTypeOfLNIR d.retTy :=
  lower_sim_gen ext (fun _ => false) (fun _ => true) 4096 (Nat.le_refl _) hfrag hl hnd (fun _ _ _ _ => rfl)
    (fun _ _ => ⟨CallSim.none _ _ _ _, CallSim.none _ _ _ _⟩)

/-- **Intermediate (not the final internal-call theorem).** The module-level simulation for
    `tcModule`, which admits internal calls, still under the call hypothesis `HC` for the lowered
    module's call runner. Discharging `HC` by induction on call depth is pending; until then this
    is a parametric statement only. -/
theorem lower_sim_call_param (ext : ExtOracle) {m ll} (hfrag : tcModule m = true)
    (hl : lowerModuleFrag m = some ll) (hnd : ∀ fn ∈ ll.fns, LabelsNodup fn)
    (HC : ∀ k, 4096 ≤ k → CallSim (runCallWith ll (k + 1)) (progOf ext m) (fun _ => true) (fun _ => true) (sigsOf m) ∧
      CallSim (runCallWith ll (k + 1)) (progOf ext m) (fun _ => true) (fun _ => true) m.externSigs) :
    ∀ d fn vals args env h Q, m.decls.find? (·.name == d.name) = some d →
      ll.fns.find? (·.name == d.name) = some fn → ArgsLL d.params vals args → ArgsNorm vals →
      bindParamList d.params vals [] = some env → OmniEval (progOf ext m) env [] h d.body Q →
      ∀ k, 4096 ≤ k → ∃ lv v ty, execFn ll fn args (k + 1) = .returned (some lv) ∧ Q v h ∧
        ValLL ty v lv ∧ llvmTypeOfLNIR ty = llvmTypeOfLNIR d.retTy :=
  lower_sim_gen ext (fun _ => true) (fun _ => true) 4096 (Nat.le_refl _) hfrag hl hnd (fun _ _ _ _ => rfl) HC

/-- **Composition with the optimizer.** The hypothesis `hMR` is the body of Track A's
    `ModRefinesOn P ext Adm m m'`, so `optimizeModule_modRefinesOn_own S hX hN hE hD hC` can be
    passed directly as `hMR` with `m' = (optimizeModule m).1`. The optimized module must lie in
    the lowering fragment; that is the checked condition `tModule m'`. Each `LNIR0` result of a
    reference declaration `fn ∈ P` is then matched by the lowered optimized function. -/
theorem lower_after_refines {ext : ExtOracle} {P : String → Prop} {Adm : DeclAdmitted} {m m' ll}
    (hMR : ∀ fn d, m.decls.find? (·.name == fn) = some d → P fn →
      ∃ d', m'.decls.find? (·.name == fn) = some d' ∧ d'.params = d.params ∧
        RefinesOn (progOf ext m) (progOf ext m') (Adm fn d.params) d.body d'.body)
    (hfrag : tModule m' = true) (hl : lowerModuleFrag m' = some ll) (hnd : ∀ fn ∈ ll.fns, LabelsNodup fn) :
    ∀ fn d roots env h Q vals args llfn, m.decls.find? (·.name == fn) = some d → P fn →
      Adm fn d.params roots env h → ObsClosed roots Q → bindParamList d.params vals [] = some env →
      ArgsLL d.params vals args → ArgsNorm vals → ll.fns.find? (·.name == fn) = some llfn →
      OmniEval (progOf ext m) env [] h d.body Q →
      ∀ k, 4096 ≤ k → ∃ d' lv v ty, m'.decls.find? (·.name == fn) = some d' ∧
        execFn ll llfn args (k + 1) = .returned (some lv) ∧ Q v h ∧ ValLL ty v lv ∧
        llvmTypeOfLNIR ty = llvmTypeOfLNIR d'.retTy := by
  intro fn d roots env h Q vals args llfn hd hP hA hQ hb hAL hN hll hO k hk
  obtain ⟨d', hd', hps, hR⟩ := hMR fn d hd hP
  have hO' := hR roots env h Q hA hQ hO
  have hname : d'.name = fn := by simpa using List.find?_some hd'
  subst hname
  obtain ⟨lv, v, ty, h1, h2, h3, h4⟩ := lower_sim_tree ext hfrag hl hnd d' llfn vals args env h Q hd' hll
    (hps ▸ hAL) hN (hps ▸ hb) hO' k hk
  exact ⟨d', lv, v, ty, hd', h1, h2, h3, h4⟩

/-! ## Non-vacuity: a tree module with a guard and a binary op -/

instance (fn : LLVMFn) : Decidable (LabelsNodup fn) := inferInstanceAs (Decidable (List.Nodup _))

/-- `f (x : i64) : i64 := guard (x ≠ 0) (y := x + x; ret y) (ret x)`. -/
def twF : Decl where
  name := "f"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body := .guard (.nonZero .i64 0) (.letOp 1 (.scalar .i64) (.add .i64) [0, 0] (.ret 1)) (.ret 0)

def twModule : Module := { moduleName := "tree-witness", decls := [witG, twF] }

def twLL : LLVMModule := (lowerModuleFrag twModule).getD default

theorem tw_tModule : tModule twModule = true := by decide

set_option maxRecDepth 32768 in
theorem tw_lowers : lowerModuleFrag twModule = some twLL := by
  rw [lowerModuleFrag_accepts (by decide)]; rfl

set_option maxRecDepth 32768 in
theorem tw_labels : ∀ fn ∈ twLL.fns, LabelsNodup fn := by decide

/-- `lower_sim_tree` applies to `twModule`: its hypotheses are satisfiable. -/
theorem tw_sim (ext : ExtOracle) :
    ∀ d fn vals args env h Q, twModule.decls.find? (·.name == d.name) = some d →
      twLL.fns.find? (·.name == d.name) = some fn → ArgsLL d.params vals args → ArgsNorm vals →
      bindParamList d.params vals [] = some env → OmniEval (progOf ext twModule) env [] h d.body Q →
      ∀ k, 4096 ≤ k → ∃ lv v ty, execFn twLL fn args (k + 1) = .returned (some lv) ∧ Q v h ∧
        ValLL ty v lv ∧ llvmTypeOfLNIR ty = llvmTypeOfLNIR d.retTy :=
  lower_sim_tree ext tw_tModule tw_lowers tw_labels

set_option maxRecDepth 32768 in
theorem tw_exec : execFn twLL ((twLL.fns.drop 1).headD default) [.bits .i64 5] 16 =
    .returned (some (.bits .i64 10)) := by rfl
