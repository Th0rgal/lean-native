import LeanNative.Proofs.Lowering.LowerJPDag
import LeanNative.Proofs.Lowering.PipeLowerDecl

/-!
# Track D, step 3: Per-Declaration Pipeline Theorem with Join Points & Default `cases` (`PipeLowerJP`)

Upgrades `PipeLowerDecl` (`omni_restrict`, `pipeLowerDeclOK`, `pipeLowerFnOK`) from `jp`-free,
default-free `tCode` to `jCode` (`callModJOK`):

* `omni_restrictJ`: lifts `omni_restrict` across `.jp` and `.jmp` via `rcodeJ` and `rjpsB`.
* `pipeline_lower_sim_declJ` & `pipeline_lower_sim_fnJ`: end-to-end `OmniEval` on raw `LNIR0`
  through `optimizeModule` (`InlineCases` + `UnboxScalarTuple` + `PerceusReuse` + `WordPeephole`),
  callee-cone restriction `subOf`, and `lowerModuleFrag` to `LLVMAst.execFn`.
* Two-sided witness `jpInlWitModule`: `InlineCases` inlines a branching callee by introducing a
  scoped `.jp`/`.jmp` join point, so `pipeLowerFnOK = false` while `pipeLowerFnJOK = true`.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Transform LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.Own LeanNative.Proofs.Passes.InlOwn
open LeanNative.Proofs.Passes.ValNorm LeanNative.Proofs.Passes.HeapRename

/-! ## 1. Callee-closure restriction with `.jp` / `.jmp` (`rcodeJ`, `rjpsB`, `omni_restrictJ`) -/

mutual
/-- Code (including `.jp`/`.jmp`) whose every callee satisfies `P`. -/
def rcodeJ (P : String → Bool) : Code → Bool
  | .ret _ => true
  | .unreachable => true
  | .letLit _ _ _ k => rcodeJ P k
  | .letOp _ _ _ _ k => rcodeJ P k
  | .alloc _ _ _ _ k => rcodeJ P k
  | .reuse _ _ _ _ _ k => rcodeJ P k
  | .rcInc _ _ k => rcodeJ P k
  | .rcDec _ _ k => rcodeJ P k
  | .call _ _ f _ k => P f && rcodeJ P k
  | .cases _ alts none => raltsJ P alts
  | .cases _ alts (some c) => raltsJ P alts && rcodeJ P c
  | .guard _ f r => rcodeJ P f && rcodeJ P r
  | .jp _ _ b k => rcodeJ P b && rcodeJ P k
  | .jmp _ _ => true

def raltsJ (P : String → Bool) : List (Alt Code) → Bool
  | [] => true
  | .ctorAlt _ _ _ b :: r => rcodeJ P b && raltsJ P r
  | .litAlt _ b :: r => rcodeJ P b && raltsJ P r
end

mutual
/-- Join-point closure entry whose body and captured join points satisfy `rcodeJ P`. -/
def rjpEntry (P : String → Bool) : JPEntry → Bool
  | .mk _ _ _ capJps body => rcodeJ P body && rjpsB P capJps

def rjpsB (P : String → Bool) : List JPEntry → Bool
  | [] => true
  | e :: es => rjpEntry P e && rjpsB P es
end

theorem rjpsB_filter {P : String → Bool} (q : JPEntry → Bool) :
    ∀ jps, rjpsB P jps = true → rjpsB P (jps.filter q) = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [rjpsB, Bool.and_eq_true] at h
    cases hq : q e
    · simp [List.filter, hq, rjpsB_filter q es h.2]
    · simp [List.filter, hq, rjpsB, h.1, rjpsB_filter q es h.2]

theorem rjpsB_of_find {P : String → Bool} {p : JPEntry → Bool} {e : JPEntry} :
    ∀ jps, rjpsB P jps = true → jps.find? p = some e → rjpEntry P e = true
  | [], _, hf => by simp at hf
  | x :: xs, h, hf => by
    simp only [rjpsB, Bool.and_eq_true] at h
    rw [List.find?_cons] at hf
    cases hp : p x
    · rw [hp] at hf
      exact rjpsB_of_find xs h.2 hf
    · rw [hp] at hf
      cases hf
      exact h.1

/-- Every declaration named in `T` has an `rcodeJ (T.contains ·)` body. -/
def closedBJ (T : List String) (m : Module) : Bool :=
  T.all fun n => match m.decls.find? (·.name == n) with
    | some d => rcodeJ (T.contains ·) d.body
    | none => true

theorem raltsJ_branch {P : String → Bool} {s : Val} {h : Heap} {env env' : VarEnv}
    {d : Option Code} {b : Code} (hd : ∀ c, d = some c → rcodeJ P c = true) :
    ∀ alts, raltsJ P alts = true → matchCases s h env alts d = some (env', b) → rcodeJ P b = true
  | [], _, hm => by
    simp only [matchCases] at hm
    cases d with
    | none => cases hm
    | some c => simp at hm; obtain ⟨-, rfl⟩ := hm; exact hd _ rfl
  | .litAlt _ body :: rest, hr, hm => by
    simp only [raltsJ, Bool.and_eq_true] at hr
    simp only [matchCases] at hm
    split at hm
    · simp at hm; obtain ⟨-, rfl⟩ := hm; exact hr.1
    · exact raltsJ_branch hd rest hr.2 hm
  | .ctorAlt _ _ _ body :: rest, hr, hm => by
    simp only [raltsJ, Bool.and_eq_true] at hr
    simp only [matchCases] at hm
    split at hm
    · split at hm
      · simp at hm; obtain ⟨-, rfl⟩ := hm; exact hr.1
      · exact raltsJ_branch hd rest hr.2 hm
    · split at hm
      · cases hm
      · split at hm
        · split at hm
          · simp at hm; obtain ⟨-, rfl⟩ := hm; exact hr.1
          · split at hm
            · simp at hm; obtain ⟨-, rfl⟩ := hm; exact hr.1
            · cases hm
        · exact raltsJ_branch hd rest hr.2 hm
    · cases hm

/-- **Restriction lemma with join points.** A run on `m` of `rcodeJ (T.contains ·)` code under an
    `rjpsB (T.contains ·)` join-point environment is a run on `subOf m T` whenever `closedBJ T m`. -/
theorem omni_restrictJ {ext : ExtOracle} {m : Module} {T : List String} (hc : closedBJ T m = true)
    {env jps h c Q} (hO : OmniEval (progOf ext m) env jps h c Q)
    (hr : rcodeJ (T.contains ·) c = true) (hj : rjpsB (T.contains ·) jps = true) :
    OmniEval (progOf ext (subOf m T)) env jps h c Q := by
  induction hO with
  | ret h1 h2 h3 => exact .ret h1 h2 h3
  | letLit _ ih => exact .letLit (ih (by simpa [rcodeJ] using hr) hj)
  | letOp h1 h2 _ ih => exact .letOp h1 h2 (ih (by simpa [rcodeJ] using hr) hj)
  | alloc h1 h2 h3 _ ih => exact .alloc h1 h2 h3 (ih (by simpa [rcodeJ] using hr) hj)
  | reuse h1 h2 h3 h4 _ ih => exact .reuse h1 h2 h3 h4 (ih (by simpa [rcodeJ] using hr) hj)
  | rcInc h1 h2 _ ih => exact .rcInc h1 h2 (ih (by simpa [rcodeJ] using hr) hj)
  | rcDec h1 h2 _ ih => exact .rcDec h1 h2 (ih (by simpa [rcodeJ] using hr) hj)
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid h1 h2 h3 _ _ ih1 ih2 =>
    simp only [rcodeJ, Bool.and_eq_true] at hr
    have hf : (progOf ext m).decls.find? (·.name == fn) = some d := h2
    have hb : rcodeJ (T.contains ·) d.body = true := by
      have := List.all_eq_true.mp hc fn (by simpa using hr.1)
      simp only [progOf] at hf
      rw [hf] at this; exact this
    refine .callInternal h1 ?_ h3 (ih1 hb rfl) (fun v hm hq => ih2 v hm hq hr.2 hj)
    show (subOf m T).decls.find? (·.name == fn) = some d
    rw [find_sub hr.1]; exact hf
  | callExtern h1 h2 h3 _ ih =>
    simp only [rcodeJ, Bool.and_eq_true] at hr
    exact .callExtern h1 (find_sub_none h2) h3 (fun v hm hq => ih v hm hq hr.2 hj)
  | @cases env jps h scrut scrutVal alts d env' b Q h1 h2 _ ih =>
    refine .cases h1 h2 (ih ?_ hj)
    cases d with
    | none => exact raltsJ_branch (fun _ h0 => by cases h0) alts (by simpa [rcodeJ] using hr) h2
    | some c =>
      simp only [rcodeJ, Bool.and_eq_true] at hr
      exact raltsJ_branch (fun _ h0 => by cases h0; exact hr.2) alts hr.1 h2
  | jp _ ih =>
    simp only [rcodeJ, Bool.and_eq_true] at hr
    refine .jp (ih hr.2 ?_)
    simp only [rjpsB, rjpEntry, Bool.and_eq_true]
    exact ⟨⟨hr.1, hj⟩, rjpsB_filter _ _ hj⟩
  | jmp h1 h2 h3 _ ih =>
    have he := rjpsB_of_find _ hj h2
    simp only [rjpEntry, Bool.and_eq_true] at he
    refine .jmp h1 h2 h3 (ih he.1 ?_)
    simp only [rjpsB, rjpEntry, Bool.and_eq_true]
    exact ⟨he, rjpsB_filter _ _ he.2⟩
  | guardTrue h1 _ ih =>
    simp only [rcodeJ, Bool.and_eq_true] at hr
    exact .guardTrue h1 (ih hr.1 hj)
  | guardFalse h1 _ ih =>
    simp only [rcodeJ, Bool.and_eq_true] at hr
    exact .guardFalse h1 (ih hr.2 hj)

/-! ## 2. Per-declaration end-to-end pipeline theorem with join points & default `cases` -/

/-- Decidable check for per-declaration pipeline + DAG-JP lowering on cone `T`. -/
def pipeLowerDeclJOK (extSig : Sig) (m : Module) (S T : List String) : Bool :=
  pipeOwnOK extSig m S && closedBJ T (optimizeModule m).1 &&
    callModJOK (subOf (optimizeModule m).1 T) && (lowerModuleFrag (subOf (optimizeModule m).1 T)).isSome

/-- **End-to-end per-declaration pipeline theorem with join points & default `cases` arms.** -/
theorem pipeline_lower_sim_declJ {ext : ExtOracle} {extSig : Sig} {m : Module} (S T : List String)
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hE : ExtOwnSig extSig ext) (hD : ∀ m, ExternDet (progOf ext m))
    (hC : pipeLowerDeclJOK extSig m S T = true) :
    ∃ ll, lowerModuleFrag (subOf (optimizeModule m).1 T) = some ll ∧
    ∀ fn d roots env h Q vals args, m.decls.find? (·.name == fn) = some d → fn ∈ S → fn ∈ T →
      pipeOwnAdm fn d.params roots env h → ObsClosed roots Q →
      bindParamList d.params vals [] = some env → ArgsLL d.params vals args → ArgsNorm vals →
      OmniEval (progOf ext m) env [] h d.body Q →
      ∃ d' llfn, (optimizeModule m).1.decls.find? (·.name == fn) = some d' ∧ d'.params = d.params ∧
        ll.fns.find? (·.name == fn) = some llfn ∧
        ∀ k, 4097 * (topoJ (subOf (optimizeModule m).1 T)).length + 4096 ≤ k →
          ∃ lv v ty, execFn ll llfn args (k + 1) = .returned (some lv) ∧ Q v h ∧ ValLL ty v lv ∧
          llvmTypeOfLNIR ty = llvmTypeOfLNIR d'.retTy := by
  simp only [pipeLowerDeclJOK, Bool.and_eq_true] at hC
  obtain ⟨⟨⟨hA, hcl⟩, hM⟩, hL⟩ := hC
  obtain ⟨ll, hl⟩ := Option.isSome_iff_exists.mp hL
  refine ⟨ll, hl, ?_⟩
  intro fn d roots env h Q vals args hd hS hT hAd hQ hb hAL hAN hO
  obtain ⟨d', hd', hps, hR⟩ := optimizeModule_modRefinesOn_own S hX hN hE hD hA fn d hd hS
  have hO' := hR roots env h Q hAd hQ hO
  have hname : d'.name = fn := by simpa using List.find?_some hd'
  subst hname
  have hTc : T.contains d'.name = true := by simpa using hT
  have hr : rcodeJ (T.contains ·) d'.body = true := by
    have := List.all_eq_true.mp hcl d'.name (by simpa using hT)
    rw [hd'] at this; exact this
  have hO2 := omni_restrictJ hcl hO' hr rfl
  have hds : (subOf (optimizeModule m).1 T).decls.find? (·.name == d'.name) = some d' := by
    rw [find_sub hTc]; exact hd'
  have hlf : lfModule (subOf (optimizeModule m).1 T) = true := by
    have hc := hM
    simp only [callModJOK, Bool.and_eq_true] at hc
    exact hc.1.1
  obtain ⟨llfn, -, hll, -⟩ := fn_of_decl hl hlf (List.mem_of_find?_eq_some hds)
  refine ⟨d', llfn, hd', hps, hll, fun k hk => ?_⟩
  exact lower_sim_callJ_closed ext hM hl d' llfn vals args env h Q hds hll
    (hps ▸ hAL) hAN (hps ▸ hb) hO2 k hk

/-- Decidable check evaluated on the callee closure `closeOver fn (optimizeModule m).1`. -/
def pipeLowerFnJOK (extSig : Sig) (m : Module) (S : List String) (fn : String) : Bool :=
  S.contains fn && (closeOver fn (optimizeModule m).1).contains fn &&
    pipeLowerDeclJOK extSig m S (closeOver fn (optimizeModule m).1)

/-- **End-to-end per-declaration pipeline theorem on `closeOver fn (optimizeModule m).1`.** -/
theorem pipeline_lower_sim_fnJ {ext : ExtOracle} {extSig : Sig} {m : Module}
    (S : List String) (fn : String)
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hE : ExtOwnSig extSig ext) (hD : ∀ m, ExternDet (progOf ext m))
    (hC : pipeLowerFnJOK extSig m S fn = true) :
    ∃ ll, lowerModuleFrag (subOf (optimizeModule m).1 (closeOver fn (optimizeModule m).1)) = some ll ∧
    ∀ d roots env h Q vals args, m.decls.find? (·.name == fn) = some d →
      pipeOwnAdm fn d.params roots env h → ObsClosed roots Q →
      bindParamList d.params vals [] = some env → ArgsLL d.params vals args → ArgsNorm vals →
      OmniEval (progOf ext m) env [] h d.body Q →
      ∃ d' llfn, (optimizeModule m).1.decls.find? (·.name == fn) = some d' ∧ d'.params = d.params ∧
        ll.fns.find? (·.name == fn) = some llfn ∧
        ∀ k, 4097 * (topoJ (subOf (optimizeModule m).1 (closeOver fn (optimizeModule m).1))).length + 4096 ≤ k →
          ∃ lv v ty, execFn ll llfn args (k + 1) = .returned (some lv) ∧ Q v h ∧ ValLL ty v lv ∧
          llvmTypeOfLNIR ty = llvmTypeOfLNIR d'.retTy := by
  simp only [pipeLowerFnJOK, Bool.and_eq_true] at hC
  obtain ⟨⟨hS, hT⟩, hC⟩ := hC
  obtain ⟨ll, hl, H⟩ := pipeline_lower_sim_declJ S _ hX hN hE hD hC
  exact ⟨ll, hl, fun d roots env h Q vals args hd => H fn d roots env h Q vals args hd
    (by simpa using hS) (by simpa using hT)⟩

/-! ## 3. Two-sided non-vacuity witness: `InlineCases` introduces `.jp`/`.jmp` -/

/-- Branching helper `step (x : i64) : i64 := cases x [0 ↦ ret 1] (default ↦ x + 2)`. -/
def jpInlStep : Decl where
  name := "step"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body := .cases 0
    [.litAlt (.word .i64 0) (.letLit 1 (.scalar .i64) (.word .i64 1) (.ret 1))]
    (some (.letLit 2 (.scalar .i64) (.word .i64 2)
      (.letOp 3 (.scalar .i64) (.add .i64) [0, 2] (.ret 3))))

/-- Caller `twice (x : i64) : i64 := y := step x; y + 10` (`InlineCases` emits `.jp`/`.jmp`). -/
def jpInlTwice : Decl where
  name := "twice"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body := .call 1 (.scalar .i64) "step" [0]
    (.letLit 2 (.scalar .i64) (.word .i64 10)
      (.letOp 3 (.scalar .i64) (.add .i64) [1, 2] (.ret 3)))

def jpInlWitModule : Module := { moduleName := "jpinlwit", decls := [jpInlStep, jpInlTwice] }

set_option maxRecDepth 65536 in
/-- The previous tree-only check `pipeLowerFnOK` **fails** on `"twice"` because inlining `jpInlStep`
    produces a `.jp`/`.jmp` join point and a default `cases` arm. -/
theorem jpInlWit_not_pipeLowerFnOK :
    pipeLowerFnOK (fun _ _ => ([], false)) jpInlWitModule ["step", "twice"] "twice" = false := by
  unfold pipeLowerFnOK pipeLowerDeclOK
  rw [← optimizeModuleCore_eq]
  decide

set_option maxRecDepth 65536 in
/-- The upgraded DAG-JP check `pipeLowerFnJOK` **succeeds** on `"twice"`. -/
theorem jpInlWit_pipeLowerFnJOK :
    pipeLowerFnJOK (fun _ _ => ([], false)) jpInlWitModule ["step", "twice"] "twice" = true := by
  unfold pipeLowerFnJOK pipeLowerDeclJOK
  rw [← optimizeModuleCore_eq]
  decide +kernel

end LeanNative.Proofs.Lowering.LowerSim
