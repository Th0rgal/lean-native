import LeanNative.Proofs.Lowering.PipeLower

/-!
# Track D, step 2: the end-to-end theorem per declaration (`PipeLowerDecl`)

`pipeline_lower_sim` (#164) needs the *whole* optimized module to be in the lowering fragment, and
no benchmark module is. This file restricts the **optimized** module to a callee-closed set of
names `T`, giving `subOf (optimizeModule m).1 T`, and lowers that restriction:

* `omni_restrict`: a jp-free run whose calls all stay in `T` (`rcode`) on module `m` is also a run
  on `subOf m T`, provided every body of a declaration in `T` again satisfies `rcode` (checked by `closedB`).
* `pipeline_lower_sim_decl`: source run of `fn ∈ S ∩ T` on `m` ⇒ the lowering of
  `subOf (optimizeModule m).1 T` returns a related value. The LLVM output is the lowering of the
  **restricted optimized module**, not of `(optimizeModule m).1`, which in general does not lower.
* `pipeline_lower_sim_fn`: the same with `T := closeOver fn (optimizeModule m).1`, the names
  reachable from `fn` through calls. The Boolean `pipeLowerFnOK` checks every condition.

We do not use any commutation of `optimizeModule` with restriction. Track A is applied to the full
source module, and the restriction is applied afterwards to the optimized module.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Transform LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.Own LeanNative.Proofs.Passes.InlOwn
open LeanNative.Proofs.Passes.ValNorm LeanNative.Proofs.Passes.HeapRename

/-! ## Restriction to a set of names -/

mutual
/-- jp-free code whose every callee satisfies `P`. -/
def rcode (P : String → Bool) : Code → Bool
  | .ret _ => true
  | .unreachable => true
  | .letLit _ _ _ k => rcode P k
  | .letOp _ _ _ _ k => rcode P k
  | .alloc _ _ _ _ k => rcode P k
  | .reuse _ _ _ _ _ k => rcode P k
  | .rcInc _ _ k => rcode P k
  | .rcDec _ _ k => rcode P k
  | .call _ _ f _ k => P f && rcode P k
  | .cases _ alts none => ralts P alts
  | .cases _ alts (some c) => ralts P alts && rcode P c
  | .guard _ f r => rcode P f && rcode P r
  | .jp .. => false
  | .jmp .. => false

def ralts (P : String → Bool) : List (Alt Code) → Bool
  | [] => true
  | .ctorAlt _ _ _ b :: r => rcode P b && ralts P r
  | .litAlt _ b :: r => rcode P b && ralts P r
end

/-- The module restricted to the declarations named in `T` (no extern signatures). -/
def subOf (m : Module) (T : List String) : Module :=
  { m with decls := m.decls.filter (fun d => T.contains d.name), externSigs := [] }

/-- Every declaration named in `T` has an `rcode (∈ T)` body. -/
def closedB (T : List String) (m : Module) : Bool :=
  T.all fun n => match m.decls.find? (·.name == n) with
    | some d => rcode (T.contains ·) d.body
    | none => true

theorem find_filter_eq {p q : Decl → Bool} (hpq : ∀ x, p x = true → q x = true) :
    ∀ l : List Decl, (l.filter q).find? p = l.find? p
  | [] => rfl
  | x :: l => by
    by_cases hp : p x = true
    · simp [List.filter, hpq x hp, List.find?, hp]
    · cases hq : q x <;> simp [List.filter, hq, List.find?, hp, find_filter_eq hpq l]

theorem find_sub {m : Module} {T : List String} {f : String} (hf : T.contains f = true) :
    (subOf m T).decls.find? (·.name == f) = m.decls.find? (·.name == f) :=
  find_filter_eq (fun x hx => by simp at hx; simp [hx] at hf ⊢; exact hf) _

theorem find_sub_none {m : Module} {T : List String} {f : String} (h : m.decls.find? (·.name == f) = none) :
    (subOf m T).decls.find? (·.name == f) = none := by
  rw [List.find?_eq_none] at h ⊢
  intro x hx; exact h x (List.mem_filter.mp hx).1

theorem ralts_branch {P : String → Bool} {s : Val} {h : Heap} {env env' : VarEnv} {d : Option Code} {b : Code}
    (hd : ∀ c, d = some c → rcode P c = true) :
    ∀ alts, ralts P alts = true → matchCases s h env alts d = some (env', b) → rcode P b = true
  | [], _, hm => by
    simp only [matchCases] at hm
    cases d with
    | none => cases hm
    | some c => simp at hm; obtain ⟨-, rfl⟩ := hm; exact hd _ rfl
  | .litAlt l body :: rest, hr, hm => by
    simp only [ralts, Bool.and_eq_true] at hr
    simp only [matchCases] at hm
    split at hm
    · simp at hm; obtain ⟨-, rfl⟩ := hm; exact hr.1
    · exact ralts_branch hd rest hr.2 hm
  | .ctorAlt tag ob sb body :: rest, hr, hm => by
    simp only [ralts, Bool.and_eq_true] at hr
    simp only [matchCases] at hm
    split at hm
    · split at hm
      · simp at hm; obtain ⟨-, rfl⟩ := hm; exact hr.1
      · exact ralts_branch hd rest hr.2 hm
    · split at hm
      · cases hm
      · split at hm
        · split at hm
          · simp at hm; obtain ⟨-, rfl⟩ := hm; exact hr.1
          · split at hm
            · simp at hm; obtain ⟨-, rfl⟩ := hm; exact hr.1
            · cases hm
        · exact ralts_branch hd rest hr.2 hm
    · cases hm

/-- **Restriction lemma.** A run on `m` of jp-free code calling only names in `T` is a run on
    `subOf m T`, when the declarations named in `T` are closed (`closedB`). -/
theorem omni_restrict {ext : ExtOracle} {m : Module} {T : List String} (hc : closedB T m = true)
    {env jps h c Q} (hO : OmniEval (progOf ext m) env jps h c Q) (hr : rcode (T.contains ·) c = true) :
    OmniEval (progOf ext (subOf m T)) env jps h c Q := by
  induction hO with
  | ret h1 h2 h3 => exact .ret h1 h2 h3
  | letLit _ ih => exact .letLit (ih (by simpa [rcode] using hr))
  | letOp h1 h2 _ ih => exact .letOp h1 h2 (ih (by simpa [rcode] using hr))
  | alloc h1 h2 h3 _ ih => exact .alloc h1 h2 h3 (ih (by simpa [rcode] using hr))
  | reuse h1 h2 h3 h4 _ ih => exact .reuse h1 h2 h3 h4 (ih (by simpa [rcode] using hr))
  | rcInc h1 h2 _ ih => exact .rcInc h1 h2 (ih (by simpa [rcode] using hr))
  | rcDec h1 h2 _ ih => exact .rcDec h1 h2 (ih (by simpa [rcode] using hr))
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid h1 h2 h3 _ _ ih1 ih2 =>
    simp only [rcode, Bool.and_eq_true] at hr
    have hf : (progOf ext m).decls.find? (·.name == fn) = some d := h2
    have hb : rcode (T.contains ·) d.body = true := by
      have := List.all_eq_true.mp hc fn (by simpa using hr.1)
      simp only [progOf] at hf
      rw [hf] at this; exact this
    refine .callInternal h1 ?_ h3 (ih1 hb) (fun v hm hq => ih2 v hm hq hr.2)
    show (subOf m T).decls.find? (·.name == fn) = some d
    rw [find_sub hr.1]; exact hf
  | callExtern h1 h2 h3 _ ih =>
    simp only [rcode, Bool.and_eq_true] at hr
    exact .callExtern h1 (find_sub_none h2) h3 (fun v hm hq => ih v hm hq hr.2)
  | @cases env jps h scrut scrutVal alts d env' b Q h1 h2 _ ih =>
    refine .cases h1 h2 (ih ?_)
    cases d with
    | none => exact ralts_branch (fun _ hc => by cases hc) alts (by simpa [rcode] using hr) h2
    | some c =>
      simp only [rcode, Bool.and_eq_true] at hr
      exact ralts_branch (fun _ hc => by cases hc; exact hr.2) alts hr.1 h2
  | jp _ _ => simp [rcode] at hr
  | jmp _ _ _ _ _ => simp [rcode] at hr
  | guardTrue h1 _ ih => simp only [rcode, Bool.and_eq_true] at hr; exact .guardTrue h1 (ih hr.1)
  | guardFalse h1 _ ih => simp only [rcode, Bool.and_eq_true] at hr; exact .guardFalse h1 (ih hr.2)

/-! ## The per-declaration end-to-end theorem -/

/-- **Checked fragment, restricted.** Track A's `pipeOwnOK` on the full source module, and on the
    restriction of the optimized module to `T`: closure (`closedB`), `callModOK` and lowering. -/
def pipeLowerDeclOK (extSig : Sig) (m : Module) (S T : List String) : Bool :=
  pipeOwnOK extSig m S && closedB T (optimizeModule m).1 &&
    callModOK (subOf (optimizeModule m).1 T) && (lowerModuleFrag (subOf (optimizeModule m).1 T)).isSome

/-- **End to end, per declaration.** A source run of `fn ∈ S ∩ T` on `m` is matched by the
    lowering `ll` of the restricted optimized module `subOf (optimizeModule m).1 T`. -/
theorem pipeline_lower_sim_decl {ext : ExtOracle} {extSig : Sig} {m : Module} (S T : List String)
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hE : ExtOwnSig extSig ext) (hD : ∀ m, ExternDet (progOf ext m))
    (hC : pipeLowerDeclOK extSig m S T = true) :
    ∃ ll, lowerModuleFrag (subOf (optimizeModule m).1 T) = some ll ∧
    ∀ fn d roots env h Q vals args, m.decls.find? (·.name == fn) = some d → fn ∈ S → fn ∈ T →
      pipeOwnAdm fn d.params roots env h → ObsClosed roots Q →
      bindParamList d.params vals [] = some env → ArgsLL d.params vals args → ArgsNorm vals →
      OmniEval (progOf ext m) env [] h d.body Q →
      ∃ d' llfn, (optimizeModule m).1.decls.find? (·.name == fn) = some d' ∧ d'.params = d.params ∧
        ll.fns.find? (·.name == fn) = some llfn ∧
        ∀ k, 4097 * (topo (subOf (optimizeModule m).1 T)).length + 4096 ≤ k → ∃ lv v ty,
          execFn ll llfn args (k + 1) = .returned (some lv) ∧ Q v h ∧ ValLL ty v lv ∧
          llvmTypeOfLNIR ty = llvmTypeOfLNIR d'.retTy := by
  simp only [pipeLowerDeclOK, Bool.and_eq_true] at hC
  obtain ⟨⟨⟨hA, hcl⟩, hM⟩, hL⟩ := hC
  obtain ⟨ll, hl⟩ := Option.isSome_iff_exists.mp hL
  refine ⟨ll, hl, ?_⟩
  intro fn d roots env h Q vals args hd hS hT hAd hQ hb hAL hAN hO
  obtain ⟨d', hd', hps, hR⟩ := optimizeModule_modRefinesOn_own S hX hN hE hD hA fn d hd hS
  have hO' := hR roots env h Q hAd hQ hO
  have hname : d'.name = fn := by simpa using List.find?_some hd'
  subst hname
  have hTc : T.contains d'.name = true := by simpa using hT
  have hr : rcode (T.contains ·) d'.body = true := by
    have := List.all_eq_true.mp hcl d'.name (by simpa using hT)
    rw [hd'] at this; exact this
  have hO2 := omni_restrict hcl hO' hr
  have hds : (subOf (optimizeModule m).1 T).decls.find? (·.name == d'.name) = some d' := by
    rw [find_sub hTc]; exact hd'
  have hlf : lfModule (subOf (optimizeModule m).1 T) = true := by
    have hc := hM
    simp only [callModOK, Bool.and_eq_true] at hc
    exact hc.1.1
  obtain ⟨llfn, -, hll, -⟩ := fn_of_decl hl hlf (List.mem_of_find?_eq_some hds)
  refine ⟨d', llfn, hd', hps, hll, fun k hk => ?_⟩
  exact lower_sim_call_closed ext hM hl d' llfn vals args env h Q hds hll (hps ▸ hAL) hAN (hps ▸ hb) hO2 k hk

/-! ## The callee closure of one declaration -/

mutual
def calleesC : Code → List String
  | .letLit _ _ _ k => calleesC k
  | .letOp _ _ _ _ k => calleesC k
  | .alloc _ _ _ _ k => calleesC k
  | .reuse _ _ _ _ _ k => calleesC k
  | .rcInc _ _ k => calleesC k
  | .rcDec _ _ k => calleesC k
  | .call _ _ f _ k => f :: calleesC k
  | .cases _ alts none => calleesA alts
  | .cases _ alts (some c) => calleesA alts ++ calleesC c
  | .guard _ f r => calleesC f ++ calleesC r
  | .jp _ _ b k => calleesC b ++ calleesC k
  | _ => []

def calleesA : List (Alt Code) → List String
  | [] => []
  | .ctorAlt _ _ _ b :: r => calleesC b ++ calleesA r
  | .litAlt _ b :: r => calleesC b ++ calleesA r
end

/-- One closure step: add the callees of every declaration already named. -/
def closeStep (m : Module) (T : List String) : List String :=
  (T ++ T.flatMap fun n => match m.decls.find? (·.name == n) with
    | some d => calleesC d.body
    | none => []).eraseDups

/-- The names reachable from `fn` through calls in `m` (iterated `|decls| + 1` times). It is not
    trusted: `pipeLowerFnOK` re-checks closure with `closedB`. -/
def closeOver (fn : String) (m : Module) : List String :=
  (m.decls.length + 1).repeat (closeStep m) [fn]

/-- **The per-declaration check**, evaluated on the callee closure of `fn` in the optimized module. -/
def pipeLowerFnOK (extSig : Sig) (m : Module) (S : List String) (fn : String) : Bool :=
  S.contains fn && (closeOver fn (optimizeModule m).1).contains fn &&
    pipeLowerDeclOK extSig m S (closeOver fn (optimizeModule m).1)

/-- **End to end for one declaration `fn`.** The LLVM output is the lowering of the optimized
    module restricted to the callee closure of `fn`. -/
theorem pipeline_lower_sim_fn {ext : ExtOracle} {extSig : Sig} {m : Module} (S : List String) (fn : String)
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hE : ExtOwnSig extSig ext) (hD : ∀ m, ExternDet (progOf ext m))
    (hC : pipeLowerFnOK extSig m S fn = true) :
    ∃ ll, lowerModuleFrag (subOf (optimizeModule m).1 (closeOver fn (optimizeModule m).1)) = some ll ∧
    ∀ d roots env h Q vals args, m.decls.find? (·.name == fn) = some d →
      pipeOwnAdm fn d.params roots env h → ObsClosed roots Q →
      bindParamList d.params vals [] = some env → ArgsLL d.params vals args → ArgsNorm vals →
      OmniEval (progOf ext m) env [] h d.body Q →
      ∃ d' llfn, (optimizeModule m).1.decls.find? (·.name == fn) = some d' ∧ d'.params = d.params ∧
        ll.fns.find? (·.name == fn) = some llfn ∧
        ∀ k, 4097 * (topo (subOf (optimizeModule m).1 (closeOver fn (optimizeModule m).1))).length + 4096 ≤ k →
          ∃ lv v ty, execFn ll llfn args (k + 1) = .returned (some lv) ∧ Q v h ∧ ValLL ty v lv ∧
          llvmTypeOfLNIR ty = llvmTypeOfLNIR d'.retTy := by
  simp only [pipeLowerFnOK, Bool.and_eq_true] at hC
  obtain ⟨⟨hS, hT⟩, hC⟩ := hC
  obtain ⟨ll, hl, H⟩ := pipeline_lower_sim_decl S _ hX hN hE hD hC
  exact ⟨ll, hl, fun d roots env h Q vals args hd => H fn d roots env h Q vals args hd
    (by simpa using hS) (by simpa using hT)⟩

/-! ## Non-vacuity: the whole module does not lower, but `f` does -/

/-- `k (x : obj) : obj := ret x` is outside the lowering fragment (object signature). -/
def objK : Decl where
  name := "k"
  params := [{ id := 0, name := "x", ty := .obj }]
  retTy := .obj
  body := .ret 0

/-- `callWitModule` plus `objK`. -/
def declWitModule : Module := { moduleName := "declwit", decls := [witG, callWitF, objK] }

set_option maxRecDepth 65536 in
/-- The whole-module check of #164 fails: the optimized module is not in the lowering fragment. -/
theorem declWit_not_pipeLowerOK : pipeLowerOK (fun _ _ => ([], false)) declWitModule ["g", "f"] = false := by
  unfold pipeLowerOK; rw [← optimizeModuleCore_eq]; decide

set_option maxRecDepth 65536 in
/-- The per-declaration check holds for `f`, whose body the optimizer rewrites (it inlines `g`). -/
theorem declWit_pipeLowerFnOK : pipeLowerFnOK (fun _ _ => ([], false)) declWitModule ["g", "f"] "f" = true := by
  unfold pipeLowerFnOK; rw [← optimizeModuleCore_eq]; decide

theorem declWit_optimized_f : ((optimizeModule declWitModule).1.decls.find? (·.name == "f")).map (·.body) =
    some (.letOp 3 (.scalar .i64) .copy [0] (.letOp 4 (.scalar .i64) .copy [0]
       (.letOp 5 (.scalar .i64) (.add .i64) [3, 4] (.letOp 1 (.scalar .i64) .copy [5] (.ret 1))))) := by
  rw [← optimizeModuleCore_eq]; rfl

theorem declWit_omni :
    OmniEval (progOf (fun _ _ _ _ => False) declWitModule) (VarEnv.bind [] 0 (.word .i64 3#64)) [] {} callWitF.body
      (fun v _ => v = .word .i64 6#64) := by
  refine OmniEval.callInternal (d := witG) (argVals := [.word .i64 3#64, .word .i64 3#64])
    (Qmid := fun v _ => v = .word .i64 6#64) rfl rfl rfl ?_ ?_
  · exact OmniEval.letOp (argVals := [.word .i64 3#64, .word .i64 3#64]) rfl rfl
      (OmniEval.ret (v := .word .i64 6#64) rfl rfl rfl)
  · intro v hm hv; subst hv
    exact OmniEval.ret (v := .word .i64 6#64) rfl rfl rfl

/-- **The per-declaration chain fires on a module whose whole optimized form does not lower.**
    The source run `f 3` in `declWitModule` yields 6, and the lowering of the optimized module
    restricted to the callee closure of `f` returns `i64 6`. -/
theorem declWit_end_to_end :
    ∃ ll llfn, lowerModuleFrag (subOf (optimizeModule declWitModule).1
        (closeOver "f" (optimizeModule declWitModule).1)) = some ll ∧
      ll.fns.find? (·.name == "f") = some llfn ∧
      ∀ k, 4097 * (topo (subOf (optimizeModule declWitModule).1
          (closeOver "f" (optimizeModule declWitModule).1))).length + 4096 ≤ k →
        execFn ll llfn [.bits .i64 3] (k + 1) = .returned (some (.bits .i64 6)) := by
  obtain ⟨ll, hl, H⟩ := pipeline_lower_sim_fn (ext := fun _ _ _ _ => False) ["g", "f"] "f"
    LeanNative.Proofs.Passes.UnboxSim.extRename_false LeanNative.Proofs.Passes.WordPeepholePass.extNorm_false
    (fun _ _ _ _ _ hF _ => hF.elim) (fun _ _ _ _ _ _ hF _ => hF.elim) declWit_pipeLowerFnOK
  obtain ⟨d', llfn, -, -, hll, hk⟩ := H callWitF [] _ {} _ [.word .i64 3#64] [.bits .i64 3] rfl
    callWit_adm (LeanNative.Proofs.Passes.AiPccJoinProofs.obsClosed_word 6#64) rfl
    ⟨⟨rfl, rfl⟩, trivial⟩ (fun v hv => by simp at hv; subst hv; show ScalarTy.clamp _ _ = _; decide) declWit_omni
  refine ⟨ll, llfn, hl, hll, fun k hk' => ?_⟩
  obtain ⟨lv, v, ty, hx, hq, hv, -⟩ := hk k hk'
  subst hq
  cases ty with
  | scalar s => obtain ⟨rfl, rfl⟩ := hv; exact hx
  | _ => simp [ValLL] at hv

end LeanNative.Proofs.Lowering.LowerSim
