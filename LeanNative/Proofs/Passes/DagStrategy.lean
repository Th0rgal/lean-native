import LeanNative.Proofs.Passes.DagLandProofs
import LeanNative.Proofs.Passes.InlComp

/-!
# Verified DAG Strategy Composition (`LeanNative.Proofs.Passes.DagStrategy`)

Composes arbitrary finite sequences of untrusted DAG rewrite producers run through the production
certified landing pass `DagLand.landDagModule`, and links them with the 4-pass ownership-fragment
pipeline theorem `InlOwn.optimizeModule_modRefinesOn_own`, keeping both the scoped declaration
predicate `(· ∈ S)` and admission `pipeOwnAdm` intact:

* `landDagModule_modRefines`: lifts `DagLandProofs.landDagModule_refinesOn` into `ModRefines`
  for every producer, skip list, admission bit, external oracle, and declaration admission.
* `runDagStrategy_modRefines` / `runDagStrategy_modRefinesOn`: any arbitrary finite sequence of
  `(producer, skip, allowed)` stages executed via production `landDagModule` refines its input
  module under `ModRefines` and `ModRefinesOn P`.
* `dagStrategy_optimize_modRefinesOn_own` (with pre-pipeline specialization
  `dagStrategy_then_optimize_modRefinesOn_own` matching `Driver/Optimize.lean` and post-pipeline
  specialization `optimize_then_dagStrategy_modRefinesOn_own`): composes arbitrary pre- and
  post-pipeline DAG strategies with `optimizeModule_modRefinesOn_own` with `(· ∈ S)` and
  `pipeOwnAdm` intact.
* Two-sided witnesses on `stratWitModule` (with out-of-scope declaration `g`):
  - **Accepted multi-step change**: `optimizeModule` inlines `f` into `main` and fuses Perceus
    `reuse` while lowering two power-of-two remainders in `nestedMask` to masks. This gives
    `((x &&& 15) &&& 255) &&& 65535` for the DAG strategy. In
    `witStrategy := [(lowMaskProducer 16, [], true), (lowMaskProducer 8, [], true),
    (lowMaskProducer 4, [], true)]`, Stage 2 cannot fire on the input alone; Stage 1 peels
    `& 65535`, unlocking Stage 2 to peel `& 255` down to `x &&& 15`.
  - **Rejected invalid candidate**: Stage 3 (`lowMaskProducer 4`) proposes dropping the remaining
    `& 15` on unbounded `x`. The uncertified `proposeModule` accepts it (`ret x`), which breaks
    `ModRefinesOn (· ∈ stratWitScope)` under `pipeOwnAdm` at `x = 16`, whereas production
    `landDagModule` rejects it and keeps `x &&& 15` unchanged.
-/

namespace LeanNative.Proofs.Passes.DagStrategy

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Transform.CongruenceDag
open LeanNative.Transform.DagEmbed
open LeanNative.Transform.DagLand
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.Own
open LeanNative.Proofs.Passes.InlOwn
open LeanNative.Proofs.Passes.DagLandProofs

/-! ## Strategy execution and refinement -/

/-- One gated DAG-landing stage: an untrusted producer, per-step skipped declaration names,
    and the benchmark-gate admission bit passed to production `landDagModule`. -/
abbrev DagStage := (Embedded → Candidate) × List String × Bool

/-- Execute an arbitrary finite sequence of gated DAG-landing stages in order via production
    `DagLand.landDagModule`. -/
def runDagStrategy (stages : List DagStage) (m : Module) : Module :=
  stages.foldl (fun cur s => landDagModule s.1 s.2.1 s.2.2 cur) m

theorem runDagStrategy_append (s1 s2 : List DagStage) (m : Module) :
    runDagStrategy (s1 ++ s2) m = runDagStrategy s2 (runDagStrategy s1 m) :=
  List.foldl_append

/-- Production `landDagModule` satisfies whole-module `ModRefines` for every untrusted producer,
    skip list, admission bit, external oracle, and declaration admission. -/
theorem landDagModule_modRefines (producer : Embedded → Candidate) (skip : List String)
    (allowed : Bool) (ext : ExtOracle) (Adm : DeclAdmitted) (m : Module) :
    ModRefines ext Adm m (landDagModule producer skip allowed m) :=
  fun _ d hd => landDagModule_refinesOn producer skip allowed m ext (Adm _ d.params) hd

/-- **Verified strategy composition (whole-module).** Any arbitrary finite sequence of untrusted
    DAG producers run through production `landDagModule` refines its input under `ModRefines`. -/
theorem runDagStrategy_modRefines (ext : ExtOracle) (Adm : DeclAdmitted) :
    ∀ (stages : List DagStage) (m : Module),
      ModRefines ext Adm m (runDagStrategy stages m)
  | [], m => ModRefines.refl ext Adm m
  | s :: rest, m =>
    ModRefines.trans
      (landDagModule_modRefines s.1 s.2.1 s.2.2 ext Adm m)
      (runDagStrategy_modRefines ext Adm rest (landDagModule s.1 s.2.1 s.2.2 m))

/-- **Verified strategy composition (scoped).** Scoped lifting of `runDagStrategy_modRefines` to
    `ModRefinesOn P`, keeping `P`, `ext`, and `Adm` intact. -/
theorem runDagStrategy_modRefinesOn (P : String → Prop) (ext : ExtOracle) (Adm : DeclAdmitted)
    (stages : List DagStage) (m : Module) :
    ModRefinesOn P ext Adm m (runDagStrategy stages m) :=
  ModRefines.toOn (runDagStrategy_modRefines ext Adm stages m)

/-! ## Composition with `optimizeModule_modRefinesOn_own` -/

/-- **End-to-end composition with the default ownership-fragment pipeline.** Running an arbitrary
    finite pre-pipeline DAG strategy `pre`, then `optimizeModule`, then an arbitrary finite
    post-pipeline DAG strategy `post` preserves `ModRefinesOn (· ∈ S) ext pipeOwnAdm` with scoped
    names `S` and admission `pipeOwnAdm` intact, provided `pipeOwnOK` holds on the module
    `optimizeModule` receives. -/
theorem dagStrategy_optimize_modRefinesOn_own {ext : ExtOracle} {extSig : Sig} {m : Module}
    (S : List String) (pre post : List DagStage)
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hE : ExtOwnSig extSig ext) (hD : ∀ m, ExternDet (progOf ext m))
    (hC : pipeOwnOK extSig (runDagStrategy pre m) S = true) :
    ModRefinesOn (· ∈ S) ext pipeOwnAdm m
      (runDagStrategy post (optimizeModule (runDagStrategy pre m)).1) := by
  have hPre := runDagStrategy_modRefinesOn (· ∈ S) ext pipeOwnAdm pre m
  have hOpt := optimizeModule_modRefinesOn_own S hX hN hE hD hC
  have hPost := runDagStrategy_modRefinesOn (· ∈ S) ext pipeOwnAdm post
    (optimizeModule (runDagStrategy pre m)).1
  exact ModRefinesOn.trans (ModRefinesOn.trans hPre hOpt) hPost

/-- Pre-pipeline composition (`runDagStrategy` followed by `optimizeModule`, matching the order in
    `Driver/Optimize.lean`), with scoped names `S` and `pipeOwnAdm` intact. -/
theorem dagStrategy_then_optimize_modRefinesOn_own {ext : ExtOracle} {extSig : Sig} {m : Module}
    (S : List String) (pre : List DagStage)
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hE : ExtOwnSig extSig ext) (hD : ∀ m, ExternDet (progOf ext m))
    (hC : pipeOwnOK extSig (runDagStrategy pre m) S = true) :
    ModRefinesOn (· ∈ S) ext pipeOwnAdm m (optimizeModule (runDagStrategy pre m)).1 :=
  dagStrategy_optimize_modRefinesOn_own S pre [] hX hN hE hD hC

/-- Post-pipeline composition (`optimizeModule` followed by `runDagStrategy`), keeping the exact
    `pipeOwnOK extSig m S = true` precondition on the original module `m`, with `S` and
    `pipeOwnAdm` intact. -/
theorem optimize_then_dagStrategy_modRefinesOn_own {ext : ExtOracle} {extSig : Sig} {m : Module}
    (S : List String) (post : List DagStage)
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hE : ExtOwnSig extSig ext) (hD : ∀ m, ExternDet (progOf ext m))
    (hC : pipeOwnOK extSig m S = true) :
    ModRefinesOn (· ∈ S) ext pipeOwnAdm m (runDagStrategy post (optimizeModule m).1) :=
  dagStrategy_optimize_modRefinesOn_own S [] post hX hN hE hD hC

/-! ## Witnesses: nontrivial multi-step accepted change and rejected invalid candidate -/

/-- Pipeline output for `nestedMaskDecl`. The two strength reductions emit masks without
    recording `andMask` facts, so the DAG strategy receives all three masks. -/
def nestedMaskCode : Code :=
  .letLit 1 (.scalar .i64) (.word .i64 16) <|
  .letLit 7 (.scalar .i64) (.word .i64 15) <|
  .letOp 2 (.scalar .i64) (.band .i64) [0, 7] <|
  .letLit 3 (.scalar .i64) (.word .i64 256) <|
  .letLit 8 (.scalar .i64) (.word .i64 255) <|
  .letOp 4 (.scalar .i64) (.band .i64) [2, 8] <|
  .letLit 5 (.scalar .i64) (.word .i64 65535) <|
  .letOp 6 (.scalar .i64) (.band .i64) [4, 5] <|
  .ret 6

def nestedMaskDecl : Decl :=
  { name := "nestedMask"
    params := [{ id := 0, ty := .scalar .i64 }]
    retTy := .scalar .i64
    body :=
      .letLit 1 (.scalar .i64) (.word .i64 16) <|
      .letOp 2 (.scalar .i64) (.urem .i64) [0, 1] <|
      .letLit 3 (.scalar .i64) (.word .i64 256) <|
      .letOp 4 (.scalar .i64) (.urem .i64) [2, 3] <|
      .letLit 5 (.scalar .i64) (.word .i64 65535) <|
      .letOp 6 (.scalar .i64) (.band .i64) [4, 5] <|
      .ret 6 }

/-- Witness module combining inlining + Perceus reuse (`ownDecl`, `inlMainDecl`), a two-stage
    DAG-reducible scalar kernel (`nestedMaskDecl`), and an out-of-scope unchecked declaration
    (`gDecl`). -/
def stratWitModule : Module :=
  { moduleName := "stratWit", decls := [ownDecl, inlMainDecl, nestedMaskDecl, gDecl] }

/-- Scoped declaration names excluding `g`. -/
def stratWitScope : List String := ["main", "f", "nestedMask"]

/-- Untrusted producer proposing a single outer `band_lowmask` elimination at bit-width `j`. -/
def lowMaskProducer (j : Nat) (e : Embedded) : Candidate :=
  match nodeAt e.dag e.root with
  | some ⟨.band, y, _⟩ => { steps := [.band_lowmask e.root j], tgt := y }
  | _ => { tgt := e.root }

/-- Three-stage strategy: two dependent valid producers (`j = 16`, then `j = 8`) followed by an
    over-eager invalid producer (`j = 4`) attempting to strip the final `& 15` on unbounded `x`. -/
def witStrategy : List DagStage :=
  [(lowMaskProducer 16, [], true),
   (lowMaskProducer 8, [], true),
   (lowMaskProducer 4, [], true)]

/-- `stratWitModule` passes `pipeOwnOK` on `stratWitScope` (with `g` outside the scope). -/
theorem stratWit_pipeOwnOK (extSig : Sig) :
    pipeOwnOK extSig stratWitModule stratWitScope = true := rfl

/-- The pre-landed module `runDagStrategy witStrategy stratWitModule` also passes `pipeOwnOK`. -/
theorem stratWit_pre_pipeOwnOK (extSig : Sig) :
    pipeOwnOK extSig (runDagStrategy witStrategy stratWitModule) stratWitScope = true := rfl

/-- **Non-vacuity (post-pipeline composition)**: `optimizeModule` followed by `witStrategy`
    refines `stratWitModule` on `stratWitScope` under `pipeOwnAdm`. -/
theorem stratWit_optimize_then_strategy_refines (extSig : Sig) :
    ModRefinesOn (· ∈ stratWitScope) (fun _ _ _ _ => False) pipeOwnAdm stratWitModule
      (runDagStrategy witStrategy (optimizeModule stratWitModule).1) :=
  optimize_then_dagStrategy_modRefinesOn_own stratWitScope witStrategy
    UnboxSim.extRename_false WordPeepholePass.extNorm_false
    (fun _ _ _ _ _ hF _ => hF.elim) (fun _ _ _ _ _ _ hF _ => hF.elim)
    (stratWit_pipeOwnOK extSig)

/-- **Non-vacuity (pre-pipeline composition)**: `witStrategy` followed by `optimizeModule`
    refines `stratWitModule` on `stratWitScope` under `pipeOwnAdm`. -/
theorem stratWit_strategy_then_optimize_refines (extSig : Sig) :
    ModRefinesOn (· ∈ stratWitScope) (fun _ _ _ _ => False) pipeOwnAdm stratWitModule
      (optimizeModule (runDagStrategy witStrategy stratWitModule)).1 :=
  dagStrategy_then_optimize_modRefinesOn_own stratWitScope witStrategy
    UnboxSim.extRename_false WordPeepholePass.extNorm_false
    (fun _ _ _ _ _ hF _ => hF.elim) (fun _ _ _ _ _ _ hF _ => hF.elim)
    (stratWit_pre_pipeOwnOK extSig)

/-- `optimizeModule` retains all three masks in `nestedMask` after strength reduction. -/
theorem stratWit_opt_keeps_nestedMask :
    ((optimizeModule stratWitModule).1.decls.find? (·.name == "nestedMask")).map (·.body) =
      some nestedMaskCode := by
  rw [← optimizeModuleCore_eq]; rfl

/-- Stage 2 (`lowMaskProducer 8`) alone cannot fire on the input: Stage 1 is required first. -/
theorem stratWit_stage2_alone_noop :
    landDagModule (lowMaskProducer 8) [] true (optimizeModule stratWitModule).1 =
      (optimizeModule stratWitModule).1 := by
  rw [← optimizeModuleCore_eq]; rfl

/-- Expected body after Stage 1 (`& 65535` peeled to `(x &&& 15) &&& 255`). -/
def nestedMaskStage1Code : Code :=
  .letLit 10 (.scalar .i64) (.word .i64 15) <|
  .letOp 12 (.scalar .i64) (.band .i64) [0, 10] <|
  .letLit 14 (.scalar .i64) (.word .i64 255) <|
  .letOp 15 (.scalar .i64) (.band .i64) [12, 14] <|
  .ret 15

/-- Expected final body after Stage 2 (`& 255` peeled to `x &&& 15`) and rejected Stage 3. -/
def nestedMaskStage2Code : Code :=
  .letLit 16 (.scalar .i64) (.word .i64 15) <|
  .letOp 18 (.scalar .i64) (.band .i64) [0, 16] <|
  .ret 18

/-- Stage 1 (`lowMaskProducer 16`) peels `& 65535`. -/
theorem stratWit_stage1_accepts :
    ((landDagModule (lowMaskProducer 16) [] true (optimizeModule stratWitModule).1).decls.find?
      (·.name == "nestedMask")).map (·.body) = some nestedMaskStage1Code := by
  rw [← optimizeModuleCore_eq]; rfl

/-- Stage 2 (`lowMaskProducer 8`), enabled by Stage 1, peels `& 255` down to `x &&& 15`. -/
theorem stratWit_stage2_accepts :
    ((runDagStrategy [(lowMaskProducer 16, [], true), (lowMaskProducer 8, [], true)]
      (optimizeModule stratWitModule).1).decls.find? (·.name == "nestedMask")).map (·.body) =
      some nestedMaskStage2Code := by
  rw [← optimizeModuleCore_eq]; rfl

set_option maxHeartbeats 400000 in
/-- Full composed output: `f` and `main` are inlined and Perceus-fused into `reuse`, and
    `nestedMask` lands at `x &&& 15` (Stage 3 rejected). -/
theorem stratWit_composed_bodies :
    ((runDagStrategy witStrategy (optimizeModule stratWitModule).1).decls.find? (·.name == "f")).map (·.body) =
      some (.reuse 1 0 0 [] [] (.ret 1)) ∧
    ((runDagStrategy witStrategy (optimizeModule stratWitModule).1).decls.find? (·.name == "main")).map (·.body) =
      some (.letOp 3 .obj .copy [0] (.reuse 4 3 0 [] [] (.letOp 1 .obj .copy [4] (.ret 1)))) ∧
    ((runDagStrategy witStrategy (optimizeModule stratWitModule).1).decls.find? (·.name == "nestedMask")).map (·.body) =
      some nestedMaskStage2Code := by
  rw [← optimizeModuleCore_eq]
  exact ⟨rfl, rfl, rfl⟩

/-- **Nontrivial multi-step accepted change**: Stage 1 strictly changes `nestedMask` after
    `optimizeModule`, and Stage 2 strictly simplifies it further beyond Stage 1. -/
theorem stratWit_multistep_strict_progress :
    ((runDagStrategy witStrategy (optimizeModule stratWitModule).1).decls.find?
      (·.name == "nestedMask")).map (·.body) ≠
      ((landDagModule (lowMaskProducer 16) [] true (optimizeModule stratWitModule).1).decls.find?
        (·.name == "nestedMask")).map (·.body) ∧
    ((landDagModule (lowMaskProducer 16) [] true (optimizeModule stratWitModule).1).decls.find?
      (·.name == "nestedMask")).map (·.body) ≠
      ((optimizeModule stratWitModule).1.decls.find? (·.name == "nestedMask")).map (·.body) := by
  rw [stratWit_composed_bodies.2.2, stratWit_stage1_accepts, stratWit_opt_keeps_nestedMask]
  exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

/-! ## Rejected invalid candidate witness (two-sided) -/

/-- The Stage-2 module whose `nestedMask` body is `x &&& 15`. -/
def stratWitStage2 : Module :=
  runDagStrategy [(lowMaskProducer 16, [], true), (lowMaskProducer 8, [], true)]
    (optimizeModuleCore stratWitModule)

private def stratWitStage2Val : Module :=
  { moduleName := "stratWit"
    decls :=
      [{ ownDecl with body := .reuse 1 0 0 [] [] (.ret 1) },
       { inlMainDecl with
         body := .letOp 3 .obj .copy [0] (.reuse 4 3 0 [] [] (.letOp 1 .obj .copy [4] (.ret 1))) },
       { nestedMaskDecl with body := nestedMaskStage2Code },
       { gDecl with body := .letLit 0 .obj (.word .i64 0) (.reuse 1 0 0 [] [] (.ret 1)) }] }

private theorem stratWitStage2_eq : stratWitStage2 = stratWitStage2Val := rfl

/-- **Gate rejection**: Stage 3 (`lowMaskProducer 4`, attempting `x &&& 15 ⟶ x`) is rejected by
    production `landDagModule` even with `allowed = true` and `skip = []`. -/
theorem lowMask4_rejected :
    landDagModule (lowMaskProducer 4) [] true stratWitStage2 = stratWitStage2 := by
  rw [stratWitStage2_eq]; rfl

/-- The uncertified proposal `proposeModule (lowMaskProducer 4)` accepts the candidate and
    rewrites `nestedMask` from `x &&& 15` to bare `ret 0`. -/
theorem lowMask4_proposes_unmasked :
    ((proposeModule (lowMaskProducer 4) stratWitStage2).decls.find? (·.name == "nestedMask")).map (·.body) =
      some (.ret 0) := by
  rw [stratWitStage2_eq]; rfl

private theorem pipeOwnAdm_nestedMask_16 :
    pipeOwnAdm "nestedMask" nestedMaskDecl.params [] [(0, .word .i64 16#64)] {} := by
  have hwf : HeapWF {} :=
    ⟨fun _ hc => by simp at hc, by simp [KeysNodup],
     fun _ ha => by simp [Heap.isLive, Heap.lookup?] at ha,
     fun _ _ ho => by simp [Heap.lookup?] at ho⟩
  have hnoPtr : ∀ x a, VarEnv.lookup? [(0, Val.word .i64 16#64)] x = some (Val.ptr a) →
      a < ({} : Heap).nextAddr := by
    intro x a hx
    simp only [VarEnv.lookup?, List.find?_cons, List.find?_nil] at hx
    split at hx <;> simp at hx
  have hov : ownedVals nestedMaskDecl.params [(0, Val.word .i64 16#64)] = [] := rfl
  refine ⟨⟨⟨hwf, hnoPtr, by simp, [],
    ⟨fun _ hc => by simp at hc, by simp [KeysNodup],
     fun _ => by rw [hov]; simp [pc, refs, refsL, rcOf, Heap.lookup?]⟩,
    by simp, ?_, ?_, ?_⟩,
    fun _ _ ho => by simp [Heap.lookup?] at ho, ?_, ?_⟩,
    ⟨hwf, hnoPtr, by simp, ?_, fun _ hc => by simp at hc⟩⟩
  · intro p hp hb
    simp [nestedMaskDecl] at hp; subst hp; exact absurd hb (by decide)
  · intro p hp _ a ha
    exact absurd (hnoPtr p.id a ha) (Nat.not_lt_zero _)
  · intro p hp hb
    simp [nestedMaskDecl] at hp; subst hp; exact absurd hb (by decide)
  · intro x hx
    simp only [nestedMaskDecl, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    simp [VarEnv.lookup?, Ne.symm hx]
  · intro p hp
    simp [nestedMaskDecl] at hp; subst hp; decide
  · intro kv hkv
    simp only [List.mem_singleton] at hkv
    subst hkv; rfl

/-- **Two-sided semantic refutation**: accepting the rejected Stage-3 candidate without the gate
    breaks `ModRefinesOn (· ∈ stratWitScope)` under `pipeOwnAdm` (`16 &&& 15 = 0`, proposal
    returns `16`). -/
theorem lowMask4_proposal_not_modRefinesOn :
    ¬ ModRefinesOn (· ∈ stratWitScope) (fun _ _ _ _ => False) pipeOwnAdm
        stratWitStage2 (proposeModule (lowMaskProducer 4) stratWitStage2) := by
  intro hR
  have hd : stratWitStage2.decls.find? (·.name == "nestedMask") =
      some { nestedMaskDecl with body := nestedMaskStage2Code } := by
    rw [stratWitStage2_eq]; rfl
  obtain ⟨d', hd', -, hr⟩ := hR "nestedMask" _ hd (by simp [stratWitScope])
  have hbody : d'.body = .ret 0 := by
    have h1 := congrArg (Option.map (·.body)) hd'
    rw [lowMask4_proposes_unmasked] at h1
    simpa using h1.symm
  have hRef : OmniEval (progOf (fun _ _ _ _ => False) stratWitStage2)
      [(0, .word .i64 16#64)] [] {}
      nestedMaskStage2Code (fun v _ => v = .word .i64 0#64) :=
    .letLit <| .letOp (v := .word .i64 0#64) rfl rfl <| .ret rfl rfl rfl
  have hOpt := hr [] [(0, .word .i64 16#64)] {} _
    pipeOwnAdm_nestedMask_16 (AiPccJoinProofs.obsClosed_word 0#64) hRef
  rw [hbody] at hOpt
  cases hOpt with
  | ret hx _ hQ =>
    simp only [VarEnv.lookup?, List.find?] at hx
    cases hx
    exact absurd hQ (by decide)

end LeanNative.Proofs.Passes.DagStrategy
