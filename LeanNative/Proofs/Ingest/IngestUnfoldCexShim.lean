import LeanNative.Proofs.Ingest.IngestUnfoldCexWorld

/-!
# Track C (stream C4): an untabled local declaration with a runtime-shim name (checked counterexample)

```
def Nat.add (a b : Obj) : Obj := return a
def main (y : Obj) : Obj := let r := Nat.add y y; return r
```

`calleeCoveredB` accepts the local `Nat.add` (C2's `shimName_local_covered`) and the program is in
`ProgInFragment`; LCNF runs the local body and returns `y`. Ingest lowers the untabled two-argument
`Nat.add` call to the runtime shim `lean_native_rt_nat_add` (`matchRuntimeShimFap?` matches the name before
the module's own declarations), which `OracleAgree` leaves free: with a shim oracle that answers `box 0`
the lowering returns `.imm 0`. `progSimFrag`'s shim-name clause rejects the program.
-/

namespace LeanNative.Proofs.Ingest.CexShim

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure
open LeanNative.Proofs.Ingest.CexWorld (fx fy fr tObj pX pY)

def fa : FVarId := ⟨`a⟩
def fb : FVarId := ⟨`b⟩
def pA : Lean.Compiler.LCNF.Param .impure := ⟨fa, `a, tObj, false⟩
def pB : Lean.Compiler.LCNF.Param .impure := ⟨fb, `b, tObj, false⟩

def declAdd : Lean.Compiler.LCNF.Decl .impure :=
  { name := `Nat.add, levelParams := [], type := .forallE `a tObj (.forallE `b tObj tObj .default) .default,
    params := #[pA, pB], safe := true, value := .code (.return fa), inlineAttr? := none }

def codeM : Lean.Compiler.LCNF.Code .impure :=
  .let ⟨fr, `r, tObj, .fap `Nat.add #[.fvar fy, .fvar fy]⟩ (.return fr)

def declM : Lean.Compiler.LCNF.Decl .impure :=
  { name := `main, levelParams := [], type := .forallE `y tObj tObj .default,
    params := #[pY], safe := true, value := .code codeM, inlineAttr? := none }

def dNAdd : LNIR0.Decl :=
  { name := mangleDeclName "" `Nat.add,
    params := [{ id := 0, name := (`a : Lean.Name).toString, ty := .obj, borrow := false },
               { id := 1, name := (`b : Lean.Name).toString, ty := .obj, borrow := false }],
    retTy := .obj, body := .ret 0, recursive := false }

def dNM : LNIR0.Decl :=
  { name := mangleDeclName "" `main,
    params := [{ id := 0, name := (`y : Lean.Name).toString, ty := .obj, borrow := false }], retTy := .obj,
    body := .call 1 .obj "lean_native_rt_nat_add" [0, 0] (.ret 1), recursive := false }

/-- The shim oracle: `lean_native_rt_nat_add` on two arguments answers `box 0`; everything else is
    unconstrained. -/
def extN (s : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  s = "lean_native_rt_nat_add" → args.length = 2 → Q (.imm 0) h

def lpS : LProg := { decls := [declAdd, declM], extCall := fun _ _ _ _ => False }
def progNS : ProgEnv := { decls := [dNAdd, dNM], extCall := extN }

theorem add_lower : lowerImpureDecl declAdd "" 16384 [] = .ok dNAdd := by rfl
theorem m_lower : lowerImpureDecl declM "" 16384 [] = .ok dNM := by rfl

theorem s_ingest : ingestDecls "" [] lpS.decls = .ok progNS.decls := by
  simp only [ingestDecls, lpS, progNS]
  have hf : [declAdd, declM].filter (fun d => !d.params.isEmpty) = [declAdd, declM] := rfl
  rw [hf, List.mapM_cons, add_lower, List.mapM_cons, m_lower]; rfl

theorem s_progFrag : ProgInFragment lpS [] = true := by decide

theorem s_progSimFrag_rejected : progSimFrag lpS [] = false := by decide

theorem extN_other {s : String} (hs : s ≠ "lean_native_rt_nat_add") (args : List Val) (h : Heap)
    (Q : Val → Heap → Prop) : extN s args h Q := fun he _ => absurd he hs

theorem s_oracle : OracleAgree [] lpS.extCall progNS.extCall := by
  refine ⟨fun f info hf => by simp at hf, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ Q _; exact (fun he _ => absurd he (by decide))
  · intro _ _ _ _ Q _; exact (fun he _ => absurd he (by decide))
  · intro _ _ _ s _ hs Q _
    rcases hs with rfl | rfl | rfl | rfl <;> exact (fun he _ => absurd he (by decide))
  · intro _ _ _ Q _; exact (fun he _ => absurd he (by decide))

theorem sset_ne {ty : Lean.Expr} {shim : String} {sw : ScalarTy} (hsh : ssetShim? ty = .ok (shim, sw)) :
    shim ∈ CexWorld.shimNames := by
  unfold ssetShim? at hsh
  cases hc : classifyImpureType? ty with
  | error e => simp [hc, bind, Except.bind] at hsh
  | ok t =>
    simp only [hc, bind, Except.bind] at hsh
    split at hsh <;> simp only [Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at hsh <;>
      (obtain ⟨rfl, -⟩ := hsh; simp [CexWorld.shimNames])

theorem shimNames_ne : ∀ s ∈ CexWorld.shimNames, s ≠ "lean_native_rt_nat_add" := by decide

theorem s_shim : ShimAgree progNS := by
  refine ⟨?_, fun _ _ _ _ _ _ _ _ => (fun he _ => absurd he (by decide)),
    fun _ _ _ _ _ _ _ _ _ _ _ _ => (fun he _ => absurd he (by decide)), ?_,
    fun _ _ _ _ _ _ _ => (fun he _ => absurd he (by decide))⟩
  · intro s hs
    have hpre : s ∈ CexWorld.shimNames := by
      rcases hs with rfl | rfl | rfl | ⟨ty, sw, hsh⟩
      · simp [CexWorld.shimNames]
      · simp [CexWorld.shimNames]
      · simp [CexWorld.shimNames]
      · exact sset_ne hsh
    rw [List.find?_eq_none]
    intro d hd he
    have hn : d.name ∉ CexWorld.shimNames := by
      simp only [progNS, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl <;> decide +kernel
    exact hn ((beq_iff_eq.1 he) ▸ hpre)
  · intro ty shim sw _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ _
    exact fun he _ => absurd he (shimNames_ne _ (sset_ne hsh))

theorem m_omni_wrong (env : VarEnv) (h : Heap) (henv : env.lookup? 0 = some (.imm 7)) :
    ¬ OmniEval progNS env [] h dNM.body (fun v _ => v = .imm 7) := by
  intro hE
  cases hE with
  | callInternal _ hfn _ _ _ =>
    have : progNS.decls.find? (·.name == "lean_native_rt_nat_add") = none := by
      rw [List.find?_eq_none]
      intro d hd he
      simp only [progNS, List.mem_cons, List.mem_nil_iff, or_false] at hd
      have hn : d.name ≠ "lean_native_rt_nat_add" := by rcases hd with rfl | rfl <;> decide +kernel
      exact hn (beq_iff_eq.1 he)
    rw [this] at hfn; cases hfn
  | callExtern hargs _ hext hK =>
    simp only [List.mapM_cons, List.mapM_nil, henv] at hargs
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hargs
    subst hargs
    have hq := hext rfl rfl
    have hr := hK _ _ hq
    cases hr with
    | ret hx _ hQ =>
      rw [venv_lookup_bind_self] at hx
      cases hx
      simp at hQ

/-- Every hypothesis of `ingest_sound_final` but `progSimFrag` holds for `main` (`MangleInjective` also holds
    but is not kernel-decidable, `Name.mangleAux` being opaque; the failure does not use it), and its
    conclusion fails. -/
theorem refutes (h : Heap) :
    ProgInFragment lpS [] = true ∧ ExtResultsConform [] lpS.extCall ∧
    OracleAgree [] lpS.extCall progNS.extCall ∧ ShimAgree progNS ∧
    ingestDecls "" [] lpS.decls = .ok progNS.decls ∧
    declM ∈ lpS.decls ∧ lowerImpureDecl declM "" 16384 [] = .ok dNM ∧ declM.value = .code codeM ∧
    InputsConform declM [.imm 7] {} ∧ bindL? declM.params.toList [.imm 7] [] = some [(fy, .imm 7)] ∧
    LCNFEval lpS [(fy, .imm 7)] [] h codeM (fun v _ => v = .imm 7) ∧
    progSimFrag lpS [] = false ∧
    ¬ ∃ envN, bindParamList dNM.params [.imm 7] [] = some envN ∧
      OmniEval progNS envN [] h dNM.body (fun v _ => v = .imm 7) := by
  refine ⟨s_progFrag, fun _ _ ht => by simp [tabled] at ht, s_oracle, s_shim, s_ingest,
    by simp [lpS], m_lower, rfl, ⟨by decide, rfl⟩, by rfl, ?_, s_progSimFrag_rejected, ?_⟩
  · refine .fapLocal (dd := declAdd) (body := .return fa) (vs := [.imm 7, .imm 7])
      (ρ' := [(fb, .imm 7), (fa, .imm 7)]) (Qmid := fun v _ => v = .imm 7) rfl (by rfl) ?_ (by rfl) rfl (by rfl)
      (.ret (by rfl) rfl rfl) ?_
    · intro ws; rfl
    · intro v hMid hv; subst hv
      exact .ret (by rfl) rfl rfl
  · rintro ⟨envN, hb, hE⟩
    simp only [dNM, bindParamList, Option.some.injEq] at hb
    subst hb
    exact m_omni_wrong _ h rfl hE

end LeanNative.Proofs.Ingest.CexShim
