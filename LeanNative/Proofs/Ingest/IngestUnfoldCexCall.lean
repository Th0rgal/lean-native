import LeanNative.Semantics.LCNFEval
import LeanNative.Semantics.OmniEval
import LeanNative.Proofs.Ingest.IngestUnfold
import LeanNative.Proofs.Ingest.IngestRel
import LeanNative.Proofs.Ingest.PrimAgree
import LeanNative.Proofs.Ingest.IngestUnfoldHyp

/-!
# Track C (stream C4): untabled external callees are unconstrained by `OracleAgree`

`OracleAgree callees extL extN` relates `extL f` and `extN` only for callees `f` in the `callees` table
(and the `ctor_set*` shims). A non-local `fap g` with `g` outside the table (and not a runtime shim)
is lowered to a call of the mangled symbol `l_g`, which `OracleAgree` leaves free. Concretely, with
`callees = []`:

```
def main : Obj := let x := g; return x     -- g: external, untabled
```

every hypothesis of brief §3 that is defined today holds (`hprog`, `hfrag`, `hmod`, `hor`, `hlow`,
the entry binding; `MangleInjective` on the singleton `[f]` should be trivial), `LCNFEval` runs `main`
(through `fapExt`, `extL g` answering `lean_box 0`), but `OmniEval` of the lowering is impossible,
because `progN.extCall (mangleDeclName "" g)` is `False` while every `ctor_set*` shim is accepted. So `ingest_sound`
needs either every non-local, non-shim `fap` target in `callees`, or `OracleAgree` extended to the
mangled symbol of every non-local callee.
-/

namespace LeanNative.Proofs.Ingest.CexCall

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

def fxC : FVarId := ⟨`x⟩

def callCode : Lean.Compiler.LCNF.Code .impure :=
  .let ⟨fxC, `x, .const `Obj [], .fap `g #[]⟩ (.return fxC)

def declF : Lean.Compiler.LCNF.Decl .impure :=
  { name := `main, levelParams := [], type := .const `Obj [], params := #[], safe := true,
    value := .code callCode, inlineAttr? := none }

def lpC : LProg := { decls := [declF], extCall := fun _ _ h Q => Q (.imm 0) h }

/-- Symbol ingest emits for the untabled callee `g` (`"l_" ++ Name.mangleAux g`; kept symbolic). -/
def symG : String := mangleDeclName "" `g

theorem symG_eq : ∃ u, symG = "l_" ++ u := by
  simp only [symG, mangleDeclName]
  exact ⟨_, rfl⟩

def dNC : LNIR0.Decl :=
  { name := mangleDeclName "" `main, params := [], retTy := .obj, body := .call 0 .obj symG [] (.ret 0),
    recursive := false }

theorem dNC_name : dNC.name = "_lean_main" := by simp [dNC, mangleDeclName]

def extNC : String → List Val → Heap → (Val → Heap → Prop) → Prop := fun sym _ _ _ => sym ≠ symG

def progNC : ProgEnv := { decls := [dNC], extCall := extNC }

def mC : LNIR0.Module := { moduleName := "M", decls := [dNC] }

theorem cexCall_lower : lowerImpureDecl declF "" 16384 [] = .ok dNC := by rfl

theorem cexCall_frag : ∀ d ∈ lpC.decls, DeclInFragment d := by
  intro d hd
  simp only [lpC, List.mem_singleton] at hd
  subst hd
  exact DeclInFragment_iff.mpr ⟨rfl, callCode, rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem cexCall_hmod : ∀ d ∈ lpC.decls, ∃ dN ∈ mC.decls, lowerImpureDecl d "" 16384 [] = .ok dN := by
  intro d hd
  simp only [lpC, List.mem_singleton] at hd
  subst hd
  exact ⟨dNC, by simp [mC], cexCall_lower⟩

theorem ne_symG_of {s : String} (hs : s.toList.take 2 = ['l', 'e']) : s ≠ symG := by
  obtain ⟨u, hu⟩ := symG_eq
  rw [hu]; intro h
  have := congrArg (fun s => s.toList.take 2) h
  simp only [hs] at this
  simp [String.toList_append] at this

theorem cexCall_oracle : OracleAgree [] lpC.extCall progNC.extCall := by
  refine ⟨fun f info hf => by simp at hf, ?_, ?_, ?_, ?_⟩ <;>
    (intros; intro Q _; simp only [progNC, extNC]; apply ne_symG_of; first | decide | simp [String.toList_append])

/-- The source declaration runs under `LCNFEval`. -/
theorem cexCall_lcnf (h : Heap) : LCNFEval lpC [] [] h callCode (fun _ _ => True) := by
  refine .fapExt (vs := []) (Qmid := fun v h' => v = .imm 0 ∧ h' = h) rfl rfl
    (fun ws => PrimAgree.lcnfScalarFap_none_of_match_none rfl ws) rfl ⟨rfl, rfl⟩ ?_
  rintro v hMid ⟨rfl, rfl⟩
  exact .ret (v := .imm 0) (by simp [LEnv.bind, LEnv.lookup?, fvarId_beq_self]) rfl trivial

/-- No `OmniEval` derivation of the lowered body exists (any environment, heap, postcondition). -/
theorem cexCall_omni_stuck (env : VarEnv) (jps : JPEnv) (h : Heap) (Q : Val → Heap → Prop) :
    ¬ OmniEval progNC env jps h dNC.body Q := by
  intro hE
  cases hE with
  | callInternal _ hf _ _ _ =>
    obtain ⟨u, hu⟩ := symG_eq
    simp only [progNC, List.find?_cons, List.find?_nil, dNC_name] at hf
    split at hf
    · rename_i hb
      have h2 := congrArg (fun s => s.toList.take 2) (beq_iff_eq.1 hb)
      rw [hu] at h2; simp [String.toList_append] at h2
    · cases hf
  | callExtern _ _ hx _ => exact hx rfl

/-- Bundled: every hypothesis of brief §3 defined today holds, `LCNFEval` runs `main`, and no
`OmniEval` run of the lowered body exists for any entry environment. -/
theorem cexCall_refutes (h : Heap) :
    progNC.decls = mC.decls ∧ (∀ d ∈ lpC.decls, DeclInFragment d) ∧
    (∀ d ∈ lpC.decls, ∃ dN ∈ mC.decls, lowerImpureDecl d "" 16384 [] = .ok dN) ∧
    OracleAgree [] lpC.extCall progNC.extCall ∧ declF ∈ lpC.decls ∧
    lowerImpureDecl declF "" 16384 [] = .ok dNC ∧ bindL? declF.params.toList [] [] = some [] ∧
    LCNFEval lpC [] [] h callCode (fun _ _ => True) ∧
    ¬ ∃ envN, OmniEval progNC envN [] h dNC.body (fun _ _ => True) :=
  ⟨rfl, cexCall_frag, cexCall_hmod, cexCall_oracle, by simp [lpC], cexCall_lower, rfl, cexCall_lcnf h,
    fun ⟨envN, hE⟩ => cexCall_omni_stuck envN [] h _ hE⟩

/-! ## Gap (b): `hprog`/`hmod` do not pin down which declaration `find?` returns

`hmod` only says each lowered declaration is *somewhere* in `m.decls`, and `OmniEval.callInternal`
takes the *first* `find?` hit. A junk declaration with the callee's mangled name placed earlier
in `m.decls` (with `progN.decls = m.decls`) captures the call:

```
def h (p : Obj) : Obj := return p
def main (p : Obj) : Obj := let x := h p; return x
m.decls = [junk "l_h" (no params), main', h']
```

`LCNFEval` runs `main` through `fapLocal`, but the lowered `call l_h [p]` resolves to `junk`, whose
parameter list does not bind one argument, so `OmniEval` is stuck. Fix: require
`m.decls.find? (·.name == mangleDeclName pkgPfx d.name) = some dN` for the lowered `dN`
(or `m.decls = lowered lp.decls`), together with `MangleInjective`. -/

def pP : Lean.Compiler.LCNF.Param .impure := ⟨⟨`p⟩, `p, .const `Obj [], false⟩

def codeM : Lean.Compiler.LCNF.Code .impure :=
  .let ⟨fxC, `x, .const `Obj [], .fap `h #[.fvar ⟨`p⟩]⟩ (.return fxC)

def declM : Lean.Compiler.LCNF.Decl .impure :=
  { name := `main, levelParams := [], type := .const `Obj [], params := #[pP], safe := true,
    value := .code codeM, inlineAttr? := none }

def codeH : Lean.Compiler.LCNF.Code .impure := .return ⟨`p⟩

def declH : Lean.Compiler.LCNF.Decl .impure :=
  { name := `h, levelParams := [], type := .const `Obj [], params := #[pP], safe := true,
    value := .code codeH, inlineAttr? := none }

def symH : String := mangleDeclName "" `h

def lpB : LProg := { decls := [declM, declH], extCall := fun _ _ _ _ => False }

def dNM : LNIR0.Decl :=
  { name := mangleDeclName "" `main, params := [{ id := 0, name := (`p : Lean.Name).toString, ty := .obj, borrow := false }],
    retTy := .obj, body := .call 1 .obj symH [0] (.ret 1), recursive := false }

def dNH : LNIR0.Decl :=
  { name := symH, params := [{ id := 0, name := (`p : Lean.Name).toString, ty := .obj, borrow := false }],
    retTy := .obj, body := .ret 0, recursive := false }

def junk : LNIR0.Decl := { name := symH, params := [], retTy := .obj, body := .ret 0, recursive := false }

def mB : LNIR0.Module := { moduleName := "M", decls := [junk, dNM, dNH] }

def progNB : ProgEnv := { decls := mB.decls, extCall := fun _ _ _ _ => True }

theorem cexB_lowerM : lowerImpureDecl declM "" 16384 [] = .ok dNM := by rfl
theorem cexB_lowerH : lowerImpureDecl declH "" 16384 [] = .ok dNH := by rfl

theorem cexB_frag : ∀ d ∈ lpB.decls, DeclInFragment d := by
  intro d hd
  simp only [lpB, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl
  · exact DeclInFragment_iff.mpr ⟨rfl, codeM, rfl, by decide, by decide, by decide, by decide, by decide⟩
  · exact DeclInFragment_iff.mpr ⟨rfl, codeH, rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem cexB_hmod : ∀ d ∈ lpB.decls, ∃ dN ∈ mB.decls, lowerImpureDecl d "" 16384 [] = .ok dN := by
  intro d hd
  simp only [lpB, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl
  · exact ⟨dNM, by simp [mB], cexB_lowerM⟩
  · exact ⟨dNH, by simp [mB], cexB_lowerH⟩

theorem cexB_oracle : OracleAgree [] lpB.extCall progNB.extCall := by
  refine ⟨fun f info hf => by simp at hf, ?_, ?_, ?_, ?_⟩ <;> (intros; intro Q _; trivial)

theorem cexB_lcnf (h : Heap) :
    LCNFEval lpB [(⟨`p⟩, .imm 0)] [] h codeM (fun _ _ => True) := by
  refine .fapLocal (vs := [.imm 0]) (dd := declH) (body := codeH) (ρ' := [(⟨`p⟩, .imm 0)])
    (Qmid := fun v h' => v = .imm 0 ∧ h' = h) rfl rfl
    (fun ws => PrimAgree.lcnfScalarFap_none_of_match_none rfl ws) rfl rfl rfl ?_ ?_
  · exact .ret (v := .imm 0) (by simp [LEnv.lookup?, fvarId_beq_self]) rfl ⟨rfl, rfl⟩
  · rintro v hMid ⟨rfl, rfl⟩
    exact .ret (v := .imm 0) (by simp [LEnv.bind, LEnv.lookup?, fvarId_beq_self]) rfl trivial

theorem cexB_omni_stuck (env : VarEnv) (jps : JPEnv) (h : Heap) (Q : Val → Heap → Prop) :
    ¬ OmniEval progNB env jps h dNM.body Q := by
  intro hE
  cases hE with
  | callInternal ha hf hb _ _ =>
    simp only [progNB, mB, List.find?_cons, beq_self_eq_true, junk, Option.some.injEq] at hf
    subst hf
    simp only [List.mapM_cons, List.mapM_nil] at ha
    revert hb; revert ha
    cases env.lookup? 0 <;> simp
    rintro rfl
    simp [bindParamList]
  | callExtern _ hf _ _ => simp [progNB, mB, junk] at hf

theorem cexB_refutes (h : Heap) :
    progNB.decls = mB.decls ∧ (∀ d ∈ lpB.decls, DeclInFragment d) ∧
    (∀ d ∈ lpB.decls, ∃ dN ∈ mB.decls, lowerImpureDecl d "" 16384 [] = .ok dN) ∧
    OracleAgree [] lpB.extCall progNB.extCall ∧ declM ∈ lpB.decls ∧
    lowerImpureDecl declM "" 16384 [] = .ok dNM ∧
    bindL? declM.params.toList [.imm 0] [] = some [(⟨`p⟩, .imm 0)] ∧
    LCNFEval lpB [(⟨`p⟩, .imm 0)] [] h codeM (fun _ _ => True) ∧
    ¬ ∃ envN, OmniEval progNB envN [] h dNM.body (fun _ _ => True) :=
  ⟨rfl, cexB_frag, cexB_hmod, cexB_oracle, by simp [lpB], cexB_lowerM, rfl, cexB_lcnf h,
    fun ⟨envN, hE⟩ => cexB_omni_stuck envN [] h _ hE⟩

/-! ## Both counterexamples are rejected by the amended (checked) hypotheses (brief §3 amendment) -/

/-- Gap (a): `main` calls the untabled non-local `g`, so `CalleesCovered` rejects it. -/
theorem cexCall_not_covered : CalleesCovered lpC.decls [] declF = false := by decide

/-- Gap (b): ingest's own output for `lpB` is `[main', h']`, not the junk-prefixed `mB`. -/
theorem cexB_ingestDecls : ingestDecls "" [] lpB.decls = .ok [dNM, dNH] := by
  have hf : lpB.decls.filter (fun d => !d.params.isEmpty) = [declM, declH] := rfl
  simp only [ingestDecls, hf, List.mapM_cons, List.mapM_nil, cexB_lowerM, cexB_lowerH]
  rfl

theorem cexB_rejected : ingestDecls "" [] lpB.decls ≠ .ok mB.decls := by
  rw [cexB_ingestDecls]; intro h
  have := congrArg (fun r : Except String (List LNIR0.Decl) =>
    match r with | .ok l => l.length | .error _ => 0) h
  simp [mB] at this

/-- Positive witness: the honest module `[main', h']` passes `CalleesCovered` for both decls. -/
theorem cexB_covered : CalleesCovered lpB.decls [] declM = true ∧ CalleesCovered lpB.decls [] declH = true := by
  constructor <;> decide

/-! ## Tabled local callees are accepted (Thomas's decision (3), 15:42)

Real ingest also tables local callees (`calleeInfo?` with `sym = mangleDeclName pkgPfx fn`). The amended
checks accept them: `CalleesCovered` asks `localTabledOK` (the entry is `d`'s own signature) and
`MangleInjective` asks the call symbol to be the local's own mangled name. Witness: the self-recursive
`def main (p : Obj) : Obj := let x := main p; return x` with `main` tabled exactly as real ingest tables it.
The tabled lowering is *identical* to the untabled internal-call lowering (`tabledLocal_lower_same`). -/

def codeR : Lean.Compiler.LCNF.Code .impure :=
  .let ⟨fxC, `x, .const `Obj [], .fap `main #[.fvar ⟨`p⟩]⟩ (.return fxC)

def declR : Lean.Compiler.LCNF.Decl .impure :=
  { name := `main, levelParams := [], type := .const `Obj [], params := #[pP], safe := true,
    value := .code codeR, inlineAttr? := none }

/-- The entry `calleeInfo? "" [`main] `main` computes (not extern, `sym = mangleDeclName "" `main`). -/
def infoR : CalleeInfo :=
  { sym := "_lean_main", keep := [true], params := [.obj], retTy := .obj, arity := 1, isExtern := false }

def calleesR : List (Lean.Name × CalleeInfo) := [(`main, infoR)]

theorem infoR_sym : infoR.sym = mangleDeclName "" `main := by simp [infoR, mangleDeclName]

theorem tabledLocal_frag : DeclInFragment declR :=
  DeclInFragment_iff.mpr ⟨rfl, codeR, rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem tabledLocal_covered : CalleesCovered [declR] calleesR declR = true := by decide

theorem tabledLocal_mangleInjective : MangleInjective "" ([declR].map (·.name)) calleesR = true := by
  decide

theorem tabledLocal_lower_same :
    lowerImpureDecl declR "" 16384 calleesR = lowerImpureDecl declR "" 16384 [] := by rfl

/-- A tabled local with a *foreign* symbol is rejected by `MangleInjective` (its call would leave the module). -/
theorem tabledLocal_foreign_rejected :
    MangleInjective "" ([declR].map (·.name)) [(`main, { infoR with sym := "foreign_main" })] = false := by
  decide

/-- A tabled local whose entry is not its own signature (`keep` drops the argument) is rejected. -/
theorem tabledLocal_badKeep_rejected :
    CalleesCovered [declR] [(`main, { infoR with keep := [false] })] declR = false := by decide

end LeanNative.Proofs.Ingest.CexCall
