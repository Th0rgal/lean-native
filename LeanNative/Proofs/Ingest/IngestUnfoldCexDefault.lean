import LeanNative.Proofs.Ingest.IngestUnfoldCases

/-!
# Track C (stream C4): two `default` alternatives (checked counterexample for `singleDefault`)

```
def main (x : Obj) : Obj := cases x | _ => return x | _ => (let y := ◾; return y)
```

`LCNFEval.selectAlt` takes the *first* `default` (`return x`), ingest's `lowerAlts` keeps the *last*
(`let y := lean_box 0; return y`). With `x = lean_box 5`, LCNF returns `.imm 5` and the lowering returns
`.imm 0`. The declaration is in C1's typed `DeclInFragment`, satisfies `CalleesCovered`, ingest's own module,
`MangleInjective`, `OracleAgree`, `InputsConform`; only `singleDefault` rejects it.
-/

namespace LeanNative.Proofs.Ingest.CexDefault

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

def fx : FVarId := ⟨`x⟩
def fy : FVarId := ⟨`y⟩
def pX : Lean.Compiler.LCNF.Param .impure := ⟨fx, `x, .const `Obj [], false⟩

def codeD : Lean.Compiler.LCNF.Code .impure :=
  .cases ⟨`T, .const `Obj [], fx,
    #[.default (.return fx), .default (.let ⟨fy, `y, .const `Obj [], .erased⟩ (.return fy))]⟩

def declD : Lean.Compiler.LCNF.Decl .impure :=
  { name := `main, levelParams := [], type := .forallE `x (.const `Obj []) (.const `Obj []) .default,
    params := #[pX], safe := true, value := .code codeD, inlineAttr? := none }

def dND : LNIR0.Decl :=
  { name := mangleDeclName "" `main,
    params := [{ id := 0, name := (`x : Lean.Name).toString, ty := .obj, borrow := false }],
    retTy := .obj, body := .cases 0 [] (some (.letLit 1 .obj (.imm 0) (.ret 1))), recursive := false }

def lpD : LProg := { decls := [declD], extCall := fun _ _ _ _ => False }
def mD : LNIR0.Module := { moduleName := "M", decls := [dND] }
def progND : ProgEnv := { decls := mD.decls, extCall := fun _ _ _ _ => True }

theorem cexD_lower : lowerImpureDecl declD "" 16384 [] = .ok dND := by rfl

theorem cexD_frag : DeclInFragment declD := by unfold DeclInFragment; decide

theorem cexD_covered : CalleesCovered lpD.decls [] declD = true := by decide

theorem cexD_ingest : ingestDecls "" [] lpD.decls = .ok mD.decls := by
  simp only [ingestDecls, lpD, mD]
  have hf : [declD].filter (fun d => !d.params.isEmpty) = [declD] := rfl
  rw [hf, List.mapM_cons, cexD_lower]; rfl

theorem cexD_sym : MangleInjective "" (lpD.decls.map (·.name)) [] = true := by decide

theorem cexD_oracle : OracleAgree [] lpD.extCall progND.extCall := by
  refine ⟨fun f info hf => by simp at hf, ?_, ?_, ?_, ?_⟩ <;> (intros; intro Q _; trivial)

theorem cexD_inputs : InputsConform declD [.imm 5] {} := ⟨by decide, rfl⟩

theorem cexD_lcnf (h : Heap) :
    LCNFEval lpD [(fx, .imm 5)] [] h codeD (fun v _ => v = .imm 5) :=
  .cases (v := .imm 5) (t := 5) (by rfl) rfl rfl (.ret (by rfl) rfl rfl)

theorem cexD_omni_wrong (env : VarEnv) (h : Heap) (henv : env.lookup? 0 = some (.imm 5)) :
    ¬ OmniEval progND env [] h dND.body (fun v _ => v = .imm 5) := by
  intro hE
  cases hE with
  | cases hs hm hb =>
    rw [henv] at hs; cases hs
    simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    cases hb with
    | letLit hk =>
      cases hk with
      | ret hx _ hQ =>
        rw [venv_lookup_bind_self] at hx
        cases hx
        simp [evalLit] at hQ

/-- The counterexample: everything but `singleDefault` holds, and the lowering cannot reach LCNF's result. -/
theorem cexD_refutes (h : Heap) :
    progND.decls = mD.decls ∧ (∀ d ∈ lpD.decls, DeclInFragment d) ∧
    (∀ d ∈ lpD.decls, CalleesCovered lpD.decls [] d = true) ∧
    ingestDecls "" [] lpD.decls = .ok mD.decls ∧ MangleInjective "" (lpD.decls.map (·.name)) [] = true ∧
    OracleAgree [] lpD.extCall progND.extCall ∧ InputsConform declD [.imm 5] {} ∧
    lowerImpureDecl declD "" 16384 [] = .ok dND ∧
    bindL? declD.params.toList [.imm 5] [] = some [(fx, .imm 5)] ∧
    LCNFEval lpD [(fx, .imm 5)] [] h codeD (fun v _ => v = .imm 5) ∧
    ¬ ∃ envN, bindParamList dND.params [.imm 5] [] = some envN ∧
      OmniEval progND envN [] h dND.body (fun v _ => v = .imm 5) := by
  refine ⟨rfl, ?_, ?_, cexD_ingest, cexD_sym, cexD_oracle, cexD_inputs, cexD_lower, by rfl, cexD_lcnf h, ?_⟩
  · intro d hd; simp only [lpD, List.mem_singleton] at hd; subst hd; exact cexD_frag
  · intro d hd; simp only [lpD, List.mem_singleton] at hd; subst hd; exact cexD_covered
  · rintro ⟨envN, hb, hE⟩
    simp only [dND, bindParamList, Option.some.injEq] at hb
    subst hb
    exact cexD_omni_wrong _ h rfl hE

theorem cexD_rejected : singleDefault 16384 codeD = false := by decide

end LeanNative.Proofs.Ingest.CexDefault
