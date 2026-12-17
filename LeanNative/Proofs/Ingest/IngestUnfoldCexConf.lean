import LeanNative.Semantics.LCNFEval
import LeanNative.Semantics.OmniEval
import LeanNative.Proofs.Ingest.IngestUnfold
import LeanNative.Proofs.Ingest.IngestRel
import LeanNative.Proofs.Ingest.IngestUnfoldHyp

/-!
# Track C (stream C4): `ingest_sound` needs conforming entry arguments

Brief §3 quantifies over *all* `args : List Val`. `ingest` lowers `cases x` by the declared type of `x`
(scalar: word-literal alternatives), while `LCNFEval.cases` dispatches on `valTag` of whatever value `x`
holds. An ill-typed argument therefore separates them, even for a declaration in C1's *typed*
`DeclInFragment` and with every amended hypothesis (§3 amendment) satisfied:

```
def main (x : UInt8) : UInt8 := cases x | C(cidx 0) => return x      -- called with args = [lean_box 0]
```

`LCNFEval` takes the alternative (`valTag (.imm 0) = 0`) and returns; the lowering
`cases 0 [litAlt (.word .i8 0) (ret 0)] none` is stuck (`.imm 0` is not the word `0`, no default).

So the statement needs a *value-conformity* precondition on `args` (each argument conforms to its
parameter's class: words of the right width for scalar parameters, `ptr`/`imm` for objects, `unit` for
`lcVoid`), and, for `oproj` results, on the initial heap's object fields. This is an input typing
precondition, not an oracle or trust assumption; it is what C1's `LCNFConform` invariant is meant to
provide at entry.
-/

namespace LeanNative.Proofs.Ingest.CexConf

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

def fx : FVarId := ⟨`x⟩
def ciC : Lean.Compiler.LCNF.CtorInfo := { name := `C, cidx := 0, size := 0, usize := 0, ssize := 0 }
def pX : Lean.Compiler.LCNF.Param .impure := ⟨fx, `x, .const `UInt8 [], false⟩

def codeA : Lean.Compiler.LCNF.Code .impure :=
  .cases ⟨`T, .const `UInt8 [], fx, #[.ctorAlt ciC (.return fx)]⟩

def declA : Lean.Compiler.LCNF.Decl .impure :=
  { name := `main, levelParams := [], type := .forallE `x (.const `UInt8 []) (.const `UInt8 []) .default,
    params := #[pX], safe := true, value := .code codeA, inlineAttr? := none }

def dNA : LNIR0.Decl :=
  { name := mangleDeclName "" `main,
    params := [{ id := 0, name := (`x : Lean.Name).toString, ty := .scalar .i8, borrow := false }],
    retTy := .scalar .i8, body := .cases 0 [.litAlt (.word .i8 (BitVec.ofNat 64 0)) (.ret 0)] none,
    recursive := false }

def lpA : LProg := { decls := [declA], extCall := fun _ _ _ _ => False }
def mA : LNIR0.Module := { moduleName := "M", decls := [dNA] }
def progNA : ProgEnv := { decls := mA.decls, extCall := fun _ _ _ _ => True }

theorem cexA_lower : lowerImpureDecl declA "" 16384 [] = .ok dNA := by rfl

theorem cexA_frag : DeclInFragment declA := by unfold DeclInFragment; decide

theorem cexA_covered : CalleesCovered lpA.decls [] declA = true := by decide

theorem cexA_ingest : ingestDecls "" [] lpA.decls = .ok mA.decls := by
  have hf : lpA.decls.filter (fun d => !d.params.isEmpty) = [declA] := rfl
  simp only [ingestDecls, hf, List.mapM_cons, List.mapM_nil, cexA_lower]
  rfl

theorem cexA_sym : MangleInjective "" (lpA.decls.map (·.name)) [] = true := by decide

theorem cexA_oracle : OracleAgree [] lpA.extCall progNA.extCall := by
  refine ⟨fun f info hf => by simp at hf, ?_, ?_, ?_, ?_⟩ <;> (intros; intro Q _; trivial)

theorem cexA_bind : bindL? declA.params.toList [.imm 0] [] = some [(fx, .imm 0)] := rfl

theorem cexA_lcnf (h : Heap) : LCNFEval lpA [(fx, .imm 0)] [] h codeA (fun _ _ => True) := by
  refine .cases (v := .imm 0) (t := 0) (body := .return fx) (by simp [LEnv.lookup?, fvarId_beq_self]) rfl rfl ?_
  exact .ret (v := .imm 0) (by simp [LEnv.lookup?, fvarId_beq_self]) rfl trivial

theorem cexA_omni_stuck (h : Heap) (Q : Val → Heap → Prop) :
    ¬ ∃ envN, bindParamList dNA.params (eraseWorld declA.params.toList [.imm 0]) [] = some envN ∧
      OmniEval progNA envN [] h dNA.body Q := by
  rintro ⟨envN, hb, hE⟩
  have hb' : bindParamList dNA.params (eraseWorld declA.params.toList [.imm 0]) [] = some [(0, .imm 0)] := by
    rfl
  rw [hb'] at hb
  cases hb
  cases hE with
  | cases hs hm _ =>
    simp [VarEnv.lookup?] at hs
    subst hs
    have hne : (Val.word ScalarTy.i8 (ScalarTy.i8.clamp (ScalarTy.i8.clamp 0#64)) == Val.imm 0) = false := by decide
    simp [matchCases, LNIR0.Lit.normalized, evalLit, hne] at hm

/-- Bundled: typed fragment, every amended §3 hypothesis, a successful `LCNFEval` run, and no `OmniEval`
    run of the lowering, for the ill-typed argument `lean_box 0` to a `UInt8` parameter. -/
theorem cexA_refutes (h : Heap) :
    progNA.decls = mA.decls ∧ (∀ d ∈ lpA.decls, DeclInFragment d) ∧
    (∀ d ∈ lpA.decls, CalleesCovered lpA.decls [] d = true) ∧
    ingestDecls "" [] lpA.decls = .ok mA.decls ∧ MangleInjective "" (lpA.decls.map (·.name)) [] = true ∧
    OracleAgree [] lpA.extCall progNA.extCall ∧ declA ∈ lpA.decls ∧
    lowerImpureDecl declA "" 16384 [] = .ok dNA ∧
    bindL? declA.params.toList [.imm 0] [] = some [(fx, .imm 0)] ∧
    LCNFEval lpA [(fx, .imm 0)] [] h (codeOf declA) (fun _ _ => True) ∧
    ¬ ∃ envN, bindParamList dNA.params (eraseWorld declA.params.toList [.imm 0]) [] = some envN ∧
      OmniEval progNA envN [] h dNA.body (fun _ _ => True) := by
  refine ⟨rfl, ?_, ?_, cexA_ingest, cexA_sym, cexA_oracle, by simp [lpA], cexA_lower, cexA_bind,
    cexA_lcnf h, cexA_omni_stuck h _⟩
  · intro d hd; simp only [lpA, List.mem_singleton] at hd; subst hd; exact cexA_frag
  · intro d hd; simp only [lpA, List.mem_singleton] at hd; subst hd; exact cexA_covered

/-- With the conforming argument `.word .i8 0` the lowering runs (positive witness). -/
theorem cexA_conforming_ok (h : Heap) :
    OmniEval progNA [(0, .word .i8 0)] [] h dNA.body (fun _ _ => True) := by
  refine .cases (scrutVal := .word .i8 0) (by rfl) (by rfl) ?_
  exact .ret (v := .word .i8 0) (by rfl) rfl trivial

end LeanNative.Proofs.Ingest.CexConf
