import LeanNative.Semantics.LCNFEval
import LeanNative.Semantics.OmniEval
import LeanNative.Proofs.Ingest.IngestUnfold

/-!
# Track C (stream C4): an `InFragment` program that `ingest` mis-lowers (untyped `cases` scrutinee)

`LCNFEval` is untyped: an argument-free `fvar` copy binds the source value whatever the declared type
of the destination. `ingest` lowers `cases x` by the *declared* type of `x`: a scalar scrutinee gets
word-literal alternatives (`litAlt`), an object scrutinee constructor alternatives. So

```
let y : Obj := 0          -- lit (.nat 0): y = lean_box 0 = .imm 0
let x : UInt8 := y        -- fvar y #[]  : x = .imm 0 (untyped copy)
cases x | C(cidx 0) => return y
```

is in `InFragment`, evaluates under `LCNFEval` (tag of `.imm 0` is `0`, the alternative is taken), but its
lowering `cases 1 [litAlt (.word .i8 0) (ret 0)] none` is stuck in `OmniEval` (`.imm 0` is not the
word `0`, and there is no default). Hence `ingest_sound` as stated in brief §3 fails on this program;
the fragment (or `LCNFEval.fvarCopy`/`cases`) needs a checked typing side condition.
-/

namespace LeanNative.Proofs.Ingest.Cex

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

def fy : FVarId := ⟨`y⟩
def fx : FVarId := ⟨`x⟩
def ciC : Lean.Compiler.LCNF.CtorInfo := { name := `C, cidx := 0, size := 0, usize := 0, ssize := 0 }

def cexCode : Lean.Compiler.LCNF.Code .impure :=
  .let ⟨fy, `y, .const `Obj [], .lit (.nat 0)⟩ <|
  .let ⟨fx, `x, .const `UInt8 [], .fvar fy #[]⟩ <|
  .cases ⟨`T, .const `Obj [], fx, #[.ctorAlt ciC (.return fy)]⟩

theorem cex_inFragment : InFragment cexCode = true := by decide

/-- The source program runs (to `lean_box 0`) under `LCNFEval`. -/
theorem cex_lcnf (prog : LProg) (h : Heap) :
    LCNFEval prog [] [] h cexCode (fun v _ => v = .imm 0) := by
  refine .lit (v := .imm 0) rfl (by decide) ?_
  refine .fvarCopy (v := .imm 0) rfl (by decide) rfl ?_
  refine .cases (v := .imm 0) (t := 0) (body := .return fy) (by decide) rfl rfl ?_
  exact .ret (v := .imm 0) (by decide) rfl rfl

/-- The lowering, computed. -/
theorem cex_lower (pfx : String) (cs : List (Lean.Name × CalleeInfo)) :
    lowerImpureCode 16384 { pkgPfx := pfx, callees := cs } cexCode =
      .ok (.letLit 0 .obj (.imm 0) (.letOp 1 (.scalar .i8) .copy [0]
            (.cases 1 [.litAlt (.word .i8 (BitVec.ofNat 64 0)) (.ret 0)] none)),
           { vars := [(fx, 1, .scalar .i8), (fy, 0, .obj)], nextVar := 2, pkgPfx := pfx, callees := cs }) := by
  rfl

/-- The lowering has no `OmniEval` derivation, from any environment and heap, for any postcondition. -/
theorem cex_omni_stuck (progN : ProgEnv) (env : VarEnv) (jps : JPEnv) (h : Heap) (Q : Val → Heap → Prop) :
    ¬ OmniEval progN env jps h
        (.letLit 0 .obj (.imm 0) (.letOp 1 (.scalar .i8) .copy [0]
          (.cases 1 [.litAlt (.word .i8 (BitVec.ofNat 64 0)) (.ret 0)] none))) Q := by
  intro hE
  cases hE with
  | letLit hE =>
    cases hE with
    | letOp hargs hop hE =>
      simp [VarEnv.lookup?, VarEnv.bind, evalLit] at hargs
      subst hargs
      simp [evalPrimOp, valWellFormed] at hop
      subst hop
      cases hE with
      | cases hs hm _ =>
        simp [VarEnv.lookup?, VarEnv.bind] at hs
        subst hs
        have hne : (Val.word ScalarTy.i8 (ScalarTy.i8.clamp (ScalarTy.i8.clamp 0#64)) == Val.imm 0) = false := by
          decide
        simp [matchCases, LNIR0.Lit.normalized, evalLit, hne] at hm

/-! ## Second gap: `Bool` constructors are lowered by name, evaluated by `cidx`

`LCNFEval.ctorBool` binds `.word .i8 cidx`; `ingest` emits `0`/`1` from the constructor *name*. A
`CtorInfo` named `Bool.false` with `cidx = 1` (nothing in `InFragment` relates the two) separates them:
the source returns the word `1`, the lowering the word `0`. -/

def ciBadFalse : Lean.Compiler.LCNF.CtorInfo :=
  { name := ``Bool.false, cidx := 1, size := 0, usize := 0, ssize := 0 }

def cexBool : Lean.Compiler.LCNF.Code .impure :=
  .let ⟨fx, `x, .const ``Bool [], .ctor ciBadFalse #[]⟩ (.return fx)

theorem cexBool_inFragment : InFragment cexBool = true := by decide

theorem cexBool_lcnf (prog : LProg) (h : Heap) :
    LCNFEval prog [] [] h cexBool (fun v _ => v = .word .i8 1#64) := by
  refine .ctorBool rfl (by decide) ?_
  exact .ret (v := .word .i8 (BitVec.ofNat 64 1)) (by decide) rfl rfl

theorem cexBool_lower (pfx : String) (cs : List (Lean.Name × CalleeInfo)) :
    lowerImpureCode 16384 { pkgPfx := pfx, callees := cs } cexBool =
      .ok (.letLit 0 (.scalar .i8) (.word .i8 0#64) (.ret 0),
           { vars := [(fx, 0, .scalar .i8)], nextVar := 1, pkgPfx := pfx, callees := cs }) := by
  rfl

/-- The lowering can only return the word `0`. -/
theorem cexBool_omni (progN : ProgEnv) (env : VarEnv) (jps : JPEnv) (h : Heap) :
    ¬ OmniEval progN env jps h (.letLit 0 (.scalar .i8) (.word .i8 0#64) (.ret 0))
        (fun v _ => v = .word .i8 1#64) := by
  intro hE
  cases hE with
  | letLit hE =>
    cases hE with
    | ret hx _ hQ =>
      simp [VarEnv.lookup?, VarEnv.bind, evalLit] at hx
      subst hx
      revert hQ
      decide

end LeanNative.Proofs.Ingest.Cex
