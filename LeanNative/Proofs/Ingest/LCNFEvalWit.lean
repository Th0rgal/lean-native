import LeanNative.Semantics.LCNFEval
import LeanNative.Proofs.IngestAndLoweringProofs

/-!
# `LCNFEval` witnesses (`LeanNative.Proofs.Ingest.LCNFEvalWit`)

- Positive witness: `sampleImpureAddOneLCNF` (`inc64`) evaluates to `x + 1` under `LCNFEval`, from
  Lean's own `UInt64.add` (`lcnfScalarFap`).
- Refuted mutant: the same body with `UInt64.sub` cannot meet the `x + 1` postcondition.
- `del` fidelity witness: `lean_del_object` frees only the cell, so a field projected before `del`
  stays live (why `InFragment` rejects `del` while ingest lowers it to `rcDec`).
-/

namespace LeanNative.Proofs.Ingest.LCNFEvalWit

open Lean.Compiler.LCNF (Code LetDecl Arg)
open LeanNative.IR
open LeanNative.IR.LCNFIngest
open LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

private def fvX : Lean.FVarId := { name := `x0 }
private def fvOne : Lean.FVarId := { name := `c1 }
private def fvRes : Lean.FVarId := { name := `r2 }
private def u64Expr : Lean.Expr := Lean.mkConst `UInt64

/-- The body of `sampleImpureAddOneLCNF`, with the primitive as a parameter. -/
def inc64BodyWith (prim : Lean.Name) : Code .impure :=
  .let { fvarId := fvOne, binderName := `one, type := u64Expr, value := .lit (.uint64 1) }
    (.let { fvarId := fvRes, binderName := `res, type := u64Expr,
            value := .fap prim #[.fvar fvX, .fvar fvOne] }
      (.return fvRes))

theorem inc64_value : sampleImpureAddOneLCNF.value = .code (inc64BodyWith ``UInt64.add) := rfl

theorem inc64_bind (x : BitVec 64) :
    bindL? sampleImpureAddOneLCNF.params.toList [.word .i64 x] [] = some [(fvX, .word .i64 x)] := rfl

theorem inc64_inFragment : DeclInFragment sampleImpureAddOneLCNF :=
  ⟨rfl, _, inc64_value, by decide⟩

/-- Positive witness: `inc64 x` returns `x + 1` and leaves the heap unchanged, for every `x`. -/
theorem inc64_lcnfEval (prog : LProg) (x : BitVec 64) (h : Heap) :
    LCNFEval prog [(fvX, .word .i64 x)] [] h (inc64BodyWith ``UInt64.add)
      (fun v h' => v = .word .i64 (x + 1#64) ∧ h' = h) :=
  .lit rfl rfl (.fapPrim rfl rfl rfl (.ret rfl rfl ⟨rfl, rfl⟩))

/-- Refuted mutant: with `UInt64.sub`, `inc64 0` cannot return `1`. -/
theorem inc64_sub_mutant_refuted (prog : LProg) (h : Heap) :
    ¬ LCNFEval prog [(fvX, .word .i64 0#64)] [] h (inc64BodyWith ``UInt64.sub)
      (fun v _ => v = .word .i64 1#64) := by
  intro hE
  cases hE with
  | lit hv hl hk =>
    cases hv
    cases hl
    cases hk with
    | fapPrim hv hargs hprim hk =>
      cases hv
      cases hargs
      cases hprim
      cases hk with
      | ret hx _ hQ =>
        cases hx
        exact absurd hQ (by decide)
    | fapLocal hv _ hnp => cases hv; exact absurd (hnp [.word .i64 0#64, .word .i64 0#64]) (by decide)
    | fapExt hv _ hnp => cases hv; exact absurd (hnp [.word .i64 0#64, .word .i64 0#64]) (by decide)
    | _ => contradiction
  | _ => contradiction

/-! ## `del` fidelity: why `InFragment` rejects `del` -/

private def fvY : Lean.FVarId := { name := `y1 }
private def objExpr : Lean.Expr := Lean.mkConst `obj

/-- `let y := oproj[0] x; del x; return y` (the hot path `ExpandResetReuse` produces after taking a field). -/
def delBody : Code .impure :=
  .let { fvarId := fvY, binderName := `y, type := objExpr, value := .oproj 0 fvX } (.del fvX (.return fvY))

/-- `x ↦ cell 0` (rc 1) whose only field is `cell 1` (rc 1). -/
def delHeap : Heap :=
  { cells := [(0, { rc := 1, tag := 0, objs := [.ptr 1], scalars := [] }),
              (1, { rc := 1, tag := 0, objs := [], scalars := [] })], nextAddr := 2 }

/-- Under `lean_del_object`, the projected field survives and is returned. -/
theorem del_keeps_field (prog : LProg) :
    LCNFEval prog [(fvX, .ptr 0)] [] delHeap delBody (fun v _ => v = .ptr 1) :=
  .oproj rfl rfl rfl rfl (.delPtr rfl rfl (.ret rfl (by decide) rfl))

/-- The `rcDec` image ingest emits for `del` also frees the field, so the same return is stuck. -/
theorem del_as_rcDec_stuck (prog : ProgEnv) (Q : Val → Heap → Prop) :
    ¬ OmniEval prog [(0, .ptr 0)] [] delHeap
      (.letOp 1 .obj (.projObj 0) [0] (.rcDec 0 1 (.ret 1))) Q := by
  intro hE
  cases hE with
  | letOp hA hO hK =>
    rw [show ([0] : List VarId).mapM (VarEnv.lookup? [(0, Val.ptr 0)]) = some [.ptr 0] from rfl] at hA
    cases hA
    rw [show evalPrimOp (.projObj 0) [.ptr 0] delHeap = some (.ptr 1) from rfl] at hO
    cases hO
    cases hK with
    | rcDec hS hD hK2 =>
      rw [show VarEnv.lookup? (VarEnv.bind [(0, Val.ptr 0)] 1 (.ptr 1)) 0 = some (.ptr 0) from rfl] at hS
      cases hS
      rw [show heapRcDec delHeap (.ptr 0) 1 = some { cells := [], nextAddr := 2 } by
        simp [heapRcDec, heapRcDecAux, heapRcDecList, delHeap, Heap.lookup?, Heap.eraseCell]] at hD
      cases hD
      cases hK2 with
      | ret hx hwf _ =>
        rw [show VarEnv.lookup? (VarEnv.bind [(0, Val.ptr 0)] 1 (.ptr 1)) 1 = some (.ptr 1) from rfl] at hx
        cases hx
        exact absurd hwf (by decide)

/-- This is exactly what `lowerImpureCode` emits for `delBody` (with `x ↦ 0`). -/
theorem del_ingest_image :
    (lowerImpureCode 16384 { vars := [(fvX, 0, .obj)], nextVar := 1 } delBody).map (·.1) =
      .ok (.letOp 1 .obj (.projObj 0) [0] (.rcDec 0 1 (.ret 1))) := by
  rfl

end LeanNative.Proofs.Ingest.LCNFEvalWit
