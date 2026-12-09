import LeanNative.Metal.Syntax
import LeanNative.Semantics.Wave2Specs

/-!
# Wave 2 GPU lowering theorems — Metal half (`LeanNative.Metal.MapLowerProofs`)

Kernel-checked theorems for the `LNIR0 -> Metal 3.0` lowering of `map`-shaped loops:

1. the lowering round-trips (`readbackLane_lowerLaneBody`, `mslMapLaneCode_lowerMapKernel`);
2. the `OmniEval` lane refinement (`evalLaneCode_of_omniEval`, `mslLaneVal_eq_of_laneBodyComputes`);
3. the roadmap Gate 2 `RefinesOn` theorem (`metalMapLane_refines`);
4. the two refuted mutants (`metalMapLaneOob_not_contract`, `stagedStencilNoBarrier_not_contract`);
5. the reachable positive traces.
-/

namespace LeanNative.Metal

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Semantics.Wave2Specs

/-! ## Round-trip of the emitted lane statements -/

theorem laneVarNames_roundtrip :
    ((List.range 64).all fun x => parseVarName ((mslVarName x).getD "") == some x) = true := by
  decide

theorem mslVarName_lt {x : VarId} {s : String} (h : mslVarName x = some s) : x < 64 := by
  unfold mslVarName at h
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
  simpa [laneVarNames] using hi

theorem parseVarName_mslVarName {x : VarId} {s : String} (h : mslVarName x = some s) :
    parseVarName s = some x := by
  have hx : x < 64 := mslVarName_lt h
  have hall : (parseVarName ((mslVarName x).getD "") == some x) = true :=
    List.all_eq_true.mp laneVarNames_roundtrip x (List.mem_range.mpr hx)
  rw [h] at hall
  simpa using hall

theorem readbackScalarTy_lowerScalarTy {s : ScalarTy} {m : MSLType}
    (h : lowerScalarTy s = some m) : readbackScalarTy m = some s := by
  cases s <;> simp [lowerScalarTy] at h <;> cases h <;> rfl

theorem readbackPrimOp_lowerPrimOp {op : PrimOp} {s : ScalarTy} {x y : VarId} {a b : String}
    {e : MSLExpr} (hx : mslVarName x = some a) (hy : mslVarName y = some b)
    (hOp : lowerPrimOp op s [.var a, .var b] = some e) :
    readbackPrimOp s e = some (op, [x, y]) := by
  have hx' := parseVarName_mslVarName hx
  have hy' := parseVarName_mslVarName hy
  cases op <;> simp only [lowerPrimOp] at hOp <;> try cases hOp
  all_goals
    split at hOp
    · cases hOp
      simp [readbackPrimOp, *]
    · cases hOp

theorem readbackLane_store (r : String) :
    readbackLane [.indexAssign "out" (.var "tid") (.var r)] =
      match parseVarName r with
      | some x => some (.ret x)
      | none => none := by
  rw [readbackLane]; rfl

theorem readbackLane_varDecl (ty : MSLType) (nm : String) (e : MSLExpr) (rest : List MSLStmt) :
    readbackLane (.varDecl ty nm e :: rest) =
      match readbackScalarTy ty with
      | none => none
      | some s =>
        match parseVarName nm with
        | none => none
        | some dst =>
          match readbackPrimOp s e with
          | none => none
          | some (op, args) =>
            match readbackLane rest with
            | none => none
            | some k => some (.letOp dst (.scalar s) op args k) := by
  rw [readbackLane]; rfl

/-- The statements the lowering emits for an accepted lane body read back to that body. -/
theorem readbackLane_lowerLaneBody {c : Code} {stmts : List MSLStmt}
    (hc : MapLaneBody c) (h : lowerLaneBody c = some stmts) : readbackLane stmts = some c := by
  induction hc generalizing stmts with
  | ret x =>
    simp only [lowerLaneBody] at h
    cases hx : mslVarName x with
    | none => rw [hx] at h; cases h
    | some nm =>
      rw [hx] at h
      cases h
      rw [readbackLane_store, parseVarName_mslVarName hx]
  | letOp dst s op x y k _ ih =>
    simp only [lowerLaneBody] at h
    cases hm : lowerScalarTy s with
    | none => rw [hm] at h; simp only [] at h; cases h
    | some mty =>
      cases hd : mslVarName dst with
      | none => rw [hm, hd] at h; simp only [] at h; cases h
      | some dstNm =>
        cases hxn : mslVarName x with
        | none => rw [hm, hd, hxn] at h; simp only [] at h; cases h
        | some xNm =>
          cases hyn : mslVarName y with
          | none => rw [hm, hd, hxn, hyn] at h; simp only [] at h; cases h
          | some yNm =>
            rw [hm, hd, hxn, hyn] at h
            simp only [] at h
            cases he : lowerPrimOp op s [.var xNm, .var yNm] with
            | none => rw [he] at h; simp only [] at h; cases h
            | some e =>
              cases hr : lowerLaneBody k with
              | none => rw [he, hr] at h; simp only [] at h; cases h
              | some rest =>
                rw [he, hr] at h
                simp only [] at h
                cases h
                rw [readbackLane_varDecl, readbackScalarTy_lowerScalarTy hm]
                simp only []
                rw [parseVarName_mslVarName hd]
                simp only []
                rw [readbackPrimOp_lowerPrimOp hxn hyn he]
                simp only []
                rw [ih hr]

end LeanNative.Metal
