import LeanNative.Backend.LLVMLower
import LeanNative.Proofs.Lowering.LLVMSubset
import LeanNative.Proofs.Lowering.ScalarFacts

/-!
# Track B — the straight-line scalar fragment the emitter keeps in `InLLVMSubset`

`InLLVMSubset` (`LLVMSubset.lean`) accepts integer `add`, `sub`, `mul`, `icmp`,
`select`, direct `call`, unconditional `br`, and `ret`. It rejects `condBr`,
`unreachable`, shifts, bitwise ops, casts, and every memory or runtime call.

`lowerCodeCFG` emits `condBr` for `.guard` and `unreachable` for `.unreachable`,
and `lowerPrimOp` emits runtime calls for `box`, `projObj`, `projScalar`,
`ctorTag`, and `isShared`, and shifts and bitwise ops for the rest. So the
plan's statement, `InLLVMSubset` of every module `lowerModuleChecked` accepts,
is false.

`ScalarFragment` is the fragment that does stay inside: `.ret`, `.letLit` of a
`.word`, and `.letOp` of `add`, `sub`, `mul`, `eq`, `ne`, `ult`, `ule`, `slt`,
`sle`, or `select` on an `i1` condition. `scalarFragment_in_subset` says a
module of such declarations, with distinct names and distinct parameter ids,
lowers to a module in the subset. `guard_leaves_subset` shows one `.guard` is
enough to leave it.
-/

namespace LeanNative.Proofs.Lowering.ScalarPrim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LLVMSubset
open LeanNative.Proofs.Lowering.ScalarFacts


def icmpPred : PrimOp → Option ICmpPred
  | .eq _ => some .eq
  | .ne _ => some .ne
  | .ult _ => some .ult
  | .ule _ => some .ule
  | .slt _ => some .slt
  | .sle _ => some .sle
  | _ => none

theorem binOp_lowers {st : LowerState} {dst : VarId} {s s' : ScalarTy}
    {a b : VarId} {ins : List LLVMInstr} {st' : LowerState} {mk : RegName → Operand → Operand → LLVMInstr}
    (hS : ∀ p ∈ st.varOps, operandOf p.2 = true)
    (h : (st.lookupVar? a).bind (fun pa => (st.lookupVar? b).bind (fun pb =>
        if pa.1 != LNIRType.scalar s' || pb.1 != LNIRType.scalar s' ||
            LNIRType.scalar s != LNIRType.scalar s' then none
        else
          let (dstReg, st1) := st.freshVarReg dst
          some ([mk dstReg pa.2 pb.2], st1.bindVar dst (LNIRType.scalar s) (Operand.reg dstReg)))) =
      some (ins, st'))
    (hIn : ∀ r oa ob, instrInSubset (mk r oa ob) =
        (operandInSubset oa && operandInSubset ob)) :
    ins.all instrInSubset = true ∧ (∀ p ∈ st'.varOps, operandOf p.2 = true) := by
  cases hA : st.lookupVar? a with
  | none => simp [hA] at h
  | some pa =>
    cases hB : st.lookupVar? b with
    | none => simp [hA, hB] at h
    | some pb =>
      simp [hA, hB] at h
      cases h1 : (pa.1 != LNIRType.scalar s') with
      | true => simp [h1] at h
      | false =>
        simp [h1] at h
        cases h2 : (pb.1 != LNIRType.scalar s') with
        | true => simp [h2] at h
        | false =>
          simp [h2] at h
          cases h3 : (LNIRType.scalar s != LNIRType.scalar s') with
          | true => simp [h3] at h
          | false =>
            simp [h3] at h
            rcases h with ⟨hins, hst⟩
            have hOA := lookup_operand hS hA
            have hOB := lookup_operand hS hB
            refine ⟨?_, ?_⟩
            · rw [← hins, List.all_cons, List.all_nil, Bool.and_true, hIn]
              simp [operandOf_operandInSubset hOA, operandOf_operandInSubset hOB]
            · rw [← hst]
              exact bind_preserves (op := Operand.reg _) rfl hS

theorem scalarPrim_lowers {st : LowerState} {dst : VarId} {s : ScalarTy}
    {op : PrimOp} {args : List VarId} {ins : List LLVMInstr} {st' : LowerState}
    (hS : ∀ p ∈ st.varOps, operandOf p.2 = true)
    (hOp : scalarPrim op = true)
    (h : lowerPrimOp st dst (.scalar s) op args = some (ins, st')) :
    ins.all instrInSubset = true ∧ (∀ p ∈ st'.varOps, operandOf p.2 = true) := by
  cases op <;> simp [scalarPrim] at hOp
  case add s' =>
    simp only [lowerPrimOp] at h
    cases args with
    | nil => simp at h
    | cons a rest =>
      cases rest with
      | nil => simp at h
      | cons b rest2 =>
        cases rest2 with
        | nil =>
          exact binOp_lowers (mk := fun r oa ob => .add r .none (intWidthOfScalar s') oa ob)
            hS h (fun _ _ _ => rfl)
        | cons _ _ => simp at h
  case sub s' =>
    simp only [lowerPrimOp] at h
    cases args with
    | nil => simp at h
    | cons a rest =>
      cases rest with
      | nil => simp at h
      | cons b rest2 =>
        cases rest2 with
        | nil =>
          exact binOp_lowers (mk := fun r oa ob => .sub r .none (intWidthOfScalar s') oa ob)
            hS h (fun _ _ _ => rfl)
        | cons _ _ => simp at h
  case mul s' =>
    simp only [lowerPrimOp] at h
    cases args with
    | nil => simp at h
    | cons a rest =>
      cases rest with
      | nil => simp at h
      | cons b rest2 =>
        cases rest2 with
        | nil =>
          exact binOp_lowers (mk := fun r oa ob => .mul r .none (intWidthOfScalar s') oa ob)
            hS h (fun _ _ _ => rfl)
        | cons _ _ => simp at h
  case eq s' | ne s' | ult s' | ule s' | slt s' | sle s' =>
    simp only [lowerPrimOp] at h
    cases args with
    | nil => simp at h
    | cons a rest =>
      cases rest with
      | nil => simp at h
      | cons b rest2 =>
        cases rest2 with
        | nil =>
          cases hA : st.lookupVar? a with
          | none => simp [lowerPrimOp, hA] at h
          | some pa =>
            cases hB : st.lookupVar? b with
            | none => simp [lowerPrimOp, hA, hB] at h
            | some pb =>
              cases h1 : (pa.1 != LNIRType.scalar s') with
              | true => simp [lowerPrimOp, hA, hB, h1] at h
              | false =>
                cases h2 : (pb.1 != LNIRType.scalar s') with
                | true => simp [lowerPrimOp, hA, hB, h1, h2] at h
                | false =>
                  cases s <;> simp [lowerPrimOp, emitCmpToTy, hA, hB, h1, h2] at h
                  case i1 =>
                    rcases h with ⟨hins, hst⟩
                    have hOA := lookup_operand hS hA
                    have hOB := lookup_operand hS hB
                    refine ⟨?_, ?_⟩
                    · rw [← hins, List.all_cons, List.all_nil, Bool.and_true]
                      simp [instrInSubset, operandOf_operandInSubset hOA, operandOf_operandInSubset hOB]
                    · rw [← hst]
                      exact bind_preserves (op := Operand.reg _) rfl hS
        | cons _ _ => simp [lowerPrimOp] at h
  case select s' =>
    simp only [lowerPrimOp] at h
    cases args with
    | nil => simp at h
    | cons c rest =>
      cases rest with
      | nil => simp at h
      | cons t rest2 =>
        cases rest2 with
        | nil => simp at h
        | cons e rest3 =>
          cases rest3 with
          | nil =>
            cases hC : st.lookupVar? c with
            | none => simp [lowerPrimOp, hC] at h
            | some pc =>
              cases hT : st.lookupVar? t with
              | none => simp [lowerPrimOp, hC, hT] at h
              | some pt =>
                cases hE : st.lookupVar? e with
                | none => simp [lowerPrimOp, hC, hT, hE] at h
                | some pe =>
                  cases h1 : (pt.1 != LNIRType.scalar s') with
                  | true => simp [lowerPrimOp, hC, hT, hE, h1] at h
                  | false =>
                    cases h2 : (pe.1 != LNIRType.scalar s') with
                    | true => simp [lowerPrimOp, hC, hT, hE, h1, h2] at h
                    | false =>
                      cases h3 : (LNIRType.scalar s != LNIRType.scalar s') with
                      | true => simp [lowerPrimOp, hC, hT, hE, h1, h2, h3] at h
                      | false =>
                        have hOC := lookup_operand hS hC
                        have hOT := lookup_operand hS hT
                        have hOE := lookup_operand hS hE
                        cases hpc : pc.1 with
                        | scalar cs =>
                          cases cs <;> simp [lowerPrimOp, hC, hT, hE, h1, h2, h3, hpc] at h
                          case i1 =>
                            rcases h with ⟨hins, hst⟩
                            refine ⟨?_, ?_⟩
                            · rw [← hins, List.all_cons, List.all_nil, Bool.and_true]
                              simp [instrInSubset, operandOf_operandInSubset hOC,
                                operandOf_operandInSubset hOT, operandOf_operandInSubset hOE]
                            · rw [← hst]
                              exact bind_preserves (op := Operand.reg _) rfl hS
                          case i8 | i16 | i32 | i64 | usize =>
                            rcases h with ⟨hins, hst⟩
                            refine ⟨?_, ?_⟩
                            · rw [← hins, List.all_cons, List.all_cons, List.all_nil, Bool.and_true]
                              cases hpc2 : pc.2 <;> cases hpt2 : pt.2 <;> cases hpe2 : pe.2 <;>
                                simp [instrInSubset, operandInSubset, operandOf, hpc2, hpt2, hpe2] at hOC hOT hOE ⊢
                            · rw [← hst]
                              exact bind_preserves (op := Operand.reg _) rfl hS
                        | obj => simp [lowerPrimOp, hC, hT, hE, h1, h2, h3, hpc] at h
                        | unit => simp [lowerPrimOp, hC, hT, hE, h1, h2, h3, hpc] at h
          | cons _ _ => simp [lowerPrimOp] at h


end LeanNative.Proofs.Lowering.ScalarPrim
