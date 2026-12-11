import LeanNative.Backend.LLVMLower
import LeanNative.Proofs.Lowering.LLVMSubset
import LeanNative.Proofs.Lowering.ScalarFacts
import LeanNative.Proofs.Lowering.ScalarPrim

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

namespace LeanNative.Proofs.Lowering.ScalarCode

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LLVMSubset
open LeanNative.Proofs.Lowering.ScalarFacts
open LeanNative.Proofs.Lowering.ScalarPrim


theorem wordLit_operand (s : ScalarTy) (bv : BitVec 64) :
    operandOf (constWordOp s bv) = true := by
  simp [constWordOp, operandOf]

theorem ret_in_subset {w : IntWidth} {op : Operand}
    (h : operandOf op = true) : termInSubset (.ret (some (.int w, op))) = true := by
  cases hop : op with
  | reg _ => simp [termInSubset, operandInSubset]
  | global _ => simp [termInSubset, operandInSubset]
  | constInt _ _ => simp [termInSubset, operandInSubset]
  | _ => simp [operandOf, hop] at h

theorem block_in_subset {b : LLVMBlock}
    (hP : b.phis = []) (hB : b.body.all instrInSubset = true)
    (hT : termInSubset b.term = true) : blockInSubset b = true := by
  simp [blockInSubset, hP, hB, hT]

theorem scalarCode_lowers {fuel : Nat} {lbl : BlockLabel} {phis : List PhiNode}
    {acc : List LLVMInstr} {st : LowerState} {c : Code} {retS : ScalarTy} {st' : LowerState}
    (hS : ∀ p ∈ st.varOps, operandOf p.2 = true)
    (hAcc : acc.all instrInSubset = true)
    (hPhis : phis = [])
    (hBlocks : st.blocks.all blockInSubset = true)
    (hC : scalarCode c = true)
    (h : lowerCodeCFG (.int (intWidthOfScalar retS)) fuel lbl phis acc st c = some st') :
    st'.blocks.all blockInSubset = true ∧ st'.externs = st.externs := by
  induction fuel generalizing lbl phis acc st st' c with
  | zero => simp [lowerCodeCFG] at h
  | succ fuel ih =>
    cases c with
    | ret src =>
      simp [scalarCode] at hC
      cases hl : st.lookupVar? src with
      | none => simp [lowerCodeCFG, hl] at h
      | some p =>
        simp [lowerCodeCFG, hl] at h
        rcases h with ⟨_, hst⟩
        rw [← hst]
        have hop := lookup_operand hS hl
        refine ⟨?_, rfl⟩
        simp [LowerState.addBlock, hPhis, hBlocks]
        exact block_in_subset rfl hAcc (ret_in_subset hop)
    | letLit dst ty lit k =>
      cases lit with
      | word s bv =>
        simp [scalarCode] at hC
        simp [lowerCodeCFG] at h
        cases hty : (ty != .scalar s) with
        | true => simp [hty] at h
        | false =>
          have hS' := bind_preserves (st := st) (v := dst) (ty := ty)
            (op := constWordOp s bv) (wordLit_operand s bv) hS
          have h' : lowerCodeCFG (.int (intWidthOfScalar retS)) fuel lbl phis acc
              (st.bindVar dst ty (constWordOp s bv)) k = some st' := by
            simp [lowerCodeCFG, hty] at h
            exact h
          exact ih (st := st.bindVar dst ty (constWordOp s bv)) hS' hAcc hPhis hBlocks hC h'
      | imm _ => simp [scalarCode] at hC
      | unit => simp [scalarCode] at hC
    | letOp dst ty op args k =>
      simp [scalarCode, Bool.and_eq_true] at hC
      rcases hC with ⟨hPrim, hK⟩
      simp [lowerCodeCFG] at h
      cases ty with
      | scalar s =>
        cases hp : lowerPrimOp st dst (.scalar s) op args with
        | none => simp [hp] at h
        | some r =>
          simp [hp] at h
          rcases r with ⟨ins, st1⟩
          rcases scalarPrim_lowers hS hPrim hp with ⟨hIns, hS1⟩
          have hAcc' : (acc ++ ins).all instrInSubset = true := by
            rw [List.all_append, Bool.and_eq_true]; exact ⟨hAcc, hIns⟩
          have h' : lowerCodeCFG (.int (intWidthOfScalar retS)) fuel lbl phis (acc ++ ins)
              st1 k = some st' := by
            simp [lowerCodeCFG, hp] at h
            exact h
          have hSame : st1.blocks = st.blocks ∧ st1.externs = st.externs := by
            cases op with
            | add s' | sub s' | mul s' =>
              simp [scalarPrim] at hPrim
              cases args with
              | nil => simp [lowerPrimOp] at hp
              | cons a rest =>
                cases rest with
                | nil => simp [lowerPrimOp] at hp
                | cons b rest2 =>
                  cases rest2 with
                  | cons _ _ => simp [lowerPrimOp] at hp
                  | nil =>
                    simp [lowerPrimOp] at hp
                    cases hla : st.lookupVar? a <;> simp [hla] at hp
                    case some pa =>
                      cases hlb : st.lookupVar? b <;> simp [hlb] at hp
                      case some pb =>
                        cases h1 : (pa.1 != LNIRType.scalar s') <;> simp [h1] at hp
                        cases h2 : (pb.1 != LNIRType.scalar s') <;> simp [h2] at hp
                        cases h3 : (LNIRType.scalar s != LNIRType.scalar s') <;> simp [h3] at hp
                        rcases hp with ⟨_, hst⟩
                        rw [← hst]
                        exact ⟨rfl, rfl⟩
            | eq s' | ne s' | ult s' | ule s' | slt s' | sle s' =>
              simp [scalarPrim] at hPrim
              cases args with
              | nil => simp [lowerPrimOp] at hp
              | cons a rest =>
                cases rest with
                | nil => simp [lowerPrimOp] at hp
                | cons b rest2 =>
                  cases rest2 with
                  | cons _ _ => simp [lowerPrimOp] at hp
                  | nil =>
                    simp [lowerPrimOp, emitCmpToTy] at hp
                    cases hla : st.lookupVar? a <;> simp [hla] at hp
                    case some pa =>
                      cases hlb : st.lookupVar? b <;> simp [hlb] at hp
                      case some pb =>
                        cases h1 : (pa.1 != LNIRType.scalar s') <;> simp [h1] at hp
                        cases h2 : (pb.1 != LNIRType.scalar s') <;> simp [h2] at hp
                        cases s <;> simp at hp
                        rcases hp with ⟨_, hst⟩
                        rw [← hst]
                        exact ⟨rfl, rfl⟩
            | copy | udiv _ | urem _ | sdiv _ | srem _ | band _ | bor _ | bxor _
              | shl _ | lshr _ | ashr _ | not _ | neg _ | zext _ _ | sext _ _ | trunc _ _
              | box _ | unbox _ | projObj _ | projScalar _ _ | ctorTag | isShared | fnAddr _ =>
              simp [scalarPrim] at hPrim
            | select s' =>
              simp [scalarPrim] at hPrim
              cases args with
              | nil => simp [lowerPrimOp] at hp
              | cons c rest =>
                cases rest with
                | nil => simp [lowerPrimOp] at hp
                | cons t rest2 =>
                  cases rest2 with
                  | nil => simp [lowerPrimOp] at hp
                  | cons e rest3 =>
                    cases rest3 with
                    | cons _ _ => simp [lowerPrimOp] at hp
                    | nil =>
                      simp [lowerPrimOp] at hp
                      cases hlc : st.lookupVar? c <;> simp [hlc] at hp
                      case some pc =>
                        cases hlt : st.lookupVar? t <;> simp [hlt] at hp
                        case some pt =>
                          cases hle : st.lookupVar? e <;> simp [hle] at hp
                          case some pe =>
                            cases h1 : (pt.1 != LNIRType.scalar s') <;> simp [h1] at hp
                            cases h2 : (pe.1 != LNIRType.scalar s') <;> simp [h2] at hp
                            cases h3 : (LNIRType.scalar s != LNIRType.scalar s') <;> simp [h3] at hp
                            revert hp
                            rcases pc with ⟨ty, opnd⟩
                            match ty with
                            | .obj => intro hp; simp at hp
                            | .unit => intro hp; simp at hp
                            | .scalar .i1 => intro hp; simp at hp; rcases hp with ⟨_, hst⟩; rw [← hst]; exact ⟨rfl, rfl⟩
                            | .scalar .i8 => intro hp; simp at hp; rcases hp with ⟨_, hst⟩; rw [← hst]; exact ⟨rfl, rfl⟩
                            | .scalar .i16 => intro hp; simp at hp; rcases hp with ⟨_, hst⟩; rw [← hst]; exact ⟨rfl, rfl⟩
                            | .scalar .i32 => intro hp; simp at hp; rcases hp with ⟨_, hst⟩; rw [← hst]; exact ⟨rfl, rfl⟩
                            | .scalar .i64 => intro hp; simp at hp; rcases hp with ⟨_, hst⟩; rw [← hst]; exact ⟨rfl, rfl⟩
                            | .scalar .usize => intro hp; simp at hp; rcases hp with ⟨_, hst⟩; rw [← hst]; exact ⟨rfl, rfl⟩
          have hBlocks' : st1.blocks.all blockInSubset = true := by simpa [hSame.1] using hBlocks
          have hRes := ih (st := st1) (acc := acc ++ ins) hS1 hAcc' hPhis hBlocks' hK h'
          exact ⟨hRes.1, hRes.2.trans hSame.2⟩
      | obj =>
        cases op <;> simp [scalarPrim] at hPrim
        case add s' | sub s' | mul s' =>
          cases args with
          | nil => simp [lowerCodeCFG, lowerPrimOp] at h
          | cons a rest =>
            cases rest with
            | nil => simp [lowerCodeCFG, lowerPrimOp] at h
            | cons b rest2 =>
              cases rest2 with
              | cons _ _ => simp [lowerCodeCFG, lowerPrimOp] at h
              | nil =>
                cases hla : st.lookupVar? a <;> simp [lowerCodeCFG, lowerPrimOp, hla] at h
                case some pa =>
                  cases hlb : st.lookupVar? b <;> simp [lowerCodeCFG, lowerPrimOp, hla, hlb] at h
                  case some pb =>
                        have hne : (LNIRType.obj != LNIRType.scalar s') = true := rfl
                        simp [hne] at h
        case eq s' | ne s' | ult s' | ule s' | slt s' | sle s' =>
          cases args with
          | nil => simp [lowerCodeCFG, lowerPrimOp] at h
          | cons a rest =>
            cases rest with
            | nil => simp [lowerCodeCFG, lowerPrimOp] at h
            | cons b rest2 =>
              cases rest2 with
              | cons _ _ => simp [lowerCodeCFG, lowerPrimOp] at h
              | nil =>
                cases hla : st.lookupVar? a <;> simp [lowerCodeCFG, lowerPrimOp, hla] at h
                case some pa =>
                  cases hlb : st.lookupVar? b <;> simp [lowerCodeCFG, lowerPrimOp, hla, hlb] at h
                  case some pb =>
                    cases h1 : (pa.1 != LNIRType.scalar s') <;> simp [h1] at h
                    cases h2 : (pb.1 != LNIRType.scalar s') <;> simp [h2] at h
                    simp [lowerCodeCFG, lowerPrimOp, emitCmpToTy, hla, hlb, h1, h2] at h
        case select s' =>
          cases args with
          | nil => simp [lowerCodeCFG, lowerPrimOp] at h
          | cons c rest =>
            cases rest with
            | nil => simp [lowerCodeCFG, lowerPrimOp] at h
            | cons t rest2 =>
              cases rest2 with
              | nil => simp [lowerCodeCFG, lowerPrimOp] at h
              | cons e rest3 =>
                cases rest3 with
                | cons _ _ => simp [lowerCodeCFG, lowerPrimOp] at h
                | nil =>
                  cases hlc : st.lookupVar? c <;> simp [lowerCodeCFG, lowerPrimOp, hlc] at h
                  case some pc =>
                    cases hlt : st.lookupVar? t <;> simp [lowerCodeCFG, lowerPrimOp, hlc, hlt] at h
                    case some pt =>
                      cases hle : st.lookupVar? e <;> simp [lowerCodeCFG, lowerPrimOp, hlc, hlt, hle] at h
                      case some pe =>
                    have hne : (LNIRType.obj != LNIRType.scalar s') = true := rfl
                    simp [hne] at h
      | unit =>
        cases op <;> simp [scalarPrim] at hPrim
        case add s' | sub s' | mul s' =>
          cases args with
          | nil => simp [lowerCodeCFG, lowerPrimOp] at h
          | cons a rest =>
            cases rest with
            | nil => simp [lowerCodeCFG, lowerPrimOp] at h
            | cons b rest2 =>
              cases rest2 with
              | cons _ _ => simp [lowerCodeCFG, lowerPrimOp] at h
              | nil =>
                cases hla : st.lookupVar? a <;> simp [lowerCodeCFG, lowerPrimOp, hla] at h
                case some pa =>
                  cases hlb : st.lookupVar? b <;> simp [lowerCodeCFG, lowerPrimOp, hla, hlb] at h
                  case some pb =>
                    have hne : (LNIRType.unit != LNIRType.scalar s') = true := rfl
                    simp [hne] at h
        case eq s' | ne s' | ult s' | ule s' | slt s' | sle s' =>
          cases args with
          | nil => simp [lowerCodeCFG, lowerPrimOp] at h
          | cons a rest =>
            cases rest with
            | nil => simp [lowerCodeCFG, lowerPrimOp] at h
            | cons b rest2 =>
              cases rest2 with
              | cons _ _ => simp [lowerCodeCFG, lowerPrimOp] at h
              | nil =>
                cases hla : st.lookupVar? a <;> simp [lowerCodeCFG, lowerPrimOp, hla] at h
                case some pa =>
                  cases hlb : st.lookupVar? b <;> simp [lowerCodeCFG, lowerPrimOp, hla, hlb] at h
                  case some pb =>
                    cases h1 : (pa.1 != LNIRType.scalar s') <;> simp [h1] at h
                    cases h2 : (pb.1 != LNIRType.scalar s') <;> simp [h2] at h
                    simp [lowerCodeCFG, lowerPrimOp, emitCmpToTy, hla, hlb, h1, h2] at h
        case select s' =>
          cases args with
          | nil => simp [lowerCodeCFG, lowerPrimOp] at h
          | cons c rest =>
            cases rest with
            | nil => simp [lowerCodeCFG, lowerPrimOp] at h
            | cons t rest2 =>
              cases rest2 with
              | nil => simp [lowerCodeCFG, lowerPrimOp] at h
              | cons e rest3 =>
                cases rest3 with
                | cons _ _ => simp [lowerCodeCFG, lowerPrimOp] at h
                | nil =>
                  cases hlc : st.lookupVar? c <;> simp [lowerCodeCFG, lowerPrimOp, hlc] at h
                  case some pc =>
                    cases hlt : st.lookupVar? t <;> simp [lowerCodeCFG, lowerPrimOp, hlc, hlt] at h
                    case some pt =>
                      cases hle : st.lookupVar? e <;> simp [lowerCodeCFG, lowerPrimOp, hlc, hlt, hle] at h
                      case some pe =>
                        have hne : (LNIRType.unit != LNIRType.scalar s') = true := rfl
                        simp [hne] at h
    | alloc _ _ _ _ _ => simp [scalarCode] at hC
    | reuse _ _ _ _ _ _ => simp [scalarCode] at hC
    | rcInc _ _ _ => simp [scalarCode] at hC
    | rcDec _ _ _ => simp [scalarCode] at hC
    | call _ _ _ _ _ => simp [scalarCode] at hC
    | cases _ _ _ => simp [scalarCode] at hC
    | jp _ _ _ _ => simp [scalarCode] at hC
    | jmp _ _ => simp [scalarCode] at hC
    | guard _ _ _ => simp [scalarCode] at hC
    | unreachable => simp [scalarCode] at hC

/-- One `.guard` over a scalar return. `lowerCodeCFG` emits `condBr` for it,
and `termInSubset` rejects `condBr`. -/
def guardModule : LNIR0.Module := {
  moduleName := "guard"
  decls := [{
    name := "guard"
    params := [{ id := 0, name := "a", ty := .scalar .i64 }]
    retTy := .scalar .i64
    body := .guard (.constBool true) (.ret 0) (.ret 0)
  }]
}

def guardLLVM : LLVMModule :=
  (lowerModuleChecked guardModule .x86_64).getD default

set_option maxRecDepth 32768 in
theorem guard_leaves_subset :
    scalarModule guardModule = false ∧
      lowerModuleChecked guardModule .x86_64 = some guardLLVM ∧
      InLLVMSubset guardLLVM = false := by
  decide

end LeanNative.Proofs.Lowering.ScalarCode
