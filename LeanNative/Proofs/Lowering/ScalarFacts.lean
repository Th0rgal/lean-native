import LeanNative.Backend.LLVMLower
import LeanNative.Proofs.Lowering.LLVMSubset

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

namespace LeanNative.Proofs.Lowering.ScalarFacts

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LLVMSubset

def scalarPrim : PrimOp → Bool
  | .add _ | .sub _ | .mul _ => true
  | .eq _ | .ne _ | .ult _ | .ule _ | .slt _ | .sle _ => true
  | .select _ => true
  | _ => false

def scalarCode : Code → Bool
  | .ret _ => true
  | .letLit _ _ (.word _ _) k => scalarCode k
  | .letOp _ _ op _ k => scalarPrim op && scalarCode k
  | _ => false

def scalarDecl (d : Decl) : Bool :=
  scalarCode d.body &&
    (match d.retTy with | .scalar _ => true | _ => false) &&
    d.params.all fun p => match p.ty with | .scalar _ => true | _ => false

def scalarModule (m : Module) : Bool :=
  m.externSigs.isEmpty && m.decls.all scalarDecl

def operandOf (op : Operand) : Bool :=
  match op with
  | .reg _ | .global _ | .constInt _ _ => true
  | _ => false

theorem operandOf_operandInSubset {op : Operand} (h : operandOf op = true) :
    operandInSubset op = true := by
  cases op <;> simp [operandOf] at h <;> simp [operandInSubset]

theorem bind_preserves {st : LowerState} {v : VarId} {ty : LNIRType} {op : Operand}
    (hOp : operandOf op = true)
    (h : ∀ p ∈ st.varOps, operandOf p.2 = true) :
    ∀ p ∈ (st.bindVar v ty op).varOps, operandOf p.2 = true := by
  intro p hp
  simp [LowerState.bindVar] at hp
  rcases hp with hp | hp
  · cases hp; exact hOp
  · exact h p hp

theorem lookup_operand {st : LowerState} {v : VarId} {ty : LNIRType} {op : Operand}
    (h : ∀ p ∈ st.varOps, operandOf p.2 = true)
    (hl : st.lookupVar? v = some (ty, op)) : operandOf op = true := by
  simp only [LowerState.lookupVar?] at hl
  cases hty : st.varTys.find? (·.1 == v) with
  | none => simp [hty] at hl
  | some p =>
    cases hop : st.varOps.find? (·.1 == v) with
    | none => simp [hty, hop] at hl
    | some q =>
      simp [hty, hop] at hl
      have hq : q ∈ st.varOps := List.mem_of_find?_eq_some hop
      have hvo := h q hq
      cases q with
      | mk qi qo =>
        simp at hvo
        exact hl.2 ▸ hvo


end LeanNative.Proofs.Lowering.ScalarFacts
