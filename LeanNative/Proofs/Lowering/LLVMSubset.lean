import LeanNative.Backend.LLVMLower

/-!
# Track B — scalar LLVM subset (`InLLVMSubset`)

`InLLVMSubset` is a `Bool` predicate over the existing `LLVMModule` AST. It is not an
inductive. This file claims the predicate only for one concrete scalar module that
`lowerModuleChecked` already accepts. It does not claim every module, and it does not
define `execModule`.

Poison is not produced by this fragment: there is no `constUndef`, no `undef` constant,
and no `poison` operand. Integer division and remainder are excluded even when the
emitter wraps them, because `udiv` / `sdiv` / `urem` / `srem` are the constructors that
can be UB. Shifts, bitwise ops, casts, and memory are excluded because this witness
does not emit them; the plan's memory fallback already drops `alloc` / `load` / `store`.
-/

namespace LeanNative.Proofs.Lowering.LLVMSubset

open LeanNative.IR
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMLower

def operandInSubset : Operand → Bool
  | .reg _ => true
  | .global _ => true
  | .constInt _ _ => true
  | .constFloat _ _ => false
  | .constNull => false
  | .constUndef => false
  | .constZero => false
  | .aggNil => false
  | .aggCons _ _ => false
  | .poison => false

def instrInSubset : LLVMInstr → Bool
  | .add _ .none _ a b => operandInSubset a && operandInSubset b
  | .sub _ .none _ a b => operandInSubset a && operandInSubset b
  | .mul _ .none _ a b => operandInSubset a && operandInSubset b
  | .icmp _ _ (.int _) a b => operandInSubset a && operandInSubset b
  | .select _ c (.int _) t e =>
      operandInSubset c && operandInSubset t && operandInSubset e
  | .call _ (.int _) _ args _ _ _ => args.all fun p =>
      match p.1 with
      | .int _ => operandInSubset p.2
      | _ => false
  | .call _ .void _ args _ _ _ => args.all fun p =>
      match p.1 with
      | .int _ => operandInSubset p.2
      | _ => false
  | _ => false

def termInSubset : Terminator → Bool
  | .br _ => true
  | .ret none => true
  | .ret (some (.int _, op)) => operandInSubset op
  | _ => false

def blockInSubset (b : LLVMBlock) : Bool :=
  b.phis.isEmpty && b.body.all instrInSubset && termInSubset b.term

def globalInSubset (g : LLVMGlobal) : Bool :=
  match g.init with
  | none => true
  | some op => operandInSubset op

def externInSubset (e : LLVMExtern) : Bool :=
  (match e.retTy with | .void | .int _ => true | _ => false) &&
    e.paramTys.all fun ty => match ty with | .int _ => true | _ => false

def fnInSubset (f : LLVMFn) : Bool :=
  f.params.all (fun p => match p.ty with | .int _ => true | _ => false) &&
    (match f.retTy with | .void | .int _ => true | _ => false) &&
    f.blocks.all blockInSubset

/-- No `constUndef` / `poison` operand and no instruction outside integer binop
(without flags), `icmp`, `select`, unconditional `br`, `ret`, and direct `call`. -/
def InLLVMSubset (m : LLVMModule) : Bool :=
  m.globals.all globalInSubset && m.externs.all externInSubset && m.fns.all fnInSubset

/-- Straight-line scalar module: `i64` add, `icmp eq`, `select`, unconditional layout
is a single block ending in `ret`. No call, no branch target, no memory. -/
def scalarAddSelectModule : LNIR0.Module := {
  moduleName := "scalar_add_select"
  decls := [{
    name := "scalar_add_select"
    params := [
      { id := 0, name := "a", ty := .scalar .i64 },
      { id := 1, name := "b", ty := .scalar .i64 },
      { id := 2, name := "c", ty := .scalar .i1 }
    ]
    retTy := .scalar .i64
    body :=
      .letOp 3 (.scalar .i64) (.add .i64) [0, 1]
        (.letOp 4 (.scalar .i64) (.select .i64) [2, 3, 0]
          (.ret 4))
  }]
}

/-- The module `lowerModuleChecked` returns for `scalarAddSelectModule`. -/
def scalarAddSelectLLVM : LLVMModule :=
  (lowerModuleChecked scalarAddSelectModule .x86_64).getD default

set_option maxRecDepth 32768 in
/-- `lowerModuleChecked` accepts this module. One concrete module, not every module. -/
theorem scalarAddSelectModule_lowers :
    lowerModuleChecked scalarAddSelectModule .x86_64 = some scalarAddSelectLLVM := by
  rfl

set_option maxRecDepth 32768 in
/-- That module is in the subset. -/
theorem emitter_in_subset : InLLVMSubset scalarAddSelectLLVM = true := by
  rfl

end LeanNative.Proofs.Lowering.LLVMSubset
