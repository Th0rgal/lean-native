import LeanNative.Backend.RuntimeAbi
import LeanNative.IR.LNIR0

/-!
The countdown slow path uses five registered runtime wrappers. Ordinary external
signatures describe sibling/imported code, so even a signature with matching
types is rejected if it claims one of these names. This is a conservative check
on a classified module and its annotated x86-64 LLVM declarations. The caller
must separately bind both modules to the same lowering and check the C runtime.
-/
namespace LeanNative.Countdown.Runtime

open LeanNative.IR LeanNative.Backend.RuntimeAbi LeanNative.Backend.LLVMAst

def required : List LLVMExtern :=
  [ { name := "lean_native_rt_box", paramTys := [.int .i64], retTy := .ptr 0 }
  , { name := "lean_native_rt_nat_dec_eq", paramTys := [.ptr 0, .ptr 0],
      retTy := .int .i8, retExtAttr := some .zeroext }
  , { name := "lean_native_rt_nat_sub", paramTys := [.ptr 0, .ptr 0], retTy := .ptr 0 }
  , { name := "lean_native_rt_dec", paramTys := [.ptr 0], retTy := .void }
  , { name := "lean_native_rt_uint64_of_nat", paramTys := [.ptr 0], retTy := .int .i64 } ]

def check (src : LNIR0.Module) (out : LLVMModule) : Bool :=
  required.all fun e =>
    let name := e.name
    let matchesName := fun (n : String) => n == name
    !(src.decls.any fun d => matchesName d.name) &&
    !(src.externSigs.any fun s => matchesName s.1) &&
    !(src.constReads.any fun s => matchesName s.1) &&
    !(out.fns.any fun f => matchesName f.name) &&
    !(out.globals.any fun g => matchesName g.name) &&
    decide (allRuntimeShimAbis.filter (fun a => matchesName a.symbol) =
      [⟨name, e.paramTys, e.retTy⟩]) &&
    decide (out.externs.filter (fun x => matchesName x.name) = [e])

end LeanNative.Countdown.Runtime
