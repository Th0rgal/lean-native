import LeanNative.Backend.TargetIR
import LeanNative.Backend.LLVMAst.Syntax

/-!
# Closed Runtime-ABI Registry (`LeanNative.Backend.RuntimeAbi`)

Enumerates the C-ABI signatures of `runtime/lean_native_rt.c` helpers used by `LNIR0` heap,
reference-counting, boxing, and `Init` runtime calls. Fail-closed validation ensures every
external runtime call emitted into `LLVMAst` matches its exact parameter types and return type.
-/

namespace LeanNative.Backend.RuntimeAbi

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst

structure RuntimeShimAbi where
  symbol   : String
  paramTys : List LLVMType
  retTy    : LLVMType
  deriving Repr, DecidableEq, Inhabited

def allRuntimeShimAbis : List RuntimeShimAbi :=
  [ { symbol := "lean_native_rt_box", paramTys := [.int .i64], retTy := .ptr }
  , { symbol := "lean_native_rt_unbox", paramTys := [.ptr], retTy := .int .i64 }
  , { symbol := "lean_native_rt_is_scalar", paramTys := [.ptr], retTy := .int .i8 }
  , { symbol := "lean_native_rt_box_uint32", paramTys := [.int .i32], retTy := .ptr }
  , { symbol := "lean_native_rt_unbox_uint32", paramTys := [.ptr], retTy := .int .i32 }
  , { symbol := "lean_native_rt_box_uint64", paramTys := [.int .i64], retTy := .ptr }
  , { symbol := "lean_native_rt_unbox_uint64", paramTys := [.ptr], retTy := .int .i64 }
  , { symbol := "lean_native_rt_box_usize", paramTys := [.int .i64], retTy := .ptr }
  , { symbol := "lean_native_rt_unbox_usize", paramTys := [.ptr], retTy := .int .i64 }
  , { symbol := "lean_native_rt_inc", paramTys := [.ptr], retTy := .void }
  , { symbol := "lean_native_rt_dec", paramTys := [.ptr], retTy := .void }
  , { symbol := "lean_native_rt_inc_ref", paramTys := [.ptr], retTy := .void }
  , { symbol := "lean_native_rt_dec_ref", paramTys := [.ptr], retTy := .void }
  , { symbol := "lean_native_rt_is_exclusive", paramTys := [.ptr], retTy := .int .i1 }
  , { symbol := "lean_native_rt_is_exclusive_obj", paramTys := [.ptr], retTy := .int .i8 }
  , { symbol := "lean_native_rt_obj_tag", paramTys := [.ptr], retTy := .int .i32 }
  , { symbol := "lean_native_rt_alloc_ctor", paramTys := [.int .i32, .int .i32, .int .i32], retTy := .ptr }
  , { symbol := "lean_native_rt_ctor_num_objs", paramTys := [.ptr], retTy := .int .i32 }
  , { symbol := "lean_native_rt_ctor_get", paramTys := [.ptr, .int .i32], retTy := .ptr }
  , { symbol := "lean_native_rt_ctor_set", paramTys := [.ptr, .int .i32, .ptr], retTy := .void }
  , { symbol := "lean_native_rt_ctor_set_tag", paramTys := [.ptr, .int .i8], retTy := .void }
  , { symbol := "lean_native_rt_ctor_get_uint8", paramTys := [.ptr, .int .i32], retTy := .int .i8 }
  , { symbol := "lean_native_rt_ctor_set_uint8", paramTys := [.ptr, .int .i32, .int .i8], retTy := .void }
  , { symbol := "lean_native_rt_ctor_get_uint64", paramTys := [.ptr, .int .i32], retTy := .int .i64 }
  , { symbol := "lean_native_rt_ctor_set_uint64", paramTys := [.ptr, .int .i32, .int .i64], retTy := .void }
  , { symbol := "lean_native_rt_ptr_eq", paramTys := [.ptr, .ptr], retTy := .int .i8 }
  , { symbol := "lean_native_rt_nat_add", paramTys := [.ptr, .ptr], retTy := .ptr }
  , { symbol := "lean_native_rt_nat_dec_eq", paramTys := [.ptr, .ptr], retTy := .int .i8 }
  , { symbol := "lean_native_rt_nat_dec_le", paramTys := [.ptr, .ptr], retTy := .int .i8 }
  , { symbol := "lean_native_rt_array_get_size", paramTys := [.ptr], retTy := .ptr }
  , { symbol := "lean_native_rt_array_uget_borrowed", paramTys := [.ptr, .int .i64], retTy := .ptr }
  , { symbol := "lean_native_rt_array_to_list", paramTys := [.ptr], retTy := .ptr }
  , { symbol := "lean_native_rt_mk_empty_array_with_capacity", paramTys := [.ptr], retTy := .ptr }
  ]

def lookupRuntimeShim? (sym : String) : Option RuntimeShimAbi :=
  allRuntimeShimAbis.find? (·.symbol == sym)

/-- Fail-closed validator checking that a call to a `lean_native_rt_*` shim matches its registered arity and ABI types. -/
def validateRuntimeShimCall (sym : String) (argTys : List LLVMType) (retTy : LLVMType) : Bool :=
  match lookupRuntimeShim? sym with
  | none => false
  | some abi => abi.paramTys == argTys && abi.retTy == retTy

def toLLVMExtern (abi : RuntimeShimAbi) : LLVMExtern :=
  { name := abi.symbol, retTy := abi.retTy, paramTys := abi.paramTys }

end LeanNative.Backend.RuntimeAbi
