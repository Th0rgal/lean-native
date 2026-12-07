import LeanNative.Backend.TargetIR
import LeanNative.Backend.LLVMAst.Syntax

/-!
# Closed Runtime-ABI Registry (`LeanNative.Backend.RuntimeAbi`)

Enumerates the exact 1-to-1 C-ABI signatures of `runtime/lean_native_rt.c` helpers used by `LNIR0`
heap, reference-counting, boxing, and `Init` runtime calls. Fail-closed validation ensures every
external runtime call emitted into `LLVMAst` matches its exact parameter types and return type,
and `scripts/check_runtime_abi_sync.py` enforces two-way bijection with `runtime/lean_native_rt.c`.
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
  [ { symbol := "lean_native_rt_box", paramTys := [.int .i64], retTy := .ptr 0 }
  , { symbol := "lean_native_rt_unbox", paramTys := [.ptr 0], retTy := .int .i64 }
  , { symbol := "lean_native_rt_is_scalar", paramTys := [.ptr 0], retTy := .int .i8 }
  , { symbol := "lean_native_rt_box_uint32", paramTys := [.int .i32], retTy := .ptr 0 }
  , { symbol := "lean_native_rt_unbox_uint32", paramTys := [.ptr 0], retTy := .int .i32 }
  , { symbol := "lean_native_rt_box_uint64", paramTys := [.int .i64], retTy := .ptr 0 }
  , { symbol := "lean_native_rt_unbox_uint64", paramTys := [.ptr 0], retTy := .int .i64 }
  , { symbol := "lean_native_rt_box_usize", paramTys := [.int .i64], retTy := .ptr 0 }
  , { symbol := "lean_native_rt_unbox_usize", paramTys := [.ptr 0], retTy := .int .i64 }
  , { symbol := "lean_native_rt_inc", paramTys := [.ptr 0], retTy := .void }
  , { symbol := "lean_native_rt_dec", paramTys := [.ptr 0], retTy := .void }
  , { symbol := "lean_native_rt_inc_ref", paramTys := [.ptr 0], retTy := .void }
  , { symbol := "lean_native_rt_dec_ref", paramTys := [.ptr 0], retTy := .void }
  , { symbol := "lean_native_rt_is_exclusive_obj", paramTys := [.ptr 0], retTy := .int .i8 }
  , { symbol := "lean_native_rt_obj_tag", paramTys := [.ptr 0], retTy := .int .i32 }
  , { symbol := "lean_native_rt_alloc_ctor", paramTys := [.int .i32, .int .i32, .int .i32], retTy := .ptr 0 }
  , { symbol := "lean_native_rt_reuse_or_alloc_ctor", paramTys := [.ptr 0, .int .i32, .int .i32, .int .i32], retTy := .ptr 0 }
  , { symbol := "lean_native_rt_ctor_num_objs", paramTys := [.ptr 0], retTy := .int .i32 }
  , { symbol := "lean_native_rt_ctor_get", paramTys := [.ptr 0, .int .i32], retTy := .ptr 0 }
  , { symbol := "lean_native_rt_ctor_set", paramTys := [.ptr 0, .int .i32, .ptr 0], retTy := .void }
  , { symbol := "lean_native_rt_ctor_set_tag", paramTys := [.ptr 0, .int .i8], retTy := .void }
  , { symbol := "lean_native_rt_ctor_get_uint8", paramTys := [.ptr 0, .int .i32], retTy := .int .i8 }
  , { symbol := "lean_native_rt_ctor_set_uint8", paramTys := [.ptr 0, .int .i32, .int .i8], retTy := .void }
  , { symbol := "lean_native_rt_ctor_get_uint16", paramTys := [.ptr 0, .int .i32], retTy := .int .i16 }
  , { symbol := "lean_native_rt_ctor_set_uint16", paramTys := [.ptr 0, .int .i32, .int .i16], retTy := .void }
  , { symbol := "lean_native_rt_ctor_get_uint32", paramTys := [.ptr 0, .int .i32], retTy := .int .i32 }
  , { symbol := "lean_native_rt_ctor_set_uint32", paramTys := [.ptr 0, .int .i32, .int .i32], retTy := .void }
  , { symbol := "lean_native_rt_ctor_get_uint64", paramTys := [.ptr 0, .int .i32], retTy := .int .i64 }
  , { symbol := "lean_native_rt_ctor_set_uint64", paramTys := [.ptr 0, .int .i32, .int .i64], retTy := .void }
  , { symbol := "lean_native_rt_ptr_eq", paramTys := [.ptr 0, .ptr 0], retTy := .int .i8 }
  , { symbol := "lean_native_rt_nat_add", paramTys := [.ptr 0, .ptr 0], retTy := .ptr 0 }
  , { symbol := "lean_native_rt_nat_dec_eq", paramTys := [.ptr 0, .ptr 0], retTy := .int .i8 }
  , { symbol := "lean_native_rt_nat_dec_le", paramTys := [.ptr 0, .ptr 0], retTy := .int .i8 }
  , { symbol := "lean_native_rt_array_get_size", paramTys := [.ptr 0], retTy := .ptr 0 }
  , { symbol := "lean_native_rt_array_size", paramTys := [.ptr 0], retTy := .int .i64 }
  , { symbol := "lean_native_rt_array_uget", paramTys := [.ptr 0, .int .i64], retTy := .ptr 0 }
  , { symbol := "lean_native_rt_array_uget_borrowed", paramTys := [.ptr 0, .int .i64], retTy := .ptr 0 }
  , { symbol := "lean_native_rt_array_to_list", paramTys := [.ptr 0], retTy := .ptr 0 }
  , { symbol := "lean_native_rt_mk_empty_array_with_capacity", paramTys := [.ptr 0], retTy := .ptr 0 }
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
