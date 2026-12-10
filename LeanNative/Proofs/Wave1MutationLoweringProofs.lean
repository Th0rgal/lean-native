import LeanNative.IR.LCNFIngest
import LeanNative.Backend.RuntimeAbi
import LeanNative.Backend.LLVMLower
import LeanNative.Semantics.Wave1Specs
import LeanNative.Proofs.Wave1ClosureLoweringProofs

/-!
# Wave 1 Row 2: exclusive in-place mutation lowering (`LeanNative.Proofs.Wave1MutationLoweringProofs`)

Post-`expandResetReuse` impure LCNF allocates a constructor with its object fields only and fills
the scalar area afterwards (`uset` / `sset`), then rewrites fields and tags in place (`oset`,
`setTag`). `LCNFIngest` lowers these to `lean_native_rt_ctor_set{,_usize,_uint*,_tag}` and reserves
the full `usize * 8 + ssize` scalar area at allocation.

1. The runtime ABI accepts the seven store shims; `ssetShim?` dispatches by scalar width.
2. The reserved scalar area has exactly `usize * 8 + ssize` bytes, and a constructor + `uset` +
   `sset` + `oset` + `setTag` declaration lowers 1-to-1 and passes `lowerModuleChecked`.
3. A `Heap` model of the shims meets `Wave1Specs.exclusiveObjSetContract`,
   `exclusiveScalarSetContract`, and `exclusiveTagSetContract`, and the lowered declaration runs
   under `OmniEval` to the expected value and heap.
4. Without the reserved scalar area the first scalar store fails its bounds check (`¬ RefinesOn`),
   and a `ctor_set` without the `rc = 1` guard breaks the contract and changes a shared root.
-/

namespace LeanNative.Proofs.Wave1Mutation

open Lean (Name FVarId Expr mkConst)
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.IR.LCNFIngest
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.RuntimeAbi
open LeanNative.Backend.LLVMLower
open LeanNative.Semantics
open LeanNative.Semantics.Wave1Specs
open LeanNative.Proofs.Wave1Closure

/-! ## 1. Runtime ABI and width dispatch -/

/-- The seven exclusive-store shims and their C signatures. -/
def storeShimAbis : List (String × List LLVMType × LLVMType) :=
  [ ("lean_native_rt_ctor_set", [.ptr 0, .int .i32, .ptr 0], .void)
  , ("lean_native_rt_ctor_set_usize", [.ptr 0, .int .i32, .int .i64], .void)
  , ("lean_native_rt_ctor_set_uint8", [.ptr 0, .int .i32, .int .i8], .void)
  , ("lean_native_rt_ctor_set_uint16", [.ptr 0, .int .i32, .int .i16], .void)
  , ("lean_native_rt_ctor_set_uint32", [.ptr 0, .int .i32, .int .i32], .void)
  , ("lean_native_rt_ctor_set_uint64", [.ptr 0, .int .i32, .int .i64], .void)
  , ("lean_native_rt_ctor_set_tag", [.ptr 0, .int .i8], .void) ]

theorem storeShims_abi :
    storeShimAbis.all (fun (s, ps, r) => validateRuntimeShimCall s ps r) = true := by
  decide

theorem storeShims_reject_bad_abi :
    validateRuntimeShimCall "lean_native_rt_ctor_set" [.ptr 0, .int .i32, .ptr 0] (.ptr 0) = false ∧
    validateRuntimeShimCall "lean_native_rt_ctor_set_uint64" [.ptr 0, .int .i32, .int .i32] .void = false ∧
    validateRuntimeShimCall "lean_native_rt_ctor_set_tag" [.ptr 0, .int .i32] .void = false ∧
    validateRuntimeShimCall "lean_native_rt_ctor_set_usize" [.ptr 0, .int .i64] .void = false := by
  decide

/-- `sset` picks the store shim by the stored field's width; `Float` is not a word and is rejected. -/
theorem ssetShim_dispatch :
    ssetShim? (mkConst ``UInt8) = .ok ("lean_native_rt_ctor_set_uint8", .i8) ∧
    ssetShim? (mkConst ``UInt16) = .ok ("lean_native_rt_ctor_set_uint16", .i16) ∧
    ssetShim? (mkConst ``UInt32) = .ok ("lean_native_rt_ctor_set_uint32", .i32) ∧
    ssetShim? (mkConst ``UInt64) = .ok ("lean_native_rt_ctor_set_uint64", .i64) ∧
    (ssetShim? (mkConst ``Float)).toOption = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The constructor-initialisation store also dispatches by width (`usize` stores 8 bytes). -/
theorem ctorSetScalarShim_dispatch :
    ctorSetScalarShim? .i8 = some ("lean_native_rt_ctor_set_uint8", .i8) ∧
    ctorSetScalarShim? .i16 = some ("lean_native_rt_ctor_set_uint16", .i16) ∧
    ctorSetScalarShim? .i32 = some ("lean_native_rt_ctor_set_uint32", .i32) ∧
    ctorSetScalarShim? .i64 = some ("lean_native_rt_ctor_set_uint64", .i64) ∧
    ctorSetScalarShim? .usize = some ("lean_native_rt_ctor_set_uint64", .i64) ∧
    ctorSetScalarShim? .i1 = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Scalar area reservation and lowering -/

theorem byteSize_pos (s : ScalarTy) : 0 < s.byteSize := by
  cases s <;> decide

/-- Padding for `n` bytes, given at least `n` steps of fuel, covers exactly `n` bytes. -/
theorem scalarPaddingTys_bytes : ∀ fuel n, n ≤ fuel →
    ((scalarPaddingTys fuel n).map ScalarTy.byteSize).sum = n
  | 0, n, h => by simp [scalarPaddingTys]; omega
  | fuel + 1, n, h => by
    unfold scalarPaddingTys
    by_cases h0 : n = 0
    · simp [h0]
    · have hne : (n == 0) = false := by simp [h0]
      simp only [hne, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons]
      by_cases h8 : n ≥ 8
      · simp only [h8, ite_true]
        have := scalarPaddingTys_bytes fuel (n - ScalarTy.i64.byteSize)
          (by simp [ScalarTy.byteSize]; omega)
        simp only [ScalarTy.byteSize] at this ⊢; omega
      · by_cases h4 : n ≥ 4
        · simp only [h8, h4, ite_true, ite_false]
          have := scalarPaddingTys_bytes fuel (n - ScalarTy.i32.byteSize)
            (by simp [ScalarTy.byteSize]; omega)
          simp only [ScalarTy.byteSize] at this ⊢; omega
        · by_cases h2 : n ≥ 2
          · simp only [h8, h4, h2, ite_true, ite_false]
            have := scalarPaddingTys_bytes fuel (n - ScalarTy.i16.byteSize)
              (by simp [ScalarTy.byteSize]; omega)
            simp only [ScalarTy.byteSize] at this ⊢; omega
          · simp only [h8, h4, h2, ite_false]
            have := scalarPaddingTys_bytes fuel (n - ScalarTy.i8.byteSize)
              (by simp [ScalarTy.byteSize]; omega)
            simp only [ScalarTy.byteSize] at this ⊢; omega

/-- A constructor allocated with no scalar arguments reserves exactly `usize * 8 + ssize` bytes:
one `.usize` slot per `uset` field, then the `sset` area. -/
theorem ctorPaddingTys_bytes (cinfo : Lean.Compiler.LCNF.CtorInfo) :
    ((ctorPaddingTys cinfo 0).map ScalarTy.byteSize).sum = cinfo.usize * 8 + cinfo.ssize := by
  have hrep : ∀ k, (List.replicate k (8 : Nat)).sum = k * 8 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]; omega
  simp only [ctorPaddingTys, BEq.rfl, ite_true, List.map_append, List.sum_append, List.map_replicate,
    ScalarTy.byteSize]
  rw [scalarPaddingTys_bytes cinfo.ssize cinfo.ssize (Nat.le_refl _), hrep]

/-- With some scalar bytes already supplied, the padding covers exactly the rest. -/
theorem ctorPaddingTys_bytes_rest (cinfo : Lean.Compiler.LCNF.CtorInfo) (have_ : Nat) (h0 : have_ ≠ 0)
    (hle : have_ ≤ cinfo.usize * 8 + cinfo.ssize) :
    ((ctorPaddingTys cinfo have_).map ScalarTy.byteSize).sum + have_ = cinfo.usize * 8 + cinfo.ssize := by
  have hne : (have_ == 0) = false := by simp [h0]
  simp only [ctorPaddingTys, hne, Bool.false_eq_true, ite_false]
  rw [scalarPaddingTys_bytes _ _ (Nat.sub_le _ _)]
  omega

def objTy : Expr := mkConst `obj

def lcnfParam (n : Name) (t : Expr) : Lean.Compiler.LCNF.Param .impure :=
  { fvarId := { name := n }, binderName := n, type := t, borrow := false }

def mutParams : Array (Lean.Compiler.LCNF.Param .impure) :=
  #[lcnfParam `p objTy, lcnfParam `q objTy, lcnfParam `w (mkConst ``USize), lcnfParam `b (mkConst ``UInt64)]

/-- `Foo.mk` with one object field, one `usize` field, and 8 scalar bytes. -/
def fooMk : Lean.Compiler.LCNF.CtorInfo := ⟨`Foo.mk, 0, 1, 1, 8⟩

/-- `let c := Foo.mk p; uset c[1] := w; sset c[2, 0] := b; oset c[0] := q; setTag c 1; return c`. -/
def mutLCNF : Lean.Compiler.LCNF.Decl .impure :=
  { toSignature := { name := `mutFoo, levelParams := [], type := objTy, params := mutParams, safe := true }
    value := .code
      (.let { fvarId := fvarOf `c, binderName := `c, type := objTy, value := .ctor fooMk #[.fvar (fvarOf `p)] }
        (.uset (fvarOf `c) 1 (fvarOf `w)
          (.sset (fvarOf `c) 2 0 (fvarOf `b) (mkConst ``UInt64)
            (.oset (fvarOf `c) 0 (.fvar (fvarOf `q))
              (.setTag (fvarOf `c) 1 (.return (fvarOf `c)))))))
    recursive := false, inlineAttr? := none }

/-- The lowered body after the zero padding and the allocation. -/
def mutStores : Code :=
  .letLit 7 (.scalar .i32) (i32Lit 1)
    (.call 8 .unit "lean_native_rt_ctor_set_usize" [6, 7, 2]
      (.letLit 9 (.scalar .i32) (i32Lit 16)
        (.call 10 .unit "lean_native_rt_ctor_set_uint64" [6, 9, 3]
          (.letLit 11 (.scalar .i32) (i32Lit 0)
            (.call 12 .unit "lean_native_rt_ctor_set" [6, 11, 1]
              (.letLit 13 (.scalar .i8) (.word .i8 (BitVec.ofNat 64 1))
                (.call 14 .unit "lean_native_rt_ctor_set_tag" [6, 13] (.ret 6))))))))

def mutBody : Code :=
  .letLit 4 (.scalar .usize) (.word .usize 0#64)
    (.letLit 5 (.scalar .i64) (.word .i64 0#64)
      (.alloc 6 0 [0] [(4, .usize), (5, .i64)] mutStores))

def mutLowered : LNIR0.Decl :=
  { name := mangleDeclName "" `mutFoo
    params := [ objP 0 `p, objP 1 `q
              , { id := 2, name := (`w).toString, ty := .scalar .usize }
              , { id := 3, name := (`b).toString, ty := .scalar .i64 } ]
    retTy := .obj, body := mutBody }

theorem mut_lowers_1to1 : lowerImpureDecl mutLCNF "" = .ok mutLowered := by
  rfl

/-- The lowered declaration under its C symbol. -/
def mutModule : LNIR0.Module :=
  { moduleName := "wave1_mutation"
    decls :=
      [ { name := "l_mutFoo"
          params := [ { id := 0, name := "p", ty := .obj }, { id := 1, name := "q", ty := .obj }
                    , { id := 2, name := "w", ty := .scalar .usize }, { id := 3, name := "b", ty := .scalar .i64 } ]
          retTy := .obj, body := mutBody } ] }

/-- The LLVM module `assembleModule` produces for `mutModule`. -/
def mutLLVM : LLVMModule :=
  { dataLayout := "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128",
    triple := "x86_64-unknown-linux-gnu",
    globals := [],
    externs := [{ name := "lean_native_rt_alloc_ctor",
                  retTy := LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                  paramTys := [LeanNative.Backend.LLVMAst.LLVMType.int (LeanNative.Backend.TargetIR.IntWidth.i32),
                               LeanNative.Backend.LLVMAst.LLVMType.int (LeanNative.Backend.TargetIR.IntWidth.i32),
                               LeanNative.Backend.LLVMAst.LLVMType.int (LeanNative.Backend.TargetIR.IntWidth.i32)] },
                { name := "lean_native_rt_ctor_set",
                  retTy := LeanNative.Backend.LLVMAst.LLVMType.void,
                  paramTys := [LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                               LeanNative.Backend.LLVMAst.LLVMType.int (LeanNative.Backend.TargetIR.IntWidth.i32),
                               LeanNative.Backend.LLVMAst.LLVMType.ptr 0] },
                { name := "lean_native_rt_ctor_set_uint64",
                  retTy := LeanNative.Backend.LLVMAst.LLVMType.void,
                  paramTys := [LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                               LeanNative.Backend.LLVMAst.LLVMType.int (LeanNative.Backend.TargetIR.IntWidth.i32),
                               LeanNative.Backend.LLVMAst.LLVMType.int (LeanNative.Backend.TargetIR.IntWidth.i64)] },
                { name := "lean_native_rt_ctor_set_usize",
                  retTy := LeanNative.Backend.LLVMAst.LLVMType.void,
                  paramTys := [LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                               LeanNative.Backend.LLVMAst.LLVMType.int (LeanNative.Backend.TargetIR.IntWidth.i32),
                               LeanNative.Backend.LLVMAst.LLVMType.int (LeanNative.Backend.TargetIR.IntWidth.i64)] },
                { name := "lean_native_rt_ctor_set_tag",
                  retTy := LeanNative.Backend.LLVMAst.LLVMType.void,
                  paramTys := [LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                               LeanNative.Backend.LLVMAst.LLVMType.int (LeanNative.Backend.TargetIR.IntWidth.i8)],
                  paramExtAttrs := [none, some .zeroext] }],
    fns := [{ name := "l_mutFoo",
              retTy := LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
              params := [{ name := "v0_0", ty := LeanNative.Backend.LLVMAst.LLVMType.ptr 0, attrs := [] },
                         { name := "v1_1", ty := LeanNative.Backend.LLVMAst.LLVMType.ptr 0, attrs := [] },
                         { name := "v2_2",
                           ty := LeanNative.Backend.LLVMAst.LLVMType.int (LeanNative.Backend.TargetIR.IntWidth.i64),
                           attrs := [] },
                         { name := "v3_3",
                           ty := LeanNative.Backend.LLVMAst.LLVMType.int (LeanNative.Backend.TargetIR.IntWidth.i64),
                           attrs := [] }],
              cc := LeanNative.Backend.LLVMAst.CallingConv.ccc,
              blocks := [{ label := "entry",
                           phis := [],
                           body := [LeanNative.Backend.LLVMAst.LLVMInstr.call
                                      (some "v6_4")
                                      (LeanNative.Backend.LLVMAst.LLVMType.ptr 0)
                                      "lean_native_rt_alloc_ctor"
                                      [(LeanNative.Backend.LLVMAst.LLVMType.int
                                          (LeanNative.Backend.TargetIR.IntWidth.i32),
                                        LeanNative.Backend.LLVMAst.Operand.constInt
                                          (LeanNative.Backend.TargetIR.IntWidth.i32)
                                          0x00000000#32),
                                       (LeanNative.Backend.LLVMAst.LLVMType.int
                                          (LeanNative.Backend.TargetIR.IntWidth.i32),
                                        LeanNative.Backend.LLVMAst.Operand.constInt
                                          (LeanNative.Backend.TargetIR.IntWidth.i32)
                                          0x00000001#32),
                                       (LeanNative.Backend.LLVMAst.LLVMType.int
                                          (LeanNative.Backend.TargetIR.IntWidth.i32),
                                        LeanNative.Backend.LLVMAst.Operand.constInt
                                          (LeanNative.Backend.TargetIR.IntWidth.i32)
                                          0x00000010#32)]
                                      (LeanNative.Backend.LLVMAst.CallingConv.ccc),
                                    LeanNative.Backend.LLVMAst.LLVMInstr.call
                                      none
                                      (LeanNative.Backend.LLVMAst.LLVMType.void)
                                      "lean_native_rt_ctor_set"
                                      [(LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                                        LeanNative.Backend.LLVMAst.Operand.reg "v6_4"),
                                       (LeanNative.Backend.LLVMAst.LLVMType.int
                                          (LeanNative.Backend.TargetIR.IntWidth.i32),
                                        LeanNative.Backend.LLVMAst.Operand.constInt
                                          (LeanNative.Backend.TargetIR.IntWidth.i32)
                                          0x00000000#32),
                                       (LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                                        LeanNative.Backend.LLVMAst.Operand.reg "v0_0")]
                                      (LeanNative.Backend.LLVMAst.CallingConv.ccc),
                                    LeanNative.Backend.LLVMAst.LLVMInstr.call
                                      none
                                      (LeanNative.Backend.LLVMAst.LLVMType.void)
                                      "lean_native_rt_ctor_set_uint64"
                                      [(LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                                        LeanNative.Backend.LLVMAst.Operand.reg "v6_4"),
                                       (LeanNative.Backend.LLVMAst.LLVMType.int
                                          (LeanNative.Backend.TargetIR.IntWidth.i32),
                                        LeanNative.Backend.LLVMAst.Operand.constInt
                                          (LeanNative.Backend.TargetIR.IntWidth.i32)
                                          0x00000008#32),
                                       (LeanNative.Backend.LLVMAst.LLVMType.int
                                          (LeanNative.Backend.TargetIR.IntWidth.i64),
                                        LeanNative.Backend.LLVMAst.Operand.constInt
                                          (LeanNative.Backend.TargetIR.IntWidth.i64)
                                          0x0000000000000000#64)]
                                      (LeanNative.Backend.LLVMAst.CallingConv.ccc),
                                    LeanNative.Backend.LLVMAst.LLVMInstr.call
                                      none
                                      (LeanNative.Backend.LLVMAst.LLVMType.void)
                                      "lean_native_rt_ctor_set_uint64"
                                      [(LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                                        LeanNative.Backend.LLVMAst.Operand.reg "v6_4"),
                                       (LeanNative.Backend.LLVMAst.LLVMType.int
                                          (LeanNative.Backend.TargetIR.IntWidth.i32),
                                        LeanNative.Backend.LLVMAst.Operand.constInt
                                          (LeanNative.Backend.TargetIR.IntWidth.i32)
                                          0x00000010#32),
                                       (LeanNative.Backend.LLVMAst.LLVMType.int
                                          (LeanNative.Backend.TargetIR.IntWidth.i64),
                                        LeanNative.Backend.LLVMAst.Operand.constInt
                                          (LeanNative.Backend.TargetIR.IntWidth.i64)
                                          0x0000000000000000#64)]
                                      (LeanNative.Backend.LLVMAst.CallingConv.ccc),
                                    LeanNative.Backend.LLVMAst.LLVMInstr.call
                                      none
                                      (LeanNative.Backend.LLVMAst.LLVMType.void)
                                      "lean_native_rt_ctor_set_usize"
                                      [(LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                                        LeanNative.Backend.LLVMAst.Operand.reg "v6_4"),
                                       (LeanNative.Backend.LLVMAst.LLVMType.int
                                          (LeanNative.Backend.TargetIR.IntWidth.i32),
                                        LeanNative.Backend.LLVMAst.Operand.constInt
                                          (LeanNative.Backend.TargetIR.IntWidth.i32)
                                          0x00000001#32),
                                       (LeanNative.Backend.LLVMAst.LLVMType.int
                                          (LeanNative.Backend.TargetIR.IntWidth.i64),
                                        LeanNative.Backend.LLVMAst.Operand.reg "v2_2")]
                                      (LeanNative.Backend.LLVMAst.CallingConv.ccc),
                                    LeanNative.Backend.LLVMAst.LLVMInstr.call
                                      none
                                      (LeanNative.Backend.LLVMAst.LLVMType.void)
                                      "lean_native_rt_ctor_set_uint64"
                                      [(LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                                        LeanNative.Backend.LLVMAst.Operand.reg "v6_4"),
                                       (LeanNative.Backend.LLVMAst.LLVMType.int
                                          (LeanNative.Backend.TargetIR.IntWidth.i32),
                                        LeanNative.Backend.LLVMAst.Operand.constInt
                                          (LeanNative.Backend.TargetIR.IntWidth.i32)
                                          0x00000010#32),
                                       (LeanNative.Backend.LLVMAst.LLVMType.int
                                          (LeanNative.Backend.TargetIR.IntWidth.i64),
                                        LeanNative.Backend.LLVMAst.Operand.reg "v3_3")]
                                      (LeanNative.Backend.LLVMAst.CallingConv.ccc),
                                    LeanNative.Backend.LLVMAst.LLVMInstr.call
                                      none
                                      (LeanNative.Backend.LLVMAst.LLVMType.void)
                                      "lean_native_rt_ctor_set"
                                      [(LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                                        LeanNative.Backend.LLVMAst.Operand.reg "v6_4"),
                                       (LeanNative.Backend.LLVMAst.LLVMType.int
                                          (LeanNative.Backend.TargetIR.IntWidth.i32),
                                        LeanNative.Backend.LLVMAst.Operand.constInt
                                          (LeanNative.Backend.TargetIR.IntWidth.i32)
                                          0x00000000#32),
                                       (LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                                        LeanNative.Backend.LLVMAst.Operand.reg "v1_1")]
                                      (LeanNative.Backend.LLVMAst.CallingConv.ccc),
                                    LeanNative.Backend.LLVMAst.LLVMInstr.call
                                      none
                                      (LeanNative.Backend.LLVMAst.LLVMType.void)
                                      "lean_native_rt_ctor_set_tag"
                                      [(LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                                        LeanNative.Backend.LLVMAst.Operand.reg "v6_4"),
                                       (LeanNative.Backend.LLVMAst.LLVMType.int (LeanNative.Backend.TargetIR.IntWidth.i8),
                                        LeanNative.Backend.LLVMAst.Operand.constInt
                                          (LeanNative.Backend.TargetIR.IntWidth.i8)
                                          0x01#8)]
                                      (LeanNative.Backend.LLVMAst.CallingConv.ccc)],
                           term := LeanNative.Backend.LLVMAst.Terminator.ret
                                     (some (LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                                       LeanNative.Backend.LLVMAst.Operand.reg "v6_4")) }] }] }

theorem mutLLVM_wf : WellFormed mutLLVM := by
  simp only [WellFormed, WellFormedFn, WellFormedBlock, WellFormedInstr, WellFormedTerm, WellFormedOp,
    WellFormedRawOp, WellFormedParam, WellFormedExtern, KnownExtAttrs, WellFormedPhi, WellFormedGlobal, mutLLVM,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and, ne_eq,
    reduceCtorEq, not_false_eq_true, Option.some.injEq, forall_eq']
  repeat' constructor
  all_goals first | exact validHeaderStr_of_check (by decide +kernel) | decide +kernel

theorem mutModule_assembles : assembleModule mutModule .x86_64 = some mutLLVM := by
  decide +kernel

theorem mutModule_lowered : lowerModuleChecked mutModule .x86_64 = some mutLLVM := by
  rw [lowerModuleChecked, mutModule_assembles, Option.bind_some, verifyModuleRoundtrip_of_wf mutLLVM_wf]

theorem mutModule_roundtrip : parseModule (PP.ppModule mutLLVM) = some mutLLVM :=
  ppModule_roundtrip mutLLVM mutLLVM_wf

/-- `Foo.mk` reserves one `.usize` slot and one `.i64` slot: 16 bytes for `uset c[1]` and `sset c[2, 0]`. -/
theorem fooMk_reserves : ctorPaddingTys fooMk 0 = [.usize, .i64] ∧
    ((ctorPaddingTys fooMk 0).map ScalarTy.byteSize).sum = fooMk.usize * 8 + fooMk.ssize := by
  exact ⟨rfl, ctorPaddingTys_bytes fooMk⟩

/-! ## 3. Runtime model over `Heap` and the `Wave1Specs` contracts -/

/-- Index of the scalar slot that starts `off` bytes into the scalar area. -/
def scalarSlotAt? : Nat → List (ScalarTy × BitVec 64) → Option Nat
  | _, [] => none
  | off, (s, _) :: rest =>
    if off = 0 then some 0
    else if off < s.byteSize then none
    else (scalarSlotAt? (off - s.byteSize) rest).map (· + 1)

/-- Size in bytes of a scalar area. -/
def scalarBytes (scalars : List (ScalarTy × BitVec 64)) : Nat :=
  (scalars.map (·.1.byteSize)).sum

/-- Byte offset of slot `idx` within the scalar area. -/
def slotByteOff (scalars : List (ScalarTy × BitVec 64)) (idx : Nat) : Nat :=
  ((scalars.take idx).map (·.1.byteSize)).sum

/-- `lean_ctor_set(o, i, x)`: exclusive raw store of object field `i`. -/
def rtCtorSet (h : Heap) (a : Addr) (i : Nat) (x : Val) : Option Heap :=
  match h.lookup? a with
  | some o =>
    if o.rc = 1 ∧ i < o.objs.length ∧ valWellFormed (h.eraseCell a) x = true then
      some (h.writeCell a { o with objs := o.objs.set i x })
    else none
  | none => none

/-- `lean_ctor_set_uintN(o, byteOff, v)` / `lean_ctor_set_usize`: exclusive store of a `ty` word at
`byteOff` bytes from the first field, inside the scalar area and onto a slot of the same type. -/
def rtCtorSetScalar (h : Heap) (a : Addr) (byteOff : Nat) (ty : ScalarTy) (bv : BitVec 64) : Option Heap :=
  match h.lookup? a with
  | some o =>
    if o.rc = 1 ∧ 8 * o.objs.length ≤ byteOff ∧
        byteOff + ty.byteSize ≤ 8 * o.objs.length + scalarBytes o.scalars then
      match scalarSlotAt? (byteOff - 8 * o.objs.length) o.scalars with
      | some idx =>
        match o.scalars[idx]? with
        | some (ty', _) =>
          if ty' = ty then some (h.writeCell a { o with scalars := o.scalars.set idx (ty, ty.clamp bv) })
          else none
        | none => none
      | none => none
    else none
  | none => none

/-- `lean_ctor_set_tag(o, t)`: exclusive tag store. -/
def rtCtorSetTag (h : Heap) (a : Addr) (tag : Nat) : Option Heap :=
  match h.lookup? a with
  | some o => if o.rc = 1 then some (h.writeCell a { o with tag := tag }) else none
  | none => none

/-- The byte-offset store, addressed by slot index. -/
def scalarSetBySlot (h : Heap) (a : Addr) (idx : Nat) (ty : ScalarTy) (bv : BitVec 64) : Option Heap :=
  match h.lookup? a with
  | some o => rtCtorSetScalar h a (8 * o.objs.length + slotByteOff o.scalars idx) ty bv
  | none => none

theorem slotAt_slotByteOff : ∀ (scalars : List (ScalarTy × BitVec 64)) (idx : Nat),
    idx < scalars.length → scalarSlotAt? (slotByteOff scalars idx) scalars = some idx
  | [], _, h => absurd h (by simp)
  | (s, v) :: rest, 0, _ => by simp [scalarSlotAt?, slotByteOff]
  | (s, v) :: rest, idx + 1, h => by
    have hpos := byteSize_pos s
    have ih := slotAt_slotByteOff rest idx (by simpa using h)
    have hoff : slotByteOff ((s, v) :: rest) (idx + 1) = s.byteSize + slotByteOff rest idx := by
      simp [slotByteOff]
    have h1 : ¬ (s.byteSize + slotByteOff rest idx = 0) := by omega
    have h2 : ¬ (s.byteSize + slotByteOff rest idx < s.byteSize) := by omega
    rw [hoff]
    simp only [scalarSlotAt?, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left, ih, Option.map_some]

theorem slotByteOff_add_le : ∀ (scalars : List (ScalarTy × BitVec 64)) (idx : Nat) (ty : ScalarTy)
    (old : BitVec 64), scalars[idx]? = some (ty, old) →
    slotByteOff scalars idx + ty.byteSize ≤ scalarBytes scalars
  | [], _, _, _, h => by simp at h
  | (s, v) :: rest, 0, ty, old, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [slotByteOff, scalarBytes]
  | (s, v) :: rest, idx + 1, ty, old, h => by
    have ih := slotByteOff_add_le rest idx ty old (by simpa using h)
    simp only [slotByteOff, scalarBytes, List.take_succ_cons, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem slotByteOff_of_ge (scalars : List (ScalarTy × BitVec 64)) (idx : Nat) (h : scalars.length ≤ idx) :
    slotByteOff scalars idx = scalarBytes scalars := by
  simp [slotByteOff, scalarBytes, List.take_of_length_le h]

theorem rtCtorSet_contract : exclusiveObjSetContract rtCtorSet := by
  intro h a idx newVal
  refine ⟨fun h' hSome => ?_, fun ⟨o, hLook, hRc, hIdx, hWf⟩ => by
    simp [rtCtorSet, hLook, hRc, hIdx, hWf]⟩
  unfold rtCtorSet at hSome
  split at hSome
  · next o hLook =>
    split at hSome
    · next hCond =>
      obtain ⟨hRc, hIdx, hWf⟩ := hCond
      cases hSome
      exact ⟨o, ⟨hLook, hRc, hIdx, hWf⟩, exclusiveWrite_writeCell _ _ _ (by simp [hRc])⟩
    · simp at hSome
  · simp at hSome

theorem scalarSetBySlot_contract : exclusiveScalarSetContract scalarSetBySlot := by
  intro h a idx ty bv
  constructor
  · intro h' hSome
    unfold scalarSetBySlot rtCtorSetScalar at hSome
    cases hLook : h.lookup? a with
    | none => simp [hLook] at hSome
    | some o =>
      simp only [hLook] at hSome
      split at hSome
      · next hCond =>
        obtain ⟨hRc, _, hBound⟩ := hCond
        by_cases hIdx : idx < o.scalars.length
        · rw [Nat.add_sub_cancel_left, slotAt_slotByteOff o.scalars idx hIdx] at hSome
          simp only at hSome
          split at hSome
          · next ty' old hAt =>
            split at hSome
            · next hTy =>
              subst hTy
              cases hSome
              exact ⟨o, ⟨hLook, hRc, old, hAt⟩, exclusiveWrite_writeCell _ _ _ (by simp [hRc])⟩
            · simp at hSome
          · simp at hSome
        · rw [slotByteOff_of_ge o.scalars idx (by omega)] at hBound
          have := byteSize_pos ty
          omega
      · simp at hSome
  · intro ⟨o, hLook, hRc, old, hAt⟩
    have hIdx : idx < o.scalars.length := by
      rcases Nat.lt_or_ge idx o.scalars.length with hl | hl
      · exact hl
      · rw [List.getElem?_eq_none hl] at hAt; cases hAt
    have hLe := slotByteOff_add_le o.scalars idx ty old hAt
    simp only [scalarSetBySlot, rtCtorSetScalar, hLook]
    rw [ite_eq_left ⟨hRc, by omega, by omega⟩, Nat.add_sub_cancel_left, slotAt_slotByteOff o.scalars idx hIdx]
    simp [hAt]

theorem rtCtorSetTag_contract : exclusiveTagSetContract rtCtorSetTag := by
  intro h a tag
  refine ⟨fun h' hSome => ?_, fun ⟨o, hLook, hRc⟩ => by simp [rtCtorSetTag, hLook, hRc]⟩
  unfold rtCtorSetTag at hSome
  split at hSome
  · next o hLook =>
    split at hSome
    · next hRc =>
      cases hSome
      exact ⟨o, hLook, hRc, exclusiveWrite_writeCell _ _ _ (by simp [hRc])⟩
    · simp at hSome
  · simp at hSome

/-- `lean_native_rt_ctor_set_uintN` for word widths. -/
def scalarStoreShim : ScalarTy → Option String
  | .i8 => some "lean_native_rt_ctor_set_uint8"
  | .i16 => some "lean_native_rt_ctor_set_uint16"
  | .i32 => some "lean_native_rt_ctor_set_uint32"
  | .i64 => some "lean_native_rt_ctor_set_uint64"
  | .i1 | .usize => none

/-- The store shims on `Heap`. `ctor_set_usize` takes a word index; `ctor_set_uintN` a byte offset;
`ctor_set_tag` only writes constructor tags (`≤ 243`, below `LeanMaxCtorTag`). Each returns `unit`. -/
def storeExtCall (fn : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  (fn = "lean_native_rt_ctor_set" ∧ ∃ a i x h', args = [.ptr a, .word .i32 i, x] ∧
    rtCtorSet h a i.toNat x = some h' ∧ Q .unit h') ∨
  (fn = "lean_native_rt_ctor_set_usize" ∧ ∃ a i bv h', args = [.ptr a, .word .i32 i, .word .usize bv] ∧
    rtCtorSetScalar h a (8 * i.toNat) .usize bv = some h' ∧ Q .unit h') ∨
  (∃ ty a off bv h', scalarStoreShim ty = some fn ∧ args = [.ptr a, .word .i32 off, .word ty bv] ∧
    rtCtorSetScalar h a off.toNat ty bv = some h' ∧ Q .unit h') ∨
  (fn = "lean_native_rt_ctor_set_tag" ∧ ∃ a t h', args = [.ptr a, .word .i8 t] ∧ t.toNat ≤ 243 ∧
    rtCtorSetTag h a t.toNat = some h' ∧ Q .unit h')

def storeProg : ProgEnv := { decls := [], extCall := storeExtCall }

/-! ## 4. End-to-end `OmniEval` -/

def mutEnv : VarEnv := [(3, .word .i64 7#64), (2, .word .usize 5#64), (1, .imm 2), (0, .imm 1)]

def fooCell (tag : Nat) (objs : List Val) (u s : BitVec 64) : HeapObj :=
  { rc := 1, tag := tag, objs := objs, scalars := [(.usize, u), (.i64, s)] }

def mH1 : Heap := { cells := [(0, fooCell 0 [.imm 1] 0#64 0#64)], nextAddr := 1 }
def mH2 : Heap := { cells := [(0, fooCell 0 [.imm 1] 5#64 0#64)], nextAddr := 1 }
def mH3 : Heap := { cells := [(0, fooCell 0 [.imm 1] 5#64 7#64)], nextAddr := 1 }
def mH4 : Heap := { cells := [(0, fooCell 0 [.imm 2] 5#64 7#64)], nextAddr := 1 }
def mH5 : Heap := { cells := [(0, fooCell 1 [.imm 2] 5#64 7#64)], nextAddr := 1 }

/-- The allocation reserves the scalar area; the four stores fill it, overwrite the object field,
and retag the cell, all in place. -/
theorem mut_runs :
    OmniEval storeProg mutEnv [] {} mutBody (fun v h => v = .ptr 0 ∧ h = mH5) := by
  unfold mutBody mutStores
  refine OmniEval.letLit (OmniEval.letLit ?_)
  refine OmniEval.alloc (objVals := [.imm 1]) (scPairs := [(.usize, 0#64), (.i64, 0#64)])
    (v := .ptr 0) (h' := mH1) rfl rfl rfl ?_
  refine OmniEval.letLit ?_
  refine OmniEval.callExtern (argVals := [.ptr 0, .word .i32 1#64, .word .usize 5#64])
    (Qmid := fun v h => v = .unit ∧ h = mH2) rfl rfl
    (Or.inr (Or.inl ⟨rfl, 0, _, _, _, rfl, rfl, rfl, rfl⟩)) ?_
  rintro v hM ⟨rfl, rfl⟩
  refine OmniEval.letLit ?_
  refine OmniEval.callExtern (argVals := [.ptr 0, .word .i32 16#64, .word .i64 7#64])
    (Qmid := fun v h => v = .unit ∧ h = mH3) rfl rfl
    (Or.inr (Or.inr (Or.inl ⟨.i64, 0, _, _, _, rfl, rfl, rfl, rfl, rfl⟩))) ?_
  rintro v hM ⟨rfl, rfl⟩
  refine OmniEval.letLit ?_
  refine OmniEval.callExtern (argVals := [.ptr 0, .word .i32 0#64, .imm 2])
    (Qmid := fun v h => v = .unit ∧ h = mH4) rfl rfl
    (Or.inl ⟨rfl, 0, _, _, _, rfl, rfl, rfl, rfl⟩) ?_
  rintro v hM ⟨rfl, rfl⟩
  refine OmniEval.letLit ?_
  refine OmniEval.callExtern (argVals := [.ptr 0, .word .i8 1#64])
    (Qmid := fun v h => v = .unit ∧ h = mH5) rfl rfl
    (Or.inr (Or.inr (Or.inr ⟨rfl, 0, _, _, rfl, by decide, rfl, rfl, rfl⟩))) ?_
  rintro v hM ⟨rfl, rfl⟩
  exact OmniEval.ret rfl rfl ⟨rfl, rfl⟩

/-! ## 5. Mutants -/

/-- The lowered declaration with `ctorFields`'s scalar padding replaced by `[]`: the constructor is
allocated with no scalar area, as before the reservation fix. -/
def unreservedBody : Code :=
  .alloc 6 0 [0] [] mutStores

/-- After the unreserved allocation: no scalar slots at all. -/
def unreservedH1 : Heap :=
  { cells := [(0, { rc := 1, tag := 0, objs := [.imm 1], scalars := [] })], nextAddr := 1 }

def mutAdmitted (roots : List Addr) (env : VarEnv) (h : Heap) : Prop :=
  roots = [] ∧ env = mutEnv ∧ h = {}

/-- The caller observes the finished cell. -/
def mutObs (v : Val) (h : Heap) : Prop :=
  observe [] v h = observe [] (.ptr 0) mH5

theorem mutObs_closed : ObsClosed [] mutObs :=
  fun _ _ _ _ hEq hQ => hEq.symm.trans hQ

theorem scalarStoreShim_ne_usize (ty : ScalarTy) :
    scalarStoreShim ty ≠ some "lean_native_rt_ctor_set_usize" := by
  cases ty <;> simp [scalarStoreShim]

/-- Without the reserved scalar area, the `uset` store is out of bounds: the program gets stuck where
the lowered one finishes. -/
theorem unreserved_not_refines :
    ¬ RefinesOn storeProg storeProg mutAdmitted mutBody unreservedBody := by
  intro hRef
  have hMut := hRef [] mutEnv {} mutObs ⟨rfl, rfl, rfl⟩ mutObs_closed
    (OmniEval.mono mut_runs fun v h ⟨hv, hh⟩ => by subst hv hh; rfl)
  unfold unreservedBody mutStores at hMut
  have h1 := omniEval_letLit_inv (omniEval_alloc_inv (objVals := [.imm 1]) (v := .ptr 0)
    (h' := unreservedH1) hMut rfl rfl rfl)
  obtain ⟨Q1, hExt, _⟩ := omniEval_callExtern_inv
    (vs := [.ptr 0, .word .i32 1#64, .word .usize 5#64]) h1 rfl rfl
  rcases hExt with ⟨hfn, _⟩ | ⟨_, a, i, bv, h', hargs, hset, _⟩ | ⟨ty, _, _, _, _, hshim, _⟩ | ⟨hfn, _⟩
  · exact absurd hfn (by decide)
  · simp only [List.cons.injEq, Val.ptr.injEq, Val.word.injEq, true_and, and_true] at hargs
    obtain ⟨rfl, rfl, rfl⟩ := hargs
    rw [show rtCtorSetScalar unreservedH1 0 (8 * (1#64 : BitVec 64).toNat) .usize 5#64 = none from rfl] at hset
    cases hset
  · exact absurd hshim (scalarStoreShim_ne_usize ty)
  · exact absurd hfn (by decide)

/-- `ctor_set` without the `rc = 1` guard. -/
def unguardedCtorSet (h : Heap) (a : Addr) (i : Nat) (x : Val) : Option Heap :=
  match h.lookup? a with
  | some o =>
    if i < o.objs.length ∧ valWellFormed (h.eraseCell a) x = true then
      some (h.writeCell a { o with objs := o.objs.set i x })
    else none
  | none => none

/-- Cell 0 is shared (`rc = 2`): the caller holds it as a root. -/
def sharedCellHeap : Heap :=
  { cells := [(0, { rc := 2, tag := 0, objs := [.imm 1], scalars := [] })], nextAddr := 1 }

theorem unguardedCtorSet_not_contract : ¬ exclusiveObjSetContract unguardedCtorSet := by
  intro hC
  obtain ⟨o, ⟨hLook, hRc, _⟩, _⟩ := (hC sharedCellHeap 0 0 (.imm 9)).1 _ rfl
  rw [show sharedCellHeap.lookup? 0 = some { rc := 2, tag := 0, objs := [.imm 1], scalars := [] } from rfl]
    at hLook
  cases hLook
  exact absurd hRc (by decide)

/-- The unguarded store rewrites the shared cell under the caller's root; the guarded one refuses. -/
theorem unguardedCtorSet_corrupts_root :
    rtCtorSet sharedCellHeap 0 0 (.imm 9) = none ∧
    ∃ h', unguardedCtorSet sharedCellHeap 0 0 (.imm 9) = some h' ∧
      observe [0] .unit h' ≠ observe [0] .unit sharedCellHeap := by
  refine ⟨rfl, _, rfl, ?_⟩
  simp [observe, denote, denoteAux, denoteListAux, Heap.isLive, Heap.lookup?, Heap.writeCell, sharedCellHeap]

end LeanNative.Proofs.Wave1Mutation
