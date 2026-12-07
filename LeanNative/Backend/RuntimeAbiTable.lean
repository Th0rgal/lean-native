import LeanNative.IR.Types
import LeanNative.IR.AST
import LeanNative.Runtime.MtStTasksRuntime
import LeanNative.Runtime.ClosureRuntime
import LeanNative.Runtime.NatRuntime
import LeanNative.Runtime.NatConvRuntime
import LeanNative.Runtime.ArrayRuntime
import LeanNative.Runtime.ByteArrayRuntime
import LeanNative.Runtime.String
import LeanNative.Runtime.MixHash

/-!
# H3.4 (Slice 41, C5) Closed `RuntimeTable` ABI Registry for LLVM Emission

Single source of truth mapping every verified `lean_native_rt_*` shim from the closed
`RuntimeTable` families (`RtSym`, `ptrEqShim`, `IntSym`, `RnSym`, `CbSym`, `PanicSym`,
`ExprDataSym`, `panicNullaryShim`, `BaStrSym`, `StrExtSym`, `HostedIoFsSym`,
`WaveBContainersSym`, `MtStTasksSym`, and `ClosureRtSym.apply1..16` / `applyN` / `applyM`)
to its exact `AbiSig` and linkable C symbol (`lean_native_rt_*` in `lean_native_rt.c` or
`LEAN_EXPORT` `lean_apply_*` in `libleanshared.so`).

`LLVM.lean` uses this closed registry to:
1. Admit `lean_native_rt_*` calls strictly by verified symbol, target (hosted 64-bit CPU only),
   exact arity, and LLVM slot/return compatibility (C5);
2. Emit exact LLVM `declare` prototypes and argument/return coercions matching `lean_native_rt.c`
   and `libleanshared.so` (verified by `scripts/h3_runtime_sig_check.py`).
-/

namespace LeanNative.Backend

open LeanNative.IR
open LeanNative.Runtime

/-- One verified runtime shim ABI record derived from a closed `RuntimeTable` family. -/
structure RuntimeShimAbi where
  /-- The LNIR call symbol emitted by the bridge (e.g. `lean_native_rt_alloc_closure`). -/
  shim       : String
  /-- The linkable C symbol emitted in LLVM IR (either `shim` in `lean_native_rt.c`, or
      the direct `LEAN_EXPORT` `libleanshared.so` symbol for `lean_apply_*`). -/
  llvmCallee : String
  /-- Exact `lean.h` / `libleanshared.so` ABI signature checked by `h3_runtime_sig_check.py`. -/
  sig        : AbiSig
  deriving Repr, DecidableEq, Inhabited

/-- LLVM IR parameter type for a `RuntimeTable` `ArgMode` on hosted 64-bit targets. -/
def argModeLLVMType : ArgMode → String
  | .owned | .borrowed | .unique => "ptr"
  | .scalar .voidPtr => "ptr"
  | .scalar .bool => "i1"
  | .scalar .u8 => "i8"
  | .scalar .u16 => "i16"
  | .scalar .u32 | .scalar .uint => "i32"
  | .scalar .u64 | .scalar .usize => "i64"

/-- LLVM IR return type for a `RuntimeTable` `RetMode` on hosted 64-bit targets. -/
def retModeLLVMType : RetMode → String
  | .owned | .borrowed => "ptr"
  | .void => "void"
  | .scalar .voidPtr => "ptr"
  | .scalar .bool => "i1"
  | .scalar .u8 => "i8"
  | .scalar .u16 => "i16"
  | .scalar .u32 | .scalar .uint => "i32"
  | .scalar .u64 | .scalar .usize => "i64"

/-- Whether a `RetMode` returns a `ptr` value in LLVM IR. -/
def retModeIsPtr : RetMode → Bool
  | .owned | .borrowed | .scalar .voidPtr => true
  | _ => false

/-- Whether an `ArgMode` expects a `ptr` value in LLVM IR. -/
def argModeIsPtr : ArgMode → Bool
  | .owned | .borrowed | .unique | .scalar .voidPtr => true
  | _ => false

/-- Whether `target` supports the hosted 64-bit `libleanshared` / `lean_native_rt.c` ABI. -/
def targetSupportsHostedRuntimeTable (target : TargetArch) : Bool :=
  !target.isFreestandingEmbedded && !target.isILP32 &&
    target != .nvptx64 && target != .hybridCpuGpu

/-- Phase 5 Lane 4 (`L4-W4`) runtime shim additions closing the top `con-leche` native fallback
    buckets (`lean_native_rt_nat_dec_eq`, `lean_native_rt_array_get_size`,
    `lean_native_rt_array_uget_borrowed`, `lean_native_rt_nat_add`, `lean_native_rt_array_to_list`,
    `lean_native_rt_mk_empty_array_with_capacity`, `lean_native_rt_nat_dec_le`, plus the full
    closed `NatRtSym`, `NatConvSym`, `ArrSym`, `BaSym`, `StrSym`, and `mixHash` families). -/
def lane4ExtraShimAbis : List RuntimeShimAbi :=
  (NatRtSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  (NatConvSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  (ArrSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  (BaSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  (StrSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  [⟨mixHashShim, mixHashShim, mixHashSig⟩]

/-- Complete closed list of all verified `lean_native_rt_*` shims from the `RuntimeTable`
    families through Slice 40B and Phase 5 Lane 4 (`NatRtSym`, `NatConvSym`, `ArrSym`, `BaSym`,
    `StrSym`, `mixHash`), plus `ClosureRtSym` `apply_1..16` / `apply_n` / `apply_m`
    (which resolve directly to `LEAN_EXPORT` `lean_apply_*` in `libleanshared.so`). -/
def allRuntimeShimAbis : List RuntimeShimAbi :=
  (RtSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  [⟨ptrEqShim, ptrEqShim, ⟨[.borrowed, .borrowed], .scalar .u8⟩⟩] ++
  (IntSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  (RnSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  (CbSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  (PanicSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  (ExprDataSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  [⟨panicNullaryShim, panicNullaryShim, ⟨[.borrowed, .owned], .owned⟩⟩] ++
  (BaStrSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  (StrExtSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  (HostedIoFsSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  (WaveBContainersSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  (MtStTasksSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  lane4ExtraShimAbis ++
  (ClosureRtSym.all.filterMap fun r =>
    match r with
    | .allocClosure | .closureSet | .closureGet => none
    | _ => some ⟨r.shim, r.sym, r.sig⟩)

/-- Closed target-gated lookup of a verified `lean_native_rt_*` runtime shim ABI (C5).
    Returns `none` on freestanding, ILP32, or GPU targets, and on any unknown symbol. -/
def lookupRuntimeShimAbi? (target : TargetArch) (shim : String) : Option RuntimeShimAbi :=
  if !targetSupportsHostedRuntimeTable target then none
  else allRuntimeShimAbis.find? (·.shim == shim)

/-- Whether an LNIR result slot type `ty` is compatible with a runtime shim's return mode. -/
def runtimeShimRetSlotOk (ty : LNIRType) (ret : RetMode) : Bool :=
  match ret with
  | .owned | .borrowed | .scalar .voidPtr =>
    match ty with
    | .objPtr | .taggedPtr | .sarray _ | .rawPtr _ | .storageMap => true
    | _ => false
  | .void =>
    match ty with
    | .unit | .i1 | .i8 | .i16 | .i32 | .i64 | .usize => true
    | _ => false
  | .scalar .bool | .scalar .u8 | .scalar .u16 | .scalar .u32 | .scalar .uint
  | .scalar .u64 | .scalar .usize =>
    match ty with
    | .unit | .i1 | .i8 | .i16 | .i32 | .i64 | .usize | .f32 | .f64 => true
    | _ => false

/-- Target-specific LLVM parameter extension attribute for a `RuntimeTable` `ArgMode`.
    Matches C psABI rules: `zeroext` on sub-32-bit unsigned scalars except Linux/Android AArch64,
    and `signext` on 32-bit `unsigned`/`uint32_t` scalars on RISC-V 64 (LP64D psABI). -/
def argModeLLVMAttr (target : TargetArch) : ArgMode → String
  | .scalar .bool | .scalar .u8 | .scalar .u16 =>
    if target == .arm64 || target == .androidArm64 then "" else "zeroext "
  | .scalar .u32 | .scalar .uint =>
    if target == .riscv64 then "signext " else ""
  | _ => ""

/-- Target-specific LLVM return extension attribute for a `RuntimeTable` `RetMode`. -/
def retModeLLVMAttr (target : TargetArch) : RetMode → String
  | .scalar .bool | .scalar .u8 | .scalar .u16 =>
    if target == .arm64 || target == .androidArm64 then "" else "zeroext "
  | .scalar .u32 | .scalar .uint =>
    if target == .riscv64 then "signext " else ""
  | _ => ""

/-- Format the LLVM `declare` line for one verified `RuntimeShimAbi` entry on `target`. -/
def runtimeShimLLVMDecl (target : TargetArch := .x86_64) (e : RuntimeShimAbi) : String :=
  let retStr := retModeLLVMAttr target e.sig.ret ++ retModeLLVMType e.sig.ret
  let argStr := String.intercalate ", " (e.sig.args.map fun m =>
    let ty := argModeLLVMType m
    let attr := argModeLLVMAttr target m
    if attr.isEmpty then ty else s!"{ty} {attr.trimAscii.toString}")
  s!"declare {retStr} @{e.llvmCallee}({argStr})"

/-- True iff `e.llvmCallee` is already declared by `hostedAllocExternDecls` in `LLVM.lean`. -/
def runtimeShimAlreadyDeclared (e : RuntimeShimAbi) : Bool :=
  e.llvmCallee == "lean_native_rt_alloc_ctor"

/-! ## Phase 5 Lane 4 (`L4-W4`) Return-Slot Proofs & C-Shim Export -/

/-- Canonical LNIR result slot type for a `NatRtSym` entry. -/
def natRtRetSlotTy : NatRtSym → LNIRType
  | .decEq | .decLt | .decLe => .i8
  | _ => .taggedPtr

/-- Canonical LNIR result slot type for a `BaSym` entry. -/
def baSymRetSlotTy : BaSym → LNIRType
  | .size => .taggedPtr
  | .fget | .uget => .i8
  | .usize => .usize

/-- Kernel-checked `runtimeShimRetSlotOk` row for every `NatRtSym` shim (14 entries). -/
theorem natRtSym_retSlotOk (r : NatRtSym) :
    runtimeShimRetSlotOk (natRtRetSlotTy r) r.sig.ret = true := by
  cases r <;> rfl

/-- Kernel-checked `runtimeShimRetSlotOk` row for every `NatConvSym` shim (4 entries). -/
theorem natConvSym_retSlotOk (r : NatConvSym) :
    runtimeShimRetSlotOk r.retTy r.sig.ret = true := by
  cases r <;> rfl

/-- Kernel-checked `runtimeShimRetSlotOk` row for every `ArrSym` shim (21 entries). -/
theorem arrSym_retSlotOk (r : ArrSym) :
    runtimeShimRetSlotOk r.retTy r.sig.ret = true := by
  cases r <;> rfl

/-- Kernel-checked `runtimeShimRetSlotOk` row for every `BaSym` shim (4 entries). -/
theorem baSym_retSlotOk (r : BaSym) :
    runtimeShimRetSlotOk (baSymRetSlotTy r) r.sig.ret = true := by
  cases r <;> rfl

/-- Kernel-checked `runtimeShimRetSlotOk` row for every `StrSym` shim (7 entries). -/
theorem strSym_retSlotOk (r : StrSym) :
    runtimeShimRetSlotOk r.retTy r.sig.ret = true := by
  cases r <;> rfl

/-- Kernel-checked `runtimeShimRetSlotOk` row for `lean_native_rt_uint64_mix_hash`. -/
theorem mixHash_retSlotOk :
    runtimeShimRetSlotOk .i64 mixHashSig.ret = true := rfl

/-- Every `allRuntimeShimAbis` entry has a compatible canonical LNIR return slot type. -/
def canonicalRetSlotTy : RetMode → LNIRType
  | .owned | .borrowed => .objPtr
  | .void => .unit
  | .scalar .voidPtr => .rawPtr .i8
  | .scalar .bool => .i1
  | .scalar .u8 => .i8
  | .scalar .u16 => .i16
  | .scalar .u32 | .scalar .uint => .i32
  | .scalar .u64 => .i64
  | .scalar .usize => .usize

theorem runtimeShimRetSlotOk_canonical (m : RetMode) :
    runtimeShimRetSlotOk (canonicalRetSlotTy m) m = true := by
  cases m with
  | owned | borrowed | void => rfl
  | scalar s => cases s <;> rfl

theorem lane4ExtraShimAbis_noDup :
    (lane4ExtraShimAbis.map (·.shim)).Nodup := by
  decide

/-- Top `con-leche` fallback runtime shims are now present in `lookupRuntimeShimAbi? .x86_64`. -/
theorem topFallbackShims_registered :
    (lookupRuntimeShimAbi? .x86_64 "lean_native_rt_nat_dec_eq").isSome = true ∧
    (lookupRuntimeShimAbi? .x86_64 "lean_native_rt_array_get_size").isSome = true ∧
    (lookupRuntimeShimAbi? .x86_64 "lean_native_rt_array_uget_borrowed").isSome = true ∧
    (lookupRuntimeShimAbi? .x86_64 "lean_native_rt_nat_add").isSome = true ∧
    (lookupRuntimeShimAbi? .x86_64 "lean_native_rt_array_to_list").isSome = true ∧
    (lookupRuntimeShimAbi? .x86_64 "lean_native_rt_mk_empty_array_with_capacity").isSome = true ∧
    (lookupRuntimeShimAbi? .x86_64 "lean_native_rt_nat_dec_le").isSome = true := by
  decide

/-- JSON record for a direct `lean.h` forwarder `(sym, shim, sig)`. -/
private def directShimJson (sym shim : String) (sig : AbiSig) : String :=
  let q (s : String) := "\"" ++ s ++ "\""
  let args := ", ".intercalate (sig.args.map (q ∘ ArgMode.cName))
  s!"\{\"sym\": {q sym}, \"shim\": {q shim}, \"args\": [{args}], \"ret\": {q sig.ret.cName}}"

private def mixHashCHead : String :=
  s!"LEAN_EXPORT {mixHashSig.ret.cName} {mixHashShim}({cParams mixHashSig.args})"

/-- Prototypes for the 51 Phase 5 Lane 4 (`L4-W4`) forwarders. -/
def lane4ExtraShimProtos : List String :=
  NatRtSym.all.map (·.cHead ++ ";") ++
  NatConvSym.all.map (·.cHead ++ ";") ++
  ArrSym.all.map (·.cHead ++ ";") ++
  BaSym.all.map (·.cHead ++ ";") ++
  StrSym.all.map (·.cHead ++ ";") ++
  [mixHashCHead ++ ";"]

/-- Definitions for the 51 Phase 5 Lane 4 (`L4-W4`) forwarders. -/
def lane4ExtraShimDefs : List String :=
  NatRtSym.all.map NatRtSym.cDef ++
  NatConvSym.all.map NatConvSym.cDef ++
  ArrSym.all.map ArrSym.cDef ++
  BaSym.all.map BaSym.cDef ++
  StrSym.all.map StrSym.cDef ++
  [mixHashCDef]

/-- JSON `entries` rows for the 51 Phase 5 Lane 4 (`L4-W4`) forwarders (all verified against `lean.h`). -/
def lane4ExtraShimJsonEntries : List String :=
  NatRtSym.all.map NatRtSym.json ++
  NatConvSym.all.map NatConvSym.json ++
  ArrSym.all.map ArrSym.json ++
  BaSym.all.map (fun r => directShimJson r.sym r.shim r.sig) ++
  StrSym.all.map (fun r => directShimJson r.sym r.shim r.sig) ++
  [directShimJson mixHashSym mixHashShim mixHashSig]

/-- Full `runtime/lean_native_rt.c` lines including Slice 40B (`MtStTasksSym`) + Phase 5 Lane 4 (`L4-W4`). -/
def emitShimLinesLane4 : List String :=
  shimHeader ++
    (BaStrSym.all.filter (·.kind == .exportedForwarder)).map BaStrSym.cExternDecl ++
    (StrExtSym.all.filter (·.kind == .exportedForwarder)).map StrExtSym.cExternDecl ++
    HostedIoFsSym.all.map HostedIoFsSym.cExternDecl ++
    (MtStTasksSym.all.filter (·.kind == .exportedForwarder)).map MtStTasksSym.cExternDecl ++ [""] ++
    shimProtos ++ derivedShimProtos ++ IntSym.all.map (·.cHead ++ ";") ++
    RnSym.all.map (·.cHead ++ ";") ++ CbSym.all.map (·.cHead ++ ";") ++
    PanicSym.all.map (·.cHead ++ ";") ++ ExprDataSym.all.map (·.cHead ++ ";") ++
    [panicNullaryCHead ++ ";"] ++ BaStrSym.all.map (·.cHead ++ ";") ++
    StrExtSym.all.map (·.cHead ++ ";") ++ HostedIoFsSym.all.map (·.cHead ++ ";") ++
    WaveBContainersSym.all.map (·.cHead ++ ";") ++ MtStTasksSym.all.map (·.cHead ++ ";") ++
    lane4ExtraShimProtos ++ [""] ++
    shimDefs ++ derivedShimDefs ++ IntSym.all.map IntSym.cDef ++ RnSym.all.map RnSym.cDef ++
    CbSym.all.map CbSym.cDef ++ PanicSym.all.map PanicSym.cDef ++ ExprDataSym.all.map ExprDataSym.cDef ++
    [panicNullaryCDef] ++ BaStrSym.all.map BaStrSym.cDef ++ StrExtSym.all.map StrExtSym.cDef ++
    HostedIoFsSym.all.map HostedIoFsSym.cDef ++ WaveBContainersSym.all.map WaveBContainersSym.cDef ++
    MtStTasksSym.all.map MtStTasksSym.cDef ++ lane4ExtraShimDefs ++
    shimFooter

/-- Generated `runtime/lean_native_rt.c` text (all 156 verified forwarders). -/
def emitShimLane4 : String := "\n".intercalate emitShimLinesLane4 ++ "\n"

/-- JSON `sig` export covering every family through Phase 5 Lane 4 (`L4-W4`). -/
def emitTableJsonLane4 : String :=
  "{\"schema\": \"h3-runtime-table-v1\", \"entries\": [\n  " ++
    ",\n  ".intercalate (RtSym.all.map RtSym.json ++ IntSym.all.map IntSym.json ++
      (RnSym.all.filter (!·.isDerived)).map RnSym.json ++ (CbSym.all.filter (!·.isDerived)).map CbSym.json ++
      PanicSym.all.map PanicSym.json ++
      (BaStrSym.all.filter (·.kind == .headerForwarder)).map BaStrSym.json ++
      (StrExtSym.all.filter (·.kind == .headerForwarder)).map StrExtSym.json ++
      (WaveBContainersSym.all.filter (·.kind == .headerForwarder)).map WaveBContainersSym.json ++
      (MtStTasksSym.all.filter (·.kind == .headerForwarder)).map MtStTasksSym.json ++
      lane4ExtraShimJsonEntries) ++
    "\n], \"derived\": [\n  " ++
    s!"\{\"shim\": \"{ptrEqShim}\", \"uses\": \"{ptrEqSym}\", \"uses_args\": [\"b_lean_obj_arg\"], " ++
    s!"\"args\": [\"b_lean_obj_arg\", \"b_lean_obj_arg\"], \"ret\": \"uint8_t\"}" ++
    ",\n  " ++ ",\n  ".intercalate ((RnSym.all.filter (·.isDerived)).map RnSym.json ++
      (CbSym.all.filter (·.isDerived)).map CbSym.json ++ ExprDataSym.all.map ExprDataSym.json ++
      [panicNullaryJson] ++
      (BaStrSym.all.filter (·.kind == .derivedHeader)).map BaStrSym.json ++
      (StrExtSym.all.filter (·.kind == .derivedBorrowHeader)).map StrExtSym.json ++
      (WaveBContainersSym.all.filter (·.kind == .derivedHeader)).map WaveBContainersSym.json) ++
    "\n], \"exported_forwarders\": [\n  " ++
    ",\n  ".intercalate (
      (BaStrSym.all.filter (·.kind == .exportedForwarder)).map BaStrSym.json ++
      (StrExtSym.all.filter (·.kind == .exportedForwarder)).map StrExtSym.json ++
      HostedIoFsSym.all.map HostedIoFsSym.json ++
      (MtStTasksSym.all.filter (·.kind == .exportedForwarder)).map MtStTasksSym.json) ++
    "\n]}\n"

/-- Validate a single `lean_native_rt_*` call site against the closed `lookupRuntimeShimAbi?`
    registry: symbol must exist for `arch`, argument count must match `abi.sig.args.length`,
    and the LNIR return slot type must satisfy `runtimeShimRetSlotOk`. -/
def validateRuntimeShimCall (arch : TargetArch) (fn : String) (arity : Nat) (retTy : LNIRType) : Bool :=
  match lookupRuntimeShimAbi? arch fn with
  | some abi => abi.sig.args.length == arity && runtimeShimRetSlotOk retTy abi.sig.ret
  | none => false

/-- Pure kernel-reducible prefix check for `"lean_native_rt_"` runtime shim names. -/
def isRuntimeShimName (fn : String) : Bool :=
  "lean_native_rt_".toList.isPrefixOf fn.toList

/-- Walk an `LNIRCode` tree and check that every non-extern `lean_native_rt_*` call satisfies
    `validateRuntimeShimCall`. Non-shim calls and other expressions pass vacuously. -/
def validateCodeRuntimeShimAbis (arch : TargetArch) : LNIRCode → Bool
  | .letBind _ _ (.call fn args retTy isExt) k =>
    (if !isExt && isRuntimeShimName fn then
      validateRuntimeShimCall arch fn args.length retTy
    else true) && validateCodeRuntimeShimAbis arch k
  | .letBind _ _ _ k => validateCodeRuntimeShimAbis arch k
  | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k => validateCodeRuntimeShimAbis arch k
  | .ite _ t e => validateCodeRuntimeShimAbis arch t && validateCodeRuntimeShimAbis arch e
  | .seqFor _ _ _ _ _ _ step k =>
    validateCodeRuntimeShimAbis arch step && validateCodeRuntimeShimAbis arch k
  | .parFor _ _ _ _ _ k => validateCodeRuntimeShimAbis arch k
  | .ret _ | .unreachable => true

/-- Validate all `lean_native_rt_*` runtime-shim call sites in `d` against `lookupRuntimeShimAbi?`. -/
def validateDeclRuntimeShimAbis (arch : TargetArch) (d : LNIRDecl) : Bool :=
  validateCodeRuntimeShimAbis arch d.body

/-- Pure structural pairwise-distinctness checker using kernel-primitive `String` equality (`==`). -/
def allUniqueStrings : List String → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && allUniqueStrings xs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
/-- Pairwise distinctness of `shim` across the entire closed `allRuntimeShimAbis` registry. -/
theorem allRuntimeShimAbis_noDup :
    allUniqueStrings (allRuntimeShimAbis.map (·.shim)) = true := rfl

/-- Every entry in `allRuntimeShimAbis` has a non-empty C symbol and valid canonical return slot. -/
theorem allRuntimeShimAbis_wellFormed :
    ∀ s ∈ allRuntimeShimAbis,
      s.shim ≠ "" ∧ s.llvmCallee ≠ "" ∧
        runtimeShimRetSlotOk (canonicalRetSlotTy s.sig.ret) s.sig.ret = true := by
  intro s hs
  have hNonEmpty : allRuntimeShimAbis.all (fun e => e.shim != "" && e.llvmCallee != "") = true := by
    decide
  rw [List.all_eq_true] at hNonEmpty
  have hne := hNonEmpty s hs
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hne
  exact ⟨hne.1, hne.2, runtimeShimRetSlotOk_canonical s.sig.ret⟩

end LeanNative.Backend
