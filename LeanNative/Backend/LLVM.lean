import LeanNative.IR.Types
import LeanNative.IR.AST
import LeanNative.Backend.LLVMLower
import LeanNative.Backend.LLVMAst.Emit
import LeanNative.Backend.LLVMAst.RuntimeHelpers
import LeanNative.Backend.RuntimeAbiTable

namespace LeanNative.Backend.LLVM

open LeanSys.Par
open LeanNative.IR
open LeanNative.Backend.TargetIR (IntWidth RegName)
open LeanNative.Backend.LLVMAst (LLVMInstr Operand)
open LeanNative.Backend.LLVMAst.Emit

/-- Typed-AST emission for the fragment accepted by `LLVMLower`, retaining its
explicit failure result for unsupported declarations. -/
def emitDeclLLVMViaAST (d : LNIRDecl) : Option String :=
  (LLVMLower.lowerModuleWithFacts d).map LLVMAst.PP.ppModule

def sanitizeSymbol (s : String) : String :=
  let res := String.ofList (s.toList.map fun c => if c.isAlphanum || c == '_' then c else '_')
  if res.isEmpty then "ln_anon" else res

def targetDataLayout (t : TargetArch) : String :=
  t.dataLayout

def cpuTriple : TargetArch → String
  | .nvptx64 | .hybridCpuGpu => "x86_64-pc-linux-gnu"
  | t => t.llvmTriple

def tupleFieldLLVMType (f : LNIRType) : String := if f.is256Bit then "i256" else "i64"

def slotLLVMType : LNIRType → String
  | .objPtr | .taggedPtr | .sarray _ | .rawPtr _ | .storageMap => "ptr"
  | .u256 | .i256 => "i256"
  | .tuple fs => "{ " ++ String.intercalate ", " (fs.map tupleFieldLLVMType) ++ " }"
  | _ => "i64"

def sigLLVMType (target : TargetArch := .x86_64) : LNIRType → String
  | .unit => "void"
  | .i1 | .i8 => "i8"
  | .i16 => "i16"
  | .i32 => "i32"
  | .f64 => "double"
  | .usize => if target.isILP32 then "i32" else "i64"
  | ty => slotLLVMType ty

def sigLLVMAttr (target : TargetArch := .x86_64) : LNIRType → String
  | .i1 | .i8 | .i16 => if target == .arm64 || target == .androidArm64 then "" else "zeroext "
  | .i32 => if target == .riscv64 then "signext " else ""
  | _ => ""

/-- H3.1 (C4.2): the stock-layout ctor runtime helpers the RC-ADT LLVM leaf calls, with each
    argument's ABI kind (`true` = `ptr`, `false` = `i64`). -/
def rcAdtCtorCallSig? : String → Option (List Bool)
  | "lean_native_ctor_set" => some [true, false, true]
  | "lean_native_ctor_set_scalar" => some [true, false, false]
  | "lean_native_ctor_set_tag" => some [true, false]
  | "lean_native_del_obj" => some [true]
  | "lean_native_ctor_tag" => some [true]
  | "lean_native_dec_box" => some [true]
  | _ => none

/-- Heap-object pointer types: never `noalias` (two arguments may share one object). -/
def isCtorObjType : LNIRType → Bool | .objPtr | .taggedPtr => true | _ => false

def isNarrowSigType (target : TargetArch) (ty : LNIRType) : Bool :=
  let sTy := sigLLVMType target ty
  sTy == "i8" || sTy == "i16" || sTy == "i32"

partial def collectScalarVars : ScalarExpr → List (VarId × LNIRType)
  | .constU64 _ | .constBool _ => []
  | .var id => [(id, .i64)]
  | .binOp _ l r => collectScalarVars l ++ collectScalarVars r
  | .unaryOp _ a => collectScalarVars a
  | .select c t e | .fma c t e => collectScalarVars c ++ collectScalarVars t ++ collectScalarVars e

def collectExprVars : LNIRExpr → List (VarId × LNIRType)
  | .scalar e => collectScalarVars e
  | .constU256 _ => []
  | .mulDivDown a b d | .mulDivUp a b d => [(a, .u256), (b, .u256), (d, .u256)]
  | .storageLoad m s => [(m, .storageMap), (s, .u256)]
  | .storageStore m s v => [(m, .storageMap), (s, .u256), (v, .u256)]
  | .mkTuple fs => fs.map (·, .i64)
  | .projTuple tv _ => [(tv, .i64)]
  | .allocCtor _ ofs sfs => ofs.map (·, .objPtr) ++ sfs.map (·, .i64)
  | .ctorGetObj v _ | .ctorGetScalar v _ _ | .isExclusive v | .sarrayLen v | .unboxScalar v _ => [(v, .objPtr)]
  | .sarrayDataPtr av et | .sarrayEnsureExclusive av et => [(av, .sarray et)]
  | .sarrayGet av iv et => [(av, .sarray et), (iv, .i64)]
  | .sarraySet av iv vv et => [(av, .sarray et), (iv, .i64), (vv, et)]
  | .rawLoad pv iv et => [(pv, .rawPtr et), (iv, .i64)]
  | .boxScalar vv ty => [(vv, ty)]
  | .call _ args _ _ => args.map (·, .i64)

/-- Collect all `(VarId, LNIRType)` bindings and references in an `LNIRCode` block so we can pre-allocate
    type-consistent `alloca` slots in the function `entry` block. -/
partial def collectCodeVars (code : LNIRCode) : List (VarId × LNIRType) :=
  match code with
  | .letBind dst ty rhs k => (dst, ty) :: collectExprVars rhs ++ collectCodeVars k
  | .rawStore pv iv vv et k => (pv, .rawPtr et) :: (iv, .i64) :: (vv, et) :: collectCodeVars k
  | .incRef ov _ k => (ov, .objPtr) :: collectCodeVars k
  | .decRef ov _ k => (ov, .objPtr) :: collectCodeVars k
  | .ite cv t e => (cv, .i64) :: collectCodeVars t ++ collectCodeVars e
  | .seqFor idxVar loVar hiVar accVar accInit accTy stepBody k =>
    (idxVar, .i64) :: (loVar, .i64) :: (hiVar, .i64) :: (accVar, accTy) :: (accInit, accTy) ::
      (collectCodeVars stepBody ++ collectCodeVars k)
  | .parFor outVar lenVar inputs elemTy kernel k =>
    let kVars := match kernel with
      | .customScalar iv ins body => (iv, .i64) :: ins.map (fun v => (v, elemTy)) ++ collectScalarVars body
      | _ => []
    (outVar, .sarray elemTy) :: (lenVar, .i64) ::
      (inputs.map (fun v => (v, .sarray elemTy))) ++ kVars ++ collectCodeVars k
  | .ret v => [(v, .i64)]
  | .unreachable => []

/-- Binding sites only (`letBind`, loop index/accumulator, `parFor` output and kernel index):
    their declared types are authoritative over the fallbacks guessed from references. -/
partial def collectCodeDecls : LNIRCode → List (VarId × LNIRType)
  | .letBind dst ty _ k => (dst, ty) :: collectCodeDecls k
  | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k => collectCodeDecls k
  | .ite _ t e => collectCodeDecls t ++ collectCodeDecls e
  | .seqFor idxVar _ _ accVar _ accTy stepBody k =>
    (idxVar, .i64) :: (accVar, accTy) :: (collectCodeDecls stepBody ++ collectCodeDecls k)
  | .parFor outVar _ _ elemTy kernel k =>
    let kDecls := match kernel with
      | .customScalar iv _ _ => [(iv, .i64)]
      | _ => []
    (outVar, .sarray elemTy) :: kDecls ++ collectCodeDecls k
  | .ret _ | .unreachable => []

/-- Deduplicate variable declarations, keeping the first recorded type for each `VarId`. -/
def dedupVars (vars : List (VarId × LNIRType)) : List (VarId × LNIRType) :=
  vars.foldl (fun acc (vid, ty) =>
    if acc.any (fun (id, _) => id == vid) then acc
    else acc ++ [(vid, ty)]
  ) []

/-- Slot types for a declaration: parameters, then binding sites, then reference fallbacks. -/
def declSlotVars (d : LNIRDecl) : List (VarId × LNIRType) :=
  dedupVars (d.params.map (fun p => (p.id, p.ty)) ++ collectCodeDecls d.body ++ collectCodeVars d.body)

/-- Syntactic check whether an `LNIRExpr` performs heap allocation, boxing, or CoW exclusivity checks. -/
def exprHasHeapOps : LNIRExpr → Bool
  | .allocCtor _ _ _ | .sarrayEnsureExclusive _ _ | .boxScalar _ _ => true
  | _ => false

/-- Syntactic check whether an `LNIRCode` block performs RC or heap operations. -/
def codeHasHeapOps : LNIRCode → Bool
  | .incRef _ _ _ | .decRef _ _ _ => true
  | .letBind _ _ rhs k => exprHasHeapOps rhs || codeHasHeapOps k
  | .rawStore _ _ _ _ k => codeHasHeapOps k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => codeHasHeapOps t || codeHasHeapOps e
  | .parFor _ _ _ _ _ k => true || codeHasHeapOps k
  | .ret _ | .unreachable => false

/-- Syntactic check whether an `LNIRCode` block contains a data-parallel `parFor` loop. -/
def codeHasParFor : LNIRCode → Bool
  | .parFor _ _ _ _ _ _ => true
  | .letBind _ _ _ k | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k => codeHasParFor k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => codeHasParFor t || codeHasParFor e
  | .ret _ | .unreachable => false

/-- Syntactic check whether an `LNIRCode` block contains EVM 256-bit `.storageLoad` or `.storageStore`. -/
def codeHasStorageOps : LNIRCode → Bool
  | .letBind _ _ (.storageLoad _ _) _ | .letBind _ _ (.storageStore _ _ _) _ => true
  | .letBind _ _ _ k | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k | .parFor _ _ _ _ _ k => codeHasStorageOps k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => codeHasStorageOps t || codeHasStorageOps e
  | .ret _ | .unreachable => false

/-- Syntactic check whether a `ScalarExpr` exercises AArch64 crypto/carryless intrinsics (`clmul64`, `clmul64Hi`, `eor3`). -/
partial def scalarHasCryptoOps : ScalarExpr → Bool
  | .constU64 _ | .constBool _ | .var _ => false
  | .binOp .clmul64 _ _ | .binOp .clmul64Hi _ _ | .binOp .eor3 _ _ => true
  | .binOp _ l r => scalarHasCryptoOps l || scalarHasCryptoOps r
  | .unaryOp _ a => scalarHasCryptoOps a
  | .select c t e | .fma c t e => scalarHasCryptoOps c || scalarHasCryptoOps t || scalarHasCryptoOps e

def exprHasCryptoOps : LNIRExpr → Bool
  | .scalar e => scalarHasCryptoOps e
  | _ => false

/-- Syntactic check whether an `LNIRCode` block exercises AArch64 crypto/carryless intrinsics (`pmull64`, `eor3u`). -/
partial def codeHasCryptoOps : LNIRCode → Bool
  | .letBind _ _ rhs k => exprHasCryptoOps rhs || codeHasCryptoOps k
  | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k => codeHasCryptoOps k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => codeHasCryptoOps t || codeHasCryptoOps e
  | .parFor _ _ _ _ (.customScalar _ _ body) k => scalarHasCryptoOps body || codeHasCryptoOps k
  | .parFor _ _ _ _ _ k => codeHasCryptoOps k
  | .ret _ | .unreachable => false

/-- Select and certify the optimal `RcMode` for `d` from its LNIR AST via `RcMode.verifySafe`:
    - Pure scalar / slice declarations (`hasHeap = 0`) -> `.freestanding` (`0`)
    - Single-threaded heap declarations (`hasHeap = 1, isMt = 0`) -> `.singleThreaded` (`1`)
    - Multi-threaded / `parFor` declarations (`hasHeap = 1, isMt = 1`) -> `.atomic` (`2`) -/
def selectDeclRcMode (d : LNIRDecl) : RcMode :=
  let hasHeap : UInt8 := if codeHasHeapOps d.body then 1 else 0
  let isMt : UInt8 := if codeHasParFor d.body then 1 else 0
  let cand : RcMode :=
    if hasHeap == 0 then .freestanding
    else if isMt == 0 then .singleThreaded
    else .atomic
  if RcMode.verifySafe cand.toCode hasHeap isMt == 1 then cand else .atomic

/-- Intrinsic hardware capabilities that `d` can exercise on an unconstrained AArch64 target.
    Note: `LNIRDecl` operates on integer/pointer/256-bit types, so `fp16`, `dotprod`, `i8mm`, `bf16`,
    and `sme2` are `false`; `sve2`/`sveBitperm` are exercised iff `d` contains a `parFor` loop;
    `sha3` is exercised iff `d` contains `clmul64`/`clmul64Hi`/`eor3`; `lse` iff `selectDeclRcMode d == .atomic`. -/
def declIntrinsicRequires (d : LNIRDecl) : IsaLevel :=
  let usesAtomic := selectDeclRcMode d == .atomic
  let usesSimd := codeHasParFor d.body
  let usesCrypto := codeHasCryptoOps d.body
  let base : ArmBase :=
    if usesSimd then .v9_0
    else if usesCrypto then .v8_5
    else if usesAtomic then .v8_2
    else .v8_0
  { base       := base
    neon       := true
    fp16       := false
    dotprod    := false
    i8mm       := false
    bf16       := false
    sve2       := usesSimd
    sveBitperm := usesSimd
    sme2       := false
    lse        := usesAtomic
    sha3       := usesCrypto }

/-- Exact `IsaLevel` capability profile exercised by `emitDeclLLVM` when lowering `d` under `targetIsa`.
    Each capability flag directly mirrors the exact guard in `emitDeclLLVM` / `emitScalarExpr` / `emitMetadataFooter`
    (never attributing `fp16`/`dotprod`/`i8mm`/`bf16` to integer `parFor` loops, and gating `pmull64`/`eor3u` on `targetIsa.sha3`). -/
def codegenRequires (d : LNIRDecl) (targetIsa : IsaLevel := IsaLevel.arm64Baseline) : IsaLevel :=
  let usesAtomic := (selectDeclRcMode d == .atomic) && targetIsa.lse
  let usesSimd := codeHasParFor d.body
  let usesCrypto := codeHasCryptoOps d.body && targetIsa.sha3
  let emitSve2 := usesSimd && targetIsa.sve2
  let emitBitperm := emitSve2 && targetIsa.sveBitperm
  let reqRank :=
    if emitSve2 then 4
    else if usesCrypto then 2
    else if usesAtomic then 1
    else 0
  { base       := ArmBase.ofRank (Nat.min reqRank targetIsa.base.rank)
    neon       := targetIsa.neon
    fp16       := false
    dotprod    := false
    i8mm       := false
    bf16       := false
    sve2       := emitSve2
    sveBitperm := emitBitperm
    sme2       := false
    lse        := usesAtomic
    sha3       := usesCrypto }

theorem codegen_rank_le_target (s c a : Bool) (b : ArmBase) :
    decide ((ArmBase.ofRank (Nat.min (if s then 4 else if c then 2 else if a then 1 else 0) b.rank)).rank ≤ b.rank) = true := by
  cases s <;> cases c <;> cases a <;> cases b <;> rfl

/-- Formal capability admission theorem: for every `LNIRDecl` `d` and target `IsaLevel` `targetIsa`,
    the capabilities exercised by `emitDeclLLVM` (`codegenRequires d targetIsa`) satisfy `≤ targetIsa`. -/
theorem codegen_requires_le_target (d : LNIRDecl) (targetIsa : IsaLevel) :
    (codegenRequires d targetIsa).le targetIsa = true := by
  unfold codegenRequires IsaLevel.le
  dsimp only
  rw [codegen_rank_le_target]
  simp only [IsaLevel.bool_imp_self, IsaLevel.bool_and_imp_right, Bool.not_false, Bool.true_or, Bool.and_self]

/-- Pure list-based prefix check (reduces cleanly in the Lean kernel). -/
def strHasPrefix (s pfx : String) : Bool :=
  pfx.toList.isPrefixOf s.toList

/-- Pure list-based suffix check (reduces cleanly in the Lean kernel). -/
def strHasSuffix (s sfx : String) : Bool :=
  sfx.toList.reverse.isPrefixOf s.toList.reverse

/-- H3.4 (Slice 41, C1): deterministic boxed entry-point symbol for closure target `funId`
    (identical to `LeanNative.Runtime.closureBoxedSym`). -/
def closureBoxedSymLLVM (funId : Nat) : String :=
  "lean_closure_fn_" ++ toString funId ++ "___boxed"

/-- H3.4 (Slice 41, C1/C2): true iff `name` is a generated `closureBoxedSym` wrapper declaration. -/
def isClosureBoxedWrapperName (name : String) : Bool :=
  strHasPrefix name "lean_closure_fn_" && strHasSuffix name "___boxed"

/-- H3.4 (Slice 41, C2): maximum closure arity using direct `ptr` parameters (`lean_apply_1..16`). -/
def closureWrapperMaxDirectArity : Nat := 16

/-- H3.4 (Slice 41, C2): true iff `d` is a boxed closure wrapper with `arity > 16`, which must
    emit stock `libleanshared`'s single `lean_object**` (`ptr %arg_arr`) parameter signature. -/
def closureWrapperUsesArgArray (d : LNIRDecl) : Bool :=
  isClosureBoxedWrapperName d.name && d.params.length > closureWrapperMaxDirectArity

/-- H3.4 (Slice 41, C4): UTF-8 scalar-value count (number of non-continuation bytes) for
    `lean_mk_string_unchecked(ptr, byteLen, charLen)`. -/
def utf8CharLenLLVM (bytes : List UInt8) : Nat :=
  (bytes.filter fun b => (b &&& 0xC0) != 0x80).length

/-- Uppercase hexadecimal digit for LLVM `c"...\XX"` byte escapes. -/
private def hexDigitCharLLVM (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'A' | 11 => 'B' | 12 => 'C' | 13 => 'D' | 14 => 'E' | _ => 'F'

/-- Format a byte sequence as an LLVM IR NUL-terminated string constant body (without `c"..."`). -/
def formatLLVMByteString (bytes : List UInt8) : String :=
  let esc (b : UInt8) : String :=
    let n := b.toNat
    if 32 ≤ n && n ≤ 126 && n != 34 && n != 92 then
      String.ofList [Char.ofNat n]
    else
      String.ofList ['\\', hexDigitCharLLVM (n / 16), hexDigitCharLLVM (n % 16)]
  String.join (bytes.map esc) ++ "\\00"

/-- H3.4 (Slice 41, C4): extract the static UTF-8 byte sequence (without trailing NUL) from an
    `allocCtor 249 [] [tupVar]` string literal lowered by `RealLCNFBridge`. Fails closed (`none`)
    if `scalars` is not a single constant byte-tuple ending in `0` with every byte `< 256`. -/
def extractConstStrBytes? (constU64s : List (VarId × UInt64))
    (constTuples : List (VarId × List VarId)) (scalars : List VarId) : Option (List UInt8) :=
  match scalars with
  | [tupVar] =>
    match constTuples.lookup tupVar with
    | none => none
    | some elemVars =>
      let bytes? := elemVars.mapM fun v =>
        match constU64s.lookup v with
        | some w => if w.toNat < 256 then some (UInt8.ofNat w.toNat) else none
        | none => none
      match bytes? with
      | some bs =>
        if !bs.isEmpty && bs.getLast? == some 0 then some bs.dropLast else none
      | none => none
  | _ => none

/-- Reconstruct an arbitrary-precision `Nat` from canonical little-endian base-`2^64` limbs. -/
def limbsToNatLLVM (limbs : List UInt64) : Nat :=
  limbs.foldr (fun w acc => acc * (2 ^ 64) + w.toNat) 0

/-- H3.4 (Slice 41, C4): extract the static big-`Nat` value from an `allocCtor 250 [] limbVars`
    literal lowered by `RealLCNFBridge`. Fails closed (`none`) if `scalars` is empty or any limb
    is not statically known. -/
def extractConstBigNat? (constU64s : List (VarId × UInt64)) (scalars : List VarId) : Option Nat :=
  if scalars.isEmpty then none
  else (scalars.mapM fun v => constU64s.lookup v).map limbsToNatLLVM

/-- H3.4 (Slice 41, C4): hosted 64-bit literal constructor extern declarations (`libleanshared.so`). -/
def hostedLiteralExternDecls : List String := [
  "declare ptr @lean_mk_string_unchecked(ptr, i64, i64)",
  "declare ptr @lean_cstr_to_nat(ptr)",
  "declare ptr @lean_big_usize_to_nat(i64)"
]

/-- Collect tuple variables that ONLY feed `allocCtor 249 [] [tupVar]` (never used anywhere else),
    so huge string-literal byte tuples do not allocate multi-hundred-field stack aggregates. -/
private partial def collectNonStr249Uses : LNIRCode → List VarId
  | .letBind _ _ (.allocCtor 249 [] [_]) k => collectNonStr249Uses k
  | .letBind _ _ rhs k => (collectExprVars rhs).map Prod.fst ++ collectNonStr249Uses k
  | .rawStore pv iv vv _ k => [pv, iv, vv] ++ collectNonStr249Uses k
  | .incRef ov _ k | .decRef ov _ k => ov :: collectNonStr249Uses k
  | .ite cv t e => cv :: collectNonStr249Uses t ++ collectNonStr249Uses e
  | .seqFor _ lo hi _ accInit _ body k =>
    [lo, hi, accInit] ++ collectNonStr249Uses body ++ collectNonStr249Uses k
  | .parFor _ len inputs _ kernel k =>
    let kVars := match kernel with
      | .customScalar _ ins body => ins ++ (collectScalarVars body).map Prod.fst
      | _ => []
    len :: inputs ++ kVars ++ collectNonStr249Uses k
  | .ret v => [v]
  | .unreachable => []

private partial def collectStr249TupleCandidates : LNIRCode → List VarId
  | .letBind _ _ (.allocCtor 249 [] [tupVar]) k => tupVar :: collectStr249TupleCandidates k
  | .letBind _ _ _ k | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k | .parFor _ _ _ _ _ k =>
    collectStr249TupleCandidates k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e =>
    collectStr249TupleCandidates t ++ collectStr249TupleCandidates e
  | .ret _ | .unreachable => []

private def strLitOnlyTupleVars (d : LNIRDecl) : List VarId :=
  let cands := collectStr249TupleCandidates d.body
  if cands.isEmpty then []
  else
    let otherUses := (d.params.map (·.id)) ++ collectNonStr249Uses d.body
    cands.filter fun v => !otherUses.contains v

/-- Mutable state for emitting LLVM instructions within a single declaration. -/
structure EmitState where
  optimized : Bool
  target    : TargetArch := .x86_64
  isa       : IsaLevel := IsaLevel.arm64Baseline
  rcMode    : RcMode := .atomic
  localScalarSigs : List (String × List LNIRType × LNIRType) := []
  closureBoxedDecls : List String := []
  strLitSkipTuples  : List VarId := []
  declGlobalPrefix  : String := "ln"
  retainedFacts : FactEnv := []
  varTypes  : List (VarId × LNIRType)
  nextTmp   : Nat := 0
  scalarBindings : List (VarId × String) := []
  ptrBindings    : List (VarId × String) := []
  constU64Bindings   : List (VarId × UInt64) := []
  constTupleBindings : List (VarId × List VarId) := []
  emittedGlobals   : List EmitItem := []
  usedRuntimeShims : List RuntimeShimAbi := []
  items     : List EmitItem := []
  deriving Inhabited

/-- Retained `nsw`/`nuw` flags for `lhs op rhs`, via the typed `LLVMLower` fact lookups. -/
def retainedOverflowFlags (facts : FactEnv) (op : BinOp) : ScalarExpr → ScalarExpr → LLVMAst.OverflowFlags
  | .var a, .var b =>
    match op with
    | .add => LLVMLower.overflowOf facts false a b
    | .sub => LLVMLower.subFlagsOf facts a b
    | .mul => LLVMLower.overflowOf facts true a b
    | _ => .none
  | _, _ => .none

def retainedAlignForPtr (facts : FactEnv) (ptrVar : VarId) (fallback : Nat := 8) : Nat :=
  let rec go : FactEnv → Nat
    | [] => fallback
    | .alignedPtr p n :: rest =>
      if p == ptrVar && n > fallback && (n &&& (n - 1)) == 0 && n % fallback == 0 then n
      else go rest
    | _ :: rest => go rest
  go facts

abbrev EmitM := StateM EmitState

/-- Fresh `"{prefixStr}_{k}"` name: a block label, or an `LLVMAst` register (no `%`). -/
def freshLabel (prefixStr : String := "bb") : EmitM String :=
  modifyGet fun st => (s!"{prefixStr}_{st.nextTmp}", { st with nextTmp := st.nextTmp + 1 })

def freshTmp (prefixStr : String := "t") : EmitM String := return "%" ++ (← freshLabel prefixStr)

/-- `LLVMAst` register operand for a `%name` SSA value from the string-level helpers. -/
def regOp (v : String) : Operand := .reg (v.drop 1).toString

/-- Strip leading `%` from a `%name` SSA value to get its `RegName`. -/
private def regName (v : String) : RegName := stripPct v

/-- Typed `EmitVal` for a stack slot `%slot_v<vid>`. -/
private def slotVal (vid : VarId) : EmitVal := .reg ("slot_v" ++ toString vid)

/-- Convert an SSA/literal token string (`%r`, `@g`, `0`, `null`, ...) to a typed `EmitVal`. -/
private def ev (s : String) : EmitVal := EmitVal.ofToken s

/-- Emit a single typed `LLVMAst.Emit.EmitItem`. -/
def emitItem (it : EmitItem) : EmitM Unit := do
  modify fun st => { st with items := st.items ++ [it] }

/-- Emit a sequence of typed `LLVMAst.Emit.EmitItem`s. -/
def emitItems (its : List EmitItem) : EmitM Unit := do
  modify fun st => { st with items := st.items ++ its }

/-- Emit typed `LLVMAst` instructions through the proved `LLVMAst.PP.ppInstr` printer. -/
def emitInstrs (is : List LLVMInstr) : EmitM Unit :=
  emitItems (is.map .instr)

/-- Emit a basic block label (`lbl:`). -/
private def emitLabel (lbl : String) : EmitM Unit :=
  emitItem (.label lbl)

/-- Emit an indented LLVM comment line (`  ; msg`). -/
private def emitComment (msg : String) : EmitM Unit :=
  emitItem (.comment true msg)

/-- Emit a `call void @llvm.trap()` via typed `LLVMAst`. -/
private def emitTrapCall : EmitM Unit :=
  emitInstrs [.call none .void "llvm.trap" []]

/-- Run a counter-indexed `LLVMLower` builder on the shared counter (its `t{k}` registers
never collide with the `_`-suffixed `freshTmp` names) and emit its instructions. -/
def emitBuilt (b : Nat → RegName × Nat × List LLVMInstr) : EmitM Operand := do
  let (r, k, is) := b (← get).nextTmp
  modify fun st => { st with nextTmp := k }
  emitInstrs is
  return .reg r

def getVarSlotType (vid : VarId) : EmitM LNIRType := do
  return ((← get).varTypes.lookup vid).getD .i64

private def loadVarSlotRaw (vid : VarId) (pfx : String) : EmitM (String × String) := do
  let llvmTy := slotLLVMType (← getVarSlotType vid)
  let raw ← freshTmp pfx
  emitItem (.loadTy (regName raw) llvmTy (slotVal vid) 8)
  return (llvmTy, raw)

/-- Load a `VarId` as an `i64` SSA value (converting `ptr` via `ptrtoint` or `i256` via `trunc` if necessary). -/
def loadVarAsI64 (vid : VarId) : EmitM String := do
  let (llvmTy, raw) ← loadVarSlotRaw vid "ld"
  if llvmTy == "i64" then return raw
  else if llvmTy == "i256" then
    let c ← freshTmp "tr64"
    emitInstrs [.trunc (regName c) .i256 (regOp raw) .i64]
    return c
  else if llvmTy == "ptr" then
    let c ← freshTmp "p2i"
    emitInstrs [.ptrtoint (regName c) 0 (regOp raw) .i64]
    return c
  else
    let c ← freshTmp "extr"
    emitItem (.extractValTy (regName c) llvmTy (ev raw) 0)
    return c

/-- Load a `VarId` as an `i256` SSA value (converting `i64` via `zext` if necessary). -/
def loadVarAsI256 (vid : VarId) : EmitM String := do
  let (llvmTy, raw) ← loadVarSlotRaw vid "ld256"
  if llvmTy == "i256" then return raw
  let v64 ← if llvmTy == "i64" then pure raw else loadVarAsI64 vid
  let c ← freshTmp "zext256"
  emitInstrs [.zext (regName c) .i64 (regOp v64) .i256]
  return c

/-- Load a `VarId` as an LLVM `ptr` SSA value (converting `i64` via `inttoptr` if necessary). -/
def loadVarAsPtr (vid : VarId) : EmitM String := do
  match (← get).ptrBindings.lookup vid with
  | some v => return v
  | none =>
    let (llvmTy, raw) ← loadVarSlotRaw vid "ldp"
    if llvmTy == "ptr" then return raw
    else if llvmTy == "i64" || llvmTy == "i256" then
      let v64 ← if llvmTy == "i64" then pure raw else do
        let tr ← freshTmp "tr64"
        emitInstrs [.trunc (regName tr) .i256 (regOp raw) .i64]
        pure tr
      let c ← freshTmp "i2p"
      emitInstrs [.inttoptr (regName c) .i64 (regOp v64) 0]
      return c
    else return "null"

/-- Store an `i64` SSA value into `%slot_v{dst}`, coercing to the slot's type if needed. -/
def storeI64ToVar (dst : VarId) (valI64 : String) : EmitM Unit := do
  modify fun st => { st with ptrBindings := st.ptrBindings.filter (·.1 != dst) }
  let llvmTy := slotLLVMType (← getVarSlotType dst)
  if llvmTy == "i64" then
    emitItem (.storeTy "i64" (ev valI64) (slotVal dst) 8)
  else if llvmTy == "i256" then
    let z ← freshTmp "zext256"
    emitItem (.castTy (regName z) "zext" "i64" (ev valI64) "i256")
    emitItem (.storeTy "i256" (ev z) (slotVal dst) 8)
  else if llvmTy == "ptr" then
    let p ← freshTmp "i2p"
    emitItem (.castTy (regName p) "inttoptr" "i64" (ev valI64) "ptr")
    emitItem (.storeTy "ptr" (ev p) (slotVal dst) 8)
  else
    emitComment ("tuple slot %slot_v" ++ toString dst ++ " skipped scalar store")

/-- Store an `i256` SSA value into `%slot_v{dst}`, coercing to the slot's type if needed. -/
def storeI256ToVar (dst : VarId) (valI256 : String) : EmitM Unit := do
  modify fun st => { st with ptrBindings := st.ptrBindings.filter (·.1 != dst) }
  let llvmTy := slotLLVMType (← getVarSlotType dst)
  if llvmTy == "i256" then
    emitItem (.storeTy "i256" (ev valI256) (slotVal dst) 8)
  else if llvmTy == "i64" || llvmTy == "ptr" then
    let tr ← freshTmp "tr64"
    emitItem (.castTy (regName tr) "trunc" "i256" (ev valI256) "i64")
    storeI64ToVar dst tr
  else
    emitComment ("tuple slot %slot_v" ++ toString dst ++ " skipped i256 store")

/-- Store a `ptr` SSA value into `%slot_v{dst}`, coercing to the slot's type if needed. -/
def storePtrToVar (dst : VarId) (valPtr : String) : EmitM Unit := do
  modify fun st => { st with ptrBindings := st.ptrBindings.filter (·.1 != dst) }
  let llvmTy := slotLLVMType (← getVarSlotType dst)
  if llvmTy == "ptr" then
    emitItem (.storeTy "ptr" (ev valPtr) (slotVal dst) 8)
  else if llvmTy == "i64" || llvmTy == "i256" then
    let i ← freshTmp "p2i"
    emitItem (.castTy (regName i) "ptrtoint" "ptr" (ev valPtr) "i64")
    storeI64ToVar dst i
  else
    emitComment ("tuple slot %slot_v" ++ toString dst ++ " skipped ptr store")

/-- Copy value from `%slot_v{src}` to `%slot_v{dst}`. -/
def copyVarSlot (dst src : VarId) : EmitM Unit := do
  let llvmDst := slotLLVMType (← getVarSlotType dst)
  if llvmDst == "ptr" then storePtrToVar dst (← loadVarAsPtr src)
  else if llvmDst == "i256" then storeI256ToVar dst (← loadVarAsI256 src)
  else if llvmDst == "i64" then storeI64ToVar dst (← loadVarAsI64 src)
  else
    let llvmSrc := slotLLVMType (← getVarSlotType src)
    if llvmSrc == llvmDst then
      let tmp ← freshTmp "tup"
      emitItem (.loadTy (regName tmp) llvmDst (slotVal src) 8)
      emitItem (.storeTy llvmDst (ev tmp) (slotVal dst) 8)
    else
      storeI64ToVar dst (← loadVarAsI64 src)

/-- Check whether a `ScalarExpr` references any 256-bit variable or 256-bit operator. -/
partial def scalarExprIs256Bit : ScalarExpr → EmitM Bool
  | .constU64 _ | .constBool _ => return false
  | .var id => return (← getVarSlotType id).is256Bit
  | .binOp (.addChecked256) _ _ | .binOp (.subChecked256) _ _ | .binOp (.mulChecked256) _ _ => return true
  | .binOp _ l r => return (← scalarExprIs256Bit l) || (← scalarExprIs256Bit r)
  | .unaryOp .clz256 _ => return true
  | .unaryOp _ a => scalarExprIs256Bit a
  | .select c t e | .fma c t e => return (← scalarExprIs256Bit c) || (← scalarExprIs256Bit t) || (← scalarExprIs256Bit e)

partial def scalarExprIsBoolValued : ScalarExpr → EmitM Bool
  | .constBool _ => return true
  | .constU64 _ => return false
  | .var id => return (← getVarSlotType id) == .i1
  | .binOp (.eq) _ _ | .binOp (.lt) _ _ | .binOp (.le) _ _ => return true
  | .binOp _ _ _ => return false
  | .unaryOp .not a => scalarExprIsBoolValued a
  | .unaryOp _ _ => return false
  | .select _ t e => return (← scalarExprIsBoolValued t) && (← scalarExprIsBoolValued e)
  | .fma _ _ _ => return false

abbrev LNIRScalarExpr := ScalarExpr

/-- HEAPOBJ_CONTRACT C2.3: branch to a fresh block reached only through `p ≠ null` **and** `p & 1 = 0`
    (a real `lean_object*`). The immediate/null path goes to `immLbl` (created by the caller). -/
def emitHeapGuard (p pfx immLbl : String) : EmitM Unit := do
  let isNull ← freshTmp (pfx ++ "_null")
  let pInt ← freshTmp (pfx ++ "_pint")
  let tagBit ← freshTmp (pfx ++ "_tbit")
  let isTagged ← freshTmp (pfx ++ "_tagged")
  let tagLbl ← freshLabel (pfx ++ "_tag")
  let heapLbl ← freshLabel (pfx ++ "_heap")
  emitItems [
    .icmpTy (regName isNull) .eq "ptr" (ev p) .null,
    .condBrEx (ev isNull) immLbl tagLbl,
    .label tagLbl,
    .castTy (regName pInt) "ptrtoint" "ptr" (ev p) "i64",
    .binTy (regName tagBit) "and" "i64" (ev pInt) (.nat 1),
    .icmpTy (regName isTagged) .ne "i64" (ev tagBit) (.nat 0),
    .condBrEx (ev isTagged) immLbl heapLbl,
    .label heapLbl
  ]

/-- C2.1: `UInt64`/`USize`/`Float`/`Float32` never fit the 63-bit in-pointer `lean_box` payload, so they are boxed
    as heap scalar objects (`lean_box_uint64`/`_usize`/`_float`/`_float32` layout: a 0-object ctor whose scalar
    area at byte `8` holds the bits). Returns the scalar byte width; narrower integers stay in-pointer. -/
def heapBoxWidth? : LNIRType → Option Nat
  | .i64 | .usize | .f64 => some 8
  | .f32 => some 4
  | _ => none

/-- Byte shift (`0` for 1B, `1` for 2B, `2` for 4B, `3` for 8B) and helper suffix for scalar-array elements. -/
private def sarrayElemSuffix : LNIRType → String
  | .i1 | .i8 => "_e1"
  | .i16 => "_e2"
  | .i32 | .f32 => "_e4"
  | _ => ""

/-- Emit target-aware `lean_sarray_object.m_size` load (byte offset 8, `size_t` = `i32` on ILP32 targets, `i64` on 64-bit). -/
private def emitSarraySizeLoad (pfx arrPtr : String) : EmitM String := do
  let target := (← get).target
  let szPtr ← freshTmp (pfx ++ "_ptr")
  emitItem (.gepTy (regName szPtr) true "i8" (ev arrPtr) "i64" (.nat 8))
  if target.isILP32 then
    let sz32 ← freshTmp (pfx ++ "_u32")
    let szVal ← freshTmp (pfx ++ "_val")
    emitItem (.loadTy (regName sz32) "i32" (ev szPtr) 4)
    emitItem (.castTy (regName szVal) "zext" "i32" (ev sz32) "i64")
    return szVal
  else
    let szVal ← freshTmp (pfx ++ "_val")
    emitItem (.loadTy (regName szVal) "i64" (ev szPtr) 8)
    return szVal

/-- Element byte width stored in `lean_sarray_object.m_header.m_other` (`1`, `2`, `4`, or `8`). -/
private def sarrayElemByteSize : LNIRType → Nat
  | .i1 | .i8 => 1
  | .i16 => 2
  | .i32 | .f32 => 4
  | _ => 8

/-- Emit complete `lean_sarray_object` header (`m_rc = 1`, `m_cs_sz = 0`, `m_other = elemBytes`,
    `m_tag = LeanScalarArray = 248`) and target-aware `m_size`/`m_capacity` writes. -/
private def emitSarrayHeaderStores (pfx outArr nVal : String) (elemBytes : Nat) : EmitM Unit := do
  let target := (← get).target
  let csPtr ← freshTmp (pfx ++ "_cs_ptr")
  let otPtr ← freshTmp (pfx ++ "_ot_ptr")
  let tgPtr ← freshTmp (pfx ++ "_tg_ptr")
  let szPtr ← freshTmp (pfx ++ "_sz_ptr")
  let capPtr ← freshTmp (pfx ++ "_cap_ptr")
  emitItems [
    .storeTy "i32" (.nat 1) (ev outArr) 4,
    .gepTy (regName csPtr) true "i8" (ev outArr) "i64" (.nat 4),
    .storeTy "i16" (.nat 0) (ev csPtr) 2,
    .gepTy (regName otPtr) true "i8" (ev outArr) "i64" (.nat 6),
    .storeTy "i8" (.nat elemBytes) (ev otPtr) 1,
    .gepTy (regName tgPtr) true "i8" (ev outArr) "i64" (.nat 7),
    .storeTy "i8" (.nat 248) (ev tgPtr) 1,
    .gepTy (regName szPtr) true "i8" (ev outArr) "i64" (.nat 8)
  ]
  if target.isILP32 then
    let n32 ← freshTmp (pfx ++ "_n32")
    emitItems [
      .castTy (regName n32) "trunc" "i64" (ev nVal) "i32",
      .storeTy "i32" (ev n32) (ev szPtr) 4,
      .gepTy (regName capPtr) true "i8" (ev outArr) "i64" (.nat 12),
      .storeTy "i32" (ev n32) (ev capPtr) 4
    ]
  else
    emitItems [
      .storeTy "i64" (ev nVal) (ev szPtr) 8,
      .gepTy (regName capPtr) true "i8" (ev outArr) "i64" (.nat 16),
      .storeTy "i64" (ev nVal) (ev capPtr) 8
    ]

/-- Byte offset of `lean_sarray_object.m_data[]` (`16` on 32-bit ILP32 targets, `24` on 64-bit targets). -/
private def sarrayDataByteOffset (target : TargetArch) : Nat :=
  if target.isILP32 then 16 else 24

private def emitSarrayDataPtr (pfx arrPtr : String) : EmitM String := do
  let target := (← get).target
  let dataPtr ← freshTmp pfx
  emitItem (.gepTy (regName dataPtr) true "i8" (ev arrPtr) "i64" (.nat (sarrayDataByteOffset target)))
  return dataPtr

/-- Emit target-ABI raw object allocation (`@malloc(i32)` on ILP32 targets; hosted/standalone
    unified `@lean_native_alloc_raw(i64)` on 64-bit targets) with `size_t` overflow trap.
    Every caller (`parFor` dot/non-dot) immediately initializes a complete `lean_sarray_object`
    header (`m_rc = 1`, `m_cs_sz = 0`, `m_other = elemBytes`, `m_tag = 248`, `m_size = m_capacity`). -/
private def emitTargetMalloc (pfx outArr bytesVal : String) (elemBound? : Option (String × UInt64) := none) : EmitM Unit := do
  let target := (← get).target
  let emitTrapIf (ovfCond : String) : EmitM Unit := do
    let trapLbl ← freshLabel (pfx ++ "_alloc_trap")
    let okLbl ← freshLabel (pfx ++ "_alloc_ok")
    emitItems [
      .condBrEx (ev ovfCond) trapLbl okLbl,
      .label trapLbl,
      .instr (.call none .void "llvm.trap" []),
      .term .unreachable,
      .label okLbl
    ]
  if target.isILP32 then
    let ovfBytes ← freshTmp (pfx ++ "_ovf_b")
    let ovfCond ← match elemBound? with
      | some (nVal, maxElems) =>
        let ovfN ← freshTmp (pfx ++ "_ovf_n")
        let ovfAny ← freshTmp (pfx ++ "_ovf")
        emitItems [
          .icmpTy (regName ovfN) .ugt "i64" (ev nVal) (.nat maxElems.toNat),
          .icmpTy (regName ovfBytes) .ugt "i64" (ev bytesVal) (.nat 4294967295),
          .binTy (regName ovfAny) "or" "i1" (ev ovfN) (ev ovfBytes)
        ]
        pure ovfAny
      | none =>
        emitItem (.icmpTy (regName ovfBytes) .ugt "i64" (ev bytesVal) (.nat 4294967295))
        pure ovfBytes
    emitTrapIf ovfCond
    let sz32 ← freshTmp (pfx ++ "_sz32")
    emitItems [
      .castTy (regName sz32) "trunc" "i64" (ev bytesVal) "i32",
      .callEx (some (regName outArr)) false "noalias " "ptr" "malloc" [⟨"i32", "", ev sz32⟩]
    ]
  else
    match elemBound? with
    | some (nVal, maxElems) =>
      let ovfN ← freshTmp (pfx ++ "_ovf_n")
      emitItem (.icmpTy (regName ovfN) .ugt "i64" (ev nVal) (.nat maxElems.toNat))
      emitTrapIf ovfN
    | none => pure ()
    emitItem (.callEx (some (regName outArr)) false "noalias " "ptr" "lean_native_alloc_raw" [⟨"i64", "", ev bytesVal⟩])

/-- Emit an element-width `getelementptr inbounds` + `load` (zero-extended to `i64`) at `idxVal` from `basePtr`. -/
private def emitTypedArrayLoadValue (pfx basePtr idxVal : String) (elemTy : LNIRType)
    (defaultAlign : Nat := 8) (valPfx? : Option String := none) : EmitM String := do
  let elemPtr ← freshTmp (pfx ++ "_gep")
  let vPfx := valPfx?.getD (pfx ++ "_val")
  match elemTy with
  | .i1 | .i8 =>
    let rawVal ← freshTmp (pfx ++ "_i8")
    let elemVal ← freshTmp vPfx
    emitItems [
      .gepTy (regName elemPtr) true "i8" (ev basePtr) "i64" (ev idxVal),
      .loadTy (regName rawVal) "i8" (ev elemPtr) 1,
      .castTy (regName elemVal) "zext" "i8" (ev rawVal) "i64"
    ]
    return elemVal
  | .i16 =>
    let rawVal ← freshTmp (pfx ++ "_i16")
    let elemVal ← freshTmp vPfx
    emitItems [
      .gepTy (regName elemPtr) true "i16" (ev basePtr) "i64" (ev idxVal),
      .loadTy (regName rawVal) "i16" (ev elemPtr) 2,
      .castTy (regName elemVal) "zext" "i16" (ev rawVal) "i64"
    ]
    return elemVal
  | .i32 | .f32 =>
    let rawVal ← freshTmp (pfx ++ "_i32")
    let elemVal ← freshTmp vPfx
    emitItems [
      .gepTy (regName elemPtr) true "i32" (ev basePtr) "i64" (ev idxVal),
      .loadTy (regName rawVal) "i32" (ev elemPtr) 4,
      .castTy (regName elemVal) "zext" "i32" (ev rawVal) "i64"
    ]
    return elemVal
  | _ =>
    let elemVal ← freshTmp vPfx
    emitItems [
      .gepTy (regName elemPtr) true "i64" (ev basePtr) "i64" (ev idxVal),
      .loadTy (regName elemVal) "i64" (ev elemPtr) defaultAlign
    ]
    return elemVal

private def emitTypedArrayLoad (dst : VarId) (pfx basePtr idxVal : String) (elemTy : LNIRType)
    (defaultAlign : Nat := 8) : EmitM Unit := do
  let elemVal ← emitTypedArrayLoadValue pfx basePtr idxVal elemTy defaultAlign
  storeI64ToVar dst elemVal

/-- Emit an element-width `getelementptr inbounds` + `store` (truncated from `i64`) at `idxVal` into `basePtr`. -/
private def emitTypedArrayStore (pfx basePtr idxVal valI64 : String) (elemTy : LNIRType) : EmitM Unit := do
  let elemPtr ← freshTmp (pfx ++ "_gep")
  match elemTy with
  | .i1 | .i8 =>
    let tr ← freshTmp (pfx ++ "_tr8")
    emitItems [
      .gepTy (regName elemPtr) true "i8" (ev basePtr) "i64" (ev idxVal),
      .castTy (regName tr) "trunc" "i64" (ev valI64) "i8",
      .storeTy "i8" (ev tr) (ev elemPtr) 1
    ]
  | .i16 =>
    let tr ← freshTmp (pfx ++ "_tr16")
    emitItems [
      .gepTy (regName elemPtr) true "i16" (ev basePtr) "i64" (ev idxVal),
      .castTy (regName tr) "trunc" "i64" (ev valI64) "i16",
      .storeTy "i16" (ev tr) (ev elemPtr) 2
    ]
  | .i32 | .f32 =>
    let tr ← freshTmp (pfx ++ "_tr32")
    emitItems [
      .gepTy (regName elemPtr) true "i32" (ev basePtr) "i64" (ev idxVal),
      .castTy (regName tr) "trunc" "i64" (ev valI64) "i32",
      .storeTy "i32" (ev tr) (ev elemPtr) 4
    ]
  | _ =>
    emitItems [
      .gepTy (regName elemPtr) true "i64" (ev basePtr) "i64" (ev idxVal),
      .storeTy "i64" (ev valI64) (ev elemPtr) 8
    ]

private def emitChecked256Op (opName pfx lVal rVal res : String) : EmitM String := do
  let ov ← freshTmp (pfx ++ "_ov")
  let flag ← freshTmp (pfx ++ "_flag")
  let trapLbl ← freshLabel (pfx ++ "_trap")
  let okLbl ← freshLabel (pfx ++ "_ok")
  let useLimbs := (← get).target.isAArch64 && (opName == "uadd" || opName == "usub")
  let callee := if useLimbs then "lean_native_u256_" ++ opName ++ "_limbs"
                else "llvm." ++ opName ++ ".with.overflow.i256"
  emitItems [
    .callEx (some (regName ov)) false "" "{ i256, i1 }" callee [⟨"i256", "", ev lVal⟩, ⟨"i256", "", ev rVal⟩],
    .extractValTy (regName flag) "{ i256, i1 }" (ev ov) 1,
    .condBrEx (ev flag) trapLbl okLbl,
    .label trapLbl,
    .instr (.call none .void "llvm.trap" []),
    .term .unreachable,
    .label okLbl,
    .extractValTy (regName res) "{ i256, i1 }" (ev ov) 0
  ]
  return res

partial def emitScalarExprWithWidth (w : IntWidth) (e : LNIRScalarExpr) : EmitM Operand := do
  let is256 := w == .i256
  let sfx := if is256 then "256" else ""
  let pp := LLVMAst.PP.ppVal
  let cw := LLVMLower.cW w
  let emitSub (x : LNIRScalarExpr) : EmitM Operand := emitScalarExprWithWidth w x
  let emit256 (x : LNIRScalarExpr) : EmitM Operand := emitScalarExprWithWidth .i256 x
  let emitConst (v : Nat) (pfx : String) : EmitM Operand := do
    if is256 then
      let res ← freshLabel pfx
      emitInstrs [.add res .none .i256 (cw 0) (cw v)]
      return .reg res
    else return cw v
  match e with
  | .constU64 v => emitConst v.toNat "c256"
  | .constBool b => emitConst (if b then 1 else 0) "b256"
  | .var id =>
    match (← get).scalarBindings.lookup id with
    | none => return regOp (← if is256 then loadVarAsI256 id else loadVarAsI64 id)
    | some v =>
      if !is256 then return regOp v
      else
        let wide ← freshLabel "bound256"
        emitInstrs [.zext wide .i64 (regOp v) .i256]
        return .reg wide
  | .binOp .bitXor (.binOp .bitXor a b) c =>
    let st ← get
    if !is256 && st.optimized && st.target.isAArch64 && st.isa.sha3 then
      let aVal := pp (← emitSub a)
      let bVal := pp (← emitSub b)
      let cVal := pp (← emitSub c)
      let va ← freshTmp "eor3_va"; let vb ← freshTmp "eor3_vb"; let vc ← freshTmp "eor3_vc"
      let vp ← freshTmp "eor3_vp"; let res ← freshTmp "eor3_res"
      emitItems [
        .insertElemTy (regName va) "<2 x i64>" .zero "i64" (ev aVal) "i64" (.nat 0),
        .insertElemTy (regName vb) "<2 x i64>" .zero "i64" (ev bVal) "i64" (.nat 0),
        .insertElemTy (regName vc) "<2 x i64>" .zero "i64" (ev cVal) "i64" (.nat 0),
        .callEx (some (regName vp)) false "" "<2 x i64>" "llvm.aarch64.crypto.eor3u.v2i64"
          [⟨"<2 x i64>", "", ev va⟩, ⟨"<2 x i64>", "", ev vb⟩, ⟨"<2 x i64>", "", ev vc⟩],
        .extractElemTy (regName res) "<2 x i64>" (ev vp) "i64" (.nat 0)
      ]
      return regOp res
    else
      let lVal ← emitSub (.binOp .bitXor a b)
      let rVal ← emitSub c
      let res ← freshLabel ("alu" ++ sfx)
      emitInstrs [.xor res w lVal rVal]
      return .reg res
  | .binOp op lhs rhs =>
    if is256 && (op == .clmul64 || op == .clmul64Hi || op == .gf2Affine || op == .eor3) then
      let v64 ← emitScalarExprWithWidth .i64 e
      let res ← freshLabel "alu256_gf"
      emitInstrs [.zext res .i64 v64 .i256]
      return .reg res
    else
    let lVal ← emitSub lhs
    let rVal ← emitSub rhs
    let res ← freshLabel ("alu" ++ sfx)
    let (lS, rS, resS) := (pp lVal, pp rVal, "%" ++ res)
    let emit (mk : RegName → LLVMInstr) : EmitM Operand := do emitInstrs [mk res]; return .reg res
    let emitChecked (intr : String) : EmitM Operand :=
      if is256 then regOp <$> emitChecked256Op intr intr lS rS resS
      else do let v256 ← emit256 e; emit (.trunc · .i256 v256 .i64)
    let emitDivRem (isMod : Bool) : EmitM Operand :=
      match is256, rhs with
      | false, .constU64 d =>
        emit fun r => if d == 0 then .add r .none w (if isMod then lVal else cw 0) (cw 0)
          else if isMod then .urem r w lVal rVal else .udiv r false w lVal rVal
      | _, _ => emitBuilt (LLVMLower.emitDivRem · isMod lVal rVal w)
    let emitShift (op : BinOp) : EmitM Operand :=
      match is256, rhs with
      | false, .constU64 k => emit (LLVMLower.shiftInstr op · w lVal (cw (k &&& 63).toNat))
      | _, _ => emitBuilt (LLVMLower.emitShift · op lVal rVal w)
    let emitCmp (pred : LLVMAst.ICmpPred) : EmitM Operand := emitBuilt (LLVMLower.emitCmp · pred lVal rVal w)
    let facts := (← get).retainedFacts
    let fl : LLVMAst.OverflowFlags := if is256 then .none else retainedOverflowFlags facts op lhs rhs
    match op with
    | .add    => emit (.add · fl w lVal rVal)
    | .sub    => emit (.sub · fl w lVal rVal)
    | .mul    =>
      let st ← get
      if !is256 && st.target == .thumbv6m && st.rcMode == .freestanding then
        -- ARMv6-M (`thumbv6m-none-eabi`) has native single-cycle 32-bit `muls` (`i32`)
        -- without any 64-bit multiply instruction, so `mul i64` lowers to an undefined
        -- `__aeabi_lmul` runtime libcall in freestanding builds. Emit four 32-bit `mul i32`
        -- partial products (`a0*b0`, `a0*b1`, `a1*b0` -> `muls` directly, `0` libcalls!).
        let a0 ← freshTmp "m64_a0"; let aHi ← freshTmp "m64_ahi"; let a1 ← freshTmp "m64_a1"
        let b0 ← freshTmp "m64_b0"; let bHi ← freshTmp "m64_bhi"; let b1 ← freshTmp "m64_b1"
        let a0L ← freshTmp "m64_a0l"; let a0H ← freshTmp "m64_a0h"
        let b0L ← freshTmp "m64_b0l"; let b0H ← freshTmp "m64_b0h"
        let p00 ← freshTmp "m64_p00"; let p01 ← freshTmp "m64_p01"
        let p10 ← freshTmp "m64_p10"; let p11 ← freshTmp "m64_p11"
        let p00H ← freshTmp "m64_p00h"; let p01L ← freshTmp "m64_p01l"; let p10L ← freshTmp "m64_p10l"
        let m1a ← freshTmp "m64_m1a"; let m1 ← freshTmp "m64_m1"
        let p00L ← freshTmp "m64_p00l"; let m1Sh ← freshTmp "m64_m1sh"; let lo32 ← freshTmp "m64_lo32"
        let p01H ← freshTmp "m64_p01h"; let p10H ← freshTmp "m64_p10h"; let m1H ← freshTmp "m64_m1h"
        let c1 ← freshTmp "m64_c1"; let c2 ← freshTmp "m64_c2"; let hiBase ← freshTmp "m64_hib"
        let abCross1 ← freshTmp "m64_x1"; let abCross2 ← freshTmp "m64_x2"
        let crossSum ← freshTmp "m64_xs"; let hi32 ← freshTmp "m64_hi32"
        let lo64 ← freshTmp "m64_lo64"; let hi64 ← freshTmp "m64_hi64"; let hiSh ← freshTmp "m64_hish"
        emitItems [
          .castTy (regName a0) "trunc" "i64" (ev lS) "i32",
          .binTy (regName aHi) "lshr" "i64" (ev lS) (.nat 32),
          .castTy (regName a1) "trunc" "i64" (ev aHi) "i32",
          .castTy (regName b0) "trunc" "i64" (ev rS) "i32",
          .binTy (regName bHi) "lshr" "i64" (ev rS) (.nat 32),
          .castTy (regName b1) "trunc" "i64" (ev bHi) "i32",
          .binTy (regName a0L) "and" "i32" (ev a0) (.nat 65535),
          .binTy (regName a0H) "lshr" "i32" (ev a0) (.nat 16),
          .binTy (regName b0L) "and" "i32" (ev b0) (.nat 65535),
          .binTy (regName b0H) "lshr" "i32" (ev b0) (.nat 16),
          .binTy (regName p00) "mul" "i32" (ev a0L) (ev b0L),
          .binTy (regName p01) "mul" "i32" (ev a0L) (ev b0H),
          .binTy (regName p10) "mul" "i32" (ev a0H) (ev b0L),
          .binTy (regName p11) "mul" "i32" (ev a0H) (ev b0H),
          .binTy (regName p00H) "lshr" "i32" (ev p00) (.nat 16),
          .binTy (regName p01L) "and" "i32" (ev p01) (.nat 65535),
          .binTy (regName p10L) "and" "i32" (ev p10) (.nat 65535),
          .binTy (regName m1a) "add" "i32" (ev p00H) (ev p01L),
          .binTy (regName m1) "add" "i32" (ev m1a) (ev p10L),
          .binTy (regName p00L) "and" "i32" (ev p00) (.nat 65535),
          .binTy (regName m1Sh) "shl" "i32" (ev m1) (.nat 16),
          .binTy (regName lo32) "or" "i32" (ev p00L) (ev m1Sh),
          .binTy (regName p01H) "lshr" "i32" (ev p01) (.nat 16),
          .binTy (regName p10H) "lshr" "i32" (ev p10) (.nat 16),
          .binTy (regName m1H) "lshr" "i32" (ev m1) (.nat 16),
          .binTy (regName c1) "add" "i32" (ev p11) (ev p01H),
          .binTy (regName c2) "add" "i32" (ev c1) (ev p10H),
          .binTy (regName hiBase) "add" "i32" (ev c2) (ev m1H),
          .binTy (regName abCross1) "mul" "i32" (ev a0) (ev b1),
          .binTy (regName abCross2) "mul" "i32" (ev a1) (ev b0),
          .binTy (regName crossSum) "add" "i32" (ev abCross1) (ev abCross2),
          .binTy (regName hi32) "add" "i32" (ev hiBase) (ev crossSum),
          .castTy (regName lo64) "zext" "i32" (ev lo32) "i64",
          .castTy (regName hi64) "zext" "i32" (ev hi32) "i64",
          .binTy (regName hiSh) "shl" "i64" (ev hi64) (.nat 32),
          .binTy (regName resS) "or" "i64" (ev hiSh) (ev lo64)
        ]
        return .reg res
      else emit (.mul · fl w lVal rVal)
    | .bitAnd => emit (.and_ · w lVal rVal)
    | .bitOr  => emit (.or_ · w lVal rVal)
    | .bitXor => emit (.xor · w lVal rVal)
    | .div    => emitDivRem false
    | .mod    => emitDivRem true
    | .shl    => emitShift .shl
    | .shr    => emitShift .shr
    | .sar    => emitShift .sar
    | .eq     => emitCmp .eq
    | .lt     => emitCmp .ult
    | .le     => emitCmp .ule
    | .addChecked256 => emitChecked "uadd"
    | .subChecked256 => emitChecked "usub"
    | .mulChecked256 => emitChecked "umul"
    | .clmul64 | .clmul64Hi =>
      let st ← get
      let isHi := op == .clmul64Hi
      let laneNat : Nat := if isHi then 1 else 0
      if st.optimized && (st.target == .x86_64 || st.target == .hybridCpuGpu) then
        let va ← freshTmp "cl_va"; let vb ← freshTmp "cl_vb"; let vp ← freshTmp "cl_vp"
        emitItems [
          .insertElemTy (regName va) "<2 x i64>" .zero "i64" (ev lS) "i64" (.nat 0),
          .insertElemTy (regName vb) "<2 x i64>" .zero "i64" (ev rS) "i64" (.nat 0),
          .callEx (some (regName vp)) false "" "<2 x i64>" "llvm.x86.pclmulqdq"
            [⟨"<2 x i64>", "", ev va⟩, ⟨"<2 x i64>", "", ev vb⟩, ⟨"i8", "", .nat 0⟩],
          .extractElemTy (regName resS) "<2 x i64>" (ev vp) "i64" (.nat laneNat)
        ]
        return .reg res
      else if st.optimized && st.target.isAArch64 && st.isa.sha3 then
        let vp8 ← freshTmp "cl_vp8"; let vp ← freshTmp "cl_vp"
        emitItems [
          .callEx (some (regName vp8)) false "" "<16 x i8>" "llvm.aarch64.neon.pmull64"
            [⟨"i64", "", ev lS⟩, ⟨"i64", "", ev rS⟩],
          .castTy (regName vp) "bitcast" "<16 x i8>" (ev vp8) "<2 x i64>",
          .extractElemTy (regName resS) "<2 x i64>" (ev vp) "i64" (.nat laneNat)
        ]
        return .reg res
      else
        let mut acc := "0"
        for i in [(if isHi then 1 else 0):64] do
          let bit ← freshTmp "cl_bit"; let low ← freshTmp "cl_low"; let mask ← freshTmp "cl_mask"
          let shifted ← freshTmp "cl_shift"; let term ← freshTmp "cl_term"; let next ← freshTmp "cl_acc"
          let shiftItem :=
            if isHi then EmitItem.binTy (regName shifted) "lshr" "i64" (ev lS) (.nat (64 - i))
            else EmitItem.binTy (regName shifted) "shl" "i64" (ev lS) (.nat i)
          emitItems [
            .binTy (regName bit) "lshr" "i64" (ev rS) (.nat i),
            .binTy (regName low) "and" "i64" (ev bit) (.nat 1),
            .binTy (regName mask) "sub" "i64" (.nat 0) (ev low),
            shiftItem,
            .binTy (regName term) "and" "i64" (ev shifted) (ev mask),
            .binTy (regName next) "xor" "i64" (ev acc) (ev term)
          ]
          acc := next
        return regOp acc
    | .gf2Affine =>
      let mut acc := "0"
      for i in [0:8] do
        let row ← freshTmp "gf_row"; let bits ← freshTmp "gf_bits"; let byte ← freshTmp "gf_byte"
        emitItems [
          .binTy (regName row) "lshr" "i64" (ev rS) (.nat (i * 8)),
          .binTy (regName bits) "and" "i64" (ev row) (ev lS),
          .binTy (regName byte) "and" "i64" (ev bits) (.nat 255)
        ]
        let mut parity := byte
        for shift in [4, 2, 1] do
          let hi ← freshTmp "gf_hi"; let folded ← freshTmp "gf_fold"
          emitItems [
            .binTy (regName hi) "lshr" "i64" (ev parity) (.nat shift),
            .binTy (regName folded) "xor" "i64" (ev parity) (ev hi)
          ]
          parity := folded
        let bit ← freshTmp "gf_bit"; let placed ← freshTmp "gf_placed"; let next ← freshTmp "gf_acc"
        emitItems [
          .binTy (regName bit) "and" "i64" (ev parity) (.nat 1),
          .binTy (regName placed) "shl" "i64" (ev bit) (.nat i),
          .binTy (regName next) "or" "i64" (ev acc) (ev placed)
        ]
        acc := next
      return regOp acc
    | .eor3 =>
      let st ← get
      let hi ← freshTmp "eor3_hi"; let lo ← freshTmp "eor3_lo"
      if st.optimized && st.target.isAArch64 && st.isa.sha3 then
        let va ← freshTmp "eor3_va"; let vb ← freshTmp "eor3_vb"; let vc ← freshTmp "eor3_vc"; let vp ← freshTmp "eor3_vp"
        emitItems [
          .binTy (regName hi) "lshr" "i64" (ev rS) (.nat 32),
          .binTy (regName lo) "and" "i64" (ev rS) (.nat 4294967295),
          .insertElemTy (regName va) "<2 x i64>" .zero "i64" (ev lS) "i64" (.nat 0),
          .insertElemTy (regName vb) "<2 x i64>" .zero "i64" (ev hi) "i64" (.nat 0),
          .insertElemTy (regName vc) "<2 x i64>" .zero "i64" (ev lo) "i64" (.nat 0),
          .callEx (some (regName vp)) false "" "<2 x i64>" "llvm.aarch64.crypto.eor3u.v2i64"
            [⟨"<2 x i64>", "", ev va⟩, ⟨"<2 x i64>", "", ev vb⟩, ⟨"<2 x i64>", "", ev vc⟩],
          .extractElemTy (regName resS) "<2 x i64>" (ev vp) "i64" (.nat 0)
        ]
        return .reg res
      else
        let hiXor ← freshTmp "eor3_hi_xor"
        emitItems [
          .binTy (regName hi) "lshr" "i64" (ev rS) (.nat 32),
          .binTy (regName lo) "and" "i64" (ev rS) (.nat 4294967295),
          .binTy (regName hiXor) "xor" "i64" (ev lS) (ev hi),
          .binTy (regName resS) "xor" "i64" (ev hiXor) (ev lo)
        ]
        return .reg res
  | .unaryOp op arg =>
    if !is256 && op == .clz256 then
      let v256 ← emit256 e
      let res ← freshLabel "un"
      emitInstrs [.trunc res .i256 v256 .i64]
      return .reg res
    else
      let aVal ← emitSub arg
      let res ← freshLabel ("un" ++ sfx)
      let isBool ← if op == .not then scalarExprIsBoolValued arg else pure false
      emitInstrs [match op with
        | .not => .xor res w aVal (cw (if isBool then 1 else 2 ^ w.bits - 1))
        | .neg => .sub res .none w (cw 0) aVal
        | .clz256 => .call (some res) (.int .i256) "llvm.ctlz.i256" [(.int .i256, aVal), (.int .i1, LLVMLower.cW .i1 0)]]
      return .reg res
  | .select cond thenVal elseVal =>
    let cVal ← emitSub cond
    let tVal ← emitSub thenVal
    let eVal ← emitSub elseVal
    let cBool ← freshLabel ("sel" ++ sfx ++ "_cond")
    let res ← freshLabel ("sel" ++ sfx)
    emitInstrs [.icmp cBool .ne (.int w) cVal (cw 0), .select res (.reg cBool) (.int w) tVal eVal]
    return .reg res
  | .fma a b c =>
    let aVal ← emitSub a
    let bVal ← emitSub b
    let cVal ← emitSub c
    let mulTmp ← freshLabel ("fma" ++ sfx ++ "_mul")
    let res ← freshLabel ("fma" ++ sfx ++ "_add")
    emitInstrs [.mul mulTmp .none w aVal bVal, .add res .none w (.reg mulTmp) cVal]
    return .reg res

/-- Lower a `ScalarExpr` into `i256` SSA instructions, returning the resulting `i256` SSA value string. -/
def emitScalarExpr256 (e : LNIRScalarExpr) (s : EmitState) : String × EmitState :=
  (LLVMAst.PP.ppVal <$> emitScalarExprWithWidth .i256 e) s

/-- Lower a `ScalarExpr` into `i64` SSA instructions, returning the resulting `i64` SSA value string. -/
def emitScalarExpr (e : LNIRScalarExpr) (s : EmitState) : String × EmitState :=
  (LLVMAst.PP.ppVal <$> emitScalarExprWithWidth .i64 e) s

/-- Emit 512-bit exact `mulDivDown` (`roundUp = false`) or `mulDivUp` (`roundUp = true`) for 256-bit EVM values. -/
def emitMulDiv512 (dst aVar bVar denomVar : VarId) (roundUp : Bool) : EmitM Unit := do
  let aVal ← loadVarAsI256 aVar
  let bVal ← loadVarAsI256 bVar
  let dVal ← loadVarAsI256 denomVar
  let a512 ← freshTmp "zext512_a"
  let b512 ← freshTmp "zext512_b"
  let d512 ← freshTmp "zext512_d"
  let prod512 ← freshTmp "mul512"
  let isZero ← freshTmp "d512_z"
  let safeD512 ← freshTmp "safe_d512"
  emitItems [
    .castTy (regName a512) "zext" "i256" (ev aVal) "i512",
    .castTy (regName b512) "zext" "i256" (ev bVal) "i512",
    .castTy (regName d512) "zext" "i256" (ev dVal) "i512",
    .binTy (regName prod512) "mul nuw" "i512" (ev a512) (ev b512),
    .icmpTy (regName isZero) .eq "i512" (ev d512) (.nat 0),
    .selectTy (regName safeD512) (ev isZero) "i512" (.nat 1) (ev d512)
  ]
  let num512 ← if roundUp then do
    let dMinus1 ← freshTmp "dm1_512"
    let numTmp ← freshTmp "num512"
    emitItems [
      .binTy (regName dMinus1) "sub" "i512" (ev safeD512) (.nat 1),
      .binTy (regName numTmp) "add" "i512" (ev prod512) (ev dMinus1)
    ]
    pure numTmp
  else pure prod512
  let quot512 ← freshTmp "udiv512"
  let res256 ← freshTmp "trunc256"
  emitItems [
    .binTy (regName quot512) "udiv" "i512" (ev num512) (ev safeD512),
    .castTy (regName res256) "trunc" "i512" (ev quot512) "i256"
  ]
  storeI256ToVar dst res256

/-- Lower an `LNIRExpr` and store its result into `%slot_v{dst}`. -/
def emitLetExpr (dst : VarId) (ty : LNIRType) (expr : LNIRExpr) : EmitM Unit := do
  let st ← get
  let opt := st.optimized
  let clearConsts (v : VarId) : EmitM Unit :=
    modify fun s => {
      s with
      constU64Bindings := s.constU64Bindings.filter (·.1 != v)
      constTupleBindings := s.constTupleBindings.filter (·.1 != v)
    }
  let recordShim (rtAbi : RuntimeShimAbi) : EmitM Unit :=
    modify fun s =>
      if s.usedRuntimeShims.any (·.llvmCallee == rtAbi.llvmCallee) then s
      else { s with usedRuntimeShims := s.usedRuntimeShims ++ [rtAbi] }
  let emitTypedLocalCallArg (argVar : VarId) (pTy : LNIRType) : EmitM CallArg := do
    let curTarget := (← get).target
    let llvmPTy := sigLLVMType curTarget pTy
    let pAttr := sigLLVMAttr curTarget pTy
    if llvmPTy == "void" then
      pure ⟨"ptr", "", .null⟩
    else if llvmPTy == "ptr" then
      let p ← loadVarAsPtr argVar
      pure ⟨"ptr", "", ev p⟩
    else
      let v64 ← loadVarAsI64 argVar
      let v64' ← if pTy == .i1 then do
        let m ← freshTmp "call_bmask"
        emitItem (.binTy (regName m) "and" "i64" (ev v64) (.nat 1))
        pure m
      else pure v64
      if llvmPTy == "i64" then
        pure ⟨"i64", "", ev v64'⟩
      else if llvmPTy == "double" then
        let bc ← freshTmp "call_dbc"
        emitItem (.castTy (regName bc) "bitcast" "i64" (ev v64') "double")
        pure ⟨"double", "", ev bc⟩
      else
        let tr ← freshTmp "call_tr"
        emitItem (.castTy (regName tr) "trunc" "i64" (ev v64') llvmPTy)
        pure ⟨llvmPTy, pAttr, ev tr⟩
  clearConsts dst
  match expr with
  | .scalar e =>
    match e with
    | .constU64 c =>
      modify fun s => { s with constU64Bindings := (dst, c) :: s.constU64Bindings }
    | _ => pure ()
    let dstIsPtr := slotLLVMType (← getVarSlotType dst) == "ptr"
    match e with
    | .var src =>
      let srcIsPtr := slotLLVMType (← getVarSlotType src) == "ptr"
      if dstIsPtr && srcIsPtr then
        copyVarSlot dst src
      else
        let is256 ← scalarExprIs256Bit e
        if ty.is256Bit || is256 then
          let val256 ← emitScalarExpr256 e
          storeI256ToVar dst val256
        else
          let val ← emitScalarExpr e
          storeI64ToVar dst val
    | _ =>
      let is256 ← scalarExprIs256Bit e
      if ty.is256Bit || is256 then
        let val256 ← emitScalarExpr256 e
        storeI256ToVar dst val256
      else
        let val ← emitScalarExpr e
        storeI64ToVar dst val
  | .constU256 w =>
    let cVal ← freshTmp "c256"
    emitItem (.binTy (regName cVal) "add" "i256" (.nat 0) (.nat w.toNat))
    storeI256ToVar dst cVal
  | .mulDivDown aVar bVar denomVar =>
    emitMulDiv512 dst aVar bVar denomVar false
  | .mulDivUp aVar bVar denomVar =>
    emitMulDiv512 dst aVar bVar denomVar true
  | .storageLoad mapVar slotVar =>
    let mapPtr ← loadVarAsPtr mapVar
    let slotVal ← loadVarAsI256 slotVar
    let loadedVal ← freshTmp "sload_val"
    emitItems [
      .storeTy "i256" (ev slotVal) (.reg "evm_scratch_slot") 8,
      .storeTy "i256" (.nat 0) (.reg "evm_scratch_val") 8,
      .callEx none false "" "void" "lean_native_evm_sload"
        [⟨"ptr", "", ev mapPtr⟩, ⟨"ptr", "", .reg "evm_scratch_slot"⟩, ⟨"ptr", "", .reg "evm_scratch_val"⟩],
      .loadTy (regName loadedVal) "i256" (.reg "evm_scratch_val") 8
    ]
    storeI256ToVar dst loadedVal
  | .storageStore mapVar slotVar valVar =>
    let mapPtr ← loadVarAsPtr mapVar
    let slotVal ← loadVarAsI256 slotVar
    let val256 ← loadVarAsI256 valVar
    emitItems [
      .storeTy "i256" (ev slotVal) (.reg "evm_scratch_slot") 8,
      .storeTy "i256" (ev val256) (.reg "evm_scratch_val") 8,
      .callEx none false "" "void" "lean_native_evm_sstore"
        [⟨"ptr", "", ev mapPtr⟩, ⟨"ptr", "", .reg "evm_scratch_slot"⟩, ⟨"ptr", "", .reg "evm_scratch_val"⟩]
    ]
    storePtrToVar dst mapPtr
  | .mkTuple fields =>
    modify fun s => { s with constTupleBindings := (dst, fields) :: s.constTupleBindings }
    if (← get).strLitSkipTuples.contains dst then
      return ()
    let dstSlotTy ← getVarSlotType dst
    let llvmTy := slotLLVMType dstSlotTy
    let rcMode := (← get).rcMode
    if !opt && rcMode != .freestanding then
      -- In baseline mode, simulate boxed heap tuple allocation cost
      let f0 ← match fields[0]? with
        | some v => loadVarAsI64 v
        | none => pure "0"
      let boxed ← freshTmp "box_tup"
      emitItem (.callEx (some (regName boxed)) false "" "ptr" "lean_native_box_u64" [⟨"i64", "", ev f0⟩])
    if let .tuple fieldTys := dstSlotTy then
      let mut curAgg := "undef"
      for idx in [0 : fields.length] do
        if let some fVar := fields[idx]? then
          let fTy := tupleFieldLLVMType (fieldTys[idx]?.getD .i64)
          let fVal ← if fTy == "i256" then loadVarAsI256 fVar else loadVarAsI64 fVar
          let nextAgg ← freshTmp "tup_ins"
          emitItem (.insertValTy (regName nextAgg) llvmTy (ev curAgg) fTy (ev fVal) idx)
          curAgg := nextAgg
      emitItem (.storeTy llvmTy (ev curAgg) (slotVal dst) 8)
    else
      match fields[0]? with
      | some f0 => copyVarSlot dst f0
      | none => storeI64ToVar dst "0"
  | .projTuple tupleVar idx =>
    let tupSlotTy ← getVarSlotType tupleVar
    let llvmTupTy := slotLLVMType tupSlotTy
    if let .tuple fieldTys := tupSlotTy then
      let tupVal ← freshTmp "tup_ld"
      let extr ← freshTmp "tup_proj"
      emitItems [
        .loadTy (regName tupVal) llvmTupTy (slotVal tupleVar) 8,
        .extractValTy (regName extr) llvmTupTy (ev tupVal) idx
      ]
      if tupleFieldLLVMType (fieldTys[idx]?.getD .i64) == "i256" then storeI256ToVar dst extr
      else storeI64ToVar dst extr
    else
      let v ← loadVarAsI64 tupleVar
      storeI64ToVar dst v
  | .allocCtor tag objFields scalarFields =>
    if tag == 249 then
      -- H3.4 (Slice 41, C4): string literal → private UTF-8 global + `@lean_mk_string_unchecked`.
      -- Never emit `@lean_alloc_ctor(249, ...)`.
      let cur ← get
      if targetSupportsHostedRuntimeTable cur.target && objFields.isEmpty then
        match extractConstStrBytes? cur.constU64Bindings cur.constTupleBindings scalarFields with
        | some bytes =>
          let gid := cur.emittedGlobals.length
          let gsym := "." ++ cur.declGlobalPrefix ++ "_str_" ++ toString gid
          let gitem := EmitItem.constByteGlobal gsym (bytes.length + 1) (formatLLVMByteString bytes)
          modify fun s => { s with emittedGlobals := s.emittedGlobals ++ [gitem] }
          let o ← freshTmp "str_lit"
          emitItem (.callEx (some (regName o)) false "" "ptr" "lean_mk_string_unchecked"
            [⟨"ptr", "", .global gsym⟩, ⟨"i64", "", .nat bytes.length⟩, ⟨"i64", "", .nat (utf8CharLenLLVM bytes)⟩])
          storePtrToVar dst o
        | none =>
          emitTrapCall
          storePtrToVar dst "null"
      else
        emitTrapCall
        storePtrToVar dst "null"
    else if tag == 250 then
      -- H3.4 (Slice 41, C4): big-Nat literal → `@lean_big_usize_to_nat` (1-limb) or
      -- private decimal C-string global + `@lean_cstr_to_nat` (multi-limb). Never `@lean_alloc_ctor(250, ...)`.
      let cur ← get
      if targetSupportsHostedRuntimeTable cur.target && objFields.isEmpty then
        match extractConstBigNat? cur.constU64Bindings scalarFields with
        | some n =>
          let o ← freshTmp "bignat_lit"
          if scalarFields.length == 1 && n < 2 ^ 64 then
            emitItem (.callEx (some (regName o)) false "" "ptr" "lean_big_usize_to_nat" [⟨"i64", "", .nat n⟩])
          else
            let decBytes := (toString n).toUTF8.toList
            let gid := cur.emittedGlobals.length
            let gsym := "." ++ cur.declGlobalPrefix ++ "_bignat_" ++ toString gid
            let gitem := EmitItem.constByteGlobal gsym (decBytes.length + 1) (formatLLVMByteString decBytes)
            modify fun s => { s with emittedGlobals := s.emittedGlobals ++ [gitem] }
            emitItem (.callEx (some (regName o)) false "" "ptr" "lean_cstr_to_nat" [⟨"ptr", "", .global gsym⟩])
          storePtrToVar dst o
        | none =>
          emitTrapCall
          storePtrToVar dst "null"
      else
        emitTrapCall
        storePtrToVar dst "null"
    else if objFields.isEmpty && scalarFields.isEmpty then
      -- C2.1: a nullary ctor is the immediate `lean_box(tag)` = `inttoptr (2·tag + 1)`, never `null`
      let boxed ← freshTmp "ctor_nullary"
      emitItem (.castTy (regName boxed) "inttoptr" "i64" (.nat (2 * tag + 1)) "ptr")
      storePtrToVar dst boxed
    else
      -- `lean_alloc_ctor(tag, numObjs, scalarBytes)`; object fields at `8 + 8·i`, scalars after them (C1.2)
      let o ← freshTmp "ctor"
      let i32Attr := sigLLVMAttr st.target .i32
      emitItem (.callEx (some (regName o)) false "" "ptr" "lean_alloc_ctor"
        [⟨"i32", i32Attr, .nat tag⟩, ⟨"i32", i32Attr, .nat objFields.length⟩, ⟨"i32", i32Attr, .nat (8 * scalarFields.length)⟩])
      for (f, i) in (objFields ++ scalarFields).zipIdx do
        let a ← freshTmp "ctor_fld"
        emitItem (.gepTy (regName a) true "i8" (ev o) "i64" (.nat (8 + 8 * i)))
        if i < objFields.length then
          emitItem (.storeTy "ptr" (ev (← loadVarAsPtr f)) (ev a) 8)
        else
          emitItem (.storeTy "i64" (ev (← loadVarAsI64 f)) (ev a) 8)
      storePtrToVar dst o
  | .ctorGetScalar ctorVar idx _ =>
    -- C1.2 / H3.1: `allocCtor` writes scalar slot `i` as an 8-byte word after the object words,
    -- and `lean_alloc_ctor` stores `numObjs` in header byte `m_other` (offset 6), so the slot is
    -- at `o + 8 + 8·m_other + 8·i` (`lean_ctor_get_usize(o, numObjs + i)`). Guarded (C2.3).
    let p ← loadVarAsPtr ctorVar
    let trapLbl ← freshLabel "sproj_imm"
    emitHeapGuard p "sproj" trapLbl
    let nA ← freshTmp "sproj_nobjs_addr"
    let n8 ← freshTmp "sproj_nobjs8"
    let n64 ← freshTmp "sproj_nobjs"
    let wOff ← freshTmp "sproj_woff"
    let off ← freshTmp "sproj_off"
    let a ← freshTmp "sproj_addr"
    let v ← freshTmp "sproj_val"
    emitItems [
      .gepTy (regName nA) true "i8" (ev p) "i64" (.nat 6),
      .loadTy (regName n8) "i8" (ev nA) 1,
      .castTy (regName n64) "zext" "i8" (ev n8) "i64",
      .binTy (regName wOff) "shl" "i64" (ev n64) (.nat 3),
      .binTy (regName off) "add" "i64" (ev wOff) (.nat (8 + 8 * idx)),
      .gepTy (regName a) true "i8" (ev p) "i64" (ev off),
      .loadTy (regName v) "i64" (ev a) 8
    ]
    storeI64ToVar dst v
    let contLbl ← freshLabel "sproj_cont"
    emitItems [
      .term (.br contLbl),
      .label trapLbl,
      .instr (.call none .void "llvm.trap" []),
      .term .unreachable,
      .label contLbl
    ]
  | .ctorGetObj ctorVar idx =>
    -- C2.3: guarded `lean_ctor_get(o, i)` = load from `o + 8 + 8·i`; projecting an immediate is UB (trap).
    let p ← loadVarAsPtr ctorVar
    let trapLbl ← freshLabel "proj_imm"
    emitHeapGuard p "proj" trapLbl
    let a ← freshTmp "proj_addr"
    let v ← freshTmp "proj_val"
    emitItems [
      .gepTy (regName a) true "i8" (ev p) "i64" (.nat (8 + 8 * idx)),
      .loadTy (regName v) "ptr" (ev a) 8
    ]
    storePtrToVar dst v
    let contLbl ← freshLabel "proj_cont"
    emitItems [
      .term (.br contLbl),
      .label trapLbl,
      .instr (.call none .void "llvm.trap" []),
      .term .unreachable,
      .label contLbl
    ]
    if slotLLVMType (← getVarSlotType dst) == "ptr" then
      modify fun st => { st with ptrBindings := (dst, v) :: st.ptrBindings.filter (·.1 != dst) }
  | .isExclusive objVar =>
    -- C2.3 / P-cert C5: `lean_is_exclusive` tests null and the tag bit before reading `m_rc`;
    -- an immediate is (trivially) exclusive, matching `Eval` on tagged scalars.
    let p ← loadVarAsPtr objVar
    let immLbl ← freshLabel "isx_imm"
    let joinLbl ← freshLabel "isx_join"
    emitHeapGuard p "isx" immLbl
    let rc ← freshTmp "rc_val"
    let eq1 ← freshTmp "is_excl"
    let eq1_64 ← freshTmp "is_excl64"
    emitItems [
      .loadTy (regName rc) "i32" (ev p) 4,
      .icmpTy (regName eq1) .eq "i32" (ev rc) (.nat 1),
      .castTy (regName eq1_64) "zext" "i1" (ev eq1) "i64"
    ]
    storeI64ToVar dst eq1_64
    emitItems [.term (.br joinLbl), .label immLbl]
    storeI64ToVar dst "1"
    emitItems [.term (.br joinLbl), .label joinLbl]
  | .sarrayLen arrVar =>
    let arrPtr ← loadVarAsPtr arrVar
    let szVal ← emitSarraySizeLoad "sz" arrPtr
    storeI64ToVar dst szVal
  | .sarrayDataPtr arrVar _ =>
    let arrPtr ← loadVarAsPtr arrVar
    let dataPtr ← emitSarrayDataPtr "data_ptr" arrPtr
    storePtrToVar dst dataPtr
  | .sarrayEnsureExclusive arrVar elemTy =>
    let arrPtr ← loadVarAsPtr arrVar
    let cowFn := "lean_native_ensure_exclusive" ++ sarrayElemSuffix elemTy
    if opt then
      -- Inline fast-path exclusivity check with @llvm.expect.i1
      let rcVal ← freshTmp "cow_rc"
      let isExcl ← freshTmp "cow_excl"
      let expExcl ← freshTmp "cow_exp"
      let fastLbl ← freshLabel "cow_fast"
      let slowLbl ← freshLabel "cow_slow"
      let mergeLbl ← freshLabel "cow_merge"
      let clonedPtr ← freshTmp "cow_cloned"
      emitItems [
        .loadTy (regName rcVal) "i32" (ev arrPtr) 4,
        .icmpTy (regName isExcl) .eq "i32" (ev rcVal) (.nat 1),
        .callEx (some (regName expExcl)) false "" "i1" "llvm.expect.i1" [⟨"i1", "", ev isExcl⟩, ⟨"i1", "", .bool true⟩],
        .condBrEx (ev expExcl) fastLbl slowLbl,
        .label fastLbl
      ]
      storePtrToVar dst arrPtr
      emitItems [
        .term (.br mergeLbl),
        .label slowLbl,
        .callEx (some (regName clonedPtr)) false "" "ptr" cowFn [⟨"ptr", "", ev arrPtr⟩]
      ]
      storePtrToVar dst clonedPtr
      emitItems [.term (.br mergeLbl), .label mergeLbl]
    else
      let exclPtr ← freshTmp "cow_base"
      emitItem (.callEx (some (regName exclPtr)) false "" "ptr" cowFn [⟨"ptr", "", ev arrPtr⟩])
      storePtrToVar dst exclPtr
  | .sarrayGet arrVar idxVar elemTy =>
    let arrPtr ← loadVarAsPtr arrVar
    let idxVal ← loadVarAsI64 idxVar
    let dataPtr ← emitSarrayDataPtr "sget_data" arrPtr
    emitTypedArrayLoad dst "sget" dataPtr idxVal elemTy
  | .sarraySet arrVar idxVar valVar elemTy =>
    let arrPtr ← loadVarAsPtr arrVar
    let idxVal ← loadVarAsI64 idxVar
    let valI64 ← loadVarAsI64 valVar
    let cowFn := "lean_native_ensure_exclusive" ++ sarrayElemSuffix elemTy
    let targetArr ←
      if opt then
        pure arrPtr
      else do
        let excl ← freshTmp "sset_excl"
        emitItem (.callEx (some (regName excl)) false "" "ptr" cowFn [⟨"ptr", "", ev arrPtr⟩])
        pure excl
    let dataPtr ← emitSarrayDataPtr "sset_data" targetArr
    emitTypedArrayStore "sset" dataPtr idxVal valI64 elemTy
    storePtrToVar dst targetArr
  | .rawLoad ptrVar idxVar elemTy =>
    let rawPtr ← loadVarAsPtr ptrVar
    let idxVal ← loadVarAsI64 idxVar
    let curFacts := (← get).retainedFacts
    let al := if idxVal == "0" then retainedAlignForPtr curFacts ptrVar 8 else 8
    emitTypedArrayLoad dst "rld" rawPtr idxVal elemTy al
  | .boxScalar valVar bty =>
    let v ← loadVarAsI64 valVar
    if let some w := heapBoxWidth? bty then
      -- slot bits are stored at the scalar offset `8`; a `Float32` occupies the low 4 bytes (little-endian targets)
      let o ← freshTmp "box_heap"
      let a ← freshTmp "box_fld"
      let i32Attr := sigLLVMAttr st.target .i32
      emitItems [
        .callEx (some (regName o)) false "" "ptr" "lean_alloc_ctor"
          [⟨"i32", i32Attr, .nat 0⟩, ⟨"i32", i32Attr, .nat 0⟩, ⟨"i32", i32Attr, .nat (Nat.max w 8)⟩],
        .gepTy (regName a) true "i8" (ev o) "i64" (.nat 8),
        -- the whole 8-byte slot is written (the payload is zero-extended), so the area is `max w 8` bytes
        .storeTy "i64" (ev v) (ev a) 8
      ]
      storePtrToVar dst o
    else if opt then
      -- Inline tagged pointer scalar boxing: (v << 1) | 1
      let sh ← freshTmp "tag_shl"
      let tagged ← freshTmp "tag_or"
      let taggedPtr ← freshTmp "tag_ptr"
      emitItems [
        .binTy (regName sh) "shl" "i64" (ev v) (.nat 1),
        .binTy (regName tagged) "or" "i64" (ev sh) (.nat 1),
        .castTy (regName taggedPtr) "inttoptr" "i64" (ev tagged) "ptr"
      ]
      storePtrToVar dst taggedPtr
    else
      let boxed ← freshTmp "box_call"
      emitItem (.callEx (some (regName boxed)) false "" "ptr" "lean_native_box_u64" [⟨"i64", "", ev v⟩])
      storePtrToVar dst boxed
  | .unboxScalar boxVar bty =>
    let p ← loadVarAsPtr boxVar
    if let some w := heapBoxWidth? bty then
      let a ← freshTmp "unbox_fld"
      let r ← freshTmp "unbox_heap"
      emitItem (.gepTy (regName a) true "i8" (ev p) "i64" (.nat 8))
      if w == 8 then
        emitItem (.loadTy (regName r) "i64" (ev a) 8)
        storeI64ToVar dst r
      else
        let z ← freshTmp "unbox_zx"
        emitItems [
          .loadTy (regName r) "i32" (ev a) 4,
          .castTy (regName z) "zext" "i32" (ev r) "i64"
        ]
        storeI64ToVar dst z
    else if opt then
      let pInt ← freshTmp "untag_int"
      let uVal ← freshTmp "untag_shr"
      emitItems [
        .castTy (regName pInt) "ptrtoint" "ptr" (ev p) "i64",
        .binTy (regName uVal) "lshr" "i64" (ev pInt) (.nat 1)
      ]
      storeI64ToVar dst uVal
    else
      let uVal ← freshTmp "unbox_call"
      emitItem (.callEx (some (regName uVal)) false "" "i64" "lean_native_unbox_u64" [⟨"ptr", "", ev p⟩])
      storeI64ToVar dst uVal
  | .call callee args _ isExt =>
    let st ← get
    let localSig? := (st.localScalarSigs.find? (fun (nm, pTys, _) => nm == callee && pTys.length == args.length)).map Prod.snd
    if !isExt && callee == "lean_native_box_u64" && args.length == 1 && slotLLVMType ty == "ptr" then
      let v ← loadVarAsI64 args.head!
      let boxed ← freshTmp "call_box"
      emitItem (.callEx (some (regName boxed)) false "" "ptr" "lean_native_box_u64" [⟨"i64", "", ev v⟩])
      storePtrToVar dst boxed
    else if !isExt && callee == "lean_native_unbox_u64" && args.length == 1 && slotLLVMType ty == "i64" then
      let p ← loadVarAsPtr args.head!
      let uVal ← freshTmp "call_unbox"
      emitItem (.callEx (some (regName uVal)) false "" "i64" "lean_native_unbox_u64" [⟨"ptr", "", ev p⟩])
      storeI64ToVar dst uVal
    else if !isExt && callee == "lean_native_ensure_exclusive" && args.length == 1 && slotLLVMType ty == "ptr" then
      let argVar := args.head!
      let elemTy := match (← getVarSlotType argVar), ty with
        | .sarray eTy, _ => eTy
        | _, .sarray eTy => eTy
        | _, _ => .i64
      let cowFn := "lean_native_ensure_exclusive" ++ sarrayElemSuffix elemTy
      let p ← loadVarAsPtr argVar
      let excl ← freshTmp "call_excl"
      emitItem (.callEx (some (regName excl)) false "" "ptr" cowFn [⟨"ptr", "", ev p⟩])
      storePtrToVar dst excl
    else if !isExt && callee == "lean_native_sarray_len" && args.length == 1 && slotLLVMType ty == "i64" then
      let arrPtr ← loadVarAsPtr args.head!
      let szVal ← emitSarraySizeLoad "sz" arrPtr
      storeI64ToVar dst szVal
    else if !isExt && (rcAdtCtorCallSig? callee).any (·.length == args.length) then
      -- H3.1 (C4.2): `oset`/`sset`/`setTag`/`del`/ctor-tag on a stock `lean_ctor_object`
      let sig := (rcAdtCtorCallSig? callee).getD []
      let callArgs ← (args.zip sig).mapM fun (v, isPtr) => do
        if isPtr then pure ⟨"ptr", "", ev (← loadVarAsPtr v)⟩ else pure ⟨"i64", "", ev (← loadVarAsI64 v)⟩
      if callee == "lean_native_ctor_tag" then
        -- an unboxed scrutinee (`u64` tag / `Bool`) is its own tag, as in `evalCode`
        if slotLLVMType (← getVarSlotType args.head!) == "ptr" then
          let t ← freshTmp "ctag"
          emitItem (.callEx (some (regName t)) false "" "i64" "lean_native_ctor_tag" callArgs)
          storeI64ToVar dst t
        else storeI64ToVar dst (← loadVarAsI64 args.head!)
      else if callee == "lean_native_dec_box" then
        -- H3.2 Batch 2B (Slice 38, C4): release a fresh temporary `.boxScalar` allocation after a
        -- borrowed (`@&`) call via `@lean_native_dec_obj(ptr %b, i64 1)`.
        if st.rcMode != .freestanding then
          emitItem (.callEx none false "" "void" "lean_native_dec_obj" (callArgs ++ [⟨"i64", "", .nat 1⟩]))
        storeI64ToVar dst "0"
      else
        emitItem (.callEx none false "" "void" callee callArgs)
        storeI64ToVar dst "0"
    else if !isExt && callee == "lean_native_rt_alloc_closure" then
      -- H3.4 (Slice 41, C1): emit real C function pointer `@lean_closure_fn_<funId>___boxed` for
      -- `m_fun` in `lean_native_rt_alloc_closure(void*, unsigned, unsigned)`; never `inttoptr funId`.
      let cur ← get
      match lookupRuntimeShimAbi? cur.target callee, args with
      | some rtAbi, [funVar, arVar, nfVar] =>
        match cur.constU64Bindings.lookup funVar with
        | some funId =>
          let fnSym := closureBoxedSymLLVM funId.toNat
          if cur.closureBoxedDecls.contains fnSym then
            recordShim rtAbi
            let ar64 ← loadVarAsI64 arVar
            let nf64 ← loadVarAsI64 nfVar
            let ar32 ← freshTmp "cl_ar32"
            let nf32 ← freshTmp "cl_nf32"
            let clObj ← freshTmp "cl_obj"
            let i32Attr := sigLLVMAttr cur.target .i32
            emitItems [
              .castTy (regName ar32) "trunc" "i64" (ev ar64) "i32",
              .castTy (regName nf32) "trunc" "i64" (ev nf64) "i32",
              .callEx (some (regName clObj)) false "" "ptr" rtAbi.llvmCallee
                [⟨"ptr", "", .global fnSym⟩, ⟨"i32", i32Attr, ev ar32⟩, ⟨"i32", i32Attr, ev nf32⟩]
            ]
            storePtrToVar dst clObj
          else
            emitTrapCall
            storePtrToVar dst "null"
        | none =>
          emitTrapCall
          storePtrToVar dst "null"
      | _, _ =>
        emitTrapCall
        storePtrToVar dst "null"
    else if !isExt && strHasPrefix callee "lean_native_rt_" then
      -- H3.4 (Slice 41, C5): verified closed `RuntimeTable` shim dispatch.
      match lookupRuntimeShimAbi? st.target callee with
      | some rtAbi =>
        if rtAbi.sig.args.length == args.length && runtimeShimRetSlotOk ty rtAbi.sig.ret then
          recordShim rtAbi
          let callArgs ← (args.zip rtAbi.sig.args).mapM fun (argVar, mode) => do
            if argModeIsPtr mode then
              pure ⟨"ptr", "", ev (← loadVarAsPtr argVar)⟩
            else
              let lt := argModeLLVMType mode
              let pAttr := argModeLLVMAttr st.target mode
              let v64 ← loadVarAsI64 argVar
              if lt == "i64" then pure ⟨"i64", "", ev v64⟩
              else
                let tr ← freshTmp "rt_tr"
                emitItem (.castTy (regName tr) "trunc" "i64" (ev v64) lt)
                pure ⟨lt, pAttr, ev tr⟩
          let retLLVM := retModeLLVMType rtAbi.sig.ret
          let retAttr := retModeLLVMAttr st.target rtAbi.sig.ret
          if retLLVM == "void" then
            emitItem (.callEx none false "" "void" rtAbi.llvmCallee callArgs)
            storeI64ToVar dst "0"
          else if retLLVM == "ptr" then
            let r ← freshTmp "rt_ptr"
            emitItem (.callEx (some (regName r)) false "" "ptr" rtAbi.llvmCallee callArgs)
            storePtrToVar dst r
          else if retLLVM == "i64" then
            let r ← freshTmp "rt_i64"
            emitItem (.callEx (some (regName r)) false "" "i64" rtAbi.llvmCallee callArgs)
            storeI64ToVar dst r
          else
            let r ← freshTmp "rt_sc"
            let zx ← freshTmp "rt_zx"
            emitItems [
              .callEx (some (regName r)) false retAttr retLLVM rtAbi.llvmCallee callArgs,
              .castTy (regName zx) "zext" retLLVM (ev r) "i64"
            ]
            storeI64ToVar dst zx
        else
          emitTrapCall
          if slotLLVMType ty == "ptr" then storePtrToVar dst "null" else storeI64ToVar dst "0"
      | none =>
        emitTrapCall
        if slotLLVMType ty == "ptr" then storePtrToVar dst "null" else storeI64ToVar dst "0"
    else if !isExt && slotLLVMType ty == "ptr" && (localSig?.any fun (_, r) => sigLLVMType st.target r == "ptr") then
      -- H3.1 / H3.4 (C4): a local call returning a heap/tagged object (`ptr` ABI); arguments use exact param ABI types.
      let some (paramTys, _) := localSig? | storePtrToVar dst "null"
      let callArgs ← (args.zip paramTys).mapM fun (argVar, pTy) => emitTypedLocalCallArg argVar pTy
      let r ← freshTmp "call_obj"
      emitItem (.callEx (some (regName r)) false "" "ptr" (sanitizeSymbol callee) callArgs)
      storePtrToVar dst r
    else if !isExt && slotLLVMType ty == "i64" then
      match localSig? with
      | some (paramTys, retSigTy) =>
        let callArgs ← (args.zip paramTys).mapM fun (argVar, pTy) => emitTypedLocalCallArg argVar pTy
        let llvmRTy := sigLLVMType st.target retSigTy
        let rAttr := sigLLVMAttr st.target retSigTy
        if llvmRTy == "void" then
          emitItem (.callEx none false "" "void" (sanitizeSymbol callee) callArgs)
          storeI64ToVar dst "0"
        else
          let callRes ← freshTmp "call"
          emitItem (.callEx (some (regName callRes)) false rAttr llvmRTy (sanitizeSymbol callee) callArgs)
          let callRes64 ← if llvmRTy == "i64" then pure callRes
            else if llvmRTy == "double" then do
              let bc ← freshTmp "call_rbc"
              emitItem (.castTy (regName bc) "bitcast" "double" (ev callRes) "i64")
              pure bc
            else do
              let zx ← freshTmp "call_zx"
              emitItem (.castTy (regName zx) "zext" llvmRTy (ev callRes) "i64")
              pure zx
          storeI64ToVar dst callRes64
      | none =>
        emitTrapCall
        storeI64ToVar dst "0"
    else
      emitTrapCall
      let sTy := slotLLVMType ty
      if sTy == "ptr" then storePtrToVar dst "null"
      else if sTy == "i256" then storeI256ToVar dst "0"
      else storeI64ToVar dst "0"

/-- Emit inline or baseline reference count adjustment (`incRef` / `decRef`) under `RcMode`.
    H3.2 Batch 2C (Slice 40A): on hosted 64-bit targets (`!isFreestandingEmbedded && !isILP32`),
    `count == 0` is a no-op, `incRef` with `count > 65536` (`LEAN_RC_INC_MAX`) delegates to
    `@lean_native_inc`, and the `-O3` inline `rc <= 0` cold branch across ALL hosted `rcMode`s
    calls out-of-line `@lean_native_inc` / `@lean_native_dec` so MT (`m_rc < 0`) and persistent/sticky
    objects obey exact pinned `v4.35.0` `lean.h` semantics. Freestanding and ILP32 stay unchanged. -/
def emitRefCountOp (isInc : Bool) (objVar : VarId) (count : Nat) : EmitM Unit := do
  let st ← get
  if st.rcMode == .freestanding then return ()
  let hosted64 := !st.target.isFreestandingEmbedded && !st.target.isILP32
  if hosted64 && count == 0 then return ()
  let objPtr ← loadVarAsPtr objVar
  if !isInc && st.rcMode == .singleThreaded && isCtorObjType (← getVarSlotType objVar) then
    -- H3.1 / Slice 40A: `@lean_native_dec_obj` handles both ST (`rc == c` release) and hosted 64-bit MT (`rc < 0`).
    emitItem (.callEx none false "" "void" "lean_native_dec_obj" [⟨"ptr", "", ev objPtr⟩, ⟨"i64", "", .nat count⟩])
  else if st.optimized && hosted64 && isInc && count > 65536 then
    emitItem (.callEx none false "" "void" "lean_native_inc" [⟨"ptr", "", ev objPtr⟩, ⟨"i64", "", .nat count⟩])
  else if st.optimized then
    let isNull ← freshTmp "rc_null"
    let chkTagLbl ← freshLabel "rc_tag"
    let chkLbl ← freshLabel "rc_chk"
    let updLbl ← freshLabel "rc_upd"
    let doneLbl ← freshLabel "rc_done"
    let pInt ← freshTmp "rc_pint"
    let tagBit ← freshTmp "rc_tbit"
    let isTagged ← freshTmp "rc_tagged"
    let rcVal ← freshTmp "rc_cur"
    let isPos ← freshTmp "rc_pos"
    let expPos ← freshTmp "rc_exp"
    let nextRc ← freshTmp "rc_next"
    let updItems : List EmitItem :=
      if st.rcMode == .atomic then
        let rmwOp : LLVMAst.AtomicRMWOp := if isInc then .add else .sub
        let ord : LLVMAst.AtomicOrdering := if isInc then .monotonic else .acqRel
        [.label updLbl, .atomicRmwTy (regName nextRc) rmwOp (ev objPtr) "i32" (.nat count) ord 4, .term (.br doneLbl)]
      else
        let opStr := if isInc then (if hosted64 then "add" else "add nsw") else "sub nsw"
        [.label updLbl, .binTy (regName nextRc) opStr "i32" (ev rcVal) (.nat count),
         .storeTy "i32" (ev nextRc) (ev objPtr) 4, .term (.br doneLbl)]
    let prefixItems : List EmitItem := [
      .icmpTy (regName isNull) .eq "ptr" (ev objPtr) .null,
      .condBrEx (ev isNull) doneLbl chkTagLbl,
      .label chkTagLbl,
      .castTy (regName pInt) "ptrtoint" "ptr" (ev objPtr) "i64",
      .binTy (regName tagBit) "and" "i64" (ev pInt) (.nat 1),
      .icmpTy (regName isTagged) .ne "i64" (ev tagBit) (.nat 0),
      .condBrEx (ev isTagged) doneLbl chkLbl,
      .label chkLbl,
      .loadTy (regName rcVal) "i32" (ev objPtr) 4,
      .icmpTy (regName isPos) .sgt "i32" (ev rcVal) (.nat 0),
      .callEx (some (regName expPos)) false "" "i1" "llvm.expect.i1" [⟨"i1", "", ev isPos⟩, ⟨"i1", "", .bool true⟩]
    ]
    if hosted64 then
      let coldLbl ← freshLabel "rc_cold"
      let coldFn := if isInc then "lean_native_inc" else "lean_native_dec"
      emitItems (prefixItems ++ [.condBrEx (ev expPos) updLbl coldLbl] ++ updItems ++ [
        .label coldLbl,
        .callEx none false "" "void" coldFn [⟨"ptr", "", ev objPtr⟩, ⟨"i64", "", .nat count⟩],
        .term (.br doneLbl),
        .label doneLbl
      ])
    else
      emitItems (prefixItems ++ [.condBrEx (ev expPos) updLbl doneLbl] ++ updItems ++ [.label doneLbl])
  else
    let fn := if isInc then "lean_native_inc" else "lean_native_dec"
    emitItem (.callEx none false "" "void" fn [⟨"ptr", "", ev objPtr⟩, ⟨"i64", "", .nat count⟩])

/-- Emit a `parFor` data-parallel loop in LLVM IR with direct SSA `phi` induction variable
    and fresh output `sarray` allocation of exact length `nVal` (matching `evalParFor` fresh-buffer semantics). -/
def emitParForLoop (outVar lenVar : VarId) (inputs : List VarId) (elemTy : LNIRType)
    (kernel : ParallelKernelKind) : EmitM Unit := do
  let st ← get
  let opt := st.optimized
  let nVal ← loadVarAsI64 lenVar
  let in0Var := inputs[0]?.getD outVar
  let in1Var := inputs[1]?.getD in0Var
  let in0Arr ← loadVarAsPtr in0Var
  let in1Arr ← loadVarAsPtr in1Var
  let in0ElemTy := match (← getVarSlotType in0Var) with | .sarray eTy => eTy | _ => elemTy
  let in1ElemTy := match (← getVarSlotType in1Var) with | .sarray eTy => eTy | _ => elemTy
  emitComment "certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition"
  let outArr ← freshTmp "par_out"
  let isDot := match kernel with | .dotProduct => true | _ => false
  if isDot then do
    let dotElemBytes := sarrayElemByteSize elemTy
    let dotAllocBytes := sarrayDataByteOffset st.target + dotElemBytes
    emitTargetMalloc "dot" outArr (toString dotAllocBytes)
    emitSarrayHeaderStores "dot" outArr "1" dotElemBytes
  else do
    let (bytesData, elemShift) ←
      match elemTy with
      | .i1 | .i8 => pure (nVal, 0)
      | .i16 =>
        let b ← freshTmp "par_b16"
        emitItem (.binTy (regName b) "shl" "i64" (ev nVal) (.nat 1))
        pure (b, 1)
      | .i32 | .f32 =>
        let b ← freshTmp "par_b32"
        emitItem (.binTy (regName b) "shl" "i64" (ev nVal) (.nat 2))
        pure (b, 2)
      | _ =>
        let b ← freshTmp "par_b64"
        emitItem (.binTy (regName b) "shl" "i64" (ev nVal) (.nat 3))
        pure (b, 3)
    let totalBytes ← freshTmp "par_tot_bytes"
    let hdrBytes := sarrayDataByteOffset st.target
    emitItem (.binTy (regName totalBytes) "add" "i64" (ev bytesData) (.nat hdrBytes))
    let maxAllocBytes : UInt64 := if st.target.isWasm then 4294967295 else (0 : UInt64) - 1
    let maxElems : UInt64 := (maxAllocBytes - hdrBytes.toUInt64) >>> elemShift.toUInt64
    emitTargetMalloc "par" outArr totalBytes (some (nVal, maxElems))
    emitSarrayHeaderStores "par" outArr nVal (sarrayElemByteSize elemTy)
  storePtrToVar outVar outArr
  let outData ← emitSarrayDataPtr "par_out_data" outArr
  let in0Data ← emitSarrayDataPtr "par_in0_data" in0Arr
  let in1Data ← emitSarrayDataPtr "par_in1_data" in1Arr

  let preHdrLbl ← freshLabel "par_prehdr"
  let condLbl ← freshLabel "par_cond"
  let bodyLbl ← freshLabel "par_body"
  let latchLbl ← freshLabel "par_latch"
  let exitLbl ← freshLabel "par_exit"
  let ivVal ← freshTmp "par_iv"
  let nextIv ← freshTmp "par_iv_next"
  let cmpVal ← freshTmp "par_cmp"
  let accVal ← freshTmp "par_acc"
  let nextAcc ← freshTmp "par_acc_next"
  emitItems [
    .term (.br preHdrLbl),
    .label preHdrLbl,
    .term (.br condLbl),
    .label condLbl,
    .phiTy (regName ivVal) "i64" [(.nat 0, preHdrLbl), (ev nextIv, latchLbl)]
  ]
  if isDot then
    emitItem (.phiTy (regName accVal) "i64" [(.nat 0, preHdrLbl), (ev nextAcc, latchLbl)])
  emitItem (.icmpTy (regName cmpVal) .ult "i64" (ev ivVal) (ev nVal))
  emitItems [.condBrEx (ev cmpVal) bodyLbl exitLbl, .label bodyLbl]

  let loadIn0 : EmitM String := emitTypedArrayLoadValue "p_in0" in0Data ivVal in0ElemTy
  let loadIn1 : EmitM String := emitTypedArrayLoadValue "p_in1" in1Data ivVal in1ElemTy
  let resVal ← match kernel with
    | .mapScaleAdd scale bias => do
      let v0 ← loadIn0; let m ← freshTmp "msa_mul"; let a ← freshTmp "msa_add"
      emitItems [
        .binTy (regName m) "mul" "i64" (ev v0) (.nat scale.toNat),
        .binTy (regName a) "add" "i64" (ev m) (.nat bias.toNat)
      ]
      pure a
    | .zipAdd => do
      let v0 ← loadIn0; let v1 ← loadIn1; let a ← freshTmp "za_add"
      emitItem (.binTy (regName a) "add" "i64" (ev v0) (ev v1)); pure a
    | .zipMul | .dotProduct => do
      let v0 ← loadIn0; let v1 ← loadIn1; let m ← freshTmp "zm_mul"
      emitItem (.binTy (regName m) "mul" "i64" (ev v0) (ev v1)); pure m
    | .saxpy alphaBits => do
      let v0 ← loadIn0; let v1 ← loadIn1; let m ← freshTmp "sax_mul"; let a ← freshTmp "sax_add"
      emitItems [
        .binTy (regName m) "mul" "i64" (ev v0) (.nat alphaBits.toNat),
        .binTy (regName a) "add" "i64" (ev m) (ev v1)
      ]
      pure a
    | .stencil1D3Pt wLeft wCenter wRight => do
      let vCenter ← loadIn0
      let stPreLbl ← freshLabel "st_pre"
      let stIntLbl ← freshLabel "st_int"
      let stJoinLbl ← freshLabel "st_join"
      let isZero ← freshTmp "st_iz"
      let ivPlus1 ← freshTmp "st_ip1"
      let atEnd ← freshTmp "st_end"
      let isBnd ← freshTmp "st_bnd"
      let ivMinus1 ← freshTmp "st_im1"
      let mL ← freshTmp "st_ml"
      let mC ← freshTmp "st_mc"
      let mR ← freshTmp "st_mr"
      let sLC ← freshTmp "st_slc"
      let sAll ← freshTmp "st_sall"
      let stRes ← freshTmp "st_res"
      emitItems [
        .term (.br stPreLbl),
        .label stPreLbl,
        .icmpTy (regName isZero) .eq "i64" (ev ivVal) (.nat 0),
        .binTy (regName ivPlus1) "add" "i64" (ev ivVal) (.nat 1),
        .icmpTy (regName atEnd) .uge "i64" (ev ivPlus1) (ev nVal),
        .binTy (regName isBnd) "or" "i1" (ev isZero) (ev atEnd),
        .condBrEx (ev isBnd) stJoinLbl stIntLbl,
        .label stIntLbl,
        .binTy (regName ivMinus1) "sub" "i64" (ev ivVal) (.nat 1)
      ]
      let vLeft ← emitTypedArrayLoadValue "p_st_l" in0Data ivMinus1 in0ElemTy
      let vRight ← emitTypedArrayLoadValue "p_st_r" in0Data ivPlus1 in0ElemTy
      emitItems [
        .binTy (regName mL) "mul" "i64" (ev vLeft) (.nat wLeft.toNat),
        .binTy (regName mC) "mul" "i64" (ev vCenter) (.nat wCenter.toNat),
        .binTy (regName mR) "mul" "i64" (ev vRight) (.nat wRight.toNat),
        .binTy (regName sLC) "add" "i64" (ev mL) (ev mC),
        .binTy (regName sAll) "add" "i64" (ev sLC) (ev mR),
        .term (.br stJoinLbl),
        .label stJoinLbl,
        .phiTy (regName stRes) "i64" [(ev vCenter, stPreLbl), (ev sAll, stIntLbl)]
      ]
      pure stRes
    | .customScalar idxVar inVars body => do
      let saved := (← get).scalarBindings
      let savedFacts := (← get).retainedFacts
      let shadowed := idxVar :: inVars
      let keepFact (f : RetainedFact) : Bool :=
        match f with
        | .idxLt i n => !shadowed.contains i && !shadowed.contains n
        | .noOverflowAdd a b _ _ | .noOverflowSub a b _ _ | .noOverflowMul a b _ _ =>
          !shadowed.contains a && !shadowed.contains b
        | .alignedPtr p _ => !shadowed.contains p
        | .disjointSlices a b la lb =>
          !shadowed.contains a && !shadowed.contains b &&
          !shadowed.contains la && !shadowed.contains lb
        | .exclusiveObj o => !shadowed.contains o
      let mut bindings := [(idxVar, ivVal)]
      for (bound, input) in inVars.zip inputs do
        let arr ← loadVarAsPtr input
        let inETy := match (← getVarSlotType input) with | .sarray eTy => eTy | _ => elemTy
        let ptr ← emitSarrayDataPtr "cs_ptr" arr
        let value ← emitTypedArrayLoadValue "cs_at" ptr ivVal inETy 8 (some "cs_value")
        bindings := bindings ++ [(bound, value)]
      modify fun s => {
        s with
        scalarBindings := bindings ++ saved
        retainedFacts := savedFacts.filter keepFact }
      let value := LLVMAst.PP.ppVal (← emitScalarExprWithWidth .i64 body)
      modify fun s => { s with scalarBindings := saved, retainedFacts := savedFacts }; pure value
  if isDot then do
    emitItem (.binTy (regName nextAcc) "add" "i64" (ev accVal) (ev resVal))
  else do
    emitTypedArrayStore "p_out" outData ivVal resVal elemTy
  let addOp := if opt then "add nuw" else "add"
  let loopMd : Nat := if opt then 0 else 3
  emitItems [
    .term (.br latchLbl),
    .label latchLbl,
    .binTy (regName nextIv) addOp "i64" (ev ivVal) (.nat 1),
    .brLoop condLbl loopMd,
    .label exitLbl
  ]
  if isDot then
    emitTypedArrayStore "dot_out" outData "0" accVal elemTy

/-- Check if a loop body accesses contiguous memory (`rawLoad`, `rawStore`, `sarrayGet`, `sarraySet`). -/
partial def loopBodyHasArrayMem : LNIRCode → Bool
  | .letBind _ _ (.rawLoad _ _ _) _ | .letBind _ _ (.sarrayGet _ _ _) _
  | .letBind _ _ (.sarraySet _ _ _ _) _ | .rawStore _ _ _ _ _ | .parFor _ _ _ _ _ _ => true
  | .letBind _ _ _ k | .incRef _ _ k | .decRef _ _ k => loopBodyHasArrayMem k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => loopBodyHasArrayMem t || loopBodyHasArrayMem e
  | .ret _ | .unreachable => false

/-- Try to extract a multi-way tag comparison `ite` chain on a single discriminant `VarId`:
    `let cmp_i = (discr == tag_i); ite cmp_i branch_i rest`.
    Returns `some (discrVar, [(cmpVar_i, tag_i, branch_i), ...], defaultBranch)`. -/
partial def collectSwitchChain (expectedDiscr : Option VarId) (code : LNIRCode) :
    Option (VarId × List (VarId × UInt64 × LNIRCode) × LNIRCode) :=
  match code with
    | .letBind cmpVar _ (.scalar (.binOp .eq (.var discrVar) (.constU64 tagVal)))
        (.ite condVar thenBranch elseBranch) =>
      if cmpVar == condVar && (expectedDiscr.isNone || expectedDiscr == some discrVar) then
        match collectSwitchChain (some discrVar) elseBranch with
        | some (_, moreCases, defBranch) => some (discrVar, (cmpVar, tagVal, thenBranch) :: moreCases, defBranch)
        | none => some (discrVar, [(cmpVar, tagVal, thenBranch)], elseBranch)
      else none
    | _ => none

/-- Recursively lower an `LNIRCode` block into LLVM 18 instructions.
    When `loopAccTarget` is `some (accVar, latchLbl)`, `.ret v` inside a `seqFor` step body
    copies `v` into `accVar` and branches to `latchLbl` instead of returning from the function. -/
partial def emitCode (code : LNIRCode) (retTy : LNIRType)
    (loopAccTarget : Option (VarId × String) := none) : EmitM Unit := do
  let opt := (← get).optimized
  match code with
  | .letBind dst ty val k =>
    let killVarFacts (v : VarId) : EmitM Unit :=
      modify fun s => { s with retainedFacts := s.retainedFacts.filter fun
        | .idxLt i n => i != v && n != v
        | .noOverflowAdd a b _ _ | .noOverflowSub a b _ _ | .noOverflowMul a b _ _ => a != v && b != v
        | .alignedPtr p _ => p != v
        | .disjointSlices a b la lb => a != v && b != v && la != v && lb != v
        | .exclusiveObj o => o != v }
    match collectSwitchChain none code with
    | some (discrVar, rawCases, defaultBranch) =>
      let dedupCases := rawCases.foldl (fun acc item@(_, tagVal, _) =>
        if acc.any (fun (_, t, _) => t == tagVal) then acc else acc ++ [item]) []
      if dedupCases.length >= 2 then
        let discrVal ← loadVarAsI64 discrVar
        let defLbl ← freshLabel "sw_default"
        let mut labeledCases : List (String × UInt64 × LNIRCode) := []
        for (_, tagVal, brCode) in dedupCases do
          labeledCases := labeledCases ++ [(← freshLabel ("sw_case_" ++ toString tagVal), tagVal, brCode)]
        emitItem (.switchHeader "i64" (ev discrVal) defLbl)
        for (caseLbl, tagVal, _) in labeledCases do emitItem (.switchArm "i64" tagVal.toNat caseLbl)
        emitItem .switchClose
        for (caseLbl, _, brCode) in labeledCases do
          let savedPtrs := (← get).ptrBindings
          let savedFacts := (← get).retainedFacts
          let savedC64 := (← get).constU64Bindings
          let savedCTup := (← get).constTupleBindings
          emitLabel caseLbl; emitCode brCode retTy loopAccTarget
          modify fun s => { s with ptrBindings := savedPtrs, retainedFacts := savedFacts, constU64Bindings := savedC64, constTupleBindings := savedCTup }
        let savedPtrs := (← get).ptrBindings
        let savedFacts := (← get).retainedFacts
        let savedC64 := (← get).constU64Bindings
        let savedCTup := (← get).constTupleBindings
        emitLabel defLbl; emitCode defaultBranch retTy loopAccTarget
        modify fun s => { s with ptrBindings := savedPtrs, retainedFacts := savedFacts, constU64Bindings := savedC64, constTupleBindings := savedCTup }
      else emitLetExpr dst ty val; killVarFacts dst; emitCode k retTy loopAccTarget
    | none =>
      let st ← get
      let isArm := st.optimized && st.target.isAArch64 && st.isa.sha3
      match isArm, ty, val, k with
      | true, .i64, .scalar (.binOp .bitXor (.var a) (.var b)),
          .letBind dst2 .i64 (.scalar (.binOp .bitXor (.var c) (.var d))) k2 =>
        if c == dst || d == dst then
          let thirdVar := if c == dst then d else c
          let aVal ← loadVarAsI64 a
          let bVal ← loadVarAsI64 b
          let x1 ← freshTmp "xor_pair"
          emitItem (.binTy (regName x1) "xor" "i64" (ev aVal) (ev bVal))
          storeI64ToVar dst x1
          killVarFacts dst
          let cVal ← loadVarAsI64 thirdVar
          let va ← freshTmp "eor3_va"; let vb ← freshTmp "eor3_vb"; let vc ← freshTmp "eor3_vc"
          let vp ← freshTmp "eor3_vp"; let res ← freshTmp "eor3_res"
          emitItems [
            .insertElemTy (regName va) "<2 x i64>" .zero "i64" (ev aVal) "i64" (.nat 0),
            .insertElemTy (regName vb) "<2 x i64>" .zero "i64" (ev bVal) "i64" (.nat 0),
            .insertElemTy (regName vc) "<2 x i64>" .zero "i64" (ev cVal) "i64" (.nat 0),
            .callEx (some (regName vp)) false "" "<2 x i64>" "llvm.aarch64.crypto.eor3u.v2i64"
              [⟨"<2 x i64>", "", ev va⟩, ⟨"<2 x i64>", "", ev vb⟩, ⟨"<2 x i64>", "", ev vc⟩],
            .extractElemTy (regName res) "<2 x i64>" (ev vp) "i64" (.nat 0)
          ]
          storeI64ToVar dst2 res
          killVarFacts dst2
          emitCode k2 retTy loopAccTarget
        else
          emitLetExpr dst ty val; killVarFacts dst; emitCode k retTy loopAccTarget
      | _, _, _, _ =>
        emitLetExpr dst ty val; killVarFacts dst; emitCode k retTy loopAccTarget
  | .rawStore ptrVar idxVar valVar elemTy k =>
    let rawPtr ← loadVarAsPtr ptrVar
    let idxVal ← loadVarAsI64 idxVar
    let valI64 ← loadVarAsI64 valVar
    emitTypedArrayStore "rst" rawPtr idxVal valI64 elemTy
    emitCode k retTy loopAccTarget
  | .incRef objVar count k =>
    emitRefCountOp true objVar count
    emitCode k retTy loopAccTarget
  | .decRef objVar count k =>
    emitRefCountOp false objVar count
    emitCode k retTy loopAccTarget
  | .ite condVar thenBranch elseBranch =>
    let condTy ← getVarSlotType condVar
    let cBool ← freshTmp "ite_cond"
    let thenLbl ← freshLabel "ite_then"
    let elseLbl ← freshLabel "ite_else"
    if slotLLVMType condTy == "i256" then
      let cVal ← loadVarAsI256 condVar
      emitItem (.icmpTy (regName cBool) .ne "i256" (ev cVal) (.nat 0))
    else
      let cVal ← loadVarAsI64 condVar
      emitItem (.icmpTy (regName cBool) .ne "i64" (ev cVal) (.nat 0))
    emitItem (.condBrEx (ev cBool) thenLbl elseLbl)
    let savedPtrs := (← get).ptrBindings
    let savedFacts := (← get).retainedFacts
    let savedC64 := (← get).constU64Bindings
    let savedCTup := (← get).constTupleBindings
    emitLabel thenLbl
    emitCode thenBranch retTy loopAccTarget
    modify fun s => { s with ptrBindings := savedPtrs, retainedFacts := savedFacts, constU64Bindings := savedC64, constTupleBindings := savedCTup }
    emitLabel elseLbl
    emitCode elseBranch retTy loopAccTarget
    modify fun s => { s with ptrBindings := savedPtrs, retainedFacts := savedFacts, constU64Bindings := savedC64, constTupleBindings := savedCTup }
  | .seqFor idxVar loVar hiVar accVar accInit _ stepBody k =>
    let loVal ← loadVarAsI64 loVar
    let hiVal ← loadVarAsI64 hiVar
    copyVarSlot accVar accInit
    let preHdrLbl ← freshLabel "loop_prehdr"
    let hdrLbl ← freshLabel "loop_hdr"
    let bodyLbl ← freshLabel "loop_body"
    let latchLbl ← freshLabel "loop_latch"
    let exitLbl ← freshLabel "loop_exit"
    let curIdx ← freshTmp "loop_idx"
    let idxNext ← freshTmp "loop_next"
    let cmp ← freshTmp "loop_cmp"
    emitItems [
      .term (.br preHdrLbl),
      .label preHdrLbl,
      .term (.br hdrLbl),
      .label hdrLbl,
      .phiTy (regName curIdx) "i64" [(ev loVal, preHdrLbl), (ev idxNext, latchLbl)]
    ]
    storeI64ToVar idxVar curIdx
    emitItems [
      .icmpTy (regName cmp) .ult "i64" (ev curIdx) (ev hiVal),
      .condBrEx (ev cmp) bodyLbl exitLbl
    ]
    let savedPtrs := (← get).ptrBindings
    let savedFacts := (← get).retainedFacts
    let savedC64 := (← get).constU64Bindings
    let savedCTup := (← get).constTupleBindings
    modify fun s => { s with
      retainedFacts := []
      constU64Bindings := s.constU64Bindings.filter (fun p => p.1 != accVar && p.1 != idxVar)
      constTupleBindings := s.constTupleBindings.filter (fun p => p.1 != accVar && p.1 != idxVar)
    }
    emitLabel bodyLbl
    emitCode stepBody retTy (some (accVar, latchLbl))
    modify fun s => {
      s with
      ptrBindings := savedPtrs.filter (·.1 != accVar)
      constU64Bindings := savedC64.filter (fun p => p.1 != accVar && p.1 != idxVar)
      constTupleBindings := savedCTup.filter (fun p => p.1 != accVar && p.1 != idxVar)
      retainedFacts := savedFacts.filter fun
        | .idxLt i n => i != accVar && i != idxVar && n != accVar && n != idxVar
        | .noOverflowAdd a b _ _ | .noOverflowSub a b _ _ | .noOverflowMul a b _ _ =>
          a != accVar && a != idxVar && b != accVar && b != idxVar
        | .alignedPtr p _ => p != accVar && p != idxVar
        | .disjointSlices a b la lb =>
          a != accVar && a != idxVar && b != accVar && b != idxVar &&
          la != accVar && la != idxVar && lb != accVar && lb != idxVar
        | .exclusiveObj o => o != accVar && o != idxVar }
    let addOp := if opt then "add nuw" else "add"
    let isVecLoop := loopBodyHasArrayMem stepBody
    let loopMd : Nat := if !opt then 3 else if isVecLoop then 0 else 6
    emitItems [
      .label latchLbl,
      .binTy (regName idxNext) addOp "i64" (ev curIdx) (.nat 1),
      .brLoop hdrLbl loopMd,
      .label exitLbl
    ]
    emitCode k retTy loopAccTarget
  | .parFor outVar lenVar inputs elemTy kernel k =>
    emitParForLoop outVar lenVar inputs elemTy kernel
    modify fun s => { s with retainedFacts := s.retainedFacts.filter fun
      | .idxLt i n => i != outVar && n != outVar
      | .noOverflowAdd a b _ _ | .noOverflowSub a b _ _ | .noOverflowMul a b _ _ =>
        a != outVar && b != outVar
      | .alignedPtr p _ => p != outVar
      | .disjointSlices a b la lb =>
        a != outVar && b != outVar && la != outVar && lb != outVar
      | .exclusiveObj _ => false }
    emitCode k retTy loopAccTarget
  | .ret v =>
    match loopAccTarget with
    | some (accVar, latchLbl) =>
      copyVarSlot accVar v
      emitItem (.term (.br latchLbl))
    | none =>
      let target := (← get).target
      let llvmRet := sigLLVMType target retTy
      if llvmRet == "void" then emitItem (.retEx none)
      else if llvmRet == "ptr" then emitItem (.retEx (some ("ptr", ev (← loadVarAsPtr v))))
      else if llvmRet == "i256" then emitItem (.retEx (some ("i256", ev (← loadVarAsI256 v))))
      else if llvmRet == "i64" then
        let raw64 ← loadVarAsI64 v
        if retTy == .i1 then
          let b64 ← freshTmp "ret_bmask"
          emitItems [.binTy (regName b64) "and" "i64" (ev raw64) (.nat 1), .retEx (some ("i64", ev b64))]
        else emitItem (.retEx (some ("i64", ev raw64)))
      else if llvmRet == "double" then
        let raw64 ← loadVarAsI64 v
        let dbl ← freshTmp "ret_dbl"
        emitItems [.castTy (regName dbl) "bitcast" "i64" (ev raw64) "double", .retEx (some ("double", ev dbl))]
      else if llvmRet == "i8" || llvmRet == "i16" || llvmRet == "i32" then
        let raw64 ← loadVarAsI64 v
        let src64 ← if retTy == .i1 then do
          let b64 ← freshTmp "ret_bmask"
          emitItem (.binTy (regName b64) "and" "i64" (ev raw64) (.nat 1))
          pure b64
        else pure raw64
        let tr ← freshTmp "ret_tr"
        emitItems [.castTy (regName tr) "trunc" "i64" (ev src64) llvmRet, .retEx (some (llvmRet, ev tr))]
      else
        let tup ← freshTmp "ret_tup"
        emitItems [.loadTy (regName tup) llvmRet (slotVal v) 8, .retEx (some (llvmRet, ev tup))]
  | .unreachable =>
    match loopAccTarget with
    | some (_, latchLbl) =>
      emitItem (.term (.br latchLbl))
    | none =>
      let llvmRet := sigLLVMType (← get).target retTy
      if llvmRet == "void" then emitItem (.retEx none)
      else if llvmRet == "ptr" then emitItem (.retEx (some ("ptr", .null)))
      else if llvmRet == "i256" then emitItem (.retEx (some ("i256", .nat 0)))
      else if llvmRet == "double" then emitItem (.retEx (some ("double", .float0)))
      else if llvmRet == "i8" || llvmRet == "i16" || llvmRet == "i32" || llvmRet == "i64" then
        emitItem (.retEx (some (llvmRet, .nat 0)))
      else emitItem (.retEx (some (llvmRet, .zero)))

/-- Lower a single `LNIRDecl` into a typed `LLVMAst.Emit.EmitDeclAst` (plus referenced `RuntimeTable` shims).
    H3.4 (Slice 41, C2): `closureBoxedSym` wrappers with `arity > 16` emit stock `libleanshared`'s
    single `lean_object**` (`ptr noundef %arg_arr`) parameter signature and load each argument from
    `%arg_arr[idx]` at function entry. -/
def emitDeclLLVMToAST (optimized : Bool) (d : LNIRDecl) (target : TargetArch := .x86_64)
    (localScalarSigs : List (String × List LNIRType × LNIRType) := [])
    (isaOverride? : Option IsaLevel := none)
    (closureBoxedDecls : List String := [])
    (declGlobalPrefix : String := "ln") : EmitDeclAst × List RuntimeShimAbi :=
  let fnSym := sanitizeSymbol d.name
  let retTypeStr := sigLLVMAttr target d.retTy ++ sigLLVMType target d.retTy
  let usesArgArray := closureWrapperUsesArgArray d
  let isWordParam (id : VarId) : Bool :=
    match d.params.find? (·.id == id) with
    | some p => p.ty == .i64 || (p.ty == .usize && !target.isILP32)
    | none => false
  let isRawPtrParam (id : VarId) : Bool :=
    match d.params.find? (·.id == id) with
    | some p => match p.ty with | .rawPtr _ => true | _ => false
    | none => false
  let initFacts := d.retainedFacts.filter fun
    | .idxLt i n => isWordParam i && isWordParam n
    | .noOverflowAdd a b _ _ | .noOverflowSub a b _ _ | .noOverflowMul a b _ _ =>
      isWordParam a && isWordParam b
    | .alignedPtr p _ => isRawPtrParam p || isWordParam p
    | .disjointSlices a b la lb =>
      isRawPtrParam a && isRawPtrParam b && isWordParam la && isWordParam lb
    | .exclusiveObj o =>
      match d.params.find? (·.id == o) with
      | some p => match p.ty with | .sarray _ | .objPtr => true | _ => false
      | none => false
  let fnParams : List FnParam :=
    if usesArgArray then
      [⟨"ptr", " noundef", "arg_arr"⟩]
    else
      d.params.map fun p =>
        let rawPTy := sigLLVMType target p.ty
        let pTy := if rawPTy == "void" then "ptr" else rawPTy
        let zAttr := sigLLVMAttr target p.ty
        let attrs :=
          if pTy == "ptr" then
            if optimized && !isCtorObjType p.ty then " noalias noundef" else " noundef"
          else if pTy == "i8" || pTy == "i16" || pTy == "i32" || pTy == "i64" || pTy == "i256" || pTy == "double" then
            " " ++ zAttr ++ "noundef"
          else if zAttr != "" then " " ++ zAttr.trimAscii.toString
          else ""
        ⟨pTy, attrs, "arg_v" ++ toString p.id⟩
  let fnAttr := if optimized then "#0" else "#1"
  let skipTuples := strLitOnlyTupleVars d
  let allVars := declSlotVars d
  let allocaItems : List EmitItem := allVars.foldl (fun acc (vid, ty) =>
    if skipTuples.contains vid then acc
    else
      let sTy := slotLLVMType ty
      let zeroVal : EmitVal := if sTy == "ptr" then .null else if sTy == "i64" || sTy == "i256" then .nat 0 else .zero
      acc ++ [.allocaTy ("slot_v" ++ toString vid) sTy 8, .storeTy sTy zeroVal (slotVal vid) 8]
  ) []
  let storeArgItems : List EmitItem :=
    if usesArgArray then
      (d.params.zipIdx).foldl (fun acc (p, idx) =>
        let gepR := "arg_gep_v" ++ toString p.id
        let argR := "arg_v" ++ toString p.id
        acc ++ [
          .gepTy gepR true "ptr" (.reg "arg_arr") "i64" (.nat idx),
          .loadTy argR "ptr" (.reg gepR) 8,
          .storeTy "ptr" (.reg argR) (slotVal p.id) 8
        ]) []
    else
      d.params.foldl (fun acc p =>
        let sigTy := sigLLVMType target p.ty
        let sTy := slotLLVMType p.ty
        let argR := "arg_v" ++ toString p.id
        let items : List EmitItem :=
          if sigTy == "void" then
            [.storeTy sTy (.nat 0) (slotVal p.id) 8]
          else if sigTy == "double" then
            let bcR := "arg_bc_v" ++ toString p.id
            [.castTy bcR "bitcast" "double" (.reg argR) "i64", .storeTy "i64" (.reg bcR) (slotVal p.id) 8]
          else if isNarrowSigType target p.ty then
            let extR := "arg_ext_v" ++ toString p.id
            if p.ty == .i1 then
              let bR := "arg_b_v" ++ toString p.id
              [.castTy extR "zext" sigTy (.reg argR) "i64",
               .binTy bR "and" "i64" (.reg extR) (.nat 1),
               .storeTy "i64" (.reg bR) (slotVal p.id) 8]
            else
              [.castTy extR "zext" sigTy (.reg argR) "i64",
               .storeTy "i64" (.reg extR) (slotVal p.id) 8]
          else if p.ty == .i1 && sTy == "i64" then
            let bR := "arg_b_v" ++ toString p.id
            [.binTy bR "and" "i64" (.reg argR) (.nat 1),
             .storeTy "i64" (.reg bR) (slotVal p.id) 8]
          else
            [.storeTy sTy (.reg argR) (slotVal p.id) 8]
        acc ++ items) []
  let evmScratchItems : List EmitItem :=
    if codeHasStorageOps d.body then
      [.allocaTy "evm_scratch_slot" "i256" 8, .allocaTy "evm_scratch_val" "i256" 8]
    else []
  let rcMode := selectDeclRcMode d
  let targetIsa := isaOverride?.getD target.isaLevel
  let declIsa := codegenRequires d targetIsa
  let (_, finalState) := (emitCode d.body d.retTy none).run {
    optimized, target, isa := declIsa, rcMode, localScalarSigs,
    closureBoxedDecls, strLitSkipTuples := skipTuples, declGlobalPrefix,
    retainedFacts := initFacts, varTypes := allVars
  }
  let hdrComment :=
    "LNIRDecl: " ++ d.name ++ " (assurance=" ++ toString d.assurance ++
      ", isGpuCand=" ++ toString d.isGpuCand ++ ", rcMode=" ++ toString (repr rcMode) ++
      ", isaMask=" ++ toString declIsa.hwcapMask ++ ")"
  let ast : EmitDeclAst := {
    items := [
      .comment false hdrComment,
      .fnHeader "dso_local" retTypeStr fnSym fnParams fnAttr,
      .label "entry"
    ] ++ allocaItems ++ evmScratchItems ++ storeArgItems ++ finalState.items ++ [.fnClose]
    globals := finalState.emittedGlobals
  }
  (ast, finalState.usedRuntimeShims)

/-- Emit an LLVM 18 function definition for a single `LNIRDecl` via the typed `LLVMAst.Emit` AST
    along with any emitted private literal globals (C4) and referenced `RuntimeTable` shims (C5). -/
def emitDeclLLVMWithMeta (optimized : Bool) (d : LNIRDecl) (target : TargetArch := .x86_64)
    (localScalarSigs : List (String × List LNIRType × LNIRType) := [])
    (isaOverride? : Option IsaLevel := none)
    (closureBoxedDecls : List String := [])
    (declGlobalPrefix : String := "ln") : String × List String × List RuntimeShimAbi :=
  let (ast, shims) := emitDeclLLVMToAST optimized d target localScalarSigs isaOverride? closureBoxedDecls declGlobalPrefix
  let (fnStr, globals) := ppDeclAstWithGlobals ast
  (fnStr, globals, shims)

/-- Unverified legacy `EmitDeclAst` fallback emitter for a single `LNIRDecl` (used for multi-decl
    module assembly and constructs outside `LLVMLower`, such as RC/heap/call/GPU/SIMD codegen). -/
def emitDeclLLVMLegacyAst (optimized : Bool) (d : LNIRDecl) (target : TargetArch := .x86_64)
    (localScalarSigs : List (String × List LNIRType × LNIRType) := []) (isaOverride? : Option IsaLevel := none) : String :=
  ppDeclAst (emitDeclLLVMToAST optimized d target localScalarSigs isaOverride?).1

/-- Emit an LLVM 18 function definition for a single `LNIRDecl` inside a multi-decl module
    (delegates to `emitDeclLLVMLegacyAst`; for single-decl verified-first module emission,
    use `LeanNative.Backend.emitDeclLLVM`). -/
def emitDeclLLVM (optimized : Bool) (d : LNIRDecl) (target : TargetArch := .x86_64)
    (localScalarSigs : List (String × List LNIRType × LNIRType) := []) (isaOverride? : Option IsaLevel := none) : String :=
  emitDeclLLVMLegacyAst optimized d target localScalarSigs isaOverride?

/-- Slice 32: `extern_weak` declaration of Lean's `lean_dec_ref_cold`, resolved to `libleanshared`
    in hosted builds and `null` (fail-closed `@abort`) in standalone builds. -/
def decRefColdDecl : String :=
  "declare extern_weak void @lean_dec_ref_cold(ptr)"

/-- Slice 40A (Batch 2C): `extern_weak` declaration of Lean's `lean_inc_ref_huge_n`, resolved to
    `libleanshared` in hosted 64-bit builds and `null` (fail-closed `@abort`) in standalone builds;
    never emitted on freestanding or ILP32 targets. -/
def incRefHugeNDecl : String :=
  "declare extern_weak void @lean_inc_ref_huge_n(ptr, i64)"

/-- Slice 40A (Batch 2C): LLVM IR lines of `@lean_native_inc(ptr %obj, i64 %count)`.
    On hosted 64-bit targets (`isILP32 = false`), implements pinned `v4.35.0` `lean.h:694-712`
    `lean_inc_ref_n`:
    * `%count == 0`, `null`, or tagged immediate → immediate return.
    * `%count > 65536` (`LEAN_RC_INC_MAX = 0x10000`) → `@lean_inc_ref_huge_n` if linked, else `@abort()`.
    * `m_rc > 0` (ST) → wrapping `add i32 %rc, %c32` (matches `lean.h:702` ST→sticky saturation).
    * `m_rc <= 0`: unsigned `icmp ugt i32 %rc, -1879048192` (`LEAN_RC_STICKY = 0x90000000`) selects
      unstuck MT objects (`atomicrmw sub ptr %obj, i32 %c32 monotonic`, matching `lean.h:706`) while
      leaving persistent (`m_rc == 0`) and sticky (`INT_MIN..LEAN_RC_STICKY`) objects untouched.
    On ILP32 targets, stays on the original ST-only path. -/
def incFnLines (attr : String) (isILP32 : Bool := false) : List String :=
  if isILP32 then [
    ppEmitItem (.fnHeader "weak_odr dso_local" "void" "lean_native_inc" [⟨"ptr", "", "obj"⟩, ⟨"i64", "", "count"⟩] attr),
    "entry:\n  %is_null = icmp eq ptr %obj, null\n  br i1 %is_null, label %done, label %check",
    "check:\n  %p_int = ptrtoint ptr %obj to i64\n  %tag = and i64 %p_int, 1\n  %is_scalar = icmp ne i64 %tag, 0\n  br i1 %is_scalar, label %done, label %upd",
    "upd:\n  %rc = load i32, ptr %obj, align 4\n  %is_pos = icmp sgt i32 %rc, 0\n  br i1 %is_pos, label %do_inc, label %done",
    "do_inc:\n  %c32 = trunc i64 %count to i32\n  %rc_prev = atomicrmw add ptr %obj, i32 %c32 monotonic, align 4\n  br label %done",
    "done:\n  ret void\n}"
  ] else [
    ppEmitItem (.fnHeader "weak_odr dso_local" "void" "lean_native_inc" [⟨"ptr", "", "obj"⟩, ⟨"i64", "", "count"⟩] attr),
    "entry:",
    "  %c_zero = icmp eq i64 %count, 0",
    "  br i1 %c_zero, label %done, label %chk_null",
    "chk_null:",
    "  %is_null = icmp eq ptr %obj, null",
    "  br i1 %is_null, label %done, label %check",
    "check:",
    "  %p_int = ptrtoint ptr %obj to i64",
    "  %tag = and i64 %p_int, 1",
    "  %is_scalar = icmp ne i64 %tag, 0",
    "  br i1 %is_scalar, label %done, label %chk_huge",
    "chk_huge:",
    "  %is_huge = icmp ugt i64 %count, 65536",
    "  br i1 %is_huge, label %huge, label %upd",
    "huge:",
    "  %has_huge = icmp ne ptr @lean_inc_ref_huge_n, null",
    "  br i1 %has_huge, label %call_huge, label %fail_huge",
    "call_huge:",
    "  tail call void @lean_inc_ref_huge_n(ptr %obj, i64 %count)",
    "  ret void",
    "fail_huge:",
    "  call void @abort()",
    "  unreachable",
    "upd:",
    "  %rc = load i32, ptr %obj, align 4",
    "  %c32 = trunc i64 %count to i32",
    "  %is_pos = icmp sgt i32 %rc, 0",
    "  br i1 %is_pos, label %do_inc, label %chk_mt",
    "do_inc:",
    "  %rc_st = add i32 %rc, %c32",
    "  store i32 %rc_st, ptr %obj, align 4",
    "  br label %done",
    "chk_mt:",
    "  %is_unstuck_mt = icmp ugt i32 %rc, -1879048192",
    "  br i1 %is_unstuck_mt, label %do_mt_inc, label %done",
    "do_mt_inc:",
    "  %rc_prev = atomicrmw sub ptr %obj, i32 %c32 monotonic, align 4",
    "  br label %done",
    "done:",
    "  ret void",
    "}"
  ]

/-- Slice 40A (Batch 2C): LLVM IR lines of `@lean_native_dec(ptr %obj, i64 %count)`.
    On hosted 64-bit targets (`isILP32 = false`), adds pre-loop `%count == 0` guard and full
    pinned `v4.35.0` `lean.h` MT (`m_rc < 0`) support:
    * Persistent (`m_rc == 0`) and sticky (`(uint32_t)m_rc <= LEAN_RC_STICKY_DROP = 0xA0000000`,
      i.e., `icmp ule i32 %mr, -1610612736`) return immediately with zero atomic operations.
    * Unstuck MT loops `%count` times performing `atomicrmw add ptr %obj, i32 1 acq_rel, align 4`;
      when old `m_rc == -1` (the `-1 → 0` final release transition), restores `store i32 1, ptr %obj, align 4`
      and delegates to `@lean_dec_ref_cold(ptr %obj)` (fail-closed `@abort()` if unlinked).
    On ILP32 targets, stays on the original ST-only path. -/
def decFnLines (attr : String) (isILP32 : Bool := false) : List String :=
  if isILP32 then [
    ppEmitItem (.fnHeader "weak_odr dso_local" "void" "lean_native_dec" [⟨"ptr", "", "obj"⟩, ⟨"i64", "", "count"⟩] attr),
    "entry:\n  %is_null = icmp eq ptr %obj, null\n  br i1 %is_null, label %done, label %check",
    "check:\n  %p_int = ptrtoint ptr %obj to i64\n  %tag = and i64 %p_int, 1\n  %is_scalar = icmp ne i64 %tag, 0\n  br i1 %is_scalar, label %done, label %upd",
    "upd:\n  %rc = load i32, ptr %obj, align 4\n  %is_pos = icmp sgt i32 %rc, 0\n  br i1 %is_pos, label %do_dec, label %done",
    "do_dec:\n  %c32 = trunc i64 %count to i32\n  %rc_prev = atomicrmw sub ptr %obj, i32 %c32 acq_rel, align 4\n  br label %done",
    "done:\n  ret void\n}"
  ] else [
    ppEmitItem (.fnHeader "weak_odr dso_local" "void" "lean_native_dec" [⟨"ptr", "", "obj"⟩, ⟨"i64", "", "count"⟩] attr),
    "entry:",
    "  %c_zero = icmp eq i64 %count, 0",
    "  br i1 %c_zero, label %done, label %chk_null",
    "chk_null:",
    "  %is_null = icmp eq ptr %obj, null",
    "  br i1 %is_null, label %done, label %check",
    "check:",
    "  %p_int = ptrtoint ptr %obj to i64",
    "  %tag = and i64 %p_int, 1",
    "  %is_scalar = icmp ne i64 %tag, 0",
    "  br i1 %is_scalar, label %done, label %upd",
    "upd:",
    "  %rc = load i32, ptr %obj, align 4",
    "  %is_pos = icmp sgt i32 %rc, 0",
    "  br i1 %is_pos, label %do_dec, label %mt_loop",
    "do_dec:",
    "  %c32 = trunc i64 %count to i32",
    "  %rc_prev = atomicrmw sub ptr %obj, i32 %c32 acq_rel, align 4",
    "  br label %done",
    "mt_loop:",
    "  %mi = phi i64 [ 0, %upd ], [ %mi1, %mt_next ]",
    "  %mr = load atomic i32, ptr %obj monotonic, align 4",
    "  %never_free = icmp ule i32 %mr, -1610612736",
    "  br i1 %never_free, label %done, label %mt_step",
    "mt_step:",
    "  %mold = atomicrmw add ptr %obj, i32 1 acq_rel, align 4",
    "  %was_last = icmp eq i32 %mold, -1",
    "  br i1 %was_last, label %mt_free, label %mt_next",
    "mt_free:",
    "  store i32 1, ptr %obj, align 4",
    "  %has_cold = icmp ne ptr @lean_dec_ref_cold, null",
    "  br i1 %has_cold, label %call_cold, label %mt_abort",
    "call_cold:",
    "  call void @lean_dec_ref_cold(ptr %obj)",
    "  br label %done",
    "mt_abort:",
    "  call void @abort()",
    "  unreachable",
    "mt_next:",
    "  %mi1 = add nuw i64 %mi, 1",
    "  %mmore = icmp ult i64 %mi1, %count",
    "  br i1 %mmore, label %mt_loop, label %done",
    "done:",
    "  ret void",
    "}"
  ]

/-- Slice 32 & Slice 40A (Batch 2C): LLVM IR lines of `@lean_native_dec_obj(ptr %o, i64 %c)`.
    When ST `rc == c` reaches 0, dispatches on byte 7 (`m_tag`):
    * `m_tag ≤ 243` (`LeanMaxCtorTag` in `lean.h`): decrement object fields and call `@lean_native_free_obj`.
    * `m_tag > 243` (non-ctor runtime objects: `LeanPromise 244`, `Closure 245`, `Array 246`,
      `StructArray 247`, `ScalarArray`/`ByteArray 248`, `String 249`, `LeanMPZ 250`, …):
      restore `m_rc = 1` (`store i32 1, ptr %o, align 4`, satisfying `lean_dec_ref_cold`'s
      precondition even when `c > 1`) and delegate to `@lean_dec_ref_cold(ptr %o)` (fail-closed
      `@abort` when no Lean runtime is linked).
    On hosted 64-bit targets (`isILP32 = false`), additionally guards `%c == 0` up front and handles
    MT (`m_rc < 0`) objects via `LEAN_RC_STICKY_DROP` (`-1610612736`), `atomicrmw add ptr %o, i32 1 acq_rel`,
    and `%non_ctor` (`store i32 1` + `@lean_dec_ref_cold`) on the `-1 → 0` transition.
    On ILP32 targets (`isILP32 = true`), stays on the ST-only path. -/
def decObjFnLines (attr : String) (isILP32 : Bool := false) : List String :=
  if isILP32 then [
    ppEmitItem (.fnHeader "weak_odr dso_local" "void" "lean_native_dec_obj" [⟨"ptr", "", "o"⟩, ⟨"i64", "", "c"⟩] attr),
    "entry:",
    "  %nul = icmp eq ptr %o, null",
    "  br i1 %nul, label %done, label %chk",
    "chk:",
    "  %pi = ptrtoint ptr %o to i64",
    "  %tb = and i64 %pi, 1",
    "  %imm = icmp ne i64 %tb, 0",
    "  br i1 %imm, label %done, label %rc",
    "rc:",
    "  %r = load i32, ptr %o, align 4",
    "  %pos = icmp sgt i32 %r, 0",
    "  br i1 %pos, label %sub, label %done",
    "sub:",
    "  %cbig = icmp ugt i64 %c, 4294967295",
    "  br i1 %cbig, label %over, label %cmp",
    "cmp:",
    "  %c32 = trunc i64 %c to i32",
    "  %live = icmp ugt i32 %r, %c32",
    "  br i1 %live, label %keep, label %last",
    "keep:",
    "  %nr = sub i32 %r, %c32",
    "  store i32 %nr, ptr %o, align 4",
    "  br label %done",
    "last:",
    "  %eq = icmp eq i32 %r, %c32",
    "  br i1 %eq, label %rel, label %over",
    "over:",
    "  call void @abort()",
    "  unreachable",
    "rel:",
    "  %tga = getelementptr inbounds i8, ptr %o, i64 7",
    "  %t8 = load i8, ptr %tga, align 1",
    "  %is_ctor = icmp ule i8 %t8, 243",
    "  br i1 %is_ctor, label %ctor_rel, label %non_ctor",
    "non_ctor:",
    "  store i32 1, ptr %o, align 4",
    "  %has_cold = icmp ne ptr @lean_dec_ref_cold, null",
    "  br i1 %has_cold, label %call_cold, label %over",
    "call_cold:",
    "  call void @lean_dec_ref_cold(ptr %o)",
    "  br label %done",
    "ctor_rel:",
    "  %ota = getelementptr inbounds i8, ptr %o, i64 6",
    "  %n8 = load i8, ptr %ota, align 1",
    "  %n = zext i8 %n8 to i64",
    "  br label %loop",
    "loop:",
    "  %i = phi i64 [ 0, %ctor_rel ], [ %i1, %body ]",
    "  %more = icmp ult i64 %i, %n",
    "  br i1 %more, label %body, label %free",
    "body:",
    "  %w = shl i64 %i, 3",
    "  %off = add i64 %w, 8",
    "  %fa = getelementptr inbounds i8, ptr %o, i64 %off",
    "  %f = load ptr, ptr %fa, align 8",
    "  call void @lean_native_dec_obj(ptr %f, i64 1)",
    "  %i1 = add i64 %i, 1",
    "  br label %loop",
    "free:",
    "  call void @lean_native_free_obj(ptr %o)",
    "  br label %done",
    "done:",
    "  ret void",
    "}"
  ] else [
    ppEmitItem (.fnHeader "weak_odr dso_local" "void" "lean_native_dec_obj" [⟨"ptr", "", "o"⟩, ⟨"i64", "", "c"⟩] attr),
    "entry:",
    "  %c0 = icmp eq i64 %c, 0",
    "  br i1 %c0, label %done, label %chk_null",
    "chk_null:",
    "  %nul = icmp eq ptr %o, null",
    "  br i1 %nul, label %done, label %chk",
    "chk:",
    "  %pi = ptrtoint ptr %o to i64",
    "  %tb = and i64 %pi, 1",
    "  %imm = icmp ne i64 %tb, 0",
    "  br i1 %imm, label %done, label %rc",
    "rc:",
    "  %r = load i32, ptr %o, align 4",
    "  %pos = icmp sgt i32 %r, 0",
    "  br i1 %pos, label %sub, label %mt_loop",
    "mt_loop:",
    "  %mi = phi i64 [ 0, %rc ], [ %mi1, %mt_next ]",
    "  %mr = load atomic i32, ptr %o monotonic, align 4",
    "  %never_free = icmp ule i32 %mr, -1610612736",
    "  br i1 %never_free, label %done, label %mt_step",
    "mt_step:",
    "  %mold = atomicrmw add ptr %o, i32 1 acq_rel, align 4",
    "  %was_last = icmp eq i32 %mold, -1",
    "  br i1 %was_last, label %non_ctor, label %mt_next",
    "mt_next:",
    "  %mi1 = add nuw i64 %mi, 1",
    "  %mmore = icmp ult i64 %mi1, %c",
    "  br i1 %mmore, label %mt_loop, label %done",
    "sub:",
    "  %cbig = icmp ugt i64 %c, 4294967295",
    "  br i1 %cbig, label %over, label %cmp",
    "cmp:",
    "  %c32 = trunc i64 %c to i32",
    "  %live = icmp ugt i32 %r, %c32",
    "  br i1 %live, label %keep, label %last",
    "keep:",
    "  %nr = sub i32 %r, %c32",
    "  store i32 %nr, ptr %o, align 4",
    "  br label %done",
    "last:",
    "  %eq = icmp eq i32 %r, %c32",
    "  br i1 %eq, label %rel, label %over",
    "over:",
    "  call void @abort()",
    "  unreachable",
    "rel:",
    "  %tga = getelementptr inbounds i8, ptr %o, i64 7",
    "  %t8 = load i8, ptr %tga, align 1",
    "  %is_ctor = icmp ule i8 %t8, 243",
    "  br i1 %is_ctor, label %ctor_rel, label %non_ctor",
    "non_ctor:",
    "  store i32 1, ptr %o, align 4",
    "  %has_cold = icmp ne ptr @lean_dec_ref_cold, null",
    "  br i1 %has_cold, label %call_cold, label %over",
    "call_cold:",
    "  call void @lean_dec_ref_cold(ptr %o)",
    "  br label %done",
    "ctor_rel:",
    "  %ota = getelementptr inbounds i8, ptr %o, i64 6",
    "  %n8 = load i8, ptr %ota, align 1",
    "  %n = zext i8 %n8 to i64",
    "  br label %loop",
    "loop:",
    "  %i = phi i64 [ 0, %ctor_rel ], [ %i1, %body ]",
    "  %more = icmp ult i64 %i, %n",
    "  br i1 %more, label %body, label %free",
    "body:",
    "  %w = shl i64 %i, 3",
    "  %off = add i64 %w, 8",
    "  %fa = getelementptr inbounds i8, ptr %o, i64 %off",
    "  %f = load ptr, ptr %fa, align 8",
    "  call void @lean_native_dec_obj(ptr %f, i64 1)",
    "  %i1 = add i64 %i, 1",
    "  br label %loop",
    "free:",
    "  call void @lean_native_free_obj(ptr %o)",
    "  br label %done",
    "done:",
    "  ret void",
    "}"
  ]

/-- H3.2 Batch 2B (Slice 38, C6): LLVM IR lines of `@lean_native_ctor_tag(ptr %o)` with a NULL
    guard (`icmp eq ptr %o, null → ret i64 0`, matching `Eval.lean:446`) before inspecting the
    tagged-immediate low bit or reading `m_tag` at byte offset `7`. -/
def ctorTagFnLines (attr : String) : List String := [
  ppEmitItem (.fnHeader "weak_odr dso_local" "i64" "lean_native_ctor_tag" [⟨"ptr", "", "o"⟩] attr),
  "entry:",
  "  %is_null = icmp eq ptr %o, null",
  "  br i1 %is_null, label %null_ret, label %nonnull",
  "null_ret:",
  "  ret i64 0",
  "nonnull:",
  "  %pi = ptrtoint ptr %o to i64",
  "  %tb = and i64 %pi, 1",
  "  %imm = icmp ne i64 %tb, 0",
  "  br i1 %imm, label %box, label %heap",
  "box:",
  "  %u = lshr i64 %pi, 1",
  "  ret i64 %u",
  "heap:",
  "  %a = getelementptr inbounds i8, ptr %o, i64 7",
  "  %t8 = load i8, ptr %a, align 1",
  "  %t = zext i8 %t8 to i64",
  "  ret i64 %t",
  "}"
]

/-- Slice 36 (Batch 2A): `extern_weak` declarations for hosted 64-bit allocator unification.
    Resolved to `lean_native_rt.o` / `libleanshared.so` in hosted builds and `null` in standalone
    builds; never emitted on freestanding or ILP32 targets. Load-time mode binding: a standalone
    module must not share objects across a later `dlopen` of `libleanshared`. -/
def hostedAllocExternDecls : List String := [
  "declare extern_weak ptr @lean_native_rt_alloc_ctor(i32, i32, i32)",
  "declare extern_weak ptr @lean_alloc_object(i64)",
  "declare extern_weak void @lean_free_object(ptr)"
]

/-- Target-aware hosted allocator `extern_weak` declarations: LP64D `riscv64` carries `signext`
    on the three 32-bit `unsigned` parameters of `@lean_native_rt_alloc_ctor`. -/
def hostedAllocExternDeclsFor (target : TargetArch) : List String :=
  if target == .riscv64 then [
    "declare extern_weak ptr @lean_native_rt_alloc_ctor(i32 signext, i32 signext, i32 signext)",
    "declare extern_weak ptr @lean_alloc_object(i64)",
    "declare extern_weak void @lean_free_object(ptr)"
  ] else hostedAllocExternDecls

/-- Slice 36 (Batch 2A): LLVM IR lines of `@lean_native_alloc_raw(i64 %sz)` (64-bit targets).
    Enforces strict allocate/free symmetry: dispatches to `@lean_alloc_object` iff BOTH
    `@lean_alloc_object` and `@lean_free_object` are non-null, to `@malloc` iff BOTH are null,
    and fails closed via `@abort()` if they disagree. -/
def allocRawFnLines (attr : String) : List String := [
  ppEmitItem (.fnHeader "weak_odr dso_local" "ptr" "lean_native_alloc_raw" [⟨"i64", "", "sz"⟩] attr),
  "entry:",
  "  %has_alloc = icmp ne ptr @lean_alloc_object, null",
  "  %has_free = icmp ne ptr @lean_free_object, null",
  "  %both = and i1 %has_alloc, %has_free",
  "  br i1 %both, label %hosted, label %chk_std",
  "hosted:",
  "  %ho = tail call ptr @lean_alloc_object(i64 %sz)",
  "  ret ptr %ho",
  "chk_std:",
  "  %either = or i1 %has_alloc, %has_free",
  "  br i1 %either, label %mismatch, label %standalone",
  "standalone:",
  "  %mo = tail call noalias ptr @malloc(i64 %sz)",
  "  ret ptr %mo",
  "mismatch:",
  "  call void @abort()",
  "  unreachable",
  "}"
]

/-- Slice 36 (Batch 2A): LLVM IR lines of `@lean_native_free_obj(ptr %o)`.
    On 64-bit targets, structurally mirrors `@lean_native_alloc_raw`: dispatches to
    `@lean_free_object` iff BOTH `@lean_alloc_object` and `@lean_free_object` are non-null,
    to `@free` iff BOTH are null, and fails closed via `@abort()` on mismatch.
    On ILP32 targets, stays on `@free(ptr %o)`. -/
def freeObjFnLines (attr : String) (isILP32 : Bool := false) : List String :=
  if isILP32 then [
    ppEmitItem (.fnHeader "weak_odr dso_local" "void" "lean_native_free_obj" [⟨"ptr", "", "o"⟩] attr),
    "entry:",
    "  call void @free(ptr %o)",
    "  ret void",
    "}"
  ] else [
    ppEmitItem (.fnHeader "weak_odr dso_local" "void" "lean_native_free_obj" [⟨"ptr", "", "o"⟩] attr),
    "entry:",
    "  %has_alloc = icmp ne ptr @lean_alloc_object, null",
    "  %has_free = icmp ne ptr @lean_free_object, null",
    "  %both = and i1 %has_alloc, %has_free",
    "  br i1 %both, label %hosted, label %chk_std",
    "hosted:",
    "  tail call void @lean_free_object(ptr %o)",
    "  ret void",
    "chk_std:",
    "  %either = or i1 %has_alloc, %has_free",
    "  br i1 %either, label %mismatch, label %standalone",
    "standalone:",
    "  tail call void @free(ptr %o)",
    "  ret void",
    "mismatch:",
    "  call void @abort()",
    "  unreachable",
    "}"
  ]

/-- Slice 36 (Batch 2A): LLVM IR lines of `@lean_alloc_ctor(i32 %tag, i32 %nobjs, i32 %ssz)`.
    On 64-bit targets:
    * Priority 1: if `@lean_native_rt_alloc_ctor != null`, asserts `@lean_free_object != null`
      (`@abort()` otherwise) and tail-calls `@lean_native_rt_alloc_ctor(%tag, %nobjs, %ssz)`.
    * Priority 2 & 3: computes `align8(sz) = (sz + 7) & ~7`, allocates via `@lean_native_alloc_raw`
      (which dispatches symmetrically to `@lean_alloc_object` or `@malloc`, aborting on mismatch),
      zeroes the trailing 8-byte word when `align8(sz) > sz` (matching `lean.h:532-557`), and stores
      `m_rc = 1`, `m_cs_sz = trunc(align8(sz)) to i16`, `m_other = nobjs`, `m_tag = tag`.
    On ILP32 targets, stays on `@malloc(i32)`. -/
def allocCtorFnLines (attr : String) (isILP32 : Bool := false) : List String :=
  if isILP32 then [
    ppEmitItem (.fnHeader "weak_odr dso_local" "ptr" "lean_alloc_ctor" [⟨"i32", "", "tag"⟩, ⟨"i32", "", "nobjs"⟩, ⟨"i32", "", "ssz"⟩] attr),
    "entry:",
    "  %n64 = zext i32 %nobjs to i64",
    "  %s64 = zext i32 %ssz to i64",
    "  %w64 = shl i64 %n64, 2",
    "  %b0 = add i64 %w64, %s64",
    "  %b64 = add i64 %b0, 8",
    "  %c_ovf = icmp ugt i64 %b64, 4294967295",
    "  br i1 %c_ovf, label %ctor_trap, label %ctor_ok",
    "ctor_trap:",
    "  call void @llvm.trap()",
    "  unreachable",
    "ctor_ok:",
    "  %b = trunc i64 %b64 to i32",
    "  %o = call noalias ptr @malloc(i32 %b)",
    "  store i32 1, ptr %o, align 4",
    "  %cs = getelementptr inbounds i8, ptr %o, i64 4",
    "  %b16 = trunc i64 %b64 to i16",
    "  store i16 %b16, ptr %cs, align 2",
    "  %ot = getelementptr inbounds i8, ptr %o, i64 6",
    "  %n8 = trunc i32 %nobjs to i8",
    "  store i8 %n8, ptr %ot, align 1",
    "  %tg = getelementptr inbounds i8, ptr %o, i64 7",
    "  %t8 = trunc i32 %tag to i8",
    "  store i8 %t8, ptr %tg, align 1",
    "  ret ptr %o",
    "}"
  ] else [
    ppEmitItem (.fnHeader "weak_odr dso_local" "ptr" "lean_alloc_ctor" [⟨"i32", "", "tag"⟩, ⟨"i32", "", "nobjs"⟩, ⟨"i32", "", "ssz"⟩] attr),
    "entry:",
    "  %has_rt = icmp ne ptr @lean_native_rt_alloc_ctor, null",
    "  br i1 %has_rt, label %chk_rt_free, label %fallback",
    "chk_rt_free:",
    "  %has_rt_free = icmp ne ptr @lean_free_object, null",
    "  br i1 %has_rt_free, label %rt_call, label %mismatch",
    "rt_call:",
    "  %rto = tail call ptr @lean_native_rt_alloc_ctor(i32 %tag, i32 %nobjs, i32 %ssz)",
    "  ret ptr %rto",
    "mismatch:",
    "  call void @abort()",
    "  unreachable",
    "fallback:",
    "  %n64 = zext i32 %nobjs to i64",
    "  %s64 = zext i32 %ssz to i64",
    "  %w64 = shl i64 %n64, 3",
    "  %b0 = add i64 %w64, %s64",
    "  %sz = add i64 %b0, 8",
    "  %sz7 = add i64 %sz, 7",
    "  %sz_al = and i64 %sz7, -8",
    "  %o = call ptr @lean_native_alloc_raw(i64 %sz_al)",
    "  %need_zero = icmp ugt i64 %sz_al, %sz",
    "  br i1 %need_zero, label %zero_tail, label %init_hdr",
    "zero_tail:",
    "  %tail_off = sub i64 %sz_al, 8",
    "  %tail_ptr = getelementptr inbounds i8, ptr %o, i64 %tail_off",
    "  store i64 0, ptr %tail_ptr, align 8",
    "  br label %init_hdr",
    "init_hdr:",
    "  store i32 1, ptr %o, align 4",
    "  %cs = getelementptr inbounds i8, ptr %o, i64 4",
    "  %b16 = trunc i64 %sz_al to i16",
    "  store i16 %b16, ptr %cs, align 2",
    "  %ot = getelementptr inbounds i8, ptr %o, i64 6",
    "  %n8 = trunc i32 %nobjs to i8",
    "  store i8 %n8, ptr %ot, align 1",
    "  %tg = getelementptr inbounds i8, ptr %o, i64 7",
    "  %t8 = trunc i32 %tag to i8",
    "  store i8 %t8, ptr %tg, align 1",
    "  ret ptr %o",
    "}"
  ]

/-- Target-aware `@lean_alloc_ctor` lines: LP64D `riscv64` carries `signext` on the three 32-bit
    `unsigned` parameters in both the `define` header and `@lean_native_rt_alloc_ctor` tail call. -/
def allocCtorFnLinesFor (attr : String) (target : TargetArch) : List String :=
  if target == .riscv64 then
    (allocCtorFnLines attr false).map fun line =>
      line.replace "(i32 %tag, i32 %nobjs, i32 %ssz)"
        "(i32 signext %tag, i32 signext %nobjs, i32 signext %ssz)"
  else allocCtorFnLines attr target.isILP32

/-- Emit self-contained `weak_odr` runtime and C ABI benchmark kernels in LLVM 18 opaque-pointer IR. -/
def emitRuntimeAndCAbiHelpers (optimized : Bool) (target : TargetArch := .x86_64) : String :=
  LLVMAst.Emit.emitRuntimeAndCAbiHelpersImpl
    decRefColdDecl incRefHugeNDecl hostedLiteralExternDecls hostedAllocExternDeclsFor
    (fun a b => incFnLines a b) (fun a b => decFnLines a b) (fun a b => decObjFnLines a b)
    ctorTagFnLines allocRawFnLines (fun a b => freeObjFnLines a b)
    allocCtorFnLinesFor optimized target

/-- Emit LLVM 18 loop vectorization & attribute metadata footer parameterized by `IsaLevel`.
    Uses 4-way loop interleaving (`!llvm.loop.interleave.count = 4`) and selects scalable SVE2
    vectorization (`!llvm.loop.vectorize.scalable.enable = true`) when `isa.sve2` holds, or
    fixed-width 128-bit NEON vectorization on `arm64Baseline`/`appleA15`/`appleA16_A17`.
    On `wasm32`, emits portable scalar WASM by default unless `wasmSimd128` is explicitly requested (`P0/P3`). -/
def emitMetadataFooter (target : TargetArch) (isaOverride? : Option IsaLevel := none)
    (wasmSimd128 : Bool := false) (freestanding : Bool := target.isFreestandingEmbedded) : String :=
  let isa := isaOverride?.getD target.isaLevel
  let cpuAttr :=
    if target.isWasm then
      if wasmSimd128 then "\"target-features\"=\"+simd128\"" else ""
    else if target == .thumbv6m || target == .thumbv7em || target == .thumbv8mMain then
      ""
    else if target == .riscv32imac then
      "\"target-features\"=\"+m,+a,+c\""
    else if target == .riscv64 then
      "\"target-features\"=\"+m,+a,+f,+d,+c\""
    else if target == .armv7a then
      -- The pinned toolchain clang's own positive `target-features` set for
      -- `--target=armv7-unknown-linux-gnueabihf -march=armv7-a -mfloat-abi=hard`
      -- on an empty TU, minus the TLS thread-pointer convention feature (renamed
      -- across LLVM majors; irrelevant to emitted kernels, which have no TLS).
      "\"target-features\"=\"+armv7-a,+d32,+dsp,+fp64,+neon,+vfp2,+vfp2sp,+vfp3,+vfp3d16,+vfp3d16sp,+vfp3sp\""
    else if target == .x86_64 || target == .hybridCpuGpu || target == .macosX86_64 then
      "\"target-cpu\"=\"x86-64-v2\""
    else if !target.isAArch64 then
      ""
    else if target.isMacOS then
      let macCpu := if isa == IsaLevel.appleA15 then "apple-m2" else isa.appleCpuName
      "\"target-cpu\"=\"" ++ macCpu ++ "\" \"target-features\"=\"" ++ isa.llvmTargetFeatures ++ ",+rcpc\""
    else if target.isIOS then
      "\"target-cpu\"=\"" ++ isa.appleCpuName ++ "\" \"target-features\"=\"" ++ isa.llvmTargetFeatures ++ ",+rcpc\""
    else
      "\"target-features\"=\"" ++ isa.llvmTargetFeatures ++ "\""
  let vecModeMeta : EmitItem :=
    if target.isAArch64 then
      if isa.sve2 then .metadata "!8" "!{!\"llvm.loop.vectorize.scalable.enable\", i1 true}"
      else .metadata "!8" "!{!\"llvm.loop.vectorize.scalable.enable\", i1 false}"
    else .metadata "!8" "!{!\"llvm.loop.vectorize.width\", i32 4}"
  let sve2AttrItem : List EmitItem :=
    if target.isAArch64 && !freestanding then
      [.attrGroup 3 ("nounwind uwtable \"target-features\"=\"" ++ IsaLevel.tensorG3.llvmTargetFeatures ++ "\"")]
    else []
  let sve2MetaItems : List EmitItem :=
    if target.isAArch64 && !freestanding then
      [ .metadata "!9" "distinct !{!9, !1, !7, !10}",
        .metadata "!10" "!{!\"llvm.loop.vectorize.scalable.enable\", i1 true}" ]
    else []
  let baseFnAttrs :=
    if freestanding then
      if target.isFreestandingEmbedded then "nounwind minsize optsize" else "nounwind"
    else "nounwind uwtable"
  let attr0Body := if cpuAttr.isEmpty then baseFnAttrs else baseFnAttrs ++ " " ++ cpuAttr
  let attr1Body := if freestanding then "noinline nounwind optnone" else "noinline nounwind optnone uwtable"
  ppEmitItems ([
    .attrGroup 0 attr0Body,
    .attrGroup 1 attr1Body,
    .attrGroup 2 "nocallback nofree nosync nounwind willreturn memory(none)"
  ] ++ sve2AttrItem ++ [
    .blank,
    .metadata "!llvm.ident" "!{!4}",
    .metadata "!0" "distinct !{!0, !1, !7, !8}",
    .metadata "!1" "!{!\"llvm.loop.vectorize.enable\", i1 true}",
    .metadata "!2" "!{!\"llvm.loop.unroll.count\", i32 4}",
    .metadata "!3" "distinct !{!3, !5}",
    .metadata "!4" "!{!\"lean-native LLVM 18 verified backend\"}",
    .metadata "!5" "!{!\"llvm.loop.vectorize.enable\", i1 false}",
    .metadata "!6" "distinct !{!6, !2}",
    .metadata "!7" "!{!\"llvm.loop.interleave.count\", i32 4}",
    vecModeMeta
  ] ++ sve2MetaItems)

def isABIScalarIntType : LNIRType → Bool | .i64 | .usize | .i32 | .i16 | .i8 | .i1 | .unit => true | _ => false
def isABIPtrType : LNIRType → Bool | .sarray _ | .objPtr | .taggedPtr => true | _ => false
def isABIThunkableType (ty : LNIRType) : Bool := isABIScalarIntType ty || isABIPtrType ty
def isExternDecl (d : LNIRDecl) : Bool :=
  match d.body with
  | .letBind dst _ (.call fn _ _ true) (.ret retVar) => dst == retVar && fn == d.name
  | _ => false

def emitLLVMABIWrapperDecl (d : LNIRDecl) (target : TargetArch := .x86_64) : String :=
  if isExternDecl d || closureWrapperUsesArgArray d ||
      !(d.params.all (fun p => isABIThunkableType p.ty)) || !(isABIThunkableType d.retTy) then ""
  else
    let fnSym := sanitizeSymbol d.name
    let indexedParams := (List.range d.params.length).zip d.params
    let abiParams : List FnParam := indexedParams.map fun (idx, _) => ⟨"ptr", "", "abi_arg" ++ toString idx⟩
    let (unboxItems, callArgs) := indexedParams.foldl (fun (acc : List EmitItem × List CallArg) (idx, p) =>
      let (items, args) := acc
      let argReg := "abi_arg" ++ toString idx
      if p.ty == .unit then
        (items, args ++ [⟨"ptr", "", .null⟩])
      else if isABIScalarIntType p.ty then
        let pTy := sigLLVMType target p.ty
        let pAttr := sigLLVMAttr target p.ty
        let rawR := "raw_" ++ toString idx
        let unbR := "unboxed_" ++ toString idx
        let baseItems : List EmitItem := [
          .castTy rawR "ptrtoint" "ptr" (.reg argReg) "i64",
          .binTy unbR "lshr" "i64" (.reg rawR) (.nat 1)
        ]
        if pTy == "i64" then
          (items ++ baseItems, args ++ [⟨"i64", "", .reg unbR⟩])
        else
          let trR := "arg_tr_" ++ toString idx
          (items ++ baseItems ++ [.castTy trR "trunc" "i64" (.reg unbR) pTy], args ++ [⟨pTy, pAttr, .reg trR⟩])
      else (items, args ++ [⟨"ptr", "", .reg argReg⟩])
    ) ([], [])
    let callAndRetItems : List EmitItem :=
      if d.retTy == .unit then
        [ .callEx none false "" "void" fnSym callArgs,
          .castTy "boxptr" "inttoptr" "i64" (.nat 1) "ptr",
          .retEx (some ("ptr", .reg "boxptr")) ]
      else if isABIScalarIntType d.retTy then
        let rTy := sigLLVMType target d.retTy
        let rAttr := sigLLVMAttr target d.retTy
        let callItems : List EmitItem :=
          if rTy == "i64" then [.callEx (some "ret64") false "" "i64" fnSym callArgs]
          else [.callEx (some "ret_raw") false rAttr rTy fnSym callArgs,
                .castTy "ret64" "zext" rTy (.reg "ret_raw") "i64"]
        callItems ++ [
          .binTy "shl" "shl" "i64" (.reg "ret64") (.nat 1),
          .binTy "tagged" "or" "i64" (.reg "shl") (.nat 1),
          .castTy "boxptr" "inttoptr" "i64" (.reg "tagged") "ptr",
          .retEx (some ("ptr", .reg "boxptr"))
        ]
      else
        [ .callEx (some "ret") false "" "ptr" fnSym callArgs,
          .retEx (some ("ptr", .reg "ret")) ]
    ppEmitItems ([
      .comment false ("Lean 4 C-ABI Wrapper Thunk for " ++ d.name),
      .fnHeader "dso_local" "ptr" ("lean_native_abi_" ++ fnSym) abiParams "#0",
      .label "entry"
    ] ++ unboxItems ++ callAndRetItems ++ [.fnClose])

def localScalarSigsOfModule (m : LNIRModule) : List (String × List LNIRType × LNIRType) :=
  -- H3.1: ctor-object (`objPtr`/`taggedPtr`) params and returns are `ptr` words; the default C5
  -- gate still refuses every decl that touches them (`containsRcAdt`).
  let isLocalParamTy (ty : LNIRType) : Bool :=
    isABIScalarIntType ty || ty == .f64 || isCtorObjType ty || (match ty with | .sarray _ => true | _ => false)
  m.decls.filterMap fun d =>
    if !isExternDecl d && (isABIScalarIntType d.retTy || d.retTy == .f64 || isCtorObjType d.retTy) &&
        d.params.all (fun p => isLocalParamTy p.ty) then
      some (d.name, d.params.map (·.ty), d.retTy)
    else none

def findUnsupportedLLVMCallInCodeAux (localSigs : List (String × List LNIRType × LNIRType)) : LNIRCode → Option String
  | .letBind _ ty (.call callee args _ isExt) k =>
    let ok := !isExt && (
      (callee == "lean_native_box_u64" && args.length == 1 && slotLLVMType ty == "ptr") ||
      (callee == "lean_native_unbox_u64" && args.length == 1 && slotLLVMType ty == "i64") ||
      (callee == "lean_native_ensure_exclusive" && args.length == 1 && slotLLVMType ty == "ptr") ||
      (callee == "lean_native_sarray_len" && args.length == 1 && slotLLVMType ty == "i64") ||
      (slotLLVMType ty == "i64" && localSigs.any (fun (nm, pTys, _) => nm == callee && pTys.length == args.length)))
    if !ok then some callee else findUnsupportedLLVMCallInCodeAux localSigs k
  | .letBind _ _ (.ctorGetScalar _ _ _) _ => some "ctorGetScalar"
  | .letBind _ _ _ k | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k | .parFor _ _ _ _ _ k =>
    findUnsupportedLLVMCallInCodeAux localSigs k
  | .ite _ t e => findUnsupportedLLVMCallInCodeAux localSigs t <|> findUnsupportedLLVMCallInCodeAux localSigs e
  | .seqFor _ _ _ _ _ _ body k => findUnsupportedLLVMCallInCodeAux localSigs body <|> findUnsupportedLLVMCallInCodeAux localSigs k
  | .ret _ | .unreachable => none

/-- P-cert C5 (fail closed): the LLVM backend accepts no RC-ADT (Stage 1D heap) code — any heap-typed binder,
    ctor op, heap box, `isExclusive`, or heap runtime call is `some`. The heap lowering above is
    guarded (C2.3); only the H3.1 opt-in leaf (`findUnsupportedLLVMCallWith? true`) admits it. -/
def findUnsupportedLLVMCallInCode (localSigs : List (String × List LNIRType × LNIRType)) (c : LNIRCode) : Option String :=
  findUnsupportedLLVMCallInCodeAux localSigs c <|> (if c.containsRcAdt [] then some "rc_adt" else none)

/-- Decl-level C5 + element-type gate: rejects heap-typed params/return, `incRef`/`decRef` on heap params,
    and mismatched `.sarray`/`.rawPtr` element widths. -/
def findUnsupportedLLVMCallInDecl (localSigs : List (String × List LNIRType × LNIRType)) (d : LNIRDecl)
    (_target : TargetArch := .x86_64) : Option String :=
  findUnsupportedLLVMCallInCode localSigs d.body <|>
    (if d.containsRcAdt then some "rc_adt" else none) <|>
    d.checkElemTypes localSigs

def findUnsupportedLLVMCall? (m : LNIRModule) (target : TargetArch := .x86_64) : Option (String × String) :=
  let sigs := localScalarSigsOfModule m
  m.decls.findSome? fun d => (findUnsupportedLLVMCallInDecl sigs d target).map (d.name, ·)

/-- H3.2 Batch 2B (Slice 38, C3 + C7): valid `.boxScalar` / `.unboxScalar` scalar class for
    `target` in the LLVM RC-ADT gate:
    * narrow tagged classes: `.i1`/`.i8`/`.i16` always; `.i32` only on non-ILP32 targets;
    * heap-width classes: `.i64`/`.usize`/`.f64`/`.f32` only on hosted non-ILP32 CPU targets. -/
def rcAdtBoxClassOk (target : TargetArch) : LNIRType → Bool
  | .i1 | .i8 | .i16 => true
  | .i32 => !target.isILP32
  | .i64 | .usize | .f64 | .f32 =>
    !target.isILP32 && !target.isFreestandingEmbedded && target != .nvptx64 && target != .hybridCpuGpu
  | _ => false

/-- H3.1 / H3.2 Batch 2B (Slice 38, C7) opt-in (`--allow-rc-adt-llvm`) leaf:
    * `allocCtor` within the `lean_alloc_ctor` header limits (`tag ≤ 243`, `objs ≤ 255`,
      `8 * scalars < 1024`, `slotLLVMType ty == "ptr"`),
    * `ctorGetObj` into a `ptr` slot, `ctorGetScalar` into an `i64` slot, `isExclusive` into `i64`,
    * `boxScalar` ONLY when dst slot is `ptr` and `rcAdtBoxClassOk target bty` (C3 + C7),
    * `unboxScalar` ONLY when src slot in `vars` is `ptr`, dst slot is `i64`, and
      `rcAdtBoxClassOk target bty` (C5 + C7).
    Direct `lean_native_box_u64`/`unbox_u64` calls stay rejected in `findUnsupportedRcAdtLLVMInCode`. -/
def rcAdtLLVMLeafExpr? (ty : LNIRType) (e : LNIRExpr)
    (vars : List (VarId × LNIRType) := []) (target : TargetArch := .x86_64) : Option String :=
  match e with
  | .allocCtor tag objs scalars =>
    let fits := tag ≤ 243 && objs.length ≤ 255 && 8 * scalars.length < 1024
    if fits && slotLLVMType ty == "ptr" then none else some "allocCtor"
  | .ctorGetObj _ _ => if slotLLVMType ty == "ptr" then none else some "ctorGetObj"
  | .ctorGetScalar _ _ sty =>
    if slotLLVMType sty == "i64" && slotLLVMType ty == "i64" then none else some "ctorGetScalar"
  | .isExclusive _ => if slotLLVMType ty == "i64" then none else some "isExclusive"
  | .boxScalar _ bty =>
    if slotLLVMType ty == "ptr" && rcAdtBoxClassOk target bty then none else some "boxScalar"
  | .unboxScalar srcVar bty =>
    let srcIsPtr := match vars.lookup srcVar with
      | some svTy => slotLLVMType svTy == "ptr"
      | none => false
    if srcIsPtr && slotLLVMType ty == "i64" && rcAdtBoxClassOk target bty then none else some "unboxScalar"
  | _ => if ty.containsHeapObject && slotLLVMType ty != "ptr" then some "rc_adt" else none

/-- Syntactic check whether an `LNIRCode` block calls any `lean_native_rt_*` shim. -/
def codeHasRuntimeShimCalls : LNIRCode → Bool
  | .letBind _ _ (.call callee _ _ isExt) k =>
    (!isExt && strHasPrefix callee "lean_native_rt_") || codeHasRuntimeShimCalls k
  | .letBind _ _ _ k | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k | .parFor _ _ _ _ _ k =>
    codeHasRuntimeShimCalls k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e =>
    codeHasRuntimeShimCalls t || codeHasRuntimeShimCalls e
  | .ret _ | .unreachable => false

/-- H3.1 / H3.4 (Slice 41, C1/C4/C5) opt-in body gate:
    * RC-ADT leaf expressions plus `incRef`/`decRef`;
    * C1: `lean_native_rt_alloc_closure` requires hosted 64-bit target, 3 args, `ptr` dst,
      a statically known `constU64 funId`, and `closureBoxedSymLLVM funId ∈ closureBoxedDecls`;
    * C4: `allocCtor 249` (string literal) and `allocCtor 250` (big-Nat literal) require hosted
      64-bit target, empty `objs`, `ptr` dst, and statically extractable constant bytes/limbs
      (rejecting arbitrary tag-249/250 raw ctors fail-closed);
    * C5: every other `lean_native_rt_*` call is admitted strictly by `lookupRuntimeShimAbi?`
      with exact arity and compatible return slot. -/
def findUnsupportedRcAdtLLVMInCodeAux (sigs : List (String × List LNIRType × LNIRType))
    (vars : List (VarId × LNIRType)) (target : TargetArch := .x86_64)
    (closureBoxedDecls : List String := [])
    (constU64s : List (VarId × UInt64) := [])
    (constTuples : List (VarId × List VarId) := []) : LNIRCode → Option String
  | .letBind dst ty e k =>
    let isSarray (v : VarId) : Bool :=
      match vars.lookup v with
      | some (.sarray _) => true
      | _ => false
    let c64' :=
      match e with
      | .scalar (.constU64 c) => (dst, c) :: constU64s.filter (·.1 != dst)
      | _ => constU64s.filter (·.1 != dst)
    let cTup' :=
      match e with
      | .mkTuple fs => (dst, fs) :: constTuples.filter (·.1 != dst)
      | _ => constTuples.filter (·.1 != dst)
    let here := match e with
      | .allocCtor 249 objs scalars =>
        if targetSupportsHostedRuntimeTable target && objs.isEmpty &&
            (extractConstStrBytes? constU64s constTuples scalars).isSome &&
            slotLLVMType ty == "ptr" then none
        else some "allocCtor_str_tag249"
      | .allocCtor 250 objs scalars =>
        if targetSupportsHostedRuntimeTable target && objs.isEmpty &&
            (extractConstBigNat? constU64s scalars).isSome &&
            slotLLVMType ty == "ptr" then none
        else some "allocCtor_bignat_tag250"
      | .call fn args _ isExt =>
        if fn == "lean_native_box_u64" || fn == "lean_native_unbox_u64" then some fn
        else if fn == "lean_native_ensure_exclusive" && !args.all isSarray then some fn
        -- H3.1 (C4.2): stock-layout `oset`/`sset`/`setTag`/`del`/ctor-tag helpers
        else if !isExt && (rcAdtCtorCallSig? fn).any (·.length == args.length) then none
        -- H3.4 (Slice 41, C1): closure allocation requires a real boxed wrapper function pointer
        else if !isExt && fn == "lean_native_rt_alloc_closure" then
          match args with
          | [funVar, _, _] =>
            if targetSupportsHostedRuntimeTable target && slotLLVMType ty == "ptr" &&
                ((constU64s.lookup funVar).any fun fid =>
                  closureBoxedDecls.contains (closureBoxedSymLLVM fid.toNat)) then none
            else some "closure_mfun_not_fnptr"
          | _ => some "closure_mfun_not_fnptr"
        -- H3.4 (Slice 41, C5): closed `RuntimeTable` shim gate (exact symbol, arity, return slot)
        else if !isExt && strHasPrefix fn "lean_native_rt_" then
          if validateRuntimeShimCall target fn args.length ty then none
          else some fn
        -- H3.1: a module-local call returning a ctor object (recursive heap ADTs)
        else if !isExt && isCtorObjType ty && sigs.any (fun (nm, pTys, r) =>
            nm == fn && pTys.length == args.length && isCtorObjType r) then none
        else findUnsupportedLLVMCallInCodeAux sigs (.letBind dst ty e .unreachable)
      | _ => rcAdtLLVMLeafExpr? ty e vars target
    here <|> findUnsupportedRcAdtLLVMInCodeAux sigs vars target closureBoxedDecls c64' cTup' k
  | .rawStore _ _ _ ety k =>
    if ety.containsHeapObject then some "rc_adt"
    else findUnsupportedRcAdtLLVMInCodeAux sigs vars target closureBoxedDecls constU64s constTuples k
  | .incRef _ _ k | .decRef _ _ k =>
    findUnsupportedRcAdtLLVMInCodeAux sigs vars target closureBoxedDecls constU64s constTuples k
  | .ite _ t e =>
    findUnsupportedRcAdtLLVMInCodeAux sigs vars target closureBoxedDecls constU64s constTuples t <|>
      findUnsupportedRcAdtLLVMInCodeAux sigs vars target closureBoxedDecls constU64s constTuples e
  | .seqFor idxVar _ _ accVar _ aty body k =>
    let c64' := constU64s.filter (fun p => p.1 != accVar && p.1 != idxVar)
    let cTup' := constTuples.filter (fun p => p.1 != accVar && p.1 != idxVar)
    if aty.containsHeapObject then some "rc_adt" else
      findUnsupportedRcAdtLLVMInCodeAux sigs vars target closureBoxedDecls c64' cTup' body <|>
        findUnsupportedRcAdtLLVMInCodeAux sigs vars target closureBoxedDecls c64' cTup' k
  | .parFor _ _ _ ety _ k =>
    if ety.containsHeapObject then some "rc_adt"
    else findUnsupportedRcAdtLLVMInCodeAux sigs vars target closureBoxedDecls constU64s constTuples k
  | .ret _ | .unreachable => none

/-- Backwards-compatible wrapper for `findUnsupportedRcAdtLLVMInCodeAux`. -/
def findUnsupportedRcAdtLLVMInCode (sigs : List (String × List LNIRType × LNIRType))
    (vars : List (VarId × LNIRType)) (target : TargetArch := .x86_64) (code : LNIRCode)
    (closureBoxedDecls : List String := []) : Option String :=
  findUnsupportedRcAdtLLVMInCodeAux sigs vars target closureBoxedDecls [] [] code

/-- Defense-in-depth C4/C6 guard: reject any `allocCtor` or `lean_native_ctor_set` that places
    a non-pointer (scalar/tuple) variable into an object field slot, preventing `loadVarAsPtr`
    from emitting raw `inttoptr` into a `lean_object*` constructor field. -/
def codeHasScalarInAllocCtorObjSlot (vars : List (VarId × LNIRType)) : LNIRCode → Bool
  | .letBind _ _ (.allocCtor _ objFields _) k =>
    (objFields.any fun v =>
      match vars.lookup v with
      | some ty => slotLLVMType ty != "ptr"
      | none => true) ||
      codeHasScalarInAllocCtorObjSlot vars k
  | .letBind _ _ (.call "lean_native_ctor_set" [objVar, _, valVar] _ false) k =>
    let badPtr (v : VarId) : Bool :=
      match vars.lookup v with
      | some ty => slotLLVMType ty != "ptr"
      | none => true
    badPtr objVar || badPtr valVar || codeHasScalarInAllocCtorObjSlot vars k
  | .letBind _ _ _ k | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k | .parFor _ _ _ _ _ k =>
    codeHasScalarInAllocCtorObjSlot vars k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e =>
    codeHasScalarInAllocCtorObjSlot vars t || codeHasScalarInAllocCtorObjSlot vars e
  | .ret _ | .unreachable => false

/-- H3.1 / H3.4 (Slice 41, C1/C2/C4/C5) opt-in decl gate. A non-RC-ADT decl without runtime shims
    takes the default gate unchanged. An RC-ADT decl must target a 64-bit CPU; its params and
    return may be ctor objects (`objPtr`/`taggedPtr`, passed as `ptr`); boxed closure wrappers with
    `arity > 16` must have all `isCtorObjType` params and return (`lean_object**` ABI, C2). -/
def findUnsupportedRcAdtLLVMInDecl (localSigs : List (String × List LNIRType × LNIRType))
    (d : LNIRDecl) (target : TargetArch := .x86_64)
    (closureBoxedDecls : List String := []) : Option String :=
  let sigOk (ty : LNIRType) : Bool := !ty.containsHeapObject || isCtorObjType ty
  if !d.containsRcAdt && !codeHasRuntimeShimCalls d.body then findUnsupportedLLVMCallInDecl localSigs d target
  else if target.isILP32 || target == .nvptx64 || target == .hybridCpuGpu then some "rc_adt_target"
  else if closureWrapperUsesArgArray d && !(d.params.all (isCtorObjType ·.ty) && isCtorObjType d.retTy) then
    some "closure_wrapper_gt16_nonptr"
  else if !(d.params.all (sigOk ·.ty) && sigOk d.retTy) then
    some "rc_adt_signature"
  else if codeHasScalarInAllocCtorObjSlot (declSlotVars d) d.body then
    some "allocCtor_scalar_in_obj_slot"
  else
    findUnsupportedRcAdtLLVMInCode localSigs (declSlotVars d) target d.body closureBoxedDecls <|>
      d.checkElemTypes localSigs

/-- H3.1 CLI opt-in flag (`--allow-rc-adt-llvm`); without it LLVM paths refuse RC-ADT (C5). -/
def rcAdtLLVMOptIn (args : List String) : Bool := args.contains "--allow-rc-adt-llvm"

/-- Fail-closed misuse of the opt-in: only LLVM-emitting commands, never C-ABI/PTX/Metal modes. -/
def rcAdtLLVMMisuse? (args : List String) : Option String :=
  let cmds := ["compile", "compile-llvm", "emit-llvm", "build-exe", "backend-plan"]
  let nonLLVM := ["--c-abi", "--emit-c-abi", "--emit-ptx", "--ptx", "--emit-metal", "--metal"]
  let llvmOnly := cmds.contains (args.headD "") && !nonLLVM.any args.contains
  if !rcAdtLLVMOptIn args || llvmOnly then none
  else some s!"[lean-native] --allow-rc-adt-llvm is only supported by LLVM emission via {cmds}"

/-- Collect all defined `closureBoxedSym` wrapper names in `m`. -/
def closureBoxedDeclsOfModule (m : LNIRModule) : List String :=
  m.decls.filterMap fun d =>
    if isClosureBoxedWrapperName d.name then some (sanitizeSymbol d.name) else none

/-- LLVM emission gate: the default C5 refusal, or the H3.1/H3.4 RC-ADT leaf when `allowRcAdt`. -/
def findUnsupportedLLVMCallWith? (allowRcAdt : Bool) (m : LNIRModule)
    (target : TargetArch := .x86_64) : Option (String × String) :=
  if !allowRcAdt then findUnsupportedLLVMCall? m target else
    let sigs := localScalarSigsOfModule m
    let cDecls := closureBoxedDeclsOfModule m
    m.decls.findSome? fun d => (findUnsupportedRcAdtLLVMInDecl sigs d target cDecls).map (d.name, ·)

/-- Syntactic check whether an `LNIRCode` block calls any heap/runtime helper (`malloc`, boxing, CoW, or `extern`). -/
def codeHasHeapRuntimeCalls : LNIRCode → Bool
  | .letBind _ _ (.call callee _ _ isExt) k =>
    isExt ||
    callee == "lean_native_box_u64" ||
    callee == "lean_native_unbox_u64" ||
    callee == "lean_native_ensure_exclusive" ||
    callee == "lean_alloc_ctor" ||
    callee == "lean_mark_mt" ||
    callee == "malloc" ||
    callee == "free" ||
    codeHasHeapRuntimeCalls k
  | .letBind _ _ _ k | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k | .parFor _ _ _ _ _ k =>
    codeHasHeapRuntimeCalls k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e =>
    codeHasHeapRuntimeCalls t || codeHasHeapRuntimeCalls e
  | .ret _ | .unreachable => false

/-- Fail-closed freestanding verification gate for a single `LNIRDecl` (zero `libleanrt.a`, zero `malloc`/`lean_alloc_*`). -/
def checkFreestandingDecl (localSigs : List (String × List LNIRType × LNIRType)) (d : LNIRDecl)
    (target : TargetArch := .x86_64) : Option String :=
  if codeHasHeapOps d.body then some "heap_ops_forbidden_in_freestanding"
  else if selectDeclRcMode d != .freestanding then some "non_freestanding_rc_mode"
  else if codeHasStorageOps d.body then some "evm_storage_ops_forbidden_in_freestanding"
  else if codeHasHeapRuntimeCalls d.body then some "heap_runtime_call_forbidden_in_freestanding"
  else findUnsupportedLLVMCallInDecl localSigs d target

/-- Fail-closed freestanding verification gate across all declarations in `m`. -/
def checkFreestandingModule (m : LNIRModule) (target : TargetArch := .x86_64) : Option (String × String) :=
  let sigs := localScalarSigsOfModule m
  m.decls.findSome? fun d => (checkFreestandingDecl sigs d target).map (d.name, ·)

/-- Minimal pure LLVM intrinsic declarations for freestanding embedded emission (zero `@malloc`, zero `@free`,
    zero `@lean_alloc_ctor`, zero `@lean_native_inc`/`dec`, zero hosted runtime helpers). -/
def emitFreestandingIntrinsicLines : List String := [
  "; --- LeanNative Freestanding Intrinsics (zero heap / zero runtime) ---",
  "declare { i64, i1 } @llvm.uadd.with.overflow.i64(i64, i64) #2",
  "declare { i64, i1 } @llvm.usub.with.overflow.i64(i64, i64) #2",
  "declare { i256, i1 } @llvm.uadd.with.overflow.i256(i256, i256) #2",
  "declare { i256, i1 } @llvm.usub.with.overflow.i256(i256, i256) #2",
  "declare { i256, i1 } @llvm.umul.with.overflow.i256(i256, i256) #2",
  "declare i256 @llvm.ctlz.i256(i256, i1 immarg) #2",
  "declare void @llvm.trap()"
]

def emitFreestandingIntrinsics : String :=
  String.intercalate "\n" emitFreestandingIntrinsicLines

def emitLLVMModule (optimized : Bool) (m : LNIRModule) (target : TargetArch := .x86_64)
    (isaOverride? : Option IsaLevel := none) (wasmSimd128 : Bool := false)
    (freestanding : Bool := target.isFreestandingEmbedded) : String :=
  let modeStr := if freestanding then (if optimized then "freestanding.optimized" else "freestanding.baseline")
                 else (if optimized then "optimized" else "baseline")
  let header := ppEmitItem (.moduleHeader (m.moduleName ++ "." ++ modeStr) (m.moduleName ++ ".lean")
    (targetDataLayout target) (cpuTriple target))
  let localScalarSigs := localScalarSigsOfModule m
  let cDecls := closureBoxedDeclsOfModule m
  let emitted := m.decls.zipIdx.map fun (d, idx) =>
    emitDeclLLVMWithMeta optimized d target localScalarSigs isaOverride? cDecls ("ln_d" ++ toString idx)
  let declStrs := emitted.map (·.1)
  let globalLines := emitted.foldl (fun acc (_, gs, _) => acc ++ gs) []
  let shimDecls := emitted.foldl (fun (acc : List RuntimeShimAbi) (_, _, shims) =>
    shims.foldl (fun a s =>
      if runtimeShimAlreadyDeclared s || a.any (·.llvmCallee == s.llvmCallee) then a
      else a ++ [s]) acc) []
  let extraSections :=
    if freestanding then []
    else
      (if shimDecls.isEmpty then [] else [String.intercalate "\n" (shimDecls.map (runtimeShimLLVMDecl target))]) ++
      (if globalLines.isEmpty then [] else [String.intercalate "\n" globalLines])
  let abiWrapperStrs :=
    if optimized && !freestanding then (m.decls.map (emitLLVMABIWrapperDecl · target)).filter (!·.isEmpty)
    else []
  let runtimeStr := if freestanding then emitFreestandingIntrinsics else emitRuntimeAndCAbiHelpers optimized target
  let footer := emitMetadataFooter target isaOverride? wasmSimd128 freestanding
  String.intercalate "\n\n" ([header, runtimeStr] ++ extraSections ++ declStrs ++ abiWrapperStrs ++ [footer]) ++ "\n"

def emitLLVMBaseline (m : LNIRModule) (target : TargetArch := .x86_64)
    (isaOverride? : Option IsaLevel := none) (wasmSimd128 : Bool := false)
    (freestanding : Bool := target.isFreestandingEmbedded) : String :=
  emitLLVMModule false m target isaOverride? wasmSimd128 freestanding

def emitLLVMOptimized (m : LNIRModule) (target : TargetArch := .x86_64)
    (isaOverride? : Option IsaLevel := none) (wasmSimd128 : Bool := false)
    (freestanding : Bool := target.isFreestandingEmbedded) : String :=
  emitLLVMModule true m target isaOverride? wasmSimd128 freestanding

/-- Reserved C / LLVM / Lean runtime entrypoints and helper names that a user declaration
    must never claim as its lowered native symbol (`WholeModuleClosure.isSafeLocalSym` plus
    `LLVM.lean` pre-defined runtime helpers, `leansys_select_isa`, LLVM intrinsics, libc,
    and process entrypoints). -/
def reservedUserNativeSymbols : List String :=
  ["main", "run_main", "malloc", "free", "abort", "memcpy", "memset", "memcmp", "exit"]

private def hasClosedTermSuffixLLVM (sym : String) : Bool :=
  let pat := "_closed_".toList
  let isDigit (ch : Char) : Bool := '0' ≤ ch && ch ≤ '9'
  let rec go : List Char → Bool
    | [] => false
    | c :: cs =>
      if pat.isPrefixOf (c :: cs) then
        let after := (c :: cs).drop pat.length
        let body := match after with | '_' :: rest => rest | rest => rest
        let digits := body.takeWhile isDigit
        let rem := body.dropWhile isDigit
        let remOk := match rem with | [] | '_' :: _ => true | _ => false
        if !digits.isEmpty && remOk then true else go cs
      else go cs
  go sym.toList

private def isInitOrClosedLLVMName (sym : String) : Bool :=
  strHasPrefix sym "initialize_" ||
  strHasPrefix sym "runtime_initialize_" ||
  strHasPrefix sym "meta_initialize_" ||
  strHasPrefix sym "_init_l_" ||
  strHasPrefix sym "_init_lp_" ||
  hasClosedTermSuffixLLVM sym ||
  (sym.splitOn "___init_").length > 1

/-- Canonical safety predicate for a lowered user native symbol name:
    - satisfies `WholeModuleClosure.isSafeLocalSym` (`!sym.isEmpty && !sym.startsWith "lean_"`),
    - excludes `_lean_*` (`_lean_main`, `_lean_native_lib_*`), `leansys_*`, `llvm.*`,
    - excludes Lean module init / closed-const symbols (`isInitOrClosedLLVMName`),
    - excludes reserved libc / process entrypoint symbols (`reservedUserNativeSymbols`). -/
def isSafeUserNativeSymbol (sym : String) : Bool :=
  let san := sanitizeSymbol sym
  !sym.isEmpty &&
  !sym.startsWith "lean_" && !san.startsWith "lean_" &&
  !sym.startsWith "_lean_" && !san.startsWith "_lean_" &&
  !sym.startsWith "leansys_" && !san.startsWith "leansys_" &&
  !sym.startsWith "llvm." && !san.startsWith "llvm." &&
  !isInitOrClosedLLVMName sym && !isInitOrClosedLLVMName san &&
  !(reservedUserNativeSymbols.contains sym) &&
  !(reservedUserNativeSymbols.contains san)

/-- Return all symbol names in `syms` that collide either verbatim (`s1 == s2`) OR after
    `sanitizeSymbol` (`sanitizeSymbol s1 == sanitizeSymbol s2`, e.g. `"a.b"` vs `"a_b"`). -/
def collidingSymbolNames (syms : List String) : List String :=
  (syms.filter fun nm =>
    let san := sanitizeSymbol nm
    (syms.filter fun other => other == nm || sanitizeSymbol other == san).length > 1).eraseDups

/-- Return all declaration names in `decls` that collide either verbatim OR after `sanitizeSymbol`. -/
def duplicateDeclNames (decls : List LNIRDecl) : List String :=
  collidingSymbolNames (decls.map (·.name))

/-- Fail-closed symbol list hygiene check (used by C-ABI binding and freestanding emitters). -/
def checkSymbolNamesSafeAndDistinct (syms : List String) (label : String)
    (allowClosureWrappers : Bool := false) : Option String :=
  match collidingSymbolNames syms with
  | dup :: _ =>
    some s!"duplicate or sanitized-colliding symbol '{dup}' (sanitized '@{sanitizeSymbol dup}') in '{label}'"
  | [] =>
    match syms.find? fun s =>
      !isSafeUserNativeSymbol s &&
      !(allowClosureWrappers && isClosureBoxedWrapperName s) with
    | some bad =>
      some s!"reserved or unsafe user symbol '{bad}' in '{label}'"
    | none => none

/-- Fail-closed module symbol hygiene check: rejects verbatim or `sanitizeSymbol`-colliding
    symbols and reserved/unsafe user native symbols. -/
def checkModuleSymbolsSafeAndDistinct (m : LNIRModule) (allowClosureWrappers : Bool := false) :
    Option String :=
  checkSymbolNamesSafeAndDistinct (m.decls.map (·.name)) m.moduleName allowClosureWrappers

/-- Fail-closed freestanding LLVM IR emitter: rejects any module whose declarations have
    duplicate/unsafe symbols, `codeHasHeapOps d.body == true`, `selectDeclRcMode d != .freestanding`,
    EVM storage ops, heap runtime calls, or unsupported external/RC-ADT constructs before emitting pure freestanding IR. -/
def emitLLVMFreestanding? (m : LNIRModule) (target : TargetArch) (optimized : Bool := true)
    (isaOverride? : Option IsaLevel := none) (wasmSimd128 : Bool := false) : Except String String :=
  match checkFreestandingModule m target with
  | some (dName, reason) =>
    .error s!"Freestanding verification gate rejected '{dName}': {reason}"
  | none =>
    match checkModuleSymbolsSafeAndDistinct m false with
    | some err =>
      .error s!"Freestanding verification gate rejected module '{m.moduleName}': {err}"
    | none =>
      .ok (emitLLVMModule optimized m target isaOverride? wasmSimd128 true)

/-- C5 decl-level: a heap param that is only `incRef`/`decRef`'d (no heap expr in the body) is still rejected. -/
private def rcParamOnlyDecl : LNIRDecl where
  name := "rc_param"
  params := [{ id := 0, name := "p", ty := .objPtr }]
  retTy := .i64
  body := .incRef 0 1 (.decRef 0 1 (.letBind 1 .i64 (.scalar (.constU64 0)) (.ret 1)))

def scalarIdDecl : LNIRDecl where
  name := "scalar"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .i64
  body := .ret 0

#guard findUnsupportedLLVMCallInDecl [] rcParamOnlyDecl == some "rc_adt"
#guard findUnsupportedLLVMCallInDecl [] scalarIdDecl == none

/-- Slot-type regression: a 3-field tuple parameter with an `i256` field, a projection that
    precedes the tuple's own binding, and a `ptr`-returning `.call` with an `i64` argument. -/
def slotTypeRegressionModule : LNIRModule where
  moduleName := "slot_type_regression"
  decls := [{
    name := "slot_type_regression"
    params := [{ id := 0, name := "t", ty := .tuple [.i64, .u256, .i64] }, { id := 1, name := "n", ty := .i64 }]
    retTy := .i64
    body :=
      .letBind 2 .u256 (.projTuple 0 1)
        (.letBind 3 .i64 (.projTuple 4 2)
          (.letBind 4 (.tuple [.i64, .u256, .i64]) (.mkTuple [1, 2, 1])
            (.letBind 5 .objPtr (.call "lean_native_box_u64" [1] .objPtr)
              (.letBind 6 .objPtr (.call "lean_native_ensure_exclusive" [5] .objPtr)
                (.ret 3)))))
  }]

def slotTypeRegressionOk : Bool :=
  let d := slotTypeRegressionModule.decls.head!
  let vars := declSlotVars d
  let tup3 := "{ i64, i256, i64 }"
  let ir := emitLLVMOptimized slotTypeRegressionModule
  let has (s : String) := (ir.splitOn s).length > 1
  vars.lookup 0 == some (.tuple [.i64, .u256, .i64]) && vars.lookup 4 == some (.tuple [.i64, .u256, .i64]) &&
    vars.lookup 2 == some .u256 && vars.lookup 5 == some .objPtr && vars.lookup 6 == some .objPtr &&
    has ("%slot_v4 = alloca " ++ tup3) &&
    has "%slot_v5 = alloca ptr" && has "%slot_v6 = alloca ptr" && has "%slot_v2 = alloca i256" &&
    has ("extractvalue " ++ tup3) && has ("insertvalue " ++ tup3) && !has "{ i64, i64 }"

/-- C5: every RC-ADT decl is rejected — ctor ops (even though `allocCtor`/`ctorGetObj` have a guarded lowering),
    `ctorGetScalar`, heap calls, and a decl whose only heap use is `isExclusive`/`incRef`/`decRef` on a param. -/
def ctorOpsLLVMRegDecls : List (LNIRDecl × Option String) := [
  ({ name := "reg_alloc_ctor", params := [{ id := 0, name := "x", ty := .i64 }], retTy := .objPtr,
     body := .letBind 1 .objPtr (.allocCtor 0 [] [0]) (.ret 1) }, some "rc_adt"),
  ({ name := "reg_ctor_get_obj", params := [{ id := 0, name := "p", ty := .objPtr }], retTy := .objPtr,
     body := .letBind 1 .objPtr (.ctorGetObj 0 0) (.ret 1) }, some "rc_adt"),
  ({ name := "reg_isx_rc_only", params := [{ id := 0, name := "p", ty := .objPtr }], retTy := .i64,
     body := .incRef 0 1 (.letBind 1 .i1 (.isExclusive 0) (.decRef 0 1 (.ret 1))) }, some "rc_adt"),
  ({ name := "reg_ctor_get_scalar", params := [{ id := 0, name := "p", ty := .objPtr }], retTy := .i64,
     body := .letBind 1 .i64 (.ctorGetScalar 0 0 .i64) (.ret 1) }, some "ctorGetScalar"),
  ({ name := "reg_ctor_set", params := [{ id := 0, name := "p", ty := .objPtr }], retTy := .unit,
     body := .letBind 1 .unit (.call "lean_native_ctor_set" [0, 0, 0] .unit) (.ret 1) }, some "lean_native_ctor_set")
]

#guard ctorOpsLLVMRegDecls.all fun (d, expected) =>
  findUnsupportedLLVMCallInDecl [] d == expected &&
  findUnsupportedLLVMCall? { moduleName := "ctor_reg", decls := [d] } == expected.map (d.name, ·)

end LeanNative.Backend.LLVM

namespace LeanNative.Backend

/-- Verified-first single-declaration LLVM emitter: routes through the formally verified
    `LLVMLower.lowerDeclChecked` → `LLVMAst.PP.ppModule` path whenever `d.retainedFacts.isEmpty`
    and `lowerDeclChecked d` succeeds (100% covered by `Spec.Lane4.lowerDecl_sound` and
    `Spec.Lane4.ppModule_roundtrip`, with zero unverified retained-fact flags), falling back to
    `LLVM.emitDeclLLVMLegacyAst` otherwise. -/
def emitDeclLLVM (d : LeanNative.IR.LNIRDecl) : String :=
  if d.retainedFacts.isEmpty then
    match LeanNative.Backend.LLVMLower.lowerDeclChecked d with
    | some m => LeanNative.Backend.LLVMAst.PP.ppModule m
    | none => LeanNative.Backend.LLVM.emitDeclLLVMLegacyAst true d
  else
    LeanNative.Backend.LLVM.emitDeclLLVMLegacyAst true d

export LeanNative.Backend.LLVM (
  emitLLVMBaseline emitLLVMOptimized emitLLVMABIWrapperDecl findUnsupportedLLVMCall?
  findUnsupportedLLVMCallWith?
  checkFreestandingDecl checkFreestandingModule emitLLVMFreestanding?
)

end LeanNative.Backend
