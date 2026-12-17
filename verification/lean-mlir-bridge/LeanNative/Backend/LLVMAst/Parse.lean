import LeanNative.Backend.LLVMAst.Syntax
import LeanNative.Backend.LLVMAst.PP

/-!
# Total `LLVMAst` Module Parser & Well-Formedness (`LeanNative.Backend.LLVMAst.Parse`)

Defines `WellFormed (m : LLVMModule) : Prop` and a total, pure character-stream parser
`parseModule (s : String) : Option LLVMModule` inverting `PP.ppModule` across the entire
`LLVMModule` grammar (header, globals, extern declarations, functions, basic blocks,
phi nodes, all 38 `LLVMInstr` forms, and all 5 `Terminator` forms).

Roundtrip soundness (`ppModule_roundtrip`) is proved in `LLVMAst/RoundtripProofs.lean`
and exported as Spec Card L4-2 in `LeanNative/Spec/Lane4.lean`.
-/

namespace LeanNative.Backend.LLVMAst

open LeanNative.Backend.TargetIR

/-! ## 1. Character Classes & Well-Formedness Predicates -/

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.'

def isDigitChar (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

def hexVal? (c : Char) : Option Nat :=
  match c with
  | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3 | '4' => some 4
  | '5' => some 5 | '6' => some 6 | '7' => some 7 | '8' => some 8 | '9' => some 9
  | 'A' => some 10 | 'B' => some 11 | 'C' => some 12 | 'D' => some 13 | 'E' => some 14 | 'F' => some 15
  | _ => none

/-- Non-empty LLVM identifier whose characters belong to `[A-Za-z0-9_.]`. -/
def ValidIdent (s : String) : Prop :=
  s.toList ≠ [] ∧ ∀ c ∈ s.toList, isIdentChar c = true

/-- Quoted module header string (`dataLayout` / `triple`): contains no `"` or `\n`. -/
def ValidHeaderStr (s : String) : Prop :=
  ∀ c ∈ s.toList, c ≠ '"' ∧ c ≠ '\n'

/-- Alignment accepted by `PP.ppAlign` without loss: either `0` (omitted) or a power of two. -/
def ValidAlign (a : Nat) : Prop :=
  a = 0 ∨ isPow2 a = true

/-- Type is non-scalar (`structFields`, `array`, or `vec`), so `PP.ppBareVal ty .constZero` prints `"zeroinitializer"`. -/
def IsAggregateOrVoid : LLVMType → Prop
  | .void | .structFields _ _ | .array _ _ | .vec _ _ => True
  | .int _ | .float _ | .ptr _ => False

/-- Well-formedness of an `Operand` printed in bare value position (`ppVal`) for expected type `ty`. -/
def WellFormedOp (ty : LLVMType) : Operand → Prop
  | .reg r => ValidIdent r
  | .global g => ValidIdent g
  | .constInt w _ => ty = .int w
  | .constFloat .f64 _ => ty = .float .f64
  | .constFloat .f32 _ => False
  | .constNull => ∃ as_, ty = .ptr as_
  | .constUndef => True
  | .constZero => IsAggregateOrVoid ty
  | .poison => True
  | .aggNil | .aggCons _ _ => False

/-- Well-formedness of an `Operand` printed directly by `ppVal` (not `ppBareVal`) for expected type `ty`. -/
def WellFormedRawOp (ty : LLVMType) : Operand → Prop
  | .reg r => ValidIdent r
  | .global g => ValidIdent g
  | .constInt w _ => ty = .int w
  | .constFloat .f64 _ => ty = .float .f64
  | .constFloat .f32 _ => False
  | .constNull => True
  | .constUndef => True
  | .constZero => True
  | .poison => True
  | .aggNil | .aggCons _ _ => False

/-- Operand at `<N x iW>` in the proved roundtrip fragment: a register, a global,
    `zeroinitializer`, or `poison`. Aggregate vector constants are excluded; splats are
    built with `insertelement` instead. It is the vector analogue of `WellFormedOp`,
    which rejects `aggCons` in non-aggregate positions. -/
def VecOperandWellFormed (_n : Nat) (_w : IntWidth) : Operand → Prop
  | .reg r => ValidIdent r
  | .global g => ValidIdent g
  | .constZero => True
  | .poison => True
  | _ => False

/-- Return and argument extension attributes the printer/parser roundtrip carries on a call
    instruction: only `zeroext`/`signext`, with an all-`none` argument list normalized to `[]`. -/
def KnownCallExtAttrs (args : List (LLVMType × Operand)) (retExtAttr : Option ParamAttr)
    (argExtAttrs : List (Option ParamAttr)) : Prop :=
  decide (retExtAttr = none ∨ retExtAttr = some .zeroext ∨ retExtAttr = some .signext) = true ∧
    decide (∀ a ∈ argExtAttrs, a = none ∨ a = some .zeroext ∨ a = some .signext) = true ∧
    decide (¬ argExtAttrs.all (fun a => a.isNone) ∨ argExtAttrs = []) = true ∧
    decide (argExtAttrs = [] ∨ argExtAttrs.length = args.length) = true

/-- Well-formedness of an `LLVMInstr` for exact `ppInstr`/`parseInstr` roundtrip. -/
def WellFormedInstr : LLVMInstr → Prop
  | .alloca dst _ align => ValidIdent dst ∧ ValidAlign align
  | .load dst _ _ ptrOp align as_ =>
    ValidIdent dst ∧ WellFormedRawOp (.ptr as_) ptrOp ∧ ValidAlign align
  | .store _ ty valOp ptrOp align as_ =>
    WellFormedOp ty valOp ∧ WellFormedRawOp (.ptr as_) ptrOp ∧ ValidAlign align
  | .add dst _ w aOp bOp | .sub dst _ w aOp bOp | .mul dst _ w aOp bOp
  | .udiv dst _ w aOp bOp | .sdiv dst _ w aOp bOp | .urem dst w aOp bOp | .srem dst w aOp bOp
  | .and_ dst w aOp bOp | .or_ dst w aOp bOp | .xor dst w aOp bOp
  | .shl dst _ w aOp bOp | .lshr dst _ w aOp bOp | .ashr dst _ w aOp bOp =>
    ValidIdent dst ∧ WellFormedRawOp (.int w) aOp ∧ WellFormedRawOp (.int w) bOp
  | .icmp dst _ ty aOp bOp =>
    ValidIdent dst ∧ WellFormedRawOp ty aOp ∧ WellFormedRawOp ty bOp
  | .fadd dst fw aOp bOp | .fsub dst fw aOp bOp | .fmul dst fw aOp bOp | .fdiv dst fw aOp bOp
  | .fcmp dst _ fw aOp bOp =>
    ValidIdent dst ∧ WellFormedRawOp (.float fw) aOp ∧ WellFormedRawOp (.float fw) bOp
  | .zext dst sw op _ | .sext dst sw op _ | .trunc dst sw op _ =>
    ValidIdent dst ∧ WellFormedRawOp (.int sw) op
  | .bitcast dst srcTy op _ =>
    ValidIdent dst ∧ WellFormedOp srcTy op
  | .inttoptr dst sw op _ =>
    ValidIdent dst ∧ WellFormedRawOp (.int sw) op
  | .ptrtoint dst as_ op _ =>
    ValidIdent dst ∧ WellFormedRawOp (.ptr as_) op
  | .getelementptr dst _ _ baseOp idxs as_ =>
    ValidIdent dst ∧ WellFormedRawOp (.ptr as_) baseOp ∧
      ∀ p ∈ idxs, WellFormedRawOp (.int p.1) p.2
  | .select dst condOp ty tOp eOp =>
    ValidIdent dst ∧ WellFormedRawOp (.int .i1) condOp ∧
      WellFormedOp ty tOp ∧ WellFormedOp ty eOp
  | .call dst? _ callee args _ retExtAttr argExtAttrs =>
    (∀ d, dst? = some d → ValidIdent d) ∧ ValidIdent callee ∧
      (∀ p ∈ args, WellFormedOp p.1 p.2) ∧
      KnownCallExtAttrs args retExtAttr argExtAttrs
  | .atomicrmw dst _ ptrOp ty valOp _ align as_ =>
    ValidIdent dst ∧ WellFormedRawOp (.ptr as_) ptrOp ∧
      WellFormedOp ty valOp ∧ ValidAlign align
  | .insertelement dst n et vecOp elemOp idxW idxOp =>
    ValidIdent dst ∧ WellFormedOp (.vec n et) vecOp ∧
      WellFormedOp et elemOp ∧ WellFormedRawOp (.int idxW) idxOp
  | .extractelement dst n et vecOp idxW idxOp =>
    ValidIdent dst ∧ WellFormedOp (.vec n et) vecOp ∧
      WellFormedRawOp (.int idxW) idxOp
  | .shufflevector dst n m et aOp bOp _ =>
    ValidIdent dst ∧ WellFormedOp (.vec n et) aOp ∧ WellFormedOp (.vec m et) bOp
  | .insertvalue dst ty aggOp elemTy elemOp _ =>
    ValidIdent dst ∧ WellFormedOp ty aggOp ∧ WellFormedOp elemTy elemOp
  | .extractvalue dst ty aggOp _ =>
    ValidIdent dst ∧ WellFormedOp ty aggOp
  | .vbin dst _ n w aOp bOp =>
    ValidIdent dst ∧ VecOperandWellFormed n w aOp ∧ VecOperandWellFormed n w bOp

/-- Well-formedness of a `Terminator` for exact `ppTerm`/`parseTerm` roundtrip. -/
def WellFormedTerm : Terminator → Prop
  | .br lbl => ValidIdent lbl
  | .condBr condOp tLbl eLbl =>
    WellFormedRawOp (.int .i1) condOp ∧ ValidIdent tLbl ∧ ValidIdent eLbl
  | .switch w scrutOp defLbl cases =>
    WellFormedRawOp (.int w) scrutOp ∧ ValidIdent defLbl ∧
      ∀ c ∈ cases, ValidIdent c.2
  | .ret none => True
  | .ret (some (ty, op)) => ty ≠ .void ∧ WellFormedOp ty op
  | .unreachable => True

/-- Well-formedness of a `PhiNode`. -/
def WellFormedPhi (p : PhiNode) : Prop :=
  ValidIdent p.dst ∧ p.incomings ≠ [] ∧
    ∀ arm ∈ p.incomings, WellFormedOp p.ty arm.1 ∧ ValidIdent arm.2

/-- Well-formedness of an `LLVMBlock`. -/
def WellFormedBlock (b : LLVMBlock) : Prop :=
  ValidIdent b.label ∧
    (∀ p ∈ b.phis, WellFormedPhi p) ∧
    (∀ ins ∈ b.body, WellFormedInstr ins) ∧
    WellFormedTerm b.term

/-- Well-formedness of an `LLVMParam`. -/
def WellFormedParam (p : LLVMParam) : Prop :=
  ValidIdent p.name

/-- Well-formedness of an `LLVMFn`. -/
def WellFormedFn (fn : LLVMFn) : Prop :=
  ValidIdent fn.name ∧
    (∀ p ∈ fn.params, WellFormedParam p) ∧
    fn.blocks ≠ [] ∧
    (∀ b ∈ fn.blocks, WellFormedBlock b) ∧
    decide (fn.retExtAttr = none ∨ fn.retExtAttr = some .zeroext ∨ fn.retExtAttr = some .signext) = true

/-- Well-formedness of an `LLVMGlobal`. -/
def WellFormedGlobal (g : LLVMGlobal) : Prop :=
  ValidIdent g.name ∧ ValidAlign g.align ∧
    (match g.init with
     | none => g.linkage = .external
     | some op => WellFormedOp g.ty op)

/-- Return and parameter extension attributes the printer/parser roundtrip carries on an
    external declaration: only `zeroext`/`signext`, with all-`none` params normalized to `[]`. -/
def KnownExtAttrs (e : LLVMExtern) : Prop :=
  decide (e.retExtAttr = none ∨ e.retExtAttr = some .zeroext ∨ e.retExtAttr = some .signext) = true ∧
    decide (∀ a ∈ e.paramExtAttrs, a = none ∨ a = some .zeroext ∨ a = some .signext) = true ∧
    decide (¬ e.paramExtAttrs.all (fun a => a.isNone) ∨ e.paramExtAttrs = []) = true ∧
    decide (e.paramExtAttrs = [] ∨ e.paramExtAttrs.length = e.paramTys.length) = true

/-- Well-formedness of an `LLVMExtern`. -/
def WellFormedExtern (e : LLVMExtern) : Prop :=
  ValidIdent e.name ∧ KnownExtAttrs e

/-- Top-level `LLVMAst.WellFormed` predicate for Spec Card L4-2 (`ppModule_roundtrip`). -/
def WellFormed (m : LLVMModule) : Prop :=
  ValidHeaderStr m.dataLayout ∧
    ValidHeaderStr m.triple ∧
    (∀ g ∈ m.globals, WellFormedGlobal g) ∧
    (∀ e ∈ m.externs, WellFormedExtern e) ∧
    (∀ fn ∈ m.fns, WellFormedFn fn)

/-! ## 2. Total Character-Stream Parser (`List Char → Option (α × List Char)`) -/

namespace Parse

def parseLit : List Char → List Char → Option (List Char)
  | [], cs => some cs
  | p :: ps, c :: cs => if p == c then parseLit ps cs else none
  | _ :: _, [] => none

def readWhileIdent : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs =>
    if isIdentChar c then
      let (idCs, rest) := readWhileIdent cs
      (c :: idCs, rest)
    else ([], c :: cs)

def parseIdent (cs : List Char) : Option (String × List Char) :=
  match readWhileIdent cs with
  | ([], _) => none
  | (idCs, rest) => some (String.ofList idCs, rest)

def readUntilQuoteOrNL : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs =>
    if c == '"' || c == '\n' then ([], c :: cs)
    else
      let (acc, rest) := readUntilQuoteOrNL cs
      (c :: acc, rest)

def parseHeaderStr (cs : List Char) : Option (String × List Char) :=
  let (acc, rest) := readUntilQuoteOrNL cs
  match rest with
  | '"' :: rest' => some (String.ofList acc, rest')
  | _ => none

def parseNat (cs : List Char) : Option (Nat × List Char) :=
  match cs with
  | c :: _ =>
    if isDigitChar c then some (TargetIR.readDigits 0 cs)
    else none
  | [] => none

def parseHex16Aux : Nat → Nat → List Char → Option (Nat × List Char)
  | 0, acc, cs => some (acc, cs)
  | k + 1, acc, c :: cs =>
    match hexVal? c with
    | some d => parseHex16Aux k (acc * 16 + d) cs
    | none => none
  | _ + 1, _, [] => none

def parseHex64 (cs : List Char) : Option (BitVec 64 × List Char) :=
  match cs with
  | '0' :: 'x' :: rest =>
    match parseHex16Aux 16 0 rest with
    | some (n, rest') => some (BitVec.ofNat 64 n, rest')
    | none => none
  | _ => none

def parseIntWidth : List Char → Option (IntWidth × List Char)
  | 'i' :: '1' :: '2' :: '8' :: rest => some (.i128, rest)
  | 'i' :: '2' :: '5' :: '6' :: rest => some (.i256, rest)
  | 'i' :: '5' :: '1' :: '2' :: rest => some (.i512, rest)
  | 'i' :: '1' :: '6' :: rest => some (.i16, rest)
  | 'i' :: '3' :: '2' :: rest => some (.i32, rest)
  | 'i' :: '6' :: '4' :: rest => some (.i64, rest)
  | 'i' :: '8' :: rest => some (.i8, rest)
  | 'i' :: '1' :: rest => some (.i1, rest)
  | _ => none

def parseFloatWidth : List Char → Option (FloatWidth × List Char)
  | 'f' :: 'l' :: 'o' :: 'a' :: 't' :: rest => some (.f32, rest)
  | 'd' :: 'o' :: 'u' :: 'b' :: 'l' :: 'e' :: rest => some (.f64, rest)
  | _ => none

def parsePtrAddrSpace : List Char → Option (AddrSpace × List Char)
  | 'p' :: 't' :: 'r' :: ' ' :: 'a' :: 'd' :: 'd' :: 'r' :: 's' :: 'p' :: 'a' :: 'c' :: 'e' :: '(' :: cs =>
    match TargetIR.readDigits 0 cs with
    | (as_, ')' :: rest) => some (as_, rest)
    | _ => none
  | 'p' :: 't' :: 'r' :: rest => some (0, rest)
  | _ => none

/-- Fuel tried first by `parseTypeFull`: enough for every type nested ≤ 64 deep,
and O(1) to set up (no `cs.length` walk over the rest of the module per type). -/
def parseTypeFastFuel : Nat := 64

/-- Parse a type. Tries the constant fuel `parseTypeFastFuel` first and only falls
back to the length-bounded fuel when that fails; by `parseType_fuel_mono` this
never changes a successful result. -/
def parseTypeFull (cs : List Char) : Option (LLVMType × List Char) :=
  match PP.parseType parseTypeFastFuel cs with
  | some r => some r
  | none => PP.parseType (cs.length + 1) cs

def parseOverflowFlags : List Char → OverflowFlags × List Char
  | ' ' :: 'n' :: 's' :: 'w' :: ' ' :: 'n' :: 'u' :: 'w' :: rest => (.nswNuw, rest)
  | ' ' :: 'n' :: 's' :: 'w' :: rest => (.nsw, rest)
  | ' ' :: 'n' :: 'u' :: 'w' :: rest => (.nuw, rest)
  | cs => (.none, cs)

def parseExact : List Char → Bool × List Char
  | ' ' :: 'e' :: 'x' :: 'a' :: 'c' :: 't' :: rest => (true, rest)
  | cs => (false, cs)

def parseVolatile : List Char → Bool × List Char
  | ' ' :: 'v' :: 'o' :: 'l' :: 'a' :: 't' :: 'i' :: 'l' :: 'e' :: rest => (true, rest)
  | cs => (false, cs)

def parseICmp : List Char → Option (ICmpPred × List Char)
  | 'e' :: 'q' :: rest => some (.eq, rest)
  | 'n' :: 'e' :: rest => some (.ne, rest)
  | 'u' :: 'l' :: 't' :: rest => some (.ult, rest)
  | 'u' :: 'l' :: 'e' :: rest => some (.ule, rest)
  | 'u' :: 'g' :: 't' :: rest => some (.ugt, rest)
  | 'u' :: 'g' :: 'e' :: rest => some (.uge, rest)
  | 's' :: 'l' :: 't' :: rest => some (.slt, rest)
  | 's' :: 'l' :: 'e' :: rest => some (.sle, rest)
  | 's' :: 'g' :: 't' :: rest => some (.sgt, rest)
  | 's' :: 'g' :: 'e' :: rest => some (.sge, rest)
  | _ => none

def parseFCmp : List Char → Option (FCmpPred × List Char)
  | 'o' :: 'e' :: 'q' :: rest => some (.oeq, rest)
  | 'o' :: 'n' :: 'e' :: rest => some (.one, rest)
  | 'o' :: 'l' :: 't' :: rest => some (.olt, rest)
  | 'o' :: 'l' :: 'e' :: rest => some (.ole, rest)
  | 'o' :: 'g' :: 't' :: rest => some (.ogt, rest)
  | 'o' :: 'g' :: 'e' :: rest => some (.oge, rest)
  | 'o' :: 'r' :: 'd' :: rest => some (.ord, rest)
  | 'u' :: 'n' :: 'o' :: rest => some (.uno, rest)
  | 'u' :: 'e' :: 'q' :: rest => some (.ueq, rest)
  | 'u' :: 'n' :: 'e' :: rest => some (.une, rest)
  | 'u' :: 'l' :: 't' :: rest => some (.ult, rest)
  | 'u' :: 'l' :: 'e' :: rest => some (.ule, rest)
  | 'u' :: 'g' :: 't' :: rest => some (.ugt, rest)
  | 'u' :: 'g' :: 'e' :: rest => some (.uge, rest)
  | 't' :: 'r' :: 'u' :: 'e' :: rest => some (.true_, rest)
  | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => some (.false_, rest)
  | _ => none

def parseRMW : List Char → Option (AtomicRMWOp × List Char)
  | 'a' :: 'd' :: 'd' :: rest => some (.add, rest)
  | 's' :: 'u' :: 'b' :: rest => some (.sub, rest)
  | 'a' :: 'n' :: 'd' :: rest => some (.and_, rest)
  | 'o' :: 'r' :: rest => some (.or_, rest)
  | 'x' :: 'o' :: 'r' :: rest => some (.xor, rest)
  | 'n' :: 'a' :: 'n' :: 'd' :: rest => some (.nand, rest)
  | 'm' :: 'a' :: 'x' :: rest => some (.max, rest)
  | 'm' :: 'i' :: 'n' :: rest => some (.min, rest)
  | 'u' :: 'm' :: 'a' :: 'x' :: rest => some (.umax, rest)
  | 'u' :: 'm' :: 'i' :: 'n' :: rest => some (.umin, rest)
  | 'x' :: 'c' :: 'h' :: 'g' :: rest => some (.xchg, rest)
  | _ => none

def parseOrdering : List Char → Option (AtomicOrdering × List Char)
  | 'm' :: 'o' :: 'n' :: 'o' :: 't' :: 'o' :: 'n' :: 'i' :: 'c' :: rest => some (.monotonic, rest)
  | 'a' :: 'c' :: 'q' :: 'u' :: 'i' :: 'r' :: 'e' :: rest => some (.acquire, rest)
  | 'r' :: 'e' :: 'l' :: 'e' :: 'a' :: 's' :: 'e' :: rest => some (.release, rest)
  | 'a' :: 'c' :: 'q' :: '_' :: 'r' :: 'e' :: 'l' :: rest => some (.acqRel, rest)
  | 's' :: 'e' :: 'q' :: '_' :: 'c' :: 's' :: 't' :: rest => some (.seqCst, rest)
  | _ => none

def parseCC : List Char → Option (CallingConv × List Char)
  | 'c' :: 'c' :: 'c' :: rest => some (.ccc, rest)
  | 'f' :: 'a' :: 's' :: 't' :: 'c' :: 'c' :: rest => some (.fastcc, rest)
  | 'c' :: 'o' :: 'l' :: 'd' :: 'c' :: 'c' :: rest => some (.coldcc, rest)
  | 'a' :: 'm' :: 'd' :: 'g' :: 'p' :: 'u' :: '_' :: 'k' :: 'e' :: 'r' :: 'n' :: 'e' :: 'l' :: rest =>
    some (.amdgpu_kernel, rest)
  | _ => none

def parseCallCC : List Char → CallingConv × List Char
  | 'f' :: 'a' :: 's' :: 't' :: 'c' :: 'c' :: ' ' :: rest => (.fastcc, rest)
  | 'c' :: 'o' :: 'l' :: 'd' :: 'c' :: 'c' :: ' ' :: rest => (.coldcc, rest)
  | 'a' :: 'm' :: 'd' :: 'g' :: 'p' :: 'u' :: '_' :: 'k' :: 'e' :: 'r' :: 'n' :: 'e' :: 'l' :: ' ' :: rest =>
    (.amdgpu_kernel, rest)
  | cs => (.ccc, cs)

def parseAttr : List Char → Option (ParamAttr × List Char)
  | 'z' :: 'e' :: 'r' :: 'o' :: 'e' :: 'x' :: 't' :: rest => some (.zeroext, rest)
  | 's' :: 'i' :: 'g' :: 'n' :: 'e' :: 'x' :: 't' :: rest => some (.signext, rest)
  | 'n' :: 'o' :: 'a' :: 'l' :: 'i' :: 'a' :: 's' :: rest => some (.noalias, rest)
  | 'n' :: 'o' :: 'u' :: 'n' :: 'd' :: 'e' :: 'f' :: rest => some (.noundef, rest)
  | 'r' :: 'e' :: 'a' :: 'd' :: 'o' :: 'n' :: 'l' :: 'y' :: rest => some (.readonly, rest)
  | 'w' :: 'r' :: 'i' :: 't' :: 'e' :: 'o' :: 'n' :: 'l' :: 'y' :: rest => some (.writeonly, rest)
  | 'n' :: 'o' :: 'c' :: 'a' :: 'p' :: 't' :: 'u' :: 'r' :: 'e' :: rest => some (.nocapture, rest)
  | _ => none

def parseAlign : List Char → Nat × List Char
  | ',' :: ' ' :: 'a' :: 'l' :: 'i' :: 'g' :: 'n' :: ' ' :: rest =>
    match parseNat rest with
    | some (n, rest') => (n, rest')
    | none => (0, ',' :: ' ' :: 'a' :: 'l' :: 'i' :: 'g' :: 'n' :: ' ' :: rest)
  | cs => (0, cs)

def parseOp (ty : LLVMType) : List Char → Option (Operand × List Char)
  | '%' :: rest =>
    match parseIdent rest with
    | some (r, rest') => some (.reg r, rest')
    | none => none
  | '@' :: rest =>
    match parseIdent rest with
    | some (g, rest') => some (.global g, rest')
    | none => none
  | 'n' :: 'u' :: 'l' :: 'l' :: rest => some (.constNull, rest)
  | 'u' :: 'n' :: 'd' :: 'e' :: 'f' :: rest => some (.constUndef, rest)
  | 'z' :: 'e' :: 'r' :: 'o' :: 'i' :: 'n' :: 'i' :: 't' :: 'i' :: 'a' :: 'l' :: 'i' :: 'z' :: 'e' :: 'r' :: rest =>
    some (.constZero, rest)
  | 'p' :: 'o' :: 'i' :: 's' :: 'o' :: 'n' :: rest => some (.poison, rest)
  | cs =>
    match ty with
    | .float .f64 =>
      match parseHex64 cs with
      | some (bv, rest') => some (.constFloat .f64 bv, rest')
      | none => none
    | .int w =>
      match parseNat cs with
      | some (n, rest') => some (.constInt w (BitVec.ofNat w.bits n), rest')
      | none => none
    | _ => none

def parseTypedOp (cs : List Char) : Option ((LLVMType × Operand) × List Char) := do
  let (ty, cs1) ← parseTypeFull cs
  let cs2 ← parseLit [' '] cs1
  let (op, cs3) ← parseOp ty cs2
  some ((ty, op), cs3)

def parseExtAttrPrefix : List Char → Option ParamAttr × List Char
  | 'z' :: 'e' :: 'r' :: 'o' :: 'e' :: 'x' :: 't' :: ' ' :: rest => (some .zeroext, rest)
  | 's' :: 'i' :: 'g' :: 'n' :: 'e' :: 'x' :: 't' :: ' ' :: rest => (some .signext, rest)
  | cs => (none, cs)

def parseExtAttrSuffix : List Char → Option ParamAttr × List Char
  | ' ' :: 'z' :: 'e' :: 'r' :: 'o' :: 'e' :: 'x' :: 't' :: rest => (some .zeroext, rest)
  | ' ' :: 's' :: 'i' :: 'g' :: 'n' :: 'e' :: 'x' :: 't' :: rest => (some .signext, rest)
  | cs => (none, cs)

/-- Call argument `<ty>[ zeroext| signext] <op>` with its optional ABI extension attribute. -/
def parseCallArg (cs : List Char) : Option ((LLVMType × Operand) × Option ParamAttr × List Char) := do
  let (ty, r0) ← parseTypeFull cs
  let (a, r1) := parseExtAttrSuffix r0
  let r2 ← parseLit [' '] r1
  let (op, r3) ← parseOp ty r2
  some ((ty, op), a, r3)

def parseGepIdxs : Nat → List Char → Option (List (IntWidth × Operand) × List Char)
  | 0, cs => some ([], cs)
  | fuel + 1, ',' :: ' ' :: rest => do
    let (w, r1) ← parseIntWidth rest
    let r2 ← parseLit [' '] r1
    let (op, r3) ← parseOp (.int w) r2
    let (more, r4) ← parseGepIdxs fuel r3
    some ((w, op) :: more, r4)
  | _ + 1, cs => some ([], cs)

def parseCallArgsAux : Nat → List Char →
    Option ((List (LLVMType × Operand) × List (Option ParamAttr)) × List Char)
  | 0, _ => none
  | _ + 1, ')' :: rest => some (([], []), rest)
  | fuel + 1, cs => do
    let (arg, a, r1) ← parseCallArg cs
    match r1 with
    | ')' :: rest => some (([arg], [a]), rest)
    | ',' :: ' ' :: rest =>
      let (q, r2) ← parseCallArgsAux fuel rest
      some ((arg :: q.1, a :: q.2), r2)
    | _ => none

def parseCallRest (dst? : Option RegName) (cs : List Char) : Option (LLVMInstr × List Char) := do
  let (cc, r1) := parseCallCC cs
  let (retExtAttr, r1b) := parseExtAttrPrefix r1
  let (retTy, r2) ← parseTypeFull r1b
  let r3 ← parseLit [' ', '@'] r2
  let (callee, r4) ← parseIdent r3
  let r5 ← parseLit ['('] r4
  let (q, r6) ← parseCallArgsAux (r5.length + 1) r5
  let pa := if q.1.isEmpty then [] else if q.2.all (fun a => a.isNone) then [] else q.2
  some (.call dst? retTy callee q.1 cc retExtAttr pa, r6)

def parseMaskItems : Nat → List Char → Option (List Nat × List Char)
  | 0, _ => none
  | _ + 1, '>' :: rest => some ([], rest)
  | fuel + 1, cs => do
    let r1 ← parseLit ['i', '3', '2', ' '] cs
    let (n, r2) ← parseNat r1
    match r2 with
    | '>' :: rest => some ([n], rest)
    | ',' :: ' ' :: rest =>
      let (more, r3) ← parseMaskItems fuel rest
      some (n :: more, r3)
    | _ => none

def parseNatTail : Nat → List Char → Option (List Nat × List Char)
  | 0, cs => some ([], cs)
  | fuel + 1, ',' :: ' ' :: rest => do
    let (n, r1) ← parseNat rest
    let (more, r2) ← parseNatTail fuel r1
    some (n :: more, r2)
  | _ + 1, cs => some ([], cs)

/-- Operand at `<N x iW>` in the proved fragment: a plain operand (register, global,
    `zeroinitializer`, `poison`). -/
def parseVecOperand (n : Nat) (w : IntWidth) (cs : List Char) :
    Option (Operand × List Char) :=
  parseOp (.vec n (.int w)) cs

def parseVecShiftInt (_op : VBinOp) (_dst : RegName) (mk : Nat → IntWidth → Operand → Operand → LLVMInstr)
    (cs : List Char) : Option (LLVMInstr × List Char) := do
  let r1 ← parseLit [' '] cs
  let (vty, r2) ← parseTypeFull r1
  match vty with
  | .vec n (.int w) =>
    let r3 ← parseLit [' '] r2
    let (a, r4) ← parseVecOperand n w r3
    let r5 ← parseLit [',', ' '] r4
    let (b, r6) ← parseVecOperand n w r5
    some (mk n w a b, r6)
  | _ => none

def parseVecBinInt (op : VBinOp) (dst : RegName) (scalar : Option (LLVMInstr × List Char))
    (cs : List Char) : Option (LLVMInstr × List Char) :=
  match scalar with
  | some r => some r
  | none => parseVecShiftInt op dst (.vbin dst op) cs

def parseBinInt (mk : OverflowFlags → IntWidth → Operand → Operand → LLVMInstr)
    (cs : List Char) : Option (LLVMInstr × List Char) := do
  let (fl, r1) := parseOverflowFlags cs
  let r2 ← parseLit [' '] r1
  let (w, r3) ← parseIntWidth r2
  let r4 ← parseLit [' '] r3
  let (a, r5) ← parseOp (.int w) r4
  let r6 ← parseLit [',', ' '] r5
  let (b, r7) ← parseOp (.int w) r6
  some (mk fl w a b, r7)

def parseExactBinInt (mk : Bool → IntWidth → Operand → Operand → LLVMInstr)
    (cs : List Char) : Option (LLVMInstr × List Char) := do
  let (ex, r1) := parseExact cs
  let r2 ← parseLit [' '] r1
  let (w, r3) ← parseIntWidth r2
  let r4 ← parseLit [' '] r3
  let (a, r5) ← parseOp (.int w) r4
  let r6 ← parseLit [',', ' '] r5
  let (b, r7) ← parseOp (.int w) r6
  some (mk ex w a b, r7)

def parsePlainBinInt (mk : IntWidth → Operand → Operand → LLVMInstr)
    (cs : List Char) : Option (LLVMInstr × List Char) := do
  let r1 ← parseLit [' '] cs
  let (w, r2) ← parseIntWidth r1
  let r3 ← parseLit [' '] r2
  let (a, r4) ← parseOp (.int w) r3
  let r5 ← parseLit [',', ' '] r4
  let (b, r6) ← parseOp (.int w) r5
  some (mk w a b, r6)

def parseFloatBin (mk : FloatWidth → Operand → Operand → LLVMInstr)
    (cs : List Char) : Option (LLVMInstr × List Char) := do
  let r1 ← parseLit [' '] cs
  let (fw, r2) ← parseFloatWidth r1
  let r3 ← parseLit [' '] r2
  let (a, r4) ← parseOp (.float fw) r3
  let r5 ← parseLit [',', ' '] r4
  let (b, r6) ← parseOp (.float fw) r5
  some (mk fw a b, r6)

def parseIntCast (mk : IntWidth → Operand → IntWidth → LLVMInstr)
    (cs : List Char) : Option (LLVMInstr × List Char) := do
  let r1 ← parseLit [' '] cs
  let (sw, r2) ← parseIntWidth r1
  let r3 ← parseLit [' '] r2
  let (op, r4) ← parseOp (.int sw) r3
  let r5 ← parseLit [' ', 't', 'o', ' '] r4
  let (dw, r6) ← parseIntWidth r5
  some (mk sw op dw, r6)

def parseDstInstrRhs (dst : RegName) (cs : List Char) : Option (LLVMInstr × List Char) :=
  match cs with
  | 'a' :: 'l' :: 'l' :: 'o' :: 'c' :: 'a' :: ' ' :: rest => do
    let (ty, r1) ← parseTypeFull rest
    let (al, r2) := parseAlign r1
    some (.alloca dst ty al, r2)
  | 'l' :: 'o' :: 'a' :: 'd' :: rest => do
    let (vol, r1) := parseVolatile rest
    let r2 ← parseLit [' '] r1
    let (ty, r3) ← parseTypeFull r2
    let r4 ← parseLit [',', ' '] r3
    let (as_, r5) ← parsePtrAddrSpace r4
    let r6 ← parseLit [' '] r5
    let (ptrOp, r7) ← parseOp (.ptr as_) r6
    let (al, r8) := parseAlign r7
    some (.load dst vol ty ptrOp al as_, r8)
  | 'a' :: 'd' :: 'd' :: rest => parseVecBinInt .add dst (parseBinInt (.add dst) rest) rest
  | 's' :: 'u' :: 'b' :: rest => parseVecBinInt .sub dst (parseBinInt (.sub dst) rest) rest
  | 'm' :: 'u' :: 'l' :: rest => parseVecBinInt .mul dst (parseBinInt (.mul dst) rest) rest
  | 'u' :: 'd' :: 'i' :: 'v' :: rest => parseExactBinInt (.udiv dst) rest
  | 's' :: 'd' :: 'i' :: 'v' :: rest => parseExactBinInt (.sdiv dst) rest
  | 'u' :: 'r' :: 'e' :: 'm' :: rest => parsePlainBinInt (.urem dst) rest
  | 's' :: 'r' :: 'e' :: 'm' :: rest => parsePlainBinInt (.srem dst) rest
  | 'a' :: 'n' :: 'd' :: rest => parseVecBinInt .and_ dst (parsePlainBinInt (.and_ dst) rest) rest
  | 'o' :: 'r' :: rest => parseVecBinInt .or_ dst (parsePlainBinInt (.or_ dst) rest) rest
  | 'x' :: 'o' :: 'r' :: rest => parseVecBinInt .xor dst (parsePlainBinInt (.xor dst) rest) rest
  | 's' :: 'h' :: 'l' :: rest => parseVecBinInt .shl dst (parseBinInt (.shl dst) rest) rest
  | 'l' :: 's' :: 'h' :: 'r' :: rest => parseVecBinInt .lshr dst (parseExactBinInt (.lshr dst) rest) rest
  | 'a' :: 's' :: 'h' :: 'r' :: rest => parseVecBinInt .ashr dst (parseExactBinInt (.ashr dst) rest) rest
  | 'i' :: 'c' :: 'm' :: 'p' :: ' ' :: rest => do
    let (pred, r1) ← parseICmp rest
    let r2 ← parseLit [' '] r1
    let (ty, r3) ← parseTypeFull r2
    let r4 ← parseLit [' '] r3
    let (a, r5) ← parseOp ty r4
    let r6 ← parseLit [',', ' '] r5
    let (b, r7) ← parseOp ty r6
    some (.icmp dst pred ty a b, r7)
  | 'f' :: 'a' :: 'd' :: 'd' :: rest => parseFloatBin (.fadd dst) rest
  | 'f' :: 's' :: 'u' :: 'b' :: rest => parseFloatBin (.fsub dst) rest
  | 'f' :: 'm' :: 'u' :: 'l' :: rest => parseFloatBin (.fmul dst) rest
  | 'f' :: 'd' :: 'i' :: 'v' :: rest => parseFloatBin (.fdiv dst) rest
  | 'f' :: 'c' :: 'm' :: 'p' :: ' ' :: rest => do
    let (pred, r1) ← parseFCmp rest
    let r2 ← parseLit [' '] r1
    let (fw, r3) ← parseFloatWidth r2
    let r4 ← parseLit [' '] r3
    let (a, r5) ← parseOp (.float fw) r4
    let r6 ← parseLit [',', ' '] r5
    let (b, r7) ← parseOp (.float fw) r6
    some (.fcmp dst pred fw a b, r7)
  | 'z' :: 'e' :: 'x' :: 't' :: rest => parseIntCast (.zext dst) rest
  | 's' :: 'e' :: 'x' :: 't' :: rest => parseIntCast (.sext dst) rest
  | 't' :: 'r' :: 'u' :: 'n' :: 'c' :: rest => parseIntCast (.trunc dst) rest
  | 'b' :: 'i' :: 't' :: 'c' :: 'a' :: 's' :: 't' :: ' ' :: rest => do
    let ((srcTy, op), r1) ← parseTypedOp rest
    let r2 ← parseLit [' ', 't', 'o', ' '] r1
    let (dstTy, r3) ← parseTypeFull r2
    some (.bitcast dst srcTy op dstTy, r3)
  | 'i' :: 'n' :: 't' :: 't' :: 'o' :: 'p' :: 't' :: 'r' :: ' ' :: rest => do
    let (sw, r1) ← parseIntWidth rest
    let r2 ← parseLit [' '] r1
    let (op, r3) ← parseOp (.int sw) r2
    let r4 ← parseLit [' ', 't', 'o', ' '] r3
    let (as_, r5) ← parsePtrAddrSpace r4
    some (.inttoptr dst sw op as_, r5)
  | 'p' :: 't' :: 'r' :: 't' :: 'o' :: 'i' :: 'n' :: 't' :: ' ' :: rest => do
    let (as_, r1) ← parsePtrAddrSpace rest
    let r2 ← parseLit [' '] r1
    let (op, r3) ← parseOp (.ptr as_) r2
    let r4 ← parseLit [' ', 't', 'o', ' '] r3
    let (dw, r5) ← parseIntWidth r4
    some (.ptrtoint dst as_ op dw, r5)
  | 'g' :: 'e' :: 't' :: 'e' :: 'l' :: 'e' :: 'm' :: 'e' :: 'n' :: 't' :: 'p' :: 't' :: 'r' :: rest => do
    let (inb, r1) := match rest with
      | ' ' :: 'i' :: 'n' :: 'b' :: 'o' :: 'u' :: 'n' :: 'd' :: 's' :: r => (true, r)
      | r => (false, r)
    let r2 ← parseLit [' '] r1
    let (ty, r3) ← parseTypeFull r2
    let r4 ← parseLit [',', ' '] r3
    let (as_, r5) ← parsePtrAddrSpace r4
    let r6 ← parseLit [' '] r5
    let (baseOp, r7) ← parseOp (.ptr as_) r6
    let (idxs, r8) ← parseGepIdxs (r7.length + 1) r7
    some (.getelementptr dst inb ty baseOp idxs as_, r8)
  | 's' :: 'e' :: 'l' :: 'e' :: 'c' :: 't' :: ' ' :: 'i' :: '1' :: ' ' :: rest => do
    let (condOp, r1) ← parseOp (.int .i1) rest
    let r2 ← parseLit [',', ' '] r1
    let ((ty, tOp), r3) ← parseTypedOp r2
    let r4 ← parseLit [',', ' '] r3
    let ((ty2, eOp), r5) ← parseTypedOp r4
    if ty == ty2 then some (.select dst condOp ty tOp eOp, r5) else none
  | 'c' :: 'a' :: 'l' :: 'l' :: ' ' :: rest => parseCallRest (some dst) rest
  | 'a' :: 't' :: 'o' :: 'm' :: 'i' :: 'c' :: 'r' :: 'm' :: 'w' :: ' ' :: rest => do
    let (rmw, r1) ← parseRMW rest
    let r2 ← parseLit [' '] r1
    let (as_, r3) ← parsePtrAddrSpace r2
    let r4 ← parseLit [' '] r3
    let (ptrOp, r5) ← parseOp (.ptr as_) r4
    let r6 ← parseLit [',', ' '] r5
    let ((ty, valOp), r7) ← parseTypedOp r6
    let r8 ← parseLit [' '] r7
    let (ord, r9) ← parseOrdering r8
    let (al, r10) := parseAlign r9
    some (.atomicrmw dst rmw ptrOp ty valOp ord al as_, r10)
  | 'i' :: 'n' :: 's' :: 'e' :: 'r' :: 't' :: 'e' :: 'l' :: 'e' :: 'm' :: 'e' :: 'n' :: 't' :: ' ' :: rest => do
    let ((vty, vecOp), r1) ← parseTypedOp rest
    match vty with
    | .vec n et =>
      let r2 ← parseLit [',', ' '] r1
      let ((et2, elemOp), r3) ← parseTypedOp r2
      if et == et2 then
        let r4 ← parseLit [',', ' '] r3
        let (idxW, r5) ← parseIntWidth r4
        let r6 ← parseLit [' '] r5
        let (idxOp, r7) ← parseOp (.int idxW) r6
        some (.insertelement dst n et vecOp elemOp idxW idxOp, r7)
      else none
    | _ => none
  | 'e' :: 'x' :: 't' :: 'r' :: 'a' :: 'c' :: 't' :: 'e' :: 'l' :: 'e' :: 'm' :: 'e' :: 'n' :: 't' :: ' ' :: rest => do
    let ((vty, vecOp), r1) ← parseTypedOp rest
    match vty with
    | .vec n et =>
      let r2 ← parseLit [',', ' '] r1
      let (idxW, r3) ← parseIntWidth r2
      let r4 ← parseLit [' '] r3
      let (idxOp, r5) ← parseOp (.int idxW) r4
      some (.extractelement dst n et vecOp idxW idxOp, r5)
    | _ => none
  | 's' :: 'h' :: 'u' :: 'f' :: 'f' :: 'l' :: 'e' :: 'v' :: 'e' :: 'c' :: 't' :: 'o' :: 'r' :: ' ' :: rest => do
    let ((vtyA, aOp), r1) ← parseTypedOp rest
    let r2 ← parseLit [',', ' '] r1
    let ((vtyB, bOp), r3) ← parseTypedOp r2
    match vtyA, vtyB with
    | .vec n et, .vec m et2 =>
      if et == et2 then
        let r4 ← parseLit [',', ' ', '<'] r3
        let (k, r5) ← parseNat r4
        let r6 ← parseLit [' ', 'x', ' ', 'i', '3', '2', '>', ' ', '<'] r5
        let (mask, r7) ← parseMaskItems (r6.length + 1) r6
        if mask.length == k then
          some (.shufflevector dst n m et aOp bOp mask, r7)
        else none
      else none
    | _, _ => none
  | 'i' :: 'n' :: 's' :: 'e' :: 'r' :: 't' :: 'v' :: 'a' :: 'l' :: 'u' :: 'e' :: ' ' :: rest => do
    let ((ty, aggOp), r1) ← parseTypedOp rest
    let r2 ← parseLit [',', ' '] r1
    let ((elemTy, elemOp), r3) ← parseTypedOp r2
    let (idxs, r4) ← parseNatTail (r3.length + 1) r3
    some (.insertvalue dst ty aggOp elemTy elemOp idxs, r4)
  | 'e' :: 'x' :: 't' :: 'r' :: 'a' :: 'c' :: 't' :: 'v' :: 'a' :: 'l' :: 'u' :: 'e' :: ' ' :: rest => do
    let ((ty, aggOp), r1) ← parseTypedOp rest
    let (idxs, r2) ← parseNatTail (r1.length + 1) r1
    some (.extractvalue dst ty aggOp idxs, r2)
  | _ => none

def parseInstr (cs : List Char) : Option (LLVMInstr × List Char) :=
  match cs with
  | 's' :: 't' :: 'o' :: 'r' :: 'e' :: rest => do
    let (vol, r1) := parseVolatile rest
    let r2 ← parseLit [' '] r1
    let ((ty, valOp), r3) ← parseTypedOp r2
    let r4 ← parseLit [',', ' '] r3
    let (as_, r5) ← parsePtrAddrSpace r4
    let r6 ← parseLit [' '] r5
    let (ptrOp, r7) ← parseOp (.ptr as_) r6
    let (al, r8) := parseAlign r7
    some (.store vol ty valOp ptrOp al as_, r8)
  | 'c' :: 'a' :: 'l' :: 'l' :: ' ' :: rest => parseCallRest none rest
  | '%' :: rest => do
    let (dst, r1) ← parseIdent rest
    let r2 ← parseLit [' ', '=', ' '] r1
    parseDstInstrRhs dst r2
  | _ => none

def parsePhiArmsAux (ty : LLVMType) : Nat → List Char → Option (List (Operand × BlockLabel) × List Char)
  | 0, _ => none
  | fuel + 1, cs => do
    let r1 ← parseLit ['[', ' '] cs
    let (op, r2) ← parseOp ty r1
    let r3 ← parseLit [',', ' ', '%'] r2
    let (lbl, r4) ← parseIdent r3
    let r5 ← parseLit [' ', ']'] r4
    match r5 with
    | ',' :: ' ' :: rest =>
      let (more, r6) ← parsePhiArmsAux ty fuel rest
      some ((op, lbl) :: more, r6)
    | _ => some ([(op, lbl)], r5)

def parsePhi (cs : List Char) : Option (PhiNode × List Char) := do
  let r1 ← parseLit ['%'] cs
  let (dst, r2) ← parseIdent r1
  let r3 ← parseLit [' ', '=', ' ', 'p', 'h', 'i', ' '] r2
  let (ty, r4) ← parseTypeFull r3
  let r5 ← parseLit [' '] r4
  let (arms, r6) ← parsePhiArmsAux ty (r5.length + 1) r5
  some ({ dst, ty, incomings := arms }, r6)

def parseSwitchCasesAux (w : IntWidth) : Nat → List Char → Option (List (BitVec w.bits × BlockLabel) × List Char)
  | 0, _ => none
  | _ + 1, '\n' :: ' ' :: ' ' :: ']' :: rest => some ([], rest)
  | fuel + 1, cs => do
    let r1 ← parseLit [' ', ' ', ' ', ' '] cs
    let (w2, r2) ← parseIntWidth r1
    if w2 == w then
      let r3 ← parseLit [' '] r2
      let (k, r4) ← parseNat r3
      let r5 ← parseLit [',', ' ', 'l', 'a', 'b', 'e', 'l', ' ', '%'] r4
      let (lbl, r6) ← parseIdent r5
      match r6 with
      | '\n' :: ' ' :: ' ' :: ']' :: rest => some ([(BitVec.ofNat w.bits k, lbl)], rest)
      | '\n' :: rest =>
        let (more, r7) ← parseSwitchCasesAux w fuel rest
        some ((BitVec.ofNat w.bits k, lbl) :: more, r7)
      | _ => none
    else none

def parseTerm (cs : List Char) : Option (Terminator × List Char) :=
  match cs with
  | 'b' :: 'r' :: ' ' :: 'l' :: 'a' :: 'b' :: 'e' :: 'l' :: ' ' :: '%' :: rest => do
    let (lbl, r1) ← parseIdent rest
    some (.br lbl, r1)
  | 'b' :: 'r' :: ' ' :: 'i' :: '1' :: ' ' :: rest => do
    let (cOp, r1) ← parseOp (.int .i1) rest
    let r2 ← parseLit [',', ' ', 'l', 'a', 'b', 'e', 'l', ' ', '%'] r1
    let (tLbl, r3) ← parseIdent r2
    let r4 ← parseLit [',', ' ', 'l', 'a', 'b', 'e', 'l', ' ', '%'] r3
    let (eLbl, r5) ← parseIdent r4
    some (.condBr cOp tLbl eLbl, r5)
  | 's' :: 'w' :: 'i' :: 't' :: 'c' :: 'h' :: ' ' :: rest => do
    let (w, r1) ← parseIntWidth rest
    let r2 ← parseLit [' '] r1
    let (scrut, r3) ← parseOp (.int w) r2
    let r4 ← parseLit [',', ' ', 'l', 'a', 'b', 'e', 'l', ' ', '%'] r3
    let (defLbl, r5) ← parseIdent r4
    let r6 ← parseLit [' ', '[', '\n'] r5
    let (cases, r7) ← parseSwitchCasesAux w (r6.length + 1) r6
    some (.switch w scrut defLbl cases, r7)
  | 'r' :: 'e' :: 't' :: ' ' :: 'v' :: 'o' :: 'i' :: 'd' :: rest =>
    some (.ret none, rest)
  | 'r' :: 'e' :: 't' :: ' ' :: rest => do
    let (tv, r1) ← parseTypedOp rest
    some (.ret (some tv), r1)
  | 'u' :: 'n' :: 'r' :: 'e' :: 'a' :: 'c' :: 'h' :: 'a' :: 'b' :: 'l' :: 'e' :: rest =>
    some (.unreachable, rest)
  | _ => none

def parseBlockPhis : Nat → List Char → List PhiNode × List Char
  | 0, cs => ([], cs)
  | fuel + 1, ' ' :: ' ' :: rest =>
    match parsePhi rest with
    | some (p, '\n' :: r1) =>
      let (more, r2) := parseBlockPhis fuel r1
      (p :: more, r2)
    | _ => ([], ' ' :: ' ' :: rest)
  | _ + 1, cs => ([], cs)

def parseBlockBody : Nat → List Char → List LLVMInstr × List Char
  | 0, cs => ([], cs)
  | fuel + 1, ' ' :: ' ' :: rest =>
    match parseInstr rest with
    | some (ins, '\n' :: r1) =>
      let (more, r2) := parseBlockBody fuel r1
      (ins :: more, r2)
    | _ => ([], ' ' :: ' ' :: rest)
  | _ + 1, cs => ([], cs)

def parseBlock (cs : List Char) : Option (LLVMBlock × List Char) := do
  let (lbl, r1) ← parseIdent cs
  let r2 ← parseLit [':', '\n'] r1
  let (phis, r3) := parseBlockPhis (r2.length + 1) r2
  let (body, r4) := parseBlockBody (r3.length + 1) r3
  let r5 ← parseLit [' ', ' '] r4
  let (term, r6) ← parseTerm r5
  some ({ label := lbl, phis, body, term }, r6)

def parseParamAttrs : Nat → List Char → Option (List ParamAttr × List Char)
  | 0, _ => none
  | _ + 1, ' ' :: '%' :: rest => some ([], '%' :: rest)
  | fuel + 1, ' ' :: rest => do
    let (a, r1) ← parseAttr rest
    let (more, r2) ← parseParamAttrs fuel r1
    some (a :: more, r2)
  | _ + 1, _ => none

def parseParam (cs : List Char) : Option (LLVMParam × List Char) := do
  let (ty, r1) ← parseTypeFull cs
  let (attrs, r2) ← parseParamAttrs (r1.length + 1) r1
  let r3 ← parseLit ['%'] r2
  let (name, r4) ← parseIdent r3
  some ({ name, ty, attrs }, r4)

def parseParamsAux : Nat → List Char → Option (List LLVMParam × List Char)
  | 0, _ => none
  | _ + 1, ')' :: rest => some ([], rest)
  | fuel + 1, cs => do
    let (p, r1) ← parseParam cs
    match r1 with
    | ')' :: rest => some ([p], rest)
    | ',' :: ' ' :: rest =>
      let (more, r2) ← parseParamsAux fuel rest
      some (p :: more, r2)
    | _ => none

def parseBlocksAux : Nat → List Char → Option (List LLVMBlock × List Char)
  | 0, _ => none
  | fuel + 1, cs => do
    let (b, r1) ← parseBlock cs
    match r1 with
    | '\n' :: '}' :: rest => some ([b], rest)
    | '\n' :: rest =>
      let (more, r2) ← parseBlocksAux fuel rest
      some (b :: more, r2)
    | _ => none

def parseFn (cs : List Char) : Option (LLVMFn × List Char) := do
  let r1 ← parseLit ['d', 'e', 'f', 'i', 'n', 'e', ' '] cs
  let (cc, r2) ← parseCC r1
  let r2b ← parseLit [' '] r2
  let (retExtAttr, r2c) := parseExtAttrPrefix r2b
  let (retTy, r4) ← parseTypeFull r2c
  let r5 ← parseLit [' ', '@'] r4
  let (name, r6) ← parseIdent r5
  let r7 ← parseLit ['('] r6
  let (params, r8) ← parseParamsAux (r7.length + 1) r7
  let r9 ← parseLit [' ', '{', '\n'] r8
  let (blocks, r10) ← parseBlocksAux (r9.length + 1) r9
  some ({ name, retTy, params, cc, blocks, retExtAttr }, r10)

def parseExternParamTys : Nat → List Char → Option ((List LLVMType × List (Option ParamAttr)) × List Char)
  | 0, _ => none
  | _ + 1, ')' :: rest => some (([], []), rest)
  | fuel + 1, cs => do
    let (ty, r0) ← parseTypeFull cs
    let (a, r1) := parseExtAttrSuffix r0
    match r1 with
    | ')' :: rest => some (([ty], [a]), rest)
    | ',' :: ' ' :: rest =>
      let (q, r2) ← parseExternParamTys fuel rest
      some ((ty :: q.1, a :: q.2), r2)
    | _ => none

def parseExtern (cs : List Char) : Option (LLVMExtern × List Char) := do
  let r1 ← parseLit ['d', 'e', 'c', 'l', 'a', 'r', 'e', ' '] cs
  let (retExtAttr, r1b) := parseExtAttrPrefix r1
  let (retTy, r2) ← parseTypeFull r1b
  let r3 ← parseLit [' ', '@'] r2
  let (name, r4) ← parseIdent r3
  let r5 ← parseLit ['('] r4
  let (q, r6) ← parseExternParamTys (r5.length + 1) r5
  let pa := if q.1.isEmpty then [] else if q.2.all (fun a => a.isNone) then [] else q.2
  some ({ name, retTy, paramTys := q.1, retExtAttr, paramExtAttrs := pa }, r6)

def parseGlobalLinkage : List Char → (Linkage × Bool) × List Char
  | 'e' :: 'x' :: 't' :: 'e' :: 'r' :: 'n' :: 'a' :: 'l' :: ' ' :: rest => ((.external, true), rest)
  | 'p' :: 'r' :: 'i' :: 'v' :: 'a' :: 't' :: 'e' :: ' ' :: rest => ((.private_, false), rest)
  | 'i' :: 'n' :: 't' :: 'e' :: 'r' :: 'n' :: 'a' :: 'l' :: ' ' :: rest => ((.internal, false), rest)
  | 'w' :: 'e' :: 'a' :: 'k' :: '_' :: 'o' :: 'd' :: 'r' :: ' ' :: rest => ((.weakOdr, false), rest)
  | cs => ((.external, false), cs)

def parseGlobal (cs : List Char) : Option (LLVMGlobal × List Char) := do
  let r1 ← parseLit ['@'] cs
  let (name, r2) ← parseIdent r1
  let r3 ← parseLit [' ', '=', ' '] r2
  let ((linkage, isExtNoInit), r4) := parseGlobalLinkage r3
  let (isConstant, r5) ← match r4 with
    | 'c' :: 'o' :: 'n' :: 's' :: 't' :: 'a' :: 'n' :: 't' :: ' ' :: r => some (true, r)
    | 'g' :: 'l' :: 'o' :: 'b' :: 'a' :: 'l' :: ' ' :: r => some (false, r)
    | _ => none
  let (ty, r6) ← parseTypeFull r5
  let (init, r7) ←
    if isExtNoInit then some (none, r6)
    else do
      let ra ← parseLit [' '] r6
      let (op, rb) ← parseOp ty ra
      some (some op, rb)
  let (align, r8) := parseAlign r7
  some ({ name, ty, init, isConstant, linkage, align }, r8)

def parseGlobalsSec : Nat → List Char → Option (List LLVMGlobal × List Char)
  | 0, cs => some ([], cs)
  | fuel + 1, '\n' :: '@' :: rest => do
    let (g, r1) ← parseGlobal ('@' :: rest)
    let (more, r2) ← parseGlobalsSec fuel r1
    some (g :: more, r2)
  | _ + 1, cs => some ([], cs)

def parseExternsSec : Nat → List Char → Option (List LLVMExtern × List Char)
  | 0, cs => some ([], cs)
  | fuel + 1, '\n' :: 'd' :: 'e' :: 'c' :: 'l' :: 'a' :: 'r' :: 'e' :: ' ' :: rest => do
    let (e, r1) ← parseExtern ('d' :: 'e' :: 'c' :: 'l' :: 'a' :: 'r' :: 'e' :: ' ' :: rest)
    let (more, r2) ← parseExternsSec fuel r1
    some (e :: more, r2)
  | _ + 1, cs => some ([], cs)

def parseFnsSec : Nat → List Char → Option (List LLVMFn × List Char)
  | 0, cs => some ([], cs)
  | fuel + 1, '\n' :: 'd' :: 'e' :: 'f' :: 'i' :: 'n' :: 'e' :: ' ' :: rest => do
    let (fn, r1) ← parseFn ('d' :: 'e' :: 'f' :: 'i' :: 'n' :: 'e' :: ' ' :: rest)
    let (more, r2) ← parseFnsSec fuel r1
    some (fn :: more, r2)
  | _ + 1, cs => some ([], cs)

def parseModuleChars (cs : List Char) : Option LLVMModule := do
  let r1 ← parseLit "target datalayout = \"".toList cs
  let (dataLayout, r2) ← parseHeaderStr r1
  let r3 ← parseLit "\ntarget triple = \"".toList r2
  let (triple, r4) ← parseHeaderStr r3
  let (globals, r5) ← parseGlobalsSec (r4.length + 1) r4
  let (externs, r6) ← parseExternsSec (r5.length + 1) r5
  let (fns, r7) ← parseFnsSec (r6.length + 1) r6
  match r7 with
  | [] => some { dataLayout, triple, globals, externs, fns }
  | _ => none

end Parse

/-- Total LLVM module parser inverting `LLVMAst.PP.ppModule` on all `WellFormed` modules. -/
def parseModule (s : String) : Option LLVMModule :=
  Parse.parseModuleChars s.toList

end LeanNative.Backend.LLVMAst
