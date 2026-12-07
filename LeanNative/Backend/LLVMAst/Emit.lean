import LeanNative.Backend.LLVMAst.Syntax
import LeanNative.Backend.LLVMAst.PP

/-!
# Unified Typed-AST LLVM 18 Emission Layer (`LeanNative.Backend.LLVMAst.Emit`)

Provides the single typed-AST emission representation and pretty-printer used by
`LeanNative.Backend.LLVM` so declaration and module emission routes exclusively
through `LLVMAst` + `LLVMAst.PP` with zero ad-hoc IR-text string interpolation
in `LLVM.lean`.

Import discipline: depends ONLY on `LLVMAst.Syntax` and `LLVMAst.PP` (never
imports `LeanNative.Semantics` or `LeanNative.IR`).
-/

namespace LeanNative.Backend.LLVMAst.Emit

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst

/-- Strip a leading `'%'` from an SSA register string to obtain its bare `RegName`. -/
@[simp] def stripPct (s : String) : RegName :=
  if s.startsWith "%" then (s.drop 1).toString else s

/-- Strip a leading `'@'` from a global symbol string to obtain its bare `GlobalSym`. -/
@[simp] def stripAt (s : String) : GlobalSym :=
  if s.startsWith "@" then (s.drop 1).toString else s

/-- Format an `EmitVal` (SSA register, global, or typed literal) as LLVM IR value text. -/
inductive EmitVal where
  | reg      (name : RegName)
  | global   (sym : GlobalSym)
  | nat      (n : Nat)
  | int      (n : Int)
  | intConst (w : IntWidth) (v : BitVec w.bits)
  | bool     (b : Bool)
  | null
  | undef
  | poison
  | zero
  | float0
  deriving Repr, BEq, DecidableEq

/-- Lossless conversion from `LLVMAst.Operand` to `EmitVal`.
    Preserves exact integer width and bitvector value (`intConst w v`) and fails closed
    (`none`) on unsupported float/aggregate operands instead of silently defaulting to `.zero`. -/
@[simp] def EmitVal.ofOperand : Operand → Option EmitVal
  | .reg r => some (.reg r)
  | .global g => some (.global g)
  | .constInt w v => some (.intConst w v)
  | .constNull => some .null
  | .constUndef => some .undef
  | .constZero => some .zero
  | .poison => some .poison
  | .constFloat _ _ | .aggNil | .aggCons _ _ => none

/-- Parse a value token (`%r`, `@g`, `null`, `undef`, `poison`, `zeroinitializer`, `true`, `false`, or decimal literal)
    into an `EmitVal`. -/
@[simp] def EmitVal.ofToken (s : String) : EmitVal :=
  if s.startsWith "%" then .reg (s.drop 1).toString
  else if s.startsWith "@" then .global (s.drop 1).toString
  else if s == "null" then .null
  else if s == "undef" then .undef
  else if s == "poison" then .poison
  else if s == "zeroinitializer" then .zero
  else if s == "true" then .bool true
  else if s == "false" then .bool false
  else if s == "0.0" then .float0
  else match s.toInt? with
    | some i => if i < 0 then .int i else .nat i.toNat
    | none => .reg s

@[simp] def ppEmitVal : EmitVal → String
  | .reg r => "%" ++ r
  | .global g => "@" ++ g
  | .nat n => PP.ppInt n
  | .int i => toString i
  | .intConst _ v => PP.ppInt v.toNat
  | .bool b => if b then "true" else "false"
  | .null => "null"
  | .undef => "undef"
  | .poison => "poison"
  | .zero => "zeroinitializer"
  | .float0 => "0.0"

/-- Typed call argument `(llvmType, optionalParamAttr, value)`. -/
structure CallArg where
  ty   : String
  attr : String := ""
  val  : EmitVal
  deriving Repr, BEq, DecidableEq

@[simp] def ppCallArg (a : CallArg) : String :=
  a.ty ++ " " ++ a.attr ++ ppEmitVal a.val

/-- Typed function parameter `(llvmType, attrs, regName)`. -/
structure FnParam where
  ty    : String
  attrs : String := ""
  name  : RegName
  deriving Repr, BEq, DecidableEq

@[simp] def ppFnParam (p : FnParam) : String :=
  p.ty ++ p.attrs ++ " %" ++ p.name

/-- Typed LLVM 18 IR item emitted into a function body or module.
    Core scalar/CFG instructions embed `LLVMAst.LLVMInstr`, `LLVMAst.Terminator`,
    and `LLVMAst.PhiNode` directly and print through `LLVMAst.PP`. -/
inductive EmitItem where
  /-- Core `LLVMAst.LLVMInstr` printed via the proved `LLVMAst.PP.ppInstr`. -/
  | instr          (i : LLVMInstr)
  /-- Core `LLVMAst.Terminator` printed via the proved `LLVMAst.PP.ppTerm`. -/
  | term           (t : Terminator)
  /-- Core `LLVMAst.PhiNode` printed via the proved `LLVMAst.PP.ppPhi`. -/
  | phi            (p : PhiNode)
  /-- Basic block label (`lbl:`). -/
  | label          (lbl : BlockLabel)
  /-- Unconditional branch with `!llvm.loop !N` metadata (`br label %lbl, !llvm.loop !N`). -/
  | brLoop         (lbl : BlockLabel) (mdId : Nat)
  /-- Comment line (`; msg` or `  ; msg`). -/
  | comment        (indented : Bool) (msg : String)
  /-- Typed `alloca` supporting dynamic aggregate slot types (`{ i64, i256, ... }`). -/
  | allocaTy       (dst : RegName) (ty : String) (align : Nat)
  /-- Typed `load` supporting dynamic aggregate types. -/
  | loadTy         (dst : RegName) (ty : String) (ptr : EmitVal) (align : Nat)
  /-- Typed `store` supporting dynamic aggregate types and `EmitVal` literals. -/
  | storeTy        (ty : String) (val : EmitVal) (ptr : EmitVal) (align : Nat)
  /-- Typed `getelementptr` (with optional `inbounds`). -/
  | gepTy          (dst : RegName) (inbounds : Bool) (ty : String) (base : EmitVal) (idxTy : String) (idx : EmitVal)
  /-- Typed binary op (`add`, `add nuw`, `add nsw`, `sub`, `sub nsw`, `mul`, `mul nuw`, `udiv`, `and`, `or`, `xor`, `shl`, `lshr`, `ashr`). -/
  | binTy          (dst : RegName) (op : String) (ty : String) (a b : EmitVal)
  /-- Typed `icmp` using `LLVMAst.ICmpPred` printed via `LLVMAst.PP.ppICmp`. -/
  | icmpTy         (dst : RegName) (pred : ICmpPred) (ty : String) (a b : EmitVal)
  /-- Typed cast (`trunc`, `zext`, `sext`, `ptrtoint`, `inttoptr`, `bitcast`). -/
  | castTy         (dst : RegName) (op : String) (srcTy : String) (val : EmitVal) (dstTy : String)
  /-- Typed `select`. -/
  | selectTy       (dst : RegName) (cond : EmitVal) (ty : String) (tVal eVal : EmitVal)
  /-- Typed `extractvalue`. -/
  | extractValTy   (dst : RegName) (ty : String) (agg : EmitVal) (idx : Nat)
  /-- Typed `insertvalue`. -/
  | insertValTy    (dst : RegName) (ty : String) (agg : EmitVal) (elemTy : String) (elem : EmitVal) (idx : Nat)
  /-- Typed `insertelement`. -/
  | insertElemTy   (dst : RegName) (vecTy : String) (vec : EmitVal) (elemTy : String) (elem : EmitVal) (idxTy : String) (idx : EmitVal)
  /-- Typed `extractelement`. -/
  | extractElemTy  (dst : RegName) (vecTy : String) (vec : EmitVal) (idxTy : String) (idx : EmitVal)
  /-- Typed `atomicrmw` using `LLVMAst.AtomicRMWOp` & `LLVMAst.AtomicOrdering` printed via `LLVMAst.PP`. -/
  | atomicRmwTy    (dst : RegName) (op : AtomicRMWOp) (ptr : EmitVal) (ty : String) (val : EmitVal) (ord : AtomicOrdering) (align : Nat)
  /-- Typed `phi` with `EmitVal` incoming arms. -/
  | phiTy          (dst : RegName) (ty : String) (arms : List (EmitVal × BlockLabel))
  /-- Typed `call` supporting `tail`, return attributes (`noalias`, `zeroext`, `signext`), and typed `CallArg`s. -/
  | callEx         (dst? : Option RegName) (tail : Bool) (retAttr : String) (retTy : String) (callee : GlobalSym) (args : List CallArg)
  /-- Typed `ret` (`none` → `ret void`, `some (ty, v)` → `ret <ty> <v>`). -/
  | retEx          (val? : Option (String × EmitVal))
  /-- Typed `br i1 <cond>, label %<t>, label %<e>`. -/
  | condBrEx       (cond : EmitVal) (tLbl eLbl : BlockLabel)
  /-- Typed `switch` header/arms/footer. -/
  | switchHeader   (ty : String) (scrut : EmitVal) (defLbl : BlockLabel)
  | switchArm      (ty : String) (tag : Nat) (lbl : BlockLabel)
  | switchClose
  /-- Function definition header & close brace. -/
  | fnHeader       (linkage : String) (retTy : String) (sym : GlobalSym) (params : List FnParam) (fnAttr : String)
  | fnClose
  /-- External declaration (`declare [linkage ]<retTy> @<sym>(<paramTys>)[ <attr>]`). -/
  | externDecl     (linkage : String) (retTy : String) (sym : GlobalSym) (paramTys : List String) (fnAttr : String := "")
  /-- Private constant byte-array global (`@<sym> = private unnamed_addr constant [<len> x i8] c"<bytes>", align 1`). -/
  | constByteGlobal (sym : GlobalSym) (len : Nat) (escapedBytes : String)
  /-- Module header metadata lines (`; ModuleID`, `source_filename`, `target datalayout`, `target triple`). -/
  | moduleHeader   (moduleId sourceFile dataLayout triple : String)
  /-- Attribute group (`attributes #id = { body }`). -/
  | attrGroup      (id : Nat) (body : String)
  /-- Named or numbered metadata node (`lhs = rhs`). -/
  | metadata       (lhs rhs : String)
  /-- Blank separator line. -/
  | blank
  deriving Repr, BEq

@[simp] def ppEmitItem : EmitItem → String
  | .instr i => "  " ++ PP.ppInstr i
  | .term t => "  " ++ PP.ppTerm t
  | .phi p => "  " ++ PP.ppPhi p
  | .label lbl => lbl ++ ":"
  | .brLoop lbl mdId => "  " ++ PP.ppTerm (.br lbl) ++ ", !llvm.loop !" ++ PP.ppInt mdId
  | .comment true msg => "  ; " ++ msg
  | .comment false msg => "; " ++ msg
  | .allocaTy dst ty align =>
    "  %" ++ dst ++ " = alloca " ++ ty ++ PP.ppAlign align
  | .loadTy dst ty ptr align =>
    "  %" ++ dst ++ " = load " ++ ty ++ ", ptr " ++ ppEmitVal ptr ++ PP.ppAlign align
  | .storeTy ty val ptr align =>
    "  store " ++ ty ++ " " ++ ppEmitVal val ++ ", ptr " ++ ppEmitVal ptr ++ PP.ppAlign align
  | .gepTy dst inb ty base idxTy idx =>
    "  %" ++ dst ++ " = getelementptr" ++ (if inb then " inbounds" else "") ++ " " ++ ty ++
      ", ptr " ++ ppEmitVal base ++ ", " ++ idxTy ++ " " ++ ppEmitVal idx
  | .binTy dst op ty a b =>
    "  %" ++ dst ++ " = " ++ op ++ " " ++ ty ++ " " ++ ppEmitVal a ++ ", " ++ ppEmitVal b
  | .icmpTy dst pred ty a b =>
    "  %" ++ dst ++ " = icmp " ++ PP.ppICmp pred ++ " " ++ ty ++ " " ++ ppEmitVal a ++ ", " ++ ppEmitVal b
  | .castTy dst op srcTy val dstTy =>
    "  %" ++ dst ++ " = " ++ op ++ " " ++ srcTy ++ " " ++ ppEmitVal val ++ " to " ++ dstTy
  | .selectTy dst cond ty tVal eVal =>
    "  %" ++ dst ++ " = select i1 " ++ ppEmitVal cond ++ ", " ++ ty ++ " " ++ ppEmitVal tVal ++ ", " ++ ty ++ " " ++ ppEmitVal eVal
  | .extractValTy dst ty agg idx =>
    "  %" ++ dst ++ " = extractvalue " ++ ty ++ " " ++ ppEmitVal agg ++ ", " ++ PP.ppInt idx
  | .insertValTy dst ty agg elemTy elem idx =>
    "  %" ++ dst ++ " = insertvalue " ++ ty ++ " " ++ ppEmitVal agg ++ ", " ++ elemTy ++ " " ++ ppEmitVal elem ++ ", " ++ PP.ppInt idx
  | .insertElemTy dst vecTy vec elemTy elem idxTy idx =>
    "  %" ++ dst ++ " = insertelement " ++ vecTy ++ " " ++ ppEmitVal vec ++ ", " ++ elemTy ++ " " ++ ppEmitVal elem ++ ", " ++ idxTy ++ " " ++ ppEmitVal idx
  | .extractElemTy dst vecTy vec idxTy idx =>
    "  %" ++ dst ++ " = extractelement " ++ vecTy ++ " " ++ ppEmitVal vec ++ ", " ++ idxTy ++ " " ++ ppEmitVal idx
  | .atomicRmwTy dst op ptr ty val ord align =>
    "  %" ++ dst ++ " = atomicrmw " ++ PP.ppRMW op ++ " ptr " ++ ppEmitVal ptr ++ ", " ++
      ty ++ " " ++ ppEmitVal val ++ " " ++ PP.ppOrdering ord ++ PP.ppAlign align
  | .phiTy dst ty arms =>
    let armStr := String.intercalate ", " (arms.map fun (v, l) => "[ " ++ ppEmitVal v ++ ", %" ++ l ++ " ]")
    "  %" ++ dst ++ " = phi " ++ ty ++ " " ++ armStr
  | .callEx dst? tail retAttr retTy callee args =>
    let lhs := match dst? with | none => "" | some d => "%" ++ d ++ " = "
    let tailStr := if tail then "tail " else ""
    let argStr := String.intercalate ", " (args.map ppCallArg)
    "  " ++ lhs ++ tailStr ++ "call " ++ retAttr ++ retTy ++ " @" ++ callee ++ "(" ++ argStr ++ ")"
  | .retEx none => "  ret void"
  | .retEx (some (ty, v)) => "  ret " ++ ty ++ " " ++ ppEmitVal v
  | .condBrEx cond tLbl eLbl =>
    "  br i1 " ++ ppEmitVal cond ++ ", label %" ++ tLbl ++ ", label %" ++ eLbl
  | .switchHeader ty scrut defLbl =>
    "  switch " ++ ty ++ " " ++ ppEmitVal scrut ++ ", label %" ++ defLbl ++ " ["
  | .switchArm ty tag lbl =>
    "    " ++ ty ++ " " ++ PP.ppInt tag ++ ", label %" ++ lbl
  | .switchClose => "  ]"
  | .fnHeader linkage retTy sym params fnAttr =>
    let linkStr := if linkage.isEmpty then "" else linkage ++ " "
    let paramStr := String.intercalate ", " (params.map ppFnParam)
    let attrStr := if fnAttr.isEmpty then "" else " " ++ fnAttr
    "define " ++ linkStr ++ retTy ++ " @" ++ sym ++ "(" ++ paramStr ++ ")" ++ attrStr ++ " {"
  | .fnClose => "}"
  | .externDecl linkage retTy sym paramTys fnAttr =>
    let linkStr := if linkage.isEmpty then "" else linkage ++ " "
    let attrStr := if fnAttr.isEmpty then "" else " " ++ fnAttr
    "declare " ++ linkStr ++ retTy ++ " @" ++ sym ++ "(" ++ String.intercalate ", " paramTys ++ ")" ++ attrStr
  | .constByteGlobal sym len escapedBytes =>
    "@" ++ sym ++ " = private unnamed_addr constant [" ++ PP.ppInt len ++ " x i8] c\"" ++ escapedBytes ++ "\", align 1"
  | .moduleHeader modId srcFile dl triple =>
    "; ModuleID = '" ++ modId ++ "'\nsource_filename = \"" ++ srcFile ++
      "\"\ntarget datalayout = \"" ++ dl ++ "\"\ntarget triple = \"" ++ triple ++ "\""
  | .attrGroup id body =>
    "attributes #" ++ PP.ppInt id ++ " = { " ++ body ++ " }"
  | .metadata lhs rhs => lhs ++ " = " ++ rhs
  | .blank => ""

/-- Render a list of `EmitItem`s to individual LLVM IR lines. -/
@[simp] def ppEmitLines (items : List EmitItem) : List String :=
  items.map ppEmitItem

/-- Render a list of `EmitItem`s to newline-delimited LLVM IR text. -/
@[simp] def ppEmitItems (items : List EmitItem) : String :=
  String.intercalate "\n" (ppEmitLines items)

/-- Typed AST for a single emitted `LNIRDecl` plus its emitted private literal globals. -/
structure EmitDeclAst where
  items   : List EmitItem
  globals : List EmitItem
  deriving Repr, BEq

/-- Render an `EmitDeclAst` to `(fnText, globalLines)` via `ppEmitItems`. -/
def ppDeclAstWithGlobals (ast : EmitDeclAst) : String × List String :=
  (ppEmitItems ast.items, ppEmitLines ast.globals)

/-- Render an `EmitDeclAst` to a standalone LLVM IR declaration string. -/
def ppDeclAst (ast : EmitDeclAst) : String :=
  let (fnStr, globals) := ppDeclAstWithGlobals ast
  if globals.isEmpty then fnStr
  else String.intercalate "\n" globals ++ "\n\n" ++ fnStr

end LeanNative.Backend.LLVMAst.Emit
