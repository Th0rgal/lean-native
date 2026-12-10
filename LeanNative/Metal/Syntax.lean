import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.Semantics.HeapAndPrim

/-!
# Typed Apple Metal MSL 3.0 AST (`C2b`)

Typed Metal Shading Language (MSL 3.0) compute AST covering every construct emitted by
production Metal lowering: address spaces, scalar/vector/pointer/reference/struct types,
expressions (including short-circuit `&&` / `||`), statements (including thread-local fixed-size
arrays and `atomic_exchange_explicit`), kernel/helper declarations, and struct definitions.

The final section adds the Wave 2 `LNIR0 -> Metal 3.0` lowering of `map`-shaped loops: the
accepted lane shape, the emitted kernel, its read-back as `LNIR0`, and a staged left-stencil
kernel with threadgroup scratch and one barrier.
-/

namespace LeanNative.Metal

/-! ## Typed Metal Shading Language (MSL 3.0) AST -/

/-- Metal Shading Language address spaces. -/
inductive MSLAddressSpace where
  | device
  | constant
  | thread
  | threadgroup
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Metal Shading Language scalar, vector, pointer, reference, array, and struct types. -/
inductive MSLType where
  | void
  | bool
  | uchar
  | ushort
  | uint
  | int
  | ulong
  | long
  | half
  | float
  | double
  | uint2
  | uint3
  | uint4
  | ulong2
  | atomicUint
  | u256
  | pointer   : MSLAddressSpace → Bool → MSLType → MSLType
  | ref       : MSLAddressSpace → MSLType → MSLType
  | threadArr : Bool → MSLType → Nat → MSLType
  | structTy  : String → MSLType
  deriving Repr, DecidableEq, Inhabited, BEq

namespace MSLType

/-- Addressable byte width of an MSL type (`0` for `void`, `8` for pointers/references). -/
def byteWidth : MSLType → Nat
  | .void => 0
  | .bool | .uchar => 1
  | .ushort | .half => 2
  | .uint | .int | .float | .atomicUint => 4
  | .ulong | .long | .double | .pointer _ _ _ | .ref _ _ => 8
  | .uint2 => 8
  | .uint3 => 12
  | .uint4 | .ulong2 => 16
  | .u256 => 32
  | .threadArr _ elem n => elem.byteWidth * n
  | .structTy _ => 0

/-- Scalar bit width used for width masking, sign-extension, and shift bounds. -/
def bitWidth : MSLType → Nat
  | .void => 0
  | .bool | .uchar => 8
  | .ushort | .half => 16
  | .uint | .int | .float | .atomicUint => 32
  | .ulong | .long | .double | .uint2 | .uint3 | .uint4 | .ulong2
  | .u256 | .pointer _ _ _ | .ref _ _ | .threadArr _ _ _ | .structTy _ => 64

/-- True when signed integer rules apply to arithmetic/shifts/comparisons. -/
def isSigned : MSLType → Bool
  | .int | .long => true
  | _ => false

/-- True for IEEE-754 floating-point scalar types (`.half`, `.float`, `.double`). -/
def isFloat : MSLType → Bool
  | .half | .float | .double => true
  | _ => false

/-- True for multi-lane vector types. -/
def isVector : MSLType → Bool
  | .uint2 | .uint3 | .uint4 | .ulong2 => true
  | _ => false

/-- Integer rank used by the C++/MSL usual arithmetic conversions
    (`bool < uchar < ushort < int < uint < long < ulong`). Floating types are handled separately. -/
def arithRank : MSLType → Nat
  | .bool => 0
  | .uchar => 1
  | .ushort => 2
  | .int => 3
  | .uint | .atomicUint => 4
  | .long => 5
  | .ulong | .u256 | .pointer _ _ _ | .ref _ _ | .structTy _ => 6
  | _ => 6

end MSLType

/-- Result type of a binary arithmetic/bitwise/relational operator after the C++/MSL usual
    arithmetic conversions (`bool < uchar < ushort < int < uint < long < ulong < half < float < double`,
    preserving homogeneous vector types). -/
def promoteMSLArithType (a b : MSLType) : MSLType :=
  if a.isVector then a
  else if b.isVector then b
  else if a == .double || b == .double then .double
  else if a == .float || b == .float then .float
  else if a == .half || b == .half then .half
  else if a.arithRank < b.arithRank then b
  else a

/-- Metal kernel parameter and thread/grid coordinate attributes (`[[...]]`). -/
inductive MSLAttr where
  | buffer                      : Nat → MSLAttr
  | threadPositionInGrid        : MSLAttr
  | threadPositionInThreadgroup : MSLAttr
  | threadgroupPositionInGrid   : MSLAttr
  | threadsPerThreadgroup       : MSLAttr
  | threadIndexInSimdgroup      : MSLAttr
  | simdgroupIndexInThreadgroup : MSLAttr
  deriving Repr, DecidableEq, Inhabited, BEq

/- Typed MSL expression AST (and argument lists `MSLExprList` mutually so `MSLExpr` stays
   non-nested for `TurboLean.KernelGate`). -/
mutual
inductive MSLExpr where
  | var           : String → MSLExpr
  | immU64        : BitVec 64 → MSLExpr
  | immBool       : Bool → MSLExpr
  | immF16        : BitVec 16 → MSLExpr
  | immF32        : BitVec 32 → MSLExpr
  | immF64        : BitVec 64 → MSLExpr
  | fieldAccess   : MSLExpr → String → MSLExpr
  | structLit     : MSLType → MSLExprList → MSLExpr
  | bitNot        : MSLExpr → MSLExpr
  | logNot        : MSLExpr → MSLExpr
  | neg           : MSLExpr → MSLExpr
  | clz           : MSLExpr → MSLExpr
  | deref         : String → MSLExpr
  | cast          : MSLType → MSLExpr → MSLExpr
  | add           : MSLExpr → MSLExpr → MSLExpr
  | sub           : MSLExpr → MSLExpr → MSLExpr
  | mul           : MSLExpr → MSLExpr → MSLExpr
  | div           : MSLExpr → MSLExpr → MSLExpr
  | rem           : MSLExpr → MSLExpr → MSLExpr
  | bitAnd        : MSLExpr → MSLExpr → MSLExpr
  | bitOr         : MSLExpr → MSLExpr → MSLExpr
  | bitXor        : MSLExpr → MSLExpr → MSLExpr
  | shl           : MSLExpr → MSLExpr → MSLExpr
  | shr           : MSLExpr → MSLExpr → MSLExpr
  | logAnd        : MSLExpr → MSLExpr → MSLExpr
  | logOr         : MSLExpr → MSLExpr → MSLExpr
  | eq            : MSLExpr → MSLExpr → MSLExpr
  | ne            : MSLExpr → MSLExpr → MSLExpr
  | lt            : MSLExpr → MSLExpr → MSLExpr
  | le            : MSLExpr → MSLExpr → MSLExpr
  | gt            : MSLExpr → MSLExpr → MSLExpr
  | ge            : MSLExpr → MSLExpr → MSLExpr
  | select        : MSLExpr → MSLExpr → MSLExpr → MSLExpr
  | builtinSelect : MSLExpr → MSLExpr → MSLExpr → MSLExpr
  | fma           : MSLExpr → MSLExpr → MSLExpr → MSLExpr
  | index         : String → MSLExpr → MSLExpr
  | call          : String → MSLExprList → MSLExpr
  deriving Repr, DecidableEq, Inhabited, BEq

inductive MSLExprList where
  | nil  : MSLExprList
  | cons : MSLExpr → MSLExprList → MSLExprList
  deriving Repr, DecidableEq, Inhabited, BEq
end

namespace MSLExprList

def ofList : List MSLExpr → MSLExprList
  | [] => .nil
  | e :: rest => .cons e (ofList rest)

def toList : MSLExprList → List MSLExpr
  | .nil => []
  | .cons e rest => e :: toList rest

end MSLExprList

/- Structured MSL statement AST covering compute kernels, loops, conditionals, helper functions,
   simdgroup collectives, atomics, thread-local arrays, and barriers.
   Contains `MSLBlock` mutually rather than `List MSLStmt` so `MSLStmt` is a non-nested inductive
   compatible with `TurboLean.KernelGate` theorem-shard audits. -/
mutual
inductive MSLStmt where
  | varDecl         : MSLType → String → MSLExpr → MSLStmt
  | arrayDecl       : MSLType → String → Nat → MSLExprList → MSLStmt
  | assign          : String → MSLExpr → MSLStmt
  | fieldAssign     : String → String → MSLExpr → MSLStmt
  | indexAssign     : String → MSLExpr → MSLExpr → MSLStmt
  | derefAssign     : String → MSLExpr → MSLStmt
  | callAssign      : Option MSLType → String → String → MSLExprList → MSLStmt
  | exprStmt        : MSLExpr → MSLStmt
  | atomicFetchAdd  : Option MSLType → Option String → String → Option MSLExpr → MSLExpr → MSLStmt
  | atomicExchange  : Option MSLType → Option String → String → Option MSLExpr → MSLExpr → MSLStmt
  | simdShuffleXor  : Option MSLType → String → MSLExpr → MSLExpr → MSLStmt
  | simdSum         : Option MSLType → String → MSLExpr → MSLStmt
  | ifElse          : MSLExpr → MSLBlock → MSLBlock → MSLStmt
  | forLoop         : String → MSLType → MSLExpr → MSLExpr → MSLExpr → MSLBlock → MSLStmt
  | whileLoop       : MSLExpr → MSLBlock → MSLStmt
  | threadgroupBarrier : MSLStmt
  | returnVal       : MSLExpr → MSLStmt
  | returnStmt      : MSLStmt
  deriving Repr, DecidableEq, Inhabited, BEq

inductive MSLBlock where
  | nil  : MSLBlock
  | cons : MSLStmt → MSLBlock → MSLBlock
  deriving Repr, DecidableEq, Inhabited, BEq
end

namespace MSLBlock

/-- Convert a `List MSLStmt` into an `MSLBlock`. -/
def ofList : List MSLStmt → MSLBlock
  | [] => .nil
  | s :: rest => .cons s (ofList rest)

/-- Convert an `MSLBlock` into a `List MSLStmt`. -/
def toList : MSLBlock → List MSLStmt
  | .nil => []
  | .cons s rest => s :: toList rest

/-- True iff `MSLBlock` has zero statements. -/
def isEmpty : MSLBlock → Bool
  | .nil => true
  | .cons _ _ => false

/-- Concatenate two `MSLBlock` statement sequences. -/
def append : MSLBlock → MSLBlock → MSLBlock
  | .nil, ys => ys
  | .cons s rest, ys => .cons s (append rest ys)

end MSLBlock

/-- Kernel or helper function parameter declaration (`<ty> <name> [[<attr>]]` or `<ty> <name>`). -/
structure MSLParamDecl where
  ty   : MSLType
  name : String
  attr : Option MSLAttr := none
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Per-threadgroup shared array declaration (`threadgroup <elemTy> <name>[<count>];`). -/
structure MSLThreadgroupDecl where
  elemTy : MSLType
  name   : String
  count  : Nat
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Struct field declaration for MSL `struct` definitions (such as `ln_u256`). -/
structure MSLStructField where
  ty   : MSLType
  name : String
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Top-level MSL `struct` declaration. -/
structure MSLStructDecl where
  name   : String
  fields : List MSLStructField
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Metal `kernel void` compute function declaration. -/
structure MSLKernelDecl where
  name        : String
  params      : List MSLParamDecl
  sharedDecls : List MSLThreadgroupDecl := []
  body        : List MSLStmt
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Metal function declaration (`inline <ret> <name>(...)`). -/
structure MSLFuncDecl where
  inline : Bool := true
  retTy  : MSLType
  name   : String
  params : List MSLParamDecl
  body   : MSLBlock
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Complete Apple Metal MSL 3.0 module. -/
structure MSLModule where
  structs : List MSLStructDecl := []
  funcs   : List MSLFuncDecl := []
  kernels : List MSLKernelDecl
  deriving Repr, DecidableEq, Inhabited, BEq

/-! ## `LNIR0 -> Metal 3.0` lowering of `map`-shaped loops (Wave 2 GPU) -/

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics

/-- The MSL identifiers the lane lowering emits for `LNIR0` variables (`v0` … `v63`).
    A lane body that uses a variable id outside this range is not lowered. -/
def laneVarNames : List String :=
  (List.range 64).map fun i => s!"v{i}"

/-- MSL identifier of `LNIR0` variable `x` (`none` outside the lowered range). -/
def mslVarName (x : VarId) : Option String :=
  laneVarNames[x]?

/-- Inverse of `mslVarName` on the identifiers the lowering emits. -/
def parseVarName (s : String) : Option VarId :=
  laneVarNames.idxOf? s

/-- Unsigned MSL scalar type an `LNIR0` `ScalarTy` lowers to. `usize` is rejected: it
    aliases `i64` in MSL, so it would not read back. Signed `ashr` is not lowered either:
    `>>` on an unsigned MSL type is a logical shift. -/
def lowerScalarTy : ScalarTy → Option MSLType
  | .i1    => none
  | .i8    => some .uchar
  | .i16   => some .ushort
  | .i32   => some .uint
  | .i64   => some .ulong
  | .usize => none

/-- Inverse of `lowerScalarTy` on the types it emits. -/
def readbackScalarTy : MSLType → Option ScalarTy
  | .uchar  => some .i8
  | .ushort => some .i16
  | .uint   => some .i32
  | .ulong  => some .i64
  | _       => none

/-- The `LNIR0` primitive operations the Metal lane lowering accepts: the six lanewise ALU
    operations of Wave 2's `LaneOp` plus `shl` / `lshr`, each on two operands of the `letOp`'s
    own scalar type `s`. Shifts mask the amount with `bits - 1`, as `evalPrimOp` does, so the
    emitted MSL never overshifts. -/
def lowerPrimOp (op : PrimOp) (s : ScalarTy) (args : List MSLExpr) : Option MSLExpr :=
  match op, args with
  | .add s',  [a, b] => if s' = s then some (.add a b) else none
  | .sub s',  [a, b] => if s' = s then some (.sub a b) else none
  | .mul s',  [a, b] => if s' = s then some (.mul a b) else none
  | .band s', [a, b] => if s' = s then some (.bitAnd a b) else none
  | .bor s',  [a, b] => if s' = s then some (.bitOr a b) else none
  | .bxor s', [a, b] => if s' = s then some (.bitXor a b) else none
  | .shl s',  [a, b] => if s' = s then some (.shl a (.bitAnd b (.immU64 s.shiftMask64))) else none
  | .lshr s', [a, b] => if s' = s then some (.shr a (.bitAnd b (.immU64 s.shiftMask64))) else none
  | _, _ => none

/-- Inverse of `lowerPrimOp` on the expressions it emits, at scalar type `s`. -/
def readbackPrimOp (s : ScalarTy) : MSLExpr → Option (PrimOp × List VarId)
  | .add (.var a) (.var b) =>
    match parseVarName a, parseVarName b with
    | some x, some y => some (.add s, [x, y])
    | _, _ => none
  | .sub (.var a) (.var b) =>
    match parseVarName a, parseVarName b with
    | some x, some y => some (.sub s, [x, y])
    | _, _ => none
  | .mul (.var a) (.var b) =>
    match parseVarName a, parseVarName b with
    | some x, some y => some (.mul s, [x, y])
    | _, _ => none
  | .bitAnd (.var a) (.var b) =>
    match parseVarName a, parseVarName b with
    | some x, some y => some (.band s, [x, y])
    | _, _ => none
  | .bitOr (.var a) (.var b) =>
    match parseVarName a, parseVarName b with
    | some x, some y => some (.bor s, [x, y])
    | _, _ => none
  | .bitXor (.var a) (.var b) =>
    match parseVarName a, parseVarName b with
    | some x, some y => some (.bxor s, [x, y])
    | _, _ => none
  | .shl (.var a) (.bitAnd (.var b) (.immU64 m)) =>
    match parseVarName a, parseVarName b with
    | some x, some y => if m = s.shiftMask64 then some (.shl s, [x, y]) else none
    | _, _ => none
  | .shr (.var a) (.bitAnd (.var b) (.immU64 m)) =>
    match parseVarName a, parseVarName b with
    | some x, some y => if m = s.shiftMask64 then some (.lshr s, [x, y]) else none
    | _, _ => none
  | _ => none

/-- The `LNIR0` lane bodies the Metal lowering accepts: a straight-line chain of two-operand
    `letOp`s on scalar types ending in `ret`. No `alloc`, `reuse`, `rcInc`, `rcDec`, `call`,
    `cases`, `jp`, `jmp`, `guard`, or `unreachable` occurs, and no `letOp` has zero, one, or
    three or more operands. -/
inductive MapLaneBody : Code → Prop
  | ret (x : VarId) : MapLaneBody (.ret x)
  | letOp (dst : VarId) (s : ScalarTy) (op : PrimOp) (x y : VarId) (k : Code)
      (hk : MapLaneBody k) : MapLaneBody (.letOp dst (.scalar s) op [x, y] k)

/-- Lower an accepted lane body to the MSL statements lane `tid` runs, ending in the store
    `out[tid] = <result>`. Returns `none` outside the accepted shape. -/
def lowerLaneBody : Code → Option (List MSLStmt)
  | .ret x =>
    match mslVarName x with
    | some nm => some [.indexAssign "out" (.var "tid") (.var nm)]
    | none => none
  | .letOp dst (.scalar s) op [x, y] k =>
    match lowerScalarTy s, mslVarName dst, mslVarName x, mslVarName y with
    | some mty, some dstNm, some xNm, some yNm =>
      match lowerPrimOp op s [.var xNm, .var yNm], lowerLaneBody k with
      | some e, some rest => some (.varDecl mty dstNm e :: rest)
      | _, _ => none
    | _, _, _, _ => none
  | _ => none

/-- Inverse of `lowerLaneBody` on the statements it emits. -/
def readbackLane : List MSLStmt → Option Code
  | [.indexAssign "out" (.var "tid") (.var r)] =>
    match parseVarName r with
    | some x => some (.ret x)
    | none => none
  | .varDecl ty nm e :: rest =>
    match readbackScalarTy ty with
    | none => none
    | some s =>
      match parseVarName nm with
      | none => none
      | some dst =>
        match readbackPrimOp s e with
        | none => none
        | some (op, args) =>
          match readbackLane rest with
          | none => none
          | some k => some (.letOp dst (.scalar s) op args k)
  | _ => none

/-- Well-formedness check the `map` lowering applies to a lane body on top of
    `lowerLaneBody`, given the variables `defined` so far (initially the lane parameter):

    * every `letOp` result has the loop's element type `elem` (B6). The MSL lane declares each
      result at its own width (`varDecl`) and the MSL evaluator masks the stored value to that
      width, so a narrower intermediate would silently truncate;
    * the body is in SSA form (B3): every operand and the returned variable are already
      defined, and no `letOp` redefines a variable (the parameter or an earlier result). Each
      `letOp` becomes an MSL declaration `T vN = …;`, and MSL rejects a redeclaration in the
      same scope and a use before declaration. -/
def laneBodyWF (elem : ScalarTy) (defined : List VarId) : Code → Bool
  | .ret x => defined.contains x
  | .letOp dst (.scalar s) _ [x, y] k =>
    decide (s = elem) && defined.contains x && defined.contains y && !defined.contains dst &&
      laneBodyWF elem (dst :: defined) k
  | _ => false

/-- An `LNIR0` `map`-shaped loop: the lane body `body` takes the single scalar parameter
    `params` and lane `tid` stores `body (in[tid])` into `out[tid]`. -/
structure MapLoop where
  name   : String
  params : List Param
  body   : Code
  elem   : ScalarTy
  deriving Repr, Inhabited

/-- `LNIR0` variable the kernel's `[[thread_position_in_grid]]` parameter reads back to. -/
def mslTidVar : VarId := 64

/-- `LNIR0` variable the kernel's `n` uniform reads back to. -/
def mslLenVar : VarId := 65

/-- MSL parameter list of a lowered `map` kernel. -/
def mapKernelParams (elem : MSLType) : List MSLParamDecl :=
  [ { ty := .pointer .device true elem, name := "in", attr := some (.buffer 0) }
  , { ty := .pointer .device false elem, name := "out", attr := some (.buffer 1) }
  , { ty := .ref .constant .uint, name := "n", attr := some (.buffer 2) }
  , { ty := .uint, name := "tid", attr := some .threadPositionInGrid } ]

/-- Lower an `LNIR0` `map`-shaped loop to one Metal 3.0 compute kernel. The whole lane runs
    under `if (tid < n)`: inside the guard lane `tid` binds its parameter to `in[tid]` (so no
    lane with `tid ≥ n` reads `in`), runs the lowered lane body and stores into `out[tid]`.
    Returns `none` outside the accepted shape: a lane body that is not a straight-line scalar
    `letOp` chain, is not in SSA form, or has a `letOp` whose result type is not the element
    type (`laneBodyWF`); more than one parameter; a parameter type that is not the element
    scalar type; an `i1` element; or a variable id outside `v0` … `v63`. -/
def lowerMapKernel (L : MapLoop) : Option MSLKernelDecl :=
  match L.params with
  | [p] =>
    match mslVarName p.id, p.ty, lowerScalarTy L.elem with
    | some pn, .scalar s, some mty =>
      if s = L.elem ∧ laneBodyWF L.elem [p.id] L.body = true then
        match lowerLaneBody L.body with
        | some stmts => some
            { name := L.name
              params := mapKernelParams mty
              sharedDecls := []
              body := [ .ifElse (.lt (.var "tid") (.var "n"))
                          (.ofList (.varDecl mty pn (.index "in" (.var "tid")) :: stmts)) .nil ] }
        | none => none
      else none
    | _, _, _ => none
  | _ => none

/-- The `LNIR0` lane body a lowered `map` kernel reads back to. The guarded block must start
    with the `in[tid]` load; that load is the MSL spelling of the lane-parameter binding, so it
    is checked structurally and *not* read back as a `letOp`: on the `LNIR0` side the parameter
    is bound by `bindParamList` (`laneValOf`) or by the `OmniEval` premise, and the read-back is
    `guard (tid < n) body unreachable` with the load inside the guarded branch. -/
def mslLaneCode (k : MSLKernelDecl) : Option Code :=
  match k.body with
  | [ .ifElse (.lt (.var "tid") (.var "n")) blk .nil ] =>
    match blk.toList with
    | .varDecl _ _ (.index "in" (.var "tid")) :: rest => readbackLane rest
    | _ => none
  | _ => none

/-- The `LNIR0` lane code a lowered `map` kernel reads back to: the `tid < n` predicate
    becomes an `LNIR0` `guard` whose fallback is the kernel's empty `else` branch
    (`unreachable`). -/
def mslMapLaneCode (k : MSLKernelDecl) : Option Code :=
  (mslLaneCode k).map fun lane => .guard (.wordUlt .i32 mslTidVar mslLenVar) lane .unreachable

/-- Drop a kernel's `tid < n` predicate (the out-of-bounds-lane mutant): every grid lane
    stores its output lane. -/
def dropTidGuard (k : MSLKernelDecl) : MSLKernelDecl :=
  match k.body with
  | [.ifElse _ blk .nil] => { k with body := blk.toList }
  | _ => k

/-- The `LNIR0` lane body a kernel whose `tid < n` predicate has been dropped reads back to. -/
def mslLaneCodeNoGuard (k : MSLKernelDecl) : Option Code :=
  match k.body with
  | .varDecl _ _ (.index "in" (.var "tid")) :: rest => readbackLane rest
  | _ => none

/-- Total evaluator for the straight-line lane bodies the Metal lowering accepts. -/
def evalLaneCode : Code → VarEnv → Heap → Option Val
  | .ret x, env, _ => env.lookup? x
  | .letOp dst _ op args k, env, h => do
    let argVals ← args.mapM env.lookup?
    let v ← evalPrimOp op argVals h
    evalLaneCode k (env.bind dst v) h
  | _, _, _ => none

/-- The value a read-back lane body stores for argument list `args`. -/
def laneValOf (lane? : Option Code) (params : List Param) (args : List Val) (h : Heap) :
    Option Val := do
  let lane ← lane?
  let env ← bindParamList params args []
  evalLaneCode lane env h

/-- The value a lowered `map` kernel's lane stores for argument list `args`. -/
def mslLaneVal (k : MSLKernelDecl) (params : List Param) (args : List Val) (h : Heap) :
    Option Val :=
  laneValOf (mslLaneCode k) params args h

/-! ### Staged stencil kernel: threadgroup scratch and barrier epochs -/

/-- An `LNIR0` left-stencil loop (`Stencil.left`: lane `i` combines `in[i - 1]` and `in[i]`, so
    lane `0` reads `in[0]` twice) lowered to a staged Metal kernel: lane `tid` stages `in[tid]`
    into threadgroup scratch slot `lid`, barriers, and then adds its left neighbour's value to
    its own slot. The left neighbour of a lane with `lid ≥ 1` is scratch slot `lid - 1`, which
    lane `lid - 1` (global index `tid - 1 < n`) stored before the barrier; lane `lid = 0` has no
    left neighbour in its threadgroup and reads `in[tid - 1]` (`in[0]` when `tid = 0`) from
    device memory. -/
structure StagedStencil where
  name  : String
  elem  : ScalarTy
  deriving Repr, Inhabited

/-- Parameters of a lowered staged-stencil kernel. -/
def stagedStencilParams (mty : MSLType) : List MSLParamDecl :=
  [ { ty := .pointer .device true mty, name := "in", attr := some (.buffer 0) }
  , { ty := .pointer .device false mty, name := "out", attr := some (.buffer 1) }
  , { ty := .ref .constant .uint, name := "n", attr := some (.buffer 2) }
  , { ty := .uint, name := "tid", attr := some .threadPositionInGrid }
  , { ty := .uint, name := "lid", attr := some .threadPositionInThreadgroup }
  , { ty := .uint, name := "tgs", attr := some .threadsPerThreadgroup } ]

/-- The left operand of lane `tid`: `scratch[lid - 1]` inside the threadgroup, and
    `in[tid - 1]` (clamped to `in[0]`) for the threadgroup's first lane. -/
def stagedLeftOperand : MSLExpr :=
  .select (.eq (.var "lid") (.immU64 0#64))
    (.index "in" (.select (.eq (.var "tid") (.immU64 0#64)) (.immU64 0#64)
      (.sub (.var "tid") (.immU64 1#64))))
    (.index "scratch" (.sub (.var "lid") (.immU64 1#64)))

/-- Lower a staged left-stencil loop to one Metal 3.0 compute kernel with a `threadgroup`
    scratch array and one `threadgroup_barrier`:
    `if (tid < n) scratch[lid] = in[tid]; barrier;
     if (tid < n) out[tid] = (lid == 0 ? in[tid == 0 ? 0 : tid - 1] : scratch[lid - 1])
                              + scratch[lid];`.
    Every scratch slot a lane loads was stored by a lane of the same threadgroup before the
    barrier. `i1` and `usize` elements are rejected (`lowerScalarTy`). -/
def lowerStagedStencilKernel (S : StagedStencil) : Option MSLKernelDecl :=
  match lowerScalarTy S.elem with
  | some mty => some
      { name := S.name
        params := stagedStencilParams mty
        sharedDecls := [{ elemTy := mty, name := "scratch", count := 1024 }]
        body :=
          [ .ifElse (.lt (.var "tid") (.var "n"))
              (.ofList [ .indexAssign "scratch" (.var "lid") (.index "in" (.var "tid")) ]) .nil
          , .threadgroupBarrier
          , .ifElse (.lt (.var "tid") (.var "n"))
              (.ofList
                [ .indexAssign "out" (.var "tid")
                    (.add stagedLeftOperand (.index "scratch" (.var "lid"))) ]) .nil ] }
  | none => none

/-- The pre-fix staged kernel (B7 mutant): it adds the *right* neighbour's slot
    (`lid + 1`, clamped to `tgs - 1`), which is not `Stencil.left`, and the last lane of a
    partially filled threadgroup reads a slot no lane stored. -/
def rightStencilKernel (S : StagedStencil) : Option MSLKernelDecl :=
  match lowerScalarTy S.elem with
  | some mty => some
      { name := S.name
        params := stagedStencilParams mty
        sharedDecls := [{ elemTy := mty, name := "scratch", count := 1024 }]
        body :=
          [ .ifElse (.lt (.var "tid") (.var "n"))
              (.ofList [ .indexAssign "scratch" (.var "lid") (.index "in" (.var "tid")) ]) .nil
          , .threadgroupBarrier
          , .ifElse (.lt (.var "tid") (.var "n"))
              (.ofList
                [ .indexAssign "out" (.var "tid")
                    (.add (.index "scratch" (.var "lid"))
                      (.index "scratch"
                        (.select (.lt (.add (.var "lid") (.immU64 1#64)) (.var "tgs"))
                          (.add (.var "lid") (.immU64 1#64))
                          (.sub (.var "tgs") (.immU64 1#64))))) ]) .nil ] }
  | none => none

mutual
/-- Number of `threadgroup_barrier` statements a statement issues, **including the ones nested
    in `ifElse` / `forLoop` / `whileLoop` branches**. -/
def stmtBarrierCount : MSLStmt → Nat
  | .ifElse _ tb eb  => blockBarrierCount tb + blockBarrierCount eb
  | .forLoop _ _ _ _ _ b => blockBarrierCount b
  | .whileLoop _ b   => blockBarrierCount b
  | .threadgroupBarrier => 1
  | _ => 0

/-- Number of `threadgroup_barrier` statements a block issues, including nested branches. -/
def blockBarrierCount : MSLBlock → Nat
  | .nil => 0
  | .cons s rest => stmtBarrierCount s + blockBarrierCount rest
end

/-- Number of `threadgroup_barrier` statements a kernel issues, at any nesting depth. -/
def mslBarrierCount (k : MSLKernelDecl) : Nat :=
  (k.body.map stmtBarrierCount).sum

mutual
/-- Drop every `threadgroup_barrier` statement nested inside a statement's branches. -/
def dropStmtBarriers : MSLStmt → MSLStmt
  | .ifElse c tb eb  => .ifElse c (dropBlockBarriers tb) (dropBlockBarriers eb)
  | .forLoop a b c d e bl => .forLoop a b c d e (dropBlockBarriers bl)
  | .whileLoop c bl  => .whileLoop c (dropBlockBarriers bl)
  | s => s

/-- Drop every `threadgroup_barrier` statement of a block, at any nesting depth. -/
def dropBlockBarriers : MSLBlock → MSLBlock
  | .nil => .nil
  | .cons s rest =>
    if s = .threadgroupBarrier then dropBlockBarriers rest
    else .cons (dropStmtBarriers s) (dropBlockBarriers rest)
end

/-- Drop every `threadgroup_barrier` statement of a kernel (the missing-barrier mutant), at any
    nesting depth. -/
def dropBarriers (k : MSLKernelDecl) : MSLKernelDecl :=
  { k with body := (k.body.filter fun s => match s with
      | .threadgroupBarrier => false
      | _ => true).map dropStmtBarriers }

end LeanNative.Metal
