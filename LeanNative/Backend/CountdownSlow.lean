import LeanNative.Backend.CountdownTarget

/-!
# Independent structural validator for an original countdown `LLVMFn`

`LeanNative.CountdownSlow.validate` checks the slow function **before** any splice.
It does not call `Countdown.generate`, `Countdown.check`, or `CountdownSplice`.

## Recognized shape

Exactly five blocks, in order, with unique labels and no phis:

* `entry` — `box(i64 0)`, `nat_dec_eq(ptr %p, ptr %box0)`, `icmp eq i8 %eq, 1`,
  `condbr` to `b0` / `b1`.
* `b0` — `dec(ptr %p)`, `ret i64 %acc`.
* `b1` — `icmp eq i8 %eq, 0`, `condbr` to `b2` / `b3`.
* `b2` — `box(i64 1)`, `nat_sub(ptr %p, ptr %one)`, `dec(ptr %p)`,
  `uint64_of_nat(ptr %pred)`, then flagless `i64` `add` / `sub` / `mul` / `xor`
  and `shl` whose shift amount is exactly `and i64 <amt>, 63`, then one
  self-call `(ptr %pred, i64 %step)` with default `ccc` and no extension
  attributes, then `ret` of that call.
* `b3` — `unreachable`.

The caller must separately enforce printable identifiers. SSA names must be unique and outside the reserved prefix.
The scalar step is recovered in operand order (left, then right) and must equal
the supplied `WordExpr`. `%acc` is the second parameter; `%pred` is the
`uint64_of_nat` result.

## Limits (conservative, not semantic)

* At most 64 instructions in the whole function (`maxInstrs`).
* A recovered tree has at most 64 nodes (`maxNodes`), counted before the node
  is built. Shared SSA names use cached sizes. Lookup uses a bounded list. A tree that would exceed the node bound is rejected as
  `.budget` and is not constructed.

Unknown opcodes, shadowing, duplicate labels, mis-ordered or ill-attributed
runtime calls, dangling uses, poison, foreign callees, reordered self-call
arguments, and wrong arithmetic are refused. This is not a semantic certificate
and does not authorize a splice.
-/

namespace LeanNative.CountdownSlow

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Countdown

/-- Why the original slow function was refused. -/
inductive Reject where
  | shape
  | shadow
  | duplicate
  | order
  | badAttribute
  | dangling
  | poison
  | foreign
  | selfArgs
  | arithmetic
  | budget
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Instruction ceiling for the whole function. The captured body uses 16. -/
def maxInstrs : Nat := 64

/-- Node ceiling for one recovered `WordExpr`, counted before construction. -/
def maxNodes : Nat := 64

private def i64w : LLVMType := .int .i64

private def rtBox : GlobalSym := "lean_native_rt_box"
private def rtDecEq : GlobalSym := "lean_native_rt_nat_dec_eq"
private def rtDec : GlobalSym := "lean_native_rt_dec"
private def rtSub : GlobalSym := "lean_native_rt_nat_sub"
private def rtOfNat : GlobalSym := "lean_native_rt_uint64_of_nat"

private def c64? : Operand → Option UInt64
  | .constInt .i64 bv => some bv.toNat.toUInt64
  | _ => none

private def isPoisonOp : Operand → Bool
  | .poison | .constUndef => true
  | _ => false

/-- A defined i64 word: a register or an immediate. Poison and undef are separate. -/
private def wordOp? : Operand → Option (Sum RegName UInt64)
  | .reg r => some (.inl r)
  | .constInt .i64 bv => some (.inr bv.toNat.toUInt64)
  | _ => none

private inductive OpKind where
  | add | sub | mul | xor
  deriving DecidableEq

private def kindOf : LLVMInstr → Option (RegName × OpKind × Operand × Operand)
  | .add d .none .i64 a b => some (d, .add, a, b)
  | .sub d .none .i64 a b => some (d, .sub, a, b)
  | .mul d .none .i64 a b => some (d, .mul, a, b)
  | .xor d .i64 a b => some (d, .xor, a, b)
  | _ => none

private structure Word where
  expr : WordExpr
  nodes : Nat

private abbrev Env := List (RegName × Word)

private def findWord (env : Env) (r : RegName) : Option Word :=
  env.find? (fun p => p.1 == r) |>.map (·.2)

private def nodesOf (env : Env) (acc pred : RegName) (op : Sum RegName UInt64) : Option Nat :=
  match op with
  | .inr _ => some 1
  | .inl r =>
    if r == acc || r == pred then some 1 else (findWord env r).map (·.nodes)

private def exprOf (env : Env) (acc pred : RegName) (op : Sum RegName UInt64) : WordExpr :=
  match op with
  | .inr n => .lit n
  | .inl r =>
    if r == acc then .acc
    else if r == pred then .pred
    else
      match findWord env r with
      | some w => w.expr
      | none => .lit 0

private def make : OpKind → WordExpr → WordExpr → WordExpr
  | .add, a, b => .add a b
  | .sub, a, b => .sub a b
  | .mul, a, b => .mul a b
  | .xor, a, b => .xor a b

private def defined (env : Env) (acc pred : RegName) (op : Sum RegName UInt64) : Bool :=
  match op with
  | .inr _ => true
  | .inl r => r == acc || r == pred || (findWord env r).isSome

private def fresh (bound : List RegName) (r : RegName) : Bool :=
  !r.isEmpty && !r.startsWith "cd." && !bound.contains r

private def plainCall (dst? : Option RegName) (ret : LLVMType) (callee : GlobalSym)
    (args : List (LLVMType × Operand)) : LLVMInstr :=
  .call dst? ret callee args .ccc none []

private def bindFresh (bound : List RegName) (r : RegName) : Except Reject (List RegName) := do
  if !fresh bound r then throw .shadow
  return r :: bound

/-- `box(0)` then `nat_dec_eq(%p, %box)`. Both results are fresh. -/
private def entryCalls (bound : List RegName) (ptr : RegName) (i0 i1 : LLVMInstr) :
    Except Reject (List RegName × RegName) := do
  -- Match attributes explicitly so non-default values reach the full call comparison.
  let .call (some box0) (.ptr 0) c0 [(_, z)] _ _ _ := i0 | throw .order
  let .call (some eq) (.int .i8) c1 [(pTy, pOp), (bTy, bOp)] cc retA argA := i1 | throw .order
  if c0 != rtBox || c1 != rtDecEq then throw .foreign
  -- `nat_dec_eq` returns an i8; the capture carries `zeroext`. No other attribute is admitted.
  if !(i0 == plainCall (some box0) (.ptr 0) rtBox [(i64w, z)] &&
      cc == .ccc && retA == some .zeroext && argA == [] &&
      i1 == .call (some eq) (.int .i8) rtDecEq [(pTy, pOp), (bTy, bOp)] cc retA argA) then
    throw .badAttribute
  let some 0 := c64? z | throw .arithmetic
  if pTy != .ptr 0 || bTy != .ptr 0 || pOp != .reg ptr || bOp != .reg box0 then throw .dangling
  let bound ← bindFresh bound box0
  let bound ← bindFresh bound eq
  if box0 == eq then throw .duplicate
  return (bound, eq)

/-- `box(1)`, `nat_sub(%p, %one)`, `dec(%p)`, `uint64_of_nat(%sub)`. -/
private def bodyCalls (bound : List RegName) (ptr : RegName) (is : List LLVMInstr) :
    Except Reject (List RegName × RegName × RegName) := do
  let [i0, i1, i2, i3] := is | throw .order
  let .call (some one) (.ptr 0) c0 [(_, o)] _ _ _ := i0 | throw .order
  let .call (some sub) (.ptr 0) c1 [(pTy, pOp), (oTy, oOp)] _ _ _ := i1 | throw .order
  let .call none .void c2 [(dTy, dOp)] _ _ _ := i2 | throw .order
  let .call (some pred) ret c3 [(sTy, sOp)] _ _ _ := i3 | throw .order
  if c0 != rtBox || c1 != rtSub || c2 != rtDec || c3 != rtOfNat then throw .foreign
  if !(i0 == plainCall (some one) (.ptr 0) rtBox [(i64w, o)] &&
      i1 == plainCall (some sub) (.ptr 0) rtSub [(pTy, pOp), (oTy, oOp)] &&
      i2 == plainCall none .void rtDec [(dTy, dOp)] &&
      i3 == plainCall (some pred) i64w rtOfNat [(sTy, sOp)] && ret == i64w) then
    throw .badAttribute
  let some 1 := c64? o | throw .arithmetic
  if pTy != .ptr 0 || oTy != .ptr 0 || dTy != .ptr 0 || sTy != .ptr 0 then throw .order
  if pOp != .reg ptr || oOp != .reg one || dOp != .reg ptr || sOp != .reg sub then throw .dangling
  let bound ← bindFresh bound one
  let bound ← bindFresh bound sub
  let bound ← bindFresh bound pred
  return (bound, sub, pred)

/-- One scalar instruction. `and` is only legal as the immediate mask of a following `shl`. -/
private def stepWord (bound : List RegName) (env : Env) (acc pred : RegName) :
    List LLVMInstr → Except Reject (List RegName × Env × List LLVMInstr)
  | [] => throw .order
  | i :: rest => do
    match kindOf i with
    | some (dst, k, a, b) =>
      if !fresh bound dst then throw .shadow
      let some wa := wordOp? a | if isPoisonOp a then throw .poison else throw .arithmetic
      let some wb := wordOp? b | if isPoisonOp b then throw .poison else throw .arithmetic
      if !defined env acc pred wa || !defined env acc pred wb then throw .dangling
      let some na := nodesOf env acc pred wa | throw .dangling
      let some nb := nodesOf env acc pred wb | throw .dangling
      let n := 1 + na + nb
      if n > maxNodes then throw .budget
      let w : Word := { expr := make k (exprOf env acc pred wa) (exprOf env acc pred wb), nodes := n }
      return (dst :: bound, (dst, w) :: env, rest)
    | none =>
      match i, rest with
      | .and_ m .i64 amt mask, .shl dst .none .i64 x (.reg m') :: more =>
        if m' != m || c64? mask != some 63 then throw .arithmetic
        if !fresh bound m || !fresh bound dst || m == dst then throw .shadow
        let some wx := wordOp? x | if isPoisonOp x then throw .poison else throw .arithmetic
        let some wa := wordOp? amt | if isPoisonOp amt then throw .poison else throw .arithmetic
        if !defined env acc pred wx || !defined env acc pred wa then throw .dangling
        let some nx := nodesOf env acc pred wx | throw .dangling
        let some na := nodesOf env acc pred wa | throw .dangling
        let n := 1 + nx + na
        if n > maxNodes then throw .budget
        let w : Word :=
          { expr := .shl (exprOf env acc pred wx) (exprOf env acc pred wa), nodes := n }
        return (dst :: m :: bound, (dst, w) :: env, more)
      | .shl _ _ _ _ _, _ => throw .arithmetic
      | .and_ _ _ _ _, _ => throw .arithmetic
      | _, _ => throw .arithmetic

/-- Arithmetic, then exactly one self-call. The call result is not a step source. -/
private def scalar (bound : List RegName) (env : Env) (acc predObj pred : RegName) (self : GlobalSym) :
    Nat → List LLVMInstr → Except Reject (RegName × WordExpr)
  | 0, _ => throw .budget
  | _ + 1, [] => throw .order
  | _ + 1, [.call (some dst) (.int .i64) callee args cc retA argA] => do
    if !(cc == .ccc && retA == none && argA == []) then throw .badAttribute
    if callee != self then throw .foreign
    if !fresh bound dst then throw .shadow
    match args with
    | [(.ptr 0, .reg q), (i64w', stepOp)] =>
      if i64w' != i64w || q != predObj then throw .selfArgs
      let some ws := wordOp? stepOp | if isPoisonOp stepOp then throw .poison else throw .selfArgs
      if !defined env acc pred ws then throw .dangling
      return (dst, exprOf env acc pred ws)
    | _ => throw .selfArgs
  | fuel + 1, i :: rest => do
    if i matches .call .. then throw .order
    let (bound, env, rest) ← stepWord bound env acc pred (i :: rest)
    scalar bound env acc predObj pred self fuel rest

private def block (label : BlockLabel) (blocks : List LLVMBlock) : Except Reject LLVMBlock :=
  match blocks.find? (·.label == label) with
  | some b =>
    if b.phis.isEmpty then return b else throw .shape
  | none => throw .shape

private def labelsOk (blocks : List LLVMBlock) : Except Reject Unit := do
  let ls := blocks.map (·.label)
  if ls != ["entry", "b0", "b1", "b2", "b3"] then throw .shape

private def instrCount (fn : LLVMFn) : Nat :=
  fn.blocks.foldl (fun n b => n + b.body.length) 0

/-- Validate `fn` against `step`. On success the recovered expression is `step`. -/
def validate (fn : LLVMFn) (step : WordExpr) : Except Reject Unit := do
  if fn.cc != .ccc || fn.retTy != i64w || fn.retExtAttr.isSome then throw .badAttribute
  let [p, seed] := fn.params | throw .shape
  if p.ty != .ptr 0 || seed.ty != i64w || !p.attrs.isEmpty || !seed.attrs.isEmpty then
    throw .badAttribute
  if fn.name.startsWith "lean_native_rt_" || fn.name.isEmpty then throw .foreign
  let labels := ["entry", "b0", "b1", "b2", "b3"]
  if p.name == seed.name || !fresh labels p.name || !fresh labels seed.name then throw .shadow
  labelsOk fn.blocks
  if instrCount fn > maxInstrs then throw .budget
  let entry ← block "entry" fn.blocks
  let b0 ← block "b0" fn.blocks
  let b1 ← block "b1" fn.blocks
  let b2 ← block "b2" fn.blocks
  let b3 ← block "b3" fn.blocks
  match entry.body, entry.term with
  | [box, cmpCall, .icmp t .eq (.int .i8) (.reg e) one], .condBr (.reg c) "b0" "b1" =>
    let (bound, eqByte) ← entryCalls (p.name :: seed.name :: labels) p.name box cmpCall
    if t != c || e != eqByte || one != .constInt .i8 1 then throw .order
    if !fresh bound t then throw .shadow
    match b0.body, b0.term with
    | [.call none .void dec [(pty, .reg q)] cc retAttr argAttrs], .ret (some (rty, .reg a)) =>
      if dec != rtDec then throw .foreign
      if cc != .ccc || retAttr.isSome || !argAttrs.isEmpty then
        throw .badAttribute
      if pty != .ptr 0 then throw .order
      if q != p.name || a != seed.name || rty != i64w then throw .dangling
      match b1.body, b1.term with
      | [.icmp z .eq (.int .i8) (.reg e2) zero], .condBr (.reg c2) "b2" "b3" =>
        if e2 != eqByte || zero != .constInt .i8 0 || z != c2 then throw .order
        if !fresh (t :: bound) z then throw .shadow
        let pre := b2.body.take 4
        let post := b2.body.drop 4
        if pre.length != 4 then throw .order
        let (bound2, predObj, pred) ← bodyCalls (z :: t :: bound) p.name pre
        match b2.term with
        | .ret (some (rty2, .reg retR)) =>
          let (dst, got) ← scalar bound2 [] seed.name predObj pred fn.name (maxInstrs + 1) post
          if rty2 != i64w || retR != dst then throw .dangling
          match b3.body, b3.term with
          | [], .unreachable =>
            if got != step then throw .arithmetic else return ()
          | _, _ => throw .shape
        | _ => throw .shape
      | _, _ => throw .shape
    | _, _ => throw .shape
  | _, _ => throw .shape

end LeanNative.CountdownSlow
