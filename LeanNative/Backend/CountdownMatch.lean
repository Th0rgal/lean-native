import LeanNative.IR.LNIR0
import LeanNative.Backend.CountdownTarget

/-! A bounded candidate recognizer for post-inlining LNIR0.
Object types do not prove Nat provenance. This module does not authorize dispatch. -/

namespace LeanNative.Countdown.Match

open LeanNative.IR LeanNative.IR.LNIR0

inductive Refusal where
  | shape | instructions | expansion | bindings
  deriving Repr, DecidableEq, BEq

private structure Binding where
  expr : WordExpr
  nodes : Nat

private abbrev Env := List (VarId × Binding)

private def lookup (env : Env) (id : VarId) : Except Refusal Binding :=
  match env.lookup id with
  | some b => .ok b
  | none => .error .shape

/-- Bound every definition, including dead bindings. Cache sizes to avoid repeated traversal. -/
private def combine (make : WordExpr → WordExpr → WordExpr) (x y : Binding) :
    Except Refusal Binding :=
  let n := 1 + x.nodes + y.nodes
  if n > 256 then .error .expansion else .ok ⟨make x.expr y.expr, n⟩

private def evalOp (env : Env) (op : PrimOp) (args : List VarId) : Except Refusal Binding := do
  match op, args with
  | .copy, [x] => lookup env x
  | .add .i64, [x, y] => combine .add (← lookup env x) (← lookup env y)
  | .sub .i64, [x, y] => combine .sub (← lookup env x) (← lookup env y)
  | .mul .i64, [x, y] => combine .mul (← lookup env x) (← lookup env y)
  | .bxor .i64, [x, y] => combine .xor (← lookup env x) (← lookup env y)
  | .shl .i64, [x, y] => combine .shl (← lookup env x) (← lookup env y)
  | _, _ => throw .shape

private def fresh (used : List VarId) (x : VarId) : Bool := !used.contains x

/-- The extra unit of fuel is reserved for the terminal call, which binds no step local. -/
private def walk (self : String) (pred : VarId) :
    Nat → List VarId → Env → Code → Except Refusal WordExpr
  | 0, _, _, _ => .error .instructions
  | fuel + 1, used, env, .letLit dst (.scalar .i64) (.word .i64 bits) k =>
    if fresh used dst then
      walk self pred fuel (dst :: used) ((dst, ⟨.lit bits.toNat.toUInt64, 1⟩) :: env) k
    else .error .shape
  | fuel + 1, used, env, .letOp dst (.scalar .i64) op args k => do
    if !fresh used dst then throw .shape
    let b ← evalOp env op args
    walk self pred fuel (dst :: used) ((dst, b) :: env) k
  | _ + 1, used, env, .call dst (.scalar .i64) callee [q, x] (.ret r) => do
    -- Count all scalar SSA names, including the seed, equality byte, predecessor
    -- conversion and recursive result. The four object ids are p, z, u and q.
    if used.length + 1 - 4 > 256 then throw .bindings
    if callee != self || q != pred || dst != r || !fresh used dst then throw .shape
    return (← lookup env x).expr
  | _ + 1, _, _, _ => .error .shape

private def objImm? : LNIRType → Lit → Option Nat
  | .obj, .imm tag => some tag
  | _, _ => none

/-- Exact skeleton. Names are the declaration's own; no fixture is special-cased.
`p` is the owned object and `a` is the i64 accumulator. -/
private def matchBody (self : String) (p a : VarId) : Code → Except Refusal WordExpr
  | .letLit z tz litz
      (.call b tb decEq [p1, z1]
        (.cases scrut
          [ .litAlt (.word .i8 1)
              (.rcDec p2 n1 (.ret a1))
          , .litAlt (.word .i8 0)
              (.letLit u tu litu
                (.call q tq natSub [p3, u1]
                  (.rcDec p4 n2
                    (.call v tv ofNat [q1] tail)))) ]
          none)) =>
    if tz == .obj && tu == .obj && tb == .scalar .i8 && tq == .obj && tv == .scalar .i64 &&
        objImm? tz litz == some 0 && objImm? tu litu == some 1 &&
        decEq == "lean_native_rt_nat_dec_eq" && natSub == "lean_native_rt_nat_sub" &&
        ofNat == "lean_native_rt_uint64_of_nat" &&
        p1 == p && z1 == z && scrut == b && p2 == p && n1 == 1 && a1 == a &&
        p3 == p && u1 == u && p4 == p && n2 == 1 && q1 == q &&
        fresh [p, a] z && fresh [p, a, z] b && fresh [p, a, z, b] u &&
        fresh [p, a, z, b, u] q && fresh [p, a, z, b, u, q] v then
      walk self q 257 [p, a, z, b, u, q, v] [(a, ⟨.acc, 1⟩), (v, ⟨.pred, 1⟩)] tail
    else .error .shape
  | _ => .error .shape

/-- Recognize one recursive declaration. Two parameters, owned object then i64, returning i64.
The result is the scalar step, or a refusal when the shape, a binder, an operator, a call, the
argument order, or the expanded size is not the countdown candidate. -/
def recognize (d : LNIR0.Decl) : Except Refusal WordExpr :=
  -- Never allow the recursive symbol to alias a runtime shim.
  if !d.recursive || d.name.startsWith "lean_native_rt_" then .error .shape
  else
    match d.params, d.retTy with
    | [p, a], .scalar .i64 =>
      if !p.borrow && !a.borrow && p.ty == .obj && a.ty == .scalar .i64 && p.id != a.id then
        matchBody d.name p.id a.id d.body
      else .error .shape
    | _, _ => .error .shape


end LeanNative.Countdown.Match
