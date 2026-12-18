import LeanNative.IR.Types
import LeanNative.IR.LNIR0

/-!
# Pass 4: Word Peepholes (`LeanNative.Transform.WordPeephole`)

Deterministic verified default pass #4:
1. Constant folding on scalar `.word` literals.
2. Algebraic, bitwise, and strength-reduction identities across `.i1`, `.i8`, `.i16`, `.i32`, `.i64`, `.usize`:
   - `x + 0 → copy x`, `0 + x → copy x`
   - `(x + c) - c → copy x`, `(x + c1) + c2 → x + clamp (c1 + c2)`
   - `(x &&& m1) &&& m2 → x &&& clamp (m1 &&& m2)`
   - `x - 0 → copy x`, `x - x → 0`
   - `x * 1 → copy x`, `1 * x → copy x`, `x * 0 → 0`, `0 * x → 0`
   - `x / 1 → copy x`, `x % 1 → 0`
   - Power-of-2 strength reduction (`k ∈ [1, width - 1]`):
     `x * 2^k → x <<< k`, `x / 2^k → x >>> k`, `x % 2^k → x &&& (2^k - 1)`
   - `x &&& 0 → 0`, `x &&& mask → copy x`, `x &&& x → copy x`
   - `x ||| 0 → copy x`, `x ||| mask → mask`, `x ||| x → copy x`
   - `x ^^^ 0 → copy x`, `x ^^^ x → 0`, `(x ^^^ y) ^^^ y → copy x`
   - `x <<< 0 → copy x`, `x >>> 0 → copy x`
   - `~~~(~~~x) → copy x`, `-(-x) → copy x`
   - `select true t e → copy t`, `select false t e → copy e`, `select c x x → copy x`
-/

namespace LeanNative.Transform.WordPeephole

open LeanNative.IR
open LeanNative.IR.LNIR0

/-- Information tracked per SSA scalar `VarId` during word peephole rewriting. -/
inductive WordFact where
  | constWord (ty : ScalarTy) (bits : BitVec 64)
  | xorPair (ty : ScalarTy) (lhs rhs : VarId)
  | bitNot (ty : ScalarTy) (src : VarId)
  | arithNeg (ty : ScalarTy) (src : VarId)
  | addConst (ty : ScalarTy) (src : VarId) (c : BitVec 64)
  | andMask (ty : ScalarTy) (src : VarId) (m : BitVec 64)
  deriving Repr, DecidableEq, Inhabited

abbrev WordEnv := List (VarId × WordFact)

def factSafeForDst (dst : VarId) : WordFact → Bool
  | .constWord _ _ => true
  | .xorPair _ a b => dst != a && dst != b
  | .bitNot _ s => dst != s
  | .arithNeg _ s | .addConst _ s _ | .andMask _ s _ => dst != s

def eraseFact (wenv : WordEnv) (x : VarId) : WordEnv :=
  wenv.filter fun (id, f) => id != x && factSafeForDst x f

def bindFact (wenv : WordEnv) (x : VarId) (f : WordFact) : WordEnv :=
  let w1 := eraseFact wenv x
  if factSafeForDst x f then (x, f) :: w1 else w1

def lookupConst? (wenv : WordEnv) (x : VarId) (s : ScalarTy) : Option (BitVec 64) := do
  let (_, f) ← wenv.find? (·.1 == x)
  match f with
  | .constWord s' bv => if s == s' then some (s.clamp bv) else none
  | _ => none

def lookupAnyConst? (wenv : WordEnv) (x : VarId) : Option (ScalarTy × BitVec 64) := do
  let (_, f) ← wenv.find? (·.1 == x)
  match f with
  | .constWord s bv => some (s, s.clamp bv)
  | _ => none

def lookupFact? (wenv : WordEnv) (x : VarId) : Option WordFact :=
  (wenv.find? (·.1 == x)).map Prod.snd

/-- Exact base-2 logarithm `k` (`1 ≤ k < s.bits`) when `c` is an exact power of two `1 <<< k`. -/
def exactPow2Shift? (s : ScalarTy) (c : BitVec 64) : Option Nat :=
  let cc := s.clamp c
  let rec search : Nat → Option Nat
    | 0 => none
    | k + 1 =>
      if k ≥ 1 && k < s.bits && cc == (1#64 <<< BitVec.ofNat 64 k) then some k
      else search k
  search s.bits

/-- Rewritten instruction step emitted by `rewriteOp`. -/
inductive RewrittenStep where
  | lit (l : Lit)
  | op (newOp : PrimOp) (newArgs : List VarId)
  | litThenFactOp (ty : ScalarTy) (bits : BitVec 64) (newOp : PrimOp) (src : VarId)
  | litThenOp (tmpLit : Lit) (newOp : PrimOp) (argBeforeTmp : VarId)
  deriving Repr, DecidableEq

/-- Pure word-level algebraic & bitwise peephole rules on `(op, args)` given `wenv`. -/
def rewriteOp (wenv : WordEnv) (op : PrimOp) (args : List VarId) : RewrittenStep :=
  match op, args with
  | .add s, [a, b] =>
    match lookupConst? wenv a s, lookupConst? wenv b s with
    | some ca, some cb => .lit (.word s (s.clamp (ca + cb)))
    | _, some cb =>
      if cb == 0#64 then .op .copy [a]
      else match lookupFact? wenv a with
        | some (.addConst t x c) =>
          if s == t then .litThenFactOp s (s.clamp (c + cb)) (.add s) x else .op op args
        | _ => .op op args
    | some ca, _ => if ca == 0#64 then .op .copy [b] else .op op args
    | none, none => .op op args
  | .sub s, [a, b] =>
    if a == b then .lit (.word s 0#64)
    else
      match lookupConst? wenv a s, lookupConst? wenv b s with
      | some ca, some cb => .lit (.word s (s.clamp (ca - cb)))
      | _, some cb =>
        if cb == 0#64 then .op .copy [a]
        else match lookupFact? wenv a with
          | some (.addConst t x c) =>
            if s == t && c == cb then .op .copy [x] else .op op args
          | _ => .op op args
      | _, _ => .op op args
  | .mul s, [a, b] =>
    match lookupConst? wenv a s, lookupConst? wenv b s with
    | some ca, some cb => .lit (.word s (s.clamp (ca * cb)))
    | _, some cb =>
      if cb == 0#64 then .lit (.word s 0#64)
      else if cb == 1#64 then .op .copy [a]
      else match exactPow2Shift? s cb with
        | some k => .litThenOp (.word s (BitVec.ofNat 64 k)) (.shl s) a
        | none => .op op args
    | some ca, _ =>
      if ca == 0#64 then .lit (.word s 0#64)
      else if ca == 1#64 then .op .copy [b]
      else match exactPow2Shift? s ca with
        | some k => .litThenOp (.word s (BitVec.ofNat 64 k)) (.shl s) b
        | none => .op op args
    | none, none => .op op args
  | .udiv s, [a, b] =>
    match lookupConst? wenv a s, lookupConst? wenv b s with
    | some ca, some cb =>
      .lit (.word s (if cb == 0#64 then 0#64 else s.clamp (ca / cb)))
    | _, some cb =>
      if cb == 1#64 then .op .copy [a]
      else match exactPow2Shift? s cb with
        | some k => .litThenOp (.word s (BitVec.ofNat 64 k)) (.lshr s) a
        | none => .op op args
    | _, _ => .op op args
  | .urem s, [a, b] =>
    match lookupConst? wenv a s, lookupConst? wenv b s with
    | some ca, some cb =>
      .lit (.word s (if cb == 0#64 then ca else s.clamp (ca % cb)))
    | _, some cb =>
      if cb == 1#64 then .lit (.word s 0#64)
      else match exactPow2Shift? s cb with
        | some k =>
          let mask := s.clamp ((1#64 <<< BitVec.ofNat 64 k) - 1#64)
          .litThenOp (.word s mask) (.band s) a
        | none => .op op args
    | _, _ => .op op args
  | .band s, [a, b] =>
    if a == b then .op .copy [a]
    else
      match lookupConst? wenv a s, lookupConst? wenv b s with
      | some ca, some cb => .lit (.word s (s.clamp (ca &&& cb)))
      | _, some cb =>
        if cb == 0#64 then .lit (.word s 0#64)
        else if cb == s.mask64 then .op .copy [a]
        else match lookupFact? wenv a with
          | some (.andMask t x m) =>
            if s == t then .litThenFactOp s (s.clamp (m &&& cb)) (.band s) x else .op op args
          | _ => .op op args
      | some ca, _ =>
        if ca == 0#64 then .lit (.word s 0#64)
        else if ca == s.mask64 then .op .copy [b]
        else .op op args
      | none, none => .op op args
  | .bor s, [a, b] =>
    if a == b then .op .copy [a]
    else
      match lookupConst? wenv a s, lookupConst? wenv b s with
      | some ca, some cb => .lit (.word s (s.clamp (ca ||| cb)))
      | _, some cb =>
        if cb == 0#64 then .op .copy [a]
        else if cb == s.mask64 then .lit (.word s s.mask64)
        else .op op args
      | some ca, _ =>
        if ca == 0#64 then .op .copy [b]
        else if ca == s.mask64 then .lit (.word s s.mask64)
        else .op op args
      | none, none => .op op args
  | .bxor s, [a, b] =>
    if a == b then .lit (.word s 0#64)
    else
      match lookupConst? wenv a s, lookupConst? wenv b s with
      | some ca, some cb => .lit (.word s (s.clamp (ca ^^^ cb)))
      | _, some cb => if cb == 0#64 then .op .copy [a] else .op op args
      | some ca, _ => if ca == 0#64 then .op .copy [b] else .op op args
      | none, none =>
        match lookupFact? wenv a with
        | some (.xorPair s' x y) =>
          if s == s' && y == b then .op .copy [x]
          else if s == s' && x == b then .op .copy [y]
          else .op op args
        | _ => .op op args
  | .shl s, [a, b] =>
    match lookupConst? wenv a s, lookupConst? wenv b s with
    | some ca, some cb => .lit (.word s (s.clamp (ca <<< (cb &&& s.shiftMask64))))
    | _, some cb => if (cb &&& s.shiftMask64) == 0#64 then .op .copy [a] else .op op args
    | _, _ => .op op args
  | .lshr s, [a, b] =>
    match lookupConst? wenv a s, lookupConst? wenv b s with
    | some ca, some cb => .lit (.word s (s.clamp (ca >>> (cb &&& s.shiftMask64))))
    | _, some cb => if (cb &&& s.shiftMask64) == 0#64 then .op .copy [a] else .op op args
    | _, _ => .op op args
  | .not s, [a] =>
    match lookupConst? wenv a s with
    | some ca => .lit (.word s (s.clamp (~~~ca)))
    | none =>
      match lookupFact? wenv a with
      | some (.bitNot s' x) => if s == s' then .op .copy [x] else .op op args
      | _ => .op op args
  | .neg s, [a] =>
    match lookupConst? wenv a s with
    | some ca => .lit (.word s (s.clamp (-ca)))
    | none =>
      match lookupFact? wenv a with
      | some (.arithNeg s' x) => if s == s' then .op .copy [x] else .op op args
      | _ => .op op args
  | .select _, [c, t, e] =>
    if t == e then .op .copy [t]
    else
      match lookupAnyConst? wenv c with
      | some (_, cb) =>
        if cb != 0#64 then .op .copy [t] else .op .copy [e]
      | none => .op op args
  | _, _ => .op op args

def opFacts (wenv : WordEnv) (dst : VarId) (op : PrimOp) (args : List VarId) : WordEnv :=
  match op, args with
  | .copy, [src] =>
    if dst == src then wenv
    else
      match lookupFact? wenv src with
      | some f => bindFact wenv dst f
      | none => eraseFact wenv dst
  | .bxor s, [a, b] => bindFact wenv dst (.xorPair s a b)
  | .not s, [a] => bindFact wenv dst (.bitNot s a)
  | .neg s, [a] => bindFact wenv dst (.arithNeg s a)
  | _, _ => eraseFact wenv dst

def wordOpFacts (wenv : WordEnv) (dst : VarId) (op : PrimOp) (args : List VarId) : WordEnv :=
  match op, args with
  | .add s, [a, b] =>
    match lookupConst? wenv b s with
    | some c => bindFact wenv dst (.addConst s a c)
    | none => eraseFact wenv dst
  | .band s, [a, b] =>
    match lookupConst? wenv b s with
    | some m => bindFact wenv dst (.andMask s a m)
    | none => eraseFact wenv dst
  | _, _ => opFacts wenv dst op args

mutual

def peepholeAlt (wenv : WordEnv) (nextVar : Nat) : Alt Code → Alt Code × Nat
  | .ctorAlt tag ob sb body =>
    let w' := (ob ++ sb.map Prod.fst).foldl eraseFact wenv
    let (b', nv') := peepholeCode w' nextVar body
    (.ctorAlt tag ob sb b', nv')
  | .litAlt l body =>
    let (b', nv') := peepholeCode wenv nextVar body
    (.litAlt l b', nv')

def peepholeAltList (wenv : WordEnv) (nextVar : Nat) : List (Alt Code) → List (Alt Code) × Nat
  | [] => ([], nextVar)
  | a :: rest =>
    let (a', nv1) := peepholeAlt wenv nextVar a
    let (rest', nv2) := peepholeAltList wenv nv1 rest
    (a' :: rest', nv2)

def peepholeOpt (wenv : WordEnv) (nextVar : Nat) : Option Code → Option Code × Nat
  | none => (none, nextVar)
  | some d =>
    let (d', nv') := peepholeCode wenv nextVar d
    (some d', nv')

/-- Traverse `LNIR0.Code` applying word peepholes, allocating fresh temporaries above `nextVar` for strength reduction and reassociation. -/
def peepholeCode (wenv : WordEnv) (nextVar : Nat) : Code → Code × Nat
  | .letLit dst ty lit k =>
    let wenv' :=
      match lit with
      | .word s bv => bindFact wenv dst (.constWord s (s.clamp bv))
      | _ => eraseFact wenv dst
    let (k', nv') := peepholeCode wenv' nextVar k
    (.letLit dst ty lit k', nv')
  | .letOp dst ty op args k =>
    match rewriteOp wenv op args with
    | .lit (.word s bv) =>
      let wenv' := bindFact wenv dst (.constWord s (s.clamp bv))
      let (k', nv') := peepholeCode wenv' nextVar k
      (.letLit dst ty (.word s (s.clamp bv)) k', nv')
    | .lit l =>
      let (k', nv') := peepholeCode (eraseFact wenv dst) nextVar k
      (.letLit dst ty l k', nv')
    | .litThenOp (.word s bv) newOp lhs =>
      let tmp := nextVar
      let wenv1 := bindFact wenv tmp (.constWord s (s.clamp bv))
      let wenv2 := eraseFact wenv1 dst
      let (k', nv') := peepholeCode wenv2 (nextVar + 1) k
      (.letLit tmp (.scalar s) (.word s (s.clamp bv))
        (.letOp dst ty newOp [lhs, tmp] k'), nv')
    | .litThenOp l newOp lhs =>
      let tmp := nextVar
      let (k', nv') := peepholeCode (eraseFact wenv dst) (nextVar + 1) k
      (.letLit tmp ty l (.letOp dst ty newOp [lhs, tmp] k'), nv')
    | .litThenFactOp s bv newOp src =>
      -- The fact's source can differ from both original operands.
      let tmp := max nextVar (src + 1)
      let wenv1 := bindFact wenv tmp (.constWord s (s.clamp bv))
      let wenv2 := wordOpFacts wenv1 dst newOp [src, tmp]
      let (k', nv') := peepholeCode wenv2 (tmp + 1) k
      (.letLit tmp (.scalar s) (.word s (s.clamp bv))
        (.letOp dst ty newOp [src, tmp] k'), nv')
    | .op newOp newArgs =>
      let (k', nv') := peepholeCode (wordOpFacts wenv dst newOp newArgs) nextVar k
      (.letOp dst ty newOp newArgs k', nv')
  | .alloc dst tag objs scs k =>
    let (k', nv') := peepholeCode (eraseFact wenv dst) nextVar k
    (.alloc dst tag objs scs k', nv')
  | .reuse dst slot tag objs scs k =>
    let (k', nv') := peepholeCode (eraseFact (eraseFact wenv slot) dst) nextVar k
    (.reuse dst slot tag objs scs k', nv')
  | .rcInc src n k =>
    let (k', nv') := peepholeCode wenv nextVar k
    (.rcInc src n k', nv')
  | .rcDec src n k =>
    let (k', nv') := peepholeCode (eraseFact wenv src) nextVar k
    (.rcDec src n k', nv')
  | .call dst ty fn args k =>
    let (k', nv') := peepholeCode (eraseFact wenv dst) nextVar k
    (.call dst ty fn args k', nv')
  | .cases scrut alts def? =>
    let (alts', nv1) := peepholeAltList wenv nextVar alts
    let (def', nv2) := peepholeOpt wenv nv1 def?
    (.cases scrut alts' def', nv2)
  | .jp id params body k =>
    let wBody := params.foldl (fun acc p => eraseFact acc p.id) wenv
    let (b', nv1) := peepholeCode wBody nextVar body
    let (k', nv2) := peepholeCode wenv nv1 k
    (.jp id params b' k', nv2)
  | .jmp id args =>
    (.jmp id args, nextVar)
  | .guard cond fast ref =>
    let (f', nv1) := peepholeCode wenv nextVar fast
    let (r', nv2) := peepholeCode wenv nv1 ref
    (.guard cond f' r', nv2)
  | .ret src => (.ret src, nextVar)
  | .unreachable => (.unreachable, nextVar)

end

def runDecl (d : Decl) : Decl :=
  let (body', _) := peepholeCode [] (d.maxVar + 1) d.body
  { d with body := body' }

def runModule (m : Module) : Module :=
  { m with decls := m.decls.map runDecl }

end LeanNative.Transform.WordPeephole
