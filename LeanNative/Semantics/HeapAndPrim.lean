import LeanNative.IR.Types
import LeanNative.IR.LNIR0

/-!
# `LNIR0` Values, Reference-Counted Heap & Primitive Operators (`LeanNative.Semantics.HeapAndPrim`)

Operational value domain (`Val`, `HeapObj`, `Heap`), Perceus reference counting (`heapAlloc`,
`heapRcInc`, `heapRcDec`, `heapReuse`), pure scalar/projection evaluation (`evalLit`, `evalPrimOp`),
read-only pre-mutation guard evaluation (`evalGuard`), and LCNF `cases` pattern matching (`matchCases`).
-/

namespace LeanNative.Semantics

open LeanNative.IR
open LeanNative.IR.LNIR0

inductive Val where
  | word (ty : ScalarTy) (bits : BitVec 64)
  | imm  (tag : Nat)
  | ptr  (addr : Addr)
  | unit
  deriving Repr, DecidableEq, Inhabited, BEq

structure HeapObj where
  rc      : Nat
  tag     : Nat
  objs    : List Val
  scalars : List (ScalarTy × BitVec 64)
  deriving Repr, DecidableEq, Inhabited, BEq

structure Heap where
  cells    : List (Addr × HeapObj) := []
  nextAddr : Addr := 0
  deriving Repr, DecidableEq, Inhabited, BEq

abbrev VarEnv := List (VarId × Val)

/-- Lexically scoped join-point closure capturing both its variable environment `capEnv` and
    its enclosing join-point environment `capJps` (so jumps inside `body` see `self` + `capJps`,
    never dynamically inner join points declared later in `k`). -/
inductive JPEntry where
  | mk (id : JoinPointId) (params : List Param) (capEnv : VarEnv) (capJps : List JPEntry) (body : Code)
  deriving Repr

def JPEntry.id : JPEntry → JoinPointId
  | .mk i _ _ _ _ => i

abbrev JPEnv := List JPEntry

def VarEnv.lookup? (env : VarEnv) (x : VarId) : Option Val :=
  (env.find? (·.1 == x)).map (·.2)

def VarEnv.bind (env : VarEnv) (x : VarId) (v : Val) : VarEnv :=
  (x, v) :: env.filter (·.1 != x)

def bindParamList : List Param → List Val → VarEnv → Option VarEnv
  | [], [], env => some env
  | p :: ps, v :: vs, env => bindParamList ps vs (env.bind p.id v)
  | _, _, _ => none

def Heap.lookup? (h : Heap) (a : Addr) : Option HeapObj :=
  match h.cells.find? (·.1 == a) with
  | some (_, o) => if o.rc ≥ 1 then some o else none
  | none => none

def Heap.isLive (h : Heap) (a : Addr) : Bool := (h.lookup? a).isSome

def Heap.writeCell (h : Heap) (a : Addr) (o : HeapObj) : Heap :=
  { h with cells := (a, o) :: h.cells.filter (·.1 != a) }

def Heap.eraseCell (h : Heap) (a : Addr) : Heap :=
  { h with cells := h.cells.filter (·.1 != a) }

def valWellFormed (h : Heap) : Val → Bool
  | .ptr a => h.isLive a
  | .word _ _ | .imm _ | .unit => true

def heapAlloc (h : Heap) (tag : Nat) (objs : List Val)
    (scalars : List (ScalarTy × BitVec 64)) : Option (Val × Heap) :=
  if !objs.all (valWellFormed h) then none
  else
    let a := h.nextAddr
    let cell : HeapObj := { rc := 1, tag := tag, objs := objs, scalars := scalars }
    some (.ptr a, { (h.writeCell a cell) with nextAddr := a + 1 })

def heapRcInc (h : Heap) (v : Val) (n : Nat) : Option Heap :=
  if n == 0 then
    if valWellFormed h v then some h else none
  else match v with
    | .word _ _ | .imm _ | .unit => some h
    | .ptr a =>
      match h.lookup? a with
      | none => none
      | some o => some (h.writeCell a { o with rc := o.rc + n })

mutual
/-- Fuel is consumed ONLY when a cell's `rc` drops to `0` and is erased (`h.cells.length` strictly shrinks). -/
def heapRcDecAux : Nat → Heap → Val → Nat → Option Heap
  | _, h, v, 0 => if valWellFormed h v then some h else none
  | _, h, .word _ _, _ | _, h, .imm _, _ | _, h, .unit, _ => some h
  | fuel, h, .ptr a, n => do
    let o ← h.lookup? a
    if o.rc < n then none
    else if n < o.rc then some (h.writeCell a { o with rc := o.rc - n })
    else
      match fuel with
      | 0 => none
      | fuel' + 1 => heapRcDecList fuel' (h.eraseCell a) o.objs

def heapRcDecList : Nat → Heap → List Val → Option Heap
  | _, h, [] => some h
  | fuel, h, v :: vs => do
    let h1 ← heapRcDecAux fuel h v 1
    heapRcDecList fuel h1 vs
end

def heapRcDec (h : Heap) (v : Val) (n : Nat) : Option Heap :=
  heapRcDecAux h.cells.length h v n

/-- Perceus `rc == 1` conditional in-place reuse: drops `o.objs` before checking new `objs` liveness
    (catching dangling un-incremented children and self-cycles) and checks exact scalar layout. -/
def heapReuse (h : Heap) (slotVal : Val) (tag : Nat) (objs : List Val)
    (scalars : List (ScalarTy × BitVec 64)) : Option (Val × Heap) :=
  match slotVal with
  | .imm _ => heapAlloc h tag objs scalars
  | .ptr a => do
    let o ← h.lookup? a
    if o.rc == 1 then
      let hDropped ← heapRcDecList h.cells.length (h.eraseCell a) o.objs
      if !objs.all (valWellFormed hDropped) then none
      else if o.objs.length == objs.length && o.scalars.map Prod.fst == scalars.map Prod.fst then
        let cell : HeapObj := { rc := 1, tag := tag, objs := objs, scalars := scalars }
        some (.ptr a, hDropped.writeCell a cell)
      else
        heapAlloc hDropped tag objs scalars
    else
      let hDec ← heapRcDec h (.ptr a) 1
      heapAlloc hDec tag objs scalars
  | _ => none

/-- Look up a scalar of exact type `s` at byte offset `off` inside a constructor's scalar payload list. -/
def lookupScalarAtByte? : Nat → ScalarTy → List (ScalarTy × BitVec 64) → Option (BitVec 64)
  | _, _, [] => none
  | 0, s, (sStored, bv) :: _ =>
    if sStored == s then some (s.clamp bv) else none
  | off, s, (sStored, _) :: rest =>
    let w := sStored.byteSize
    if off < w then none else lookupScalarAtByte? (off - w) s rest

def evalLit : Lit → Val
  | .word ty bits => .word ty (ty.clamp bits)
  | .imm tag => .imm tag
  | .unit => .unit

/-- Deterministic code-pointer tag of C symbol `sym` (`PrimOp.fnAddr`): a fold over its characters,
    below `2 ^ 62` so it fits a 64-bit closure header word and a tagged immediate. -/
def fnSymTag (sym : String) : Nat :=
  (sym.toList.foldl (fun acc c => acc * 131 + c.toNat) 0) % 2 ^ 62

theorem fnSymTag_lt (sym : String) : fnSymTag sym < 2 ^ 62 :=
  Nat.mod_lt _ (by decide)

def evalPrimOp (op : PrimOp) (args : List Val) (h : Heap) : Option Val :=
  let bVal (c : Bool) (ty : ScalarTy) : Val := .word ty (if c then 1#64 else 0#64)
  match op, args with
  | .copy, [v] => if valWellFormed h v then some v else none
  | .add s, [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (.word s (s.clamp (a + b))) else none
  | .sub s, [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (.word s (s.clamp (a - b))) else none
  | .mul s, [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (.word s (s.clamp (a * b))) else none
  | .udiv s, [.word s1 a, .word s2 b] =>
    if s == s1 && s == s2 then
      let ca := s.clamp a; let cb := s.clamp b
      some (.word s (if cb == 0#64 then 0#64 else s.clamp (ca / cb)))
    else none
  | .urem s, [.word s1 a, .word s2 b] =>
    if s == s1 && s == s2 then
      let ca := s.clamp a; let cb := s.clamp b
      some (.word s (if cb == 0#64 then ca else s.clamp (ca % cb)))
    else none
  | .sdiv s, [.word s1 a, .word s2 b] =>
    if s == s1 && s == s2 then
      let ca := s.clamp a; let cb := s.clamp b
      if cb == 0#64 then some (.word s 0#64)
      else if ca == s.intMin64 && cb == s.mask64 then some (.word s s.intMin64)
      else some (.word s (s.clamp (BitVec.sdiv (s.signExtendTo64 ca) (s.signExtendTo64 cb))))
    else none
  | .srem s, [.word s1 a, .word s2 b] =>
    if s == s1 && s == s2 then
      let ca := s.clamp a; let cb := s.clamp b
      if cb == 0#64 then some (.word s ca)
      else if ca == s.intMin64 && cb == s.mask64 then some (.word s 0#64)
      else some (.word s (s.clamp (BitVec.srem (s.signExtendTo64 ca) (s.signExtendTo64 cb))))
    else none
  | .band s, [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (.word s (s.clamp (a &&& b))) else none
  | .bor s, [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (.word s (s.clamp (a ||| b))) else none
  | .bxor s, [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (.word s (s.clamp (a ^^^ b))) else none
  | .shl s, [.word s1 a, .word s2 b] =>
    if s == s1 && s == s2 then some (.word s (s.clamp ((s.clamp a) <<< (b &&& s.shiftMask64)))) else none
  | .lshr s, [.word s1 a, .word s2 b] =>
    if s == s1 && s == s2 then some (.word s (s.clamp ((s.clamp a) >>> (b &&& s.shiftMask64)))) else none
  | .ashr s, [.word s1 a, .word s2 b] =>
    if s == s1 && s == s2 then
      some (.word s (s.clamp ((s.signExtendTo64 a).sshiftRight' (b &&& s.shiftMask64))))
    else none
  | .eq s, [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (bVal (s.clamp a == s.clamp b) .i1) else none
  | .ne s, [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (bVal (s.clamp a != s.clamp b) .i1) else none
  | .ult s, [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (bVal ((s.clamp a).ult (s.clamp b)) .i1) else none
  | .ule s, [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (bVal ((s.clamp a).ule (s.clamp b)) .i1) else none
  | .slt s, [.word s1 a, .word s2 b] =>
    if s == s1 && s == s2 then
      some (bVal ((s.signExtendTo64 a).slt (s.signExtendTo64 b)) .i1)
    else none
  | .sle s, [.word s1 a, .word s2 b] =>
    if s == s1 && s == s2 then
      some (bVal ((s.signExtendTo64 a).sle (s.signExtendTo64 b)) .i1)
    else none
  | .not s, [.word s1 a] => if s == s1 then some (.word s (s.clamp (~~~a))) else none
  | .neg s, [.word s1 a] => if s == s1 then some (.word s (s.clamp (-a))) else none
  | .zext s1 s2, [.word sa a] => if s1 == sa && s1.bits ≤ s2.bits then some (.word s2 (s2.clamp (s1.clamp a))) else none
  | .sext s1 s2, [.word sa a] => if s1 == sa && s1.bits ≤ s2.bits then some (.word s2 (s2.clamp (s1.signExtendTo64 a))) else none
  | .trunc s1 s2, [.word sa a] => if s1 == sa && s2.bits ≤ s1.bits then some (.word s2 (s2.clamp a)) else none
  | .select s, [.word sc c, .word s1 t, .word s2 e] =>
    if s == s1 && s == s2 then some (.word s (if sc.clamp c != 0#64 then s.clamp t else s.clamp e)) else none
  | .box s, [.word s1 a] =>
    if s == s1 && s.bits ≤ 32 then some (.imm (s.clamp a).toNat) else none
  | .unbox s, [.imm n] =>
    if s.bits ≤ 32 then some (.word s (s.clamp (BitVec.ofNat 64 n))) else none
  | .projObj idx, [.ptr a] => (h.lookup? a).bind (·.objs[idx]?)
  | .projScalar byteOff s, [.ptr a] => do
    let o ← h.lookup? a
    let objBytes := o.objs.length * 8
    if byteOff < objBytes then none
    else
      let bv ← lookupScalarAtByte? (byteOff - objBytes) s o.scalars
      some (.word s bv)
  | .ctorTag, [.ptr a] => (h.lookup? a).map fun o => .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 o.tag))
  | .ctorTag, [.imm tag] => some (.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 tag)))
  | .isShared, [.ptr a] => (h.lookup? a).map fun o => bVal (o.rc != 1) .i8
  | .isShared, [.imm _] => some (bVal true .i8)
  | .fnAddr sym, [] => some (.imm (fnSymTag sym))
  | _, _ => none

def evalGuard (cond : GuardCond) (env : VarEnv) (h : Heap) : Option Bool :=
  match cond with
  | .constBool b => some b
  | .varTrue v => do
    match ← env.lookup? v with
    | .word s bits => some (s.clamp bits != 0#64)
    | _ => none
  | .wordEq s a b => do
    match ← env.lookup? a, ← env.lookup? b with
    | .word s1 va, .word s2 vb => if s == s1 && s == s2 then some (s.clamp va == s.clamp vb) else none
    | _, _ => none
  | .wordUlt s a b => do
    match ← env.lookup? a, ← env.lookup? b with
    | .word s1 va, .word s2 vb => if s == s1 && s == s2 then some ((s.clamp va).ult (s.clamp vb)) else none
    | _, _ => none
  | .nonZero s v => do
    match ← env.lookup? v with
    | .word s1 va => if s == s1 then some (s.clamp va != 0#64) else none
    | _ => none
  | .hasTag v tag => do
    match ← env.lookup? v with
    | .imm t => some (t == tag)
    | .ptr a => (h.lookup? a).map (·.tag == tag)
    | _ => none
  | .isUniqueObj v => do
    match ← env.lookup? v with
    | .ptr a => (h.lookup? a).map (·.rc == 1)
    | .imm _ => some false
    | _ => none
  | .ptrDisjoint a b => do
    match ← env.lookup? a, ← env.lookup? b with
    | .ptr pa, .ptr pb => if h.isLive pa && h.isLive pb then some (pa != pb) else none
    | _, _ => none
  | .conj g1 g2 => do
    let b1 ← evalGuard g1 env h
    let b2 ← evalGuard g2 env h
    some (b1 && b2)

def matchCases (scrut : Val) (h : Heap) (env : VarEnv) :
    List (Alt Code) → Option Code → Option (VarEnv × Code)
  | [], def? => def?.map (env, ·)
  | .litAlt l body :: rest, def? =>
    if evalLit l.normalized == scrut then some (env, body)
    else matchCases scrut h env rest def?
  | .ctorAlt tag ob sb body :: rest, def? =>
    match scrut with
    | .imm t =>
      if t == tag && ob.isEmpty && sb.isEmpty then some (env, body)
      else matchCases scrut h env rest def?
    | .ptr a =>
      match h.lookup? a with
      | none => none
      | some o =>
        if o.tag == tag then
          if ob.isEmpty && sb.isEmpty then some (env, body)
          else if ob.length == o.objs.length && sb.map Prod.snd == o.scalars.map Prod.fst then
            let env1 := (ob.zip o.objs).foldl (fun e (x, v) => e.bind x v) env
            let scVals := o.scalars.map fun (s, bv) => Val.word s (s.clamp bv)
            let env2 := ((sb.map Prod.fst).zip scVals).foldl (fun e (x, v) => e.bind x v) env1
            some (env2, body)
          else none
        else matchCases scrut h env rest def?
    | _ => none

end LeanNative.Semantics
