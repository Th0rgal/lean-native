import LeanNative.Proofs.Passes.PerceusFrag

/-!
# The ownership checker (`LeanNative.Proofs.Passes.OwnCheck`)

A decidable checker for Lean's reference-counting discipline on `LNIR0` code. It tracks,
statically, which variables hold an owned reference (a *token*) and which ones only borrow.

* Variables are grouped into alias classes: `y := copy x` puts `y` in the class of `x`. A class
  is named by its first variable.
* Each class has a token count and a kind: `0` owned (protected only by its tokens), `1`
  non-pointer of any shape (word and `unit` literals, scalar results), `2` stable (borrowed from
  the caller, so reachable from the caller's tokens for the whole frame), `3` derived (`projObj`
  or a `cases` field of its parent class), `4` immediate (`imm` literals, `box`, `fnAddr`).
* A class is usable when it holds a token, has kind `1`, `2` or `4`, or is derived from a usable
  parent. Every read needs a usable variable. `rcDec x n`, an owned argument, an `alloc` field and
  `ret` consume tokens (free for kind `4`, impossible for kind `1`); `rcInc x n` adds `n`.
  Kind `1` values may be words, which Perceus must never treat as an object: a fused
  `rcDec x 1` on a word makes the optimized `reuse` fail (`OwnReject.wordSlotModule`).
* Calls follow the callee's signature (the parameters' `borrow` flags and types; `extSig` for
  external functions). A borrowed argument must still be usable after the owned arguments are
  consumed and must not have kind `1`; a scalar position needs a non-pointer class.
* A join point records the tokens its body needs (`need`); every `jmp` must still hold them
  after paying for the owned arguments. Borrowed join-point arguments must be stable.
* `reuse` in the input is rejected; every bound variable must be fresh (SSA).

The checker says nothing about fusion sites: under the runtime invariant
`rc a ≥ heap references to a + tokens for a` (`OwnHeap`), a fused `rcDec slot 1` that frees a
cell frees one that nothing else can reach.
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0

/-- Class information: tokens, kind, parent. -/
abbrev CInfo := Nat × Nat × VarId

/-- Look up the first entry for a key. -/
def lk {α : Type} (l : List (VarId × α)) (x : VarId) : Option α := (l.find? (·.1 == x)).map (·.2)

/-- Usability of a class; parents of derived classes are older, so they come later in the list. -/
def usableL : List (VarId × CInfo) → VarId → Bool
  | [], _ => false
  | (c', t, k, p) :: rest, c =>
    if c' == c then t != 0 || k == 1 || k == 2 || k == 4 || (k == 3 && usableL rest p)
    else usableL rest c

/-- Stable classes: borrowed from the caller (or non-pointer), possibly through projections. -/
def stableL : List (VarId × CInfo) → VarId → Bool
  | [], _ => false
  | (c', _, k, p) :: rest, c =>
    if c' == c then k == 1 || k == 2 || k == 4 || (k == 3 && stableL rest p) else stableL rest c

/-- Static state: variable classes, class information, join-point needs. -/
abbrev OSt := List (VarId × VarId) × List (VarId × CInfo) ×
  List (JoinPointId × List (VarId × Nat) × List Param × List VarId)

def varU (S : OSt) (x : VarId) : Bool :=
  match lk S.1 x with
  | some c => usableL S.2.1 c
  | none => false

def varStable (S : OSt) (x : VarId) : Bool :=
  match lk S.1 x with
  | some c => stableL S.2.1 c
  | none => false

def varNonPtr (S : OSt) (x : VarId) : Bool :=
  match lk S.1 x with
  | some c => match lk S.2.1 c with
    | some (_, k, _) => k == 1 || k == 4
    | none => false
  | none => false

/-- The class may hold a word or `unit` (kind `1`), so it can never stand for an object. -/
def varAny (S : OSt) (x : VarId) : Bool :=
  match lk S.1 x with
  | some c => match lk S.2.1 c with
    | some (_, k, _) => k == 1
    | none => true
  | none => true

def setTok (I : List (VarId × CInfo)) (c : VarId) (t : Nat) : List (VarId × CInfo) :=
  I.map (fun e => if e.1 == c then (e.1, t, e.2.2) else e)

/-- Bind a fresh variable to a new class. -/
def fresh (S : OSt) (x : VarId) (i : CInfo) : Option OSt :=
  if (lk S.1 x).isSome then none else some ((x, x) :: S.1, (x, i) :: S.2.1, S.2.2)

/-- Bind a fresh variable into the class of `y`. -/
def alias (S : OSt) (x y : VarId) : Option OSt :=
  if (lk S.1 x).isSome then none
  else match lk S.1 y with
    | some c => some ((x, c) :: S.1, S.2.1, S.2.2)
    | none => none

/-- Consume `n` tokens of the class of `x`: free for immediates, impossible for kind `1` (a word
    or `unit` must never be spent as an object: Perceus would fuse it). -/
def take (S : OSt) (x : VarId) (n : Nat) : Option OSt :=
  match lk S.1 x with
  | none => none
  | some c => match lk S.2.1 c with
    | none => none
    | some (t, k, _) =>
      if k == 4 then some S
      else if k == 1 then none
      else if n ≤ t then some (S.1, setTok S.2.1 c (t - n), S.2.2) else none

/-- Add `n` tokens to the class of `x` (no-op for non-pointer classes). -/
def give (S : OSt) (x : VarId) (n : Nat) : Option OSt :=
  match lk S.1 x with
  | none => none
  | some c => match lk S.2.1 c with
    | none => none
    | some (t, k, _) => if k == 1 || k == 4 then some S else some (S.1, setTok S.2.1 c (t + n), S.2.2)

def tokOf (S : OSt) (c : VarId) : Nat :=
  match lk S.2.1 c with
  | some (t, _, _) => t
  | none => 0

/-- Pay for the arguments of a call or jump: owned object positions consume a token, scalar
    positions need a non-pointer class. Borrowed positions are checked afterwards (`argsBorrowOK`). -/
def payArgs (S : OSt) : List Param → List VarId → Option OSt
  | [], [] => some S
  | p :: ps, x :: xs =>
    if p.ty != .obj then (if varNonPtr S x then payArgs S ps xs else none)
    else if p.borrow then payArgs S ps xs
    else match take S x 1 with
      | some S' => payArgs S' ps xs
      | none => none
  | _, _ => none

/-- A borrowed jump argument whose class the body never names keeps a token for the body's whole
    run (it moves to the body's credit). -/
def keptFor (S : OSt) (rel : List VarId) (x : VarId) : Bool :=
  match lk S.1 x with
  | some c => !rel.contains c && tokOf S c != 0
  | none => false

/-- Borrowed object positions of a call: usable after paying. -/
def argsBorrowOK (S : OSt) : List Param → List VarId → Bool
  | p :: ps, x :: xs =>
    (if p.ty == .obj && p.borrow then varU S x && !varAny S x else true) && argsBorrowOK S ps xs
  | _, _ => true

/-- Borrowed object positions of a jump: stable, or kept by a token the body never names. -/
def argsBorrowJmp (S : OSt) (rel : List VarId) : List Param → List VarId → Bool
  | p :: ps, x :: xs =>
    (if p.ty == .obj && p.borrow then (varStable S x || keptFor S rel x) && !varAny S x else true) &&
      argsBorrowJmp S rel ps xs
  | _, _ => true

/-- Bind parameters of a declaration or join point. -/
def bindParams (S : OSt) : List Param → Option OSt
  | [] => some S
  | p :: ps =>
    let i : CInfo := if p.ty != .obj then (0, 1, 0) else if p.borrow then (0, 2, 0) else (1, 0, 0)
    match fresh S p.id i with
    | some S' => bindParams S' ps
    | none => none

mutual
def jumpsAlt (id : JoinPointId) : Alt Code → Bool
  | .ctorAlt _ _ _ b => jumps id b
  | .litAlt _ b => jumps id b

def jumpsAltList (id : JoinPointId) : List (Alt Code) → Bool
  | [] => false
  | a :: rest => jumpsAlt id a || jumpsAltList id rest

/-- Does the code jump to `id` (ignoring shadowing, which only over-approximates)? -/
def jumps (id : JoinPointId) : Code → Bool
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => jumps id k
  | .cases _ alts d => jumpsAltList id alts || (match d with | some c => jumps id c | none => false)
  | .jp _ _ b k => jumps id b || jumps id k
  | .jmp j _ => j == id
  | .guard _ f r => jumps id f || jumps id r
  | .ret _ | .unreachable => false
end

/-- Classes the body needs: classes of variables it mentions and the needs of the join points it
    jumps to, closed under parents. -/
def relevant (S : OSt) (body : Code) : List VarId :=
  let base := (S.1.filter (fun e => body.usesVar e.1)).map (·.2) ++
    (S.2.2.filter (fun e => jumps e.1 body)).flatMap (fun e => e.2.1.map (·.1))
  S.2.1.foldl (fun acc e => if acc.contains e.1 && e.2.2.1 == 3 then e.2.2.2 :: acc else acc) base

/-- The tokens a join-point body may use. -/
def needOf (S : OSt) (rel : List VarId) : List (VarId × Nat) :=
  S.2.1.filterMap (fun e => if rel.contains e.1 && e.2.1 != 0 then some (e.1, e.2.1) else none)

/-- The body's view: tokens of irrelevant classes dropped. -/
def restrict (S : OSt) (rel : List VarId) : List (VarId × CInfo) :=
  S.2.1.map (fun e => if rel.contains e.1 then e else (e.1, 0, e.2.2))

/-- Bind case fields: object fields derive from the scrutinee's class, scalars are non-pointer. -/
def bindFields (S : OSt) (par : VarId) : List VarId → Option OSt
  | [] => some S
  | x :: xs => match fresh S x (0, 3, par) with
    | some S' => bindFields S' par xs
    | none => none

def bindScalars (S : OSt) : List (VarId × ScalarTy) → Option OSt
  | [] => some S
  | (x, _) :: xs => match fresh S x (0, 1, 0) with
    | some S' => bindScalars S' xs
    | none => none

def takeAll (S : OSt) : List VarId → Option OSt
  | [] => some S
  | x :: xs => match take S x 1 with
    | some S' => takeAll S' xs
    | none => none

/-- Literals: immediates (kind `4`) may stand for objects; words and `unit` (kind `1`) may not. -/
def litInfo : Lit → CInfo
  | .imm _ => (0, 4, 0)
  | _ => (0, 1, 0)

/-- Callee signature: parameters and whether the result is a non-pointer. -/
abbrev Sig := String → Nat → List Param × Bool

mutual

def okAlt (sig : Sig) (rt : Bool) (S : OSt) (sc : VarId) : Alt Code → Bool
  | .ctorAlt _ ob sb body =>
    match lk S.1 sc with
    | none => false
    | some c => match bindFields S c ob with
      | none => false
      | some S1 => match bindScalars S1 sb with
        | none => false
        | some S2 => okCode sig rt S2 body
  | .litAlt _ body => okCode sig rt S body

def okAltList (sig : Sig) (rt : Bool) (S : OSt) (sc : VarId) : List (Alt Code) → Bool
  | [] => true
  | a :: rest => okAlt sig rt S sc a && okAltList sig rt S sc rest

def okOpt (sig : Sig) (rt : Bool) (S : OSt) : Option Code → Bool
  | none => true
  | some d => okCode sig rt S d

/-- **The ownership checker.** `rt`: the declaration returns a non-pointer. -/
def okCode (sig : Sig) (rt : Bool) (S : OSt) : Code → Bool
  | .letLit dst _ lit k => match fresh S dst (litInfo lit) with
    | some S' => okCode sig rt S' k
    | none => false
  | .letOp dst _ op args k =>
    args.all (varU S) &&
    (match (match op, args with
      | .copy, [x] => alias S dst x
      | .projObj _, [x] => (match lk S.1 x with
        | some c => fresh S dst (0, 3, c)
        | none => none)
      | .box _, _ | .fnAddr _, _ => fresh S dst (0, 4, 0)
      | _, _ => fresh S dst (0, 1, 0)) with
    | some S' => okCode sig rt S' k
    | none => false)
  | .alloc dst _ objs scs k =>
    scs.all (fun e => varU S e.1) &&
    (match takeAll S objs with
    | some S1 => match fresh S1 dst (1, 0, 0) with
      | some S2 => okCode sig rt S2 k
      | none => false
    | none => false)
  | .reuse _ _ _ _ _ _ => false
  | .rcInc src n k =>
    varU S src && (match give S src n with
    | some S' => okCode sig rt S' k
    | none => false)
  | .rcDec src n k =>
    varU S src && (match take S src n with
    | some S' => okCode sig rt S' k
    | none => false)
  | .call dst _ fn args k =>
    let sg := sig fn args.length
    args.all (varU S) && sg.1.length == args.length &&
    (match payArgs S sg.1 args with
    | some S1 => argsBorrowOK S1 sg.1 args &&
      (match fresh S1 dst (if sg.2 then (0, 1, 0) else (1, 0, 0)) with
      | some S2 => okCode sig rt S2 k
      | none => false)
    | none => false)
  | .cases sc alts d => varU S sc && okAltList sig rt S sc alts && okOpt sig rt S d
  | .jp id ps body k =>
    let rel := relevant S body
    let J' := (id, needOf S rel, ps, rel) :: S.2.2.filter (·.1 != id)
    (match bindParams (S.1, restrict S rel, J') ps with
    | some Sb => okCode sig rt Sb body
    | none => false) &&
    okCode sig rt (S.1, S.2.1, J') k
  | .jmp id args =>
    args.all (varU S) &&
    (match S.2.2.find? (·.1 == id) with
    | some (_, need, ps, rel) => ps.length == args.length &&
      (match payArgs S ps args with
      | some S1 => argsBorrowJmp S1 rel ps args && need.all (fun e => decide (e.2 ≤ tokOf S1 e.1))
      | none => false)
    | none => false)
  | .guard cond f r => cond.readVars.all (varU S) && okCode sig rt S f && okCode sig rt S r
  | .ret x => varU S x && (if rt then varNonPtr S x else (take S x 1).isSome)
  | .unreachable => true

end

/-- Check one declaration. -/
def okDecl (sig : Sig) (d : Decl) : Bool :=
  match bindParams ([], [], []) d.params with
  | some S => okCode sig (d.retTy != .obj) S d.body
  | none => false

/-- The signature of a module: its own declarations (first by name), `extSig` otherwise. -/
def sigOf (extSig : Sig) (m : Module) : Sig := fun fn n =>
  match m.decls.find? (·.name == fn) with
  | some d => (d.params, d.retTy != .obj)
  | none => extSig fn n

/-- **The ownership fragment.** -/
def OwnOK (extSig : Sig) (m : Module) : Prop := ∀ d ∈ m.decls, okDecl (sigOf extSig m) d = true

instance (extSig : Sig) : DecidablePred (OwnOK extSig) := fun m =>
  inferInstanceAs (Decidable (∀ d ∈ m.decls, _ = true))

end LeanNative.Proofs.Passes.Own
