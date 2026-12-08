import LeanNative.Semantics.HeapAndPrim
import LeanNative.Semantics.OmniEval
import LeanNative.Semantics.Equiv

/-!
# Wave 1 Coverage Contracts (`LeanNative.Semantics.Wave1Specs`)

Plain-Lean contracts for the four `LCNFIngest` rejection classes that block
`--backend=hybrid`:

1. `pap` / `fvar` closures stored as `HeapObj` tag `245`,
2. post-`expandResetReuse` exclusive field updates (`rc = 1`, no implicit decrement),
3. `ByteArray` / `Array` slices whose bounds are the live heap payload,
4. `lcVoid` erasure and `EST` `tag = 0` / `tag = 1` results, including `BaseIO`.

Every contract is a `Prop` over a candidate. Positive traces and mutants are
separate theorems. A candidate that is definitionally the reference step is one
witness, not the statement of the contract.
-/

namespace LeanNative.Semantics.Wave1Specs

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics

def closureTag : Nat := 245
def estOkTag : Nat := 0
def estErrTag : Nat := 1

def closureScalars (fnIdx arity : Nat) : List (ScalarTy × BitVec 64) :=
  [(.i64, BitVec.ofNat 64 fnIdx), (.i64, BitVec.ofNat 64 arity)]

/-- Tag `245`, header `(fnIdx, arity)` with `0 < arity`, and a strictly partial
capture list. Both header words fit in 64 bits, so `BitVec.ofNat 64` does not wrap. -/
def closureObj (o : HeapObj) (fnIdx arity : Nat) : Prop :=
  o.tag = closureTag ∧ o.scalars = closureScalars fnIdx arity ∧
    0 < arity ∧ o.objs.length < arity ∧ fnIdx < 2 ^ 64 ∧ arity < 2 ^ 64

def heapIncEach (h : Heap) : List Val → Option Heap
  | [] => some h
  | v :: vs => do
    let h1 ← heapRcInc h v 1
    heapIncEach h1 vs

def readI8s : List (ScalarTy × BitVec 64) → Option (List (BitVec 64))
  | [] => some []
  | (.i8, bv) :: rest => (readI8s rest).map (bv :: ·)
  | _ => none

/-- `EST` result. `Empty` makes a `BaseIO` error uninhabited, with no `Inhabited`. -/
inductive ESTOutcome (ε α : Type) where
  | ok (a : α)
  | err (e : ε)

/-! ## R1. Closures on `Heap` -/

def allocClosure (h : Heap) (fnIdx arity : Nat) (fixedArgs : List Val) :
    Option (Val × Heap) :=
  if 0 < arity && fixedArgs.length < arity && fnIdx < 2 ^ 64 && arity < 2 ^ 64 then
    heapAlloc h closureTag fixedArgs (closureScalars fnIdx arity)
  else none

/-- Relational closure application.

* Under-application increments every capture *before* decrementing the closure,
  so a capture shared at `rc ≥ 2` is still live after the closure object goes away,
  then allocates `objs ++ supplied` under the same `(fnIdx, arity)`.
* Exact saturation increments, decrements, and runs `prog.decls[fnIdx]` with
  `params.length = arity` on `objs ++ supplied`.
* Over-application saturates on the first `arity - captures` arguments with an
  intermediate postcondition `Qmid`, then applies every `Qmid` outcome to the
  rest (Charguéraud sequencing, as `OmniEval.callInternal` does). -/
inductive ClosureApplySpec (prog : ProgEnv) :
    Val → List Val → Heap → (Val → Heap → Prop) → Prop where
  | under {clVal supplied h Q a o fnIdx arity hInc hDec h' v} :
      supplied ≠ [] →
      supplied.all (valWellFormed h) = true →
      clVal = .ptr a →
      h.lookup? a = some o →
      closureObj o fnIdx arity →
      o.objs.length + supplied.length < arity →
      heapIncEach h o.objs = some hInc →
      heapRcDec hInc clVal 1 = some hDec →
      allocClosure hDec fnIdx arity (o.objs ++ supplied) = some (v, h') →
      Q v h' →
      ClosureApplySpec prog clVal supplied h Q
  | exact {clVal supplied h Q a o fnIdx arity hInc hDec d calleeEnv} :
      supplied ≠ [] →
      supplied.all (valWellFormed h) = true →
      clVal = .ptr a →
      h.lookup? a = some o →
      closureObj o fnIdx arity →
      o.objs.length + supplied.length = arity →
      heapIncEach h o.objs = some hInc →
      heapRcDec hInc clVal 1 = some hDec →
      prog.decls[fnIdx]? = some d →
      d.params.length = arity →
      bindParamList d.params (o.objs ++ supplied) [] = some calleeEnv →
      OmniEval prog calleeEnv [] hDec d.body Q →
      ClosureApplySpec prog clVal supplied h Q
  | over {clVal supplied h Q Qmid a o fnIdx arity} :
      supplied ≠ [] →
      supplied.all (valWellFormed h) = true →
      clVal = .ptr a →
      h.lookup? a = some o →
      closureObj o fnIdx arity →
      arity < o.objs.length + supplied.length →
      ClosureApplySpec prog clVal (supplied.take (arity - o.objs.length)) h Qmid →
      (∀ vMid hMid, Qmid vMid hMid →
        ClosureApplySpec prog vMid (supplied.drop (arity - o.objs.length)) hMid Q) →
      ClosureApplySpec prog clVal supplied h Q

/-- A candidate agrees with `ClosureApplySpec` on every input. -/
def closureApplyContract
    (cand : ProgEnv → Val → List Val → Heap → (Val → Heap → Prop) → Prop) : Prop :=
  ∀ prog clVal supplied h Q,
    cand prog clVal supplied h Q ↔ ClosureApplySpec prog clVal supplied h Q

/-- The `under` / `exact` / `over` side condition `cmp (captures + supplied) arity`. -/
def ClosureArityCmp (h : Heap) (clVal : Val) (supplied : List Val) (cmp : Nat → Nat → Prop) : Prop :=
  ∃ a o fnIdx arity, clVal = .ptr a ∧ h.lookup? a = some o ∧ closureObj o fnIdx arity ∧
    cmp (o.objs.length + supplied.length) arity

theorem closureObj_header_unique {o : HeapObj} {f1 a1 f2 a2 : Nat}
    (h1 : closureObj o f1 a1) (h2 : closureObj o f2 a2) : f1 = f2 ∧ a1 = a2 := by
  obtain ⟨_, hs1, _, _, hf1, ha1⟩ := h1
  obtain ⟨_, hs2, _, _, hf2, ha2⟩ := h2
  rw [hs1] at hs2
  simp only [closureScalars, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at hs2
  obtain ⟨hf, ha⟩ := hs2
  have hf' := congrArg BitVec.toNat hf
  have ha' := congrArg BitVec.toNat ha
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf1, Nat.mod_eq_of_lt hf2,
    Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hf' ha'
  exact ⟨hf', ha'⟩

/-- At most one of `under`, `exact`, `over` applies to a given `(h, clVal, supplied)`. -/
theorem closureApply_branches_disjoint (h : Heap) (clVal : Val) (supplied : List Val) :
    ¬ (ClosureArityCmp h clVal supplied (· < ·) ∧ ClosureArityCmp h clVal supplied (· = ·)) ∧
    ¬ (ClosureArityCmp h clVal supplied (· < ·) ∧ ClosureArityCmp h clVal supplied (· > ·)) ∧
    ¬ (ClosureArityCmp h clVal supplied (· = ·) ∧ ClosureArityCmp h clVal supplied (· > ·)) := by
  have key : ∀ {c1 c2 : Nat → Nat → Prop},
      ClosureArityCmp h clVal supplied c1 → ClosureArityCmp h clVal supplied c2 →
      ∃ n m, c1 n m ∧ c2 n m := by
    intro c1 c2 ⟨a1, o1, f1, ar1, hv1, hl1, ho1, hc1⟩ ⟨a2, o2, f2, ar2, hv2, hl2, ho2, hc2⟩
    rw [hv1] at hv2; cases hv2
    rw [hl1] at hl2; cases hl2
    obtain ⟨_, rfl⟩ := closureObj_header_unique ho1 ho2
    exact ⟨_, _, hc1, hc2⟩
  refine ⟨fun ⟨x, y⟩ => ?_, fun ⟨x, y⟩ => ?_, fun ⟨x, y⟩ => ?_⟩ <;>
    obtain ⟨n, m, h1, h2⟩ := key x y <;> (try simp only [gt_iff_lt] at h1 h2) <;> omega

/-- The relational spec is itself a candidate that meets the contract. -/
theorem closureApply_posContract : closureApplyContract ClosureApplySpec :=
  fun _ _ _ _ _ => Iff.rfl

/-! ## R2. Exclusive updates. Raw stores do not decrement. -/

def heapObjSet (h : Heap) (a : Addr) (idx : Nat) (newVal : Val) : Option Heap :=
  match h.lookup? a with
  | some o =>
    if o.rc = 1 then
      if idx < o.objs.length then
        if valWellFormed (h.eraseCell a) newVal then
          some (h.writeCell a { o with objs := o.objs.set idx newVal })
        else none
      else none
    else none
  | none => none

def heapScalarSet (h : Heap) (a : Addr) (idx : Nat) (ty : ScalarTy) (bv : BitVec 64) :
    Option Heap :=
  match h.lookup? a with
  | some o =>
    match o.scalars[idx]? with
    | some (ty', _) =>
      if o.rc = 1 then
        if ty' = ty then
          some (h.writeCell a { o with scalars := o.scalars.set idx (ty, ty.clamp bv) })
        else none
      else none
    | none => none
  | none => none

def heapTagSet (h : Heap) (a : Addr) (tag : Nat) : Option Heap :=
  match h.lookup? a with
  | some o =>
    if o.rc = 1 then some (h.writeCell a { o with tag := tag }) else none
  | none => none

/-- Every address other than `a` is unchanged, including cells the write did not
allocate. -/
def frameExcept (h h' : Heap) (a : Addr) : Prop :=
  ∀ b, b ≠ a → h'.lookup? b = h.lookup? b

/-- Cell `a` now holds `o'`, nothing is allocated, and every other address is framed. -/
def ExclusiveWrite (h h' : Heap) (a : Addr) (o' : HeapObj) : Prop :=
  h'.lookup? a = some o' ∧ h'.nextAddr = h.nextAddr ∧ frameExcept h h' a

def ObjSetPre (h : Heap) (a : Addr) (idx : Nat) (newVal : Val) (o : HeapObj) : Prop :=
  h.lookup? a = some o ∧ o.rc = 1 ∧ idx < o.objs.length ∧
    valWellFormed (h.eraseCell a) newVal = true

/-- Every result is an exclusive write of field `idx`; the store runs whenever its
precondition holds. -/
def exclusiveObjSetContract
    (cand : Heap → Addr → Nat → Val → Option Heap) : Prop :=
  ∀ h a idx newVal,
    (∀ h', cand h a idx newVal = some h' →
      ∃ o, ObjSetPre h a idx newVal o ∧
        ExclusiveWrite h h' a { o with objs := o.objs.set idx newVal }) ∧
    ((∃ o, ObjSetPre h a idx newVal o) → (cand h a idx newVal).isSome)

def ScalarSetPre (h : Heap) (a : Addr) (idx : Nat) (ty : ScalarTy) (o : HeapObj) : Prop :=
  h.lookup? a = some o ∧ o.rc = 1 ∧ ∃ old, o.scalars[idx]? = some (ty, old)

def exclusiveScalarSetContract
    (cand : Heap → Addr → Nat → ScalarTy → BitVec 64 → Option Heap) : Prop :=
  ∀ h a idx ty bv,
    (∀ h', cand h a idx ty bv = some h' →
      ∃ o, ScalarSetPre h a idx ty o ∧
        ExclusiveWrite h h' a { o with scalars := o.scalars.set idx (ty, ty.clamp bv) }) ∧
    ((∃ o, ScalarSetPre h a idx ty o) → (cand h a idx ty bv).isSome)

def exclusiveTagSetContract (cand : Heap → Addr → Nat → Option Heap) : Prop :=
  ∀ h a tag,
    (∀ h', cand h a tag = some h' →
      ∃ o, h.lookup? a = some o ∧ o.rc = 1 ∧ ExclusiveWrite h h' a { o with tag := tag }) ∧
    ((∃ o, h.lookup? a = some o ∧ o.rc = 1) → (cand h a tag).isSome)

def clampScalars (scalars : List (ScalarTy × BitVec 64)) : List (ScalarTy × BitVec 64) :=
  scalars.map fun (s, bv) => (s, s.clamp bv)

/-- `expandResetReuse` fast path: same field count and scalar layout as the old
cell, `heapRcDecList` the old children (a depth-2 child disappears at `rc = 1`;
an `rc ≥ 2` child stays), then raw-write the exclusive cell. The store itself
does not decrement. -/
def expandResetReuseStep (h : Heap) (a : Addr) (tag : Nat) (newObjs : List Val)
    (scalars : List (ScalarTy × BitVec 64)) : Option Heap := do
  let o ← h.lookup? a
  if o.rc = 1 ∧ o.objs.length = newObjs.length ∧
      o.scalars.map Prod.fst = scalars.map Prod.fst then
    let hDec ← heapRcDecList h.cells.length (h.eraseCell a) o.objs
    if newObjs.all (valWellFormed hDec) then
      some (hDec.writeCell a
        { rc := 1, tag := tag, objs := newObjs, scalars := clampScalars scalars })
    else none
  else none

/-- New fields are checked against the heap after the old children are released. -/
def ResetReusePre (h : Heap) (a : Addr) (newObjs : List Val)
    (scalars : List (ScalarTy × BitVec 64)) (o : HeapObj) (hDec : Heap) : Prop :=
  h.lookup? a = some o ∧ o.rc = 1 ∧ o.objs.length = newObjs.length ∧
    o.scalars.map Prod.fst = scalars.map Prod.fst ∧
    heapRcDecList h.cells.length (h.eraseCell a) o.objs = some hDec ∧
    newObjs.all (valWellFormed hDec) = true

def expandResetReuseContract
    (cand : Heap → Addr → Nat → List Val → List (ScalarTy × BitVec 64) → Option Heap) : Prop :=
  ∀ h a tag newObjs scalars,
    (∀ h', cand h a tag newObjs scalars = some h' →
      ∃ o hDec, ResetReusePre h a newObjs scalars o hDec ∧
        h'.lookup? a = some { rc := 1, tag := tag, objs := newObjs, scalars := clampScalars scalars } ∧
        h'.nextAddr = hDec.nextAddr ∧
        ∀ b, b ≠ a → h'.lookup? b = hDec.lookup? b) ∧
    ((∃ o hDec, ResetReusePre h a newObjs scalars o hDec) →
      (cand h a tag newObjs scalars).isSome)

/-- In-place reuse of an exclusive one-field cell versus decrement-then-allocate. -/
def reuseCode : Code :=
  .reuse 1 0 4 [2] [] (.ret 1)

def decAllocCode : Code :=
  .rcDec 0 1 (.alloc 1 4 [2] [] (.ret 1))

/-- Cell 0 (`rc = 1`) holds the only other reference to cell 1, which the caller keeps as a root. -/
def reuseHeap : Heap :=
  { cells := [(0, { rc := 1, tag := 0, objs := [.ptr 1], scalars := [] }),
              (1, { rc := 2, tag := 9, objs := [], scalars := [] })]
    nextAddr := 2 }

/-- After `rcDec` of cell 0: cell 1 drops to `rc = 1`. -/
def reuseDecHeap : Heap :=
  { cells := [(1, { rc := 1, tag := 9, objs := [], scalars := [] })], nextAddr := 2 }

/-- Reference path: a fresh cell at 2. -/
def reuseAllocHeap : Heap :=
  { cells := [(2, { rc := 1, tag := 4, objs := [.imm 7], scalars := [] }),
              (1, { rc := 1, tag := 9, objs := [], scalars := [] })]
    nextAddr := 3 }

/-- Optimized path: cell 0 rewritten in place. -/
def reuseInPlaceHeap : Heap :=
  { cells := [(0, { rc := 1, tag := 4, objs := [.imm 7], scalars := [] }),
              (1, { rc := 1, tag := 9, objs := [], scalars := [] })]
    nextAddr := 2 }

def reuseAdmitted (roots : List Addr) (env : VarEnv) (h : Heap) : Prop :=
  roots = [1] ∧ env = [(0, .ptr 0), (2, .imm 7)] ∧ h = reuseHeap

/-! ## R3. Payload length is the heap object, not a stored size. -/

def bytePayload? (h : Heap) (base : Addr) : Option (List (BitVec 64)) := do
  let o ← h.lookup? base
  readI8s o.scalars

def arrayPayload? (h : Heap) (base : Addr) : Option (List Val) := do
  let o ← h.lookup? base
  some o.objs

def byteSliceStep (h : Heap) (base : Addr) (off len : Nat) :
    Option (List (BitVec 64) × Heap) := do
  let payload ← bytePayload? h base
  if off + len ≤ payload.length then some ((payload.drop off).take len, h) else none

def arraySliceStep (h : Heap) (base : Addr) (off len : Nat) :
    Option (List Val × Heap) := do
  let payload ← arrayPayload? h base
  if off + len ≤ payload.length then some ((payload.drop off).take len, h) else none

def byteSliceContract
    (cand : Heap → Addr → Nat → Nat → Option (List (BitVec 64) × Heap)) : Prop :=
  ∀ h base off len bytes h',
    cand h base off len = some (bytes, h') ↔
      ∃ payload, bytePayload? h base = some payload ∧
        off + len ≤ payload.length ∧
        bytes = (payload.drop off).take len ∧
        h' = h

def arraySliceContract
    (cand : Heap → Addr → Nat → Nat → Option (List Val × Heap)) : Prop :=
  ∀ h base off len elems h',
    cand h base off len = some (elems, h') ↔
      ∃ payload, arrayPayload? h base = some payload ∧
        off + len ≤ payload.length ∧
        elems = (payload.drop off).take len ∧
        h' = h

/-- `rc = 1` extends the same cell; `v` must not point at the array itself.
`rc ≥ 2` copies as `lean_copy_expand_array` does: every element gains the
reference held by the copy, the original loses the caller's reference, and the
copy is allocated with `v` appended. -/
def arrayCowPush (h : Heap) (base : Addr) (v : Val) : Option (Val × Heap) := do
  let o ← h.lookup? base
  if o.rc = 1 then
    if valWellFormed (h.eraseCell base) v then
      some (.ptr base, h.writeCell base { o with objs := o.objs ++ [v] })
    else none
  else if valWellFormed h v then
    let hInc ← heapIncEach h o.objs
    let hDec ← heapRcDec hInc (.ptr base) 1
    heapAlloc hDec o.tag (o.objs ++ [v]) o.scalars
  else none

/-- Admissible `(r, h')` for a push of `v` onto `base`. -/
def CowPushPost (h : Heap) (base : Addr) (v r : Val) (h' : Heap) : Prop :=
  ∃ o, h.lookup? base = some o ∧
    ((o.rc = 1 ∧ valWellFormed (h.eraseCell base) v = true ∧ r = .ptr base ∧
        ExclusiveWrite h h' base { o with objs := o.objs ++ [v] }) ∨
      (2 ≤ o.rc ∧ valWellFormed h v = true ∧
        ∃ hInc hDec, heapIncEach h o.objs = some hInc ∧
          heapRcDec hInc (.ptr base) 1 = some hDec ∧
          heapAlloc hDec o.tag (o.objs ++ [v]) o.scalars = some (r, h')))

/-- Every result is admissible, and the push runs whenever some result is. -/
def arrayCowPushContract (cand : Heap → Addr → Val → Option (Val × Heap)) : Prop :=
  ∀ h base v,
    (∀ r h', cand h base v = some (r, h') → CowPushPost h base v r h') ∧
    ((∃ r h', CowPushPost h base v r h') → (cand h base v).isSome)

/-! ## R4. World token dropped; `EST` bind branches on tag 0 / tag 1. -/

/-- Drops every `lcVoid` (`.unit`) parameter, whatever its name or position.
LCNF puts the world token last, under a synthesized name such as `_y.1`. -/
def eraseWorldParams (ps : List Param) : List Param :=
  ps.filter (·.ty != .unit)

mutual
def jpWorldIdsAlt : Alt Code → List VarId
  | .ctorAlt _ _ _ b => jpWorldIds b
  | .litAlt _ b => jpWorldIds b

def jpWorldIdsAltList : List (Alt Code) → List VarId
  | [] => []
  | a :: rest => jpWorldIdsAlt a ++ jpWorldIdsAltList rest

/-- `.unit` parameter ids of every join point in `c`. -/
def jpWorldIds : Code → List VarId
  | .letLit _ _ _ k => jpWorldIds k
  | .letOp _ _ _ _ k => jpWorldIds k
  | .alloc _ _ _ _ k => jpWorldIds k
  | .reuse _ _ _ _ _ k => jpWorldIds k
  | .rcInc _ _ k => jpWorldIds k
  | .rcDec _ _ k => jpWorldIds k
  | .call _ _ _ _ k => jpWorldIds k
  | .cases _ alts (some c) => jpWorldIdsAltList alts ++ jpWorldIds c
  | .cases _ alts none => jpWorldIdsAltList alts
  | .jp _ ps b k => (ps.filter (·.ty == .unit)).map (·.id) ++ jpWorldIds b ++ jpWorldIds k
  | .jmp _ _ => []
  | .guard _ f r => jpWorldIds f ++ jpWorldIds r
  | .ret _ => []
  | .unreachable => []
end

mutual
def stripWorldAlt (keepJpParams : Bool) (W : List VarId) : Alt Code → Alt Code
  | .ctorAlt t ob sb b => .ctorAlt t ob sb (stripWorldCode keepJpParams W b)
  | .litAlt l b => .litAlt l (stripWorldCode keepJpParams W b)

def stripWorldAltList (keepJpParams : Bool) (W : List VarId) : List (Alt Code) → List (Alt Code)
  | [] => []
  | a :: rest => stripWorldAlt keepJpParams W a :: stripWorldAltList keepJpParams W rest

/-- Strips the world variables `W` from every `call` and `jmp` argument list and,
unless `keepJpParams`, drops the `.unit` parameters of every join point. -/
def stripWorldCode (keepJpParams : Bool) (W : List VarId) : Code → Code
  | .letLit d t l k => .letLit d t l (stripWorldCode keepJpParams W k)
  | .letOp d t op args k => .letOp d t op args (stripWorldCode keepJpParams W k)
  | .alloc d t ob sc k => .alloc d t ob sc (stripWorldCode keepJpParams W k)
  | .reuse d sl t ob sc k => .reuse d sl t ob sc (stripWorldCode keepJpParams W k)
  | .rcInc s n k => .rcInc s n (stripWorldCode keepJpParams W k)
  | .rcDec s n k => .rcDec s n (stripWorldCode keepJpParams W k)
  | .call d t fn args k =>
    .call d t fn (args.filter (!W.contains ·)) (stripWorldCode keepJpParams W k)
  | .cases s alts (some c) =>
    .cases s (stripWorldAltList keepJpParams W alts) (some (stripWorldCode keepJpParams W c))
  | .cases s alts none => .cases s (stripWorldAltList keepJpParams W alts) none
  | .jp i ps b k =>
    .jp i (if keepJpParams then ps else eraseWorldParams ps)
      (stripWorldCode keepJpParams W b) (stripWorldCode keepJpParams W k)
  | .jmp i args => .jmp i (args.filter (!W.contains ·))
  | .guard g f r => .guard g (stripWorldCode keepJpParams W f) (stripWorldCode keepJpParams W r)
  | .ret x => .ret x
  | .unreachable => .unreachable
end

/-- Erasure of a body: strip world arguments and `.unit` join-point parameters. -/
def eraseWorldCode (W : List VarId) (c : Code) : Code :=
  stripWorldCode false W c

/-- World variables of `d`: its `.unit` parameters and those of its join points. -/
def worldIds (d : Decl) : List VarId :=
  (d.params.filter (·.ty == .unit)).map (·.id) ++ jpWorldIds d.body

mutual
def noWorldRebindAlt (W : List VarId) : Alt Code → Bool
  | .ctorAlt _ ob sb b =>
    ob.all (!W.contains ·) && sb.all (!W.contains ·.1) && noWorldRebind W b
  | .litAlt _ b => noWorldRebind W b

def noWorldRebindAltList (W : List VarId) : List (Alt Code) → Bool
  | [] => true
  | a :: rest => noWorldRebindAlt W a && noWorldRebindAltList W rest

/-- No binder in `c` reuses a world variable id, except a `.unit` join-point
parameter (which is itself a world variable). -/
def noWorldRebind (W : List VarId) : Code → Bool
  | .letLit d _ _ k => !W.contains d && noWorldRebind W k
  | .letOp d _ _ _ k => !W.contains d && noWorldRebind W k
  | .alloc d _ _ _ k => !W.contains d && noWorldRebind W k
  | .reuse d _ _ _ _ k => !W.contains d && noWorldRebind W k
  | .rcInc _ _ k => noWorldRebind W k
  | .rcDec _ _ k => noWorldRebind W k
  | .call d _ _ _ k => !W.contains d && noWorldRebind W k
  | .cases _ alts (some c) => noWorldRebindAltList W alts && noWorldRebind W c
  | .cases _ alts none => noWorldRebindAltList W alts
  | .jp _ ps b k =>
    ps.all (fun p => p.ty == .unit || !W.contains p.id) && noWorldRebind W b && noWorldRebind W k
  | .jmp _ _ => true
  | .guard _ f r => noWorldRebind W f && noWorldRebind W r
  | .ret _ => true
  | .unreachable => true
end

/-- Precondition for erasure: no binder shadows a world variable, and world
variables occur only as `call` / `jmp` arguments, so once those are stripped no
world variable is read, returned, stored, or matched on. -/
def worldDisciplined (W : List VarId) (c : Code) : Bool :=
  noWorldRebind W c && W.all (fun w => !Code.usesVar w (eraseWorldCode W c))

/-- `worldDisciplined` as a proposition. -/
def WorldTokenDisciplined (W : List VarId) (c : Code) : Prop :=
  worldDisciplined W c = true

/-- `args` passes a world variable exactly where `ps` has a `.unit` parameter. -/
def worldArgsAligned (W : List VarId) (args : List VarId) (ps : List Param) : Bool :=
  args.length == ps.length && (args.zip ps).all fun (a, p) => W.contains a == (p.ty == .unit)

mutual
def worldCallsAlignedAlt (decls : List Decl) (W : List VarId) (jps : List (JoinPointId × List Param)) :
    Alt Code → Bool
  | .ctorAlt _ _ _ b => worldCallsAligned decls W jps b
  | .litAlt _ b => worldCallsAligned decls W jps b

def worldCallsAlignedAltList (decls : List Decl) (W : List VarId)
    (jps : List (JoinPointId × List Param)) : List (Alt Code) → Bool
  | [] => true
  | a :: rest => worldCallsAlignedAlt decls W jps a && worldCallsAlignedAltList decls W jps rest

/-- Every internal call and every jump lines its world arguments up with the
target's `.unit` parameters. External calls receive no world argument. -/
def worldCallsAligned (decls : List Decl) (W : List VarId) (jps : List (JoinPointId × List Param)) :
    Code → Bool
  | .letLit _ _ _ k => worldCallsAligned decls W jps k
  | .letOp _ _ _ _ k => worldCallsAligned decls W jps k
  | .alloc _ _ _ _ k => worldCallsAligned decls W jps k
  | .reuse _ _ _ _ _ k => worldCallsAligned decls W jps k
  | .rcInc _ _ k => worldCallsAligned decls W jps k
  | .rcDec _ _ k => worldCallsAligned decls W jps k
  | .call _ _ fn args k =>
    (match decls.find? (·.name == fn) with
      | some callee => worldArgsAligned W args callee.params
      | none => args.all (!W.contains ·)) &&
    worldCallsAligned decls W jps k
  | .cases _ alts (some c) =>
    worldCallsAlignedAltList decls W jps alts && worldCallsAligned decls W jps c
  | .cases _ alts none => worldCallsAlignedAltList decls W jps alts
  | .jp i ps b k =>
    worldCallsAligned decls W ((i, ps) :: jps) b && worldCallsAligned decls W ((i, ps) :: jps) k
  | .jmp i args =>
    match jps.find? (·.1 == i) with
    | some (_, ps) => worldArgsAligned W args ps
    | none => false
  | .guard _ f r => worldCallsAligned decls W jps f && worldCallsAligned decls W jps r
  | .ret _ => true
  | .unreachable => true
end

/-- Program-level erasure precondition: every declaration is disciplined, has
distinct parameter ids, and aligns every call and jump with its target. -/
def WorldProgAligned (decls : List Decl) : Bool :=
  decls.all fun d =>
    worldDisciplined (worldIds d) d.body &&
      decide (d.params.map (·.id)).Nodup &&
      worldCallsAligned decls (worldIds d) [] d.body

def eraseWorldDecl (d : Decl) : Decl :=
  { d with params := eraseWorldParams d.params, body := eraseWorldCode (worldIds d) d.body }

def eraseWorldProg (prog : ProgEnv) : ProgEnv :=
  { prog with decls := prog.decls.map eraseWorldDecl }

/-- On a disciplined declaration: same name, return type, and recursion flag;
exactly the non-`.unit` parameters; no `.unit` join-point parameter left; a body
that uses no world variable; and that body agrees with the original once world
arguments are stripped from both. -/
def worldErasureContract (cand : Decl → Decl) : Prop :=
  ∀ d, WorldTokenDisciplined (worldIds d) d.body →
    (cand d).name = d.name ∧ (cand d).retTy = d.retTy ∧ (cand d).recursive = d.recursive ∧
    (cand d).params = d.params.filter (·.ty != .unit) ∧
    jpWorldIds (cand d).body = [] ∧
    (∀ w ∈ worldIds d, Code.usesVar w (cand d).body = false) ∧
    eraseWorldCode (worldIds d) (cand d).body = eraseWorldCode (worldIds d) d.body

/-- Reads an `EST` result object: `tag = 0` with one field is `.ok`, `tag = 1` is `.err`. -/
def decodeESTHeapResult (h : Heap) : Val → Option (ESTOutcome Val Val)
  | .ptr a =>
    match h.lookup? a with
    | some o =>
      match o.objs with
      | [p] => if o.tag = estOkTag then some (.ok p)
               else if o.tag = estErrTag then some (.err p) else none
      | _ => none
    | none => none
  | _ => none

/-- `tag = 0` runs `okCode`, which may allocate (`h' ≠ h`). `tag = 1` returns
the error object and does not run `okCode`. -/
def mkESTBindCode (scrut : VarId) (okCode errRet : Code) : Code :=
  .cases scrut
    [ .ctorAlt estOkTag [] [] okCode
    , .ctorAlt estErrTag [] [] errRet ]
    none

def swallowedErrorBindCode (scrut : VarId) (okCode : Code) : Code :=
  .cases scrut
    [ .ctorAlt estOkTag [] [] okCode
    , .ctorAlt estErrTag [] [] okCode ]
    none

def replacedErrorBindCode (scrut unitVar : VarId) (okCode : Code) : Code :=
  .letLit unitVar .unit Lit.unit
    (.cases scrut
      [ .ctorAlt estOkTag [] [] okCode
      , .ctorAlt estErrTag [] [] (.ret unitVar) ]
      none)

/-- `BaseIO` (an `EST` over `Empty`) has no error value. -/
theorem baseIO_err_uninhabited {α : Type} (r : ESTOutcome Empty α) :
    (∃ e, r = .err e) → False := by
  intro ⟨e, _⟩
  cases e

/-! ## Concrete heaps. -/

def capObj : HeapObj := { rc := 1, tag := 1, objs := [], scalars := [] }

/-- Closure at 0 (`fnIdx = 3`, `arity = 2`, no captures yet). Live capture at 1. -/
def underHeap : Heap :=
  { cells :=
      [ (0, { rc := 1, tag := closureTag, objs := [], scalars := closureScalars 3 2 })
      , (1, capObj) ]
    nextAddr := 2 }

/-- The supplied `.ptr 1` is not in `objs`, so nothing increments it: the new
closure captures it at `rc = 1`. -/
def underAfter : Heap :=
  { cells :=
      [ (2, { rc := 1, tag := closureTag, objs := [.ptr 1], scalars := closureScalars 3 2 })
      , (1, capObj) ]
    nextAddr := 3 }

/-- Capture at 1 is shared (`rc = 2`) by closures at 0 and at 3.
`fnIdx = 3`, `arity = 3`: one supplied argument stays under-applied. -/
def sharedHeap : Heap :=
  { cells :=
      [ (0, { rc := 1, tag := closureTag, objs := [.ptr 1], scalars := closureScalars 3 3 })
      , (1, { capObj with rc := 2 })
      , (3, { rc := 1, tag := closureTag, objs := [.ptr 1], scalars := closureScalars 4 2 }) ]
    nextAddr := 4 }

/-- Under-application keeps the capture at `rc = 2` for the closure that remains. -/
def sharedAfter : Heap :=
  { cells :=
      [ (4, { rc := 1, tag := closureTag, objs := [.ptr 1, .imm 7], scalars := closureScalars 3 3 })
      , (1, { capObj with rc := 2 })
      , (3, { rc := 1, tag := closureTag, objs := [.ptr 1], scalars := closureScalars 4 2 }) ]
    nextAddr := 5 }

/-- Saturating body: bind the two header words, then allocate an arity-1 closure
capturing parameter 0 and return that pointer. -/
def idBody : Code :=
  .letLit 2 (.scalar .i64) (.word .i64 1#64)
    (.letLit 3 (.scalar .i64) (.word .i64 2#64)
      (.alloc 1 closureTag [0] [(2, .i64), (3, .i64)] (.ret 1)))

def idDecl : Decl :=
  { name := "id", params := [{ id := 0, ty := .obj }], retTy := .obj, body := idBody }

/-- Chained body. The captured `.imm` is parameter 0; this returns the one
supplied argument (parameter 1). -/
def chainDecl : Decl :=
  { name := "chain"
    params := [{ id := 0, ty := .obj }, { id := 1, ty := .obj }]
    retTy := .obj
    body := .ret 1 }

def overProg : ProgEnv := { decls := [idDecl, chainDecl] }

def chainOnlyDecl : Decl :=
  { name := "chain1", params := [{ id := 0, ty := .obj }], retTy := .obj, body := .ret 0 }

def chainOnlyProg : ProgEnv := { decls := [chainOnlyDecl] }

/-- Nullary closure. Supplying two arguments saturates on the first and chains the second. -/
def overHeap : Heap :=
  { cells := [(0, { rc := 1, tag := closureTag, objs := [], scalars := closureScalars 0 1 })]
    nextAddr := 1 }

/-- Heap after the saturating half of an over-application (the closure cell is gone). -/
def overMid : Heap := { cells := [], nextAddr := 1 }

def box (rc tag : Nat) (kids : List Val) : HeapObj :=
  { rc := rc, tag := tag, objs := kids, scalars := [] }

/-- Depth 2: parent 0 → child 1 → grandchild 2, each `rc = 1`. -/
def deepHeap : Heap :=
  { cells := [(0, box 1 0 [.ptr 1]), (1, box 1 0 [.ptr 2]), (2, box 1 9 [])], nextAddr := 3 }

/-- Child 1 is shared (`rc = 2`) with the object at 3. -/
def shareChildHeap : Heap :=
  { cells := [(0, box 1 0 [.ptr 1]), (1, box 2 9 []), (3, box 1 0 [.ptr 1])], nextAddr := 4 }

def deepAfter : Heap :=
  { cells := [(0, { rc := 1, tag := 4, objs := [.imm 5], scalars := [] })], nextAddr := 3 }

def shareAfter : Heap :=
  { cells :=
      [ (0, { rc := 1, tag := 4, objs := [.imm 5], scalars := [] })
      , (1, box 1 9 [])
      , (3, box 1 0 [.ptr 1]) ]
    nextAddr := 4 }

/-- Two `.i8` scalars. There is no size field. -/
def bytesHeap : Heap :=
  { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := [(.i8, 1#64), (.i8, 2#64)] })]
    nextAddr := 1 }

/-- `rc = 2` array of two immediates. -/
def arrHeap : Heap :=
  { cells := [(0, { rc := 2, tag := 0, objs := [.imm 1, .imm 2], scalars := [] })], nextAddr := 1 }

def arrAfterCow : Heap :=
  { cells :=
      [ (1, { rc := 1, tag := 0, objs := [.imm 1, .imm 2, .imm 3], scalars := [] })
      , (0, { rc := 1, tag := 0, objs := [.imm 1, .imm 2], scalars := [] }) ]
    nextAddr := 2 }

def worldParams : List Param :=
  [{ id := 0, name := "x", ty := .obj }, { id := 1, name := "_y.1", ty := .unit }]

/-- `IO` callee: allocates a cell holding `x`. -/
def ioCallee : Decl :=
  { name := "ioCallee", params := worldParams, retTy := .obj, body := .alloc 2 0 [0] [] (.ret 2) }

/-- `IO` caller: threads its own world token `_y.1` into `ioCallee`. -/
def ioCaller : Decl :=
  { name := "ioCaller", params := worldParams, retTy := .obj
    body := .call 2 .obj "ioCallee" [0, 1] (.ret 2) }

def ioProg : ProgEnv := { decls := [ioCallee, ioCaller] }

/-- Takes `(x, w)` and jumps with both to a join point `(y : .obj, w2 : .unit) => y`. -/
def ioJpDecl : Decl :=
  { name := "ioJp", params := worldParams, retTy := .obj
    body := .jp 5 [{ id := 3, name := "y", ty := .obj }, { id := 4, name := "w2", ty := .unit }]
      (.ret 3) (.jmp 5 [0, 1]) }

def ioJpProg : ProgEnv := { decls := [ioJpDecl] }

/-- Passes a fresh local `.unit` (`3 ∉ worldIds`) where `ioCallee` expects its world token. -/
def misalignedCaller : Decl :=
  { name := "misaligned", params := worldParams, retTy := .obj
    body := .letLit 3 .unit Lit.unit (.call 2 .obj "ioCallee" [0, 3] (.ret 2)) }

def worldAdmitted (roots : List Addr) (env : VarEnv) (h : Heap) : Prop :=
  roots = [] ∧ ∃ x, env = [(1, .unit), (0, x)] ∧ valWellFormed h x = true

/-- Allocating ok-continuation: the result heap is not the incoming heap. -/
def estOkCode : Code :=
  .alloc 2 estOkTag [] [] (.ret 2)

def estErrRet : Code := .ret 0

def estHeap (tag : Nat) : Heap :=
  { cells := [(0, { rc := 1, tag := tag, objs := [.unit], scalars := [] })], nextAddr := 1 }

def estBindAdmitted (roots : List Addr) (env : VarEnv) (h : Heap) : Prop :=
  roots = [] ∧ env = [(0, .ptr 0)] ∧ (h = estHeap estOkTag ∨ h = estHeap estErrTag)

/-! ## R1 theorems -/

theorem omniEval_ret_inv {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap} {x : VarId}
    {v : Val} {Q : Val → Heap → Prop}
    (hEval : OmniEval prog env jps h (.ret x) Q) (hx : env.lookup? x = some v) : Q v h := by
  cases hEval with
  | ret hl _ hq => rw [hx] at hl; cases hl; exact hq

theorem omniEval_letLit_inv {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {dst : VarId} {ty : LNIRType} {lit : Lit} {k : Code} {Q : Val → Heap → Prop}
    (hEval : OmniEval prog env jps h (.letLit dst ty lit k) Q) :
    OmniEval prog (env.bind dst (evalLit lit)) jps h k Q := by
  cases hEval with
  | letLit hk => exact hk

theorem omniEval_cases_inv {prog : ProgEnv} {env env' : VarEnv} {jps : JPEnv} {h : Heap}
    {scrut : VarId} {sv : Val} {alts : List (Alt Code)} {d : Option Code} {b : Code}
    {Q : Val → Heap → Prop}
    (hEval : OmniEval prog env jps h (.cases scrut alts d) Q)
    (hs : env.lookup? scrut = some sv) (hm : matchCases sv h env alts d = some (env', b)) :
    OmniEval prog env' jps h b Q := by
  cases hEval with
  | cases hs' hm' hb =>
    rw [hs] at hs'; cases hs'
    rw [hm] at hm'; cases hm'
    exact hb

theorem omniEval_allocNil_inv {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h h' : Heap}
    {dst : VarId} {tag : Nat} {k : Code} {v : Val} {Q : Val → Heap → Prop}
    (hEval : OmniEval prog env jps h (.alloc dst tag [] [] k) Q)
    (hA : heapAlloc h tag [] [] = some (v, h')) :
    OmniEval prog (env.bind dst v) jps h' k Q := by
  cases hEval with
  | alloc hO hS hA' hk =>
    simp only [List.mapM_nil] at hO hS
    cases hO; cases hS
    rw [hA] at hA'; cases hA'
    exact hk

theorem omniEval_alloc_inv {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h h' : Heap}
    {dst : VarId} {tag : Nat} {objs : List VarId} {scalars : List (VarId × ScalarTy)}
    {objVals : List Val} {k : Code} {v : Val} {Q : Val → Heap → Prop}
    (hEval : OmniEval prog env jps h (.alloc dst tag objs scalars k) Q)
    (hO : objs.mapM env.lookup? = some objVals) (hS : scalars = [])
    (hA : heapAlloc h tag objVals [] = some (v, h')) :
    OmniEval prog (env.bind dst v) jps h' k Q := by
  subst hS
  cases hEval with
  | alloc hO' hS' hA' hk =>
    rw [hO] at hO'; cases hO'
    simp only [List.mapM_nil] at hS'; cases hS'
    rw [hA] at hA'; cases hA'
    exact hk


theorem closure_under_steps :
    heapIncEach underHeap [] = some underHeap ∧
    heapRcDec underHeap (Val.ptr 0) 1 = some (underHeap.eraseCell 0) ∧
    allocClosure (underHeap.eraseCell 0) 3 2 [Val.ptr 1] = some (Val.ptr 2, underAfter) := by
  simp [heapIncEach, underHeap, underAfter, heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?,
    Heap.eraseCell, allocClosure, heapAlloc, Heap.writeCell, valWellFormed, Heap.isLive,
    closureTag, closureScalars, capObj]

theorem closureApply_underPosWitness :
    ClosureApplySpec {} (Val.ptr 0) [Val.ptr 1] underHeap
      (fun v h => v = Val.ptr 2 ∧ h = underAfter) := by
  obtain ⟨hInc, hDec, hAlloc⟩ := closure_under_steps
  exact ClosureApplySpec.under (hInc := underHeap) (hDec := underHeap.eraseCell 0)
    (h' := underAfter) (v := Val.ptr 2) (by decide) rfl rfl rfl
    ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩ (by decide) hInc hDec hAlloc ⟨rfl, rfl⟩

def sharedInc : Heap :=
  { cells :=
      [ (1, { capObj with rc := 3 })
      , (0, { rc := 1, tag := closureTag, objs := [.ptr 1], scalars := closureScalars 3 3 })
      , (3, { rc := 1, tag := closureTag, objs := [.ptr 1], scalars := closureScalars 4 2 }) ]
    nextAddr := 4 }

def sharedDec : Heap :=
  { cells :=
      [ (1, { capObj with rc := 2 })
      , (3, { rc := 1, tag := closureTag, objs := [Val.ptr 1], scalars := closureScalars 4 2 }) ]
    nextAddr := 4 }

theorem closure_shared_inc :
    heapIncEach sharedHeap [Val.ptr 1] = some sharedInc := by
  simp [heapIncEach, heapRcInc, sharedHeap, sharedInc, capObj, Heap.lookup?, Heap.writeCell,
    closureTag, closureScalars]

theorem closure_shared_dec :
    heapRcDec sharedInc (Val.ptr 0) 1 = some sharedDec := by
  simp [sharedInc, sharedDec, capObj, heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?,
    Heap.writeCell, Heap.eraseCell, closureTag, closureScalars]

theorem closure_shared_alloc :
    allocClosure sharedDec 3 3 [Val.ptr 1, Val.imm 7] = some (Val.ptr 4, sharedAfter) := by
  simp [allocClosure, heapAlloc, sharedDec, sharedAfter, capObj, Heap.writeCell, valWellFormed,
    Heap.isLive, Heap.lookup?, closureTag, closureScalars]

theorem closureApply_sharedPosWitness :
    ClosureApplySpec {} (Val.ptr 0) [Val.imm 7] sharedHeap
      (fun v h => v = Val.ptr 4 ∧ h = sharedAfter) := by
  have hInc := closure_shared_inc
  have hDec := closure_shared_dec
  have hAlloc := closure_shared_alloc
  exact ClosureApplySpec.under (hInc := sharedInc) (hDec := sharedDec)
    (h' := sharedAfter) (v := Val.ptr 4) (by decide) rfl rfl rfl
    ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩ (by decide) hInc hDec hAlloc ⟨rfl, rfl⟩

theorem closure_sat_steps :
    heapIncEach overHeap [] = some overHeap ∧
    heapRcDec overHeap (Val.ptr 0) 1 = some overMid ∧
    bindParamList idDecl.params [Val.imm 8] [] = some [(0, Val.imm 8)] ∧
    overProg.decls[0]? = some idDecl := by
  simp [heapIncEach, overHeap, overMid, heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?,
    Heap.eraseCell, bindParamList, VarEnv.bind, overProg, idDecl, closureTag, closureScalars]

def satResult : Heap :=
  { cells := [(1, { rc := 1, tag := closureTag, objs := [Val.imm 8], scalars := closureScalars 1 2 })]
    nextAddr := 2 }

def satEnv : VarEnv :=
  let e0 : VarEnv := [(0, Val.imm 8)]
  (e0.bind 2 (evalLit (.word .i64 1#64))).bind 3 (evalLit (.word .i64 2#64))

theorem sat_objs : ([0] : List VarId).mapM satEnv.lookup? = some [Val.imm 8] := by
  unfold satEnv; rfl

theorem sat_scalars :
    ([(2, ScalarTy.i64), (3, ScalarTy.i64)] : List (VarId × ScalarTy)).mapM
      (fun (x, s) => do
        match ← satEnv.lookup? x with
        | .word s' bv => if s == s' then some (s, s.clamp bv) else none
        | _ => none) = some (closureScalars 1 2) := by
  unfold satEnv VarEnv.bind VarEnv.lookup? evalLit closureScalars ScalarTy.clamp; rfl

theorem sat_alloc :
    heapAlloc overMid closureTag [Val.imm 8] (closureScalars 1 2) = some (Val.ptr 1, satResult) := by
  rfl

theorem sat_ret_lookup : (satEnv.bind 1 (Val.ptr 1)).lookup? 1 = some (Val.ptr 1) := by
  unfold satEnv; rfl

theorem closureApply_satPosWitness :
    ClosureApplySpec overProg (Val.ptr 0) [Val.imm 8] overHeap
      (fun v h => v = Val.ptr 1 ∧ h = satResult) := by
  obtain ⟨hInc, hDec, hBind, hDecl⟩ := closure_sat_steps
  exact ClosureApplySpec.exact (hInc := overHeap) (hDec := overMid) (d := idDecl)
    (calleeEnv := [(0, Val.imm 8)])
    (by decide) rfl rfl rfl ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩ (by decide)
    hInc hDec hDecl rfl hBind
    (by
      show OmniEval overProg [(0, Val.imm 8)] [] overMid idBody _
      simp only [idBody]
      exact OmniEval.letLit
        (OmniEval.letLit
          (OmniEval.alloc
            (env := satEnv)
            (dst := 1) (tag := closureTag) (objs := [0]) (scalars := [(2, .i64), (3, .i64)])
            (objVals := [Val.imm 8]) (scPairs := closureScalars 1 2)
            (v := Val.ptr 1) (h := overMid) (h' := satResult)
            sat_objs sat_scalars sat_alloc
            (OmniEval.ret (x := 1) (v := Val.ptr 1) (h := satResult)
              sat_ret_lookup (by decide) (And.intro rfl rfl)))))

def overChainHeap : Heap :=
  { cells := [(0, { rc := 1, tag := closureTag, objs := [], scalars := closureScalars 0 1 })]
    nextAddr := 1 }

theorem closure_chain_steps :
    heapIncEach overChainHeap [] = some overChainHeap ∧
    heapRcDec overChainHeap (Val.ptr 0) 1 = some { cells := [], nextAddr := 1 } ∧
    chainOnlyProg.decls[0]? = some chainOnlyDecl ∧
    bindParamList chainOnlyDecl.params [Val.imm 9] [] = some [(0, Val.imm 9)] := by
  simp [heapIncEach, overChainHeap, heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?,
    Heap.eraseCell, chainOnlyProg, chainOnlyDecl, bindParamList, VarEnv.bind, closureTag, closureScalars]

theorem closureApply_chainPosWitness :
    ClosureApplySpec chainOnlyProg (Val.ptr 0) [Val.imm 9] overChainHeap
      (fun v h => v = Val.imm 9 ∧ h = { cells := [], nextAddr := 1 }) := by
  obtain ⟨hInc, hDec, hDecl, hBind⟩ := closure_chain_steps
  exact ClosureApplySpec.exact (hInc := overChainHeap) (hDec := { cells := [], nextAddr := 1 })
    (d := chainOnlyDecl) (calleeEnv := [(0, Val.imm 9)])
    (by decide) rfl rfl rfl ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩ (by decide)
    hInc hDec hDecl rfl hBind
    (OmniEval.ret (x := 0) (v := Val.imm 9) (env := [(0, Val.imm 9)])
      (by simp [VarEnv.lookup?]) (by decide) ⟨rfl, rfl⟩)

/-- Second half: the closure `idDecl` allocated, applied to the extra argument.
Arity 1 and one capture, so one supplied argument saturates and returns it. -/
def chainAfter : Heap := { cells := [], nextAddr := 2 }

theorem closure_over_chain :
    heapIncEach satResult [Val.imm 8] = some satResult ∧
    heapRcDec satResult (Val.ptr 1) 1 = some chainAfter ∧
    overProg.decls[1]? = some chainDecl ∧
    bindParamList chainDecl.params [Val.imm 8, Val.imm 9] [] =
      some [(1, Val.imm 9), (0, Val.imm 8)] := by
  simp [heapIncEach, heapRcInc, satResult, chainAfter, heapRcDec, heapRcDecAux, heapRcDecList,
    Heap.lookup?, Heap.eraseCell, overProg, chainDecl, bindParamList, VarEnv.bind, closureTag,
    closureScalars]

theorem closureApply_overPosWitness :
    ClosureApplySpec overProg (Val.ptr 0) [Val.imm 8, Val.imm 9] overHeap
      (fun v h => v = Val.imm 9 ∧ h = chainAfter) := by
  obtain ⟨hInc, hDec, hBind, hDecl⟩ := closure_sat_steps
  obtain ⟨hInc2, hDec2, hDecl2, hBind2⟩ := closure_over_chain
  have hFirst : ClosureApplySpec overProg (Val.ptr 0) [Val.imm 8] overHeap
      (fun v h => v = Val.ptr 1 ∧ h = satResult) :=
    ClosureApplySpec.exact (hInc := overHeap) (hDec := overMid) (d := idDecl)
      (calleeEnv := [(0, Val.imm 8)])
      (by decide) rfl rfl rfl ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩ (by decide)
      hInc hDec hDecl (by decide) hBind
      (by
        show OmniEval overProg [(0, Val.imm 8)] [] overMid idBody _
        simp only [idBody]
        exact OmniEval.letLit
          (OmniEval.letLit
            (OmniEval.alloc (env := satEnv) (dst := 1) (tag := closureTag) (objs := [0])
              (scalars := [(2, .i64), (3, .i64)]) (objVals := [Val.imm 8])
              (scPairs := closureScalars 1 2) (v := Val.ptr 1) (h := overMid) (h' := satResult)
              sat_objs sat_scalars sat_alloc
(OmniEval.ret (x := 1) (v := Val.ptr 1) (h := satResult) sat_ret_lookup (by decide)
                (And.intro rfl rfl)))))
  have hSecond : ClosureApplySpec overProg (Val.ptr 1) [Val.imm 9] satResult
      (fun v h => v = Val.imm 9 ∧ h = chainAfter) :=
    ClosureApplySpec.exact (hInc := satResult) (hDec := chainAfter) (d := chainDecl)
      (calleeEnv := [(1, Val.imm 9), (0, Val.imm 8)])
      (by decide) rfl rfl rfl ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩ (by decide)
      hInc2 hDec2 (by simpa [List.getElem?_cons_succ] using hDecl2) (by decide) hBind2
      (OmniEval.ret (x := 1) (v := Val.imm 9) (env := [(1, Val.imm 9), (0, Val.imm 8)])
        (h := chainAfter) (by simp [VarEnv.lookup?]) (by decide) ⟨rfl, rfl⟩)
  exact ClosureApplySpec.over (a := 0)
    (o := { rc := 1, tag := closureTag, objs := [], scalars := closureScalars 0 1 })
    (fnIdx := 0) (arity := 1) (Qmid := fun v h => v = Val.ptr 1 ∧ h = satResult)
    (by decide) rfl rfl rfl ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩ (by decide)
    hFirst (fun v hM ⟨hv, hh⟩ => by subst hv hh; exact hSecond)

/-- Drops the supplied capture: the new closure's `objs` stay empty. -/
def droppedCaptureMutant (prog : ProgEnv) (clVal : Val) (supplied : List Val) (h : Heap)
    (Q : Val → Heap → Prop) : Prop :=
  ∃ v h', allocClosure (h.eraseCell 0) 3 2 [] = some (v, h') ∧ Q v h' ∧
    clVal = .ptr 0 ∧ supplied = [.ptr 1] ∧ h = underHeap ∧ prog = {}

theorem droppedCaptureMutant_not_contract :
    ¬ closureApplyContract droppedCaptureMutant := by
  intro hC
  have hFwd := (hC {} (.ptr 0) [.ptr 1] underHeap (fun v h => v = .ptr 2 ∧ h = underAfter)).2
    closureApply_underPosWitness
  obtain ⟨v, h', hAlloc, hQ, _⟩ := hFwd
  have hh : h' = underAfter := hQ.2
  subst hh
  simp [allocClosure, heapAlloc, underHeap, underAfter, Heap.eraseCell, Heap.writeCell,
    closureTag, closureScalars, capObj] at hAlloc

/-- Returns the original closure and ignores the partial argument. -/
def discardedPartialArgMutant (prog : ProgEnv) (clVal : Val) (supplied : List Val) (h : Heap)
    (Q : Val → Heap → Prop) : Prop :=
  Q clVal h ∧ supplied ≠ [] ∧ prog = {}

theorem discardedPartialArgMutant_not_contract :
    ¬ closureApplyContract discardedPartialArgMutant := by
  intro hC
  have hFwd := (hC {} (.ptr 0) [.ptr 1] underHeap (fun v h => v = .ptr 2 ∧ h = underAfter)).2
    closureApply_underPosWitness
  have hv : Val.ptr 0 = Val.ptr 2 := hFwd.1.1
  cases hv

/-- The `exact` rule with `decls[fnIdx].body` replaced by `.ret 0` in the bound
`calleeEnv`: it terminates and returns the first parameter instead of the body's result. -/
def wrongBodyClosureMutant (prog : ProgEnv) (clVal : Val) (supplied : List Val) (h : Heap)
    (Q : Val → Heap → Prop) : Prop :=
  ∃ a o fnIdx arity hInc hDec d calleeEnv,
    supplied ≠ [] ∧ supplied.all (valWellFormed h) = true ∧ clVal = .ptr a ∧
    h.lookup? a = some o ∧ closureObj o fnIdx arity ∧ o.objs.length + supplied.length = arity ∧
    heapIncEach h o.objs = some hInc ∧ heapRcDec hInc clVal 1 = some hDec ∧
    prog.decls[fnIdx]? = some d ∧ d.params.length = arity ∧
    bindParamList d.params (o.objs ++ supplied) [] = some calleeEnv ∧
    OmniEval prog calleeEnv [] hDec (.ret 0) Q

/-- The arity-2 closure at 1 in `satResult` (`fnIdx = 1`, capture `.imm 8`). -/
theorem satResult_closure :
    satResult.lookup? 1 =
      some { rc := 1, tag := closureTag, objs := [Val.imm 8], scalars := closureScalars 1 2 } ∧
    closureObj { rc := 1, tag := closureTag, objs := [Val.imm 8], scalars := closureScalars 1 2 } 1 2 :=
  ⟨by decide, rfl, rfl, by decide, by decide, by decide, by decide⟩

/-- Soundness direction: the mutant accepts outcome `.imm 8`, which no
`ClosureApplySpec` derivation reaches (`chainDecl` returns the supplied `.imm 9`). -/
theorem wrongBodyClosureMutant_not_contract :
    ¬ closureApplyContract wrongBodyClosureMutant := by
  intro hC
  obtain ⟨hInc2, hDec2, hDecl2, hBind2⟩ := closure_over_chain
  obtain ⟨hLook1, hObj1⟩ := satResult_closure
  let Q : Val → Heap → Prop := fun v _ => v = .imm 8
  have hM : wrongBodyClosureMutant overProg (.ptr 1) [.imm 9] satResult Q :=
    ⟨1, _, 1, 2, _, _, chainDecl, _, by decide, by decide, rfl, hLook1, hObj1, by decide,
      hInc2, hDec2, hDecl2, by decide, hBind2,
      OmniEval.ret (by simp [VarEnv.lookup?]) (by decide) rfl⟩
  have hS := (hC overProg (.ptr 1) [.imm 9] satResult Q).1 hM
  cases hS with
  | under _ _ hCl hLook hObj hLt =>
    cases hCl; rw [hLook1] at hLook; cases hLook
    obtain ⟨_, rfl⟩ := closureObj_header_unique hObj hObj1
    simp at hLt
  | exact _ _ hCl hLook hObj _ _ _ hD _ hBind hEval =>
    cases hCl; rw [hLook1] at hLook; cases hLook
    obtain ⟨rfl, rfl⟩ := closureObj_header_unique hObj hObj1
    rw [hDecl2] at hD; cases hD
    cases Option.some.inj (hBind.symm.trans hBind2)
    have hQ : Q (.imm 9) _ := omniEval_ret_inv (x := 1) hEval (by simp [VarEnv.lookup?])
    cases hQ
  | over _ _ hCl hLook hObj hGt =>
    cases hCl; rw [hLook1] at hLook; cases hLook
    obtain ⟨_, rfl⟩ := closureObj_header_unique hObj hObj1
    simp at hGt

/-- Skips the capture increment, so address 1 is left at `rc = 1`. -/
def unincrementedSharedCaptureMutant (prog : ProgEnv) (clVal : Val) (supplied : List Val)
    (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  ∃ h', heapRcDec h clVal 1 = some h' ∧ (h'.lookup? 1).map (·.rc) = some 1 ∧
    Q (.ptr 4) h' ∧ supplied = [.imm 7] ∧ h = sharedHeap ∧ prog = {}

theorem unincrementedSharedCaptureMutant_not_contract :
    ¬ closureApplyContract unincrementedSharedCaptureMutant := by
  intro hC
  have hFwd := (hC {} (.ptr 0) [.imm 7] sharedHeap
    (fun v h => v = .ptr 4 ∧ h = sharedAfter)).2 closureApply_sharedPosWitness
  obtain ⟨h', hDec, hRc, hQ, _⟩ := hFwd
  have hh : h' = sharedAfter := hQ.2
  subst hh
  simp [sharedAfter, Heap.lookup?] at hRc

/-! ## R2 theorems -/

theorem find_filter_other {α : Type} [DecidableEq α] (xs : List (α × HeapObj)) (a b : α)
    (hb : b ≠ a) :
    List.find? (fun c => c.1 == b) (xs.filter (fun c => c.1 != a)) =
      List.find? (fun c => c.1 == b) xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.filter_cons]
    by_cases hca : c.1 = a
    · have hdrop : (c.1 != a) = false := by simp [hca]
      simp only [hdrop, Bool.false_eq_true, ite_false, ih, List.find?_cons]
      have hcb : (c.1 == b) = false := by
        simp [hca, beq_eq_false_iff_ne, hb.symm]
      simp [hcb]
    · have hkeep : (c.1 != a) = true := by simp [hca]
      simp only [hkeep, ite_true, List.find?_cons, ih]

theorem lookup_writeCell_other (h : Heap) (a b : Addr) (o : HeapObj) (hb : b ≠ a) :
    (h.writeCell a o).lookup? b = h.lookup? b := by
  simp only [Heap.writeCell, Heap.lookup?, List.find?_cons]
  have hne : (a == b) = false := by simpa [beq_eq_false_iff_ne] using hb.symm
  simp only [hne]
  exact congrArg
    (fun r => match r with | some (_, o) => if o.rc ≥ 1 then some o else none | none => none)
    (find_filter_other h.cells a b hb)

theorem exclusiveWrite_writeCell (h : Heap) (a : Addr) (o' : HeapObj) (hrc : 1 ≤ o'.rc) :
    ExclusiveWrite h (h.writeCell a o') a o' :=
  ⟨by simp [Heap.writeCell, Heap.lookup?, hrc], rfl,
    fun _ hb => lookup_writeCell_other _ _ _ _ hb⟩

theorem heapObjSet_posWitness :
    heapObjSet deepHeap 0 0 (.imm 4) =
      some (deepHeap.writeCell 0 { box 1 0 [.ptr 1] with objs := [.imm 4] }) := by
  simp [heapObjSet, deepHeap, box, Heap.lookup?, valWellFormed]

theorem exclusiveObjSet_posWitness : exclusiveObjSetContract heapObjSet := by
  intro h a idx newVal
  refine ⟨fun h' hSome => ?_, fun ⟨o, hLook, hRc, hIdx, hWf⟩ => by
    simp [heapObjSet, hLook, hRc, hIdx, hWf]⟩
  simp only [heapObjSet] at hSome
  split at hSome
  · next o hLook =>
    split at hSome
    · next hRc =>
      split at hSome
      · next hIdx =>
        split at hSome
        · next hWf =>
          cases hSome
          exact ⟨o, ⟨hLook, hRc, hIdx, hWf⟩, exclusiveWrite_writeCell _ _ _ (by simp [hRc])⟩
        · simp at hSome
      · simp at hSome
    · simp at hSome
  · simp at hSome

theorem heapScalarSet_posWitness :
    heapScalarSet bytesHeap 0 1 .i8 9#64 =
      some (bytesHeap.writeCell 0
        { rc := 1, tag := 0, objs := [], scalars := [(.i8, 1#64), (.i8, ScalarTy.i8.clamp 9#64)] }) := by
  simp [heapScalarSet, bytesHeap, Heap.lookup?, ScalarTy.clamp]

theorem exclusiveScalarSet_posWitness : exclusiveScalarSetContract heapScalarSet := by
  intro h a idx ty bv
  refine ⟨fun h' hSome => ?_, fun ⟨o, hLook, hRc, old, hAt⟩ => by
    simp [heapScalarSet, hLook, hAt, hRc]⟩
  simp only [heapScalarSet] at hSome
  split at hSome
  · next o hLook =>
    split at hSome
    · next ty' old hAt =>
      split at hSome
      · next hRc =>
        split at hSome
        · next hTy =>
          subst hTy
          cases hSome
          exact ⟨o, ⟨hLook, hRc, old, hAt⟩, exclusiveWrite_writeCell _ _ _ (by simp [hRc])⟩
        · simp at hSome
      · simp at hSome
    · simp at hSome
  · simp at hSome

theorem heapTagSet_posWitness :
    heapTagSet deepHeap 0 7 =
      some (deepHeap.writeCell 0 { box 1 0 [.ptr 1] with tag := 7 }) := by
  simp [heapTagSet, deepHeap, box, Heap.lookup?]

theorem exclusiveTagSet_posWitness : exclusiveTagSetContract heapTagSet := by
  intro h a tag
  refine ⟨fun h' hSome => ?_, fun ⟨o, hLook, hRc⟩ => by simp [heapTagSet, hLook, hRc]⟩
  simp only [heapTagSet] at hSome
  split at hSome
  · next o hLook =>
    split at hSome
    · next hRc =>
      cases hSome
      exact ⟨o, hLook, hRc, exclusiveWrite_writeCell _ _ _ (by simp [hRc])⟩
    · simp at hSome
  · simp at hSome

theorem expandResetReuse_deepPosWitness :
    expandResetReuseStep deepHeap 0 4 [.imm 5] [] = some deepAfter := by
  simp [expandResetReuseStep, deepHeap, deepAfter, box, Heap.lookup?, Heap.eraseCell,
    heapRcDecList, heapRcDecAux, Heap.writeCell, clampScalars, valWellFormed]

theorem expandResetReuse_sharedChildPosWitness :
    expandResetReuseStep shareChildHeap 0 4 [.imm 5] [] = some shareAfter := by
  simp [expandResetReuseStep, shareChildHeap, shareAfter, box, Heap.lookup?, Heap.eraseCell,
    heapRcDecList, heapRcDecAux, Heap.writeCell, clampScalars, valWellFormed]

theorem expandResetReuseStep_posWitness : expandResetReuseContract expandResetReuseStep := by
  intro h a tag newObjs scalars
  refine ⟨fun h' hSome => ?_, fun ⟨o, hDec, hLook, hRc, hLen, hSc, hD, hAll⟩ => by
    simpa [expandResetReuseStep, hLook, hRc, hLen, hSc, hD] using hAll⟩
  simp only [expandResetReuseStep] at hSome
  cases hLook : h.lookup? a with
  | none => simp [hLook] at hSome
  | some o =>
    simp only [hLook, Option.bind_eq_bind, Option.bind_some] at hSome
    split at hSome
    · next hCond =>
      obtain ⟨hRc, hLen, hSc⟩ := hCond
      cases hD : heapRcDecList h.cells.length (h.eraseCell a) o.objs with
      | none => simp [hD] at hSome
      | some hDec =>
        simp only [hD, Option.bind_some] at hSome
        split at hSome
        · next hAll =>
          cases hSome
          exact ⟨o, hDec, ⟨hLook, hRc, hLen, hSc, hD, hAll⟩,
            by simp [Heap.writeCell, Heap.lookup?], rfl,
            fun _ hb => lookup_writeCell_other _ _ _ _ hb⟩
        · simp at hSome
    · simp at hSome

theorem map_fst_clampScalars (sc : List (ScalarTy × BitVec 64)) :
    (clampScalars sc).map Prod.fst = sc.map Prod.fst := by
  simp [clampScalars]

theorem scalarTys_beq_self (l : List ScalarTy) : (l == l) = true := by
  induction l with
  | nil => rfl
  | cons s t ih => cases s <;> exact ih

/-- On a pointer slot, the fast path is `HeapAndPrim.heapReuse` with clamped scalars. -/
theorem expandResetReuseStep_eq_heapReuse {h h' : Heap} {a : Addr} {tag : Nat}
    {objs : List Val} {scalars : List (ScalarTy × BitVec 64)}
    (hStep : expandResetReuseStep h a tag objs scalars = some h') :
    heapReuse h (.ptr a) tag objs (clampScalars scalars) = some (.ptr a, h') := by
  unfold expandResetReuseStep at hStep
  cases hLook : h.lookup? a with
  | none => simp [hLook] at hStep
  | some o =>
    simp only [hLook, Option.bind_eq_bind, Option.bind_some] at hStep
    split at hStep
    · next hCond =>
      obtain ⟨hRc, hLen, hSc⟩ := hCond
      cases hD : heapRcDecList h.cells.length (h.eraseCell a) o.objs with
      | none => simp [hD] at hStep
      | some hDec =>
        simp only [hD, Option.bind_some] at hStep
        split at hStep
        · next hAll =>
          cases hStep
          simp [heapReuse, hLook, hRc, hD, hLen, hSc, map_fst_clampScalars, scalarTys_beq_self]
          exact List.all_eq_true.1 hAll
        · simp at hStep
    · simp at hStep

theorem expandResetReuse_refines_decAlloc (prog : ProgEnv) :
    RefinesOn prog prog reuseAdmitted decAllocCode reuseCode := by
  intro roots env h Q ⟨hRoots, hEnv, hHeap⟩ hObs hEval
  subst hRoots hEnv hHeap
  unfold decAllocCode at hEval
  cases hEval with
  | rcDec hS hD hK =>
    simp only [VarEnv.lookup?, List.find?] at hS
    cases hS
    rw [show heapRcDec reuseHeap (.ptr 0) 1 = some reuseDecHeap by
      simp [heapRcDec, heapRcDecAux, heapRcDecList, reuseHeap, reuseDecHeap, Heap.lookup?,
        Heap.eraseCell, Heap.writeCell]] at hD
    cases hD
    cases hK with
    | alloc hO hSc hA hR =>
      simp only [List.mapM_cons, List.mapM_nil, VarEnv.lookup?, List.find?] at hO hSc
      cases hO; cases hSc
      rw [show heapAlloc reuseDecHeap 4 [.imm 7] [] = some (.ptr 2, reuseAllocHeap) by
        simp [heapAlloc, reuseDecHeap, reuseAllocHeap, valWellFormed, Heap.writeCell]] at hA
      cases hA
      cases hR with
      | ret hl _ hQ =>
        simp only [VarEnv.bind, VarEnv.lookup?, List.find?] at hl
        cases hl
        unfold reuseCode
        refine OmniEval.reuse (slotVal := .ptr 0) (objVals := [.imm 7]) (scPairs := [])
          (v := .ptr 0) (h' := reuseInPlaceHeap)
          rfl rfl rfl ?_ (OmniEval.ret rfl (by decide) (hObs _ _ _ _ ?_ hQ))
        · simp [heapReuse, reuseHeap, reuseInPlaceHeap, Heap.lookup?, Heap.eraseCell,
            heapRcDecList, heapRcDecAux, Heap.writeCell, valWellFormed]
        · simp [ObsEquiv, observe, denote, denoteAux, denoteListAux, Heap.lookup?, Heap.isLive,
            reuseAllocHeap, reuseInPlaceHeap]

/-- Writes an `rc = 2` cell. `observe` of that root changes. -/
def aliasedInPlaceSetMutant (h : Heap) (a : Addr) (idx : Nat) (newVal : Val) : Option Heap :=
  match h.lookup? a with
  | some o =>
    if idx < o.objs.length then some (h.writeCell a { o with objs := o.objs.set idx newVal })
    else none
  | none => none

def aliasedHeap : Heap :=
  { cells := [(0, box 2 0 [.imm 1])], nextAddr := 1 }

theorem aliasedInPlaceSetMutant_not_contract :
    ¬ exclusiveObjSetContract aliasedInPlaceSetMutant := by
  intro hC
  have hRun : aliasedInPlaceSetMutant aliasedHeap 0 0 (.imm 9) =
      some (aliasedHeap.writeCell 0 { box 2 0 [.imm 1] with objs := [.imm 9] }) := by
    simp [aliasedInPlaceSetMutant, aliasedHeap, box, Heap.lookup?]
  obtain ⟨o, ⟨hLook, hRc, _⟩, _⟩ := (hC aliasedHeap 0 0 (.imm 9)).1 _ hRun
  rw [show aliasedHeap.lookup? 0 = some (box 2 0 [.imm 1]) by decide] at hLook
  cases hLook
  exact absurd hRc (by decide)

theorem aliasedInPlaceSetMutant_corrupts_observe :
    observe [0] .unit (aliasedHeap.writeCell 0 { box 2 0 [.imm 1] with objs := [.imm 9] }) ≠
      observe [0] .unit aliasedHeap := by
  simp [observe, denote, denoteAux, denoteListAux, Heap.isLive, Heap.lookup?,
    aliasedHeap, box, Heap.writeCell]

/-- Decrements the replaced child inside the store. A raw `.oset` does not. -/
def doubleDecObjSetMutant (h : Heap) (a : Addr) (idx : Nat) (newVal : Val) : Option Heap := do
  let o ← h.lookup? a
  if o.rc != 1 || idx ≥ o.objs.length then none
  else
    let h1 ← heapRcDec (h.eraseCell a) (o.objs[idx]!) 1
    if valWellFormed (h.eraseCell a) newVal then
      some (h1.writeCell a { o with objs := o.objs.set idx newVal })
    else none

/-- Cell `0` is written correctly; the frame clause catches the freed child at `1`. -/
theorem doubleDecObjSetMutant_not_contract :
    ¬ exclusiveObjSetContract doubleDecObjSetMutant := by
  intro hC
  have hRun : doubleDecObjSetMutant deepHeap 0 0 (.imm 4) =
      some { cells := [(0, box 1 0 [.imm 4])], nextAddr := 3 } := by
    simp [doubleDecObjSetMutant, deepHeap, box, Heap.lookup?, Heap.eraseCell, heapRcDec,
      heapRcDecAux, heapRcDecList, valWellFormed, Heap.writeCell]
  obtain ⟨_, _, _, _, hFrame⟩ := (hC deepHeap 0 0 (.imm 4)).1 _ hRun
  exact absurd (hFrame 1 (by decide)) (by decide)

/-- Checks `valWellFormed` on the pre-decrement heap. The grandchild `2` is
live before `heapRcDecList` and freed by it, so the mutant stores a dangling
pointer. -/
def preDecUafReuseMutant (h : Heap) (a : Addr) (tag : Nat) (newObjs : List Val)
    (scalars : List (ScalarTy × BitVec 64)) : Option Heap := do
  let o ← h.lookup? a
  if o.rc = 1 ∧ o.objs.length = newObjs.length ∧
      o.scalars.map Prod.fst = scalars.map Prod.fst ∧ newObjs.all (valWellFormed h) then
    let hDec ← heapRcDecList h.cells.length (h.eraseCell a) o.objs
    some (hDec.writeCell a
      { rc := 1, tag := tag, objs := newObjs, scalars := clampScalars scalars })
  else none

/-- Cell `0` points at the freed grandchild `2`. -/
def deepUafAfter : Heap :=
  { cells := [(0, { rc := 1, tag := 4, objs := [.ptr 2], scalars := [] })], nextAddr := 3 }

theorem preDecUafReuseMutant_dangles :
    expandResetReuseStep deepHeap 0 4 [.ptr 2] [] = none ∧
    preDecUafReuseMutant deepHeap 0 4 [.ptr 2] [] = some deepUafAfter ∧
    valWellFormed deepUafAfter (.ptr 2) = false := by
  refine ⟨?_, ?_, by decide⟩
  · simp [expandResetReuseStep, deepHeap, box, Heap.lookup?, Heap.eraseCell,
      heapRcDecList, heapRcDecAux, valWellFormed, Heap.isLive]
  · simp [preDecUafReuseMutant, deepHeap, deepUafAfter, box, Heap.lookup?, Heap.eraseCell,
      heapRcDecList, heapRcDecAux, valWellFormed, Heap.isLive, Heap.writeCell, clampScalars]

theorem preDecUafReuseMutant_not_contract :
    ¬ expandResetReuseContract preDecUafReuseMutant := by
  intro hC
  obtain ⟨_, hMut, _⟩ := preDecUafReuseMutant_dangles
  obtain ⟨o, hDec, ⟨hLook, _, _, _, hD, hAll⟩, _⟩ := (hC deepHeap 0 4 [.ptr 2] []).1 _ hMut
  rw [show deepHeap.lookup? 0 = some (box 1 0 [.ptr 1]) by decide] at hLook
  cases hLook
  rw [show heapRcDecList deepHeap.cells.length (deepHeap.eraseCell 0) (box 1 0 [.ptr 1]).objs =
      some { cells := [], nextAddr := 3 } by
    simp [deepHeap, box, Heap.eraseCell, heapRcDecList, heapRcDecAux, Heap.lookup?]] at hD
  cases hD
  exact absurd hAll (by decide)

def aliasedScalarSetMutant (h : Heap) (a : Addr) (idx : Nat) (ty : ScalarTy) (bv : BitVec 64) :
    Option Heap :=
  match h.lookup? a, (h.lookup? a).bind (fun o => o.scalars[idx]?) with
  | some o, some (ty', _) =>
    if ty' == ty then
      some (h.writeCell a { o with scalars := o.scalars.set idx (ty, ty.clamp bv) })
    else none
  | _, _ => none

def sharedBytes : Heap :=
  { cells := [(0, { rc := 2, tag := 0, objs := [], scalars := [(.i8, 1#64)] })], nextAddr := 1 }

theorem aliasedScalarSetMutant_not_contract :
    ¬ exclusiveScalarSetContract aliasedScalarSetMutant := by
  intro hC
  have hRun : aliasedScalarSetMutant sharedBytes 0 0 .i8 9#64 =
      some (sharedBytes.writeCell 0 { rc := 2, tag := 0, objs := [], scalars := [(.i8, 9#64)] }) := by
    decide
  obtain ⟨o, ⟨hLook, hRc, _⟩, _⟩ := (hC sharedBytes 0 0 .i8 9#64).1 _ hRun
  rw [show sharedBytes.lookup? 0 =
      some { rc := 2, tag := 0, objs := [], scalars := [(.i8, 1#64)] } by decide] at hLook
  cases hLook
  exact absurd hRc (by decide)

def aliasedTagSetMutant (h : Heap) (a : Addr) (tag : Nat) : Option Heap :=
  match h.lookup? a with
  | some o => some (h.writeCell a { o with tag := tag })
  | none => none

theorem aliasedTagSetMutant_not_contract :
    ¬ exclusiveTagSetContract aliasedTagSetMutant := by
  intro hC
  have hRun : aliasedTagSetMutant aliasedHeap 0 7 =
      some (aliasedHeap.writeCell 0 { box 2 0 [.imm 1] with tag := 7 }) := by
    simp [aliasedTagSetMutant, aliasedHeap, box, Heap.lookup?]
  obtain ⟨o, hLook, hRc, _⟩ := (hC aliasedHeap 0 7).1 _ hRun
  rw [show aliasedHeap.lookup? 0 = some (box 2 0 [.imm 1]) by decide] at hLook
  cases hLook
  exact absurd hRc (by decide)

/-! ## R3 theorems -/

theorem byteSlice_posWitness :
    byteSliceStep bytesHeap 0 0 2 = some ([1#64, 2#64], bytesHeap) := by
  simp [byteSliceStep, bytePayload?, bytesHeap, Heap.lookup?, readI8s]

theorem byteSlice_emptyPosWitness :
    byteSliceStep bytesHeap 0 2 0 = some ([], bytesHeap) := by
  simp [byteSliceStep, bytePayload?, bytesHeap, Heap.lookup?, readI8s]

theorem byteSliceContract_posWitness : byteSliceContract byteSliceStep := by
  intro h base off len bytes h'
  unfold byteSliceStep
  cases bytePayload? h base with
  | none => simp
  | some payload =>
    by_cases hLe : off + len ≤ payload.length
    · simp only [hLe, Option.bind_eq_bind, Option.bind_some, ite_true, Option.some.injEq,
        Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨payload, rfl, hLe, rfl, rfl⟩
      · rintro ⟨p, hp, _, rfl, rfl⟩; cases hp; exact ⟨rfl, rfl⟩
    · simp only [hLe, Option.bind_eq_bind, Option.bind_some, ite_false]
      constructor
      · intro hc; cases hc
      · rintro ⟨p, hp, hLe', _⟩; cases hp; exact absurd hLe' hLe

theorem arraySlice_posWitness :
    arraySliceStep arrHeap 0 1 1 = some ([.imm 2], arrHeap) := by
  simp [arraySliceStep, arrayPayload?, arrHeap, Heap.lookup?]

theorem arraySlice_emptyPosWitness :
    arraySliceStep arrHeap 0 2 0 = some ([], arrHeap) := by
  simp [arraySliceStep, arrayPayload?, arrHeap, Heap.lookup?]

theorem arraySliceContract_posWitness : arraySliceContract arraySliceStep := by
  intro h base off len elems h'
  unfold arraySliceStep
  cases arrayPayload? h base with
  | none => simp
  | some payload =>
    by_cases hLe : off + len ≤ payload.length
    · simp only [hLe, Option.bind_eq_bind, Option.bind_some, ite_true, Option.some.injEq,
        Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨payload, rfl, hLe, rfl, rfl⟩
      · rintro ⟨p, hp, _, rfl, rfl⟩; cases hp; exact ⟨rfl, rfl⟩
    · simp only [hLe, Option.bind_eq_bind, Option.bind_some, ite_false]
      constructor
      · intro hc; cases hc
      · rintro ⟨p, hp, hLe', _⟩; cases hp; exact absurd hLe' hLe

theorem lookup_rc_pos {h : Heap} {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o) :
    1 ≤ o.rc := by
  unfold Heap.lookup? at hl
  split at hl
  · split at hl
    · cases hl; assumption
    · cases hl
  · cases hl

theorem arrayCowPushContract_posWitness : arrayCowPushContract arrayCowPush := by
  intro h base v
  refine ⟨fun r h' hSome => ?_, fun ⟨r, h', o, hLook, hb⟩ => ?_⟩
  · unfold arrayCowPush at hSome
    cases hLook : h.lookup? base with
    | none => simp [hLook] at hSome
    | some o =>
      have hPos := lookup_rc_pos hLook
      simp only [hLook, Option.bind_eq_bind, Option.bind_some] at hSome
      split at hSome
      · next hRc =>
        split at hSome
        · next hWf =>
          cases hSome
          exact ⟨o, hLook, Or.inl ⟨hRc, hWf, rfl,
            exclusiveWrite_writeCell _ _ _ (by simp [hRc])⟩⟩
        · simp at hSome
      · next hRc =>
        split at hSome
        · next hWf =>
          cases hInc : heapIncEach h o.objs with
          | none => simp [hInc] at hSome
          | some hI =>
            cases hDec : heapRcDec hI (.ptr base) 1 with
            | none => simp [hInc, hDec] at hSome
            | some hD =>
              simp only [hInc, hDec, Option.bind_some] at hSome
              exact ⟨o, hLook, Or.inr ⟨by omega, hWf, hI, hD, hInc, hDec, hSome⟩⟩
        · simp at hSome
  · rcases hb with ⟨hRc, hWf, _, _⟩ | ⟨hRc, hWf, hI, hD, hInc, hDec, hAlloc⟩
    · simp [arrayCowPush, hLook, hRc, hWf]
    · have hNe : o.rc ≠ 1 := by omega
      simp [arrayCowPush, hLook, hNe, hWf, hInc, hDec, hAlloc]

/-- `rc = 2` array whose first element is the live cell 1. -/
def cowHeap : Heap :=
  { cells := [(0, { rc := 2, tag := 0, objs := [.ptr 1, .imm 2], scalars := [] }),
              (1, { rc := 1, tag := 9, objs := [], scalars := [] })]
    nextAddr := 2 }

/-- Copy at 2 holds a second reference to cell 1. -/
def cowAfter : Heap :=
  { cells := [(2, { rc := 1, tag := 0, objs := [.ptr 1, .imm 2, .imm 3], scalars := [] }),
              (0, { rc := 1, tag := 0, objs := [.ptr 1, .imm 2], scalars := [] }),
              (1, { rc := 2, tag := 9, objs := [], scalars := [] })]
    nextAddr := 3 }

/-- Dropping the copy returns cell 1 to `rc = 1`. -/
def cowDropped : Heap :=
  { cells := [(1, { rc := 1, tag := 9, objs := [], scalars := [] }),
              (0, { rc := 1, tag := 0, objs := [.ptr 1, .imm 2], scalars := [] })]
    nextAddr := 3 }

/-- The shared array still denotes the same value after the copy is dropped. -/
theorem arrayCowPush_sharedPtrPosWitness :
    arrayCowPush cowHeap 0 (.imm 3) = some (.ptr 2, cowAfter) ∧
    heapRcDec cowAfter (.ptr 2) 1 = some cowDropped ∧
    observe [0] .unit cowDropped = observe [0] .unit cowHeap := by
  refine ⟨?_, ?_, ?_⟩
  · simp [arrayCowPush, cowHeap, cowAfter, Heap.lookup?, heapIncEach, heapRcInc, heapRcDec,
      heapRcDecAux, Heap.writeCell, heapAlloc, valWellFormed, Heap.isLive]
  · simp [cowAfter, cowDropped, heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?,
      Heap.eraseCell, Heap.writeCell]
  · simp [observe, denote, denoteAux, denoteListAux, Heap.isLive, Heap.lookup?, cowDropped,
      cowHeap]

theorem arrayCowPush_posWitness :
    arrayCowPush arrHeap 0 (.imm 3) = some (.ptr 1, arrAfterCow) ∧
    observe [0] .unit arrAfterCow = observe [0] .unit arrHeap := by
  constructor
  · simp [arrayCowPush, arrHeap, arrAfterCow, Heap.lookup?, Heap.writeCell, heapAlloc,
      valWellFormed, heapIncEach, heapRcInc, heapRcDec, heapRcDecAux]
  · simp [observe, denote, denoteAux, denoteListAux, Heap.isLive, Heap.lookup?, arrAfterCow, arrHeap]

/-- Reads 8 bytes from a 2-byte object. -/
def forgedSizeSliceMutant (h : Heap) (base : Addr) (off len : Nat) :
    Option (List (BitVec 64) × Heap) :=
  if base = 0 ∧ off = 0 ∧ len = 8 ∧
      h = bytesHeap then
    some (List.replicate 8 0#64, h)
  else byteSliceStep h base off len

theorem forgedSizeSliceMutant_not_contract :
    ¬ byteSliceContract forgedSizeSliceMutant := by
  intro hC
  have hRun : forgedSizeSliceMutant bytesHeap 0 0 8 = some (List.replicate 8 0#64, bytesHeap) := by
    simp [forgedSizeSliceMutant, bytesHeap]
  have hFwd := (hC bytesHeap 0 0 8 _ _).1 hRun
  obtain ⟨payload, hPay, hLe, _⟩ := hFwd
  simp [bytePayload?, bytesHeap, Heap.lookup?, readI8s] at hPay
  subst hPay
  simp at hLe

/-- Admits `off + len = length + 1`. -/
def oobOffByOneSliceMutant (h : Heap) (base : Addr) (off len : Nat) :
    Option (List (BitVec 64) × Heap) := do
  let payload ← bytePayload? h base
  if off + len ≤ payload.length + 1 then some ((payload.drop off).take len, h) else none

theorem oobOffByOneSliceMutant_not_contract :
    ¬ byteSliceContract oobOffByOneSliceMutant := by
  intro hC
  have hRun : oobOffByOneSliceMutant bytesHeap 0 2 1 = some ([], bytesHeap) := by
    simp [oobOffByOneSliceMutant, bytePayload?, bytesHeap, Heap.lookup?, readI8s]
  have hFwd := (hC bytesHeap 0 2 1 [] bytesHeap).1 hRun
  obtain ⟨payload, hPay, hLe, _⟩ := hFwd
  simp [bytePayload?, bytesHeap, Heap.lookup?, readI8s] at hPay
  subst hPay
  simp at hLe

/-- Returns an empty slice for an address that is not on the heap. -/
def danglingBaseSliceMutant (h : Heap) (base : Addr) (off len : Nat) :
    Option (List (BitVec 64) × Heap) :=
  if base = 99 ∧ off = 0 ∧ len = 0 then some ([], h) else none

theorem danglingBaseSliceMutant_not_contract :
    ¬ byteSliceContract danglingBaseSliceMutant := by
  intro hC
  have hRun : danglingBaseSliceMutant {} 99 0 0 = some ([], {}) := by
    decide
  have hFwd := (hC {} 99 0 0 [] {}).1 hRun
  obtain ⟨_, hPay, _⟩ := hFwd
  simp [bytePayload?, Heap.lookup?] at hPay

/-- Pushes into an `rc = 2` array in place. -/
def aliasedArrayWriteMutant (h : Heap) (base : Addr) (v : Val) : Option (Val × Heap) := do
  let o ← h.lookup? base
  if valWellFormed h v then some (.ptr base, h.writeCell base { o with objs := o.objs ++ [v] })
  else none

theorem aliasedArrayWriteMutant_corrupts_observe :
    aliasedArrayWriteMutant arrHeap 0 (.imm 3) =
      some (.ptr 0, arrHeap.writeCell 0
        { rc := 2, tag := 0, objs := [.imm 1, .imm 2, .imm 3], scalars := [] }) ∧
    observe [0] .unit
        (arrHeap.writeCell 0 { rc := 2, tag := 0, objs := [.imm 1, .imm 2, .imm 3], scalars := [] }) ≠
      observe [0] .unit arrHeap := by
  constructor
  · simp [aliasedArrayWriteMutant, arrHeap, Heap.lookup?, valWellFormed]
  · simp [observe, denote, denoteAux, denoteListAux, Heap.isLive, Heap.lookup?,
      arrHeap, Heap.writeCell]

/-- Shared branch, `arrHeap` (`rc = 2`): the copy lands at `nextAddr = 1`. -/
theorem arrHeap_cowSteps :
    heapIncEach arrHeap [.imm 1, .imm 2] = some arrHeap ∧
    heapRcDec arrHeap (.ptr 0) 1 =
      some (arrHeap.writeCell 0 { rc := 1, tag := 0, objs := [.imm 1, .imm 2], scalars := [] }) := by
  constructor
  · simp [heapIncEach, heapRcInc]
  · simp [arrHeap, heapRcDec, heapRcDecAux, Heap.lookup?]

theorem aliasedArrayWriteMutant_not_contract :
    ¬ arrayCowPushContract aliasedArrayWriteMutant := by
  intro hC
  obtain ⟨hRun, _⟩ := aliasedArrayWriteMutant_corrupts_observe
  obtain ⟨o, hLook, hb⟩ := (hC arrHeap 0 (.imm 3)).1 _ _ hRun
  rw [show arrHeap.lookup? 0 =
      some { rc := 2, tag := 0, objs := [.imm 1, .imm 2], scalars := [] } by decide] at hLook
  cases hLook
  obtain ⟨hInc, hDec⟩ := arrHeap_cowSteps
  rcases hb with ⟨hRc, _⟩ | ⟨_, _, hI, hD, hIncEq, hDecEq, hAlloc⟩
  · exact absurd hRc (by decide)
  · rw [hInc] at hIncEq; cases hIncEq
    rw [hDec] at hDecEq; cases hDecEq
    simp [heapAlloc, valWellFormed, Heap.writeCell, arrHeap] at hAlloc

/-- Copies without incrementing the elements: the copy and the original both own
cell 1 at `rc = 1`. -/
def unincrementedCowPushMutant (h : Heap) (base : Addr) (v : Val) : Option (Val × Heap) := do
  let o ← h.lookup? base
  if o.rc = 1 then
    if valWellFormed (h.eraseCell base) v then
      some (.ptr base, h.writeCell base { o with objs := o.objs ++ [v] })
    else none
  else if valWellFormed h v then
    let hDec ← heapRcDec h (.ptr base) 1
    heapAlloc hDec o.tag (o.objs ++ [v]) o.scalars
  else none

def cowUnincAfter : Heap :=
  { cells := [(2, { rc := 1, tag := 0, objs := [.ptr 1, .imm 2, .imm 3], scalars := [] }),
              (0, { rc := 1, tag := 0, objs := [.ptr 1, .imm 2], scalars := [] }),
              (1, { rc := 1, tag := 9, objs := [], scalars := [] })]
    nextAddr := 3 }

/-- Cell 1 is gone; the original array at 0 now holds a dangling pointer. -/
def cowUnincDropped : Heap :=
  { cells := [(0, { rc := 1, tag := 0, objs := [.ptr 1, .imm 2], scalars := [] })], nextAddr := 3 }

/-- Dropping the mutant's copy frees cell 1 under the original array. -/
theorem unincrementedCowPushMutant_corrupts_observe :
    unincrementedCowPushMutant cowHeap 0 (.imm 3) = some (.ptr 2, cowUnincAfter) ∧
    ∃ hDrop, heapRcDec cowUnincAfter (.ptr 2) 1 = some hDrop ∧
      observe [0] .unit hDrop ≠ observe [0] .unit cowHeap := by
  refine ⟨?_, cowUnincDropped, ?_, ?_⟩
  · simp [unincrementedCowPushMutant, cowHeap, cowUnincAfter, Heap.lookup?, heapRcDec,
      heapRcDecAux, Heap.writeCell, heapAlloc, valWellFormed, Heap.isLive]
  · simp [cowUnincAfter, cowUnincDropped, heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?,
      Heap.eraseCell]
  · simp [observe, denote, denoteAux, denoteListAux, Heap.isLive, Heap.lookup?, cowHeap,
      cowUnincDropped]

theorem unincrementedCowPushMutant_not_contract :
    ¬ arrayCowPushContract unincrementedCowPushMutant := by
  intro hC
  obtain ⟨hRun, _⟩ := unincrementedCowPushMutant_corrupts_observe
  obtain ⟨o, hLook, hb⟩ := (hC cowHeap 0 (.imm 3)).1 _ _ hRun
  rw [show cowHeap.lookup? 0 =
      some { rc := 2, tag := 0, objs := [.ptr 1, .imm 2], scalars := [] } by decide] at hLook
  cases hLook
  rcases hb with ⟨hRc, _⟩ | ⟨_, _, hI, hD, hIncEq, hDecEq, hAlloc⟩
  · exact absurd hRc (by decide)
  · simp [heapIncEach, heapRcInc, cowHeap, Heap.lookup?, Heap.writeCell] at hIncEq
    subst hIncEq
    simp [heapRcDec, heapRcDecAux, Heap.lookup?, Heap.writeCell] at hDecEq
    subst hDecEq
    simp [heapAlloc, valWellFormed, Heap.isLive, Heap.lookup?, Heap.writeCell,
      cowUnincAfter] at hAlloc

/-! ## R4 theorems -/

theorem estBind_ok_allocates (prog : ProgEnv) :
    OmniEval prog [(0, .ptr 0)] [] (estHeap estOkTag) (mkESTBindCode 0 estOkCode estErrRet)
      (fun v h => v = .ptr 1 ∧ h.nextAddr = (estHeap estOkTag).nextAddr + 1) := by
  unfold mkESTBindCode estOkCode
  apply OmniEval.cases (scrutVal := .ptr 0) (env' := [(0, .ptr 0)])
    (branch := .alloc 2 estOkTag [] [] (.ret 2))
  · rfl
  · rfl
  · exact OmniEval.alloc (objVals := []) (scPairs := []) rfl rfl rfl
      (OmniEval.ret rfl (by decide) ⟨rfl, rfl⟩)

theorem estBind_err_shortCircuits (prog : ProgEnv) (Q : Val → Heap → Prop)
    (hQ : Q (.ptr 0) (estHeap estErrTag)) :
    OmniEval prog [(0, .ptr 0)] [] (estHeap estErrTag) (mkESTBindCode 0 estOkCode estErrRet) Q := by
  unfold mkESTBindCode estErrRet
  exact OmniEval.cases (scrutVal := .ptr 0) (env' := [(0, .ptr 0)]) (branch := .ret 0)
    rfl rfl (OmniEval.ret rfl (by decide) hQ)

/-- The caller observes the error object `.ptr 0` of the `tag = 1` heap. -/
def estErrObs (v : Val) (h : Heap) : Prop :=
  observe [] v h = observe [] (.ptr 0) (estHeap estErrTag)

theorem estErrObs_closed : ObsClosed [] estErrObs :=
  fun _ _ _ _ hEq hQ => hEq.symm.trans hQ

mutual
theorem stripWorldAlt_idem (W : List VarId) :
    ∀ a : Alt Code, stripWorldAlt false W (stripWorldAlt false W a) = stripWorldAlt false W a
  | .ctorAlt _ _ _ b => by simp only [stripWorldAlt, stripWorldCode_idem W b]
  | .litAlt _ b => by simp only [stripWorldAlt, stripWorldCode_idem W b]

theorem stripWorldAltList_idem (W : List VarId) :
    ∀ as : List (Alt Code),
      stripWorldAltList false W (stripWorldAltList false W as) = stripWorldAltList false W as
  | [] => rfl
  | a :: rest => by
    simp only [stripWorldAltList, stripWorldAlt_idem W a, stripWorldAltList_idem W rest]

/-- Stripping twice strips nothing more. -/
theorem stripWorldCode_idem (W : List VarId) :
    ∀ c : Code, stripWorldCode false W (stripWorldCode false W c) = stripWorldCode false W c
  | .letLit _ _ _ k => by simp only [stripWorldCode, stripWorldCode_idem W k]
  | .letOp _ _ _ _ k => by simp only [stripWorldCode, stripWorldCode_idem W k]
  | .alloc _ _ _ _ k => by simp only [stripWorldCode, stripWorldCode_idem W k]
  | .reuse _ _ _ _ _ k => by simp only [stripWorldCode, stripWorldCode_idem W k]
  | .rcInc _ _ k => by simp only [stripWorldCode, stripWorldCode_idem W k]
  | .rcDec _ _ k => by simp only [stripWorldCode, stripWorldCode_idem W k]
  | .call _ _ _ _ k => by
    simp only [stripWorldCode, stripWorldCode_idem W k, List.filter_filter, Bool.and_self]
  | .cases _ alts (some c) => by
    simp only [stripWorldCode, stripWorldAltList_idem W alts, stripWorldCode_idem W c]
  | .cases _ alts none => by simp only [stripWorldCode, stripWorldAltList_idem W alts]
  | .jp _ _ b k => by
    simp only [stripWorldCode, Bool.false_eq_true, ite_false, eraseWorldParams, List.filter_filter,
      Bool.and_self, stripWorldCode_idem W b, stripWorldCode_idem W k]
  | .jmp _ _ => by simp only [stripWorldCode, List.filter_filter, Bool.and_self]
  | .guard _ f r => by simp only [stripWorldCode, stripWorldCode_idem W f, stripWorldCode_idem W r]
  | .ret _ => rfl
  | .unreachable => rfl
end

mutual
theorem jpWorldIds_stripWorldAlt (W : List VarId) :
    ∀ a : Alt Code, jpWorldIdsAlt (stripWorldAlt false W a) = []
  | .ctorAlt _ _ _ b => by simp only [stripWorldAlt, jpWorldIdsAlt, jpWorldIds_stripWorldCode W b]
  | .litAlt _ b => by simp only [stripWorldAlt, jpWorldIdsAlt, jpWorldIds_stripWorldCode W b]

theorem jpWorldIds_stripWorldAltList (W : List VarId) :
    ∀ as : List (Alt Code), jpWorldIdsAltList (stripWorldAltList false W as) = []
  | [] => rfl
  | a :: rest => by
    simp only [stripWorldAltList, jpWorldIdsAltList, jpWorldIds_stripWorldAlt W a,
      jpWorldIds_stripWorldAltList W rest, List.append_nil]

/-- Erasure leaves no `.unit` join-point parameter. -/
theorem jpWorldIds_stripWorldCode (W : List VarId) :
    ∀ c : Code, jpWorldIds (stripWorldCode false W c) = []
  | .letLit _ _ _ k => by simp only [stripWorldCode, jpWorldIds, jpWorldIds_stripWorldCode W k]
  | .letOp _ _ _ _ k => by simp only [stripWorldCode, jpWorldIds, jpWorldIds_stripWorldCode W k]
  | .alloc _ _ _ _ k => by simp only [stripWorldCode, jpWorldIds, jpWorldIds_stripWorldCode W k]
  | .reuse _ _ _ _ _ k => by simp only [stripWorldCode, jpWorldIds, jpWorldIds_stripWorldCode W k]
  | .rcInc _ _ k => by simp only [stripWorldCode, jpWorldIds, jpWorldIds_stripWorldCode W k]
  | .rcDec _ _ k => by simp only [stripWorldCode, jpWorldIds, jpWorldIds_stripWorldCode W k]
  | .call _ _ _ _ k => by simp only [stripWorldCode, jpWorldIds, jpWorldIds_stripWorldCode W k]
  | .cases _ alts (some c) => by
    simp only [stripWorldCode, jpWorldIds, jpWorldIds_stripWorldAltList W alts,
      jpWorldIds_stripWorldCode W c, List.append_nil]
  | .cases _ alts none => by
    simp only [stripWorldCode, jpWorldIds, jpWorldIds_stripWorldAltList W alts]
  | .jp _ _ b k => by
    simp [stripWorldCode, jpWorldIds, eraseWorldParams, jpWorldIds_stripWorldCode W b,
      jpWorldIds_stripWorldCode W k, List.filter_filter]
    intro p _ hp
    simp [bne, hp]
  | .jmp _ _ => rfl
  | .guard _ f r => by
    simp only [stripWorldCode, jpWorldIds, jpWorldIds_stripWorldCode W f,
      jpWorldIds_stripWorldCode W r, List.append_nil]
  | .ret _ => rfl
  | .unreachable => rfl
end

theorem jpWorldIds_eraseWorldCode (W : List VarId) (c : Code) :
    jpWorldIds (eraseWorldCode W c) = [] :=
  jpWorldIds_stripWorldCode W c

theorem eraseWorldDecl_posWitness : worldErasureContract eraseWorldDecl := by
  intro d hDisc
  simp only [WorldTokenDisciplined, worldDisciplined, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true'] at hDisc
  exact ⟨rfl, rfl, rfl, rfl, jpWorldIds_eraseWorldCode _ _, hDisc.2,
    stripWorldCode_idem _ _⟩

theorem ioCaller_disciplined : WorldTokenDisciplined (worldIds ioCaller) ioCaller.body := by
  unfold WorldTokenDisciplined
  decide

theorem ioJpDecl_disciplined : WorldTokenDisciplined (worldIds ioJpDecl) ioJpDecl.body := by
  unfold WorldTokenDisciplined
  decide

theorem ioProg_aligned : WorldProgAligned ioProg.decls = true := by decide

theorem ioJpProg_aligned : WorldProgAligned ioJpProg.decls = true := by decide

/-- A fresh local `.unit` passed to a world parameter is rejected: the call site
would keep it while the callee drops the parameter. -/
theorem misalignedCaller_not_aligned :
    WorldTokenDisciplined (worldIds misalignedCaller) misalignedCaller.body ∧
    WorldProgAligned [ioCallee, misalignedCaller] = false := by
  unfold WorldTokenDisciplined
  decide

/-- The trailing token leaves both the signature and the call site. -/
theorem eraseWorldDecl_drops_token :
    worldIds ioCaller = [1] ∧
    (eraseWorldDecl ioCaller).params = [{ id := 0, name := "x", ty := .obj }] ∧
    (eraseWorldDecl ioCaller).body = .call 2 .obj "ioCallee" [0] (.ret 2) :=
  ⟨rfl, rfl, rfl⟩

/-- The caller passes `_y.1` on to an allocating callee; erasing the parameter, the
argument, and the callee's parameter preserves every observation. -/
theorem eraseWorld_refines :
    RefinesOn ioProg (eraseWorldProg ioProg) worldAdmitted
      ioCaller.body (eraseWorldDecl ioCaller).body := by
  intro roots env h Q ⟨_, x, hEnv, _⟩ _ hEval
  subst hEnv
  change OmniEval ioProg _ [] h (.call 2 .obj "ioCallee" [0, 1] (.ret 2)) Q at hEval
  cases hEval with
  | callExtern _ hNoF => simp [ioProg, ioCallee] at hNoF
  | callInternal hA hF hB hBody hK =>
    simp [VarEnv.lookup?] at hA
    subst hA
    simp [ioProg, ioCallee] at hF
    subst hF
    simp [bindParamList, worldParams, VarEnv.bind] at hB
    subst hB
    cases hBody with
    | alloc hO hS hAl hR =>
      simp [VarEnv.lookup?] at hO
      subst hO
      simp at hS
      subst hS
      cases hR with
      | ret hl hWf hq =>
        simp [VarEnv.bind, VarEnv.lookup?] at hl
        subst hl
        change OmniEval (eraseWorldProg ioProg) _ [] h (.call 2 .obj "ioCallee" [0] (.ret 2)) Q
        refine OmniEval.callInternal (argVals := [x]) (d := eraseWorldDecl ioCallee)
          (calleeEnv := [(0, x)]) (by simp [VarEnv.lookup?]) rfl rfl
          (OmniEval.alloc (objVals := [x]) (scPairs := []) (by simp [VarEnv.lookup?]) rfl hAl
            (OmniEval.ret (by simp [VarEnv.bind, VarEnv.lookup?]) hWf hq)) ?_
        intro v hMid hMidQ
        cases hK v hMid hMidQ with
        | ret hl2 hWf2 hq2 => exact OmniEval.ret hl2 hWf2 hq2

/-- Jumping with the world token to a join point: erasing the `.unit` join-point
parameter and the matching `jmp` argument preserves every observation. -/
theorem eraseWorld_jp_refines :
    RefinesOn ioJpProg (eraseWorldProg ioJpProg) worldAdmitted
      ioJpDecl.body (eraseWorldDecl ioJpDecl).body := by
  intro roots env h Q ⟨_, x, hEnv, _⟩ _ hEval
  subst hEnv
  change OmniEval ioJpProg _ [] h
    (.jp 5 [{ id := 3, name := "y", ty := .obj }, { id := 4, name := "w2", ty := .unit }]
      (.ret 3) (.jmp 5 [0, 1])) Q at hEval
  cases hEval with
  | jp hk =>
    cases hk with
    | jmp hA hJ hB hBody =>
      simp [VarEnv.lookup?] at hA
      subst hA
      simp [JPEntry.id] at hJ
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hJ
      simp [bindParamList, VarEnv.bind] at hB
      subst hB
      cases hBody with
      | ret hl hWf hq =>
        simp [VarEnv.lookup?] at hl
        subst hl
        change OmniEval (eraseWorldProg ioJpProg) _ [] h
          (.jp 5 [{ id := 3, name := "y", ty := .obj }] (.ret 3) (.jmp 5 [0])) Q
        exact OmniEval.jp (OmniEval.jmp (argVals := [x]) (by simp [VarEnv.lookup?]) rfl rfl
          (OmniEval.ret (by simp [VarEnv.bind, VarEnv.lookup?]) hWf hq))

/-- Drops the `.unit` parameter but leaves the call-site argument in place. -/
def unrewrittenCallErasureMutant (d : Decl) : Decl :=
  { d with params := eraseWorldParams d.params }

theorem unrewrittenCallErasureMutant_not_contract :
    ¬ worldErasureContract unrewrittenCallErasureMutant := by
  intro hC
  obtain ⟨_, _, _, _, _, hFree, _⟩ := hC ioCaller ioCaller_disciplined
  exact absurd (hFree 1 (by decide)) (by decide)

/-- Erases the world parameter and also the first non-`.unit` parameter. -/
def nonUnitParamErasureMutant (d : Decl) : Decl :=
  { eraseWorldDecl d with params := (eraseWorldParams d.params).drop 1 }

theorem nonUnitParamErasureMutant_not_contract :
    ¬ worldErasureContract nonUnitParamErasureMutant := by
  intro hC
  obtain ⟨_, _, _, hParams, _⟩ := hC ioCaller ioCaller_disciplined
  exact absurd hParams (by decide)

/-- Strips world arguments from `call` and `jmp` but keeps `.unit` join-point
parameters, so the `jmp` no longer matches its join point's arity. -/
def keptJpParamErasureMutant (d : Decl) : Decl :=
  { d with params := eraseWorldParams d.params, body := stripWorldCode true (worldIds d) d.body }

theorem keptJpParamErasureMutant_not_contract :
    ¬ worldErasureContract keptJpParamErasureMutant := by
  intro hC
  obtain ⟨_, _, _, _, hJp, _⟩ := hC ioJpDecl ioJpDecl_disciplined
  exact absurd hJp (by decide)

/-- `ESTOutcome` is what the bind's scrutinee cell decodes to, and the short-circuit
returns a heap object that still decodes to the same `.err`. -/
theorem estBind_decodesHeapResult :
    decodeESTHeapResult (estHeap estOkTag) (.ptr 0) = some (.ok .unit) ∧
    decodeESTHeapResult (estHeap estErrTag) (.ptr 0) = some (.err .unit) ∧
    OmniEval {} [(0, .ptr 0)] [] (estHeap estErrTag) (mkESTBindCode 0 estOkCode estErrRet)
      (fun v h => decodeESTHeapResult h v = some (.err .unit)) :=
  ⟨rfl, rfl, estBind_err_shortCircuits {} _ rfl⟩

/-- The swallowing bind runs `okCode` on `tag = 1` and returns a fresh `tag = 0`
cell instead of the error object. -/
theorem swallowedErrorBindCode_not_refines :
    ¬ RefinesOn {} {} estBindAdmitted
      (mkESTBindCode 0 estOkCode estErrRet)
      (swallowedErrorBindCode 0 estOkCode) := by
  intro hRef
  have hMut := hRef [] [(0, .ptr 0)] (estHeap estErrTag) estErrObs ⟨rfl, rfl, Or.inr rfl⟩
    estErrObs_closed (estBind_err_shortCircuits {} estErrObs rfl)
  unfold swallowedErrorBindCode estOkCode at hMut
  have hObs := omniEval_ret_inv
    (omniEval_allocNil_inv (omniEval_cases_inv hMut rfl rfl) rfl) rfl
  simp [estErrObs, observe, denote, denoteAux, denoteListAux, Heap.lookup?, Heap.writeCell,
    estHeap, estErrTag, estOkTag] at hObs

/-- The replacing bind returns `unit` on `tag = 1`. -/
theorem replacedErrorBindCode_not_refines :
    ¬ RefinesOn {} {} estBindAdmitted
      (mkESTBindCode 0 estOkCode estErrRet)
      (replacedErrorBindCode 0 1 estOkCode) := by
  intro hRef
  have hMut := hRef [] [(0, .ptr 0)] (estHeap estErrTag) estErrObs ⟨rfl, rfl, Or.inr rfl⟩
    estErrObs_closed (estBind_err_shortCircuits {} estErrObs rfl)
  unfold replacedErrorBindCode at hMut
  have hObs := omniEval_ret_inv (omniEval_cases_inv (omniEval_letLit_inv hMut) rfl rfl) rfl
  simp [estErrObs, observe, denote, denoteAux, denoteListAux, Heap.lookup?, estHeap,
    evalLit] at hObs

end LeanNative.Semantics.Wave1Specs
