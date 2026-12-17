import LeanNative.Semantics.MonoEval

namespace LeanNative.Semantics
open Lean.Compiler.LCNF (Code CtorInfo LetDecl Arg Decl)
open LCNFImpure LeanNative.IR

abbrev Owners := List Lean.FVarId

/-- Count occurrences, including distinct names for the same pointer and repeated inc credits. -/
def countPtr (ρ : LEnv) (owners : Owners) (a : Addr) : Nat :=
  (owners.filter fun x => ρ.lookup? x == some (.ptr a)).length

def liveWeight (ρ : LEnv) (h : Heap) (owners : Owners) (a : Addr) : Nat :=
  countPtr ρ owners a +
    (h.cells.flatMap fun p => p.2.objs).count (.ptr a)

def owned (ρ : LEnv) (h : Heap) (xs : Owners) : Bool :=
  xs.all (fun x => (ρ.lookup? x).any (valWellFormed h)) &&
  h.cells.all fun (a, o) => decide (liveWeight ρ h xs a ≤ o.rc)

inductive PerceusCode where
  | ret (x : Lean.FVarId)
  | inc (x : Lean.FVarId) (k : PerceusCode)
  | dec (x : Lean.FVarId) (k : PerceusCode)
  | ctor (d : Lean.FVarId) (c : CtorInfo) (xs : Owners) (k : PerceusCode)
  | resetReuse (d tok x : Lean.FVarId) (c : CtorInfo) (xs : Owners) (k : PerceusCode)
  | box (d x : Lean.FVarId) (ty : Lean.Expr) (k : PerceusCode)
  | unbox (d x : Lean.FVarId) (ty : Lean.Expr) (k : PerceusCode)

def objArgs (xs : Owners) : Array (Arg .impure) := (xs.map Arg.fvar).toArray

def PerceusCode.impure : PerceusCode → Code .impure
  | .ret x => .return x
  | .inc x k => .inc x 1 true false k.impure
  | .dec x k => .dec x 1 true false none k.impure
  | .ctor d c xs k => .let ⟨d, d.name, .const `obj [], .ctor c (objArgs xs)⟩ k.impure
  | .resetReuse d t x c xs k =>
    .let ⟨t, t.name, .const `obj [], .reset c.size x⟩
      (.let ⟨d, d.name, .const `obj [], .reuse t c true (objArgs xs)⟩ k.impure)
  | .box d x ty k => .let ⟨d, d.name, .const `obj [], .box ty x⟩ k.impure
  | .unbox d x ty k => .let ⟨d, d.name, ty, .unbox x⟩ k.impure

def consume : Owners → Owners → Option Owners
  | os, [] => some os
  | os, x :: xs => if os.contains x then consume (os.erase x) xs else none

def ctorOK (c : CtorInfo) : Bool :=
  c.size > 0 && c.size < 256 && c.cidx < 245 && c.usize == 0 && c.ssize == 0

structure CheckedRun (ρ : LEnv) (h : Heap) (p : PerceusCode) where
  result : Val
  finalHeap : Heap
  valid : ∀ (prog : LProg) (Q : Val → Heap → Prop), Q result finalHeap → LCNFEval prog ρ [] h p.impure Q

def evidence {α : Type} (o : Option α) : Option {x // o = some x} :=
  if h : o.isSome then some ⟨o.get h, (Option.some_get h).symm⟩ else none

def replayPerceus (ρ : LEnv) (h : Heap) (os : Owners) : (p : PerceusCode) → Option (CheckedRun ρ h p)
  | .ret x => do
    guard (owned ρ h os && os.contains x)
    let ⟨v, hv⟩ ← evidence (ρ.lookup? x)
    if hw : valWellFormed h v = true then
      some ⟨v, h, fun _ _ q => .ret hv hw q⟩
    else none
  | .inc x k => do
    guard (owned ρ h os && os.contains x)
    let ⟨v, hv⟩ ← evidence (ρ.lookup? x)
    let ⟨h', hh⟩ ← evidence (heapRcInc h v 1)
    let r ← replayPerceus ρ h' (x :: os) k
    some ⟨r.result, r.finalHeap, fun g Q q => .inc hv (.inl rfl) hh (r.valid g Q q)⟩
  | .dec x k => do
    guard (owned ρ h os && os.contains x)
    let ⟨v, hv⟩ ← evidence (ρ.lookup? x)
    let ⟨h', hh⟩ ← evidence (heapRcDec h v 1)
    let r ← replayPerceus ρ h' (os.erase x) k
    some ⟨r.result, r.finalHeap, fun g Q q => .dec hv (.inl rfl) hh (r.valid g Q q)⟩
  | .ctor d c xs k => do
    guard (owned ρ h os && ctorOK c && (ρ.lookup? d).isNone)
    let rest ← consume os xs
    let ⟨vs, ha⟩ ← evidence (argVals ρ (objArgs xs))
    if hc : isBoolCtor c = false ∧ ¬ (c.size = 0 ∧ c.usize = 0 ∧ c.ssize = 0) ∧ vs.length = c.size then
      let ⟨(v, h'), hh⟩ ← evidence (heapAlloc h c.cidx vs (ctorScalarArea c))
      let r ← replayPerceus (ρ.bind d v) h' (d :: rest) k
      some ⟨r.result, r.finalHeap, fun g Q q => .ctorAlloc rfl hc.1 hc.2.1 ha hc.2.2 hh (r.valid g Q q)⟩
    else none
  | .resetReuse d t x c xs k => do
    guard (owned ρ h os && ctorOK c && (ρ.lookup? d).isNone && (ρ.lookup? t).isNone && d != t)
    let rest ← consume os (x :: xs)
    let ⟨.ptr a, hv⟩ ← evidence (ρ.lookup? x) | none
    let ⟨o, ho⟩ ← evidence (h.lookup? a)
    guard (o.objs.length == c.size && o.scalars.isEmpty)
    if he : o.rc = 1 then
      let ⟨h₁, hr⟩ ← evidence (releaseFields h a c.size)
      let ρ₁ := ρ.bind t (.ptr a)
      let ⟨vs, ha⟩ ← evidence (argVals ρ₁ (objArgs xs))
      let ⟨h₂, hh⟩ ← evidence (reuseInPlace h₁ a c true vs)
      let r ← replayPerceus (ρ₁.bind d (.ptr a)) h₂ (d :: rest) k
      if ht : ρ₁.lookup? t = some (.ptr a) then
        some ⟨r.result, r.finalHeap, fun g Q q => .resetExcl rfl hv ho he hr
          (.reuseInPlace rfl ht ha hh (r.valid g Q q))⟩
      else none
    else
      let ⟨h₁, hr⟩ ← evidence (heapRcDec h (.ptr a) 1)
      let ρ₁ := ρ.bind t (.imm 0)
      let ⟨vs, ha⟩ ← evidence (argVals ρ₁ (objArgs xs))
      if hl : vs.length = c.size then
        let ⟨(v, h₂), hh⟩ ← evidence (heapAlloc h₁ c.cidx vs (ctorScalarArea c))
        let r ← replayPerceus (ρ₁.bind d v) h₂ (d :: rest) k
        if ht : ρ₁.lookup? t = some (.imm 0) then
          some ⟨r.result, r.finalHeap, fun g Q q => .resetShared rfl hv ho he hr
            (.reuseAlloc rfl ht ha hl hh (r.valid g Q q))⟩
        else none
      else none
  | .box d x ty k => do
    guard (owned ρ h os && os.contains x && (ρ.lookup? d).isNone)
    let ⟨.word s b, hv⟩ ← evidence (ρ.lookup? x) | none
    if hs : scalarOfType? ty = some s ∧ s.bits ≤ 32 then
      let r ← replayPerceus (ρ.bind d (.imm (s.clamp b).toNat)) h (d :: os) k
      some ⟨r.result, r.finalHeap, fun g Q q => .boxSmall rfl hs.1 hs.2 hv (r.valid g Q q)⟩
    else none
  | .unbox d x ty k => do
    guard (owned ρ h os && os.contains x && (ρ.lookup? d).isNone)
    let ⟨.imm n, hv⟩ ← evidence (ρ.lookup? x) | none
    let ⟨s, hs⟩ ← evidence (scalarOfType? ty)
    if hb : s.bits ≤ 32 ∧ n < 2 ^ s.bits then
      let r ← replayPerceus (ρ.bind d (.word s (s.clamp (BitVec.ofNat 64 n)))) h (d :: os) k
      some ⟨r.result, r.finalHeap, fun g Q q => .unboxSmall rfl hs hb.1 hv (r.valid g Q q)⟩
    else none

def monoInputs (ρ : LEnv) (h : Heap) : Option MonoEnv :=
  ρ.mapM fun (x, v) => (denote h v).map (x, ·)

def checkPerceusCode (ρ : LEnv) (h : Heap) (m : MonoCode) (p : PerceusCode) : Bool :=
  letI : DecidableEq MonoVal := monoEq
  -- Shadowing would count the first binding twice and miss the hidden pointer.
  (ρ.map Prod.fst).eraseDups.length == ρ.length &&
  match (monoInputs ρ h).bind (fun env => evalMonoCode env m), replayPerceus ρ h (ρ.map Prod.fst) p with
  | some t, some r => decide (denote r.finalHeap r.result = some t)
  | _, _ => false

def checkPerceusDecl (ρ : LEnv) (h : Heap) (m : MonoDecl) (p : PerceusCode) : Bool :=
  m.params == ρ.map Prod.fst && checkPerceusCode ρ h m.body p

end LeanNative.Semantics
