import Lean.Compiler.LCNF.Basic
import LeanNative.Semantics.HeapAndPrim
import LeanNative.Semantics.Wave1Specs
import LeanNative.Semantics.LCNFPrim
import LeanNative.IR.LCNFIngest

/-!
# Big-step omni-semantics of impure LCNF (`LeanNative.Semantics.LCNFEval`)

Source semantics for the impure LCNF fragment accepted by `LCNFIngest` (Track C Spec Brief,
`docs/proof-plans/C-ingest-spec-brief.md`, §1–2). `LCNFEval prog ρ jps h c Q` reads like `OmniEval`:
running `c` from `(ρ, jps, h)` hits no undefined behaviour, terminates, and every reachable outcome
`(v, h')` satisfies `valWellFormed h' v ∧ Q v h'`. `unreach` has no rule.

Values and heap are shared with `HeapAndPrim` (`Val`, `Heap`, `HeapObj`). Every rule follows Lean 4.36
`EmitC` + `lean.h` on a 64-bit target and is written independently of `LCNFIngest` — the `LCNFEval`
evaluation relation itself never calls `lowerImpureCode`/`lowerImpureDecl`/`ingestDecls`; only the
syntactic fragment classifiers (`InFragment`/`inFragAux`) share the primitive/type tables
(`matchScalarPrimOp?`, `classifyImpureType?`, `matchRuntimeShimFap?`):
- literals: `uintN` gives `.word`, a small `Nat` gives `lean_box n` (`.imm n`), `erased` gives `lean_box(0)`;
- `oproj`/`uproj`/`sproj` read `lean_ctor_get{,_usize,_uintN}` at byte offset `8 * i (+ off)` from the
  start of the fields; `uproj` uses the `.usize` slot (`fieldSlot?`), while `sproj` reads 1/2/4/8
  little-endian `.i8` byte slots (or a matching single scalar slot) via `readLcnfScalar?`;
- `ctor`: `Bool.false/true` give `.word .i8 0/1`; a nullary constructor gives `lean_box cidx`; otherwise
  `lean_alloc_ctor` with the object arguments and a zeroed scalar area (`ctorScalarArea`, byte-granular
  `.i8` slots after the `c.usize` `.usize` slots);
- `reset n x` (`EmitC.emitReset`): if `x` is exclusive, release its first `n` fields
  (`lean_ctor_release`: `dec`, then store `lean_box(0)`) and bind the token to `x`; otherwise
  `lean_dec_ref x` and bind `lean_box(0)`;
- `reuse tok c u args` (`EmitC.emitReuse`): a scalar token allocates; a pointer token is rewritten in
  place (requiring `rc = 1`, matching object arity, and no self-reference; tag updated when `u`), its
  scalar area kept;
- `box`/`unbox` (`lean_box`/`lean_box_uint64`/`lean_box_usize` and inverses), `isShared` (`!lean_is_exclusive`);
- `fap`: scalar intrinsics through `lcnfScalarFap` (Lean core operations, `LCNFPrim`), local declarations
  nested like `OmniEval.callInternal`, anything else through `prog.extCall` keyed by Lean name;
- `inc`/`dec` (`lean_inc{,_ref}{,_n}`, `lean_dec{,_ref}`): an unchecked (`check = false`) RC operation on a
  scalar is UB, so it has no rule; persistent RC operations (a no-op in `EmitC`) and
  `lean_dec_ref_known` (`objs? = some _`) have no rule; `del` is `lean_del_object` (frees the cell
  without touching its fields);
- `oset`/`uset`/`setTag` through `Wave1Specs.heapObjSet`/`heapScalarSet`/`heapTagSet`, and `sset`
  through little-endian byte-granular `writeLcnfScalar?`;
- `cases` takes the first `ctorAlt` whose `cidx` is the scrutinee tag, else the `default` branch, else
  it is stuck (conservative w.r.t. `EmitC`, which falls through to the last alternative);
- `jp`/`jmp` capture lexically through `LJPEntry`, copying `OmniEval.{jp,jmp}`.

`InFragment` is the checked (Bool, fuel-bounded) fragment predicate; see its docstring for the
explicit exclusions beyond brief §1.
-/

namespace LeanNative.Semantics.LCNFImpure

open Lean.Compiler.LCNF (Code LetValue LetDecl Arg Param CtorInfo Alt FunDecl Cases Decl DeclValue LitValue)
open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Semantics.Wave1Specs (heapObjSet heapScalarSet heapTagSet)

/-! ## Environments, join points, programs -/

abbrev LEnv := List (Lean.FVarId × Val)

def LEnv.lookup? (ρ : LEnv) (x : Lean.FVarId) : Option Val :=
  (ρ.find? (·.1 == x)).map (·.2)

def LEnv.bind (ρ : LEnv) (x : Lean.FVarId) (v : Val) : LEnv :=
  (x, v) :: ρ.filter (·.1 != x)

/-- Lexically scoped LCNF join point: parameters, captured environment, captured join points, body. -/
inductive LJPEntry where
  | mk (id : Lean.FVarId) (params : List (Param .impure)) (capEnv : LEnv) (capJps : List LJPEntry)
      (body : Code .impure)

def LJPEntry.id : LJPEntry → Lean.FVarId
  | .mk i _ _ _ _ => i

/-- A program: the local impure declarations and an oracle for every non-local callee (by Lean name). -/
structure LProg where
  decls   : List (Decl .impure) := []
  extCall : Lean.Name → List Val → Heap → (Val → Heap → Prop) → Prop := fun _ _ _ _ => False

/-! ## Types, arguments, parameters -/

/-- Word scalar carried by an impure LCNF type (`ImpureType.uint8 … usize`; `Bool` is `uint8_t`). -/
def scalarOfType? : Lean.Expr → Option ScalarTy
  | .const n _ =>
    if n == ``UInt8 || n == ``Bool then some .i8
    else if n == ``UInt16 then some .i16
    else if n == ``UInt32 then some .i32
    else if n == ``UInt64 then some .i64
    else if n == ``USize then some .usize
    else none
  | _ => none

/-- The `lcVoid` world-token type (`ImpureType.void`). -/
def isVoidType : Lean.Expr → Bool
  | .const n _ => n == ``lcVoid
  | _ => false

/-- An argument's runtime value: `erased` is `lean_box(0)`. -/
def argVal (ρ : LEnv) : Arg .impure → Option Val
  | .erased => some (.imm 0)
  | .fvar x => ρ.lookup? x
  | .type .. => none

def argVals (ρ : LEnv) (as : Array (Arg .impure)) : Option (List Val) :=
  as.toList.mapM (argVal ρ)

/-- Bind parameters left to right; an `lcVoid` parameter is bound to `.unit` (the erased world). -/
def bindL? : List (Param .impure) → List Val → LEnv → Option LEnv
  | [], [], ρ => some ρ
  | p :: ps, v :: vs, ρ => bindL? ps vs (ρ.bind p.fvarId (if isVoidType p.type then .unit else v))
  | _, _, _ => none

/-- Local callee with a body to run: a local declaration with at least one parameter (a nullary
    declaration is a global constant in `EmitC`, read through `extCall`). -/
def findLocal (prog : LProg) (fn : Lean.Name) : Option (Decl .impure) :=
  prog.decls.find? (fun d => d.name == fn && !d.params.isEmpty)

def litVal : LitValue → Option Val
  | .uint8 v  => some (.word .i8 (BitVec.ofNat 64 v.toNat))
  | .uint16 v => some (.word .i16 (BitVec.ofNat 64 v.toNat))
  | .uint32 v => some (.word .i32 (BitVec.ofNat 64 v.toNat))
  | .uint64 v => some (.word .i64 v.toBitVec)
  | .usize v  => some (.word .usize v.toBitVec)
  | .nat n    => if n < 2 ^ 63 then some (.imm n) else none
  | .str _    => none

def isPtrVal : Val → Bool
  | .ptr _ => true
  | _ => false

/-! ## Constructor layout and field access -/

/-- Greedy slot types covering `n` scalar bytes, largest word first (retained for `LNIR0` layout
    comparison; `LCNFEval.ctorScalarArea` itself models `c.ssize` at byte granularity). -/
def padTys : Nat → Nat → List ScalarTy
  | 0, _ => []
  | fuel + 1, n =>
    if n = 0 then []
    else
      let s : ScalarTy := if 8 ≤ n then .i64 else if 4 ≤ n then .i32 else if 2 ≤ n then .i16 else .i8
      s :: padTys fuel (n - s.byteSize)

/-- Zeroed scalar area of `lean_alloc_ctor(cidx, size, usize * 8 + ssize)`: `c.usize` `.usize`
    slots first, followed by `c.ssize` `.i8` byte slots.
    TCB note: `ctorScalarArea` zero-initializes the scalar bytes, whereas C `lean_alloc_ctor`
    leaves the scalar payload uninitialized until written by `uset`/`sset`. -/
def ctorScalarArea (c : CtorInfo) : List (ScalarTy × BitVec 64) :=
  (List.replicate c.usize ScalarTy.usize ++ List.replicate c.ssize ScalarTy.i8).map (·, 0#64)

/-- Index of the scalar slot of type `s` starting exactly at byte `off` of a scalar area. -/
def slotAt? : Nat → ScalarTy → List (ScalarTy × BitVec 64) → Option Nat
  | _, _, [] => none
  | off, s, (s', _) :: rest =>
    if off = 0 then (if s' = s then some 0 else none)
    else if off < s'.byteSize then none
    else (slotAt? (off - s'.byteSize) s rest).map (· + 1)

/-- Scalar slot at byte offset `byteOff` from the start of the fields (objects come first, 8 bytes each). -/
def fieldSlot? (o : HeapObj) (byteOff : Nat) (s : ScalarTy) : Option Nat :=
  if byteOff < o.objs.length * 8 then none else slotAt? (byteOff - o.objs.length * 8) s o.scalars

def readScalar? (o : HeapObj) (byteOff : Nat) (s : ScalarTy) : Option Val := do
  let i ← fieldSlot? o byteOff s
  let p ← o.scalars[i]?
  some (.word s (s.clamp p.2))

/-- Read `count` consecutive `.i8` byte slots starting at slot index `idx` as a little-endian word. -/
def readBytesLE? (sc : List (ScalarTy × BitVec 64)) (idx : Nat) : Nat → Option (BitVec 64)
  | 0 => some 0#64
  | k + 1 => do
    let p ← sc[idx + k]?
    if p.1 = .i8 then
      let lo ← readBytesLE? sc idx k
      let byteVal := ScalarTy.i8.clamp p.2
      some (lo ||| (byteVal <<< BitVec.ofNat 64 (8 * k)))
    else none

/-- Write the low `count` little-endian bytes of `bv` into consecutive `.i8` byte slots starting at `idx`. -/
def writeBytesLE? (sc : List (ScalarTy × BitVec 64)) (idx : Nat) (bv : BitVec 64) :
    Nat → Option (List (ScalarTy × BitVec 64))
  | 0 => some sc
  | k + 1 => do
    let sc1 ← writeBytesLE? sc idx bv k
    let p ← sc1[idx + k]?
    if p.1 = .i8 then
      let byteVal := ScalarTy.i8.clamp (bv >>> BitVec.ofNat 64 (8 * k))
      some (sc1.set (idx + k) (.i8, byteVal))
    else none

/-- Read a scalar of width `s` at byte offset `byteOff` from the start of `o`'s fields.
    Reads `s.byteSize` consecutive `.i8` byte slots in little-endian order (supporting packed multi-field
    constructors such as `Pair32`), or falls back to an exact typed slot `slotAt?` (e.g. `boxWide`). -/
def readLcnfScalar? (o : HeapObj) (byteOff : Nat) (s : ScalarTy) : Option Val :=
  if byteOff < o.objs.length * 8 then none
  else
    let relOff := byteOff - o.objs.length * 8
    match slotAt? relOff .i8 o.scalars with
    | some idx =>
      match readBytesLE? o.scalars idx s.byteSize with
      | some bv => some (.word s (s.clamp bv))
      | none => none
    | none =>
      match slotAt? relOff s o.scalars with
      | some i =>
        match o.scalars[i]? with
        | some p => some (.word s (s.clamp p.2))
        | none => none
      | none => none

/-- Exclusive write of a scalar of width `s` at byte offset `byteOff` in cell `a`.
    Writes `s.byteSize` consecutive `.i8` byte slots in little-endian order when the scalar area is
    byte-granular, or updates an exact typed slot `slotAt?` via `heapScalarSet`. -/
def writeLcnfScalar? (h : Heap) (a : Addr) (byteOff : Nat) (s : ScalarTy) (bv : BitVec 64) :
    Option Heap := do
  let o ← h.lookup? a
  if o.rc ≠ 1 then none
  else if byteOff < o.objs.length * 8 then none
  else
    let relOff := byteOff - o.objs.length * 8
    match slotAt? relOff .i8 o.scalars with
    | some idx => do
      let sc' ← writeBytesLE? o.scalars idx (s.clamp bv) s.byteSize
      some (h.writeCell a { o with scalars := sc' })
    | none => do
      let j ← slotAt? relOff s o.scalars
      heapScalarSet h a j s bv

/-- `lean_ctor_release` on fields `0 … n-1`: decrement each field, then store `lean_box(0)`. -/
def releaseFields (h : Heap) (a : Addr) : Nat → Option Heap
  | 0 => some h
  | i + 1 => do
    let h1 ← releaseFields h a i
    let o ← h1.lookup? a
    let v ← o.objs[i]?
    let h2 ← heapRcDec h1 v 1
    let o2 ← h2.lookup? a
    some (h2.writeCell a { o2 with objs := o2.objs.set i (.imm 0) })

/-- In-place `reuse` of exclusive cell `a`: requires `rc = 1`, matching object arity, and no
    self-reference (`valWellFormed (h.eraseCell a)`), matching `heapObjSet` and `heapReuse`. -/
def reuseInPlace (h : Heap) (a : Addr) (c : CtorInfo) (update : Bool) (objs : List Val) : Option Heap := do
  let o ← h.lookup? a
  if o.rc == 1 && objs.length == o.objs.length && objs.all (valWellFormed (h.eraseCell a)) then
    some (h.writeCell a { o with tag := if update then c.cidx else o.tag, objs := objs })
  else none

def isBoolCtor (c : CtorInfo) : Bool :=
  c.name == ``Bool.false || c.name == ``Bool.true

/-- Tag a `cases` dispatches on (`lean_obj_tag`, or the scalar itself). -/
def valTag (h : Heap) : Val → Option Nat
  | .word _ b => some b.toNat
  | .imm t => some t
  | .ptr a => (h.lookup? a).map (·.tag)
  | .unit => none

def findCtorAlt (tag : Nat) : List (Alt .impure) → Option (Code .impure)
  | [] => none
  | .ctorAlt i k _ :: rest => if i.cidx == tag then some k else findCtorAlt tag rest
  | _ :: rest => findCtorAlt tag rest

def findDefault : List (Alt .impure) → Option (Code .impure)
  | [] => none
  | .default k :: _ => some k
  | _ :: rest => findDefault rest

def selectAlt (tag : Nat) (alts : List (Alt .impure)) : Option (Code .impure) :=
  match findCtorAlt tag alts with
  | some k => some k
  | none => findDefault alts

/-! ## The big-step relation -/

/-- Big-step omni-semantics of impure LCNF (one rule per construct of brief §1; `unreach` has none). -/
inductive LCNFEval (prog : LProg) :
    LEnv → List LJPEntry → Heap → Code .impure → (Val → Heap → Prop) → Prop where
  | ret {ρ jps h x v Q} :
      ρ.lookup? x = some v →
      valWellFormed h v = true →
      Q v h →
      LCNFEval prog ρ jps h (.return x) Q
  | lit {ρ jps h d lv v k Q} :
      d.value = .lit lv →
      litVal lv = some v →
      LCNFEval prog (ρ.bind d.fvarId v) jps h k Q →
      LCNFEval prog ρ jps h (.let d k) Q
  | erased {ρ jps h d k Q} :
      d.value = .erased →
      LCNFEval prog (ρ.bind d.fvarId (.imm 0)) jps h k Q →
      LCNFEval prog ρ jps h (.let d k) Q
  | oproj {ρ jps h d i y a o v k Q} :
      d.value = .oproj i y →
      ρ.lookup? y = some (.ptr a) →
      h.lookup? a = some o →
      o.objs[i]? = some v →
      LCNFEval prog (ρ.bind d.fvarId v) jps h k Q →
      LCNFEval prog ρ jps h (.let d k) Q
  | uproj {ρ jps h d i y a o v k Q} :
      d.value = .uproj i y →
      ρ.lookup? y = some (.ptr a) →
      h.lookup? a = some o →
      readScalar? o (i * 8) .usize = some v →
      LCNFEval prog (ρ.bind d.fvarId v) jps h k Q →
      LCNFEval prog ρ jps h (.let d k) Q
  | sproj {ρ jps h d n off y a o s v k Q} :
      d.value = .sproj n off y →
      scalarOfType? d.type = some s →
      ρ.lookup? y = some (.ptr a) →
      h.lookup? a = some o →
      readLcnfScalar? o (n * 8 + off) s = some v →
      LCNFEval prog (ρ.bind d.fvarId v) jps h k Q →
      LCNFEval prog ρ jps h (.let d k) Q
  | ctorBool {ρ jps h d c args k Q} :
      d.value = .ctor c args →
      isBoolCtor c = true →
      LCNFEval prog (ρ.bind d.fvarId (.word .i8 (BitVec.ofNat 64 c.cidx))) jps h k Q →
      LCNFEval prog ρ jps h (.let d k) Q
  | ctorNullary {ρ jps h d c args k Q} :
      d.value = .ctor c args →
      isBoolCtor c = false →
      c.size = 0 → c.usize = 0 → c.ssize = 0 →
      LCNFEval prog (ρ.bind d.fvarId (.imm c.cidx)) jps h k Q →
      LCNFEval prog ρ jps h (.let d k) Q
  | ctorAlloc {ρ jps h h' d c args vs v k Q} :
      d.value = .ctor c args →
      isBoolCtor c = false →
      ¬ (c.size = 0 ∧ c.usize = 0 ∧ c.ssize = 0) →
      argVals ρ args = some vs →
      vs.length = c.size →
      heapAlloc h c.cidx vs (ctorScalarArea c) = some (v, h') →
      LCNFEval prog (ρ.bind d.fvarId v) jps h' k Q →
      LCNFEval prog ρ jps h (.let d k) Q
  | resetExcl {ρ jps h h' d n y a o k Q} :
      d.value = .reset n y →
      ρ.lookup? y = some (.ptr a) →
      h.lookup? a = some o →
      o.rc = 1 →
      releaseFields h a n = some h' →
      LCNFEval prog (ρ.bind d.fvarId (.ptr a)) jps h' k Q →
      LCNFEval prog ρ jps h (.let d k) Q
  | resetShared {ρ jps h h' d n y a o k Q} :
      d.value = .reset n y →
      ρ.lookup? y = some (.ptr a) →
      h.lookup? a = some o →
      o.rc ≠ 1 →
      heapRcDec h (.ptr a) 1 = some h' →
      LCNFEval prog (ρ.bind d.fvarId (.imm 0)) jps h' k Q →
      LCNFEval prog ρ jps h (.let d k) Q
  | reuseAlloc {ρ jps h h' d tok c u args t vs v k Q} :
      d.value = .reuse tok c u args →
      ρ.lookup? tok = some (.imm t) →
      argVals ρ args = some vs →
      vs.length = c.size →
      heapAlloc h c.cidx vs (ctorScalarArea c) = some (v, h') →
      LCNFEval prog (ρ.bind d.fvarId v) jps h' k Q →
      LCNFEval prog ρ jps h (.let d k) Q
  | reuseInPlace {ρ jps h h' d tok c u args a vs k Q} :
      d.value = .reuse tok c u args →
      ρ.lookup? tok = some (.ptr a) →
      argVals ρ args = some vs →
      reuseInPlace h a c u vs = some h' →
      LCNFEval prog (ρ.bind d.fvarId (.ptr a)) jps h' k Q →
      LCNFEval prog ρ jps h (.let d k) Q
  | boxSmall {ρ jps h d ty y s b k Q} :
      d.value = .box ty y →
      scalarOfType? ty = some s →
      s.bits ≤ 32 →
      ρ.lookup? y = some (.word s b) →
      LCNFEval prog (ρ.bind d.fvarId (.imm (s.clamp b).toNat)) jps h k Q →
      LCNFEval prog ρ jps h (.let d k) Q
  | boxWide {ρ jps h h' d ty y s b v k Q} :
      d.value = .box ty y →
      scalarOfType? ty = some s →
      32 < s.bits →
      ρ.lookup? y = some (.word s b) →
      heapAlloc h 0 [] [(s, s.clamp b)] = some (v, h') →
      LCNFEval prog (ρ.bind d.fvarId v) jps h' k Q →
      LCNFEval prog ρ jps h (.let d k) Q
  | unboxSmall {ρ jps h d y s n k Q} :
      d.value = .unbox y →
      scalarOfType? d.type = some s →
      s.bits ≤ 32 →
      ρ.lookup? y = some (.imm n) →
      LCNFEval prog (ρ.bind d.fvarId (.word s (s.clamp (BitVec.ofNat 64 n)))) jps h k Q →
      LCNFEval prog ρ jps h (.let d k) Q
  | unboxWide {ρ jps h d y s a o v k Q} :
      d.value = .unbox y →
      scalarOfType? d.type = some s →
      32 < s.bits →
      ρ.lookup? y = some (.ptr a) →
      h.lookup? a = some o →
      readScalar? o 0 s = some v →
      LCNFEval prog (ρ.bind d.fvarId v) jps h k Q →
      LCNFEval prog ρ jps h (.let d k) Q
  | isShared {ρ jps h d y a o k Q} :
      d.value = .isShared y →
      ρ.lookup? y = some (.ptr a) →
      h.lookup? a = some o →
      LCNFEval prog (ρ.bind d.fvarId (.word .i8 (if o.rc ≠ 1 then 1#64 else 0#64))) jps h k Q →
      LCNFEval prog ρ jps h (.let d k) Q
  | fvarCopy {ρ jps h d f v k Q} :
      d.value = .fvar f #[] →
      ρ.lookup? f = some v →
      valWellFormed h v = true →
      LCNFEval prog (ρ.bind d.fvarId v) jps h k Q →
      LCNFEval prog ρ jps h (.let d k) Q
  | fapPrim {ρ jps h d fn args vs v k Q} :
      d.value = .fap fn args →
      argVals ρ args = some vs →
      lcnfScalarFap fn vs = some v →
      LCNFEval prog (ρ.bind d.fvarId v) jps h k Q →
      LCNFEval prog ρ jps h (.let d k) Q
  | fapLocal {ρ jps h d fn args vs dd body ρ' k Q Qmid} :
      d.value = .fap fn args →
      argVals ρ args = some vs →
      (∀ ws, lcnfScalarFap fn ws = none) →
      findLocal prog fn = some dd →
      dd.value = .code body →
      bindL? dd.params.toList vs [] = some ρ' →
      LCNFEval prog ρ' [] h body Qmid →
      (∀ v hMid, Qmid v hMid → LCNFEval prog (ρ.bind d.fvarId v) jps hMid k Q) →
      LCNFEval prog ρ jps h (.let d k) Q
  | fapExt {ρ jps h d fn args vs k Q Qmid} :
      d.value = .fap fn args →
      argVals ρ args = some vs →
      (∀ ws, lcnfScalarFap fn ws = none) →
      findLocal prog fn = none →
      prog.extCall fn vs h Qmid →
      (∀ v hMid, Qmid v hMid → LCNFEval prog (ρ.bind d.fvarId v) jps hMid k Q) →
      LCNFEval prog ρ jps h (.let d k) Q
  | inc {ρ jps h h' y n chk v k Q} :
      ρ.lookup? y = some v →
      (chk = true ∨ isPtrVal v = true) →
      heapRcInc h v n = some h' →
      LCNFEval prog ρ jps h' k Q →
      LCNFEval prog ρ jps h (.inc y n chk false k) Q
  | dec {ρ jps h h' y chk v k Q} :
      ρ.lookup? y = some v →
      (chk = true ∨ isPtrVal v = true) →
      heapRcDec h v 1 = some h' →
      LCNFEval prog ρ jps h' k Q →
      LCNFEval prog ρ jps h (.dec y 1 chk false none k) Q
  | delPtr {ρ jps h y a o k Q} :
      ρ.lookup? y = some (.ptr a) →
      h.lookup? a = some o →
      LCNFEval prog ρ jps (h.eraseCell a) k Q →
      LCNFEval prog ρ jps h (.del y k) Q
  | delScalar {ρ jps h y t k Q} :
      ρ.lookup? y = some (.imm t) →
      LCNFEval prog ρ jps h k Q →
      LCNFEval prog ρ jps h (.del y k) Q
  | oset {ρ jps h h' y i arg a v k Q} :
      ρ.lookup? y = some (.ptr a) →
      argVal ρ arg = some v →
      heapObjSet h a i v = some h' →
      LCNFEval prog ρ jps h' k Q →
      LCNFEval prog ρ jps h (.oset y i arg k) Q
  | uset {ρ jps h h' y i z a o b j k Q} :
      ρ.lookup? y = some (.ptr a) →
      ρ.lookup? z = some (.word .usize b) →
      h.lookup? a = some o →
      fieldSlot? o (i * 8) .usize = some j →
      heapScalarSet h a j .usize b = some h' →
      LCNFEval prog ρ jps h' k Q →
      LCNFEval prog ρ jps h (.uset y i z k) Q
  | sset {ρ jps h h' y i off z ty s a o b k Q} :
      scalarOfType? ty = some s →
      ρ.lookup? y = some (.ptr a) →
      ρ.lookup? z = some (.word s b) →
      h.lookup? a = some o →
      writeLcnfScalar? h a (i * 8 + off) s b = some h' →
      LCNFEval prog ρ jps h' k Q →
      LCNFEval prog ρ jps h (.sset y i off z ty k) Q
  | setTag {ρ jps h h' y c a k Q} :
      ρ.lookup? y = some (.ptr a) →
      heapTagSet h a c = some h' →
      LCNFEval prog ρ jps h' k Q →
      LCNFEval prog ρ jps h (.setTag y c k) Q
  | cases {ρ jps h tn rt x alts v t body Q} :
      ρ.lookup? x = some v →
      valTag h v = some t →
      selectAlt t alts.toList = some body →
      LCNFEval prog ρ jps h body Q →
      LCNFEval prog ρ jps h (.cases (.mk tn rt x alts)) Q
  | jp {ρ jps h fid bn ps ty body k Q} :
      LCNFEval prog ρ (LJPEntry.mk fid ps.toList ρ jps body :: jps.filter (fun e => e.id != fid)) h k Q →
      LCNFEval prog ρ jps h (.jp (.mk fid bn ps ty body) k) Q
  | jmp {ρ jps h fid args vs ps capEnv capJps body ρ' Q} :
      argVals ρ args = some vs →
      jps.find? (fun e => e.id == fid) = some (LJPEntry.mk fid ps capEnv capJps body) →
      bindL? ps vs capEnv = some ρ' →
      LCNFEval prog ρ' (LJPEntry.mk fid ps capEnv capJps body :: capJps.filter (fun e => e.id != fid))
        h body Q →
      LCNFEval prog ρ jps h (.jmp fid args) Q

/-- Postcondition monotonicity of `LCNFEval`. -/
theorem LCNFEval.mono {prog : LProg} {ρ : LEnv} {jps : List LJPEntry} {h : Heap} {c : Code .impure}
    {Q1 Q2 : Val → Heap → Prop}
    (hEval : LCNFEval prog ρ jps h c Q1) (hImp : ∀ v h', Q1 v h' → Q2 v h') :
    LCNFEval prog ρ jps h c Q2 := by
  induction hEval generalizing Q2 with
  | ret hx hwf hQ => exact .ret hx hwf (hImp _ _ hQ)
  | lit h1 h2 _ ih => exact .lit h1 h2 (ih hImp)
  | erased h1 _ ih => exact .erased h1 (ih hImp)
  | oproj h1 h2 h3 h4 _ ih => exact .oproj h1 h2 h3 h4 (ih hImp)
  | uproj h1 h2 h3 h4 _ ih => exact .uproj h1 h2 h3 h4 (ih hImp)
  | sproj h1 h2 h3 h4 h5 _ ih => exact .sproj h1 h2 h3 h4 h5 (ih hImp)
  | ctorBool h1 h2 _ ih => exact .ctorBool h1 h2 (ih hImp)
  | ctorNullary h1 h2 h3 h4 h5 _ ih => exact .ctorNullary h1 h2 h3 h4 h5 (ih hImp)
  | ctorAlloc h1 h2 h3 h4 h5 h6 _ ih => exact .ctorAlloc h1 h2 h3 h4 h5 h6 (ih hImp)
  | resetExcl h1 h2 h3 h4 h5 _ ih => exact .resetExcl h1 h2 h3 h4 h5 (ih hImp)
  | resetShared h1 h2 h3 h4 h5 _ ih => exact .resetShared h1 h2 h3 h4 h5 (ih hImp)
  | reuseAlloc h1 h2 h3 h4 h5 _ ih => exact .reuseAlloc h1 h2 h3 h4 h5 (ih hImp)
  | reuseInPlace h1 h2 h3 h4 _ ih => exact .reuseInPlace h1 h2 h3 h4 (ih hImp)
  | boxSmall h1 h2 h3 h4 _ ih => exact .boxSmall h1 h2 h3 h4 (ih hImp)
  | boxWide h1 h2 h3 h4 h5 _ ih => exact .boxWide h1 h2 h3 h4 h5 (ih hImp)
  | unboxSmall h1 h2 h3 h4 _ ih => exact .unboxSmall h1 h2 h3 h4 (ih hImp)
  | unboxWide h1 h2 h3 h4 h5 h6 _ ih => exact .unboxWide h1 h2 h3 h4 h5 h6 (ih hImp)
  | isShared h1 h2 h3 _ ih => exact .isShared h1 h2 h3 (ih hImp)
  | fvarCopy h1 h2 h3 _ ih => exact .fvarCopy h1 h2 h3 (ih hImp)
  | fapPrim h1 h2 h3 _ ih => exact .fapPrim h1 h2 h3 (ih hImp)
  | fapLocal h1 h2 h3 h4 h5 h6 hB _ _ ihK =>
    exact .fapLocal h1 h2 h3 h4 h5 h6 hB (fun v hm hq => ihK v hm hq hImp)
  | fapExt h1 h2 h3 h4 h5 _ ihK =>
    exact .fapExt h1 h2 h3 h4 h5 (fun v hm hq => ihK v hm hq hImp)
  | inc h1 h2 h3 _ ih => exact .inc h1 h2 h3 (ih hImp)
  | dec h1 h2 h3 _ ih => exact .dec h1 h2 h3 (ih hImp)
  | delPtr h1 h2 _ ih => exact .delPtr h1 h2 (ih hImp)
  | delScalar h1 _ ih => exact .delScalar h1 (ih hImp)
  | oset h1 h2 h3 _ ih => exact .oset h1 h2 h3 (ih hImp)
  | uset h1 h2 h3 h4 h5 _ ih => exact .uset h1 h2 h3 h4 h5 (ih hImp)
  | sset h1 h2 h3 h4 h5 _ ih => exact .sset h1 h2 h3 h4 h5 (ih hImp)
  | setTag h1 h2 _ ih => exact .setTag h1 h2 (ih hImp)
  | cases h1 h2 h3 _ ih => exact .cases h1 h2 h3 (ih hImp)
  | jp _ ih => exact .jp (ih hImp)
  | jmp h1 h2 h3 _ ih => exact .jmp h1 h2 h3 (ih hImp)

/-! ## The accepted fragment (checked) -/

/-- `x` is not a live `reset` token. -/
def tokFree (toks : List Lean.FVarId) (x : Lean.FVarId) : Bool := !toks.contains x

def argTokFree (toks : List Lean.FVarId) : Arg .impure → Bool
  | .fvar x => tokFree toks x
  | _ => true

def argsTokFree (toks : List Lean.FVarId) (as : Array (Arg .impure)) : Bool :=
  as.toList.all (argTokFree toks)

/-- A `sset` width `ingest` lowers (`lean_native_rt_ctor_set_uint{8,16,32,64}`). -/
def ssetWord? : Option ScalarTy → Bool
  | some .i8 | some .i16 | some .i32 | some .i64 => true
  | _ => false

/-- Accepted `let` values; `ty` is the bound variable's type, `toks` the live `reset` tokens. -/
def letValueOK (toks : List Lean.FVarId) (ty : Lean.Expr) : LetValue .impure → Bool
  | .lit (.nat n) => decide (n < 2 ^ 31)
  | .lit (.str _) => false
  | .lit _ => true
  | .erased => true
  | .oproj _ y _ | .uproj _ y _ | .isShared y _ => tokFree toks y
  | .sproj _ _ y _ => tokFree toks y && (scalarOfType? ty).isSome
  | .ctor _ args _ => argsTokFree toks args
  | .reset _ y _ => tokFree toks y
  | .reuse tok _ _ args _ => toks.contains tok && argsTokFree toks args
  | .box bty y _ => tokFree toks y && (scalarOfType? bty).isSome
  | .unbox y _ => tokFree toks y && (scalarOfType? ty).isSome
  | .fap _ args _ => argsTokFree toks args
  | .fvar f args => args.isEmpty && tokFree toks f
  | .pap .. | .const .. | .proj .. => false

def isResetValue : LetValue .impure → Bool
  | .reset .. => true
  | _ => false

/-- Fuel-bounded fragment check, threading the live `reset` tokens (`ResetDisciplined`: a token is
    only used as a `reuse` slot or by `dec`). Beyond brief §1 it rejects, with the reason:
    - `del` (`lean_del_object` frees a cell *without* decrementing its fields; ingest rejects it
      because the former `rcDec` translation decremented them; counterexample in `LCNFEvalWit`);
    - `dec` with `objs? = some _` (`lean_dec_ref_known` decrements only the first `objs` fields) or `n ≠ 1`
      (`EmitC` asserts `n = 1`);
    - persistent `inc`/`dec` (a no-op in `EmitC`; the shared heap has no persistent objects);
    - `pap`, and `fvar f args` with `args ≠ []` (closures, phase 2). Running out of fuel rejects. -/
def inFragAux : Nat → List Lean.FVarId → Code .impure → Bool
  | 0, _, _ => false
  | fuel + 1, toks, c =>
    match c with
    | .let d k =>
      letValueOK toks d.type d.value &&
        inFragAux fuel (if isResetValue d.value then d.fvarId :: toks else toks) k
    | .jp (.mk _ _ _ _ body) k => inFragAux fuel toks body && inFragAux fuel toks k
    | .jmp _ args => argsTokFree toks args
    | .cases (.mk _ _ x alts) =>
      tokFree toks x && alts.toList.all (fun alt => inFragAux fuel toks alt.getCode)
    | .return x => tokFree toks x
    | .unreach _ => true
    | .oset y _ a k => tokFree toks y && argTokFree toks a && inFragAux fuel toks k
    | .uset y _ z k => tokFree toks y && tokFree toks z && inFragAux fuel toks k
    | .sset y _ _ z ty k =>
      tokFree toks y && tokFree toks z && ssetWord? (scalarOfType? ty) && inFragAux fuel toks k
    | .setTag y _ k => tokFree toks y && inFragAux fuel toks k
    | .inc y _ _ p k => !p && tokFree toks y && inFragAux fuel toks k
    | .dec _ n _ p objs? k => !p && n == 1 && objs?.isNone && inFragAux fuel toks k
    | .del .. => false
    | .fun .. => false

/-- The impure LCNF fragment of brief §1, code level (with the exclusions documented on `inFragAux`).
    The declaration-level checks (value classes, `reset` windows) are in `DeclInFragment`. -/
def InFragment (c : Code .impure) : Bool := inFragAux 16384 [] c

/-! ## Value classes: the typing discipline of the fragment

`LCNFEval` is untyped, while `ingest` chooses the lowering of `cases`, `box`/`unbox` and constructors
from declared types. `declTyped` checks that every binder's declared type has the runtime class its
value has (object, word of a given width, or world token), threading a class environment: a copy keeps
its class, a scalar `cases` scrutinee is a declared word whose alternative tags fit its width, `box`/`unbox`
operands match their declared types, and `Bool.false`/`Bool.true` constructors have `cidx` `0`/`1`. -/

/-- Runtime class of a value: object (boxed or tagged pointer), a word scalar, or the world token. -/
inductive TCls where
  | obj
  | word (s : ScalarTy)
  | void
  deriving DecidableEq, Repr

/-- Class of a declared impure type (`Float`/`Float32` are outside the fragment). -/
def tclsOf? (ty : Lean.Expr) : Option TCls :=
  match ty with
  | .const n _ =>
    if n == ``Float || n == ``Float32 then none
    else match scalarOfType? ty with
      | some s => some (.word s)
      | none => if isVoidType ty then some .void else some .obj
  | _ =>
    match ty.getAppFn with
    | .const n _ =>
      if n == ``Float || n == ``Float32 || n == ``lcVoid || n == ``UInt8 || n == ``Bool
          || n == ``UInt16 || n == ``UInt32 || n == ``UInt64 || n == ``USize then none
      else some .obj
    | _ => some .obj

def lnirCls : LNIRType → TCls
  | .scalar s => .word s
  | .unit => .void
  | .obj => .obj

/-- Result class of a scalar intrinsic (comparisons return a `uint8_t`). -/
def primCls? (fn : Lean.Name) : Option TCls :=
  match LCNFIngest.matchScalarPrimOp? fn with
  | some (_, ty) => some (if ty == .scalar .i1 then .word .i8 else lnirCls ty)
  | none => none

abbrev TEnv := List (Lean.FVarId × TCls)

def TEnv.cls (Γ : TEnv) (x : Lean.FVarId) : Option TCls :=
  (Γ.find? (·.1 == x)).map (·.2)

def argCls (Γ : TEnv) : Arg .impure → Option TCls
  | .erased => some .obj
  | .fvar x => Γ.cls x
  | .type .. => none

/-- Runtime arity `ingest` uses to pick a runtime shim: non-erased, non-world arguments. -/
def rtArity (Γ : TEnv) (args : Array (Arg .impure)) : Nat :=
  (args.toList.filter fun a => match a with
    | .fvar x => Γ.cls x != some .void
    | _ => false).length

/-- Every argument is an object (erased arguments are `lean_box(0)`): constructor fields and `oset`
    values are `lean_object*`; scalar fields are written by `uset`/`sset`. -/
def argsObj (Γ : TEnv) (args : Array (Arg .impure)) : Bool :=
  args.toList.all fun a => argCls Γ a == some .obj

def boolCidxOK (c : CtorInfo) : Bool :=
  (c.name != ``Bool.false || c.cidx == 0) && (c.name != ``Bool.true || c.cidx == 1)

def isWord : TCls → Bool
  | .word _ => true
  | _ => false

/-- The let value has the class `dc` of its declared type. -/
def letClsOK (Γ : TEnv) (dc : TCls) : LetValue .impure → Bool
  | .lit (.uint8 _) => dc == .word .i8
  | .lit (.uint16 _) => dc == .word .i16
  | .lit (.uint32 _) => dc == .word .i32
  | .lit (.uint64 _) => dc == .word .i64
  | .lit (.usize _) => dc == .word .usize
  | .lit (.nat _) => dc == .obj
  | .lit (.str _) => false
  | .erased => dc == .obj
  | .oproj _ y _ => dc == .obj && Γ.cls y == some .obj
  | .uproj _ y _ => dc == .word .usize && Γ.cls y == some .obj
  | .sproj _ _ y _ => isWord dc && Γ.cls y == some .obj
  | .ctor c args _ =>
    if isBoolCtor c then dc == .word .i8 && boolCidxOK c else dc == .obj && argsObj Γ args
  | .reset _ y _ => dc == .obj && Γ.cls y == some .obj
  | .reuse tok _ _ args _ => dc == .obj && Γ.cls tok == some .obj && argsObj Γ args
  | .box bty y _ =>
    dc == .obj && (match scalarOfType? bty with
      | some s => Γ.cls y == some (.word s)
      | none => false)
  | .unbox y _ => isWord dc && Γ.cls y == some .obj
  | .isShared y _ => dc == .word .i8 && Γ.cls y == some .obj
  | .fap fn args _ =>
    match primCls? fn with
    | some pc => dc == pc
    | none =>
      match LCNFIngest.matchRuntimeShimFap? fn (rtArity Γ args) with
      | some (_, rty) => dc == lnirCls rty
      | none => true
  | .fvar f args => args.isEmpty && Γ.cls f == some dc
  | .pap .. | .const .. | .proj .. => false

/-- Classes of a parameter list (`none` on `Float`). -/
def paramCls? (ps : List (Param .impure)) : Option (List TCls) :=
  ps.mapM fun p => tclsOf? p.type

/-- Binds left to right like `bindL?`, so a later parameter shadows an earlier one in both. -/
def bindCls (ps : List (Param .impure)) (cs : List TCls) (Γ : TEnv) : TEnv :=
  (ps.zip cs).foldl (fun Γ' pc => (pc.1.fvarId, pc.2) :: Γ') Γ

/-- `ctorAlt` tags of a word scrutinee fit its width. -/
def altFits (s : ScalarTy) : Alt .impure → Bool
  | .ctorAlt i _ _ => decide (i.cidx < 2 ^ s.bits)
  | _ => true

/-- Fuel-bounded class check: `Γ` binder classes, `J` join-point parameter classes, `r` return class. -/
def typedAux : Nat → TEnv → List (Lean.FVarId × List TCls) → TCls → Code .impure → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, Γ, J, r, c =>
    match c with
    | .let d k =>
      match tclsOf? d.type with
      | some dc => letClsOK Γ dc d.value && typedAux fuel ((d.fvarId, dc) :: Γ) J r k
      | none => false
    | .jp (.mk fid _ ps _ body) k =>
      match paramCls? ps.toList with
      | some cs =>
        typedAux fuel (bindCls ps.toList cs Γ) ((fid, cs) :: J) r body &&
          typedAux fuel Γ ((fid, cs) :: J) r k
      | none => false
    | .jmp fid args =>
      match (J.find? (·.1 == fid)).map (·.2) with
      | some cs => args.toList.mapM (argCls Γ) == some cs
      | none => false
    | .cases (.mk _ _ x alts) =>
      match Γ.cls x with
      | some .obj => alts.toList.all fun alt => typedAux fuel Γ J r alt.getCode
      | some (.word s) => alts.toList.all fun alt => altFits s alt && typedAux fuel Γ J r alt.getCode
      | _ => false
    | .return x => Γ.cls x == some r
    | .unreach _ => true
    | .oset y _ a k => Γ.cls y == some .obj && argCls Γ a == some .obj && typedAux fuel Γ J r k
    | .uset y _ z k =>
      Γ.cls y == some .obj && Γ.cls z == some (.word .usize) && typedAux fuel Γ J r k
    | .sset y _ _ z ty k =>
      Γ.cls y == some .obj &&
        (match scalarOfType? ty with
         | some s => Γ.cls z == some (.word s)
         | none => false) && typedAux fuel Γ J r k
    | .setTag y _ k | .inc y _ _ _ k | .dec y _ _ _ _ k | .del y k =>
      Γ.cls y == some .obj && typedAux fuel Γ J r k
    | .fun .. => false

/-- Return type of an impure signature: strip the parameter binders (as `ingest` does). -/
def retTypeExpr : Nat → Lean.Expr → Lean.Expr
  | 0, e => e
  | fuel + 1, .forallE _ _ b _ => retTypeExpr fuel b
  | _, e => e

/-- The body `c` of `d` is class-correct from its parameters to its declared return type. -/
def declTyped (d : Decl .impure) (c : Code .impure) : Bool :=
  match paramCls? d.params.toList, tclsOf? (retTypeExpr (d.params.size + 4) d.type) with
  | some cs, some r => typedAux 16384 (bindCls d.params.toList cs []) [] r c
  | _, _ => false

/-- Every parameter that `ingest` erases as a world token (`classifyImpureType? = .unit`) is literally
    `lcVoid`, the only type for which `bindL?` binds the erased world. The counterexample is a parameter of
    type `lcVoid a` (`.app`): ingest erases it, `bindL?` binds the argument. -/
def worldParamsVoid (ps : List (Param .impure)) : Bool :=
  ps.all fun p =>
    match LCNFIngest.classifyImpureType? p.type with
    | .ok .unit => isVoidType p.type
    | _ => true

/-- No `reuse` let. In-place reuse after an exclusive `reset` has three runtime premises no static check
    discharges (the reused cell's scalar layout and tag, and `rc = 1` aliasing: `LCNFEval` keeps the old
    scalars/tag, ingest's `LNIR0` `heapReuse` rewrites them), so the fragment drops `reuse`; the shared
    path (`dec tok 1`) stays. A faithful ingest lowering of `reset`/`reuse` will re-enlarge the fragment. -/
def noReuse : Nat → Code .impure → Bool
  | 0, _ => false
  | fuel + 1, code =>
    match code with
    | .let d k => (match d.value with | .reuse .. => false | _ => true) && noReuse fuel k
    | .jp (.mk _ _ _ _ b) k => noReuse fuel b && noReuse fuel k
    | .cases (.mk _ _ _ alts) => alts.toList.all fun alt => noReuse fuel alt.getCode
    | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k | .inc _ _ _ _ k
    | .dec _ _ _ _ _ k | .del _ k => noReuse fuel k
    | .jmp _ _ | .return _ | .unreach _ => true
    | .fun .. => false

/-! ## `reset` windows (`ResetDisciplined`, stream C3's `IngestRelReset`, folded in)

For every `let tok := reset n x; k`, `k` is a straight run of heap-free lets (literals, `erased`, scalar
intrinsics) not mentioning `tok`, ending in its consumer: `reuse tok c … args` with `c.size = n =
args.size` and `args` mentioning neither `tok` nor `x`, or `dec tok 1`; `tok` is dead afterwards.
`LCNFEvalWit.resetDisciplined_eq` proves this is C3's `ResetDisciplined`. -/

def rdArgMentions (fv : Lean.FVarId) : Arg .impure → Bool
  | .fvar y => y == fv
  | _ => false

def rdLetValueMentions (fv : Lean.FVarId) : LetValue .impure → Bool
  | .fvar y args => y == fv || args.toList.any (rdArgMentions fv)
  | .ctor _ args _ | .fap _ args _ | .pap _ args _ => args.toList.any (rdArgMentions fv)
  | .oproj _ y _ | .uproj _ y _ | .sproj _ _ y _ | .box _ y _ | .unbox y _ | .isShared y _
  | .reset _ y _ => y == fv
  | .reuse y _ _ args _ => y == fv || args.toList.any (rdArgMentions fv)
  | _ => false

def rdCodeMentions (fv : Lean.FVarId) : Nat → Code .impure → Bool
  | 0, _ => true
  | fuel + 1, code =>
    match code with
    | .let d k => d.fvarId == fv || rdLetValueMentions fv d.value || rdCodeMentions fv fuel k
    | .jp (.mk _ _ _ _ b) k => rdCodeMentions fv fuel b || rdCodeMentions fv fuel k
    | .jmp _ args => args.toList.any (rdArgMentions fv)
    | .cases (.mk _ _ d alts) => d == fv || alts.toList.any fun alt => rdCodeMentions fv fuel alt.getCode
    | .return y => y == fv
    | .unreach _ => false
    | .oset y _ a k => y == fv || rdArgMentions fv a || rdCodeMentions fv fuel k
    | .uset y _ z k | .sset y _ _ z _ k => y == fv || z == fv || rdCodeMentions fv fuel k
    | .setTag y _ k | .inc y _ _ _ k | .dec y _ _ _ _ k | .del y k => y == fv || rdCodeMentions fv fuel k
    | _ => true

def rdHeapFree : LetValue .impure → Bool
  | .lit (.str _) => false
  | .lit _ | .erased => true
  | .fap fn _ _ => (LCNFIngest.matchScalarPrimOp? fn).isSome
  | _ => false

def rdWindowOK (tok x : Lean.FVarId) (n : Nat) : Nat → Code .impure → Bool
  | 0, _ => false
  | fuel + 1, code =>
    match code with
    | .let d k =>
      match d.value with
      | .reuse slot info _ args _ =>
        slot == tok && info.size == n && args.size == n && !args.toList.any (rdArgMentions tok) &&
          !args.toList.any (rdArgMentions x) && d.fvarId != tok && !rdCodeMentions tok fuel k
      | v => rdHeapFree v && !rdLetValueMentions tok v && d.fvarId != tok && rdWindowOK tok x n fuel k
    | .dec y m _ _ _ k => y == tok && m == 1 && !rdCodeMentions tok fuel k
    | _ => false

def resetDisciplined : Nat → Code .impure → Bool
  | 0, _ => false
  | fuel + 1, code =>
    match code with
    | .let d k =>
      (match d.value with
       | .reset n x _ => rdWindowOK d.fvarId x n fuel k
       | _ => true) && resetDisciplined fuel k
    | .jp (.mk _ _ _ _ b) k => resetDisciplined fuel b && resetDisciplined fuel k
    | .cases (.mk _ _ _ alts) => alts.toList.all fun alt => resetDisciplined fuel alt.getCode
    | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k | .inc _ _ _ _ k
    | .dec _ _ _ _ _ k | .del _ k => resetDisciplined fuel k
    | .jmp _ _ | .return _ | .unreach _ => true
    | _ => false

/-! ## Declaration-level fragment -/

/-- Checked fragment of a declaration: safe, `InFragment`, class-correct (`declTyped`), world parameters
    literally `lcVoid`, no `reuse` (`noReuse`), and every `reset` window disciplined (`resetDisciplined`). -/
def declInFragB (d : Decl .impure) : Bool :=
  d.safe && match d.value with
    | .code c => InFragment c && declTyped d c && worldParamsVoid d.params.toList &&
        noReuse 16384 c && resetDisciplined 16384 c
    | _ => false

def DeclInFragment (d : Decl .impure) : Prop := declInFragB d = true

theorem DeclInFragment_iff {d : Decl .impure} :
    DeclInFragment d ↔ d.safe = true ∧ ∃ c, d.value = .code c ∧ InFragment c = true ∧
      declTyped d c = true ∧ worldParamsVoid d.params.toList = true ∧ noReuse 16384 c = true ∧
      resetDisciplined 16384 c = true := by
  unfold DeclInFragment declInFragB
  rcases hv : d.value with c | _ <;> simp [Bool.and_eq_true, and_assoc]

end LeanNative.Semantics.LCNFImpure
