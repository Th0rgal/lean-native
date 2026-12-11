import Lean.Compiler.LCNF.Basic
import LeanNative.Semantics.HeapAndPrim
import LeanNative.Semantics.Wave1Specs
import LeanNative.Semantics.LCNFPrim

/-!
# Big-step omni-semantics of impure LCNF (`LeanNative.Semantics.LCNFEval`)

Source semantics for the impure LCNF fragment accepted by `LCNFIngest` (Track C Spec Brief,
`docs/proof-plans/C-ingest-spec-brief.md`, §1–2). `LCNFEval prog ρ jps h c Q` reads like `OmniEval`:
running `c` from `(ρ, jps, h)` hits no undefined behaviour, terminates, and every reachable outcome
`(v, h')` satisfies `valWellFormed h' v ∧ Q v h'`. `unreach` has no rule.

Values and heap are shared with `HeapAndPrim` (`Val`, `Heap`, `HeapObj`). Every rule follows Lean 4.36
`EmitC` + `lean.h` on a 64-bit target and is written independently of `LCNFIngest`:
- literals: `uintN` gives `.word`, a small `Nat` gives `lean_box n` (`.imm n`), `erased` gives `lean_box(0)`;
- `oproj`/`uproj`/`sproj` read `lean_ctor_get{,_usize,_uintN}` at byte offset `8 * i (+ off)` from the
  start of the fields; a scalar is found by its exact slot (`fieldSlot?`);
- `ctor`: `Bool.false/true` give `.word .i8 0/1`; a nullary constructor gives `lean_box cidx`; otherwise
  `lean_alloc_ctor` with the object arguments and a zeroed scalar area (`ctorScalarArea`);
- `reset n x` (`EmitC.emitReset`): if `x` is exclusive, release its first `n` fields
  (`lean_ctor_release`: `dec`, then store `lean_box(0)`) and bind the token to `x`; otherwise
  `lean_dec_ref x` and bind `lean_box(0)`;
- `reuse tok c u args` (`EmitC.emitReuse`): a scalar token allocates; a pointer token is rewritten in
  place (tag updated when `u`), its scalar area kept;
- `box`/`unbox` (`lean_box`/`lean_box_uint64`/`lean_box_usize` and inverses), `isShared` (`!lean_is_exclusive`);
- `fap`: scalar intrinsics through `lcnfScalarFap` (Lean core operations, `LCNFPrim`), local declarations
  nested like `OmniEval.callInternal`, anything else through `prog.extCall` keyed by Lean name;
- `inc`/`dec` (`lean_inc{,_ref}{,_n}`, `lean_dec{,_ref}`): an unchecked (`check = false`) RC operation on a
  scalar is UB, so it has no rule; persistent RC operations (a no-op in `EmitC`) and
  `lean_dec_ref_known` (`objs? = some _`) have no rule; `del` is `lean_del_object` (frees the cell
  without touching its fields);
- `oset`/`uset`/`sset`/`setTag` through `Wave1Specs.heapObjSet`/`heapScalarSet`/`heapTagSet`;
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

/-- Greedy slot types covering `n` scalar bytes, largest word first. -/
def padTys : Nat → Nat → List ScalarTy
  | 0, _ => []
  | fuel + 1, n =>
    if n = 0 then []
    else
      let s : ScalarTy := if 8 ≤ n then .i64 else if 4 ≤ n then .i32 else if 2 ≤ n then .i16 else .i8
      s :: padTys fuel (n - s.byteSize)

/-- Zeroed scalar area of `lean_alloc_ctor(cidx, size, usize * 8 + ssize)`: `usize` slots first. -/
def ctorScalarArea (c : CtorInfo) : List (ScalarTy × BitVec 64) :=
  (List.replicate c.usize ScalarTy.usize ++ padTys c.ssize c.ssize).map (·, 0#64)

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

/-- In-place `reuse` of cell `a`: same object arity, tag updated when `update`, scalar area kept. -/
def reuseInPlace (h : Heap) (a : Addr) (c : CtorInfo) (update : Bool) (objs : List Val) : Option Heap := do
  let o ← h.lookup? a
  if objs.length = o.objs.length ∧ objs.all (valWellFormed h) = true then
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
      readScalar? o (n * 8 + off) s = some v →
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
  | sset {ρ jps h h' y i off z ty s a o b j k Q} :
      scalarOfType? ty = some s →
      ρ.lookup? y = some (.ptr a) →
      ρ.lookup? z = some (.word s b) →
      h.lookup? a = some o →
      fieldSlot? o (i * 8 + off) s = some j →
      heapScalarSet h a j s b = some h' →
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
  | sset h1 h2 h3 h4 h5 h6 _ ih => exact .sset h1 h2 h3 h4 h5 h6 (ih hImp)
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
    - `del` (`lean_del_object` frees a cell *without* decrementing its fields, while ingest lowers
      `del` to `rcDec`, which also decrements them; counterexample in `LCNFEvalWit`);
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

/-- The impure LCNF fragment of brief §1 (with the exclusions documented on `inFragAux`). -/
def InFragment (c : Code .impure) : Bool := inFragAux 16384 [] c

def DeclInFragment (d : Decl .impure) : Prop :=
  d.safe = true ∧ ∃ c, d.value = .code c ∧ InFragment c = true

end LeanNative.Semantics.LCNFImpure
