import LeanNative.IR.Types
import LeanNative.IR.LNIR0

/-!
# Pass 2: Scalar & Non-Escaping Tuple Unboxing (`LeanNative.Transform.UnboxScalarTuple`)

Deterministic verified default pass #2:
1. **Scalar `box` → `unbox` roundtrip elimination**:
   Rewrites `unbox s (box s x) → copy x` and removes dead `box s x` bindings when the boxed
   temporary has zero remaining uses.
2. **Constructor field projection forwarding & non-escaping flat tuple unboxing**:
   Forwards `projObj idx` / `projScalar byteOff s` on locally allocated tuples/records (`alloc t tag objs scalars`)
   directly to `copy obj_idx` / `copy sc_var` (matching `m_objs[0]` byte layout `objs.length * 8 + cumulativeScalarByteOffset`),
   and eliminates non-escaping `alloc t ... (.rcDec t 1 k)`
   allocations (emitting balanced `rcDec obj_i 1` drops for any object fields `objs` so reference counts
   of caller-held objects remain exact!).
-/

namespace LeanNative.Transform.UnboxScalarTuple

open LeanNative.IR
open LeanNative.IR.LNIR0

structure UnboxEnv where
  boxedScalars : List (VarId × ScalarTy × VarId) := []
  localTuples  : List (VarId × Nat × List VarId × List (VarId × ScalarTy)) := []
  deriving Repr, Inhabited

def UnboxEnv.erase (u : UnboxEnv) (x : VarId) : UnboxEnv :=
  { boxedScalars := u.boxedScalars.filter (fun (b, _, src) => b != x && src != x)
    localTuples  := u.localTuples.filter (fun (t, _, objs, scs) =>
      t != x && !objs.contains x && !scs.any (·.1 == x)) }

def UnboxEnv.bindBox (u : UnboxEnv) (dst : VarId) (s : ScalarTy) (src : VarId) : UnboxEnv :=
  let u1 := u.erase dst
  if dst == src then u1
  else { u1 with boxedScalars := (dst, s, src) :: u1.boxedScalars }

def UnboxEnv.bindTuple (u : UnboxEnv) (dst : VarId) (tag : Nat)
    (objs : List VarId) (scalars : List (VarId × ScalarTy)) : UnboxEnv :=
  let u1 := u.erase dst
  if objs.contains dst || scalars.any (·.1 == dst) then u1
  else { u1 with localTuples := (dst, tag, objs, scalars) :: u1.localTuples }

def UnboxEnv.lookupBox? (u : UnboxEnv) (b : VarId) (s : ScalarTy) : Option VarId :=
  (u.boxedScalars.find? (fun (id, s', _) => id == b && s' == s)).map (fun (_, _, src) => src)

def UnboxEnv.lookupObjField? (u : UnboxEnv) (t : VarId) (idx : Nat) : Option VarId := do
  let (_, _, objs, _) ← u.localTuples.find? (fun (id, _, _, _) => id == t)
  objs[idx]?

/-- Look up a scalar variable of exact type `s` at byte offset `off` inside a constructor's scalar payload list. -/
def lookupScalarVarAtByte? : Nat → ScalarTy → List (VarId × ScalarTy) → Option VarId
  | _, _, [] => none
  | 0, s, (v, sStored) :: _ =>
    if sStored == s then some v else none
  | off, s, (_, sStored) :: rest =>
    let w := sStored.byteSize
    if off < w then none else lookupScalarVarAtByte? (off - w) s rest

def UnboxEnv.lookupScalarField? (u : UnboxEnv) (t : VarId) (byteOff : Nat) (s : ScalarTy) : Option VarId := do
  let (_, _, objs, scs) ← u.localTuples.find? (fun (id, _, _, _) => id == t)
  let objBytes := objs.length * 8
  if byteOff < objBytes then none
  else lookupScalarVarAtByte? (byteOff - objBytes) s scs

/-- Check if `k` consumes `t` solely via a single `.rcDec t 1 kRest` after pure `letLit`/`letOp` steps
    that no longer reference `t`, replacing `.rcDec t 1 kRest` with `objs` drops + `kRest`. -/
def eliminateDeadTupleDrop? (t : VarId) (objs : List VarId) : Code → Option Code
  | .rcDec src n kRest =>
    if src == t && n == 1 && !kRest.usesVar t then
      some (objs.foldr (fun oi acc => .rcDec oi 1 acc) kRest)
    else if src != t && !objs.contains src then
      (eliminateDeadTupleDrop? t objs kRest).map (.rcDec src n)
    else
      none
  | .letLit dst ty lit k =>
    if dst == t || objs.contains dst then none
    else (eliminateDeadTupleDrop? t objs k).map (.letLit dst ty lit)
  | .letOp dst ty op args k =>
    if dst == t || objs.contains dst || args.contains t || op == .isShared then none
    else (eliminateDeadTupleDrop? t objs k).map (.letOp dst ty op args)
  | _ => none

mutual

def unboxAlt (u : UnboxEnv) : Alt Code → Alt Code
  | .ctorAlt tag ob sb body =>
    let u' := (ob ++ sb.map Prod.fst).foldl UnboxEnv.erase u
    .ctorAlt tag ob sb (unboxCode u' body)
  | .litAlt l body =>
    .litAlt l (unboxCode u body)

def unboxAltList (u : UnboxEnv) : List (Alt Code) → List (Alt Code)
  | [] => []
  | a :: rest => unboxAlt u a :: unboxAltList u rest

def unboxOpt (u : UnboxEnv) : Option Code → Option Code
  | none => none
  | some d => some (unboxCode u d)

/-- Total single-pass scalar `box`/`unbox` & non-escaping tuple unboxing over `LNIR0.Code`. -/
def unboxCode (u : UnboxEnv) : Code → Code
  | .letLit dst ty lit k =>
    .letLit dst ty lit (unboxCode (u.erase dst) k)
  | .letOp dst .obj (.box s) [src] k =>
    if s.bits ≤ 32 then
      let k' := unboxCode (u.bindBox dst s src) k
      if !k'.usesVar dst then k'
      else .letOp dst .obj (.box s) [src] k'
    else
      .letOp dst .obj (.box s) [src] (unboxCode (u.erase dst) k)
  | .letOp dst (.scalar s) (.unbox s') [src] k =>
    if s == s' && s.bits ≤ 32 then
      match u.lookupBox? src s with
      | some rawScalar =>
        .letOp dst (.scalar s) .copy [rawScalar] (unboxCode (u.erase dst) k)
      | none =>
        .letOp dst (.scalar s) (.unbox s') [src] (unboxCode (u.erase dst) k)
    else
      .letOp dst (.scalar s) (.unbox s') [src] (unboxCode (u.erase dst) k)
  | .letOp dst .obj (.projObj idx) [src] k =>
    match u.lookupObjField? src idx with
    | some fieldVar =>
      .letOp dst .obj .copy [fieldVar] (unboxCode (u.erase dst) k)
    | none =>
      .letOp dst .obj (.projObj idx) [src] (unboxCode (u.erase dst) k)
  | .letOp dst (.scalar s) (.projScalar byteOff s') [src] k =>
    if s == s' then
      match u.lookupScalarField? src byteOff s with
      | some fieldVar =>
        .letOp dst (.scalar s) .copy [fieldVar] (unboxCode (u.erase dst) k)
      | none =>
        .letOp dst (.scalar s) (.projScalar byteOff s') [src] (unboxCode (u.erase dst) k)
    else
      .letOp dst (.scalar s) (.projScalar byteOff s') [src] (unboxCode (u.erase dst) k)
  | .letOp dst ty op args k =>
    .letOp dst ty op args (unboxCode (u.erase dst) k)
  | .alloc dst tag objs scalars k =>
    let k' := unboxCode (u.bindTuple dst tag objs scalars) k
    match eliminateDeadTupleDrop? dst objs k' with
    | some kElim => kElim
    | none => .alloc dst tag objs scalars k'
  | .reuse dst slot tag objs scalars k =>
    let uCleared := { (u.erase slot) with localTuples := [] }
    .reuse dst slot tag objs scalars (unboxCode (uCleared.bindTuple dst tag objs scalars) k)
  | .rcInc src n k =>
    .rcInc src n (unboxCode u k)
  | .rcDec src n k =>
    if n == 0 then unboxCode u k
    else .rcDec src n (unboxCode { (u.erase src) with localTuples := [] } k)
  | .call dst ty fn args k =>
    let u' := { (args.foldl UnboxEnv.erase (u.erase dst)) with localTuples := [] }
    .call dst ty fn args (unboxCode u' k)
  | .cases scrut alts default? =>
    .cases scrut (unboxAltList u alts) (unboxOpt u default?)
  | .jp id params body k =>
    let uBody := { (params.foldl (fun acc p => acc.erase p.id) u) with localTuples := [] }
    .jp id params (unboxCode uBody body) (unboxCode u k)
  | .jmp id args =>
    .jmp id args
  | .guard cond fast ref =>
    .guard cond (unboxCode u fast) (unboxCode u ref)
  | .ret src => .ret src
  | .unreachable => .unreachable

end

def runDecl (d : Decl) : Decl :=
  { d with body := unboxCode {} d.body }

def runModule (m : Module) : Module :=
  { m with decls := m.decls.map runDecl }

end LeanNative.Transform.UnboxScalarTuple
