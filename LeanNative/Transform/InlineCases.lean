import LeanNative.IR.Types
import LeanNative.IR.LNIR0

/-!
# Pass 1: Call-Cone Inlining & `cases`-of-`ctor`/`lit` Folding (`LeanNative.Transform.InlineCases`)

Deterministic verified default pass #1:
1. **`cases`-of-`ctor` & `cases`-of-`lit` folding**:
   Propagates known immutable ANF `letLit` and `alloc` bindings and folds `Code.cases` directly
   to the matching branch (binding pattern variables via `PrimOp.copy` projections).
2. **DAG Call-Cone Inlining**:
   Inlines non-recursive internal `LNIR0.Decl` callees up to a deterministic call-cone depth budget,
   using capture-free fresh `VarId` / `JoinPointId` alpha-renaming (`shiftVarsAndJps`) and either
   direct return splicing (single-return leaf callees) or a single continuation join point `retJp`
   (multi-branch callees, avoiding exponential continuation duplication).
-/

namespace LeanNative.Transform.InlineCases

open LeanNative.IR
open LeanNative.IR.LNIR0

/-- Known immutable ANF binding tracked during `cases`-of-`ctor`/`lit` folding. -/
inductive KnownBinding where
  | lit (l : Lit)
  | ctor (tag : Nat) (objs : List VarId) (scalars : List (VarId × ScalarTy))
  deriving Repr, DecidableEq, Inhabited

abbrev KnownEnv := List (VarId × KnownBinding)

def lookupKnown? (kenv : KnownEnv) (x : VarId) : Option KnownBinding :=
  (kenv.find? (·.1 == x)).map Prod.snd

def eraseKnown (kenv : KnownEnv) (x : VarId) : KnownEnv :=
  kenv.filter fun (id, kb) =>
    id != x &&
    match kb with
    | .lit _ => true
    | .ctor _ objs scs => !objs.contains x && !scs.any (·.1 == x)

def clearCtorFacts (kenv : KnownEnv) : KnownEnv :=
  kenv.filter fun (_, kb) =>
    match kb with
    | .lit _ => true
    | .ctor .. => false

def bindKnownCtorSafe (kenv : KnownEnv) (dst : VarId) (tag : Nat)
    (objs : List VarId) (scalars : List (VarId × ScalarTy)) : KnownEnv :=
  let k1 := eraseKnown kenv dst
  if objs.contains dst || scalars.any (·.1 == dst) then k1
  else (dst, .ctor tag objs scalars) :: k1

def noDupVars : List VarId → Bool
  | [] => true
  | v :: vs => !vs.contains v && noDupVars vs

def bindKnown (kenv : KnownEnv) (x : VarId) (kb : KnownBinding) : KnownEnv :=
  (x, kb) :: eraseKnown kenv x

/-- Wrap `body` with explicit `PrimOp.copy` bindings `dst_i := src_i`. -/
def bindCopies : List (VarId × LNIRType × VarId) → Code → Code
  | [], body => body
  | (dst, ty, src) :: rest, body =>
    .letOp dst ty .copy [src] (bindCopies rest body)

/-- Deterministically resolve `cases` when scrutinee is a known `Lit`. -/
def resolveLitCases (l : Lit) : List (Alt Code) → Option Code → Option Code
  | [], def? => def?
  | .litAlt al body :: rest, def? =>
    if al.normalized == l.normalized then some body
    else resolveLitCases l rest def?
  | .ctorAlt tag ob sb body :: rest, def? =>
    match l with
    | .imm t =>
      if t == tag && ob.isEmpty && sb.isEmpty then some body
      else resolveLitCases l rest def?
    | _ => resolveLitCases l rest def?

/-- Deterministically resolve `cases` when scrutinee is a known `alloc` constructor `(tag, objs, scalars)`. -/
def resolveCtorCases (tag : Nat) (objs : List VarId) (scalars : List (VarId × ScalarTy)) :
    List (Alt Code) → Option Code → Option Code
  | [], def? => def?
  | .litAlt _ _ :: rest, def? =>
    resolveCtorCases tag objs scalars rest def?
  | .ctorAlt aTag ob sb body :: rest, def? =>
    if aTag == tag then
      if ob.isEmpty && sb.isEmpty then
        some body
      else if ob.length == objs.length && sb.map Prod.snd == scalars.map Prod.snd then
        let dsts := ob ++ sb.map Prod.fst
        let srcs := objs ++ scalars.map Prod.fst
        if noDupVars dsts && !(dsts.any fun d => srcs.contains d) then
          let objCopies := (ob.zip objs).map fun (dst, src) => (dst, LNIRType.obj, src)
          let scCopies := (sb.zip scalars).map fun ((dst, sTy), (src, _)) => (dst, LNIRType.scalar sTy, src)
          some (bindCopies (objCopies ++ scCopies) body)
        else
          none
      else
        none
    else
      resolveCtorCases tag objs scalars rest def?

mutual

def foldCasesAlt (kenv : KnownEnv) : Alt Code → Alt Code
  | .ctorAlt tag ob sb body =>
    let kenv' := (ob ++ sb.map Prod.fst).foldl eraseKnown kenv
    .ctorAlt tag ob sb (foldCasesCode kenv' body)
  | .litAlt l body =>
    .litAlt l (foldCasesCode kenv body)

def foldCasesAltList (kenv : KnownEnv) : List (Alt Code) → List (Alt Code)
  | [] => []
  | a :: rest => foldCasesAlt kenv a :: foldCasesAltList kenv rest

def foldCasesOpt (kenv : KnownEnv) : Option Code → Option Code
  | none => none
  | some d => some (foldCasesCode kenv d)

/-- Fold `cases`-of-`lit` and `cases`-of-`ctor` across an `LNIR0.Code` tree (total structural recursion). -/
def foldCasesCode (kenv : KnownEnv) : Code → Code
  | .letLit dst ty lit k =>
    .letLit dst ty lit (foldCasesCode (bindKnown kenv dst (.lit lit)) k)
  | .letOp dst ty .copy [src] k =>
    let kenv' :=
      if dst == src then kenv
      else
        match lookupKnown? kenv src with
        | some (.lit l) => bindKnown kenv dst (.lit l)
        | _ => eraseKnown kenv dst
    .letOp dst ty .copy [src] (foldCasesCode kenv' k)
  | .letOp dst ty op args k =>
    .letOp dst ty op args (foldCasesCode (eraseKnown kenv dst) k)
  | .alloc dst tag objs scalars k =>
    .alloc dst tag objs scalars (foldCasesCode (bindKnownCtorSafe kenv dst tag objs scalars) k)
  | .reuse dst slot tag objs scalars k =>
    -- In-place reuse can mutate `slot` (or any uncounted `copy` alias of `slot`), so invalidate all live `.ctor` facts
    let kenvCleared := clearCtorFacts (eraseKnown kenv slot)
    .reuse dst slot tag objs scalars (foldCasesCode (bindKnownCtorSafe kenvCleared dst tag objs scalars) k)
  | .rcInc src n k =>
    .rcInc src n (foldCasesCode kenv k)
  | .rcDec src n k =>
    let kenv' := if n == 0 then kenv else clearCtorFacts (eraseKnown kenv src)
    .rcDec src n (foldCasesCode kenv' k)
  | .call dst ty fn args k =>
    let kenv' := clearCtorFacts ((dst :: args).foldl eraseKnown kenv)
    .call dst ty fn args (foldCasesCode kenv' k)
  | .cases scrut alts default? =>
    let alts' := foldCasesAltList kenv alts
    let def' := foldCasesOpt kenv default?
    match lookupKnown? kenv scrut with
    | some (.lit l) =>
      match resolveLitCases l alts' def' with
      | some folded => folded
      | none => .cases scrut alts' def'
    | some (.ctor tag objs scalars) =>
      match resolveCtorCases tag objs scalars alts' def' with
      | some folded => folded
      | none => .cases scrut alts' def'
    | none => .cases scrut alts' def'
  | .jp id params body k =>
    let kenvLits := (params.foldl (fun acc p => eraseKnown acc p.id) kenv).filter fun (_, kb) =>
      match kb with | .lit _ => true | .ctor .. => false
    .jp id params (foldCasesCode kenvLits body) (foldCasesCode kenv k)
  | .jmp id args =>
    .jmp id args
  | .guard cond fast refFallback =>
    .guard cond (foldCasesCode kenv fast) (foldCasesCode kenv refFallback)
  | .ret src => .ret src
  | .unreachable => .unreachable

end

/-! ## Capture-Free Alpha-Renaming & DAG Call-Cone Inlining -/

mutual

def shiftAlt (vOff jpOff : Nat) : Alt Code → Alt Code
  | .ctorAlt tag ob sb body =>
    .ctorAlt tag (ob.map (· + vOff)) (sb.map fun (v, s) => (v + vOff, s)) (shiftCode vOff jpOff body)
  | .litAlt l body =>
    .litAlt l (shiftCode vOff jpOff body)

def shiftAltList (vOff jpOff : Nat) : List (Alt Code) → List (Alt Code)
  | [] => []
  | a :: rest => shiftAlt vOff jpOff a :: shiftAltList vOff jpOff rest

def shiftOpt (vOff jpOff : Nat) : Option Code → Option Code
  | none => none
  | some d => some (shiftCode vOff jpOff d)

/-- Shift every `VarId` by `+ vOff` and every `JoinPointId` by `+ jpOff` (capture-free renaming). -/
def shiftCode (vOff jpOff : Nat) : Code → Code
  | .letLit dst ty lit k =>
    .letLit (dst + vOff) ty lit (shiftCode vOff jpOff k)
  | .letOp dst ty op args k =>
    .letOp (dst + vOff) ty op (args.map (· + vOff)) (shiftCode vOff jpOff k)
  | .alloc dst tag objs scalars k =>
    .alloc (dst + vOff) tag (objs.map (· + vOff)) (scalars.map fun (v, s) => (v + vOff, s))
      (shiftCode vOff jpOff k)
  | .reuse dst slot tag objs scalars k =>
    .reuse (dst + vOff) (slot + vOff) tag (objs.map (· + vOff))
      (scalars.map fun (v, s) => (v + vOff, s)) (shiftCode vOff jpOff k)
  | .rcInc src n k =>
    .rcInc (src + vOff) n (shiftCode vOff jpOff k)
  | .rcDec src n k =>
    .rcDec (src + vOff) n (shiftCode vOff jpOff k)
  | .call dst ty fn args k =>
    .call (dst + vOff) ty fn (args.map (· + vOff)) (shiftCode vOff jpOff k)
  | .cases scrut alts default? =>
    .cases (scrut + vOff) (shiftAltList vOff jpOff alts) (shiftOpt vOff jpOff default?)
  | .jp id params body k =>
    let params' := params.map fun p => { p with id := p.id + vOff }
    .jp (id + jpOff) params' (shiftCode vOff jpOff body) (shiftCode vOff jpOff k)
  | .jmp id args =>
    .jmp (id + jpOff) (args.map (· + vOff))
  | .guard cond fast refFallback =>
    .guard (cond.renameVars (· + vOff)) (shiftCode vOff jpOff fast) (shiftCode vOff jpOff refFallback)
  | .ret src =>
    .ret (src + vOff)
  | .unreachable =>
    .unreachable

end

/-- Check whether `c` is a straight-line single-return leaf body (no `cases`, `jp`, `jmp`, `guard`, `unreachable`),
    allowing direct continuation splicing without creating an auxiliary join point. -/
def spliceSingleRet? (dst : VarId) (ty : LNIRType) (cont : Code) : Code → Option Code
  | .ret r => some (.letOp dst ty .copy [r] cont)
  | .letLit d t l k => (spliceSingleRet? dst ty cont k).map (.letLit d t l)
  | .letOp d t op args k => (spliceSingleRet? dst ty cont k).map (.letOp d t op args)
  | .alloc d tag objs scs k => (spliceSingleRet? dst ty cont k).map (.alloc d tag objs scs)
  | .reuse d slot tag objs scs k => (spliceSingleRet? dst ty cont k).map (.reuse d slot tag objs scs)
  | .rcInc s n k => (spliceSingleRet? dst ty cont k).map (.rcInc s n)
  | .rcDec s n k => (spliceSingleRet? dst ty cont k).map (.rcDec s n)
  | .call d t fn args k => (spliceSingleRet? dst ty cont k).map (.call d t fn args)
  | .cases .. | .jp .. | .jmp .. | .guard .. | .unreachable => none

mutual

def retToJmpAlt (retJp : JoinPointId) : Alt Code → Alt Code
  | .ctorAlt tag ob sb body => .ctorAlt tag ob sb (replaceRetWithJmp retJp body)
  | .litAlt l body => .litAlt l (replaceRetWithJmp retJp body)

def retToJmpAltList (retJp : JoinPointId) : List (Alt Code) → List (Alt Code)
  | [] => []
  | a :: rest => retToJmpAlt retJp a :: retToJmpAltList retJp rest

def retToJmpOpt (retJp : JoinPointId) : Option Code → Option Code
  | none => none
  | some d => some (replaceRetWithJmp retJp d)

/-- Redirect every `.ret r` terminator in an inlined multi-branch callee body to `.jmp retJp [r]`. -/
def replaceRetWithJmp (retJp : JoinPointId) : Code → Code
  | .letLit d t l k => .letLit d t l (replaceRetWithJmp retJp k)
  | .letOp d t op args k => .letOp d t op args (replaceRetWithJmp retJp k)
  | .alloc d tag objs scs k => .alloc d tag objs scs (replaceRetWithJmp retJp k)
  | .reuse d slot tag objs scs k => .reuse d slot tag objs scs (replaceRetWithJmp retJp k)
  | .rcInc s n k => .rcInc s n (replaceRetWithJmp retJp k)
  | .rcDec s n k => .rcDec s n (replaceRetWithJmp retJp k)
  | .call d t fn args k => .call d t fn args (replaceRetWithJmp retJp k)
  | .cases sc alts def? =>
    .cases sc (retToJmpAltList retJp alts) (retToJmpOpt retJp def?)
  | .jp id ps body k =>
    .jp id ps (replaceRetWithJmp retJp body) (replaceRetWithJmp retJp k)
  | .jmp id args => .jmp id args
  | .guard c fast ref => .guard c (replaceRetWithJmp retJp fast) (replaceRetWithJmp retJp ref)
  | .ret r => .jmp retJp [r]
  | .unreachable => .unreachable

end

mutual

def inlineAltRound (recSub : List Decl → Nat → Nat → Code → Code × Nat × Nat)
    (decls : List Decl) (nv nj : Nat) : Alt Code → Alt Code × Nat × Nat
  | .ctorAlt tag ob sb body =>
    let (b', nv', nj') := inlineCodeRound recSub decls nv nj body
    (.ctorAlt tag ob sb b', nv', nj')
  | .litAlt l body =>
    let (b', nv', nj') := inlineCodeRound recSub decls nv nj body
    (.litAlt l b', nv', nj')

def inlineAltListRound (recSub : List Decl → Nat → Nat → Code → Code × Nat × Nat)
    (decls : List Decl) (nv nj : Nat) : List (Alt Code) → List (Alt Code) × Nat × Nat
  | [] => ([], nv, nj)
  | a :: rest =>
    let (a', nv1, nj1) := inlineAltRound recSub decls nv nj a
    let (rest', nv2, nj2) := inlineAltListRound recSub decls nv1 nj1 rest
    (a' :: rest', nv2, nj2)

def inlineOptRound (recSub : List Decl → Nat → Nat → Code → Code × Nat × Nat)
    (decls : List Decl) (nv nj : Nat) : Option Code → Option Code × Nat × Nat
  | none => (none, nv, nj)
  | some d =>
    let (d', nv', nj') := inlineCodeRound recSub decls nv nj d
    (some d', nv', nj')

def inlineCodeRound (recSub : List Decl → Nat → Nat → Code → Code × Nat × Nat)
    (decls : List Decl) (nv nj : Nat) : Code → Code × Nat × Nat
  | .letLit d t l k =>
    let (k', nv', nj') := inlineCodeRound recSub decls nv nj k
    (.letLit d t l k', nv', nj')
  | .letOp d t op args k =>
    let (k', nv', nj') := inlineCodeRound recSub decls nv nj k
    (.letOp d t op args k', nv', nj')
  | .alloc d tag objs scs k =>
    let (k', nv', nj') := inlineCodeRound recSub decls nv nj k
    (.alloc d tag objs scs k', nv', nj')
  | .reuse d slot tag objs scs k =>
    let (k', nv', nj') := inlineCodeRound recSub decls nv nj k
    (.reuse d slot tag objs scs k', nv', nj')
  | .rcInc s n k =>
    let (k', nv', nj') := inlineCodeRound recSub decls nv nj k
    (.rcInc s n k', nv', nj')
  | .rcDec s n k =>
    let (k', nv', nj') := inlineCodeRound recSub decls nv nj k
    (.rcDec s n k', nv', nj')
  | .call dst ty fn args k =>
    let (k', nv1, nj1) := inlineCodeRound recSub decls nv nj k
    match decls.find? (fun d => d.name == fn && !d.recursive && d.params.length == args.length && d.retTy == ty) with
    | none =>
      (.call dst ty fn args k', nv1, nj1)
    | some callee =>
      let vOff := nv1 + 1
      let jpOff := nj1 + 1
      let shiftedBody := shiftCode vOff jpOff callee.body
      let nv2 := vOff + callee.maxVar + 1
      let nj2 := jpOff + callee.body.maxJp + 1
      let argCopies := (callee.params.zip args).map fun (p, a) => (p.id + vOff, p.ty, a)
      let (inlinedBody, nv3, nj3) := recSub (decls.filter (·.name != fn)) nv2 nj2 shiftedBody
      match spliceSingleRet? dst ty k' inlinedBody with
      | some direct =>
        (bindCopies argCopies direct, nv3, nj3)
      | none =>
        let retJp := nj3 + 1
        let retParam : Param := { id := dst, name := "inl_ret", ty := ty }
        let redirected := bindCopies argCopies (replaceRetWithJmp retJp inlinedBody)
        (.jp retJp [retParam] k' redirected, nv3, retJp + 1)
  | .cases sc alts def? =>
    let (alts', nv1, nj1) := inlineAltListRound recSub decls nv nj alts
    let (def', nv2, nj2) := inlineOptRound recSub decls nv1 nj1 def?
    (.cases sc alts' def', nv2, nj2)
  | .jp id ps body k =>
    let (b', nv1, nj1) := inlineCodeRound recSub decls nv nj body
    let (k', nv2, nj2) := inlineCodeRound recSub decls nv1 nj1 k
    (.jp id ps b' k', nv2, nj2)
  | .jmp id args =>
    (.jmp id args, nv, nj)
  | .guard cond fast ref =>
    let (f', nv1, nj1) := inlineCodeRound recSub decls nv nj fast
    let (r', nv2, nj2) := inlineCodeRound recSub decls nv1 nj1 ref
    (.guard cond f' r', nv2, nj2)
  | .ret r => (.ret r, nv, nj)
  | .unreachable => (.unreachable, nv, nj)

end

/-- Inline eligible non-recursive callees in `decls` up to `depth` rounds by pure structural recursion on `Nat`. -/
def inlineCode : Nat → List Decl → Nat → Nat → Code → Code × Nat × Nat
  | 0, _, nv, nj, code => (code, nv, nj)
  | depth' + 1, decls, nv, nj, code => inlineCodeRound (inlineCode depth') decls nv nj code

def runDecl (allDecls : List Decl) (inlineDepth : Nat := 3) (d : Decl) : Decl :=
  let eligible := allDecls.filter (fun c => c.name != d.name && !c.recursive)
  let nv0 := d.maxVar + 1
  let nj0 := d.body.maxJp + 1
  let (inlined, _, _) := inlineCode inlineDepth eligible nv0 nj0 d.body
  let folded := foldCasesCode [] inlined
  { d with body := folded }

def runModule (m : Module) : Module :=
  { m with decls := m.decls.map (runDecl m.decls 3) }

end LeanNative.Transform.InlineCases
