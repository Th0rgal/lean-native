import LeanNative.IR.LCNFIngest

/-!
# Core syntactic ingest validator (`IngestValidate`)

The `LCNF (.impure) -> LNIR0` translation validator run by the compiler driver. It lives in Core so
`BuildExe` can call it without importing proofs. `LeanNative.Proofs.Ingest.IngestCert` proves
`IngestCert.validateDecl = IngestValidate.validateDecl` and the uniqueness theorem
`validateDecl_unique`.

* `encCode` prints an `LNIR0.Code` term as tokens (the same encoding as `Proofs.Ingest.IngestEnc`,
  whose injectivity is proved there).
* `normCode` is a second traversal of the impure LCNF input, written from the documented ingest
  table with its own variable-numbering context. It shares only the leaf tables
  `classifyImpureType?`, `matchScalarPrimOp?`, `returnTypeOfExpr?`, `mangleDeclName`, `ctorPaddingTys`,
  `ssetShim?` and the callee / runtime-shim symbol tables with `LCNFIngest`. It covers the production impure forms `LCNFIngest` lowers, including `unreach` and
  `reset` / `reuse` (the subset is listed in `IngestCert`).
  The closure-application bound is also shared: both traversals refuse a nonempty `LetValue.fvar`
  application with more than `LCNFIngest.maxApplyArity` arguments (`lean_apply_1` through
  `lean_apply_16`), so the validator and the lowering cannot drift apart on that limit
  (`Tests/IngestCliGateTests` check 9c).
* `ingestValidatedModule` runs `ingestLocalImpureModule` and removes every declaration that fails
  `validateDecl`, reporting it as an `ingest_validate_rejected` fallback.

Validation is `false` outside the supported subset (see `IngestCert`).

Local sources are `impureExt.getState`, with no name-prefix filter. In Lean 4.36 `impureExt` is a
non-persistent `EnvExtension`, so an imported environment adds nothing to it; under `--from-olean`
`BuildExe.withImportedOlean` fills it from the target module's own `monoExt` (or postponed) entries
only, so a dependency's declarations are never validated as local, whatever their names
(`Tests/IngestCliGateTests` check 10).

Enforcement scope: every ingesting arm of the `lean-native` executable (`Driver.Main.runMain`) runs
`ingestValidatedModule`. The library functions `LCNFIngest.ingestLocalImpureModule`,
`Census.censusCore` / `runCensus` / `planSourceFile` / `planRowProgram`,
`Optimize.runOptimizePipeline` and `BuildExe.classifyFromIngested` remain unvalidated; no CLI arm
calls them.
-/

namespace LeanNative.IR.IngestValidate

open Lean Lean.Compiler.LCNF
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest

/-- Tokens: a nested sum of decidable leaf types. -/
abbrev Tok := Nat ⊕ String ⊕ LNIRType ⊕ Lit ⊕ PrimOp ⊕ GuardCond ⊕ List LNIR0.Param ⊕ List Nat ⊕ List (Nat × ScalarTy)

/-- Sum equality by cases; instance search does not find one for the nine-fold `Tok`. -/
local instance decEqSum {α β : Type} [DecidableEq α] [DecidableEq β] : DecidableEq (α ⊕ β)
  | .inl a, .inl b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (Sum.inl.inj e))
  | .inr a, .inr b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (Sum.inr.inj e))
  | .inl _, .inr _ => isFalse (fun e => by cases e)
  | .inr _, .inl _ => isFalse (fun e => by cases e)

instance : DecidableEq Tok := inferInstance

def tN (n : Nat) : Tok := .inl n
def tS (s : String) : Tok := .inr (.inl s)
def tT (t : LNIRType) : Tok := .inr (.inr (.inl t))
def tL (l : Lit) : Tok := .inr (.inr (.inr (.inl l)))
def tO (o : PrimOp) : Tok := .inr (.inr (.inr (.inr (.inl o))))
def tG (g : GuardCond) : Tok := .inr (.inr (.inr (.inr (.inr (.inl g)))))
def tP (ps : List LNIR0.Param) : Tok := .inr (.inr (.inr (.inr (.inr (.inr (.inl ps))))))
def tV (xs : List Nat) : Tok := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl xs)))))))
def tW (xs : List (Nat × ScalarTy)) : Tok := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr xs)))))))

mutual
def encCode : LNIR0.Code → List Tok
  | .letLit d ty l k => tN 0 :: tN d :: tT ty :: tL l :: encCode k
  | .letOp d ty op args k => tN 1 :: tN d :: tT ty :: tO op :: tV args :: encCode k
  | .alloc d tag objs scs k => tN 2 :: tN d :: tN tag :: tV objs :: tW scs :: encCode k
  | .reuse d slot tag objs scs k => tN 3 :: tN d :: tN slot :: tN tag :: tV objs :: tW scs :: encCode k
  | .rcInc s n k => tN 4 :: tN s :: tN n :: encCode k
  | .rcDec s n k => tN 5 :: tN s :: tN n :: encCode k
  | .call d ty f args k => tN 6 :: tN d :: tT ty :: tS f :: tV args :: encCode k
  | .cases s alts d => tN 7 :: tN s :: encAlts alts ++ encOpt d
  | .jp id ps b k => tN 8 :: tN id :: tP ps :: encCode b ++ encCode k
  | .jmp id args => [tN 9, tN id, tV args]
  | .guard g f r => tN 10 :: tG g :: encCode f ++ encCode r
  | .ret x => [tN 11, tN x]
  | .unreachable => [tN 12]

def encAlts : List (LNIR0.Alt LNIR0.Code) → List Tok
  | [] => [tN 0]
  | .ctorAlt t ob sb b :: r => tN 1 :: tN t :: tV ob :: tW sb :: encCode b ++ encAlts r
  | .litAlt l b :: r => tN 2 :: tL l :: encCode b ++ encAlts r

def encOpt : Option LNIR0.Code → List Tok
  | none => [tN 0]
  | some c => tN 1 :: encCode c
end

/-- The normalizer's own context: bound variables (most recent first) and the next fresh id. -/
abbrev NCtx := List (FVarId × Nat × LNIRType) × Nat

def nLook (c : NCtx) (fv : FVarId) : Option (Nat × LNIRType) :=
  (c.1.find? (·.1 == fv)).map (·.2)

def nBind (c : NCtx) (fv : FVarId) (ty : LNIRType) : Nat × NCtx := (c.2, ((fv, c.2, ty) :: c.1, c.2 + 1))

/-- Arguments as `resolveArgs` binds them: an erased argument is a fresh temporary bound to `.imm 0`
    by a `letLit` in front of the use. Returns `(prefix tokens, ids, context)`. -/
def nArgs (c : NCtx) : List (Arg .impure) → Option (List Tok × List Nat × NCtx)
  | [] => some ([], [], c)
  | .fvar fv :: r => do let (x, _) ← nLook c fv; let (pre, xs, c') ← nArgs c r; some (pre, x :: xs, c')
  | .erased :: r => do
    let (pre, xs, c') ← nArgs (c.1, c.2 + 1) r
    some (tN 0 :: tN c.2 :: tT .obj :: tL (.imm 0) :: pre, c.2 :: xs, c')

/-- Runtime-shim arguments as `resolveNonErasedFvars` binds them: erased and `.unit` arguments dropped. -/
def nShimArgs (c : NCtx) : List (Arg .impure) → Option (List Nat)
  | [] => some []
  | .erased :: r => nShimArgs c r
  | .fvar fv :: r => do
    let (x, t) ← nLook c fv; let xs ← nShimArgs c r; some (if t == .unit then xs else x :: xs)

def nLit : LitValue → Option (LNIRType × Lit)
  | .uint8 v => some (.scalar .i8, .word .i8 (BitVec.ofNat 64 v.toNat))
  | .uint16 v => some (.scalar .i16, .word .i16 (BitVec.ofNat 64 v.toNat))
  | .uint32 v => some (.scalar .i32, .word .i32 (BitVec.ofNat 64 v.toNat))
  | .uint64 v => some (.scalar .i64, .word .i64 v.toBitVec)
  | .usize v => some (.scalar .usize, .word .usize v.toBitVec)
  | _ => none

/-- Parameters as `bindParams` binds them: `.unit` (world) parameters are dropped from the list and
    re-bound to `.unit` by `letLit`s in front of the body, in order. -/
def nParams (c : NCtx) (ps : List (Param .impure)) : Option (List LNIR0.Param × List Tok × NCtx) :=
  ps.foldlM (init := (([] : List LNIR0.Param), ([] : List Tok), c)) fun (acc, pre, c) p => do
    let ty ← (classifyImpureType? p.type).toOption
    let (x, c') := nBind c p.fvarId ty
    if ty == .unit then some (acc, pre ++ [tN 0, tN x, tT .unit, tL .unit], c')
    else some (acc ++ [{ id := x, name := p.binderName.toString, ty := ty, borrow := p.borrow }], pre, c')

/-- Constructor fields as `ctorFields` binds them: `nArgs`, the scalar slots (each must be a bound
    scalar), then zero-valued padding temporaries for the slots `ctorPaddingTys` still reserves.
    Returns `(prefix tokens, object ids, scalar slots, context)`. -/
def nCtorFields (c : NCtx) (info : CtorInfo) (args : List (Arg .impure)) :
    Option (List Tok × List Nat × List (Nat × ScalarTy) × NCtx) := do
  let (pre0, xs, c0) ← nArgs c args
  let objs := xs.take info.size
  let scs ← (xs.drop info.size).mapM fun x =>
    match c0.1.find? (·.2.1 == x) with
    | some (_, _, .scalar st) => some (x, st)
    | _ => none
  let haveB := scs.foldl (fun a (_, st) => a + st.byteSize) 0
  let pad := (ctorPaddingTys info haveB).zipIdx.map fun (st, i) => (c0.2 + i, st)
  let pre := pad.flatMap fun (v, st) => [tN 0, tN v, tT (.scalar st), tL (.word st 0#64)]
  some (pre0 ++ pre, objs, scs ++ pad, (c0.1, c0.2 + pad.length))

/-- Expected token stream of the `LNIR0` body (fuel-bounded; `none` outside the subset). `R` maps
    each in-scope `reset` binder to the id of the object it resets (the reuse slot), as `IngestCtx.resetMap`
    does; `J` maps join points. -/
def normCode (pkgPfx : String) (callees : List (Lean.Name × CalleeInfo)) :
    Nat → List (FVarId × Nat) → List (FVarId × Nat) × Nat → NCtx → Code .impure → Option (List Tok × Nat × Nat)
  | 0, _, _, _, _ => none
  | n + 1, R, J, c, code =>
    match code with
    | .return fv => do let (x, _) ← nLook c fv; some ([tN 11, tN x], c.2, J.2)
    | .unreach _ => some ([tN 12], c.2, J.2)
    | .inc fv k _ _ r => do
      let (x, _) ← nLook c fv; let (t, nx, nj) ← normCode pkgPfx callees n R J c r; some (tN 4 :: tN x :: tN k :: t, nx, nj)
    | .dec fv k _ _ _ r => do
      let (x, _) ← nLook c fv; let (t, nx, nj) ← normCode pkgPfx callees n R J c r; some (tN 5 :: tN x :: tN k :: t, nx, nj)
    | .del .. => none -- Shallow deletion has no LNIR0 encoding.
    | .let ld r => do
      let dstTy ← (classifyImpureType? ld.type).toOption
      let simpleAt (c0 : NCtx) (pre : List Tok) (ty : LNIRType) (hd : Nat → List Tok) :
          Option (List Tok × Nat × Nat) := do
        let (d, c1) := nBind c0 ld.fvarId ty
        let (t, nx, nj) ← normCode pkgPfx callees n R J c1 r
        some (pre ++ hd d ++ t, nx, nj)
      let simple := simpleAt c []
      match ld.value with
      | .lit lv =>
        match lv with
        | .nat k => if k < 2 ^ 31 then simple .obj (fun d => [tN 0, tN d, tT .obj, tL (.imm k)]) else none
        | _ => do let (ty, l) ← nLit lv; simple ty (fun d => [tN 0, tN d, tT ty, tL l])
      | .erased => simple .obj (fun d => [tN 0, tN d, tT .obj, tL (.imm 0)])
      | .oproj idx src _ => do
        let (x, _) ← nLook c src
        simple .obj (fun d => [tN 1, tN d, tT .obj, tO (.projObj idx), tV [x]])
      | .uproj idx src _ => do
        let (x, _) ← nLook c src
        simple (.scalar .usize) (fun d => [tN 1, tN d, tT (.scalar .usize), tO (.projScalar (idx * 8) .usize), tV [x]])
      | .sproj k off src _ => do
        let (x, _) ← nLook c src
        let .scalar st := dstTy | none
        simple (.scalar st) (fun d => [tN 1, tN d, tT (.scalar st), tO (.projScalar (k * 8 + off) st), tV [x]])
      | .isShared src _ => do
        let (x, _) ← nLook c src
        simple (.scalar .i8) (fun d => [tN 1, tN d, tT (.scalar .i8), tO .isShared, tV [x]])
      | .unbox src _ => do
        let (x, _) ← nLook c src
        let .scalar st := dstTy | none
        if st.bits ≤ 32 then simple (.scalar st) (fun d => [tN 1, tN d, tT (.scalar st), tO (.unbox st), tV [x]])
        else simple (.scalar st) (fun d => [tN 1, tN d, tT (.scalar st), tO (.projScalar 0 st), tV [x]])
      | .box bx src _ => do
        let (x, xt) ← nLook c src
        let st ← match xt with
          | .scalar st => some st
          | _ => match classifyImpureType? bx with
            | .ok (.scalar st) => some st
            | _ => none
        if st.bits ≤ 32 then simple .obj (fun d => [tN 1, tN d, tT .obj, tO (.box st), tV [x]])
        else simple .obj (fun d => [tN 2, tN d, tN 0, tV [], tW [(x, st)]])
      | .ctor info args _ =>
        if info.name == ``Bool.false then simple (.scalar .i8) (fun d => [tN 0, tN d, tT (.scalar .i8), tL (.word .i8 0#64)])
        else if info.name == ``Bool.true then simple (.scalar .i8) (fun d => [tN 0, tN d, tT (.scalar .i8), tL (.word .i8 1#64)])
        else if info.size == 0 && info.usize == 0 && info.ssize == 0 then
          simple .obj (fun d => [tN 0, tN d, tT .obj, tL (.imm info.cidx)])
        else do
          let (pre, objs, scs, c0) ← nCtorFields c info args.toList
          let (d, c1) := nBind c0 ld.fvarId .obj
          let (t, nx, nj) ← normCode pkgPfx callees n R J c1 r
          some (pre ++ tN 2 :: tN d :: tN info.cidx :: tV objs :: tW scs :: t, nx, nj)
      | .reset _ src _ => do
        let (x, _) ← nLook c src
        let (d, c1) := nBind c ld.fvarId .obj
        let (t, nx, nj) ← normCode pkgPfx callees n ((ld.fvarId, x) :: R) J c1 r
        some (tN 1 :: tN d :: tT .obj :: tO .copy :: tV [x] :: t, nx, nj)
      | .reuse slot info _ args _ => do
        let slotId ← match R.find? (·.1 == slot) with
          | some (_, x) => some x
          | none => (nLook c slot).map (·.1)
        let (pre, objs, scs, c0) ← nCtorFields c info args.toList
        let (d, c1) := nBind c0 ld.fvarId .obj
        let (t, nx, nj) ← normCode pkgPfx callees n R J c1 r
        some (pre ++ tN 3 :: tN d :: tN slotId :: tN info.cidx :: tV objs :: tW scs :: t, nx, nj)
      | .pap fn args _ => do
        let info ← (callees.find? (·.1 == fn)).map (·.2)
        if info.isExtern then none else
        let (pre, xs, c0) ← nArgs c args.toList
        let b := c0.2
        let (d, c1) := nBind (c0.1, b + 3) ld.fvarId .obj
        let sets := xs.zipIdx.flatMap fun (a, i) =>
          [tN 0, tN (b + 4 + 2 * i), tT (.scalar .i32), tL (.word .i32 (BitVec.ofNat 64 i)),
           tN 6, tN (b + 5 + 2 * i), tT .unit, tS "lean_native_rt_closure_set", tV [d, b + 4 + 2 * i, a]]
        let (t, nx, nj) ← normCode pkgPfx callees n R J (c1.1, c1.2 + 2 * xs.length) r
        some (pre ++ [tN 1, tN b, tT .obj, tO (.fnAddr info.sym), tV [],
          tN 0, tN (b + 1), tT (.scalar .i32), tL (.word .i32 (BitVec.ofNat 64 info.arity)),
          tN 0, tN (b + 2), tT (.scalar .i32), tL (.word .i32 (BitVec.ofNat 64 xs.length)),
          tN 6, tN d, tT .obj, tS "lean_native_rt_alloc_closure", tV [b, b + 1, b + 2]] ++ sets ++ t, nx, nj)
      | .fvar f args => do
        let (fx, _) ← nLook c f
        if args.isEmpty then simple dstTy (fun d => [tN 1, tN d, tT dstTy, tO .copy, tV [fx]])
        else if dstTy != .obj || args.size > maxApplyArity then none
        else do
          let (pre, xs, c0) ← nArgs c args.toList
          simpleAt c0 pre .obj (fun d => [tN 6, tN d, tT .obj, tS s!"lean_native_rt_apply_{xs.length}", tV (fx :: xs)])
      | .fap fn args _ =>
        match matchScalarPrimOp? fn with
        | some (op, opTy) => do
          let (pre, xs, c0) ← nArgs c args.toList
          if opTy == .scalar .i1 then
            let cmp := c0.2
            let (d, c1) := nBind (c0.1, c0.2 + 1) ld.fvarId (.scalar .i8)
            let (t, nx, nj) ← normCode pkgPfx callees n R J c1 r
            some (pre ++ tN 1 :: tN cmp :: tT (.scalar .i1) :: tO op :: tV xs ::
              tN 1 :: tN d :: tT (.scalar .i8) :: tO (.zext .i1 .i8) :: tV [cmp] :: t, nx, nj)
          else simpleAt c0 pre opTy (fun d => [tN 1, tN d, tT opTy, tO op, tV xs])
        | none =>
          match (callees.find? (·.1 == fn)).map (·.2) with
          | some info =>
            if info.arity == 0 && !info.isExtern then
              simple dstTy (fun d => [tN 6, tN d, tT dstTy, tS (constReadSym info.sym), tV []])
            else do
              let (pre, xs, c0) ← nArgs c args.toList
              let sym := if info.isExtern && !info.directExtern then externShimSym info.sym else info.sym
              simpleAt c0 pre dstTy (fun d => [tN 6, tN d, tT dstTy, tS sym, tV (keepArgs info.keep xs)])
          | none => do
            let (pre, xs, c0) ← nArgs c args.toList
            let shimXs ← nShimArgs c args.toList
            let live := xs.filter fun x => !(c.1.any fun (_, y, t) => y == x && t == .unit)
            match matchRuntimeShimFap? fn shimXs.length with
            | some (sh, rt) => simple rt (fun d => [tN 6, tN d, tT rt, tS sh, tV shimXs])
            | none => simpleAt c0 pre dstTy (fun d => [tN 6, tN d, tT dstTy, tS (mangleDeclName pkgPfx fn), tV live])
      | _ => none
    | .oset xf i y r => do
      let (x, _) ← nLook c xf
      let (pre, ys, c0) ← nArgs c [y]
      let (t, nx, nj) ← normCode pkgPfx callees n R J (c0.1, c0.2 + 2) r
      some (pre ++ tN 0 :: tN c0.2 :: tT (.scalar .i32) :: tL (.word .i32 (BitVec.ofNat 64 i)) ::
        tN 6 :: tN (c0.2 + 1) :: tT .unit :: tS "lean_native_rt_ctor_set" :: tV (x :: c0.2 :: ys) :: t, nx, nj)
    | .uset xf i yf r => do
      let (x, _) ← nLook c xf
      let (y, _) ← nLook c yf
      let (t, nx, nj) ← normCode pkgPfx callees n R J (c.1, c.2 + 2) r
      some (tN 0 :: tN c.2 :: tT (.scalar .i32) :: tL (.word .i32 (BitVec.ofNat 64 i)) ::
        tN 6 :: tN (c.2 + 1) :: tT .unit :: tS "lean_native_rt_ctor_set_usize" :: tV [x, c.2, y] :: t, nx, nj)
    | .sset xf i off yf ty r => do
      let (x, _) ← nLook c xf
      let (y, _) ← nLook c yf
      let (sh, _) ← (ssetShim? ty).toOption
      let (t, nx, nj) ← normCode pkgPfx callees n R J (c.1, c.2 + 2) r
      some (tN 0 :: tN c.2 :: tT (.scalar .i32) :: tL (.word .i32 (BitVec.ofNat 64 (8 * i + off))) ::
        tN 6 :: tN (c.2 + 1) :: tT .unit :: tS sh :: tV [x, c.2, y] :: t, nx, nj)
    | .setTag xf cidx r => do
      let (x, _) ← nLook c xf
      let (t, nx, nj) ← normCode pkgPfx callees n R J (c.1, c.2 + 2) r
      some (tN 0 :: tN c.2 :: tT (.scalar .i8) :: tL (.word .i8 (BitVec.ofNat 64 cidx)) ::
        tN 6 :: tN (c.2 + 1) :: tT .unit :: tS "lean_native_rt_ctor_set_tag" :: tV [x, c.2] :: t, nx, nj)
    | .cases (.mk _ _ fv alts) => do
      let (s, sTy) ← nLook c fv
      -- alternatives in order; the last `default` wins; each branch restarts from `c`/`J` with the running counters
      let (acc, dt, nx, nj) ← alts.toList.foldlM
        (init := (([] : List Tok), (none : Option (List Tok)), c.2, J.2))
        fun (acc, dt, nx, nj) alt =>
          match alt with
          | .ctorAlt info b => do
            let (t, nx', nj') ← normCode pkgPfx callees n R (J.1, nj) (c.1, nx) b
            let head := match sTy with
              | .scalar st => [tN 2, tL (.word st (BitVec.ofNat 64 info.cidx))]
              | _ => [tN 1, tN info.cidx, tV [], tW []]
            some (acc ++ head ++ t, dt, nx', nj')
          | .default b => do
            let (t, nx', nj') ← normCode pkgPfx callees n R (J.1, nj) (c.1, nx) b
            some (acc, some t, nx', nj')
          | _ => none
      let ot := match dt with | none => [tN 0] | some t => tN 1 :: t
      some (tN 7 :: tN s :: acc ++ tN 0 :: ot, nx, nj)
    | .jp (.mk jfv _ params _ jb) k => do
      let jid := J.2
      let J1 := ((jfv, jid) :: J.1, J.2 + 1)
      let (ps, pre, cb) ← nParams c params.toList
      let (tb, nxb, njb) ← normCode pkgPfx callees n R J1 cb jb
      let (tk, nxk, njk) ← normCode pkgPfx callees n R (J1.1, njb) (c.1, nxb) k
      some (tN 8 :: tN jid :: tP ps :: pre ++ tb ++ tk, nxk, njk)
    | .jmp jfv args => do
      let jid ← (J.1.find? (·.1 == jfv)).map (·.2)
      let (pre, xs, c0) ← nArgs c args.toList
      let live := xs.filter fun x => !(c.1.any fun (_, y, t) => y == x && t == .unit)
      some (pre ++ [tN 9, tN jid, tV live], c0.2, J.2)
    | _ => none

/-- Expected `(params, retTy, body tokens)` of the ingested declaration. -/
def normDecl (src : Decl .impure) (pkgPfx : String) (fuel : Nat) (callees : List (Lean.Name × CalleeInfo)) :
    Option (List LNIR0.Param × LNIRType × List Tok) := do
  if !src.safe then none
  let .code code := src.value | none
  let (ps, pre, c) ← nParams (([] : List (FVarId × Nat × LNIRType)), 0) src.params.toList
  let retTy ← (returnTypeOfExpr? (src.params.size + 4) src.type).toOption
  let (t, _, _) ← normCode pkgPfx callees fuel [] ([], 0) c code
  some (ps, retTy, pre ++ t)

/-- Everything but the symbol name: parameters, return type, `recursive` flag and body. -/
def validateBody (src : Decl .impure) (d : LNIR0.Decl) (pkgPfx : String := "") (fuel : Nat := 16384)
    (callees : List (Lean.Name × CalleeInfo) := []) : Bool :=
  match normDecl src pkgPfx fuel callees with
  | some (ps, rt, t) =>
    decide (d.params = ps) && decide (d.retTy = rt) && decide (d.recursive = src.recursive) &&
      decide (encCode d.body = t)
  | none => false

/-- **The validator**: the ingested declaration `d` is exactly what the normalizer derives from `src`
    (the symbol name is `mangleDeclName`, a shared table). -/
def validateDecl (src : Decl .impure) (d : LNIR0.Decl) (pkgPfx : String := "") (fuel : Nat := 16384)
    (callees : List (Lean.Name × CalleeInfo) := []) : Bool :=
  decide (d.name = mangleDeclName pkgPfx src.name) && validateBody src d pkgPfx fuel callees

/-- The local impure declarations and their callee table, collected as `ingestLocalImpureModule` does. -/
def localImpureSources (pkgPfx : String := "") :
    CoreM (List (Decl .impure) × List (Lean.Name × CalleeInfo)) := do
  let impureDecls := (impureExt.getState (← getEnv)).toList.map Prod.snd
  let localNames := impureDecls.map (·.name)
  let mut calleeNames : List Lean.Name := []
  for d in impureDecls do
    if let .code code := d.value then
      for n in collectCalleeNames 16384 code do
        if !calleeNames.contains n && (matchScalarPrimOp? n).isNone then
          calleeNames := calleeNames ++ [n]
  let mut callees : List (Lean.Name × CalleeInfo) := []
  for n in calleeNames do
    if let some info ← calleeInfo? pkgPfx localNames n then
      callees := callees ++ [(n, info)]
  return (impureDecls, callees)

/-- `ingestLocalImpureModule`, then `validateDecl` on every ingested declaration. A declaration that
    no local LCNF source validates leaves the module and becomes an `ingest_validate_rejected`
    fallback. `mutate` corrupts the ingest output before validation (negative tests only).
    Returns `(module, fallbacks, rejected symbols)`. -/
def ingestValidatedModule (moduleName : String := "LeanNative.Ingested") (pkgPfx : String := "")
    (mutate : LNIR0.Module → LNIR0.Module := id) :
    CoreM (LNIR0.Module × List (String × String) × List String) := do
  let (raw, fbs) ← ingestLocalImpureModule moduleName pkgPfx
  let m := mutate raw
  let (srcs, callees) ← localImpureSources pkgPfx
  let (kept, rejected) := m.decls.partition fun d =>
    srcs.any fun s => validateDecl s d pkgPfx 16384 callees
  let rej := rejected.map (·.name)
  return ({ m with decls := kept }, fbs ++ rej.map (·, "ingest_validate_rejected"), rej)

end LeanNative.IR.IngestValidate
