import LeanNative.IR.LCNFIngest
import LeanNative.Proofs.Ingest.IngestEnc

/-!
# Per-run translation validation of `LCNF (.impure) → LNIR0` ingest (`IngestCert`)

There is no LCNF semantics in the repository, so this is a **syntactic** certificate.

* `normCode` is a second traversal of the impure LCNF input, written from the documented ingest
  table with its own variable-numbering context. It prints the expected `LNIR0` term as tokens.
  It shares only the leaf tables `classifyImpureType?`, `matchScalarPrimOp?`,
  `returnTypeOfExpr?` and `mangleDeclName` with `LCNFIngest`.
* `validateDecl src d` compares `normDecl src` with the declaration `d` produced by ingest. The
  body is compared through the injective encoding `encCode` (`IngestEnc`).
* `validateDecl_unique`: at most one `LNIR0.Decl` validates against a given source. So `true`
  certifies that the ingest output is *exactly* the term the independent normalizer derives.

Not certified: the meaning of LCNF, whether the shared leaf tables or the normalizer itself
describe Lean's/`EmitC`'s behaviour, and anything outside the supported subset (`return`; `let` of a
uint literal or of a scalar primitive `fap`; `inc`/`dec`/`del`; `cases`). Validation is `false` outside the subset.
-/

namespace LeanNative.Proofs.Ingest

open Lean Lean.Compiler.LCNF
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest

/-- The normalizer's own context: bound variables (most recent first) and the next fresh id. -/
abbrev NCtx := List (FVarId × Nat × LNIRType) × Nat

def nLook (c : NCtx) (fv : FVarId) : Option (Nat × LNIRType) :=
  (c.1.find? (·.1 == fv)).map (·.2)

def nBind (c : NCtx) (fv : FVarId) (ty : LNIRType) : Nat × NCtx := (c.2, ((fv, c.2, ty) :: c.1, c.2 + 1))

def nArgs (c : NCtx) : List (Arg .impure) → Option (List Nat)
  | [] => some []
  | .fvar fv :: r => do let (x, _) ← nLook c fv; let xs ← nArgs c r; some (x :: xs)
  | _ :: _ => none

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

/-- Expected token stream of the `LNIR0` body (fuel-bounded; `none` outside the subset). -/
def normCode (pkgPfx : String) (callees : List (Lean.Name × CalleeInfo)) :
    Nat → List (FVarId × Nat) × Nat → NCtx → Code .impure → Option (List Tok × Nat × Nat)
  | 0, _, _, _ => none
  | n + 1, J, c, code =>
    match code with
    | .return fv => do let (x, _) ← nLook c fv; some ([tN 11, tN x], c.2, J.2)
    | .inc fv k _ _ r => do
      let (x, _) ← nLook c fv; let (t, nx, nj) ← normCode pkgPfx callees n J c r; some (tN 4 :: tN x :: tN k :: t, nx, nj)
    | .dec fv k _ _ _ r => do
      let (x, _) ← nLook c fv; let (t, nx, nj) ← normCode pkgPfx callees n J c r; some (tN 5 :: tN x :: tN k :: t, nx, nj)
    | .del fv r => do
      let (x, _) ← nLook c fv; let (t, nx, nj) ← normCode pkgPfx callees n J c r; some (tN 5 :: tN x :: tN 1 :: t, nx, nj)
    | .let ld r => do
      let dstTy ← (classifyImpureType? ld.type).toOption
      let simple (ty : LNIRType) (hd : Nat → List Tok) : Option (List Tok × Nat × Nat) := do
        let (d, c1) := nBind c ld.fvarId ty
        let (t, nx, nj) ← normCode pkgPfx callees n J c1 r
        some (hd d ++ t, nx, nj)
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
          let xs ← nArgs c args.toList
          let objs := xs.take info.size
          let scs ← (xs.drop info.size).mapM fun x =>
            match c.1.find? (·.2.1 == x) with
            | some (_, _, .scalar st) => some (x, st)
            | _ => none
          let haveB := scs.foldl (fun a (_, st) => a + st.byteSize) 0
          let pad := (ctorPaddingTys info haveB).zipIdx.map fun (st, i) => (c.2 + i, st)
          let pre := pad.flatMap fun (v, st) => [tN 0, tN v, tT (.scalar st), tL (.word st 0#64)]
          let (d, c1) := nBind (c.1, c.2 + pad.length) ld.fvarId .obj
          let (t, nx, nj) ← normCode pkgPfx callees n J c1 r
          some (pre ++ tN 2 :: tN d :: tN info.cidx :: tV objs :: tW (scs ++ pad) :: t, nx, nj)
      | .fvar f args => do
        let (fx, _) ← nLook c f
        if args.isEmpty then simple dstTy (fun d => [tN 1, tN d, tT dstTy, tO .copy, tV [fx]])
        else if dstTy != .obj || args.size > 16 then none
        else do
          let xs ← nArgs c args.toList
          simple .obj (fun d => [tN 6, tN d, tT .obj, tS s!"lean_native_rt_apply_{xs.length}", tV (fx :: xs)])
      | .fap fn args _ =>
        match matchScalarPrimOp? fn with
        | some (op, opTy) => do
          let xs ← nArgs c args.toList
          if opTy == .scalar .i1 then
            let cmp := c.2
            let (d, c1) := nBind (c.1, c.2 + 1) ld.fvarId (.scalar .i8)
            let (t, nx, nj) ← normCode pkgPfx callees n J c1 r
            some (tN 1 :: tN cmp :: tT (.scalar .i1) :: tO op :: tV xs ::
              tN 1 :: tN d :: tT (.scalar .i8) :: tO (.zext .i1 .i8) :: tV [cmp] :: t, nx, nj)
          else simple opTy (fun d => [tN 1, tN d, tT opTy, tO op, tV xs])
        | none =>
          match (callees.find? (·.1 == fn)).map (·.2) with
          | some info =>
            if info.arity == 0 && !info.isExtern then
              simple dstTy (fun d => [tN 6, tN d, tT dstTy, tS (constReadSym info.sym), tV []])
            else do
              let xs ← nArgs c args.toList
              let sym := if info.isExtern && !info.directExtern then externShimSym info.sym else info.sym
              simple dstTy (fun d => [tN 6, tN d, tT dstTy, tS sym, tV (keepArgs info.keep xs)])
          | none => do
            let xs ← nArgs c args.toList
            let live := xs.filter fun x => !(c.1.any fun (_, y, t) => y == x && t == .unit)
            match matchRuntimeShimFap? fn live.length with
            | some (sh, rt) => simple rt (fun d => [tN 6, tN d, tT rt, tS sh, tV live])
            | none => simple dstTy (fun d => [tN 6, tN d, tT dstTy, tS (mangleDeclName pkgPfx fn), tV live])
      | _ => none
    | .oset xf i y r => do
      let (x, _) ← nLook c xf
      let ys ← nArgs c [y]
      let (t, nx, nj) ← normCode pkgPfx callees n J (c.1, c.2 + 2) r
      some (tN 0 :: tN c.2 :: tT (.scalar .i32) :: tL (.word .i32 (BitVec.ofNat 64 i)) ::
        tN 6 :: tN (c.2 + 1) :: tT .unit :: tS "lean_native_rt_ctor_set" :: tV (x :: c.2 :: ys) :: t, nx, nj)
    | .uset xf i yf r => do
      let (x, _) ← nLook c xf
      let (y, _) ← nLook c yf
      let (t, nx, nj) ← normCode pkgPfx callees n J (c.1, c.2 + 2) r
      some (tN 0 :: tN c.2 :: tT (.scalar .i32) :: tL (.word .i32 (BitVec.ofNat 64 i)) ::
        tN 6 :: tN (c.2 + 1) :: tT .unit :: tS "lean_native_rt_ctor_set_usize" :: tV [x, c.2, y] :: t, nx, nj)
    | .sset xf i off yf ty r => do
      let (x, _) ← nLook c xf
      let (y, _) ← nLook c yf
      let (sh, _) ← (ssetShim? ty).toOption
      let (t, nx, nj) ← normCode pkgPfx callees n J (c.1, c.2 + 2) r
      some (tN 0 :: tN c.2 :: tT (.scalar .i32) :: tL (.word .i32 (BitVec.ofNat 64 (8 * i + off))) ::
        tN 6 :: tN (c.2 + 1) :: tT .unit :: tS sh :: tV [x, c.2, y] :: t, nx, nj)
    | .setTag xf cidx r => do
      let (x, _) ← nLook c xf
      let (t, nx, nj) ← normCode pkgPfx callees n J (c.1, c.2 + 2) r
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
            let (t, nx', nj') ← normCode pkgPfx callees n (J.1, nj) (c.1, nx) b
            let head := match sTy with
              | .scalar st => [tN 2, tL (.word st (BitVec.ofNat 64 info.cidx))]
              | _ => [tN 1, tN info.cidx, tV [], tW []]
            some (acc ++ head ++ t, dt, nx', nj')
          | .default b => do
            let (t, nx', nj') ← normCode pkgPfx callees n (J.1, nj) (c.1, nx) b
            some (acc, some t, nx', nj')
          | _ => none
      let ot := match dt with | none => [tN 0] | some t => tN 1 :: t
      some (tN 7 :: tN s :: acc ++ tN 0 :: ot, nx, nj)
    | .jp (.mk jfv _ params _ jb) k => do
      let jid := J.2
      let J1 := ((jfv, jid) :: J.1, J.2 + 1)
      let (ps, pre, cb) ← nParams c params.toList
      let (tb, nxb, njb) ← normCode pkgPfx callees n J1 cb jb
      let (tk, nxk, njk) ← normCode pkgPfx callees n (J1.1, njb) (c.1, nxb) k
      some (tN 8 :: tN jid :: tP ps :: pre ++ tb ++ tk, nxk, njk)
    | .jmp jfv args => do
      let jid ← (J.1.find? (·.1 == jfv)).map (·.2)
      let xs ← nArgs c args.toList
      let live := xs.filter fun x => !(c.1.any fun (_, y, t) => y == x && t == .unit)
      some ([tN 9, tN jid, tV live], c.2, J.2)
    | _ => none

/-- Expected `(params, retTy, body tokens)` of the ingested declaration. -/
def normDecl (src : Decl .impure) (pkgPfx : String) (fuel : Nat) (callees : List (Lean.Name × CalleeInfo)) :
    Option (List LNIR0.Param × LNIRType × List Tok) := do
  if !src.safe then none
  let .code code := src.value | none
  let (ps, pre, c) ← nParams (([] : List (FVarId × Nat × LNIRType)), 0) src.params.toList
  let retTy ← (returnTypeOfExpr? (src.params.size + 4) src.type).toOption
  let (t, _, _) ← normCode pkgPfx callees fuel ([], 0) c code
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

/-- **Soundness (uniqueness).** At most one `LNIR0.Decl` validates against a given LCNF source. -/
theorem validateDecl_unique {src : Decl .impure} {pkgPfx : String} {fuel : Nat} {callees} {d₁ d₂ : LNIR0.Decl}
    (h₁ : validateDecl src d₁ pkgPfx fuel callees = true) (h₂ : validateDecl src d₂ pkgPfx fuel callees = true) :
    d₁ = d₂ := by
  unfold validateDecl validateBody at h₁ h₂
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
  obtain ⟨n1, h₁⟩ := h₁
  obtain ⟨n2, h₂⟩ := h₂
  cases hn : normDecl src pkgPfx fuel callees with
  | none => rw [hn] at h₁; cases h₁
  | some v =>
    obtain ⟨ps, rt, t⟩ := v
    rw [hn] at h₁ h₂
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
    obtain ⟨⟨⟨b1, c1⟩, e1⟩, f1⟩ := h₁
    obtain ⟨⟨⟨b2, c2⟩, e2⟩, f2⟩ := h₂
    have hb := encCode_injective (f1.trans f2.symm)
    cases d₁; cases d₂
    simp_all

/-- **What a `true` certifies about a run of the production ingest.** If `lowerImpureDecl` returns
    `d` and validation succeeds, then `d` is the unique declaration the normalizer determines. Any
    declaration that validates (in particular, any other correct ingest) is equal to `d`. -/
theorem ingest_validated_unique {src : Decl .impure} {pkgPfx : String} {callees} {d : LNIR0.Decl}
    (_hi : lowerImpureDecl src pkgPfx (callees := callees) = .ok d)
    (hv : validateDecl src d pkgPfx (callees := callees) = true) :
    ∀ d', validateDecl src d' pkgPfx (callees := callees) = true → d' = d :=
  fun _ h => validateDecl_unique h hv

end LeanNative.Proofs.Ingest
