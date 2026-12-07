import LeanNative.IR.Types
import LeanNative.IR.AST
import LeanNative.Semantics.Value
import LeanNative.Semantics.Eval
import LeanNative.Semantics.Refinement
import LeanNative.Proofs.SymbolicTVRefinesDefs
import LeanNative.Proofs.SymbolicTVRefinesDeadSoundness
import LeanNative.Proofs.SymbolicTVRefinesSoundness
import LeanNative.Proofs.H3.HeapRcEquiv

/-!
# Phase 5 Lane 5: Certified Guarded Optimization Plugins (`CertifiedRewrite`)

Plain idiomatic Lean 4 contract for two-tier proof-carrying optimization plugins:
- **`Binding`**: binds `(compilerEpoch, origDeclHash, targetTriple)` where `origDeclHash : UInt64`
  is the 64-bit FNV-1a structural fingerprint parsed from `LNIRDecl.structuralHash`.
- **`GuardBinds`**: observable contract that a guard preamble `guardPre` advances `(env, st)` to
  `(env', st')` with `env' guard = some (.bool b)` before continuing into `k`.
- **`CertifiedRewrite`**: pairs `(orig, repl, guard, guardPre)` with a kernel-checked refinement
  proof `CodeRefinesRc orig (guardPre (.ite guard repl orig))` (`0 sorryAx`, `0 ofReduceBool`).
- **Card L5-3 (`guarded_eq_orig_of_guard_false`)**: when `guardPre` binds `guard ↦ false`,
  `c.guarded` evaluates identically to `c.orig`.
- **Card L5-4 (`ofValidator` / `ofGuardedValidator`, Tier A)**: lifts an in-kernel
  `symbolicCodeRefines` witness (`decide`, zero `ofReduceBool`/`ofReduceNat` bypasses) through
  `symbolicCodeRefines_sound` and `codeRefines_to_codeRefinesRc`. Because `symbolicCodeRefines`
  is syntax-directed on `src` (requiring `astSize tgt ≤ astSize src`), `ofGuardedValidator` /
  `guardedValidator_sound` (checking `symbolicCodeRefines orig repl = true` under a kernel-proved
  total fresh guard preamble) is the primary reachable Tier A guarded-fast-path constructor.
- **Total structural equality (`lnirTypeExactEq`, `lnirCodeExactEq`, `lnirDeclExactEq`)**:
  kernel-reducible, sound, and reflexive exact equality over all `LNIRType`, `LNIRExpr`,
  `LNIRCode`, and `LNIRDecl` fields (including `LNIRType` tags, `params`, `retTy`, `assurance`,
  `isGpuCand`, and `retainedFacts`).
-/

namespace LeanNative.Plugins

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs
open LeanNative.Proofs.H3.HeapRcEquiv

/-! ## Total Kernel-Reducible Structural Equality for `LNIRType`, `LNIRCode`, and `LNIRDecl` -/

mutual
/-- Total structural equality on `LNIRType` (reduces cleanly in-kernel unlike derived `partial` `BEq`). -/
def lnirTypeExactEq : LNIRType → LNIRType → Bool
  | .i1, .i1 => true
  | .i8, .i8 => true
  | .i16, .i16 => true
  | .i32, .i32 => true
  | .i64, .i64 => true
  | .usize, .usize => true
  | .u256, .u256 => true
  | .i256, .i256 => true
  | .f16, .f16 => true
  | .f32, .f32 => true
  | .f64, .f64 => true
  | .objPtr, .objPtr => true
  | .taggedPtr, .taggedPtr => true
  | .tuple fs1, .tuple fs2 => lnirTypeListExactEq fs1 fs2
  | .sarray e1, .sarray e2 => lnirTypeExactEq e1 e2
  | .rawPtr e1, .rawPtr e2 => lnirTypeExactEq e1 e2
  | .storageMap, .storageMap => true
  | .unit, .unit => true
  | _, _ => false

/-- Total structural equality on `List LNIRType`. -/
def lnirTypeListExactEq : List LNIRType → List LNIRType → Bool
  | [], [] => true
  | x :: xs, y :: ys => lnirTypeExactEq x y && lnirTypeListExactEq xs ys
  | _, _ => false
end

mutual
theorem lnirTypeExactEq_eq_of_true : ∀ (t1 t2 : LNIRType), lnirTypeExactEq t1 t2 = true → t1 = t2
  | t1, t2, h => by
    cases t1
    all_goals
      cases t2
      all_goals
        simp only [lnirTypeExactEq] at h
        first
        | rfl
        | exact Bool.noConfusion h
        | exact congrArg LNIRType.tuple (lnirTypeListExactEq_eq_of_true _ _ h)
        | exact congrArg LNIRType.sarray (lnirTypeExactEq_eq_of_true _ _ h)
        | exact congrArg LNIRType.rawPtr (lnirTypeExactEq_eq_of_true _ _ h)

theorem lnirTypeListExactEq_eq_of_true : ∀ (xs ys : List LNIRType), lnirTypeListExactEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [lnirTypeListExactEq, Bool.and_eq_true] at h
    rw [lnirTypeExactEq_eq_of_true x y h.1, lnirTypeListExactEq_eq_of_true xs ys h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
end

mutual
theorem lnirTypeExactEq_refl : ∀ (t : LNIRType), lnirTypeExactEq t t = true
  | .i1 | .i8 | .i16 | .i32 | .i64 | .usize | .u256 | .i256 | .f16 | .f32 | .f64
  | .objPtr | .taggedPtr | .storageMap | .unit => rfl
  | .tuple fs => lnirTypeListExactEq_refl fs
  | .sarray e => lnirTypeExactEq_refl e
  | .rawPtr e => lnirTypeExactEq_refl e

theorem lnirTypeListExactEq_refl : ∀ (ts : List LNIRType), lnirTypeListExactEq ts ts = true
  | [] => rfl
  | t :: ts => by simp [lnirTypeListExactEq, lnirTypeExactEq_refl t, lnirTypeListExactEq_refl ts]
end

/-- Total structural equality on `ParallelKernelKind` (uses `DecidableEq ScalarExpr`). -/
def parallelKernelExactEq : ParallelKernelKind → ParallelKernelKind → Bool
  | .mapScaleAdd s1 b1, .mapScaleAdd s2 b2 => decide (s1 = s2) && decide (b1 = b2)
  | .zipAdd, .zipAdd => true
  | .zipMul, .zipMul => true
  | .saxpy a1, .saxpy a2 => decide (a1 = a2)
  | .dotProduct, .dotProduct => true
  | .stencil1D3Pt l1 c1 r1, .stencil1D3Pt l2 c2 r2 =>
    decide (l1 = l2) && decide (c1 = c2) && decide (r1 = r2)
  | .customScalar idx1 ins1 body1, .customScalar idx2 ins2 body2 =>
    decide (idx1 = idx2) && decide (ins1 = ins2) && decide (body1 = body2)
  | _, _ => false

theorem parallelKernelExactEq_eq_of_true (k1 k2 : ParallelKernelKind)
    (h : parallelKernelExactEq k1 k2 = true) : k1 = k2 := by
  cases k1 <;> cases k2 <;> simp_all [parallelKernelExactEq]

theorem parallelKernelExactEq_refl (k : ParallelKernelKind) : parallelKernelExactEq k k = true := by
  cases k <;> simp [parallelKernelExactEq]

/-- Total structural equality on `LNIRExpr` preserving ALL `LNIRType` annotations
    (unlike type-erasing `lnirExprEvalEq`, distinguishes `.boxScalar 0 .i8` vs `.boxScalar 0 .i64`,
    `.ctorGetScalar` types, `.call` return types, etc.). -/
def lnirExprExactEq : LNIRExpr → LNIRExpr → Bool
  | .scalar a, .scalar b => decide (a = b)
  | .constU256 a, .constU256 b => decide (a = b)
  | .mulDivDown a1 b1 d1, .mulDivDown a2 b2 d2 => decide (a1 = a2) && decide (b1 = b2) && decide (d1 = d2)
  | .mulDivUp a1 b1 d1, .mulDivUp a2 b2 d2 => decide (a1 = a2) && decide (b1 = b2) && decide (d1 = d2)
  | .storageLoad m1 s1, .storageLoad m2 s2 => decide (m1 = m2) && decide (s1 = s2)
  | .storageStore m1 s1 v1, .storageStore m2 s2 v2 => decide (m1 = m2) && decide (s1 = s2) && decide (v1 = v2)
  | .mkTuple xs, .mkTuple ys => decide (xs = ys)
  | .projTuple t1 i1, .projTuple t2 i2 => decide (t1 = t2) && decide (i1 = i2)
  | .allocCtor tag1 os1 ss1, .allocCtor tag2 os2 ss2 =>
    decide (tag1 = tag2) && decide (os1 = os2) && decide (ss1 = ss2)
  | .ctorGetObj c1 i1, .ctorGetObj c2 i2 => decide (c1 = c2) && decide (i1 = i2)
  | .ctorGetScalar c1 i1 ty1, .ctorGetScalar c2 i2 ty2 =>
    decide (c1 = c2) && decide (i1 = i2) && lnirTypeExactEq ty1 ty2
  | .isExclusive o1, .isExclusive o2 => decide (o1 = o2)
  | .sarrayLen a1, .sarrayLen a2 => decide (a1 = a2)
  | .sarrayDataPtr a1 ty1, .sarrayDataPtr a2 ty2 => decide (a1 = a2) && lnirTypeExactEq ty1 ty2
  | .sarrayEnsureExclusive a1 ty1, .sarrayEnsureExclusive a2 ty2 => decide (a1 = a2) && lnirTypeExactEq ty1 ty2
  | .sarrayGet a1 i1 ty1, .sarrayGet a2 i2 ty2 =>
    decide (a1 = a2) && decide (i1 = i2) && lnirTypeExactEq ty1 ty2
  | .sarraySet a1 i1 v1 ty1, .sarraySet a2 i2 v2 ty2 =>
    decide (a1 = a2) && decide (i1 = i2) && decide (v1 = v2) && lnirTypeExactEq ty1 ty2
  | .rawLoad p1 i1 ty1, .rawLoad p2 i2 ty2 =>
    decide (p1 = p2) && decide (i1 = i2) && lnirTypeExactEq ty1 ty2
  | .boxScalar v1 ty1, .boxScalar v2 ty2 => decide (v1 = v2) && lnirTypeExactEq ty1 ty2
  | .unboxScalar o1 ty1, .unboxScalar o2 ty2 => decide (o1 = o2) && lnirTypeExactEq ty1 ty2
  | .call f1 as1 rty1 ext1, .call f2 as2 rty2 ext2 =>
    decide (f1 = f2) && decide (as1 = as2) && lnirTypeExactEq rty1 rty2 && decide (ext1 = ext2)
  | _, _ => false

theorem lnirExprExactEq_eq_of_true (e1 e2 : LNIRExpr)
    (h : lnirExprExactEq e1 e2 = true) : e1 = e2 := by
  cases e1
  all_goals
    cases e2
    all_goals
      simp only [lnirExprExactEq, Bool.and_eq_true, decide_eq_true_eq] at h
      try
        exact Bool.noConfusion h
      try
        subst h
        rfl
      try
        rcases h with ⟨rfl, rfl⟩
        rfl
      try
        rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
        rfl
      try
        rcases h with ⟨rfl, hty⟩
        exact congrArg _ (lnirTypeExactEq_eq_of_true _ _ hty)
      try
        rcases h with ⟨⟨rfl, rfl⟩, hty⟩
        rw [lnirTypeExactEq_eq_of_true _ _ hty]
      try
        rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hty⟩
        rw [lnirTypeExactEq_eq_of_true _ _ hty]
      try
        rcases h with ⟨⟨⟨rfl, rfl⟩, hty⟩, rfl⟩
        rw [lnirTypeExactEq_eq_of_true _ _ hty]

theorem lnirExprExactEq_refl (e : LNIRExpr) : lnirExprExactEq e e = true := by
  cases e <;> simp [lnirExprExactEq, lnirTypeExactEq_refl]

/-- Total structural equality on `LNIRCode` preserving ALL `LNIRType` tags across every binder,
    expression, store, and loop. -/
def lnirCodeExactEq : LNIRCode → LNIRCode → Bool
  | .letBind d1 ty1 v1 k1, .letBind d2 ty2 v2 k2 =>
    decide (d1 = d2) && lnirTypeExactEq ty1 ty2 && lnirExprExactEq v1 v2 && lnirCodeExactEq k1 k2
  | .rawStore p1 i1 v1 ty1 k1, .rawStore p2 i2 v2 ty2 k2 =>
    decide (p1 = p2) && decide (i1 = i2) && decide (v1 = v2) && lnirTypeExactEq ty1 ty2 && lnirCodeExactEq k1 k2
  | .incRef o1 c1 k1, .incRef o2 c2 k2 =>
    decide (o1 = o2) && decide (c1 = c2) && lnirCodeExactEq k1 k2
  | .decRef o1 c1 k1, .decRef o2 c2 k2 =>
    decide (o1 = o2) && decide (c1 = c2) && lnirCodeExactEq k1 k2
  | .ite c1 t1 e1, .ite c2 t2 e2 =>
    decide (c1 = c2) && lnirCodeExactEq t1 t2 && lnirCodeExactEq e1 e2
  | .seqFor idx1 lo1 hi1 acc1 ini1 ty1 s1 k1, .seqFor idx2 lo2 hi2 acc2 ini2 ty2 s2 k2 =>
    decide (idx1 = idx2) && decide (lo1 = lo2) && decide (hi1 = hi2) &&
    decide (acc1 = acc2) && decide (ini1 = ini2) && lnirTypeExactEq ty1 ty2 &&
    lnirCodeExactEq s1 s2 && lnirCodeExactEq k1 k2
  | .parFor out1 len1 ins1 ty1 kern1 k1, .parFor out2 len2 ins2 ty2 kern2 k2 =>
    decide (out1 = out2) && decide (len1 = len2) && decide (ins1 = ins2) &&
    lnirTypeExactEq ty1 ty2 && parallelKernelExactEq kern1 kern2 && lnirCodeExactEq k1 k2
  | .ret v1, .ret v2 => decide (v1 = v2)
  | .unreachable, .unreachable => true
  | _, _ => false

theorem lnirCodeExactEq_eq_of_true : ∀ (c1 c2 : LNIRCode), lnirCodeExactEq c1 c2 = true → c1 = c2
  | c1, c2, h => by
    cases c1
    all_goals
      cases c2
      all_goals
        simp only [lnirCodeExactEq, Bool.and_eq_true, decide_eq_true_eq] at h
        first
        | rfl
        | exact Bool.noConfusion h
        | (subst h
           rfl)
        | (rcases h with ⟨⟨rfl, ht⟩, he⟩
           rw [lnirCodeExactEq_eq_of_true _ _ ht, lnirCodeExactEq_eq_of_true _ _ he])
        | (rcases h with ⟨⟨rfl, rfl⟩, hk⟩
           rw [lnirCodeExactEq_eq_of_true _ _ hk])
        | (rcases h with ⟨⟨⟨rfl, hty⟩, hv⟩, hk⟩
           rw [lnirTypeExactEq_eq_of_true _ _ hty, lnirExprExactEq_eq_of_true _ _ hv,
             lnirCodeExactEq_eq_of_true _ _ hk])
        | (rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hty⟩, hk⟩
           rw [lnirTypeExactEq_eq_of_true _ _ hty, lnirCodeExactEq_eq_of_true _ _ hk])
        | (rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hty⟩, hkern⟩, hk⟩
           rw [lnirTypeExactEq_eq_of_true _ _ hty, parallelKernelExactEq_eq_of_true _ _ hkern,
             lnirCodeExactEq_eq_of_true _ _ hk])
        | (rcases h with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hty⟩, hs⟩, hk⟩
           rw [lnirTypeExactEq_eq_of_true _ _ hty, lnirCodeExactEq_eq_of_true _ _ hs,
             lnirCodeExactEq_eq_of_true _ _ hk])

theorem lnirCodeExactEq_refl : ∀ (c : LNIRCode), lnirCodeExactEq c c = true
  | .letBind _ ty v k => by simp [lnirCodeExactEq, lnirTypeExactEq_refl, lnirExprExactEq_refl, lnirCodeExactEq_refl k]
  | .rawStore _ _ _ ty k => by simp [lnirCodeExactEq, lnirTypeExactEq_refl, lnirCodeExactEq_refl k]
  | .incRef _ _ k => by simp [lnirCodeExactEq, lnirCodeExactEq_refl k]
  | .decRef _ _ k => by simp [lnirCodeExactEq, lnirCodeExactEq_refl k]
  | .ite _ t e => by simp [lnirCodeExactEq, lnirCodeExactEq_refl t, lnirCodeExactEq_refl e]
  | .seqFor _ _ _ _ _ ty s k => by
    simp [lnirCodeExactEq, lnirTypeExactEq_refl, lnirCodeExactEq_refl s, lnirCodeExactEq_refl k]
  | .parFor _ _ _ ty kern k => by
    simp [lnirCodeExactEq, lnirTypeExactEq_refl, parallelKernelExactEq_refl, lnirCodeExactEq_refl k]
  | .ret _ => by simp [lnirCodeExactEq]
  | .unreachable => rfl

/-- Total structural equality on `LNIRParam` (checks `id`, `name`, `ty`, and `borrow`). -/
def lnirParamExactEq (p1 p2 : LNIRParam) : Bool :=
  decide (p1.id = p2.id) && decide (p1.name = p2.name) &&
  lnirTypeExactEq p1.ty p2.ty && decide (p1.borrow = p2.borrow)

/-- Total structural equality on `List LNIRParam`. -/
def lnirParamListExactEq : List LNIRParam → List LNIRParam → Bool
  | [], [] => true
  | p1 :: ps1, p2 :: ps2 => lnirParamExactEq p1 p2 && lnirParamListExactEq ps1 ps2
  | _, _ => false

theorem lnirParamListExactEq_eq_of_true :
    ∀ (ps1 ps2 : List LNIRParam), lnirParamListExactEq ps1 ps2 = true → ps1 = ps2
  | [], [], _ => rfl
  | p1 :: ps1, p2 :: ps2, h => by
    simp only [lnirParamListExactEq, lnirParamExactEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hid, hname⟩, hty⟩, hbor⟩, hrest⟩
    have hp : p1 = p2 := by
      cases p1; cases p2
      simp only at hid hname hty hbor
      subst hid; subst hname; subst hbor
      rw [lnirTypeExactEq_eq_of_true _ _ hty]
    rw [hp, lnirParamListExactEq_eq_of_true ps1 ps2 hrest]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem lnirParamListExactEq_refl : ∀ (ps : List LNIRParam), lnirParamListExactEq ps ps = true
  | [] => rfl
  | p :: ps => by simp [lnirParamListExactEq, lnirParamExactEq, lnirTypeExactEq_refl, lnirParamListExactEq_refl ps]

/-- Total structural equality on `LNIRDecl` checking ALL 7 fields:
    `name`, `params` (including types and `borrow`), `retTy`, `body` (including all `LNIRType`
    tags), `assurance`, `isGpuCand`, and `retainedFacts`. -/
def lnirDeclExactEq (d1 d2 : LNIRDecl) : Bool :=
  decide (d1.name = d2.name) &&
  lnirParamListExactEq d1.params d2.params &&
  lnirTypeExactEq d1.retTy d2.retTy &&
  lnirCodeExactEq d1.body d2.body &&
  decide (d1.assurance = d2.assurance) &&
  decide (d1.isGpuCand = d2.isGpuCand) &&
  decide (d1.retainedFacts = d2.retainedFacts)

theorem lnirDeclExactEq_eq_of_true (d1 d2 : LNIRDecl)
    (h : lnirDeclExactEq d1 d2 = true) : d1 = d2 := by
  cases d1
  cases d2
  simp only [lnirDeclExactEq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hname, hparams⟩, hret⟩, hbody⟩, hassur⟩, hgpu⟩, hfacts⟩
  subst hname
  subst hassur
  subst hgpu
  subst hfacts
  rw [lnirParamListExactEq_eq_of_true _ _ hparams,
      lnirTypeExactEq_eq_of_true _ _ hret,
      lnirCodeExactEq_eq_of_true _ _ hbody]

theorem lnirDeclExactEq_refl (d : LNIRDecl) : lnirDeclExactEq d d = true := by
  cases d
  simp [lnirDeclExactEq, lnirParamListExactEq_refl, lnirTypeExactEq_refl, lnirCodeExactEq_refl]

/-- Default compiler epoch tag for Phase 5 Lane 5 certified plugins. -/
def defaultCompilerEpoch : String := "lean-native-0.5.0-p5"

/-- Default host target triple tag for Phase 5 Lane 5 certified plugins. -/
def defaultTargetTriple : String := "x86_64-unknown-linux-gnu"

/-- Parse a 16-hex-digit FNV-1a string (from `LNIRDecl.structuralHash`) into `UInt64`. -/
def parseHexUInt64 (s : String) : UInt64 :=
  s.toList.foldl (fun acc c =>
    let d : UInt64 :=
      if '0' ≤ c && c ≤ '9' then (c.toNat - '0'.toNat).toUInt64
      else if 'a' ≤ c && c ≤ 'f' then (c.toNat - 'a'.toNat + 10).toUInt64
      else if 'A' ≤ c && c ≤ 'F' then (c.toNat - 'A'.toNat + 10).toUInt64
      else 0
    (acc <<< 4) ||| d) 0

/-- 64-bit structural fingerprint of an `LNIRDecl`, derived directly from `LNIRDecl.structuralHash`. -/
def declStructuralHashU64 (d : LNIRDecl) : UInt64 :=
  parseHexUInt64 d.structuralHash

/-- Exact binding tuple tying a `CertifiedRewrite` to a compiler epoch, declaration hash,
    and target triple. -/
structure Binding where
  compilerEpoch : String
  origDeclHash  : UInt64
  targetTriple  : String
  deriving Repr, DecidableEq, Inhabited

/-- Construct the exact `Binding` for a declaration `d` under `(compilerEpoch, targetTriple)`. -/
def Binding.ofDecl (compilerEpoch : String) (d : LNIRDecl) (targetTriple : String) : Binding :=
  { compilerEpoch := compilerEpoch
    origDeclHash := declStructuralHashU64 d
    targetTriple := targetTriple }

/-- Observable guard preamble relation: `guardPre` transitions `(env, st)` to `(env', st')`
    binding `guard ↦ some (.bool b)` prior to evaluating any continuation `k`. -/
def GuardBinds (guardPre : LNIRCode → LNIRCode) (guard : VarId)
    (fuel : Nat) (env : VarEnv) (st : HeapState)
    (env' : VarEnv) (st' : HeapState) (b : Bool) : Prop :=
  env' guard = some (.bool b) ∧
  ∀ k : LNIRCode, evalCode fuel env st (guardPre k) = evalCode fuel env' st' k

/-- Two-tier proof-carrying optimization plugin for a single `LNIRDecl` body.
    Every plugin wraps its replacement `repl` in a runtime fallback
    `guarded := guardPre (.ite guard repl orig)` and carries a kernel-checked
    `CodeRefinesRc orig guarded` soundness proof (covering both Tier A exact `CodeRefines`
    lifted via `codeRefines_to_codeRefinesRc` and Tier B RC-eliding `CodeRefinesRc` proofs). -/
structure CertifiedRewrite where
  name     : String
  binding  : Binding
  orig     : LNIRCode
  repl     : LNIRCode
  guard    : VarId
  guardPre : LNIRCode → LNIRCode
  sound    : CodeRefinesRc orig (guardPre (.ite guard repl orig))

/-- The guarded replacement body installed on admission: `guardPre (.ite guard repl orig)`. -/
def CertifiedRewrite.guarded (c : CertifiedRewrite) : LNIRCode :=
  c.guardPre (.ite c.guard c.repl c.orig)

/-- Card L5-3 (`guarded_eq_orig_of_guard_false`):
    Whenever `guardPre` binds `guard ↦ false`, executing `c.guarded` evaluates identically to
    executing `c.orig` in `(env', st')`. -/
theorem guarded_eq_orig_of_guard_false (c : CertifiedRewrite)
    (fuel : Nat) (env : VarEnv) (st : HeapState) (env' : VarEnv) (st' : HeapState)
    (hGuard : GuardBinds c.guardPre c.guard fuel env st env' st' false) :
    evalCode fuel env st c.guarded = evalCode fuel env' st' c.orig := by
  rcases hGuard with ⟨hEnv, hPre⟩
  unfold CertifiedRewrite.guarded
  rw [hPre (.ite c.guard c.repl c.orig)]
  simp [evalCode, hEnv]

/-- Companion dispatch theorem when `guardPre` binds `guard ↦ true`:
    `c.guarded` executes the fast replacement `c.repl` in `(env', st')`. -/
theorem guarded_eq_repl_of_guard_true (c : CertifiedRewrite)
    (fuel : Nat) (env : VarEnv) (st : HeapState) (env' : VarEnv) (st' : HeapState)
    (hGuard : GuardBinds c.guardPre c.guard fuel env st env' st' true) :
    evalCode fuel env st c.guarded = evalCode fuel env' st' c.repl := by
  rcases hGuard with ⟨hEnv, hPre⟩
  unfold CertifiedRewrite.guarded
  rw [hPre (.ite c.guard c.repl c.orig)]
  simp [evalCode, hEnv]

/-- Card L5-4 (`ofValidator`, Tier A direct form):
    Any in-kernel `symbolicCodeRefines orig (guardPre (.ite guard repl orig)) = true` witness
    (evaluated in-kernel via `decide`, zero `ofReduceBool` bypasses) constructs a valid
    `CertifiedRewrite`. Note: because `symbolicCodeRefines` is syntax-directed on `src`
    (requiring `astSize tgt ≤ astSize src`), `CertifiedRewrite.ofGuardedValidator` /
    `guardedValidator_sound` below is the primary reachable Tier A guarded-fast-path constructor
    (used by `LeanNative.Plugins.Hot.LevelIsEquivList.levelIsEquivListPlugin`). -/
def CertifiedRewrite.ofValidator
    (name : String) (binding : Binding)
    (orig repl : LNIRCode) (guard : VarId) (guardPre : LNIRCode → LNIRCode)
    (hValid : symbolicCodeRefines orig (guardPre (.ite guard repl orig)) = true) :
    CertifiedRewrite where
  name := name
  binding := binding
  orig := orig
  repl := repl
  guard := guard
  guardPre := guardPre
  sound := codeRefines_to_codeRefinesRc (symbolicCodeRefines_sound _ _ hValid)

/-- Kernel soundness theorem for Tier A `CertifiedRewrite.ofValidator`. -/
theorem CertifiedRewrite.ofValidator_sound
    (name : String) (binding : Binding)
    (orig repl : LNIRCode) (guard : VarId) (guardPre : LNIRCode → LNIRCode)
    (hValid : symbolicCodeRefines orig (guardPre (.ite guard repl orig)) = true) :
    CodeRefinesRc orig
      (CertifiedRewrite.ofValidator name binding orig repl guard guardPre hValid).guarded :=
  (CertifiedRewrite.ofValidator name binding orig repl guard guardPre hValid).sound

/-- Pure scalar guard preamble: evaluates `guardExpr` into `guard : .i1` and continues into `k`. -/
def scalarGuardPre (guard : VarId) (guardExpr : ScalarExpr) (k : LNIRCode) : LNIRCode :=
  .letBind guard .i1 (.scalar guardExpr) k

/-- Evaluating `scalarGuardPre guard guardExpr` binds `guard ↦ some (.bool b)` without mutating
    `st` whenever `evalScalarExpr env guardExpr = .ok (.bool b)`. -/
theorem scalarGuardPre_binds (guard : VarId) (guardExpr : ScalarExpr)
    (fuel : Nat) (env : VarEnv) (st : HeapState) (b : Bool)
    (hEval : evalScalarExpr env guardExpr = .ok (.bool b)) :
    GuardBinds (scalarGuardPre guard guardExpr) guard fuel env st
      (env.bind guard (.bool b)) st b := by
  refine ⟨VarEnv.bind_self env guard (.bool b), ?_⟩
  intro k
  simp [scalarGuardPre, evalCode, evalExpr, hEval]

/-- Tier A guarded combinator soundness: if `symbolicCodeRefines orig repl = true` (validated
    in-kernel via `decide`), `guard` is fresh in both `orig` and `repl`, and `guardExpr` evaluates
    to a `Bool` whenever `orig` succeeds, then `scalarGuardPre guard guardExpr (.ite guard repl orig)`
    refines `orig` under `CodeRefinesRc`. -/
theorem guardedValidator_sound
    (orig repl : LNIRCode) (guard : VarId) (guardExpr : ScalarExpr)
    (hValid : symbolicCodeRefines orig repl = true)
    (hFreshOrig : codeUsesVar guard orig = false)
    (hFreshRepl : codeUsesVar guard repl = false)
    (hGuardTotal : ∀ fuel env st v st',
      evalCode fuel env st orig = .ok (v, st') →
      ∃ b : Bool, evalScalarExpr env guardExpr = .ok (.bool b)) :
    CodeRefinesRc orig (scalarGuardPre guard guardExpr (.ite guard repl orig)) := by
  apply codeRefines_to_codeRefinesRc
  intro fuel env st v st' hOrig
  obtain ⟨b, hEval⟩ := hGuardTotal fuel env st v st' hOrig
  have hRepl : evalCode fuel env st repl = .ok (v, st') :=
    symbolicCodeRefines_sound orig repl hValid fuel env st v st' hOrig
  simp only [scalarGuardPre, evalCode, evalExpr, hEval, VarEnv.bind_self]
  cases b with
  | true =>
    rw [evalCode_bind_not_uses fuel repl env st guard (.bool true) hFreshRepl]
    exact hRepl
  | false =>
    rw [evalCode_bind_not_uses fuel orig env st guard (.bool false) hFreshOrig]
    exact hOrig

/-- Construct a Tier A guarded `CertifiedRewrite` using `symbolicCodeRefines orig repl = true`
    (checked in-kernel via `decide`) and a fresh total scalar guard `guardExpr`. -/
def CertifiedRewrite.ofGuardedValidator
    (name : String) (binding : Binding)
    (orig repl : LNIRCode) (guard : VarId) (guardExpr : ScalarExpr)
    (hValid : symbolicCodeRefines orig repl = true)
    (hFreshOrig : codeUsesVar guard orig = false)
    (hFreshRepl : codeUsesVar guard repl = false)
    (hGuardTotal : ∀ fuel env st v st',
      evalCode fuel env st orig = .ok (v, st') →
      ∃ b : Bool, evalScalarExpr env guardExpr = .ok (.bool b)) :
    CertifiedRewrite where
  name := name
  binding := binding
  orig := orig
  repl := repl
  guard := guard
  guardPre := scalarGuardPre guard guardExpr
  sound := guardedValidator_sound orig repl guard guardExpr hValid hFreshOrig hFreshRepl hGuardTotal

/-- Tier B guarded fast-path combinator: if a pure scalar guard `guardExpr` (fresh in `orig`)
    always produces a `Bool` when `orig` succeeds, and `repl` refines `orig` under `CodeRefinesRc`
    whenever `guardExpr` evaluates to `true`, then the guarded rewrite refines `orig` under
    `CodeRefinesRc`. -/
theorem guardedFastPath_rc_sound
    (orig repl : LNIRCode) (guard : VarId) (guardExpr : ScalarExpr)
    (hFreshOrig : codeUsesVar guard orig = false)
    (hGuardTotal : ∀ fuel env st v st',
      evalCode fuel env st orig = .ok (v, st') →
      ∃ b : Bool, evalScalarExpr env guardExpr = .ok (.bool b))
    (hTrueBranch : ∀ fuel env st1 st2 v st1',
      HeapRcSim st1 st2 →
      evalScalarExpr env guardExpr = .ok (.bool true) →
      evalCode fuel env st1 orig = .ok (v, st1') →
      ∃ st2', evalCode fuel (env.bind guard (.bool true)) st2 repl = .ok (v, st2') ∧
        HeapRcSim st1' st2') :
    CodeRefinesRc orig (scalarGuardPre guard guardExpr (.ite guard repl orig)) := by
  intro fuel env st1 st2 v st1' hSim hOrig
  obtain ⟨b, hEval⟩ := hGuardTotal fuel env st1 v st1' hOrig
  simp only [scalarGuardPre, evalCode, evalExpr, hEval, VarEnv.bind_self]
  cases b with
  | true =>
    exact hTrueBranch fuel env st1 st2 v st1' hSim hEval hOrig
  | false =>
    rw [evalCode_bind_not_uses fuel orig env st2 guard (.bool false) hFreshOrig]
    exact evalCode_rcSim_congr fuel env st1 st2 orig v st1' hSim hOrig

end LeanNative.Plugins
