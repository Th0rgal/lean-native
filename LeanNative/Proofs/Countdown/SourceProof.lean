import Lean
import LeanNative.Proofs.Countdown.Bridge

/-!
# Countdown source proof generator (`LeanNative.Proofs.Countdown.SourceProof`)

Untrusted MetaM proof builder. Given

* the actual name `f` of a root definition `f : Nat → UInt64 → UInt64`,
* an actual `WordExpr` value `e`,
* an array of names of local definitions that may be unfolded,

it either produces a proof term of

  `∀ (n : Nat) (a : UInt64), f n a = srcFold (Bridge.wordStep e) n a`

or refuses with an error. The produced term is only a candidate: `addSourceProof` hands it to
the kernel for independent checking before registration. Nothing here inspects fixture names;
`f`, `e` and the unfold list are arbitrary inputs.

Proof shape (fixed, no search):

1. `Nat.rec` on `n` with motive `fun n => ∀ a, f n a = srcFold step n a`.
2. Base: `simp only` with the equation lemmas of `f` and `srcFold` must close `f 0 a = srcFold step 0 a`.
3. Step: `simp only` with the same equation lemmas (plus zeta/beta) must rewrite
   `f (n+1) a = srcFold step (n+1) a` to exactly `f n X = srcFold step n Y` (same bound `n`).
   The goal is closed by `ih X ▸ congrArg (srcFold step n) h`, where `h : X = Y` is obtained by
   `UInt64.eq_of_toBitVec_eq` and a fixed `simp only` set: the listed unfoldings, `wordStep`,
   `WordExpr.denote`, `UInt64.toBitVec_*` push lemmas, xor/sub cancellation, `add_zero`,
   `shiftLeft_eq'`, `shiftLeft_eq_mul_twoPow`, `twoPow_ofNat`, `mul_assoc`, and literal
   reduction simprocs. If any stage leaves a goal or the shape differs, the builder refuses.

The caller must separately establish source eligibility, replay compiler attributes,
bind the expression to the selected declaration and audit the resulting proof dependencies.
The generator runs only on bounded inputs supplied by its caller. No compiler path uses it.
-/

namespace LeanNative.Countdown.SourceProof

open Lean Meta
open LeanNative.Countdown

/-- `twoPow` with a literal exponent as an ordinary `BitVec.ofNat` literal. Used instead of
`BitVec.twoPow_eq`, which loops with `shiftLeft_eq_mul_twoPow`. -/
theorem twoPow_ofNat (w i : Nat) : BitVec.twoPow w i = BitVec.ofNat w (2 ^ i) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_twoPow]

/-- Canonical `Expr` for a `WordExpr` value (literals as `OfNat.ofNat`, as elaborated). -/
def wordExprToExpr : WordExpr → Expr
  | .acc => mkConst ``WordExpr.acc
  | .pred => mkConst ``WordExpr.pred
  | .lit n => mkApp (mkConst ``WordExpr.lit) (toExpr n)
  | .add a b => mkApp2 (mkConst ``WordExpr.add) (wordExprToExpr a) (wordExprToExpr b)
  | .sub a b => mkApp2 (mkConst ``WordExpr.sub) (wordExprToExpr a) (wordExprToExpr b)
  | .mul a b => mkApp2 (mkConst ``WordExpr.mul) (wordExprToExpr a) (wordExprToExpr b)
  | .xor a b => mkApp2 (mkConst ``WordExpr.xor) (wordExprToExpr a) (wordExprToExpr b)
  | .shl a b => mkApp2 (mkConst ``WordExpr.shl) (wordExprToExpr a) (wordExprToExpr b)

/-- `srcFold (Bridge.wordStep e)`. -/
def stepFold (e : WordExpr) : Expr :=
  mkApp (mkConst ``srcFold) (mkApp (mkConst ``Bridge.wordStep) (wordExprToExpr e))

/-- `fun n => ∀ a, f n a = srcFold (wordStep e) n a` body, for a given `n`. -/
def motiveAt (f : Name) (e : WordExpr) (n : Expr) : Expr :=
  let n := n.liftLooseBVars 0 1
  .forallE `a (mkConst ``UInt64)
    (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``UInt64)
      (mkApp2 (mkConst f) n (.bvar 0)) (mkApp2 (stepFold e) n (.bvar 0))) .default

/-- The frozen statement `∀ n a, f n a = srcFold (Bridge.wordStep e) n a`. -/
def sourceStatement (f : Name) (e : WordExpr) : Expr :=
  .forallE `n (mkConst ``Nat) (motiveAt f e (.bvar 0)) .default

private def unfoldTheorems (names : Array Name) : MetaM SimpTheorems := do
  let mut s : SimpTheorems := {}
  for d in names do s ← s.addDeclToUnfold d
  return s

private def lemmaTheorems (names : Array Name) : MetaM SimpTheorems := do
  let mut s : SimpTheorems := {}
  for d in names do s ← s.addConst d
  return s

private def procs (names : Array Name) : MetaM Simp.SimprocsArray := do
  let mut s : Simp.Simprocs := {}
  for d in names do s ← s.add d true
  return #[s]

/-- Fixed lemma set for the step equality over `BitVec 64`. -/
def stepLemmas : Array Name := #[
  ``UInt64.toBitVec_xor, ``UInt64.toBitVec_add, ``UInt64.toBitVec_mul, ``UInt64.toBitVec_sub,
  ``UInt64.toBitVec_ofBitVec, ``UInt64.toBitVec_ofNat, ``UInt64.toBitVec_ofNat',
  ``Nat.toUInt64_eq,
  ``BitVec.xor_assoc, ``BitVec.xor_self, ``BitVec.xor_zero, ``BitVec.zero_xor,
  ``BitVec.add_zero, ``BitVec.zero_add, ``BitVec.sub_self, ``BitVec.sub_zero,
  ``BitVec.mul_one, ``BitVec.one_mul,
  ``BitVec.shiftLeft_eq', ``BitVec.shiftLeft_eq_mul_twoPow, ``twoPow_ofNat,
  ``BitVec.mul_assoc, ``BitVec.toNat_ofNat]

/-- Fixed literal-reduction simprocs for the step equality. -/
def stepProcs : Array Name := #[
  ``BitVec.reduceAnd, ``BitVec.reduceMul, ``BitVec.reduceAdd, ``BitVec.reduceXOr,
  ``Nat.reduceMod, ``Nat.reducePow, ``Nat.reduceMul]

private def simpConfig : Simp.Config :=
  { zeta := true
    beta := true
    eta := true
    proj := true
    decide := false
    ground := false
    autoUnfold := false
    arith := false }

/-- Run `simp only` on `g`; return the residual goal (`none` = closed). -/
private def simpWith (g : MVarId) (thms : Array SimpTheorems) (ps : Simp.SimprocsArray) :
    MetaM (Option MVarId) := do
  let ctx ← Simp.mkContext simpConfig (simpTheorems := thms)
    (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simpTarget g ctx ps
  match r with
  | none => return none
  | some g' =>
    -- close syntactic reflexivity (`simp only` has no `eq_self` lemma); reducible only
    if (← observing? (withReducible g'.refl)).isSome then return none else return some g'

/-- Input checks: `f` is a level-monomorphic definition of type reducibly equal to
`Nat → UInt64 → UInt64`; every unfold name is a definition distinct from `f`. -/
def checkInputs (f : Name) (unfolds : Array Name) : MetaM Unit := do
  let some (.defnInfo fi) := (← getEnv).find? f
    | throwError "source proof: {f} is not a definition"
  unless fi.levelParams.isEmpty do throwError "source proof: {f} is universe polymorphic"
  let expected := mkForall `n .default (mkConst ``Nat)
    (mkForall `a .default (mkConst ``UInt64) (mkConst ``UInt64))
  unless fi.type.eqv expected || fi.type == expected do
    unless (← withReducible <| isDefEq fi.type expected) do
      throwError "source proof: {f} has type {fi.type}, expected Nat → UInt64 → UInt64"
  for d in unfolds do
    if d == f then throwError "source proof: root {f} may not be in the unfold list"
    let some (.defnInfo _) := (← getEnv).find? d
      | throwError "source proof: unfold target {d} is not a definition"

/-- **Builder.** Returns a closed proof term of `sourceStatement f e` or throws. -/
def buildSourceProof (f : Name) (e : WordExpr) (unfolds : Array Name) : MetaM Expr := do
  checkInputs f unfolds
  let foldThms ← unfoldTheorems #[f, ``srcFold]
  let stepThms ← unfoldTheorems (unfolds ++ #[``Bridge.wordStep, ``WordExpr.denote])
  let lemThms ← lemmaTheorems stepLemmas
  let stepPs ← procs stepProcs
  let motive := Expr.lam `n (mkConst ``Nat) (motiveAt f e (.bvar 0)) .default
  -- base case
  let baseTy := motiveAt f e (mkNatLit 0)
  let baseM ← mkFreshExprSyntheticOpaqueMVar baseTy
  let (_, g0) ← baseM.mvarId!.intro `a
  if let some g := ← simpWith g0 #[foldThms] #[] then
    g.withContext do
      throwError "source proof: base case not closed by equation lemmas:{indentExpr (← g.getType)}"
  -- step case, typed exactly as `Nat.rec` expects
  let recHead := mkApp2 (mkConst ``Nat.rec [Level.zero]) motive baseM
  let succTy ← whnfD (← inferType recHead) >>= fun t => pure t.bindingDomain!
  let succM ← mkFreshExprSyntheticOpaqueMVar succTy
  let (fvs, g1) ← succM.mvarId!.introN 3 [`n, `ih, `a]
  let nV := mkFVar fvs[0]!
  let ih := mkFVar fvs[1]!
  let g1 ← g1.withContext do
    let t ← whnfR (← g1.getType)
    g1.replaceTargetDefEq (t.headBeta)
  let some g2 ← simpWith g1 #[foldThms] #[]
    | throwError "source proof: step case unexpectedly closed by unfolding"
  g2.withContext do
    let t ← instantiateMVars (← g2.getType)
    let some (_, lhs, rhs) := t.eq?
      | throwError "source proof: unexpected step goal{indentExpr t}"
    let lhsArgs := lhs.getAppArgs
    unless lhs.getAppFn.isConstOf f && lhsArgs.size == 2 && lhsArgs[0]! == nV do
      throwError "source proof: {f} (n+1) a does not unfold to a tail call {f} n _:{indentExpr t}"
    let x := lhsArgs[1]!
    let rhsArgs := rhs.getAppArgs
    unless rhs.getAppFn.isConstOf ``srcFold && rhsArgs.size == 3 && rhsArgs[1]! == nV do
      throwError "source proof: unexpected srcFold unfolding:{indentExpr t}"
    let y := rhsArgs[2]!
    -- step equality via toBitVec
    let bvGoalTy ← mkEq (mkApp (mkConst ``UInt64.toBitVec) x) (mkApp (mkConst ``UInt64.toBitVec) y)
    let bvM ← mkFreshExprSyntheticOpaqueMVar bvGoalTy
    if let some g := ← simpWith bvM.mvarId! #[stepThms, lemThms] stepPs then
      g.withContext do
        throwError "source proof: step equality not proved; residual goal:{indentExpr (← g.getType)}"
    let hxy := mkApp3 (mkConst ``UInt64.eq_of_toBitVec_eq) x y bvM
    let foldN := mkApp2 (mkConst ``srcFold) rhsArgs[0]! nV
    let pf ← mkEqTrans (mkApp ih x) (← mkCongrArg foldN hxy)
    g2.assign pf
  let body := mkApp (mkApp recHead succM) (.bvar 0)
  let proof ← instantiateMVars (.lam `n (mkConst ``Nat) body .default)
  if proof.hasMVar || proof.hasFVar || proof.hasLooseBVars then throwError "source proof: internal error, open proof term"
  return proof

/-- Replay the declaration with the kernel before registering it in the elaborator.
The kernel API always checks the term, independent of elaborator debugging options. -/
def checkTheorem (thm : TheoremVal) : MetaM Unit := do
  let opts ← getOptions
  let kernel := (← getEnv).toKernelEnv
  match kernel.addDeclCore (Core.getMaxHeartbeats opts).toUSize
      (maxRecDepth.get opts).toUSize (.thmDecl thm) none with
  | .ok _ => pure ()
  | .error _ => throwError "source proof: kernel rejected {thm.name}"

/-- Build the proof, check its type against the frozen statement, and add it to the
environment as an (inert) theorem `thm` via the kernel. -/
def addSourceProof (thm f : Name) (e : WordExpr) (unfolds : Array Name) : MetaM Unit := do
  let stmt := sourceStatement f e
  let pf ← buildSourceProof f e unfolds
  unless (← isDefEq (← inferType pf) stmt) do
    throwError "source proof: internal error, proof type mismatch"
  let decl : TheoremVal := { name := thm, levelParams := [], type := stmt, value := pf }
  checkTheorem decl
  addDecl (.thmDecl decl)

end LeanNative.Countdown.SourceProof
