import LeanNative.Semantics.OmniEval

/-!
# Observable Heap Equivalence, `OmniEval` Meta-Theory & `RefinesOn` (`LeanNative.Semantics.Equiv`)

Establishes:
1. `ValTree` & `denote` / `observe`: address-independent value-tree projection of return values
   and caller-held live heap roots (`ObsEquiv roots v1 h1 v2 h2 ↔ observe roots v1 h1 = observe roots v2 h2`),
   making `ObsEquiv.refl`, `ObsEquiv.symm`, and `ObsEquiv.trans` immediate by `Eq`!
2. `OmniEval.mono`, `OmniEval.nonempty` (under `ExternSerial`), and `OmniEval.conj` (under `ExternDeterministic`).
3. `RefinesOn`, `RefinesOn.refl`, `RefinesOn.trans`, and zero-rollback `RefinesOn.guard_intro`.
-/

namespace LeanNative.Semantics

open LeanNative.IR
open LeanNative.IR.LNIR0

/-- Address-independent algebraic value tree denoted by a runtime `Val` in a `Heap`. -/
inductive ValTree where
  | word (ty : ScalarTy) (bits : BitVec 64)
  | imm  (tag : Nat)
  | unit
  | node (tag : Nat) (objs : List ValTree) (scalars : List (ScalarTy × BitVec 64))
  deriving Repr, DecidableEq, Inhabited

mutual
def denoteAux : Nat → Heap → Val → Option ValTree
  | _, _, .word ty bits => some (.word ty (ty.clamp bits))
  | _, _, .imm tag => some (.imm tag)
  | _, _, .unit => some .unit
  | 0, _, .ptr _ => none
  | fuel + 1, h, .ptr a => do
    let o ← h.lookup? a
    let children ← denoteListAux fuel h o.objs
    some (.node o.tag children o.scalars)

def denoteListAux : Nat → Heap → List Val → Option (List ValTree)
  | _, _, [] => some []
  | fuel, h, v :: vs => do
    let t ← denoteAux fuel h v
    let ts ← denoteListAux fuel h vs
    some (t :: ts)
end

/-- Canonical value-tree denotation of `v` in `h` (acyclic constructor DAGs have depth ≤ `h.cells.length`). -/
def denote (h : Heap) (v : Val) : Option ValTree :=
  denoteAux (h.cells.length + 1) h v

/-- Observable caller projection of `(v, h)` relative to caller-retained live root addresses `roots`:
    pairs the denoted return value tree with the liveness and value tree of every caller-held root. -/
def observe (roots : List Addr) (v : Val) (h : Heap) :
    Option ValTree × List (Addr × Bool × Option ValTree) :=
  (denote h v, roots.map fun r => (r, h.isLive r, denote h (.ptr r)))

/-- Observational equivalence over caller roots `roots` (quotient equality on `observe`;
    reflexivity, symmetry, and transitivity hold directly via `rfl`, `Eq.symm`, and `Eq.trans`). -/
def ObsEquiv (roots : List Addr) (v1 : Val) (h1 : Heap) (v2 : Val) (h2 : Heap) : Prop :=
  observe roots v1 h1 = observe roots v2 h2

/-- A postcondition `Q` is `ObsClosed roots` when it respects `ObsEquiv roots` (never inspects scratch addresses). -/
def ObsClosed (roots : List Addr) (Q : Val → Heap → Prop) : Prop :=
  ∀ v1 h1 v2 h2, ObsEquiv roots v1 h1 v2 h2 → Q v1 h1 → Q v2 h2

/-- Postcondition monotonicity of `OmniEval`. -/
theorem OmniEval.mono {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {c : Code} {Q1 Q2 : Val → Heap → Prop}
    (hEval : OmniEval prog env jps h c Q1)
    (hImp : ∀ v h', Q1 v h' → Q2 v h') :
    OmniEval prog env jps h c Q2 := by
  induction hEval generalizing Q2 with
  | ret hx hwf hQ => exact .ret hx hwf (hImp _ _ hQ)
  | letLit _ ih => exact .letLit (ih hImp)
  | letOp hArgs hOp _ ih => exact .letOp hArgs hOp (ih hImp)
  | alloc hOb hSc hAl _ ih => exact .alloc hOb hSc hAl (ih hImp)
  | reuse hSl hOb hSc hRe _ ih => exact .reuse hSl hOb hSc hRe (ih hImp)
  | rcInc hSrc hInc _ ih => exact .rcInc hSrc hInc (ih hImp)
  | rcDec hSrc hDec _ ih => exact .rcDec hSrc hDec (ih hImp)
  | callInternal hArgs hFn hBind hBody _ _ ihK =>
    exact .callInternal hArgs hFn hBind hBody (fun v hMid hMidQ => ihK v hMid hMidQ hImp)
  | callExtern hArgs hNoFn hExt _ ihK =>
    exact .callExtern hArgs hNoFn hExt (fun v hMid hMidQ => ihK v hMid hMidQ hImp)
  | cases hScrut hMatch _ ih => exact .cases hScrut hMatch (ih hImp)
  | jp _ ih => exact .jp (ih hImp)
  | jmp hArgs hJp hBind _ ih => exact .jmp hArgs hJp hBind (ih hImp)
  | guardTrue hG _ ih => exact .guardTrue hG (ih hImp)
  | guardFalse hG _ ih => exact .guardFalse hG (ih hImp)

/-- Non-vacuous seriality of external oracle calls: any satisfied extern call produces at least one outcome. -/
def ExternSerial (prog : ProgEnv) : Prop :=
  ∀ fn args h Q, prog.extCall fn args h Q → ∃ v h', Q v h'

/-- Determinism (conjunction closure) of external oracle calls. -/
def ExternDet (prog : ProgEnv) : Prop :=
  ∀ fn args h Q1 Q2,
    prog.extCall fn args h Q1 → prog.extCall fn args h Q2 →
    prog.extCall fn args h (fun v h' => Q1 v h' ∧ Q2 v h')

theorem ExternSerial.empty (decls : List Decl) :
    ExternSerial { decls := decls, extCall := fun _ _ _ _ => False } := by
  intro _ _ _ _ hF; exact False.elim hF

theorem ExternDet.empty (decls : List Decl) :
    ExternDet { decls := decls, extCall := fun _ _ _ _ => False } := by
  intro _ _ _ _ _ hF _; exact False.elim hF

/-- Non-vacuity of `OmniEval`: every valid `OmniEval` derivation witnesses at least one concrete outcome `(v, h')`. -/
theorem OmniEval.nonempty {prog : ProgEnv} (hSer : ExternSerial prog)
    {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hEval : OmniEval prog env jps h c Q) : ∃ v h', Q v h' := by
  induction hEval with
  | ret _ _ hQ => exact ⟨_, _, hQ⟩
  | letLit _ ih => exact ih
  | letOp _ _ _ ih => exact ih
  | alloc _ _ _ _ ih => exact ih
  | reuse _ _ _ _ _ ih => exact ih
  | rcInc _ _ _ ih => exact ih
  | rcDec _ _ _ ih => exact ih
  | callInternal _ _ _ _ _ ihBody ihK =>
    obtain ⟨vMid, hMid, hQmid⟩ := ihBody
    exact ihK vMid hMid hQmid
  | callExtern _ _ hExt _ ihK =>
    obtain ⟨vMid, hMid, hQmid⟩ := hSer _ _ _ _ hExt
    exact ihK vMid hMid hQmid
  | cases _ _ _ ih => exact ih
  | jp _ ih => exact ih
  | jmp _ _ _ _ ih => exact ih
  | guardTrue _ _ ih => exact ih
  | guardFalse _ _ ih => exact ih

/-- Determinism of `OmniEval`: on deterministic programs, two `OmniEval` derivations on the same
    configuration merge into a single `OmniEval` satisfying `Q1 ∧ Q2`. -/
theorem OmniEval.conj {prog : ProgEnv} (hDet : ExternDet prog)
    {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q1 Q2 : Val → Heap → Prop}
    (h1 : OmniEval prog env jps h c Q1)
    (h2 : OmniEval prog env jps h c Q2) :
    OmniEval prog env jps h c (fun v h' => Q1 v h' ∧ Q2 v h') := by
  induction h1 generalizing Q2 with
  | ret hx1 hwf1 hQ1 =>
    cases h2 with
    | ret hx2 _ hQ2 =>
      rw [hx1] at hx2; injection hx2 with hv; subst hv
      exact .ret hx1 hwf1 ⟨hQ1, hQ2⟩
  | letLit _ ih =>
    cases h2 with
    | letLit h2k => exact .letLit (ih h2k)
  | letOp hA1 hO1 _ ih =>
    cases h2 with
    | letOp hA2 hO2 h2k =>
      rw [hA1] at hA2; injection hA2 with hEqA; subst hEqA
      rw [hO1] at hO2; injection hO2 with hEqV; subst hEqV
      exact .letOp hA1 hO1 (ih h2k)
  | alloc hOb1 hSc1 hAl1 _ ih =>
    cases h2 with
    | alloc hOb2 hSc2 hAl2 h2k =>
      rw [hOb1] at hOb2; injection hOb2 with e1; subst e1
      rw [hSc1] at hSc2; injection hSc2 with e2; subst e2
      rw [hAl1] at hAl2; injection hAl2 with e3; cases e3
      exact .alloc hOb1 hSc1 hAl1 (ih h2k)
  | reuse hSl1 hOb1 hSc1 hRe1 _ ih =>
    cases h2 with
    | reuse hSl2 hOb2 hSc2 hRe2 h2k =>
      rw [hSl1] at hSl2; injection hSl2 with e0; subst e0
      rw [hOb1] at hOb2; injection hOb2 with e1; subst e1
      rw [hSc1] at hSc2; injection hSc2 with e2; subst e2
      rw [hRe1] at hRe2; injection hRe2 with e3; cases e3
      exact .reuse hSl1 hOb1 hSc1 hRe1 (ih h2k)
  | rcInc hS1 hI1 _ ih =>
    cases h2 with
    | rcInc hS2 hI2 h2k =>
      rw [hS1] at hS2; injection hS2 with e1; subst e1
      rw [hI1] at hI2; injection hI2 with e2; subst e2
      exact .rcInc hS1 hI1 (ih h2k)
  | rcDec hS1 hD1 _ ih =>
    cases h2 with
    | rcDec hS2 hD2 h2k =>
      rw [hS1] at hS2; injection hS2 with e1; subst e1
      rw [hD1] at hD2; injection hD2 with e2; subst e2
      exact .rcDec hS1 hD1 (ih h2k)
  | callInternal hA1 hF1 hB1 hBody1 _ ihBody ihK =>
    cases h2 with
    | callInternal hA2 hF2 hB2 hBody2 hK2 =>
      rw [hA1] at hA2; injection hA2 with e1; subst e1
      rw [hF1] at hF2; injection hF2 with e2; subst e2
      rw [hB1] at hB2; injection hB2 with e3; subst e3
      exact .callInternal hA1 hF1 hB1 (ihBody hBody2)
        (fun v hMid ⟨hq1, hq2⟩ => ihK v hMid hq1 (hK2 v hMid hq2))
    | callExtern _ hNoF => rw [hF1] at hNoF; exact nomatch hNoF
  | callExtern hA1 hNoF1 hExt1 _ ihK =>
    cases h2 with
    | callInternal _ hF2 => rw [hNoF1] at hF2; exact nomatch hF2
    | callExtern hA2 _ hExt2 hK2 =>
      rw [hA1] at hA2; injection hA2 with e1; subst e1
      exact .callExtern hA1 hNoF1 (hDet _ _ _ _ _ hExt1 hExt2)
        (fun v hMid ⟨hq1, hq2⟩ => ihK v hMid hq1 (hK2 v hMid hq2))
  | cases hSc1 hM1 _ ih =>
    cases h2 with
    | cases hSc2 hM2 h2b =>
      rw [hSc1] at hSc2; injection hSc2 with e1; subst e1
      rw [hM1] at hM2; injection hM2 with e2; cases e2
      exact .cases hSc1 hM1 (ih h2b)
  | jp _ ih =>
    cases h2 with
    | jp h2k => exact .jp (ih h2k)
  | jmp hA1 hJ1 hB1 _ ih =>
    cases h2 with
    | jmp hA2 hJ2 hB2 h2b =>
      rw [hA1] at hA2; injection hA2 with e1; subst e1
      rw [hJ1] at hJ2; injection hJ2 with e2; cases e2
      rw [hB1] at hB2; injection hB2 with e3; subst e3
      exact .jmp hA1 hJ1 hB1 (ih h2b)
  | guardTrue hG1 _ ih =>
    cases h2 with
    | guardTrue _ h2f => exact .guardTrue hG1 (ih h2f)
    | guardFalse hG2 _ => rw [hG1] at hG2; exact nomatch hG2
  | guardFalse hG1 _ ih =>
    cases h2 with
    | guardTrue hG2 _ => rw [hG1] at hG2; exact nomatch hG2
    | guardFalse _ h2r => exact .guardFalse hG1 (ih h2r)

/-- Observational forward refinement on `Admitted` configurations (`roots`, `env`, `h`). -/
def RefinesOn (progRef progOpt : ProgEnv)
    (Admitted : List Addr → VarEnv → Heap → Prop)
    (cRef cOpt : Code) : Prop :=
  ∀ roots env h Q,
    Admitted roots env h →
    ObsClosed roots Q →
    OmniEval progRef env [] h cRef Q →
    OmniEval progOpt env [] h cOpt Q

/-- Two-way observational equivalence on `Admitted` configurations. -/
def EquivOn (progRef progOpt : ProgEnv)
    (Admitted : List Addr → VarEnv → Heap → Prop)
    (cRef cOpt : Code) : Prop :=
  RefinesOn progRef progOpt Admitted cRef cOpt ∧
  RefinesOn progOpt progRef Admitted cOpt cRef

/-- Satisfaction of an intermediate relational specification `Phi` on `Admitted` inputs (`c |= Phi`). -/
def SatisfiesOn (prog : ProgEnv)
    (Admitted : List Addr → VarEnv → Heap → Prop)
    (c : Code) (Phi : VarEnv → Heap → Val → Heap → Prop) : Prop :=
  ∀ roots env h, Admitted roots env h → OmniEval prog env [] h c (Phi env h)

theorem RefinesOn.refl (prog : ProgEnv) (Admitted : List Addr → VarEnv → Heap → Prop) (c : Code) :
    RefinesOn prog prog Admitted c c :=
  fun _ _ _ _ _ _ hEval => hEval

/-- Sequential pass composition (`Inline -> Unbox -> Perceus -> Peephole`) composes directly by `RefinesOn.trans`! -/
theorem RefinesOn.trans {p1 p2 p3 : ProgEnv}
    {Admitted : List Addr → VarEnv → Heap → Prop}
    {c1 c2 c3 : Code}
    (h12 : RefinesOn p1 p2 Admitted c1 c2)
    (h23 : RefinesOn p2 p3 Admitted c2 c3) :
    RefinesOn p1 p3 Admitted c1 c3 :=
  fun roots env h Q hAdm hObs hEval => h23 roots env h Q hAdm hObs (h12 roots env h Q hAdm hObs hEval)

/-- Zero-rollback pre-mutation guard introduction (`RefinesOn.guard_intro`):
    when `evalGuard cond env h` is safe (`isSome`) on `Admitted` inputs, guarding a fast path `fast`
    with fallback `ref` requires zero rollback on `false` and hands `evalGuard cond env h = some true`
    directly to the fast-path refinement proof! -/
theorem RefinesOn.guard_intro
    {prog : ProgEnv} {Admitted : List Addr → VarEnv → Heap → Prop}
    {cond : GuardCond} {fast ref : Code}
    (hSafe : ∀ roots env h, Admitted roots env h → (evalGuard cond env h).isSome = true)
    (hFast : RefinesOn prog prog
      (fun roots env h => Admitted roots env h ∧ evalGuard cond env h = some true) ref fast) :
    RefinesOn prog prog Admitted ref (.guard cond fast ref) := by
  intro roots env h Q hAdm hObs hEval
  have hs := hSafe roots env h hAdm
  cases hg : evalGuard cond env h with
  | none => rw [hg] at hs; exact nomatch hs
  | some b =>
    cases b with
    | true => exact .guardTrue hg (hFast roots env h Q ⟨hAdm, hg⟩ hObs hEval)
    | false => exact .guardFalse hg hEval

/-- Cross-environment `RefinesOn.guard_intro_general` when `progRef` and `progOpt` also evolve across passes. -/
theorem RefinesOn.guard_intro_general
    {progRef progOpt : ProgEnv} {Admitted : List Addr → VarEnv → Heap → Prop}
    {cond : GuardCond} {fast ref refFallback : Code}
    (hSafe : ∀ roots env h, Admitted roots env h → (evalGuard cond env h).isSome = true)
    (hFast : RefinesOn progRef progOpt
      (fun roots env h => Admitted roots env h ∧ evalGuard cond env h = some true) ref fast)
    (hFall : RefinesOn progRef progOpt
      (fun roots env h => Admitted roots env h ∧ evalGuard cond env h = some false) ref refFallback) :
    RefinesOn progRef progOpt Admitted ref (.guard cond fast refFallback) := by
  intro roots env h Q hAdm hObs hEval
  have hs := hSafe roots env h hAdm
  cases hg : evalGuard cond env h with
  | none => rw [hg] at hs; exact nomatch hs
  | some b =>
    cases b with
    | true => exact .guardTrue hg (hFast roots env h Q ⟨hAdm, hg⟩ hObs hEval)
    | false => exact .guardFalse hg (hFall roots env h Q ⟨hAdm, hg⟩ hObs hEval)

end LeanNative.Semantics
