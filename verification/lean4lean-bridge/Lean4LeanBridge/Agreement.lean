import Lean4LeanBridge.MirroredModel
import Lean4Lean.Theory.VExpr
import Lean4Lean.Theory.VLevel

/-!
# Wave 4B: `ExprDenote` and `Lean4Lean.VExpr` structural translation

The 114 audited theorems cover translation, de Bruijn operations, application spines
and supporting lemmas. They do not prove evaluator equivalence for `evalKernelExpr`.

- **Structural translation (`toVExpr`)**: embeds the `ExprDenote` first-order fragment into
  `Lean4Lean.VExpr`; `mdata` is erased, `letE` is beta-erased by `VExpr.inst`, and the
  unsupported kernel constructs fail closed to `none`.
- **Spine agreement**: `unfoldApps` (source-order argument list) translates to `vAppN`
  over the translated head and arguments.
- **Level agreement**: value-type level lists translate through `VLevel.ofLevel` to lists
  that are `WF` at the parameter count, with `VLevel.eval`/`VLevel.inst`/`VLevel.WF`
  producing the upstream level discipline used by `Lean4Lean.Theory.VExpr`.
- **Local operations**: lookup, value-type tests and individual `VExpr` operations.
-/

namespace Lean4LeanBridge

open Lean Lean4Lean
open LeanNative.Semantics.ExprDenote

/-! ## Value-type level parameters -/

/-- The three first-order value types `ExprDenote` recognises (`UInt64`, `UInt32`, `Bool`). -/
def valueTypeNames : List Name := [`UInt64, `UInt32, `Bool]

theorem valueTypeNames_nodup : valueTypeNames.Nodup := by decide

theorem valueTypeNames_length : valueTypeNames.length = 3 := rfl

/-- `VExpr`-level translation of a `Lean.Level` over `valueTypeNames`. Total: an unresolvable
    level (an unbound parameter or metavariable) fails closed to `.zero`. -/
def toVLevel (u : Lean.Level) : VLevel :=
  (VLevel.ofLevel valueTypeNames u).getD .zero

/-- `VExpr`-level translation of a level list over `valueTypeNames`, preserving order.
    Fails closed to `none` (rather than reinterpreting a level) if any level cannot be
    translated. -/
def toVLevels (us : List Lean.Level) : Option (List VLevel) :=
  us.mapM (VLevel.ofLevel valueTypeNames)

/-! ## Structural translation `Lean.Expr → Option VExpr` -/

/-- Translate a `Lean.Expr` in the `ExprDenote` first-order fragment to a `Lean4Lean.VExpr`.
    `mdata` is erased, `letE` is beta-erased into `VExpr.inst` (the upstream `ofExpr` rule),
    lambda binders are kept, and literals / projections / free variables / sorts fail closed
    to `none` (the evaluator's canonical spines never contain them). -/
def toVExpr : Lean.Expr → Option VExpr
  | .bvar i => some (VExpr.bvar i)
  | .const c us => (toVLevels us).map (fun vs => VExpr.const c vs)
  | .app f a =>
    (toVExpr f).bind fun fv => (toVExpr a).bind fun av => some (VExpr.app fv av)
  | .lam _ ty body _ =>
    (toVExpr ty).bind fun tv => (toVExpr body).bind fun bv => some (VExpr.lam tv bv)
  | .forallE _ ty body _ =>
    (toVExpr ty).bind fun tv => (toVExpr body).bind fun bv => some (VExpr.forallE tv bv)
  | .mdata _ e => toVExpr e
  | .letE _ _ val body _ =>
    (toVExpr val).bind fun vv => (toVExpr body).bind fun bv => some (bv.inst vv)
  | .sort _ => none
  | .lit _ => none
  | .proj _ _ _ => none
  | .mvar _ => none
  | .fvar _ => none

/-! ## `VExpr` application spines -/

/-- `VExpr` application spine in source order, the analogue of `unfoldApps`' argument list. -/
def vAppN : VExpr → List VExpr → VExpr
  | e, [] => e
  | e, a :: as => vAppN (.app e a) as

theorem vAppN_nil (e : VExpr) : vAppN e [] = e := rfl

theorem vAppN_cons (e a : VExpr) (as : List VExpr) :
    vAppN e (a :: as) = vAppN (.app e a) as := rfl

theorem vAppN_append (e : VExpr) (as bs : List VExpr) :
    vAppN e (as ++ bs) = vAppN (vAppN e as) bs := by
  induction as generalizing e with
  | nil => rfl
  | cons a as ih => simp [vAppN, ih]

/-! ## Level translation agreement -/

theorem toVLevel_ofLevel {u : Lean.Level} {v : VLevel}
    (h : VLevel.ofLevel valueTypeNames u = some v) : toVLevel u = v := by
  unfold toVLevel
  rw [h]
  rfl

theorem toVLevels_ofLevel {us : List Lean.Level} {vs : List VLevel}
    (h : us.mapM (VLevel.ofLevel valueTypeNames) = some vs) : toVLevels us = some vs := by
  unfold toVLevels; exact h

theorem toVLevels_none_of_none {us : List Lean.Level}
    (h : us.mapM (VLevel.ofLevel valueTypeNames) = none) : toVLevels us = none := by
  unfold toVLevels; exact h

theorem toVLevels_length {us : List Lean.Level} {vs : List VLevel}
    (h : us.mapM (VLevel.ofLevel valueTypeNames) = some vs) : vs.length = us.length := by
  induction us generalizing vs with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    rfl
  | cons u us ih =>
    rw [List.mapM_cons] at h
    simp only [bind, Option.bind] at h
    cases hu : VLevel.ofLevel valueTypeNames u with
    | none => rw [hu] at h; simp at h
    | some v =>
      rw [hu] at h
      cases hrest : us.mapM (VLevel.ofLevel valueTypeNames) with
      | none => rw [hrest] at h; simp at h
      | some vs' =>
        rw [hrest] at h
        simp only [pure, Option.some.injEq] at h
        subst h
        simp [ih hrest]

theorem toVLevels_wf {us : List Lean.Level} {vs : List VLevel}
    (h : us.mapM (VLevel.ofLevel valueTypeNames) = some vs) :
    ∀ v ∈ vs, v.WF valueTypeNames.length := by
  intro v hv
  have h' := VLevel.WF.of_mapM_ofLevel (Us := valueTypeNames) h v hv
  rw [valueTypeNames_length] at h'
  exact h'

theorem toVLevel_zero : toVLevel .zero = .zero := rfl

theorem toVLevel_succ {u : Lean.Level} {v : VLevel}
    (h : VLevel.ofLevel valueTypeNames u = some v) :
    toVLevel (.succ u) = VLevel.succ v := by
  unfold toVLevel
  have h' : VLevel.ofLevel valueTypeNames (Lean.Level.succ u) = some (VLevel.succ v) := by
    simp [VLevel.ofLevel, h]
  rw [h']
  simp

theorem toVLevels_nil : toVLevels [] = some [] := rfl

theorem toVLevels_cons {u : Lean.Level} {us : List Lean.Level} {v : VLevel} {vs : List VLevel}
    (hu : VLevel.ofLevel valueTypeNames u = some v)
    (hus : us.mapM (VLevel.ofLevel valueTypeNames) = some vs) :
    toVLevels (u :: us) = some (v :: vs) := by
  unfold toVLevels
  rw [List.mapM_cons, hu]
  simp [Option.bind, hus]

theorem toVLevels_u64_wf :
    ([.zero]).mapM (VLevel.ofLevel valueTypeNames) = some [.zero] := rfl

theorem toVLevel_ofLevel_zero :
    VLevel.ofLevel valueTypeNames (Lean.Level.succ Lean.Level.zero) = some (VLevel.succ VLevel.zero) := rfl

theorem toVLevel_ofLevel_one :
    VLevel.ofLevel valueTypeNames (Lean.Level.succ (Lean.Level.succ Lean.Level.zero)) =
      some (VLevel.succ (VLevel.succ VLevel.zero)) := rfl

/-! ## One-step translation equations for `toVExpr` -/

theorem toVExpr_const_nil (c : Name) : toVExpr (.const c []) = some (VExpr.const c []) := by
  simp only [toVExpr, toVLevels_nil, Option.map_some]

theorem toVExpr_bvar (i : Nat) : toVExpr (.bvar i) = some (VExpr.bvar i) := rfl

theorem toVExpr_app_eq (f a : Lean.Expr) :
    toVExpr (.app f a) =
      (toVExpr f).bind fun fv => (toVExpr a).bind fun av => some (VExpr.app fv av) := rfl

theorem toVExpr_lam_eq (n : Name) (ty body : Lean.Expr) (bi : BinderInfo) :
    toVExpr (.lam n ty body bi) =
      (toVExpr ty).bind fun tv => (toVExpr body).bind fun bv => some (VExpr.lam tv bv) := rfl

theorem toVExpr_forallE_eq (n : Name) (ty body : Lean.Expr) (bi : BinderInfo) :
    toVExpr (.forallE n ty body bi) =
      (toVExpr ty).bind fun tv => (toVExpr body).bind fun bv => some (VExpr.forallE tv bv) := rfl

theorem toVExpr_mdata (d : Lean.MData) (e : Lean.Expr) : toVExpr (.mdata d e) = toVExpr e := rfl

theorem toVExpr_letE_eq (n : Name) (ty val body : Lean.Expr) (nd : Bool) :
    toVExpr (.letE n ty val body nd) =
      (toVExpr val).bind fun vv => (toVExpr body).bind fun bv => some (bv.inst vv) := rfl

theorem toVExpr_true : toVExpr (.const `Bool.true []) = some (VExpr.const `Bool.true []) := by
  simp only [toVExpr, toVLevels_nil, Option.map_some]

theorem toVExpr_false : toVExpr (.const `Bool.false []) = some (VExpr.const `Bool.false []) := by
  simp only [toVExpr, toVLevels_nil, Option.map_some]

theorem toVExpr_sort (u : Lean.Level) : toVExpr (.sort u) = none := rfl
theorem toVExpr_lit (l : Lean.Literal) : toVExpr (.lit l) = none := rfl
theorem toVExpr_proj (s : Name) (i : Nat) (e : Lean.Expr) : toVExpr (.proj s i e) = none := rfl
theorem toVExpr_mvar (m : Lean.MVarId) : toVExpr (.mvar m) = none := rfl
theorem toVExpr_fvar (f : Lean.FVarId) : toVExpr (.fvar f) = none := rfl

theorem toVExpr_isSome_of_ne_none (e : Lean.Expr) (h : toVExpr e ≠ none) :
    ∃ v, toVExpr e = some v := by
  cases hv : toVExpr e with
  | none => exact absurd hv h
  | some v => exact ⟨v, rfl⟩

theorem toVExpr_some_of_const {c : Name} {us : List Lean.Level} {v : VExpr}
    (h : toVExpr (.const c us) = some v) :
    ∃ vs, us.mapM (VLevel.ofLevel valueTypeNames) = some vs ∧ v = VExpr.const c vs := by
  simp only [toVExpr, Option.map_eq_some_iff] at h
  obtain ⟨vs, hvs, rfl⟩ := h
  exact ⟨vs, hvs, rfl⟩

theorem toVExpr_const_ofLevels {c : Name} {us : List Lean.Level} {vs : List VLevel}
    (h : us.mapM (VLevel.ofLevel valueTypeNames) = some vs) :
    toVExpr (.const c us) = some (VExpr.const c vs) := by
  simp only [toVExpr, toVLevels, h, Option.map_some]

theorem toVExpr_lam_telescope (ty0 ty1 body : Lean.Expr) (bi0 bi1 : BinderInfo) :
    toVExpr (.lam `a0 ty0 (.lam `a1 ty1 body bi1) bi0) =
      (toVExpr ty0).bind fun t0 => (toVExpr ty1).bind fun t1 =>
        (toVExpr body).bind fun b => some (VExpr.lam t0 (VExpr.lam t1 b)) := by
  simp only [toVExpr, Option.bind]
  cases h0 : toVExpr ty0 with
  | none => simp
  | some t0 =>
    cases h1 : toVExpr ty1 with
    | none => simp
    | some t1 =>
      cases h2 : toVExpr body with
      | none => simp
      | some b =>
        simp

/-! ## `unfoldApps` ↔ `vAppN` agreement -/

/-- Fold a translated argument list into a `VExpr` application spine. -/
def foldApp : Option VExpr → List VExpr → Option VExpr
  | none, _ => none
  | some g, [] => some g
  | some g, av :: avs => foldApp (some (VExpr.app g av)) avs

theorem foldApp_eq_vAppN (g : VExpr) (avs : List VExpr) :
    foldApp (some g) avs = some (vAppN g avs) := by
  induction avs generalizing g with
  | nil => rfl
  | cons av avs ih => simp [foldApp, vAppN, ih]

theorem foldApp_none (avs : List VExpr) : foldApp none avs = none := by
  cases avs <;> rfl

theorem toVExpr_fold_app (f a : Lean.Expr) (fv av : VExpr)
    (hf : toVExpr f = some fv) (ha : toVExpr a = some av) :
    toVExpr (.app f a) = some (VExpr.app fv av) := by
  rw [toVExpr_app_eq, hf, ha]
  rfl

/-- Translate the argument list accumulated by `unfoldApps` to a `vAppN` spine, given the
    translated head. -/
def translateSpine (fv : VExpr) (as : List Lean.Expr) : Option VExpr :=
  (as.mapM toVExpr).map (fun avs => vAppN fv avs)

/-- `unfoldApps` with a non-empty accumulator is the `acc = []` result with the accumulator
    appended after the spine it already collected (source order). -/
theorem unfoldApps_acc (e : Lean.Expr) (acc : List Lean.Expr) :
    unfoldApps e acc = let p := unfoldApps e []; (p.1, p.2 ++ acc) := by
  induction e generalizing acc with
  | app f a ihf iha =>
    rw [unfoldApps, ihf (a :: acc), unfoldApps, ihf [a]]
    cases unfoldApps f [] with
    | mk hd as => simp [List.append_assoc]
  | bvar i => rfl
  | const c us => rfl
  | lam n ty body bi => rfl
  | forallE n ty body bi => rfl
  | mdata d inner ih => simp [unfoldApps]
  | letE n ty val body nd => rfl
  | sort u => rfl
  | lit l => rfl
  | proj s i e => rfl
  | mvar m => rfl
  | fvar f => rfl

/-- Head/argument spine agreement: the translation of an application spine is the translated
    head applied to translated arguments in source order. -/
theorem toVExpr_spine : ∀ (e : Lean.Expr) (v : VExpr), toVExpr e = some v →
    ∀ (hd : Lean.Expr) (as : List Lean.Expr), unfoldApps e [] = (hd, as) →
      ∃ vh vas, toVExpr hd = some vh ∧ as.mapM toVExpr = some vas ∧ v = vAppN vh vas := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro v h hd as hu
    have hu' : unfoldApps f [a] = (hd, as) := hu
    rw [unfoldApps_acc] at hu'
    rw [toVExpr_app_eq] at h
    simp only [Option.bind] at h
    cases hft : toVExpr f with
    | none => rw [hft] at h; simp at h
    | some fv =>
      rw [hft] at h
      cases hat : toVExpr a with
      | none => rw [hat] at h; simp at h
      | some av =>
        rw [hat] at h; simp only [Option.some.injEq] at h
        subst h
        cases hf0 : unfoldApps f [] with
        | mk hd0 as0 =>
          rw [hf0] at hu'
          simp only at hu'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu'
          obtain ⟨vh, vas0, hvh, hvas0, hveq⟩ := ihf fv hft hd0 as0 hf0
          refine ⟨vh, vas0 ++ [av], hvh, ?_, ?_⟩
          · rw [List.mapM_append]
            simp [List.mapM_cons, List.mapM_nil, hat, hvas0]
          · rw [vAppN_append, ← hveq]
            simp [vAppN]
  | bvar i =>
    intro v h hd as hu
    simp only [unfoldApps] at hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
    simp only [toVExpr, Option.some.injEq] at h
    subst h
    exact ⟨VExpr.bvar i, [], rfl, rfl, rfl⟩
  | const c us =>
    intro v h hd as hu
    simp only [unfoldApps] at hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
    obtain ⟨vs, hvs, rfl⟩ := toVExpr_some_of_const h
    exact ⟨VExpr.const c vs, [], toVExpr_const_ofLevels hvs, rfl, rfl⟩
  | lam n ty body bi =>
    intro v h hd as hu
    simp only [unfoldApps] at hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
    rw [toVExpr_lam_eq] at h
    simp only [Option.bind] at h
    cases ht : toVExpr ty with
    | none => rw [ht] at h; simp at h
    | some tv =>
      rw [ht] at h
      cases hb : toVExpr body with
      | none => rw [hb] at h; simp at h
      | some bv =>
        rw [hb] at h; simp only [Option.some.injEq] at h
        subst h
        exact ⟨VExpr.lam tv bv, [], by rw [toVExpr_lam_eq, ht, hb]; rfl, rfl, rfl⟩
  | forallE n ty body bi =>
    intro v h hd as hu
    simp only [unfoldApps] at hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
    rw [toVExpr_forallE_eq] at h
    simp only [Option.bind] at h
    cases ht : toVExpr ty with
    | none => rw [ht] at h; simp at h
    | some tv =>
      rw [ht] at h
      cases hb : toVExpr body with
      | none => rw [hb] at h; simp at h
      | some bv =>
        rw [hb] at h; simp only [Option.some.injEq] at h
        subst h
        exact ⟨VExpr.forallE tv bv, [], by rw [toVExpr_forallE_eq, ht, hb]; rfl, rfl, rfl⟩
  | mdata d inner =>
    intro v h hd as hu
    simp only [unfoldApps] at hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
    exact ⟨v, [], h, rfl, rfl⟩
  | letE n ty val body nd =>
    intro v h hd as hu
    simp only [unfoldApps] at hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
    rw [toVExpr_letE_eq] at h
    simp only [Option.bind] at h
    cases hv : toVExpr val with
    | none => rw [hv] at h; simp at h
    | some vv =>
      rw [hv] at h
      cases hb : toVExpr body with
      | none => rw [hb] at h; simp at h
      | some bv =>
        rw [hb] at h; simp only [Option.some.injEq] at h
        subst h
        exact ⟨bv.inst vv, [], by rw [toVExpr_letE_eq, hv, hb]; rfl, rfl, rfl⟩
  | sort u =>
    intro v h _ _ _
    exact absurd h (by simp [toVExpr])
  | lit l =>
    intro v h _ _ _
    exact absurd h (by simp [toVExpr])
  | proj s i e =>
    intro v h _ _ _
    exact absurd h (by simp [toVExpr])
  | mvar m =>
    intro v h _ _ _
    exact absurd h (by simp [toVExpr])
  | fvar fv =>
    intro v h _ _ _
    exact absurd h (by simp [toVExpr])

/-! ## `lookup` agreement -/

theorem lookup_nil (n : Name) : lookup [] n = none := rfl

theorem lookup_none_of_forall_ne (env : List (Name × Lean.Expr)) (n : Name)
    (h : ∀ p ∈ env, p.1 ≠ n) : lookup env n = none := by
  induction env with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    have hk : k ≠ n := h (k, v) (by simp)
    have hk' : decide (k = n) = false := by simp [hk]
    simp only [lookup, hk']
    exact ih (fun q hq => h q (by simp [hq]))

theorem lookup_head (n : Name) (v : Lean.Expr) (rest : List (Name × Lean.Expr)) :
    lookup ((n, v) :: rest) n = some v := by
  simp [lookup]

theorem lookup_cons_ne (n k : Name) (v : Lean.Expr) (rest : List (Name × Lean.Expr))
    (h : k ≠ n) : lookup ((k, v) :: rest) n = lookup rest n := by
  have hk' : decide (k = n) = false := by simp [h]
  simp [lookup, hk']

/-! ## Value-type predicate agreement -/

theorem valMatchesTypeExpr_const_nil_iff (ty : Lean.Expr) (v : ExprVal) :
    valMatchesTypeExpr ty v = true ↔
      (ty = .const `UInt64 .nil ∧ ∃ x, v = .u64 x) ∨
      (ty = .const `UInt32 .nil ∧ ∃ x, v = .u32 x) ∨
      (ty = .const `Bool .nil ∧ ∃ b, v = .bool b) := by
  cases ty with
  | const c us =>
    cases us with
    | nil =>
      cases v with
      | u64 x => simp only [valMatchesTypeExpr]; split <;> simp_all
      | u32 x => simp only [valMatchesTypeExpr]; split <;> simp_all
      | bool b => simp only [valMatchesTypeExpr]; split <;> simp_all
    | cons _ _ =>
      cases v <;> simp_all [valMatchesTypeExpr]
  | _ => cases v <;> simp [valMatchesTypeExpr]

theorem valMatchesTypeExpr_u64_eq (x : UInt64) :
    valMatchesTypeExpr (.const `UInt64 .nil) (.u64 x) = true := rfl

theorem valMatchesTypeExpr_u32_eq (x : UInt32) :
    valMatchesTypeExpr (.const `UInt32 .nil) (.u32 x) = true := rfl

theorem valMatchesTypeExpr_bool_eq (b : Bool) :
    valMatchesTypeExpr (.const `Bool .nil) (.bool b) = true := rfl

theorem isSupportedValueType_const (c : Name) :
    isSupportedValueType (.const c []) = decide (c = `UInt64 ∨ c = `UInt32 ∨ c = `Bool) := by
  simp only [isSupportedValueType]
  split <;> simp_all

theorem isSupportedValueType_u64_eq : isSupportedValueType (.const `UInt64 .nil) = true := rfl
theorem isSupportedValueType_u32_eq : isSupportedValueType (.const `UInt32 .nil) = true := rfl
theorem isSupportedValueType_bool_eq : isSupportedValueType (.const `Bool .nil) = true := rfl

theorem isSupportedValueType_iff (ty : Lean.Expr) :
    isSupportedValueType ty = true ↔
      ty = .const `UInt64 .nil ∨ ty = .const `UInt32 .nil ∨ ty = .const `Bool .nil := by
  cases ty with
  | const c us =>
    cases us with
    | nil => simp only [isSupportedValueType]; split <;> simp_all
    | cons _ _ => simp [isSupportedValueType]
  | _ => simp [isSupportedValueType]

/-- Every value recognised by `valMatchesTypeExpr` has a supported result type. -/
theorem exprVal_isSupportedType_some (ty : Lean.Expr) (v : ExprVal)
    (h : valMatchesTypeExpr ty v = true) : isSupportedValueType ty = true := by
  have hv := (valMatchesTypeExpr_const_nil_iff ty v).1 h
  rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

theorem exprVal_cases (v : ExprVal) :
    (∃ x, v = .u64 x) ∨ (∃ x, v = .u32 x) ∨ (∃ b, v = .bool b) := by
  cases v with
  | u64 x => exact Or.inl ⟨x, rfl⟩
  | u32 x => exact Or.inr (Or.inl ⟨x, rfl⟩)
  | bool b => exact Or.inr (Or.inr ⟨b, rfl⟩)

theorem exprVal_u64_ne_bool (x : UInt64) (b : Bool) : ExprVal.u64 x ≠ ExprVal.bool b := by
  intro h; cases h

theorem exprVal_u32_ne_bool (x : UInt32) (b : Bool) : ExprVal.u32 x ≠ ExprVal.bool b := by
  intro h; cases h

theorem exprVal_u64_ne_u32 (x : UInt64) (y : UInt32) : ExprVal.u64 x ≠ ExprVal.u32 y := by
  intro h; cases h

/-! ## `VExpr` operations on translated terms -/

theorem vexpr_inst_closedN_eq {e : VExpr} {k : Nat} {a : VExpr}
    (he : e.ClosedN k) : e.inst a (k + 1) = e :=
  VExpr.ClosedN.instN_eq (j := k + 1) he (Nat.le_succ k)

theorem vexpr_liftN_zero (e : VExpr) (k : Nat) : e.liftN 0 k = e :=
  VExpr.liftN_zero e k

theorem vexpr_liftN_liftN (e : VExpr) (n₁ n₂ : Nat) : (e.liftN n₁).liftN n₂ = e.liftN (n₁ + n₂) :=
  VExpr.liftN_liftN e n₁ n₂

theorem vexpr_inst_lift (e a : VExpr) : e.lift.inst a = e :=
  VExpr.inst_lift e a

theorem vexpr_inst_liftN (e a : VExpr) {k : Nat} : (e.liftN 1 k).inst a k = e :=
  VExpr.inst_liftN e a

theorem vexpr_inst_liftN_plus (e a : VExpr) {n k : Nat} :
    (e.liftN (n + 1) k).inst a k = e.liftN n k :=
  VExpr.inst_liftN' e a

theorem vexpr_inst_liftN_bvar (e : VExpr) (k : Nat) :
    (e.liftN 1 (k + 1)).inst (.bvar 0) k = e :=
  VExpr.inst_liftN_bvar e k

theorem vexpr_instL_instL {e : VExpr} (ls ls' : List VLevel) :
    (e.instL ls').instL ls = e.instL (ls'.map (VLevel.inst ls)) :=
  VExpr.instL_instL (e := e)

theorem vexpr_instL_liftN (e : VExpr) (ls : List VLevel) (n k : Nat) :
    (e.liftN n k).instL ls = (e.instL ls).liftN n k :=
  VExpr.instL_liftN (e := e)

theorem vexpr_closedN_liftN (e : VExpr) {k n j : Nat} (h : e.ClosedN k) :
    (e.liftN n j).ClosedN (k + n) :=
  VExpr.ClosedN.liftN (e := e) h

theorem vexpr_closedN_mono (e : VExpr) {k k' : Nat} (h : k ≤ k') (hc : e.ClosedN k) :
    e.ClosedN k' :=
  VExpr.ClosedN.mono h hc

theorem vexpr_closedN_instL (e : VExpr) {k : Nat} {ls : List VLevel} (h : e.ClosedN k) :
    (e.instL ls).ClosedN k :=
  VExpr.ClosedN.instL (e := e) h

theorem vexpr_closedN_inst (e e₂ : VExpr) {k : Nat}
    (h1 : e.ClosedN (k + 1)) (h2 : e₂.ClosedN k) : (e.inst e₂).ClosedN k :=
  VExpr.ClosedN.inst (e := e) (e2 := e₂) h1 h2

theorem vexpr_closedN_default (k : Nat) : (default : VExpr).ClosedN k :=
  VExpr.ClosedN.default

theorem vexpr_insts_nil (e : VExpr) : e.insts [] = e := VExpr.insts_nil e

theorem vexpr_insts_cons (e a : VExpr) (as : List VExpr) :
    e.insts (a :: as) = (e.insts as).inst a := VExpr.insts_cons e a as

theorem vexpr_insts_append (e : VExpr) (as bs : List VExpr) :
    e.insts (as ++ bs) = (e.insts bs).insts as := VExpr.insts_append e as bs

theorem vexpr_liftN_default (n k : Nat) : (default : VExpr).liftN n k = default :=
  VExpr.liftN_default n k

theorem vexpr_inst_default (e : VExpr) (k : Nat) : (default : VExpr).inst e k = default :=
  VExpr.inst_default

theorem vexpr_instL_default (ls : List VLevel) : (default : VExpr).instL ls = default :=
  VExpr.instL_default

theorem vexpr_instL_id (e : VExpr) (U : Nat) (h : e.LevelWF U) :
    e.instL (VLevel.params U) = e :=
  VExpr.LevelWF.instL_id h

theorem vexpr_levelWF_liftN (e : VExpr) (n k : Nat) (U : Nat) :
    (e.liftN n k).LevelWF U ↔ e.LevelWF U :=
  VExpr.levelWF_liftN

theorem vexpr_levelWF_instL (e : VExpr) (ls : List VLevel) (U : Nat)
    (h : ∀ l ∈ ls, l.WF U) : (e.instL ls).LevelWF U :=
  VExpr.LevelWF.instL (e := e) h

theorem vexpr_closedN_instL_rev (e : VExpr) {k : Nat} {ls : List VLevel}
    (h : (e.instL ls).ClosedN k) : e.ClosedN k :=
  VExpr.ClosedN.instL_rev h

/-! ## `VLevel` evaluation discipline -/

theorem vlevel_eval_zero (ns : List Nat) : VLevel.eval ns .zero = 0 := rfl

theorem vlevel_eval_param (ns : List Nat) (i : Nat) :
    VLevel.eval ns (.param i) = ns.getD i 0 := rfl

theorem vlevel_eval_succ (ns : List Nat) (v : VLevel) :
    VLevel.eval ns (.succ v) = VLevel.eval ns v + 1 := rfl

theorem vlevel_eval_max (ns : List Nat) (a b : VLevel) :
    VLevel.eval ns (.max a b) = max (VLevel.eval ns a) (VLevel.eval ns b) := rfl

theorem vlevel_eval_imax (ns : List Nat) (a b : VLevel) :
    VLevel.eval ns (.imax a b) = Lean.Nat.imax (VLevel.eval ns a) (VLevel.eval ns b) := rfl

theorem vlevel_eval_inst (l : VLevel) (ls : List VLevel) (ns : List Nat) :
    VLevel.eval ns (l.inst ls) = VLevel.eval (ls.map (VLevel.eval ns)) l :=
  VLevel.eval_inst

theorem vlevel_inst_id {u : Nat} {l : VLevel} (h : l.WF u) :
    l.inst (VLevel.params u) = l :=
  VLevel.inst_id h

theorem vlevel_inst_inst {l : VLevel} (ls ls' : List VLevel) :
    (l.inst ls).inst ls' = l.inst (ls.map (VLevel.inst ls')) :=
  VLevel.inst_inst

theorem vlevel_params_length (n : Nat) : (VLevel.params n).length = n :=
  VLevel.params_length

theorem vlevel_wf_mono {n m : Nat} {l : VLevel} (h : n ≤ m) (hl : l.WF n) : l.WF m :=
  VLevel.WF.mono h hl

theorem vlevel_wf_inst {l : VLevel} {ls : List VLevel} {n : Nat}
    (H : ∀ x ∈ ls, x.WF n) : (l.inst ls).WF n :=
  VLevel.WF.inst (l := l) H

theorem vlevel_ofLevel_zero :
    VLevel.ofLevel valueTypeNames (Lean.Level.zero) = some VLevel.zero := rfl

theorem vlevel_ofLevel_mvar (mv : LMVarId) :
    VLevel.ofLevel valueTypeNames (Lean.Level.mvar mv) = none := rfl

theorem vlevel_eval_nil_zero : VLevel.eval [] VLevel.zero = 0 := rfl

theorem vlevel_eval_nil_succ (v : VLevel) :
    VLevel.eval [] (.succ v) = VLevel.eval [] v + 1 := rfl

/-! ## `VExpr` canonical value constants -/

/-- The `VExpr` constant that denotes `UInt64`. -/
def vUInt64 : VExpr := .const `UInt64 []
def vUInt32 : VExpr := .const `UInt32 []
def vBool : VExpr := .const `Bool []

theorem toVExpr_u64_ty : toVExpr (.const `UInt64 []) = some vUInt64 := rfl
theorem toVExpr_u32_ty : toVExpr (.const `UInt32 []) = some vUInt32 := rfl
theorem toVExpr_bool_ty : toVExpr (.const `Bool []) = some vBool := rfl

theorem vBool_closed : vBool.ClosedN 0 := trivial
theorem vUInt64_closed : vUInt64.ClosedN 0 := trivial
theorem vUInt32_closed : vUInt32.ClosedN 0 := trivial

theorem vBool_ne_uInt64 : vBool ≠ vUInt64 := by
  intro h
  have h' := congrArg (fun x => match x with | .const n _ => n | _ => Name.anonymous) h
  exact absurd h' (by decide)

theorem vBool_ne_uInt32 : vBool ≠ vUInt32 := by
  intro h
  have h' := congrArg (fun x => match x with | .const n _ => n | _ => Name.anonymous) h
  exact absurd h' (by decide)

theorem vUInt64_ne_vUInt32 : vUInt64 ≠ vUInt32 := by
  intro h
  have h' := congrArg (fun x => match x with | .const n _ => n | _ => Name.anonymous) h
  exact absurd h' (by decide)

theorem vexpr_inst_const (c : Name) (us : List VLevel) (e : VExpr) (k : Nat) :
    (VExpr.const c us).inst e k = .const c us := rfl

theorem vexpr_inst_sort (u : VLevel) (e : VExpr) (k : Nat) :
    (VExpr.sort u).inst e k = .sort u := rfl

theorem vexpr_liftN_const (c : Name) (us : List VLevel) (n k : Nat) :
    (VExpr.const c us).liftN n k = .const c us := rfl

theorem vexpr_instL_const (c : Name) (us ls : List VLevel) :
    (VExpr.const c us).instL ls = .const c (us.map (VLevel.inst ls)) := rfl

theorem vexpr_inst_app (f a e : VExpr) (k : Nat) :
    (VExpr.app f a).inst e k = VExpr.app (f.inst e k) (a.inst e k) := rfl

theorem vexpr_inst_lam (ty body e : VExpr) (k : Nat) :
    (VExpr.lam ty body).inst e k = VExpr.lam (ty.inst e k) (body.inst e (k + 1)) := rfl

theorem vexpr_inst_forallE (ty body e : VExpr) (k : Nat) :
    (VExpr.forallE ty body).inst e k = VExpr.forallE (ty.inst e k) (body.inst e (k + 1)) := rfl

theorem vexpr_liftN_const_zero (c : Name) (us : List VLevel) :
    VExpr.liftN 0 (VExpr.const c us) 0 = VExpr.const c us := rfl

end Lean4LeanBridge
