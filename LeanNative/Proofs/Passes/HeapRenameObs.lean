import LeanNative.Proofs.Passes.OmniEvalRename

/-!
# Heap renaming: observations, identity and composition (`LeanNative.Proofs.Passes.HeapRenameObs`)

* `denoteAux_rel`, `denote_rel`, `obsEquiv_of_heapRel`: related results are observationally
  equivalent for roots below `n₀`, so `lift_obsClosed` turns `Lift n₀ ρ Q` back into `Q`.
* `idBelow N`, `heapRel_self`, `envRel_self`, `rjpsRel_self`: the optimized side of a related
  configuration is self-related by the identity below its `nextAddr`.
* `HeapWF`, `heapRel_init`, `envRel_init`: initial configurations are self-related.
* `amapComp`, `heapRel_comp`, `lift_comp`: renamings compose.
-/

namespace LeanNative.Proofs.Passes.HeapRename

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics

/-! ## Denotations -/

section Denote
variable {n₀ : Nat} {ρ : AMap} {hR hO : Heap}

mutual
theorem denoteAux_rel (H : HeapRel n₀ ρ hR hO) :
    ∀ (f : Nat) {v w : Val}, ValRel ρ v w → denoteAux f hO w = denoteAux f hR v
  | f, .word s x, w, h => by rw [show w = _ from h]; cases f <;> simp [denoteAux]
  | f, .imm k, w, h => by rw [show w = _ from h]; cases f <;> simp [denoteAux]
  | f, .unit, w, h => by rw [show w = _ from h]; cases f <;> simp [denoteAux]
  | 0, .ptr a, w, h => by obtain ⟨b, -, rfl⟩ := h; simp [denoteAux]
  | f + 1, .ptr a, w, h => by
    obtain ⟨b, hab, rfl⟩ := h
    simp only [denoteAux]
    cases hl : hR.lookup? a with
    | none => rw [lookup_none_rel H hab hl]; rfl
    | some o =>
      obtain ⟨o', ho', hrel⟩ := lookup_rel H hab hl
      rw [ho']
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [denoteListAux_rel H f hrel.2.2.2, hrel.2.1, hrel.2.2.1]

theorem denoteListAux_rel (H : HeapRel n₀ ρ hR hO) :
    ∀ (f : Nat) {vs ws : List Val}, ValsRel ρ vs ws → denoteListAux f hO ws = denoteListAux f hR vs
  | _, [], [], _ => by simp [denoteListAux]
  | f, _ :: _, _ :: _, h => by
    simp only [denoteListAux]
    rw [denoteAux_rel H f h.1, denoteListAux_rel H f h.2]
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim
end

theorem denote_rel (H : HeapRel n₀ ρ hR hO) {v w : Val} (hv : ValRel ρ v w) :
    denote hO w = denote hR v := by
  unfold denote
  rw [← H.length_eq]
  exact denoteAux_rel H _ hv

/-- A root below `n₀` is either fixed by `ρ` or dead on both sides. -/
theorem root_rel (H : HeapRel n₀ ρ hR hO) {r : Addr} (hr : r < n₀) :
    ρ r = some r ∨ (hR.isLive r = false ∧ hO.isLive r = false) := by
  cases hlR : hR.isLive r with
  | true =>
    obtain ⟨b, hb⟩ := H.liveR r hlR
    left; rw [hb, H.fixes r b hb (Or.inl hr)]
  | false =>
    cases hlO : hO.isLive r with
    | true =>
      obtain ⟨a, ha⟩ := H.liveO r hlO
      have := H.fixes a r ha (Or.inr hr)
      subst this
      left; exact ha
    | false => right; exact ⟨rfl, rfl⟩

theorem denote_dead {h : Heap} {r : Addr} (hl : h.isLive r = false) : denote h (.ptr r) = none := by
  unfold denote Heap.isLive at *
  cases hh : h.lookup? r with
  | none => simp [denoteAux, hh]
  | some _ => rw [hh] at hl; simp at hl

theorem obsEquiv_of_heapRel (H : HeapRel n₀ ρ hR hO) {v w : Val} (hv : ValRel ρ v w)
    {roots : List Addr} (hroots : ∀ r ∈ roots, r < n₀) : ObsEquiv roots v hR w hO := by
  unfold ObsEquiv observe
  rw [denote_rel H hv]
  congr 1
  apply List.map_congr_left
  intro r hr
  rcases root_rel H (hroots r hr) with hf | ⟨h1, h2⟩
  · rw [H.isLive_eq hf, denote_rel H (v := .ptr r) (w := .ptr r) ⟨r, hf, rfl⟩]
  · rw [h1, h2, denote_dead h1, denote_dead h2]

theorem lift_obsClosed {roots : List Addr} {Q : Val → Heap → Prop} (hQ : ObsClosed roots Q)
    (hroots : ∀ r ∈ roots, r < n₀) {w : Val} {hO : Heap} (hL : Lift n₀ ρ Q w hO) : Q w hO := by
  obtain ⟨ρ', -, v, hR', hq, hv, H'⟩ := hL
  exact hQ v hR' w hO (obsEquiv_of_heapRel H' hv hroots) hq

end Denote

/-! ## Identity below a bound -/

/-- The identity on addresses `< N`. -/
def idBelow (N : Nat) : AMap := fun a => if a < N then some a else none

theorem idBelow_some {N a b : Nat} (h : idBelow N a = some b) : b = a ∧ a < N := by
  unfold idBelow at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

theorem idBelow_of_lt {N a : Nat} (h : a < N) : idBelow N a = some a := by simp [idBelow, h]

theorem valRel_self {ρ : AMap} {N : Nat} (hb : ∀ a b, ρ a = some b → b < N) {v w : Val}
    (hv : ValRel ρ v w) : ValRel (idBelow N) w w := by
  cases v with
  | ptr a => obtain ⟨b, hab, rfl⟩ := hv; exact ⟨b, idBelow_of_lt (hb a b hab), rfl⟩
  | word _ _ => rw [show w = _ from hv]; rfl
  | imm _ => rw [show w = _ from hv]; rfl
  | unit => rw [show w = _ from hv]; rfl

theorem valsRel_self {ρ : AMap} {N : Nat} (hb : ∀ a b, ρ a = some b → b < N) :
    ∀ {vs ws : List Val}, ValsRel ρ vs ws → ValsRel (idBelow N) ws ws
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨valRel_self hb h.1, valsRel_self hb h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

section Self
variable {n₀ : Nat} {ρ : AMap} {hR hO : Heap}

theorem heapRel_self (H : HeapRel n₀ ρ hR hO) : HeapRel n₀ (idBelow hO.nextAddr) hO hO := by
  have hb : ∀ a b, ρ a = some b → b < hO.nextAddr := fun a b h => (H.bound a b h).2
  have hliveB : ∀ b, hO.isLive b = true → b < hO.nextAddr := fun b hl => by
    obtain ⟨a, ha⟩ := H.liveO b hl; exact hb a b ha
  refine ⟨fun a1 a2 b h1 h2 => ?_, fun a b h _ => (idBelow_some h).1.symm, H.n0O, H.n0O,
    fun a b h => ?_, fun a hl => ⟨a, idBelow_of_lt (hliveB a hl)⟩,
    fun b hl => ⟨b, idBelow_of_lt (hliveB b hl)⟩, fun a b h => ?_, H.posO, H.posO, H.nodupO,
    H.nodupO⟩
  · exact (idBelow_some h1).1.symm.trans (idBelow_some h2).1
  · obtain ⟨rfl, ha⟩ := idBelow_some h; exact ⟨ha, ha⟩
  · rw [(idBelow_some h).1]
    cases hl : hO.lookup? a with
    | none => trivial
    | some o' =>
      obtain ⟨a0, ha0⟩ := H.liveO a (by simp [Heap.isLive, hl])
      have hc := H.corr a0 a ha0
      rw [hl] at hc
      revert hc
      cases hR.lookup? a0 with
      | none => simp [OptObjRel]
      | some o => intro hc; exact ⟨rfl, rfl, rfl, valsRel_self hb hc.2.2.2⟩

theorem envRel_self (H : HeapRel n₀ ρ hR hO) {D : List VarId} {envR envO : VarEnv}
    (hE : EnvRel ρ D envR envO) : EnvRel (idBelow hO.nextAddr) D envO envO := by
  intro x hx
  have := hE x hx
  revert this
  cases envR.lookup? x <;> cases envO.lookup? x <;> simp only [OptValRel] <;> intro h
  · trivial
  · exact h.elim
  · exact h.elim
  · exact valRel_self (fun a b h => (H.bound a b h).2) h

theorem envRel_bound_self {N : Nat} {ρ : AMap} (hb : ∀ a b, ρ a = some b → b < N) {D : List VarId}
    {envR envO : VarEnv} (hE : EnvRel ρ D envR envO) : EnvRel (idBelow N) D envO envO := by
  intro x hx
  have := hE x hx
  revert this
  cases envR.lookup? x <;> cases envO.lookup? x <;> simp only [OptValRel] <;> intro h
  · trivial
  · exact h.elim
  · exact h.elim
  · exact valRel_self hb h

mutual
theorem rjpRel_self {N : Nat} (hb : ∀ a b, ρ a = some b → b < N) :
    ∀ {e1 e2 : JPEntry}, RJPRel ρ e1 e2 → RJPRel (idBelow N) e2 e2
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by
    simp only [RJPRel] at h ⊢
    obtain ⟨rfl, rfl, rfl, hJ, D, hE, hU⟩ := h
    exact ⟨trivial, trivial, trivial, rjpsRel_self hb hJ, D, envRel_bound_self hb hE, hU⟩

theorem rjpsRel_self {N : Nat} (hb : ∀ a b, ρ a = some b → b < N) :
    ∀ {l1 l2 : List JPEntry}, RJpsRel ρ l1 l2 → RJpsRel (idBelow N) l2 l2
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨rjpRel_self hb h.1, rjpsRel_self hb h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
end

end Self

/-! ## Initial configurations -/

/-- Well-formed heap: positive counts, unique keys, and every live cell and stored pointer below
    `nextAddr`. -/
def HeapWF (h : Heap) : Prop :=
  CellsPos h ∧ KeysNodup h ∧ (∀ a, h.isLive a = true → a < h.nextAddr) ∧
    (∀ a o, h.lookup? a = some o → ∀ b, Val.ptr b ∈ o.objs → b < h.nextAddr)

theorem valsRel_id_of_bound {N : Nat} :
    ∀ {vs : List Val}, (∀ b, Val.ptr b ∈ vs → b < N) → ValsRel (idBelow N) vs vs
  | [], _ => trivial
  | v :: vs, h => by
    refine ⟨?_, valsRel_id_of_bound (fun b hb => h b (List.mem_cons_of_mem _ hb))⟩
    cases v with
    | ptr a => exact ⟨a, idBelow_of_lt (h a List.mem_cons_self), rfl⟩
    | word _ _ => rfl
    | imm _ => rfl
    | unit => rfl

theorem heapRel_init {h : Heap} (hw : HeapWF h) : HeapRel h.nextAddr (idBelow h.nextAddr) h h := by
  obtain ⟨hp, hn, hl, ho⟩ := hw
  refine ⟨fun a1 a2 b h1 h2 => ?_, fun a b hab _ => (idBelow_some hab).1.symm, Nat.le_refl _,
    Nat.le_refl _, fun a b hab => ?_, fun a ha => ⟨a, idBelow_of_lt (hl a ha)⟩,
    fun b hb => ⟨b, idBelow_of_lt (hl b hb)⟩, fun a b hab => ?_, hp, hp, hn, hn⟩
  · exact (idBelow_some h1).1.symm.trans (idBelow_some h2).1
  · obtain ⟨rfl, ha⟩ := idBelow_some hab; exact ⟨ha, ha⟩
  · rw [(idBelow_some hab).1]
    cases hla : h.lookup? a with
    | none => trivial
    | some o => exact ⟨rfl, rfl, rfl, valsRel_id_of_bound (ho a o hla)⟩

theorem envRel_init {N : Nat} {env : VarEnv}
    (he : ∀ x a, env.lookup? x = some (.ptr a) → a < N) : EnvRel (idBelow N) [] env env := by
  intro x _
  cases hx : env.lookup? x with
  | none => trivial
  | some v =>
    cases v with
    | ptr a => exact ⟨a, idBelow_of_lt (he x a hx), rfl⟩
    | word _ _ => exact rfl
    | imm _ => exact rfl
    | unit => exact rfl

/-! ## Composition -/

/-- `σ ∘ ρ`. -/
def amapComp (σ ρ : AMap) : AMap := fun a => (ρ a).bind σ

theorem amapComp_some {σ ρ : AMap} {a c : Addr} (h : amapComp σ ρ a = some c) :
    ∃ b, ρ a = some b ∧ σ b = some c := by
  unfold amapComp at h
  cases hb : ρ a with
  | none => rw [hb] at h; cases h
  | some b => rw [hb] at h; exact ⟨b, rfl, h⟩

theorem amapComp_of {σ ρ : AMap} {a b c : Addr} (h1 : ρ a = some b) (h2 : σ b = some c) :
    amapComp σ ρ a = some c := by
  simp [amapComp, h1, h2]

theorem valRel_comp {σ ρ : AMap} {u v w : Val} (h1 : ValRel ρ u v) (h2 : ValRel σ v w) :
    ValRel (amapComp σ ρ) u w := by
  cases u with
  | ptr a =>
    obtain ⟨b, hab, rfl⟩ := h1
    obtain ⟨c, hbc, rfl⟩ := h2
    exact ⟨c, amapComp_of hab hbc, rfl⟩
  | word _ _ => rw [show v = _ from h1] at h2; exact h2
  | imm _ => rw [show v = _ from h1] at h2; exact h2
  | unit => rw [show v = _ from h1] at h2; exact h2

theorem valsRel_comp {σ ρ : AMap} :
    ∀ {us vs ws : List Val}, ValsRel ρ us vs → ValsRel σ vs ws → ValsRel (amapComp σ ρ) us ws
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, h1, h2 => ⟨valRel_comp h1.1 h2.1, valsRel_comp h1.2 h2.2⟩
  | [], [], _ :: _, _, h => h.elim
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim

theorem heapRel_comp {n₀ : Nat} {σ ρ : AMap} {h1 h2 h3 : Heap} (H1 : HeapRel n₀ ρ h1 h2)
    (H2 : HeapRel n₀ σ h2 h3) : HeapRel n₀ (amapComp σ ρ) h1 h3 := by
  refine ⟨fun a1 a2 c e1 e2 => ?_, fun a c e hlt => ?_, H1.n0R, H2.n0O, fun a c e => ?_,
    fun a hl => ?_, fun c hl => ?_, fun a c e => ?_, H1.posR, H2.posO, H1.nodupR, H2.nodupO⟩
  · obtain ⟨b1, hb1, hc1⟩ := amapComp_some e1
    obtain ⟨b2, hb2, hc2⟩ := amapComp_some e2
    obtain rfl := H2.inj b1 b2 c hc1 hc2
    exact H1.inj a1 a2 b1 hb1 hb2
  · obtain ⟨b, hb, hc⟩ := amapComp_some e
    rcases hlt with h | h
    · obtain rfl := H1.fixes a b hb (Or.inl h)
      exact H2.fixes a c hc (Or.inl h)
    · obtain rfl := H2.fixes b c hc (Or.inr h)
      exact H1.fixes a b hb (Or.inr h)
  · obtain ⟨b, hb, hc⟩ := amapComp_some e
    exact ⟨(H1.bound a b hb).1, (H2.bound b c hc).2⟩
  · obtain ⟨b, hb⟩ := H1.liveR a hl
    obtain ⟨c, hc⟩ := H2.liveR b ((H1.isLive_eq hb).trans hl)
    exact ⟨c, amapComp_of hb hc⟩
  · obtain ⟨b, hb⟩ := H2.liveO c hl
    obtain ⟨a, ha⟩ := H1.liveO b ((H2.isLive_eq hb).symm.trans hl)
    exact ⟨a, amapComp_of ha hb⟩
  · obtain ⟨b, hb, hc⟩ := amapComp_some e
    have c1 := H1.corr a b hb
    have c2 := H2.corr b c hc
    revert c1 c2
    cases h1.lookup? a <;> cases h2.lookup? b <;> cases h3.lookup? c <;>
      simp only [OptObjRel, imp_self, implies_true, false_implies]
    intro r1 r2
    exact ⟨r2.1.trans r1.1, r2.2.1.trans r1.2.1, r2.2.2.1.trans r1.2.2.1,
      valsRel_comp r1.2.2.2 r2.2.2.2⟩

/-- Composition of lifts, when the outer renaming fixes the range of the inner one. -/
theorem lift_comp {n₀ : Nat} {σ ρ : AMap} {Q : Val → Heap → Prop}
    (hfix : ∀ a b, ρ a = some b → σ b = some b) {w : Val} {h : Heap}
    (hL : Lift n₀ σ (Lift n₀ ρ Q) w h) : Lift n₀ ρ Q w h := by
  obtain ⟨σ', hσ, v', h', ⟨ρ', hρ, v, h0, hq, hv, H1⟩, hv', H2⟩ := hL
  refine ⟨amapComp σ' ρ', fun a b hab => amapComp_of (hρ a b hab) (hσ b b (hfix a b hab)), v, h0,
    hq, valRel_comp hv hv', heapRel_comp H1 H2⟩

end LeanNative.Proofs.Passes.HeapRename
