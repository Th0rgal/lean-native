import LeanNative.Transform.DagLand
import LeanNative.Proofs.Passes.DagEmbedProofs
import LeanNative.Semantics.Equiv

/-!
# Soundness of DAG Back-Map and Certified Landing (`LeanNative.Proofs.Passes.DagLandProofs`)

Pure-kernel proofs against the frozen `OmniEval` / `evalPrimOp` semantics:
1. `backMap_sound`: if `backMap dag inputs base root = some c` and `denv` agrees with `env` on
   `inputs`, the root is a defined `i64` word `v` and `c` returns exactly `.word .i64 v`.
2. `backMap_embed_roundtrip`: `embed` followed by `backMap` is `OmniEval`-equivalent to the
   original code, for every environment holding `i64` words on the embedded inputs, and
   `backMap_embed_equivOn` packages it as `EquivOn`.
3. `withAdmission_sound`, `landWith_sound`: whatever the untrusted producer proposes and whatever
   the benchmark gate decides, the landed code is `OmniEval`-equivalent to the original.
-/

namespace LeanNative.Proofs.Passes.DagLandProofs

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Backend.TargetIR
open LeanNative.Backend.VeIRValidator
open LeanNative.Transform
open LeanNative.Transform.CongruenceDag
open LeanNative.Transform.DagEmbed
open LeanNative.Transform.DagLand
open LeanNative.Proofs.Passes.CongruenceDagProofs
open LeanNative.Proofs.Passes.DagEmbedProofs

/-! ## Gate admission -/

/-- `withAdmission` is as sound as `withFallback`: any reflexive relation implied by the checker
holds between the input and the result, whatever the admission decision. -/
theorem withAdmission_sound {α ω : Type} (g : CertifiedGate α ω) (R : α → α → Prop)
    (hrefl : ∀ a, R a a) (hcheck : ∀ i w c, g.check i w c = true → R i c) (allowed : Bool)
    (input : α) (w : ω) (cand : α) : R input (g.withAdmission allowed input w cand) := by
  unfold CertifiedGate.withAdmission; split
  · exact withFallback_sound g R hrefl hcheck input cand w
  · exact hrefl input

theorem withAdmission_false {α ω : Type} (g : CertifiedGate α ω) (input : α) (w : ω) (cand : α) :
    g.withAdmission false input w cand = input := rfl

/-! ## Back-map helpers -/

theorem embedOp_binOp {op : DagOp} {pop : PrimOp} (h : binOp? op = some pop) :
    embedOp pop = some (op, isShift op) := by
  cases op <;> simp [binOp?] at h <;> subst h <;> rfl

theorem nodeVar_var {dag : Dag} {base k x l r : Nat} (h : dag.nodes[k]? = some ⟨.var x, l, r⟩) :
    nodeVar dag base k = x := by
  simp [nodeVar, h]

theorem nodeVar_nonVar {dag : Dag} {base k : Nat} {n : DagNode} (h : dag.nodes[k]? = some n)
    (hn : ∀ x, n.op ≠ .var x) : nodeVar dag base k = base + k := by
  obtain ⟨op, l, r⟩ := n
  unfold nodeVar; rw [h]; cases op <;> simp_all

theorem shiftSrc_spec {dag : Dag} {m y : Nat} (h : shiftSrc? dag m = some y) :
    ∃ kc, nodeAt dag m = some ⟨.band, y, kc⟩ ∧ opAt dag kc = some (.const ScalarTy.i64.shiftMask64) := by
  unfold shiftSrc? at h
  split at h
  · rename_i y' kc hm; split at h
    · rename_i hk; cases h; exact ⟨kc, hm, by simpa using hk⟩
    · cases h
  · cases h

theorem nodeAt_of_get {dag : Dag} {k : Nat} {n : DagNode} (h : dag.nodes[k]? = some n)
    (h1 : n.op.arity < 1 ∨ n.lhs < k) (h2 : n.op.arity < 2 ∨ n.rhs < k) : nodeAt dag k = some n := by
  simp only [nodeAt, h, Option.filter_some, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  split
  · rfl
  · rename_i hn; exact absurd (And.intro h1 h2) hn

/-! ## Back-map invariant -/

/-- Inputs below `base` are unchanged, and every live node `j < k` holds a defined word stored in
`env'` at `nodeVar j`, a variable below `base + k`. -/
def BInv (denv : Nat → VeIRWord) (dag : Dag) (base : Nat) (live : Array Bool) (env env' : VarEnv)
    (k : Nat) : Prop :=
  (∀ x, x < base → env'.lookup? x = env.lookup? x) ∧
  ∀ j < k, isLive live j = true → ∃ b, evalDag denv dag j = .bits .i64 b ∧
    env'.lookup? (nodeVar dag base j) = some (.word .i64 b) ∧ nodeVar dag base j < base + k

section Back
variable {denv : Nat → VeIRWord} {dag : Dag} {inputs : List VarId} {base : Nat} {live : Array Bool}
  {env : VarEnv}

theorem BInv.skip {env' : VarEnv} {k : Nat} (hi : BInv denv dag base live env env' k)
    (hk : isLive live k = false) : BInv denv dag base live env env' (k + 1) := by
  refine ⟨hi.1, fun j hj hl => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · obtain ⟨b, h1, h2, h3⟩ := hi.2 j hj hl; exact ⟨b, h1, h2, by omega⟩
  · rw [hk] at hl; cases hl

/-- Binding node `k`'s fresh variable `base + k` to its value extends the invariant. -/
theorem BInv.bind {env' : VarEnv} {k : Nat} (hi : BInv denv dag base live env env' k) {b : BitVec 64}
    (hv : evalDag denv dag k = .bits .i64 b) (hvar : nodeVar dag base k = base + k) :
    BInv denv dag base live env (env'.bind (base + k) (.word .i64 b)) (k + 1) := by
  refine ⟨fun x hx => (lookup_bind_ne _ (show x ≠ base + k by omega) _).trans (hi.1 x hx),
    fun j hj hl => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · obtain ⟨b', h1, h2, h3⟩ := hi.2 j hj hl
    exact ⟨b', h1, (lookup_bind_ne _ (show nodeVar dag base j ≠ base + k by omega) _).trans h2, by omega⟩
  · exact ⟨b, hv, by rw [hvar]; exact lookup_bind_self .., by omega⟩

/-- One `backNode` step: the emitted prefix moves the invariant from `k` to `k + 1`. -/
theorem backNode_sound (hw : dag.width = .i64) (hag : ∀ x ∈ inputs, Agree denv env x) {k : Nat}
    {n : DagNode} (hk : dag.nodes[k]? = some n) {env' : VarEnv} {tail c : Code}
    (hi : BInv denv dag base live env env' k) (hb : backNode dag inputs base live k n tail = some c) :
    ∃ env'', BInv denv dag base live env env'' (k + 1) ∧
      ∀ prog jps h Q, OmniEval prog env' jps h c Q ↔ OmniEval prog env'' jps h tail Q := by
  unfold backNode at hb
  cases hlk : isLive live k
  · simp only [hlk, Bool.not_false, ↓reduceIte, Option.some.injEq] at hb
    exact ⟨env', hi.skip hlk, fun _ _ _ _ => by rw [hb]⟩
  simp only [hlk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
  obtain ⟨op, l, r⟩ := n
  split at hb
  · -- var leaf: already bound in `env`
    rename_i x hop; simp only at hop; subst hop
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hb
    split at hb
    · rename_i hc; cases hb
      obtain ⟨b, h0, hd⟩ := hag x hc.2
      refine ⟨env', ⟨hi.1, fun j hj hl => ?_⟩, fun _ _ _ _ => Iff.rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · obtain ⟨b', h1, h2, h3⟩ := hi.2 j hj hl; exact ⟨b', h1, h2, by omega⟩
      · refine ⟨b, ?_, ?_, ?_⟩
        · rw [evalDag_node (nodeAt_of_get hk (Or.inl (by simp [DagOp.arity])) (Or.inl (by simp [DagOp.arity])))]
          simp [evalOp, evalBin, hd, hw, clampWidth_i64]
        · rw [nodeVar_var hk, hi.1 x hc.1, h0]
        · rw [nodeVar_var hk]; omega
    · cases hb
  · -- constant
    rename_i cv hop; simp only at hop; subst hop
    simp only [Option.some.injEq] at hb; subst hb
    have hv : evalDag denv dag k = .bits .i64 cv := by
      rw [evalDag_node (nodeAt_of_get hk (Or.inl (by simp [DagOp.arity])) (Or.inl (by simp [DagOp.arity])))]
      simp [evalOp, hw, clampWidth_i64]
    refine ⟨_, hi.bind hv (nodeVar_nonVar hk (by simp)), fun prog jps h Q => ?_⟩
    have hl : evalLit (.word .i64 cv) = .word .i64 cv := by simp [evalLit, clamp_i64]
    rw [← hl]
    exact ⟨fun h1 => by cases h1 with | letLit h2 => exact h2, fun h2 => .letLit h2⟩
  · -- binary operator
    rename_i hnv hnc
    split at hb
    · rename_i pop hpop
      split at hb
      · rename_i bn hbn
        split at hb
        · rename_i hc; cases hb
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc hnv hpop hbn
          obtain ⟨⟨⟨⟨hl, hr⟩, hbk⟩, hll⟩, hlb⟩ := hc
          have harity : op.arity = 2 := by cases op <;> simp_all [binOp?, DagOp.arity]
          obtain ⟨a, ha, hla, -⟩ := hi.2 l hl hll
          obtain ⟨bb, hbv, hlbv, -⟩ := hi.2 bn hbk hlb
          have hrv : evalDag denv dag r =
              if isShift op then .bits .i64 (bb &&& ScalarTy.i64.shiftMask64) else .bits .i64 bb := by
            cases hs : isShift op <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hbn ⊢
            · simp only [Option.some.injEq] at hbn; subst hbn; exact hbv
            · obtain ⟨kc, hm, hkc⟩ := shiftSrc_spec hbn
              rw [evalDag_node hm, evalDag_const hkc]
              simp [evalOp, evalBin, hbv, hw, clampWidth_i64]
          obtain ⟨v, hpv, hdv⟩ := embedOp_sound (denv := denv) (embedOp_binOp hpop) a bb
          have hv : evalDag denv dag k = .bits .i64 v := by
            rw [evalDag_node (nodeAt_of_get hk (Or.inr hl) (Or.inr hr)), hw]
            simpa [ha, hrv] using hdv
          refine ⟨_, hi.bind hv (nodeVar_nonVar hk hnv), fun prog jps h Q => ?_⟩
          have hargs : [nodeVar dag base l, nodeVar dag base bn].mapM env'.lookup? =
              some [.word .i64 a, .word .i64 bb] := by simp [hla, hlbv]
          constructor
          · intro h1; cases h1 with
            | letOp h2 h3 h4 => rw [hargs] at h2; cases h2; rw [hpv] at h3; cases h3; exact h4
          · intro h2; exact .letOp hargs (hpv h) h2
        · cases hb
      · cases hb
    · cases hb

theorem backFrom_sound (hw : dag.width = .i64) (hag : ∀ x ∈ inputs, Agree denv env x) {root : Nat}
    (hroot : root < dag.nodes.size) (hlr : isLive live root = true) :
    ∀ (l : List DagNode) (k : Nat) (env' : VarEnv) (c : Code), (∀ i, l[i]? = dag.nodes[k + i]?) →
      k + l.length = dag.nodes.size → BInv denv dag base live env env' k →
      backFrom dag inputs base live root k l = some c →
      ∃ v, evalDag denv dag root = .bits .i64 v ∧ ∀ prog jps h Q, OmniEval prog env' jps h c Q ↔ Q (.word .i64 v) h
  | [], k, env', c, _, hlen, hi, hb => by
    simp only [backFrom, Option.some.injEq] at hb; subst hb
    obtain ⟨b, hv, hl, -⟩ := hi.2 root (by simp at hlen; omega) hlr
    exact ⟨b, hv, fun _ _ _ _ => ret_iff hl⟩
  | n :: rest, k, env', c, hl, hlen, hi, hb => by
    obtain ⟨tail, ht, hn⟩ := Option.bind_eq_some_iff.1 hb
    have hk : dag.nodes[k]? = some n := by rw [← Nat.add_zero k, ← hl 0]; rfl
    obtain ⟨env'', hi', hev⟩ := backNode_sound hw hag hk hi hn
    obtain ⟨v, hv, hc⟩ := backFrom_sound hw hag hroot hlr rest (k + 1) env'' tail
      (fun i => by rw [show k + 1 + i = k + (i + 1) by omega, ← hl (i + 1)]; rfl)
      (by simp only [List.length_cons] at hlen; omega) hi' ht
    exact ⟨v, hv, fun prog jps h Q => (hev prog jps h Q).trans (hc prog jps h Q)⟩

/-- **Back-map soundness.** A successful `backMap` computes node `root`: the root is a defined
`i64` word `v` and the emitted code returns exactly `.word .i64 v` under `OmniEval`. -/
theorem backMap_sound {root : Nat} {c : Code} (hb : backMap dag inputs base root = some c)
    (hag : ∀ x ∈ inputs, Agree denv env x) :
    ∃ v, evalDag denv dag root = .bits .i64 v ∧ ∀ prog jps h Q, OmniEval prog env jps h c Q ↔ Q (.word .i64 v) h := by
  unfold backMap at hb; dsimp only at hb
  split at hb
  · rename_i hc; obtain ⟨hw, hr, hlr⟩ := hc
    exact backFrom_sound hw hag hr hlr dag.nodes.toList 0 env c (fun i => by simp) (by simp)
      ⟨fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hb
  · cases hb

end Back

/-! ## Round trip and landing -/

/-- The DAG environment reading `i64` words off an `LNIR0` environment. -/
def wordEnv (env : VarEnv) : Nat → VeIRWord := fun x =>
  match env.lookup? x with
  | some (.word .i64 b) => .bits .i64 b
  | _ => .poison

theorem wordEnv_agree {env : VarEnv} {x : VarId} {b : BitVec 64}
    (h : env.lookup? x = some (.word .i64 b)) : Agree (wordEnv env) env x :=
  ⟨b, h, by simp [wordEnv, h]⟩

/-- **Round trip.** `embed` followed by a successful `backMap` of the embedded root is
`OmniEval`-equivalent to the original code on every environment holding `i64` words on the inputs. -/
theorem backMap_embed_roundtrip {c c' : Code} {e : Embedded} (he : embed c = some e) {base : Nat}
    (hb : backMap e.dag e.inputs base e.root = some c') {env : VarEnv}
    (hin : ∀ x ∈ e.inputs, ∃ b, env.lookup? x = some (.word .i64 b)) :
    ∀ prog jps h Q, OmniEval prog env jps h c' Q ↔ OmniEval prog env jps h c Q := by
  have hag : ∀ x ∈ e.inputs, Agree (wordEnv env) env x := fun x hx =>
    let ⟨_, hb⟩ := hin x hx; wordEnv_agree hb
  obtain ⟨-, -, v, hv, hev⟩ := embed_sound he hag
  obtain ⟨v', hv', hev'⟩ := backMap_sound hb hag
  rw [hv] at hv'; cases hv'
  exact fun prog jps h Q => (hev' prog jps h Q).trans (hev prog jps h Q).symm

/-- Environments holding `i64` words on `inputs`. -/
def InputsI64 (inputs : List VarId) : List Addr → VarEnv → Heap → Prop :=
  fun _ env _ => ∀ x ∈ inputs, ∃ b, env.lookup? x = some (.word .i64 b)

/-- The round trip as the repository's `EquivOn` observational equivalence. -/
theorem backMap_embed_equivOn {c c' : Code} {e : Embedded} (he : embed c = some e) {base : Nat}
    (hb : backMap e.dag e.inputs base e.root = some c') (prog : ProgEnv) :
    EquivOn prog prog (InputsI64 e.inputs) c c' :=
  ⟨fun _ _ _ _ hin _ h => (backMap_embed_roundtrip he hb hin prog [] _ _).2 h,
    fun _ _ _ _ hin _ h => (backMap_embed_roundtrip he hb hin prog [] _ _).1 h⟩

/-- **Landing soundness.** For every untrusted producer and every benchmark-gate decision, the
code `landWith` returns is `OmniEval`-equivalent to the original on every environment holding
`i64` words on the embedded inputs: a rejected certificate (or a refused admission) leaves `c`. -/
theorem landWith_sound (producer : Embedded → Candidate) (allowed : Bool) (c : Code) {env : VarEnv}
    (hin : ∀ e, embed c = some e → ∀ x ∈ e.inputs, ∃ b, env.lookup? x = some (.word .i64 b)) :
    ∀ prog jps h Q, OmniEval prog env jps h (landWith producer allowed c).code Q ↔ OmniEval prog env jps h c Q := by
  unfold landWith
  cases he : embed c with
  | none => exact fun _ _ _ _ => Iff.rfl
  | some e =>
  dsimp only
  have hag : ∀ x ∈ e.inputs, Agree (wordEnv env) env x := fun x hx =>
    let ⟨_, hb⟩ := hin e he x hx; wordEnv_agree hb
  generalize producer e = cand
  obtain ⟨hr, -, v, hv, hev⟩ := embed_sound he hag
  have hgate := withAdmission_sound (dagRewriteGate (e.extend cand.extra) e.ctx .eqExact (maxSteps e))
    (fun a b => polarityRel .eqExact (evalDag (wordEnv env) (e.extend cand.extra) a)
      (evalDag (wordEnv env) (e.extend cand.extra) b))
    (fun _ => polarityRel_refl _ _) (fun _ _ _ hc => checkDagTrace_sound (embedded_ctx_holds he cand.extra hag) hc)
    allowed e.root cand.steps cand.tgt
  generalize (dagRewriteGate (e.extend cand.extra) e.ctx .eqExact (maxSteps e)).withAdmission
    allowed e.root cand.steps cand.tgt = tgt at hgate ⊢
  simp only [polarityRel] at hgate
  rw [extend_eval_lt e cand.extra _ hr, hv] at hgate
  split
  · exact fun _ _ _ _ => Iff.rfl
  split
  · rename_i c' hb
    obtain ⟨v', hv', hev'⟩ := backMap_sound hb hag
    rw [← hgate] at hv'; cases hv'
    exact fun prog jps h Q => (hev' prog jps h Q).trans (hev prog jps h Q).symm
  · exact fun _ _ _ _ => Iff.rfl

theorem landCodeWith_sound (producer : Embedded → Candidate) (allowed : Bool) (c : Code) {env : VarEnv}
    (hin : ∀ e, embed c = some e → ∀ x ∈ e.inputs, ∃ b, env.lookup? x = some (.word .i64 b)) :
    ∀ prog jps h Q, OmniEval prog env jps h (landCodeWith producer allowed c) Q ↔ OmniEval prog env jps h c Q :=
  landWith_sound producer allowed c hin

/-- A refused admission never changes the code, whatever the producer proposes. -/
theorem landWith_not_admitted (producer : Embedded → Candidate) (c : Code) :
    (landWith producer false c).code = c := by
  unfold landWith; cases embed c with
  | none => rfl
  | some e => simp [withAdmission_false]

end LeanNative.Proofs.Passes.DagLandProofs
