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
theorem landWith_refused (producer : Embedded → Candidate) (c : Code) :
    (landWith producer false c).code = c := by
  unfold landWith; cases embed c with
  | none => rfl
  | some e => simp [withAdmission_false]

/-! ## Sub-cone landing

`landSubConesWith` lands every maximal straight-line `i64` sub-cone. Inside a larger body a
sub-cone's inputs need not be `i64` words in every environment, and a landed rewrite may drop an
input (`x ^ x ⟶ 0`), so the landed code can succeed where the original faults: soundness is
forward refinement (`OmniEval` of the original implies `OmniEval` of the landed code), the
direction `RefinesOn` uses. Join points are handled by landing their bodies in the join-point
environment too (`landJps`). -/

/-- Inputs of a successful evaluation: a non-`var` embedded root reads every input through an
`i64` operation, so each input that was unbound when first read is an `i64` word. -/
theorem operand_inputs (s : EmbedState) (a x : VarId) (hx : x ∈ (s.operand a).1.inputs) :
    x ∈ s.inputs ∨ (x = a ∧ s.binds.lookup a = none) := by
  unfold EmbedState.operand at hx
  cases hn : s.binds.lookup a <;> simp only [hn] at hx
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl hx
  · exact Or.inl hx

theorem operand_binds_none (s : EmbedState) (a y : VarId) (hy : (s.operand a).1.binds.lookup y = none) :
    s.binds.lookup y = none := by
  unfold EmbedState.operand at hy
  cases hn : s.binds.lookup a <;> simp only [hn] at hy
  · simp only [EmbedState.emit, EmbedState.bind, List.lookup_cons] at hy
    split at hy
    · cases hy
    · exact hy
  · exact hy

theorem embedBin_inputs (s : EmbedState) (d : DagOp) (m : Bool) (a b : VarId) :
    (embedBin s d m a b).1.inputs = ((s.operand a).1.operand b).1.inputs := by
  unfold embedBin; cases m <;> rfl

theorem embedBin_binds (s : EmbedState) (d : DagOp) (m : Bool) (a b : VarId) :
    (embedBin s d m a b).1.binds = ((s.operand a).1.operand b).1.binds := by
  unfold embedBin; cases m <;> rfl

theorem evalPrimOp_embedOp_words {op : PrimOp} {d : DagOp} {m : Bool} (hop : embedOp op = some (d, m))
    {va vb v : Val} {h : Heap} (hv : evalPrimOp op [va, vb] h = some v) :
    (∃ a, va = .word .i64 a) ∧ ∃ b, vb = .word .i64 b := by
  have hw : ∀ (s1 s2 : ScalarTy) (a b : BitVec 64), (.i64 == s1 && .i64 == s2) = true →
      (∃ a', Val.word s1 a = .word .i64 a') ∧ ∃ b', Val.word s2 b = .word .i64 b' := by
    intro s1 s2 a b hs
    cases s1 <;> cases s2 <;> first | exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ | exact absurd hs (by decide)
  cases op <;> simp only [embedOp, reduceCtorEq] at hop <;>
    (rename_i s; cases s <;> simp only [reduceCtorEq] at hop) <;>
    (cases va <;> cases vb <;> simp only [evalPrimOp, reduceCtorEq] at hv <;>
      (split at hv
       · exact hw _ _ _ _ (by assumption)
       · cases hv))

theorem mapM_pair {env : VarEnv} {a b : VarId} {vals : List Val}
    (h : [a, b].mapM env.lookup? = some vals) :
    ∃ va vb, vals = [va, vb] ∧ env.lookup? a = some va ∧ env.lookup? b = some vb := by
  cases ha : env.lookup? a <;> cases hb : env.lookup? b <;> simp [ha, hb] at h
  exact ⟨_, _, h.symm, rfl, rfl⟩

theorem embedCode_typed {prog : ProgEnv} :
    ∀ (c : Code) (s t : EmbedState) (r : Nat) (env : VarEnv) (jps : JPEnv) (h : Heap)
      (Q : Val → Heap → Prop), embedCode s c = some (t, r) →
      (∀ y l r', t.nodes[r]? ≠ some ⟨.var y, l, r'⟩) → OmniEval prog env jps h c Q →
      ∀ x ∈ t.inputs, x ∈ s.inputs ∨ (s.binds.lookup x = none ∧ ∃ b, env.lookup? x = some (.word .i64 b))
  | .letLit dst ty lit k, s, t, r, env, jps, h, Q, he, hr, hev => by
    simp only [embedCode] at he
    split at he
    · cases hev with
      | letLit hk =>
        intro x hx
        rcases embedCode_typed k _ t r _ jps h Q he hr hk x hx with hx | ⟨hb, hl⟩
        · exact Or.inl hx
        · simp only [EmbedState.emit, EmbedState.bind, List.lookup_cons] at hb
          split at hb
          · cases hb
          · rename_i hne
            have hne' : x ≠ dst := by simpa using hne
            exact Or.inr ⟨hb, by rwa [lookup_bind_ne _ hne'] at hl⟩
    · cases he
  | .letOp dst ty op args k, s, t, r, env, jps, h, Q, he, hr, hev => by
    simp only [embedCode] at he
    split at he
    · rename_i d m a b hop
      cases hev with
      | letOp hargs hpv hk =>
        obtain ⟨va, vb, rfl, hla, hlb⟩ := mapM_pair hargs
        obtain ⟨⟨wa, rfl⟩, ⟨wb, rfl⟩⟩ := evalPrimOp_embedOp_words hop hpv
        intro x hx
        rcases embedCode_typed k _ t r _ jps h Q he hr hk x hx with hx | ⟨hb, hl⟩
        · simp only [EmbedState.bind, embedBin_inputs] at hx
          rcases operand_inputs _ b x hx with hx | ⟨rfl, hbn⟩
          · rcases operand_inputs s a x hx with hx | ⟨rfl, han⟩
            · exact Or.inl hx
            · exact Or.inr ⟨han, _, hla⟩
          · exact Or.inr ⟨operand_binds_none s a x hbn, _, hlb⟩
        · simp only [EmbedState.bind, List.lookup_cons] at hb
          split at hb
          · cases hb
          · rename_i hne
            have hne' : x ≠ dst := by simpa using hne
            rw [embedBin_binds] at hb
            refine Or.inr ⟨operand_binds_none s a x (operand_binds_none _ b x hb), ?_⟩
            rwa [lookup_bind_ne _ hne'] at hl
    · cases he
  | .ret y, s, t, r, env, jps, h, Q, he, hr, _ => by
    simp only [embedCode, Option.some.injEq] at he
    intro x hx
    unfold EmbedState.operand at he
    cases hn : s.binds.lookup y <;> simp only [hn, Prod.mk.injEq] at he
    · obtain ⟨rfl, rfl⟩ := he
      exact absurd (by simp [EmbedState.emit, EmbedState.bind]) (hr y 0 0)
    · obtain ⟨rfl, rfl⟩ := he; exact Or.inl hx
  | .alloc .., _, _, _, _, _, _, _, he, _, _ | .reuse .., _, _, _, _, _, _, _, he, _, _
  | .rcInc .., _, _, _, _, _, _, _, he, _, _ | .rcDec .., _, _, _, _, _, _, _, he, _, _
  | .call .., _, _, _, _, _, _, _, he, _, _ | .cases .., _, _, _, _, _, _, _, he, _, _
  | .jp .., _, _, _, _, _, _, _, he, _, _ | .jmp .., _, _, _, _, _, _, _, he, _, _
  | .guard .., _, _, _, _, _, _, _, he, _, _ | .unreachable, _, _, _, _, _, _, _, he, _, _ => by
    simp [embedCode] at he

/-- A successful evaluation of an embeddable cone whose root is not a bare input leaf holds `i64`
words on every embedded input. -/
theorem embed_inputs_typed {prog : ProgEnv} {c : Code} {e : Embedded} (he : embed c = some e)
    (hr : rootIsVar e = false) {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hev : OmniEval prog env jps h c Q) : ∀ x ∈ e.inputs, ∃ b, env.lookup? x = some (.word .i64 b) := by
  unfold embed at he
  obtain ⟨⟨t, r⟩, hc, rfl⟩ := Option.map_eq_some_iff.1 he
  intro x hx
  have hr' : ∀ y l r', t.nodes[r]? ≠ some ⟨.var y, l, r'⟩ := by
    intro y l r' hn
    simp only [rootIsVar] at hr
    change (match t.nodes[r]? with | some ⟨.var _, _, _⟩ => true | _ => false) = false at hr
    rw [hn] at hr; cases hr
  rcases embedCode_typed c {} t r env jps h Q hc hr' hev x hx with hx | ⟨-, hl⟩
  · simp at hx
  · exact hl

/-- Embeddable code never reads the join-point environment. -/
theorem embedCode_jps_indep {prog : ProgEnv} :
    ∀ (c : Code) (s : EmbedState) (env : VarEnv) (jps jps' : JPEnv) (h : Heap) (Q : Val → Heap → Prop),
      (embedCode s c).isSome → OmniEval prog env jps h c Q → OmniEval prog env jps' h c Q
  | .letLit dst ty lit k, s, env, jps, jps', h, Q, he, hev => by
    simp only [embedCode] at he
    split at he
    · cases hev with
      | letLit hk => exact .letLit (embedCode_jps_indep k _ _ jps jps' h Q he hk)
    · cases he
  | .letOp dst ty op args k, s, env, jps, jps', h, Q, he, hev => by
    simp only [embedCode] at he
    split at he
    · cases hev with
      | letOp h1 h2 hk => exact .letOp h1 h2 (embedCode_jps_indep k _ _ jps jps' h Q he hk)
    · cases he
  | .ret y, _, _, _, _, _, _, _, hev => by
    cases hev with
    | ret h1 h2 h3 => exact .ret h1 h2 h3
  | .alloc .., _, _, _, _, _, _, he, _ | .reuse .., _, _, _, _, _, _, he, _
  | .rcInc .., _, _, _, _, _, _, he, _ | .rcDec .., _, _, _, _, _, _, he, _
  | .call .., _, _, _, _, _, _, he, _ | .cases .., _, _, _, _, _, _, he, _
  | .jp .., _, _, _, _, _, _, he, _ | .jmp .., _, _, _, _, _, _, he, _
  | .guard .., _, _, _, _, _, _, he, _ | .unreachable, _, _, _, _, _, _, he, _ => by
    simp [embedCode] at he

/-- `landOr` on a cone that embeds refines the original under any join-point environment. -/
theorem landOr_embedded_refines (producer : Embedded → Candidate) (allowed : Bool) {c : Code} {e : Embedded}
    (he : embed c = some e) (rec : Unit → LandResult) {prog : ProgEnv} {env : VarEnv} {jps jps' : JPEnv}
    {h : Heap} {Q : Val → Heap → Prop} (hev : OmniEval prog env jps h c Q) :
    OmniEval prog env jps' h (landOr producer allowed c rec).code Q := by
  have hs : (embedCode {} c).isSome := by
    unfold embed at he; cases hc : embedCode {} c <;> simp [hc] at he ⊢
  have hev' := embedCode_jps_indep c {} env jps jps' h Q hs hev
  unfold landOr; rw [he]; dsimp only
  cases hr : rootIsVar e
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hin := embed_inputs_typed he hr hev
    exact (landWith_sound producer allowed c (env := env)
      (fun e' he' => by rw [he] at he'; cases he'; exact hin) prog jps' h Q).2 hev'
  · exact hev'

theorem landOr_none (producer : Embedded → Candidate) (allowed : Bool) {c : Code} (he : embed c = none)
    (rec : Unit → LandResult) : landOr producer allowed c rec = rec () := by
  unfold landOr; rw [he]

/-- Join-point environment with every join-point body (and captured environment) landed by `f`. -/
def landJps (f : Code → Code) : JPEnv → JPEnv
  | [] => []
  | .mk id ps ce cj b :: rest => .mk id ps ce (landJps f cj) (f b) :: landJps f rest

theorem landJps_nil (f : Code → Code) : landJps f [] = [] := by simp [landJps]

theorem landJps_cons (f : Code → Code) (id : JoinPointId) (ps : List Param) (ce : VarEnv) (cj : JPEnv)
    (b : Code) (rest : JPEnv) :
    landJps f (.mk id ps ce cj b :: rest) = .mk id ps ce (landJps f cj) (f b) :: landJps f rest := by
  simp [landJps]

theorem landJps_filter (f : Code → Code) (id : JoinPointId) :
    ∀ jps : JPEnv, landJps f (jps.filter (fun e => e.id != id)) = (landJps f jps).filter (fun e => e.id != id)
  | [] => by simp [landJps_nil]
  | .mk i ps ce cj b :: rest => by
    have ih := landJps_filter f id rest
    rw [landJps_cons]
    by_cases hi : i = id
    · subst hi
      have he : (JPEntry.mk i ps ce cj b).id = i := rfl
      have he' : (JPEntry.mk i ps ce (landJps f cj) (f b)).id = i := rfl
      rw [List.filter_cons_of_neg (by simp [he]), List.filter_cons_of_neg (by simp [he']), ih]
    · have he : (JPEntry.mk i ps ce cj b).id = i := rfl
      have he' : (JPEntry.mk i ps ce (landJps f cj) (f b)).id = i := rfl
      rw [List.filter_cons_of_pos (by simp [he, hi]), List.filter_cons_of_pos (by simp [he', hi]),
        landJps_cons, ih]

theorem landJps_find (f : Code → Code) (id : JoinPointId) {i : JoinPointId} {ps : List Param}
    {ce : VarEnv} {cj : JPEnv} {b : Code} :
    ∀ jps : JPEnv, jps.find? (fun e => e.id == id) = some (.mk i ps ce cj b) →
      (landJps f jps).find? (fun e => e.id == id) = some (.mk i ps ce (landJps f cj) (f b))
  | [], h => by simp at h
  | .mk i' ps' ce' cj' b' :: rest, h => by
    rw [landJps_cons]
    by_cases hi : i' = id
    · subst hi; simp [JPEntry.id] at h ⊢; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; simp
    · simp [JPEntry.id, hi] at h ⊢; exact landJps_find f id rest h

/-- Alternative body map. -/
def mapAlt (f : Code → Code) : Alt Code → Alt Code
  | .ctorAlt t ob sb b => .ctorAlt t ob sb (f b)
  | .litAlt l b => .litAlt l (f b)

theorem landSubConesAlts_fst (producer : Embedded → Candidate) (allowed : Bool) :
    ∀ alts : List (Alt Code), (landSubConesAlts producer allowed alts).1 =
      alts.map (mapAlt fun c => (landSubConesWith producer allowed c).code)
  | [] => by simp [landSubConesAlts]
  | .ctorAlt t ob sb b :: rest => by
    simp [landSubConesAlts, mapAlt, landSubConesAlts_fst producer allowed rest]
  | .litAlt l b :: rest => by
    simp [landSubConesAlts, mapAlt, landSubConesAlts_fst producer allowed rest]

theorem matchCases_mapAlt (f : Code → Code) (v : Val) (h : Heap) (env : VarEnv) (d : Option Code) :
    ∀ alts : List (Alt Code), matchCases v h env (alts.map (mapAlt f)) (d.map f) =
      (matchCases v h env alts d).map fun p => (p.1, f p.2)
  | [] => by cases d <;> simp [matchCases]
  | .litAlt l b :: rest => by
    have ih := matchCases_mapAlt f v h env d rest
    simp only [List.map, mapAlt, matchCases]
    split <;> simp_all
  | .ctorAlt t ob sb b :: rest => by
    have ih := matchCases_mapAlt f v h env d rest
    simp only [List.map, mapAlt, matchCases]
    cases v with
    | imm n => dsimp only; split <;> simp_all
    | ptr a =>
      dsimp only
      cases hl : h.lookup? a with
      | none => rfl
      | some o =>
        dsimp only
        split
        · split
          · rfl
          · split <;> rfl
        · simp_all
    | word ty bits => simp
    | unit => simp

theorem landSubConesWith_cases_code (producer : Embedded → Candidate) (allowed : Bool) (scrut : VarId)
    (alts : List (Alt Code)) (d : Option Code) :
    (landSubConesWith producer allowed (.cases scrut alts d)).code =
      .cases scrut (alts.map (mapAlt fun c => (landSubConesWith producer allowed c).code))
        (d.map fun c => (landSubConesWith producer allowed c).code) := by
  cases d <;> simp [landSubConesWith, landSubConesAlts_fst]

/-- **Sub-cone landing soundness (with join points).** Whatever the untrusted producer proposes
and whatever the benchmark gate decides, if the original code evaluates under `jps`, the landed
code evaluates under the landed join-point environment with the same postcondition. -/
theorem landSubConesWith_sound_jps (producer : Embedded → Candidate) (allowed : Bool) {prog : ProgEnv}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hev : OmniEval prog env jps h c Q) :
    OmniEval prog env (landJps (fun c => (landSubConesWith producer allowed c).code) jps) h
      (landSubConesWith producer allowed c).code Q := by
  induction hev with
  | ret h1 h2 h3 => exact .ret h1 h2 h3
  | @letLit env jps h dst ty lit k Q hk ih =>
    cases he : embed (.letLit dst ty lit k) with
    | some e =>
      simp only [landSubConesWith]
      exact landOr_embedded_refines producer allowed he _ (.letLit hk)
    | none =>
      simp only [landSubConesWith, landOr_none producer allowed he, LandResult.wrap]
      exact .letLit ih
  | @letOp env jps h dst ty op args argVals v k Q h1 h2 hk ih =>
    cases he : embed (.letOp dst ty op args k) with
    | some e =>
      simp only [landSubConesWith]
      exact landOr_embedded_refines producer allowed he _ (.letOp h1 h2 hk)
    | none =>
      simp only [landSubConesWith, landOr_none producer allowed he, LandResult.wrap]
      exact .letOp h1 h2 ih
  | alloc h1 h2 h3 _ ih =>
    simp only [landSubConesWith, LandResult.wrap]; exact .alloc h1 h2 h3 ih
  | reuse h1 h2 h3 h4 _ ih =>
    simp only [landSubConesWith, LandResult.wrap]; exact .reuse h1 h2 h3 h4 ih
  | rcInc h1 h2 _ ih =>
    simp only [landSubConesWith, LandResult.wrap]; exact .rcInc h1 h2 ih
  | rcDec h1 h2 _ ih =>
    simp only [landSubConesWith, LandResult.wrap]; exact .rcDec h1 h2 ih
  | callInternal h1 h2 h3 h4 _ _ ih =>
    simp only [landSubConesWith, LandResult.wrap]; exact .callInternal h1 h2 h3 h4 ih
  | callExtern h1 h2 h3 _ ih =>
    simp only [landSubConesWith, LandResult.wrap]; exact .callExtern h1 h2 h3 ih
  | @cases env jps h scrut scrutVal alts d env' branch Q h1 h2 _ ih =>
    rw [landSubConesWith_cases_code]
    refine .cases h1 ?_ ih
    rw [matchCases_mapAlt, h2]; rfl
  | @jp env jps h id params body k Q _ ih =>
    simp only [landSubConesWith, LandResult.combine]
    refine .jp ?_
    simpa only [landJps, landJps_filter] using ih
  | @jmp env jps h id args argVals params capEnv capJps body env' Q h1 h2 h3 _ ih =>
    simp only [landSubConesWith]
    refine .jmp h1 (landJps_find _ id jps h2) h3 ?_
    simpa only [landJps, landJps_filter] using ih
  | guardTrue h1 _ ih =>
    simp only [landSubConesWith, LandResult.combine]; exact .guardTrue h1 ih
  | guardFalse h1 _ ih =>
    simp only [landSubConesWith, LandResult.combine]; exact .guardFalse h1 ih

/-- **Sub-cone landing soundness.** At the top level (empty join-point environment) the landed
code refines the original for every producer and every gate decision. -/
theorem landSubConesWith_sound (producer : Embedded → Candidate) (allowed : Bool) {prog : ProgEnv}
    {env : VarEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hev : OmniEval prog env [] h c Q) :
    OmniEval prog env [] h (landSubConesWith producer allowed c).code Q := by
  have := landSubConesWith_sound_jps producer allowed hev
  rwa [landJps_nil] at this

/-- The landed body as the repository's `RefinesOn` observational refinement, on every admitted
configuration. -/
theorem landSubConesWith_refinesOn (producer : Embedded → Candidate) (allowed : Bool) (prog : ProgEnv)
    (Admitted : List Addr → VarEnv → Heap → Prop) (c : Code) :
    RefinesOn prog prog Admitted c (landSubConesWith producer allowed c).code :=
  fun _ _ _ _ _ _ hev => landSubConesWith_sound producer allowed hev

theorem landWith_refused_landed (producer : Embedded → Candidate) (c : Code) :
    (landWith producer false c).landed = false := by
  unfold landWith; cases embed c with
  | none => rfl
  | some e => simp [withAdmission_false]

theorem landOr_refused (producer : Embedded → Candidate) (c : Code) (rec : Unit → LandResult)
    (hrec : (embed c).isNone → (rec ()).code = c ∧ (rec ()).landed = false) :
    (landOr producer false c rec).code = c ∧ (landOr producer false c rec).landed = false := by
  unfold landOr
  cases he : embed c with
  | some e =>
    dsimp only; split
    · exact ⟨rfl, rfl⟩
    · exact ⟨landWith_refused producer c, landWith_refused_landed producer c⟩
  | none => exact hrec (by simp [he])

mutual

/-- **Refused admission.** When the benchmark gate fails nothing lands in any sub-cone. -/
theorem landSubConesWith_refused (producer : Embedded → Candidate) :
    ∀ c : Code, (landSubConesWith producer false c).code = c ∧
      (landSubConesWith producer false c).landed = false
  | .letLit dst ty lit k => by
    simp only [landSubConesWith]
    refine landOr_refused producer _ _ fun _ => ?_
    have := landSubConesWith_refused producer k
    simp [LandResult.wrap, this.1, this.2]
  | .letOp dst ty op args k => by
    simp only [landSubConesWith]
    refine landOr_refused producer _ _ fun _ => ?_
    have := landSubConesWith_refused producer k
    simp [LandResult.wrap, this.1, this.2]
  | .alloc dst tag objs scalars k => by
    have := landSubConesWith_refused producer k
    simp [landSubConesWith, LandResult.wrap, this.1, this.2]
  | .reuse dst slot tag objs scalars k => by
    have := landSubConesWith_refused producer k
    simp [landSubConesWith, LandResult.wrap, this.1, this.2]
  | .rcInc src n k => by
    have := landSubConesWith_refused producer k
    simp [landSubConesWith, LandResult.wrap, this.1, this.2]
  | .rcDec src n k => by
    have := landSubConesWith_refused producer k
    simp [landSubConesWith, LandResult.wrap, this.1, this.2]
  | .call dst ty fn args k => by
    have := landSubConesWith_refused producer k
    simp [landSubConesWith, LandResult.wrap, this.1, this.2]
  | .cases scrut alts none => by
    have := landSubConesAlts_refused producer alts
    simp [landSubConesWith, this.1, this.2]
  | .cases scrut alts (some d) => by
    have := landSubConesAlts_refused producer alts
    have hd := landSubConesWith_refused producer d
    simp [landSubConesWith, this.1, this.2, hd.1, hd.2]
  | .jp id params body k => by
    have h1 := landSubConesWith_refused producer body
    have h2 := landSubConesWith_refused producer k
    simp [landSubConesWith, LandResult.combine, h1.1, h1.2, h2.1, h2.2]
  | .guard cond fast fb => by
    have h1 := landSubConesWith_refused producer fast
    have h2 := landSubConesWith_refused producer fb
    simp [landSubConesWith, LandResult.combine, h1.1, h1.2, h2.1, h2.2]
  | .jmp id args => by simp [landSubConesWith]
  | .ret x => by simp [landSubConesWith]
  | .unreachable => by simp [landSubConesWith]

theorem landSubConesAlts_refused (producer : Embedded → Candidate) :
    ∀ alts : List (Alt Code), (landSubConesAlts producer false alts).1 = alts ∧
      (landSubConesAlts producer false alts).2.2.2 = false
  | [] => by simp [landSubConesAlts]
  | .ctorAlt t ob sb b :: rest => by
    have h1 := landSubConesWith_refused producer b
    have h2 := landSubConesAlts_refused producer rest
    simp [landSubConesAlts, h1.1, h1.2, h2.1, h2.2]
  | .litAlt l b :: rest => by
    have h1 := landSubConesWith_refused producer b
    have h2 := landSubConesAlts_refused producer rest
    simp [landSubConesAlts, h1.1, h1.2, h2.1, h2.2]

end

/-- `allowed = false` leaves the code unchanged. -/
theorem landSubConesWith_not_admitted (producer : Embedded → Candidate) (allowed : Bool) (c : Code)
    (h : allowed = false) : (landSubConesWith producer allowed c).code = c := by
  subst h; exact (landSubConesWith_refused producer c).1

/-- `allowed = false` lands nothing. -/
theorem landSubConesWith_not_admitted_landed (producer : Embedded → Candidate) (allowed : Bool) (c : Code)
    (h : allowed = false) : (landSubConesWith producer allowed c).landed = false := by
  subst h; exact (landSubConesWith_refused producer c).2


/-! ## Module-level landing

`landDagModule` rewrites every non-skipped declaration at once, so a landed body's internal calls
resolve to landed callees. The theorems below relate the original program to the landed one. -/

/-- Embeddable code performs no calls, so it never reads the program environment. -/
theorem embedCode_prog_indep {prog prog' : ProgEnv} :
    ∀ (c : Code) (s : EmbedState) (env : VarEnv) (jps : JPEnv) (h : Heap) (Q : Val → Heap → Prop),
      (embedCode s c).isSome → OmniEval prog env jps h c Q → OmniEval prog' env jps h c Q
  | .letLit dst ty lit k, s, env, jps, h, Q, he, hev => by
    simp only [embedCode] at he
    split at he
    · cases hev with
      | letLit hk => exact .letLit (embedCode_prog_indep k _ _ jps h Q he hk)
    · cases he
  | .letOp dst ty op args k, s, env, jps, h, Q, he, hev => by
    simp only [embedCode] at he
    split at he
    · cases hev with
      | letOp h1 h2 hk => exact .letOp h1 h2 (embedCode_prog_indep k _ _ jps h Q he hk)
    · cases he
  | .ret y, _, _, _, _, _, _, hev => by
    cases hev with
    | ret h1 h2 h3 => exact .ret h1 h2 h3
  | .alloc .., _, _, _, _, _, he, _ | .reuse .., _, _, _, _, _, he, _
  | .rcInc .., _, _, _, _, _, he, _ | .rcDec .., _, _, _, _, _, he, _
  | .call .., _, _, _, _, _, he, _ | .cases .., _, _, _, _, _, he, _
  | .jp .., _, _, _, _, _, he, _ | .jmp .., _, _, _, _, _, he, _
  | .guard .., _, _, _, _, _, he, _ | .unreachable, _, _, _, _, _, he, _ => by
    simp [embedCode] at he

/-- `landOr` on a cone that embeds refines the original under any program and join-point
environment. -/
theorem landOr_embedded_refines_prog (producer : Embedded → Candidate) (allowed : Bool) {c : Code}
    {e : Embedded} (he : embed c = some e) (rec : Unit → LandResult) {prog prog' : ProgEnv} {env : VarEnv}
    {jps jps' : JPEnv} {h : Heap} {Q : Val → Heap → Prop} (hev : OmniEval prog env jps h c Q) :
    OmniEval prog' env jps' h (landOr producer allowed c rec).code Q := by
  have hs : (embedCode {} c).isSome := by
    unfold embed at he; cases hc : embedCode {} c <;> simp [hc] at he ⊢
  exact landOr_embedded_refines producer allowed he rec (embedCode_prog_indep c {} env jps h Q hs hev)

/-- **Sub-cone landing soundness across programs.** If every internal callee of `prog'` is the
`prog` declaration with the same parameters and a body landed by `landSubConesWith` (under its own
gate decision `b`, `false` for a skipped declaration), and external calls are unchanged, then
whatever the original code does under `prog`, the landed code does under `prog'`. -/
theorem landSubConesWith_sound_prog (producer : Embedded → Candidate) {prog prog' : ProgEnv}
    (hext : prog'.extCall = prog.extCall)
    (hsome : ∀ fn d, prog.decls.find? (·.name == fn) = some d →
      ∃ d' b, prog'.decls.find? (·.name == fn) = some d' ∧ d'.params = d.params ∧
        d'.body = (landSubConesWith producer b d.body).code)
    (hnone : ∀ fn, prog.decls.find? (·.name == fn) = none → prog'.decls.find? (·.name == fn) = none)
    {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hev : OmniEval prog env jps h c Q) : ∀ allowed : Bool,
    OmniEval prog' env (landJps (fun c => (landSubConesWith producer allowed c).code) jps) h
      (landSubConesWith producer allowed c).code Q := by
  induction hev with
  | ret h1 h2 h3 => exact fun _ => .ret h1 h2 h3
  | @letLit env jps h dst ty lit k Q hk ih =>
    intro allowed
    cases he : embed (.letLit dst ty lit k) with
    | some e =>
      simp only [landSubConesWith]
      exact landOr_embedded_refines_prog producer allowed he _ (.letLit hk)
    | none =>
      simp only [landSubConesWith, landOr_none producer allowed he, LandResult.wrap]
      exact .letLit (ih allowed)
  | @letOp env jps h dst ty op args argVals v k Q h1 h2 hk ih =>
    intro allowed
    cases he : embed (.letOp dst ty op args k) with
    | some e =>
      simp only [landSubConesWith]
      exact landOr_embedded_refines_prog producer allowed he _ (.letOp h1 h2 hk)
    | none =>
      simp only [landSubConesWith, landOr_none producer allowed he, LandResult.wrap]
      exact .letOp h1 h2 (ih allowed)
  | alloc h1 h2 h3 _ ih =>
    intro allowed; simp only [landSubConesWith, LandResult.wrap]; exact .alloc h1 h2 h3 (ih allowed)
  | reuse h1 h2 h3 h4 _ ih =>
    intro allowed; simp only [landSubConesWith, LandResult.wrap]; exact .reuse h1 h2 h3 h4 (ih allowed)
  | rcInc h1 h2 _ ih =>
    intro allowed; simp only [landSubConesWith, LandResult.wrap]; exact .rcInc h1 h2 (ih allowed)
  | rcDec h1 h2 _ ih =>
    intro allowed; simp only [landSubConesWith, LandResult.wrap]; exact .rcDec h1 h2 (ih allowed)
  | callInternal h1 h2 h3 _ _ ihB ihK =>
    intro allowed
    obtain ⟨d', b, hf', hp, hb⟩ := hsome _ _ h2
    simp only [landSubConesWith, LandResult.wrap]
    have hbody := ihB b
    rw [landJps_nil, ← hb] at hbody
    exact .callInternal h1 hf' (by rw [hp]; exact h3) hbody fun v hm hq => ihK v hm hq allowed
  | callExtern h1 h2 h3 _ ih =>
    intro allowed
    simp only [landSubConesWith, LandResult.wrap]
    exact .callExtern h1 (hnone _ h2) (by rw [hext]; exact h3) fun v hm hq => ih v hm hq allowed
  | @cases env jps h scrut scrutVal alts d env' branch Q h1 h2 _ ih =>
    intro allowed
    rw [landSubConesWith_cases_code]
    refine .cases h1 ?_ (ih allowed)
    rw [matchCases_mapAlt, h2]; rfl
  | @jp env jps h id params body k Q _ ih =>
    intro allowed
    simp only [landSubConesWith, LandResult.combine]
    refine .jp ?_
    simpa only [landJps, landJps_filter] using ih allowed
  | @jmp env jps h id args argVals params capEnv capJps body env' Q h1 h2 h3 _ ih =>
    intro allowed
    simp only [landSubConesWith]
    refine .jmp h1 (landJps_find _ id jps h2) h3 ?_
    simpa only [landJps, landJps_filter] using ih allowed
  | guardTrue h1 _ ih =>
    intro allowed; simp only [landSubConesWith, LandResult.combine]; exact .guardTrue h1 (ih allowed)
  | guardFalse h1 _ ih =>
    intro allowed; simp only [landSubConesWith, LandResult.combine]; exact .guardFalse h1 (ih allowed)

/-- Declaration lookup in `landDagModule`: the original declaration, landed unless skipped. -/
theorem find?_landDagModule (producer : Embedded → Candidate) (skip : List String) (allowed : Bool)
    (fn : String) : ∀ ds : List Decl,
    (ds.map fun d => if skip.contains d.name then d
      else { d with body := (landSubConesWith producer allowed d.body).code }).find? (·.name == fn) =
    (ds.find? (·.name == fn)).map fun d => if skip.contains d.name then d
      else { d with body := (landSubConesWith producer allowed d.body).code }
  | [] => rfl
  | d :: ds => by
    have ih := find?_landDagModule producer skip allowed fn ds
    by_cases hs : skip.contains d.name = true <;> by_cases hn : (d.name == fn) = true <;>
      simp_all [List.find?_cons]

/-- Every declaration of `landDagModule` is the original one with the same parameters and a body
landed by `landSubConesWith` (under `allowed`, or `false` for a skipped declaration). -/
theorem landDagModule_decl (producer : Embedded → Candidate) (skip : List String) (allowed : Bool)
    (m : Module) (fn : String) (d : Decl) (hd : m.decls.find? (·.name == fn) = some d) :
    ∃ d' b, (landDagModule producer skip allowed m).decls.find? (·.name == fn) = some d' ∧
      d'.params = d.params ∧ d'.body = (landSubConesWith producer b d.body).code := by
  simp only [landDagModule]
  rw [find?_landDagModule, hd]
  by_cases hs : skip.contains d.name = true
  · exact ⟨d, false, congrArg some (ite_eq_left hs), rfl, (landSubConesWith_refused producer d.body).1.symm⟩
  · exact ⟨_, allowed, congrArg some (ite_eq_right hs), rfl, rfl⟩

theorem landDagModule_none (producer : Embedded → Candidate) (skip : List String) (allowed : Bool)
    (m : Module) (fn : String) (hd : m.decls.find? (·.name == fn) = none) :
    (landDagModule producer skip allowed m).decls.find? (·.name == fn) = none := by
  simp only [landDagModule]
  rw [find?_landDagModule, hd]; rfl

/-- **Module-level landing soundness.** Under the program of `landDagModule` (every non-skipped
declaration landed simultaneously, same external calls), the landed code refines the original
code under the program of `m`, for every producer and every gate decision. -/
theorem landDagModule_sound (producer : Embedded → Candidate) (skip : List String) (allowed : Bool)
    (m : Module) (ext : String → List Val → Heap → (Val → Heap → Prop) → Prop) {env : VarEnv}
    {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hev : OmniEval { decls := m.decls, extCall := ext } env jps h c Q) :
    OmniEval { decls := (landDagModule producer skip allowed m).decls, extCall := ext } env
      (landJps (fun c => (landSubConesWith producer allowed c).code) jps) h
      (landSubConesWith producer allowed c).code Q :=
  landSubConesWith_sound_prog producer (prog := { decls := m.decls, extCall := ext })
    (prog' := { decls := (landDagModule producer skip allowed m).decls, extCall := ext }) rfl
    (landDagModule_decl producer skip allowed m) (landDagModule_none producer skip allowed m) hev allowed

/-- **Module-level refinement.** Every declaration of `m` is refined (`RefinesOn`, on every admitted
configuration) by its counterpart in `landDagModule`, with all callees landed simultaneously. -/
theorem landDagModule_refinesOn (producer : Embedded → Candidate) (skip : List String) (allowed : Bool)
    (m : Module) (ext : String → List Val → Heap → (Val → Heap → Prop) → Prop)
    (Admitted : List Addr → VarEnv → Heap → Prop) {fn : String} {d : Decl}
    (hd : m.decls.find? (·.name == fn) = some d) :
    ∃ d', (landDagModule producer skip allowed m).decls.find? (·.name == fn) = some d' ∧
      d'.params = d.params ∧
      RefinesOn { decls := m.decls, extCall := ext }
        { decls := (landDagModule producer skip allowed m).decls, extCall := ext } Admitted d.body d'.body := by
  obtain ⟨d', b, hf, hp, hb⟩ := landDagModule_decl producer skip allowed m fn d hd
  refine ⟨d', hf, hp, fun _ _ _ _ _ _ hev => ?_⟩
  have := landSubConesWith_sound_prog producer (prog := { decls := m.decls, extCall := ext })
    (prog' := { decls := (landDagModule producer skip allowed m).decls, extCall := ext }) rfl
    (landDagModule_decl producer skip allowed m) (landDagModule_none producer skip allowed m) hev b
  rwa [landJps_nil, ← hb] at this

/-- A failed benchmark gate (`allowed = false`) leaves every declaration of the module unchanged. -/
theorem landDagModule_not_admitted (producer : Embedded → Candidate) (skip : List String) (m : Module) :
    (landDagModule producer skip false m).decls = m.decls := by
  simp only [landDagModule, (landSubConesWith_refused producer _).1]
  conv => rhs; rw [← List.map_id m.decls]
  congr 1
  funext d
  split <;> rfl

end LeanNative.Proofs.Passes.DagLandProofs
