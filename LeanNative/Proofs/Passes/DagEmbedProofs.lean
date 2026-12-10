import LeanNative.Transform.DagEmbed
import LeanNative.Semantics.OmniEval
import LeanNative.Proofs.Passes.CongruenceDagProofs

/-!
# Soundness of the `LNIR0` to `CongruenceDag` Embedding (`LeanNative.Proofs.Passes.DagEmbedProofs`)

Pure-kernel proofs against the frozen `OmniEval` / `evalPrimOp` semantics:
1. `embed_sound`: if `embed c = some e` and the DAG environment `denv` agrees with the `LNIR0`
   environment `env` on `e.inputs` (each is an `i64` word, equal on both sides), then the root
   evaluates to `.bits .i64 v`, every embedded node is non-poison, and for every program, join-point
   environment, heap and postcondition, `OmniEval prog env jps h c Q ↔ Q (.word .i64 v) h`.
2. `embed_gate_sound`: composing with `dagRewriteGate_sound`, the node chosen by the gate over the
   embedded DAG extended with producer nodes still evaluates to `.bits .i64 v` for that same `v`,
   at either polarity, given `nonPoison` facts on embedded nodes only.
-/

namespace LeanNative.Proofs.Passes.DagEmbedProofs

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Backend.TargetIR
open LeanNative.Backend.VeIRValidator
open LeanNative.Transform
open LeanNative.Transform.CongruenceDag
open LeanNative.Transform.DagEmbed
open LeanNative.Proofs.Passes.CongruenceDagProofs

/-! ## DAG prefix stability -/

theorem evalFrom_append (env : Nat → VeIRWord) (w : IntWidth) :
    ∀ (l1 l2 : List DagNode) (vals : Nat → VeIRWord) (k : Nat),
      evalFrom env w vals k (l1 ++ l2) = evalFrom env w (evalFrom env w vals k l1) (k + l1.length) l2
  | [], _, _, _ => rfl
  | _ :: rest, l2, _, k => by
    simp only [List.cons_append, evalFrom, List.length_cons]
    rw [evalFrom_append env w rest l2 _ (k + 1), show k + 1 + rest.length = k + (rest.length + 1) by omega]

theorem evalDag_append_lt (denv : Nat → VeIRWord) (w : IntWidth) (ns extra : Array DagNode) {n : Nat}
    (hn : n < ns.size) : evalDag denv ⟨w, ns ++ extra⟩ n = evalDag denv ⟨w, ns⟩ n := by
  simp only [evalDag, Array.toList_append]
  rw [evalFrom_append, evalFrom_lt denv w _ _ _ _ (by simpa using hn)]

theorem evalDag_push_size (denv : Nat → VeIRWord) (w : IntWidth) (ns : Array DagNode) (nd : DagNode)
    (h1 : nd.op.arity < 1 ∨ nd.lhs < ns.size) (h2 : nd.op.arity < 2 ∨ nd.rhs < ns.size) :
    evalDag denv ⟨w, ns.push nd⟩ ns.size =
      evalOp denv w nd.op (evalDag denv ⟨w, ns⟩ nd.lhs) (evalDag denv ⟨w, ns⟩ nd.rhs) := by
  have hat : nodeAt ⟨w, ns.push nd⟩ ns.size = some nd := by
    simp only [nodeAt, Array.getElem?_push_size, Option.filter_some, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq]
    simp only [h1, h2, and_self, ↓reduceIte]
  rw [evalDag_node hat]
  refine evalOp_congr (h1.imp_right fun h => ?_) (h2.imp_right fun h => ?_) <;>
    rw [Array.push_eq_append] <;> exact evalDag_append_lt denv w ns _ h

/-! ## Scalar helpers -/

theorem clampWidth_i64 (x : BitVec 64) : clampWidth .i64 x = x := by
  change x &&& BitVec.allOnes 64 = x
  exact BitVec.and_allOnes

theorem clamp_i64 (x : BitVec 64) : ScalarTy.i64.clamp x = x := by
  change x &&& BitVec.allOnes 64 = x
  exact BitVec.and_allOnes

theorem masked_ult (b : BitVec 64) : (b &&& ScalarTy.i64.shiftMask64).ult (widthBound64 .i64) = true := by
  simp only [BitVec.ult, BitVec.toNat_and, decide_eq_true_eq]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem lookup_bind_self (env : VarEnv) (x : VarId) (v : Val) : (env.bind x v).lookup? x = some v := by
  simp [VarEnv.bind, VarEnv.lookup?]

theorem lookup_bind_ne (env : VarEnv) {x y : VarId} (hyx : y ≠ x) (v : Val) :
    (env.bind x v).lookup? y = env.lookup? y := by
  have hxy : x ≠ y := fun h => hyx h.symm
  unfold VarEnv.bind VarEnv.lookup?
  have h1 : (x == y) = false := beq_false_of_ne hxy
  simp only [List.find?_cons, h1]
  congr 1
  induction env with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.filter_cons]
    by_cases hpx : p.1 == x
    · have hpne : (p.1 != x) = false := by simp [bne, hpx]
      have hpy : (p.1 == y) = false := by
        have : p.1 = x := eq_of_beq hpx
        rw [this]; exact h1
      simp [hpne, hpy, ih]
    · have hpne : (p.1 != x) = true := by simp [bne, hpx]
      simp only [hpne, List.find?_cons]
      cases hpy : p.1 == y <;> simp [hpy, ih]

/-! ## Embedding invariant -/

/-- `denv` and the initial `LNIR0` environment `env0` hold the same `i64` word for input `x`. -/
def Agree (denv : Nat → VeIRWord) (env0 : VarEnv) (x : VarId) : Prop :=
  ∃ b, env0.lookup? x = some (.word .i64 b) ∧ denv x = .bits .i64 b

/-- Every node of `s` evaluates to a defined `i64` word. -/
def AllBits (denv : Nat → VeIRWord) (s : EmbedState) : Prop :=
  ∀ n < s.nodes.size, ∃ b, evalDag denv s.dag n = .bits .i64 b

/-- Bound variables name earlier nodes holding their current value; unbound ones are unchanged. -/
def Inv (denv : Nat → VeIRWord) (env0 env : VarEnv) (s : EmbedState) : Prop :=
  (∀ x n, s.binds.lookup x = some n → n < s.nodes.size ∧
    ∃ b, env.lookup? x = some (.word .i64 b) ∧ evalDag denv s.dag n = .bits .i64 b) ∧
  (∀ x, s.binds.lookup x = none → env.lookup? x = env0.lookup? x) ∧
  AllBits denv s

/-- `t` extends `s`: more nodes, same values on old nodes, more inputs. -/
def Ext (denv : Nat → VeIRWord) (s t : EmbedState) : Prop :=
  s.nodes.size ≤ t.nodes.size ∧ (∀ n < s.nodes.size, evalDag denv t.dag n = evalDag denv s.dag n) ∧
  ∀ x ∈ s.inputs, x ∈ t.inputs

theorem Ext.refl (denv : Nat → VeIRWord) (s : EmbedState) : Ext denv s s :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ h => h⟩

theorem Ext.trans {denv : Nat → VeIRWord} {s t u : EmbedState} (h1 : Ext denv s t) (h2 : Ext denv t u) :
    Ext denv s u :=
  ⟨Nat.le_trans h1.1 h2.1, fun n hn => (h2.2.1 n (Nat.lt_of_lt_of_le hn h1.1)).trans (h1.2.1 n hn),
    fun x hx => h2.2.2 x (h1.2.2 x hx)⟩

section Steps
variable {denv : Nat → VeIRWord} {env0 env : VarEnv}

theorem emit_lt (s : EmbedState) (nd : DagNode) {n : Nat} (hn : n < s.nodes.size) :
    evalDag denv (s.emit nd).dag n = evalDag denv s.dag n := by
  change evalDag denv ⟨.i64, s.nodes.push nd⟩ n = evalDag denv ⟨.i64, s.nodes⟩ n
  rw [Array.push_eq_append]; exact evalDag_append_lt denv .i64 s.nodes _ hn

theorem emit_ext (s : EmbedState) (nd : DagNode) : Ext denv s (s.emit nd) :=
  ⟨by simp [EmbedState.emit], fun _ hn => emit_lt s nd hn, fun _ h => h⟩

/-- Emitting a node whose value is a defined word preserves the invariant. -/
theorem emit_inv {s : EmbedState} {nd : DagNode} (hs : Inv denv env0 env s) {b : BitVec 64}
    (hv : evalDag denv (s.emit nd).dag s.nodes.size = .bits .i64 b) : Inv denv env0 env (s.emit nd) := by
  obtain ⟨hb, hf, ha⟩ := hs
  refine ⟨fun x n hx => ?_, hf, fun n hn => ?_⟩
  · obtain ⟨hn, b, hl, he⟩ := hb x n hx
    exact ⟨by change n < (s.nodes.push nd).size; rw [Array.size_push]; omega, b, hl,
      (emit_lt s nd hn).trans he⟩
  · change n < (s.nodes.push nd).size at hn; rw [Array.size_push] at hn
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
    · rw [emit_lt s nd hn]; exact ha n hn
    · exact ⟨b, hv⟩

/-- Binding `x` to node `n` holding `b`, while the environment now maps `x` to `b`. -/
theorem bind_inv {s : EmbedState} {env' : VarEnv} (hs : Inv denv env0 env s) {x : VarId} {n : Nat}
    {b : BitVec 64} (hn : n < s.nodes.size) (hv : evalDag denv s.dag n = .bits .i64 b)
    (hx : env'.lookup? x = some (.word .i64 b)) (hne : ∀ y, y ≠ x → env'.lookup? y = env.lookup? y) :
    Inv denv env0 env' (s.bind x n) := by
  obtain ⟨hb, hf, ha⟩ := hs
  refine ⟨fun y m hy => ?_, fun y hy => ?_, ha⟩
  · by_cases hyx : y = x
    · subst hyx; simp [EmbedState.bind] at hy; subst hy; exact ⟨hn, b, hx, hv⟩
    · have hb' : (y == x) = false := beq_false_of_ne hyx
      simp [EmbedState.bind, List.lookup_cons, hb'] at hy; rw [hne y hyx]; exact hb y m hy
  · by_cases hyx : y = x
    · subst hyx; simp [EmbedState.bind] at hy
    · have hb' : (y == x) = false := beq_false_of_ne hyx
      simp only [EmbedState.bind, List.lookup_cons, hb'] at hy; rw [hne y hyx]; exact hf y hy

theorem operand_ext (s : EmbedState) (x : VarId) : Ext denv s (s.operand x).1 := by
  unfold EmbedState.operand
  cases s.binds.lookup x
  · have he := emit_ext (denv := denv) s ⟨.var x, 0, 0⟩
    exact ⟨he.1, he.2.1, fun y hy => List.mem_cons_of_mem _ hy⟩
  · exact Ext.refl _ _

theorem emit_value (t : EmbedState) (nd : DagNode) (h1 : nd.op.arity < 1 ∨ nd.lhs < t.nodes.size)
    (h2 : nd.op.arity < 2 ∨ nd.rhs < t.nodes.size) :
    evalDag denv (t.emit nd).dag t.nodes.size =
      evalOp denv .i64 nd.op (evalDag denv t.dag nd.lhs) (evalDag denv t.dag nd.rhs) :=
  evalDag_push_size denv .i64 t.nodes nd h1 h2

theorem emit_size (t : EmbedState) (nd : DagNode) : (t.emit nd).nodes.size = t.nodes.size + 1 :=
  Array.size_push ..

theorem operand_sound {s : EmbedState} (hs : Inv denv env0 env s) (x : VarId)
    (hag : x ∈ (s.operand x).1.inputs → Agree denv env0 x) :
    Inv denv env0 env (s.operand x).1 ∧ Ext denv s (s.operand x).1 ∧
      (s.operand x).2 < (s.operand x).1.nodes.size ∧
      ∃ b, env.lookup? x = some (.word .i64 b) ∧ evalDag denv (s.operand x).1.dag (s.operand x).2 = .bits .i64 b := by
  unfold EmbedState.operand at hag ⊢
  cases hn : s.binds.lookup x <;> simp only [hn] at hag ⊢
  · obtain ⟨b, h0, hd⟩ := hag (List.mem_cons_self ..)
    have hl : env.lookup? x = some (.word .i64 b) := (hs.2.1 x hn).trans h0
    have hv : evalDag denv (s.emit ⟨.var x, 0, 0⟩).dag s.nodes.size = .bits .i64 b := by
      change evalDag denv ⟨.i64, s.nodes.push _⟩ s.nodes.size = _
      rw [evalDag_push_size denv .i64 s.nodes _ (Or.inl (by simp [DagOp.arity])) (Or.inl (by simp [DagOp.arity]))]
      simp [evalOp, evalBin, hd, clampWidth_i64]
    have hi := bind_inv (emit_inv hs hv) (by simp [EmbedState.emit]) hv hl (fun _ _ => rfl)
    have he := emit_ext (denv := denv) s ⟨.var x, 0, 0⟩
    exact ⟨hi, ⟨he.1, he.2.1, fun y hy => List.mem_cons_of_mem _ hy⟩,
      by simp [EmbedState.bind, EmbedState.emit], b, hl, hv⟩
  · rename_i n; obtain ⟨hlt, b, hl, he⟩ := hs.1 x n hn
    exact ⟨hs, Ext.refl _ _, hlt, b, hl, he⟩

/-- Each supported `i64` op agrees with `evalPrimOp` on defined words. -/
theorem embedOp_sound {op : PrimOp} {d : DagOp} {masked : Bool} (hop : embedOp op = some (d, masked))
    (a b : BitVec 64) : ∃ v, (∀ h, evalPrimOp op [.word .i64 a, .word .i64 b] h = some (.word .i64 v)) ∧
      evalOp denv .i64 d (.bits .i64 a)
        (if masked then .bits .i64 (b &&& ScalarTy.i64.shiftMask64) else .bits .i64 b) = .bits .i64 v := by
  have hbeq : (ScalarTy.i64 == ScalarTy.i64) = true := rfl
  have hu := masked_ult b
  unfold embedOp at hop
  split at hop <;> (try (cases hop; done)) <;> cases hop <;>
    exact ⟨_, fun _ => by simp only [evalPrimOp, hbeq, Bool.and_self, ↓reduceIte, clamp_i64] <;> rfl,
      by simp only [evalOp, evalBin, evalShl, evalLshr, clampWidth_i64, hu, ↓reduceIte] <;> rfl⟩

theorem embedBin_sound {s : EmbedState} (hs : Inv denv env0 env s) {op : PrimOp} {d : DagOp}
    {masked : Bool} (hop : embedOp op = some (d, masked)) (xa xb : VarId)
    (hag : ∀ x ∈ (embedBin s d masked xa xb).1.inputs, Agree denv env0 x) :
    Inv denv env0 env (embedBin s d masked xa xb).1 ∧ Ext denv s (embedBin s d masked xa xb).1 ∧
      (embedBin s d masked xa xb).2 < (embedBin s d masked xa xb).1.nodes.size ∧
      ∃ a b v, env.lookup? xa = some (.word .i64 a) ∧ env.lookup? xb = some (.word .i64 b) ∧
        (∀ h, evalPrimOp op [.word .i64 a, .word .i64 b] h = some (.word .i64 v)) ∧
        evalDag denv (embedBin s d masked xa xb).1.dag (embedBin s d masked xa xb).2 = .bits .i64 v := by
  have hfin : ∀ t, Ext denv t (embedBin s d masked xa xb).1 → ∀ x ∈ t.inputs, Agree denv env0 x :=
    fun t ht x hx => hag x (ht.2.2 x hx)
  have exa := operand_ext (denv := denv) s xa
  have exb := operand_ext (denv := denv) (s.operand xa).1 xb
  have extail : Ext denv ((s.operand xa).1.operand xb).1 (embedBin s d masked xa xb).1 := by
    unfold embedBin; cases masked <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact emit_ext _ _
    · exact (emit_ext _ _).trans ((emit_ext _ _).trans (emit_ext _ _))
  obtain ⟨ia, -, la, a, hla, hva⟩ := operand_sound hs xa (hfin _ (exb.trans extail) xa)
  obtain ⟨ib, -, lb, b, hlb, hvb⟩ := operand_sound ia xb (hfin _ extail xb)
  obtain ⟨v, hpv, hdv⟩ := embedOp_sound (denv := denv) hop a b
  have hva' := (exb.2.1 _ la).trans hva
  have hla' := Nat.lt_of_lt_of_le la exb.1
  have hext := exa.trans (exb.trans extail)
  revert hext
  simp only [embedBin]
  generalize s.operand xa = ta at *
  generalize ta.1.operand xb = tb at *
  intro hext
  refine ⟨?_, hext, ?_, a, b, v, hla, hlb, hpv, ?_⟩ <;> cases masked <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at hdv ⊢
  · refine emit_inv ib (b := v) ?_
    rw [emit_value _ _ (Or.inr hla') (Or.inr lb)]; simpa [hva', hvb] using hdv
  · have hm : evalDag denv (tb.1.emit ⟨.const ScalarTy.i64.shiftMask64, 0, 0⟩).dag tb.1.nodes.size =
        .bits .i64 ScalarTy.i64.shiftMask64 := by
      rw [emit_value _ _ (Or.inl (by simp [DagOp.arity])) (Or.inl (by simp [DagOp.arity]))]
      simp [evalOp, clampWidth_i64]
    have i3 := emit_inv ib hm
    have hband := emit_value (denv := denv) (tb.1.emit ⟨.const ScalarTy.i64.shiftMask64, 0, 0⟩)
      ⟨.band, tb.2, tb.1.nodes.size⟩ (Or.inr (by dsimp only; rw [emit_size]; omega)) (Or.inr (by dsimp only; rw [emit_size]; omega))
    simp only [hm, emit_lt _ _ lb, hvb] at hband
    have i4 := emit_inv i3 hband
    refine emit_inv i4 (b := v) ?_
    rw [emit_value _ _ (Or.inr (by dsimp only; simp only [emit_size]; omega)) (Or.inr (by dsimp only; simp only [emit_size]; omega))]
    dsimp only
    rw [emit_lt _ _ (by simp only [emit_size]; omega), emit_lt _ _ (by omega), hva', hband]
    simpa [evalOp, evalBin, clampWidth_i64] using hdv
  · simp [emit_size]
  · simp [emit_size]
  · rw [emit_value _ _ (Or.inr hla') (Or.inr lb)]; simpa [hva', hvb] using hdv
  · have hm : evalDag denv (tb.1.emit ⟨.const ScalarTy.i64.shiftMask64, 0, 0⟩).dag tb.1.nodes.size =
        .bits .i64 ScalarTy.i64.shiftMask64 := by
      rw [emit_value _ _ (Or.inl (by simp [DagOp.arity])) (Or.inl (by simp [DagOp.arity]))]
      simp [evalOp, clampWidth_i64]
    have i3 := emit_inv ib hm
    have hband := emit_value (denv := denv) (tb.1.emit ⟨.const ScalarTy.i64.shiftMask64, 0, 0⟩)
      ⟨.band, tb.2, tb.1.nodes.size⟩ (Or.inr (by dsimp only; rw [emit_size]; omega)) (Or.inr (by dsimp only; rw [emit_size]; omega))
    simp only [hm, emit_lt _ _ lb, hvb] at hband
    have i4 := emit_inv i3 hband
    rw [emit_value _ _ (Or.inr (by dsimp only; simp only [emit_size]; omega)) (Or.inr (by dsimp only; simp only [emit_size]; omega))]
    dsimp only
    rw [emit_lt _ _ (by simp only [emit_size]; omega), emit_lt _ _ (by omega), hva', hband]
    simpa [evalOp, evalBin, clampWidth_i64] using hdv

theorem bind_ext (s : EmbedState) (x : VarId) (n : Nat) : Ext denv s (s.bind x n) :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ h => h⟩

theorem embedBin_ext (s : EmbedState) (d : DagOp) (masked : Bool) (xa xb : VarId) :
    Ext denv s (embedBin s d masked xa xb).1 := by
  refine (operand_ext s xa).trans ((operand_ext _ xb).trans ?_)
  unfold embedBin; cases masked <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact emit_ext _ _
  · exact (emit_ext _ _).trans ((emit_ext _ _).trans (emit_ext _ _))

theorem embedCode_ext : ∀ (c : Code) (s t : EmbedState) (r : Nat), embedCode s c = some (t, r) →
    Ext denv s t
  | .letLit dst ty lit k, s, t, r, he => by
    simp only [embedCode] at he; split at he
    · exact (emit_ext _ _).trans ((bind_ext _ _ _).trans (embedCode_ext k _ t r he))
    · cases he
  | .letOp dst ty op args k, s, t, r, he => by
    simp only [embedCode] at he; split at he
    · exact (embedBin_ext _ _ _ _ _).trans ((bind_ext _ _ _).trans (embedCode_ext k _ t r he))
    · cases he
  | .ret x, s, t, r, he => by
    simp only [embedCode, Option.some.injEq] at he; have := operand_ext (denv := denv) s x; rw [he] at this; exact this
  | .alloc .., _, _, _, he | .reuse .., _, _, _, he
  | .rcInc .., _, _, _, he | .rcDec .., _, _, _, he
  | .call .., _, _, _, he | .cases .., _, _, _, he
  | .jp .., _, _, _, he | .jmp .., _, _, _, he
  | .guard .., _, _, _, he | .unreachable, _, _, _, he => by
    simp [embedCode] at he

theorem bind_lookup_ne (env : VarEnv) (x : VarId) (v : Val) : ∀ y, y ≠ x → (env.bind x v).lookup? y = env.lookup? y :=
  fun _ hy => lookup_bind_ne env hy v

theorem ret_iff {prog : ProgEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop} {x : VarId} {b : BitVec 64}
    (hx : env.lookup? x = some (.word .i64 b)) : OmniEval prog env jps h (.ret x) Q ↔ Q (.word .i64 b) h := by
  constructor
  · intro he; cases he with | ret hl _ hq => rw [hx] at hl; cases hl; exact hq
  · intro hq; exact .ret hx rfl hq

/-- Main induction: embedding `c` from a state satisfying the invariant for `env` yields a defined
root value `v`, and `c` evaluates under `env` exactly to `.word .i64 v`. -/
theorem embedCode_sound : ∀ (c : Code) (s t : EmbedState) (r : Nat) (env : VarEnv),
    Inv denv env0 env s → embedCode s c = some (t, r) → (∀ x ∈ t.inputs, Agree denv env0 x) →
    Ext denv s t ∧ AllBits denv t ∧ r < t.nodes.size ∧ ∃ v, evalDag denv t.dag r = .bits .i64 v ∧
      ∀ prog jps h Q, OmniEval prog env jps h c Q ↔ Q (.word .i64 v) h
  | .letLit dst ty lit k, s, t, r, env, hs, he, hag => by
    simp only [embedCode] at he
    split at he
    · rename_i c hlit
      have hlv : evalLit lit = .word .i64 c := by
        cases lit with
        | word ty' c' => cases ty' <;> simp [embedLit] at hlit; subst hlit; simp [evalLit, clamp_i64]
        | _ => simp [embedLit] at hlit
      have hv : evalDag denv (s.emit ⟨.const c, 0, 0⟩).dag s.nodes.size = .bits .i64 c := by
        rw [emit_value _ _ (Or.inl (by simp [DagOp.arity])) (Or.inl (by simp [DagOp.arity]))]
        simp [evalOp, clampWidth_i64]
      have hi := bind_inv (env' := env.bind dst (evalLit lit)) (emit_inv hs hv)
        (by simp [emit_size]) hv (by rw [hlv]; exact lookup_bind_self ..) (bind_lookup_ne _ _ _)
      obtain ⟨hx, ha, hr, v, hvr, hev⟩ := embedCode_sound k _ t r _ hi he hag
      refine ⟨(emit_ext _ _).trans hx, ha, hr, v, hvr, fun prog jps h Q => ?_⟩
      rw [← hev prog jps h Q]
      exact ⟨fun h1 => by cases h1 with | letLit h2 => exact h2, fun h2 => .letLit h2⟩
    · cases he
  | .letOp dst ty op args k, s, t, r, env, hs, he, hag => by
    simp only [embedCode] at he
    split at he
    · rename_i d masked xa xb hop
      have hkx : Ext denv (embedBin s d masked xa xb).1 t := (bind_ext _ _ _).trans (embedCode_ext k _ t r he)
      obtain ⟨bi, -, bl, a, b, v, hla, hlb, hpv, hvv⟩ :=
        embedBin_sound hs hop xa xb (fun x hx => hag x (hkx.2.2 x hx))
      have hi := bind_inv (env' := env.bind dst (.word .i64 v)) bi bl hvv (lookup_bind_self ..)
        (bind_lookup_ne _ _ _)
      obtain ⟨hx, ha, hr, w, hvr, hev⟩ := embedCode_sound k _ t r _ hi he hag
      refine ⟨(embedBin_ext _ _ _ _ _).trans hx, ha, hr, w, hvr, fun prog jps h Q => ?_⟩
      rw [← hev prog jps h Q]
      have hargs : [xa, xb].mapM env.lookup? = some [.word .i64 a, .word .i64 b] := by
        simp [hla, hlb]
      constructor
      · intro h1; cases h1 with
        | letOp h2 h3 h4 => rw [hargs] at h2; cases h2; rw [hpv] at h3; cases h3; exact h4
      · intro h2; exact .letOp hargs (hpv h) h2
    · cases he
  | .ret x, s, t, r, env, hs, he, hag => by
    simp only [embedCode, Option.some.injEq] at he
    obtain ⟨hi, hx, hr, b, hl, hv⟩ := operand_sound hs x (by rw [he]; exact hag x)
    rw [he] at hi hx hr hv
    exact ⟨hx, hi.2.2, hr, b, hv, fun _ _ _ _ => ret_iff hl⟩
  | .alloc .., _, _, _, _, _, he, _ | .reuse .., _, _, _, _, _, he, _
  | .rcInc .., _, _, _, _, _, he, _ | .rcDec .., _, _, _, _, _, he, _
  | .call .., _, _, _, _, _, he, _ | .cases .., _, _, _, _, _, he, _
  | .jp .., _, _, _, _, _, he, _ | .jmp .., _, _, _, _, _, he, _
  | .guard .., _, _, _, _, _, he, _ | .unreachable, _, _, _, _, _, he, _ => by
    simp [embedCode] at he

end Steps

/-! ## End-to-end theorems -/

/-- **Embedding soundness.** If `embed c = some e` and `denv` agrees with `env` on `e.inputs`, the
root of `e.dag` is a defined `i64` word `v`, no embedded node is poison, and `c` returns exactly
`.word .i64 v` under `OmniEval` for every program, join-point environment, heap and postcondition. -/
theorem embed_sound {c : Code} {e : Embedded} (he : embed c = some e) {denv : Nat → VeIRWord}
    {env : VarEnv} (hag : ∀ x ∈ e.inputs, Agree denv env x) :
    e.root < e.dag.nodes.size ∧ (∀ n < e.dag.nodes.size, evalDag denv e.dag n ≠ .poison) ∧
      ∃ v, evalDag denv e.dag e.root = .bits .i64 v ∧
        ∀ prog jps h Q, OmniEval prog env jps h c Q ↔ Q (.word .i64 v) h := by
  unfold embed at he
  obtain ⟨⟨t, r⟩, hc, rfl⟩ := Option.map_eq_some_iff.1 he
  have h0 : Inv denv env env {} :=
    ⟨fun _ _ h => by simp at h, fun _ _ => rfl, fun _ h => by simp at h⟩
  obtain ⟨-, ha, hr, v, hv, hev⟩ := embedCode_sound c {} t r env h0 hc hag
  refine ⟨hr, fun n hn => ?_, v, hv, hev⟩
  obtain ⟨b, hb⟩ := ha n hn; change evalDag denv t.dag n ≠ _; rw [hb]; simp

theorem extend_eval_lt (e : Embedded) (extra : Array DagNode) (denv : Nat → VeIRWord) {n : Nat}
    (hn : n < e.dag.nodes.size) : evalDag denv (e.extend extra) n = evalDag denv e.dag n :=
  evalDag_append_lt denv _ _ _ hn

/-- The embedded `nonPoison` context holds on the extended DAG under any agreeing environment. -/
theorem embedded_ctx_holds {c : Code} {e : Embedded} (he : embed c = some e) (extra : Array DagNode)
    {denv : Nat → VeIRWord} {env : VarEnv} (hag : ∀ x ∈ e.inputs, Agree denv env x) :
    ∀ f ∈ e.ctx, f.Holds denv (e.extend extra) := by
  intro f hf
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hf
  have hn' : n < e.dag.nodes.size := List.mem_range.1 hn
  simp only [CtxFact.Holds]; rw [extend_eval_lt e extra denv hn']
  exact (embed_sound he hag).2.1 n hn'

/-- **Gate-accepted rewrites preserve `LNIR0` fragment semantics.** Whatever nodes, trace and
target an untrusted producer proposes, at either polarity, the node chosen by `Embedded.rewrite`
evaluates to `.bits .i64 v`, where `.word .i64 v` is exactly what `c` returns under `OmniEval`. -/
theorem embed_gate_sound {c : Code} {e : Embedded} (he : embed c = some e) {denv : Nat → VeIRWord}
    {env : VarEnv} (hag : ∀ x ∈ e.inputs, Agree denv env x) (extra : Array DagNode) (p : Polarity)
    (maxSteps : Nat) (steps : List DagStep) (tgt : Nat) :
    ∃ v, evalDag denv (e.extend extra) (e.rewrite extra p maxSteps steps tgt) = .bits .i64 v ∧
      ∀ prog jps h Q, OmniEval prog env jps h c Q ↔ Q (.word .i64 v) h := by
  obtain ⟨hr, -, v, hv, hev⟩ := embed_sound he hag
  have hg := dagRewriteGate_sound (embedded_ctx_holds he extra hag) p maxSteps e.root tgt steps
  rw [extend_eval_lt e extra denv hr, hv] at hg
  refine ⟨v, ?_, hev⟩
  unfold Embedded.rewrite
  cases p <;> simp only [polarityRel, wordRefines] at hg
  · exact hg.symm
  · rcases hg with hg | hg
    · cases hg
    · exact hg

/-! ## Positive witness: an xxh64 round

`xxhRoundCode` is a hand-written `LNIR0` fragment modelled on one xxh64 round. It is not extracted
from `LeanSys.Hash.xxh64Slice`, which does not embed (it uses `projObj` and join points); no theorem
here covers `xxh64Slice` itself. -/

def xxhPrime1 : BitVec 64 := 0x9E3779B185EBCA87#64
def xxhPrime2 : BitVec 64 := 0xC2B2AE3D27D4EB4F#64

/-- `round(acc, input) = rotl(acc + input * P2, 31) * P1`, then `+ seed` with `seed = 0`:
`acc` is var `0`, `input` var `1`. -/
def xxhRoundCode : Code :=
  .letLit 2 (.scalar .i64) (.word .i64 xxhPrime2) <|
  .letOp 3 (.scalar .i64) (.mul .i64) [1, 2] <|
  .letOp 4 (.scalar .i64) (.add .i64) [0, 3] <|
  .letLit 5 (.scalar .i64) (.word .i64 31#64) <|
  .letOp 6 (.scalar .i64) (.shl .i64) [4, 5] <|
  .letLit 7 (.scalar .i64) (.word .i64 33#64) <|
  .letOp 8 (.scalar .i64) (.lshr .i64) [4, 7] <|
  .letOp 9 (.scalar .i64) (.bor .i64) [6, 8] <|
  .letLit 10 (.scalar .i64) (.word .i64 xxhPrime1) <|
  .letOp 11 (.scalar .i64) (.mul .i64) [9, 10] <|
  .letLit 12 (.scalar .i64) (.word .i64 0#64) <|
  .letOp 13 (.scalar .i64) (.add .i64) [11, 12] <|
  .ret 13

/-- The xxh64 round embeds: 18 nodes, root `17` (`round + 0`), `round` at node `15`
(`mul 13 14`), `rotl` at node `13`, inputs `acc` and `input`. -/
theorem xxhRound_embeds :
    (embed xxhRoundCode).map (fun e => (e.dag.nodes.size, e.root, e.inputs)) = some (18, 17, [0, 1]) := by
  decide

/-- A producer node `18 = mul 13 14` (a re-derived `round`). -/
def xxhExtra : Array DagNode := #[⟨.mul, 13, 14⟩]

/-- `round + 0 ⟶ round ⟶ node 18`, through `add_zero` and `mul` congruence. -/
def xxhTrace : List DagStep := [.add_zero 17, .refl 13, .refl 14, .cong .eqExact 15 18 1 2, .trans 0 3]

/-- The gate accepts the rewrite of the root to node `18`. -/
theorem xxhRound_rewrite_accepted :
    (embed xxhRoundCode).map (fun e => e.rewrite xxhExtra .eqExact 8 xxhTrace 18) = some 18 := by
  decide

/-- End to end: for every `i64` inputs, the gate-selected node `18` evaluates to exactly the word
`xxhRoundCode` returns under `OmniEval`. -/
theorem xxhRound_rewrite_sound (a b : BitVec 64) :
    ∃ e, embed xxhRoundCode = some e ∧ e.rewrite xxhExtra .eqExact 8 xxhTrace 18 = 18 ∧
      ∃ v, evalDag (fun i => if i = 0 then .bits .i64 a else .bits .i64 b) (e.extend xxhExtra) 18 = .bits .i64 v ∧
        ∀ prog jps h Q, OmniEval prog [(0, .word .i64 a), (1, .word .i64 b)] jps h xxhRoundCode Q ↔
          Q (.word .i64 v) h := by
  cases he : embed xxhRoundCode with
  | none => have := xxhRound_embeds; rw [he] at this; cases this
  | some e =>
    have hr : e.rewrite xxhExtra .eqExact 8 xxhTrace 18 = 18 := by
      have := xxhRound_rewrite_accepted; rw [he] at this; simpa using this
    have hin : e.inputs = [0, 1] := by
      have := xxhRound_embeds; rw [he] at this; simp at this; exact this.2.2
    have hag : ∀ x ∈ e.inputs, Agree (fun i => if i = 0 then .bits .i64 a else .bits .i64 b)
        [(0, .word .i64 a), (1, .word .i64 b)] x := by
      rw [hin]; intro x hx; simp at hx
      rcases hx with rfl | rfl <;> simp [Agree, VarEnv.lookup?]
    obtain ⟨v, hv, hev⟩ := embed_gate_sound he hag xxhExtra .eqExact 8 xxhTrace 18
    exact ⟨e, rfl, hr, v, hr ▸ hv, hev⟩

/-! ## Refuted mutants -/

/-- A wrong producer node `18 = shl 4 11` (`rotl` amount `33` where `31` is needed) cannot be
equated with the real `shl 4 7` (node `8`), and claiming the pre-multiply `rotl` (node `13`) for
the root is rejected too: the gate falls back to the root `17` in both cases. -/
theorem xxhRound_wrong_rewrite_rejected :
    (embed xxhRoundCode).map (fun e =>
        (dagRewriteGate (e.extend #[⟨.shl, 4, 11⟩]) e.ctx .refines 8).withFallback 8
          [.refl 4, .refl 11, .cong .refines 8 18 0 1] 18) = some 8 ∧
      (embed xxhRoundCode).map (fun e => e.rewrite #[] .refines 8 [.add_zero 17] 13) = some 17 ∧
      (embed xxhRoundCode).map (fun e =>
        decide (evalDag (fun _ => .bits .i64 1#64) (e.extend #[⟨.shl, 4, 11⟩]) 8 ≠
          evalDag (fun _ => .bits .i64 1#64) (e.extend #[⟨.shl, 4, 11⟩]) 18)) = some true := by
  decide

/-- `udiv`, a non-`i64` op and a `cases` are outside the fragment: `embed` returns `none`. -/
theorem embed_rejects_unsupported :
    (embed (.letOp 2 (.scalar .i64) (.udiv .i64) [0, 1] (.ret 2))).isNone = true ∧
      (embed (.letOp 2 (.scalar .i32) (.add .i32) [0, 1] (.ret 2))).isNone = true ∧
      (embed (.letOp 2 (.scalar .i64) (.add .i32) [0, 1] (.ret 2))).isNone = true ∧
      (embed (.cases 0 [] (some (.ret 0)))).isNone = true := by
  decide

end LeanNative.Proofs.Passes.DagEmbedProofs
