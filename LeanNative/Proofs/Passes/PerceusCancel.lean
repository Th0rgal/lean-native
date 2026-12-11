import LeanNative.Proofs.Passes.HeapRenameObs
import LeanNative.Proofs.Passes.HeapRcFuel
import LeanNative.Proofs.Passes.PerceusRC

/-!
# Perceus borrow cancellation (`LeanNative.Proofs.Passes.PerceusCancel`)

`PerceusReuse.cancelReadOnlyBorrow?` removes `rcInc x n … rcDec x n` around a prefix of
`letLit`/`letOp` bindings that do not rebind `x` and do not use `isShared`. The rewrite keeps
the heap only up to the **order of cells**: incrementing and then decrementing a cell writes it
back at the front of the cell list. This file proves:

* `heapRel_congr_left`, the **heap-equivalence lemma**: a heap with the same lookups, the same
  `nextAddr` and well-formed cells can replace the reference heap of any `HeapRel`;
* `evalPrimOp_rcShift`: every primitive except `isShared` ignores reference counts;
* `heapRcDecAux_shift`, `heapRcDecAux_back`: decrementing after an increment;
* **`cancel_eval`**: borrow cancellation on the optimized side. From an evaluation of the
  borrowed code after `rcInc x N`, the cancelled code evaluates from the heap before the
  increment, with the postcondition up to the identity renaming (`omniEval_rename`);
* **`incOut_eval`**: the same for the whole `rcInc` case of `perceusCode` (elision, merge and
  cancellation).
-/

namespace LeanNative.Proofs.Passes.PerceusSim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

/-! ## The heap-equivalence lemma -/

theorem heapRel_congr_left {n₀ : Nat} {σ : AMap} {h h' h2 : Heap} (H : HeapRel n₀ σ h h2)
    (hl : ∀ a, h'.lookup? a = h.lookup? a) (hN : h'.nextAddr = h.nextAddr) (hp : CellsPos h')
    (hk : KeysNodup h') : HeapRel n₀ σ h' h2 := by
  have hlive : ∀ a, h'.isLive a = h.isLive a := fun a => by simp only [Heap.isLive, hl]
  refine ⟨H.inj, H.fixes, hN ▸ H.n0R, H.n0O, fun a b e => hN ▸ H.bound a b e,
    fun a ha => H.liveR a ((hlive a).symm.trans ha), H.liveO, fun a b e => ?_, hp, H.posO, hk,
    H.nodupO⟩
  rw [hl]; exact H.corr a b e

theorem eraseCell_writeCell (h : Heap) (a : Addr) (o : HeapObj) :
    (h.writeCell a o).eraseCell a = h.eraseCell a := by
  simp only [Heap.eraseCell, Heap.writeCell, List.filter_cons, bne_self_eq_false,
    Bool.false_eq_true, ite_false, List.filter_filter, Bool.and_self]

/-- Writing a cell back with its own contents keeps every lookup. -/
theorem heapRel_writeBack {n₀ : Nat} {σ : AMap} {h h2 : Heap} (H : HeapRel n₀ σ h h2)
    {a : Addr} {o : HeapObj} (ho : h.lookup? a = some o) : HeapRel n₀ σ (h.writeCell a o) h2 := by
  have hpos := lookup_rc_pos ho
  refine heapRel_congr_left H (fun a' => ?_) rfl (cellsPos_writeCell H.posR a hpos)
    (keysNodup_writeCell H.nodupR a o)
  by_cases ha' : a' = a
  · subst ha'; rw [lookup_writeCell_self _ _ _ hpos, ho]
  · exact lookup_writeCell_ne _ _ (Ne.symm ha')

/-! ## Primitives ignore reference counts -/

theorem evalPrimOp_ptr_lookup' (op : PrimOp) {h1 h : Heap} {a : Addr}
    (hl : h1.lookup? a = h.lookup? a) : evalPrimOp op [.ptr a] h1 = evalPrimOp op [.ptr a] h := by
  cases op <;> simp only [evalPrimOp, valWellFormed, Heap.isLive, hl]
  all_goals rfl

theorem lookup_rcShift {h : Heap} {a : Addr} {o : HeapObj} (ho : h.lookup? a = some o) (N : Nat) :
    (h.writeCell a { o with rc := o.rc + N }).lookup? a = some { o with rc := o.rc + N } :=
  lookup_writeCell_self _ _ _ (by have := lookup_rc_pos ho; simp only; omega)

theorem evalPrimOp_rcShift {op : PrimOp} (hne : op ≠ .isShared) {h : Heap} {a : Addr}
    {o : HeapObj} (ho : h.lookup? a = some o) (N : Nat) (args : List Val) :
    evalPrimOp op args (h.writeCell a { o with rc := o.rc + N }) = evalPrimOp op args h := by
  have hself := lookup_rcShift ho N
  by_cases hp : NoPtr args
  · exact evalPrimOp_noPtr_indep op args _ _ hp
  · match args with
    | [] => exact absurd (fun _ h => absurd h List.not_mem_nil) hp
    | _ :: _ :: _ =>
      cases h1 : evalPrimOp op _ (h.writeCell a { o with rc := o.rc + N }) with
      | some v => exact absurd (evalPrimOp_long_noPtr h1 (by simp)) hp
      | none =>
        cases h2 : evalPrimOp op _ h with
        | some v => exact absurd (evalPrimOp_long_noPtr h2 (by simp)) hp
        | none => rfl
    | [x] =>
      cases x with
      | ptr b =>
        by_cases hb : b = a
        · subst hb
          cases op <;> simp only [evalPrimOp, valWellFormed, Heap.isLive, hself, ho] <;> try rfl
          exact absurd rfl hne
        · exact evalPrimOp_ptr_lookup' op (lookup_writeCell_ne _ _ (Ne.symm hb))
      | word _ _ => exact absurd (fun _ h => by simp at h) hp
      | imm _ => exact absurd (fun _ h => by simp at h) hp
      | unit => exact absurd (fun _ h => by simp at h) hp

/-! ## Decrement after increment -/

theorem heapRcDecAux_shift {h : Heap} {a : Addr} {o : HeapObj} (ho : h.lookup? a = some o)
    {N m : Nat} (hNm : N < m) (F : Nat) :
    heapRcDecAux F (h.writeCell a { o with rc := o.rc + N }) (.ptr a) m =
      heapRcDecAux F h (.ptr a) (m - N) := by
  have hpos := lookup_rc_pos ho
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, m' + 1 - N = k + 1 := ⟨m' - N, by omega⟩
  rw [hk]
  simp only [heapRcDecAux, lookup_rcShift ho N, ho,
    Option.bind_eq_bind, Option.bind_some]
  by_cases h1 : o.rc + N < m' + 1
  · have h1' : o.rc < k + 1 := by omega
    simp only [h1, h1', ↓reduceIte]
  · have h1' : ¬ o.rc < k + 1 := by omega
    simp only [h1, h1', ↓reduceIte]
    by_cases h2 : m' + 1 < o.rc + N
    · have h2' : k + 1 < o.rc := by omega
      simp only [h2, h2', ↓reduceIte, PerceusRC.writeCell_writeCell]
      congr 3; omega
    · have h2' : ¬ k + 1 < o.rc := by omega
      simp only [h2, h2', ↓reduceIte, eraseCell_writeCell]

theorem heapRcDecAux_back {h : Heap} {a : Addr} {o : HeapObj} (ho : h.lookup? a = some o)
    {N : Nat} (hN : N ≠ 0) (F : Nat) :
    heapRcDecAux F (h.writeCell a { o with rc := o.rc + N }) (.ptr a) N = some (h.writeCell a o) := by
  have hpos := lookup_rc_pos ho
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  simp only [heapRcDecAux, lookup_rcShift ho (N' + 1),
    Option.bind_eq_bind, Option.bind_some, show ¬ o.rc + (N' + 1) < N' + 1 by omega,
    show N' + 1 < o.rc + (N' + 1) by omega, ↓reduceIte, PerceusRC.writeCell_writeCell,
    Nat.add_sub_cancel]

theorem heapRcDecAux_nonptr {v : Val} (hv : ∀ a, v ≠ .ptr a) {m : Nat} (hm : m ≠ 0) (F : Nat)
    (h : Heap) : heapRcDecAux F h v m = some h := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  cases v with
  | ptr a => exact absurd rfl (hv a)
  | _ => cases F <;> simp [heapRcDecAux]

theorem heapRcInc_nonptr {v : Val} (hv : ∀ a, v ≠ .ptr a) {N : Nat} (hN : N ≠ 0) {h h1 : Heap}
    (hI : heapRcInc h v N = some h1) : h1 = h := by
  have : (N == 0) = false := by simpa using hN
  cases v with
  | ptr a => exact absurd rfl (hv a)
  | _ => simp only [heapRcInc, this, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hI; exact hI.symm

theorem heapRcInc_ptr {a : Addr} {N : Nat} (hN : N ≠ 0) {h h1 : Heap}
    (hI : heapRcInc h (.ptr a) N = some h1) :
    ∃ o, h.lookup? a = some o ∧ h1 = h.writeCell a { o with rc := o.rc + N } := by
  have : (N == 0) = false := by simpa using hN
  simp only [heapRcInc, this, Bool.false_eq_true, ↓reduceIte] at hI
  cases ho : h.lookup? a with
  | none => simp [ho] at hI
  | some o => simp only [ho, Option.some.injEq] at hI; exact ⟨o, rfl, hI.symm⟩

/-! ## Borrow cancellation on the optimized side -/

/-- Postcondition of a cancelled evaluation: `Q`, or `Q` up to the identity renaming below `N`. -/
def OrLift (n₀ N : Nat) (Q : Val → Heap → Prop) : Val → Heap → Prop :=
  fun v h => Q v h ∨ Lift n₀ (idBelow N) Q v h

theorem cancel_eval {n₀ : Nat} {prog : ProgEnv} (hX : ExtRename n₀ prog) {x : VarId} {N : Nat}
    (hN : N ≠ 0) :
    ∀ (k : Code) {kb : Code} {env : VarEnv} {jps : JPEnv} {h h1 : Heap} {w : Val}
      {Q : Val → Heap → Prop},
      cancelReadOnlyBorrow? x N k = some kb → env.lookup? x = some w →
      heapRcInc h w N = some h1 → HeapRel n₀ (idBelow h.nextAddr) h h →
      EnvRel (idBelow h.nextAddr) [] env env → RJpsRel (idBelow h.nextAddr) jps jps →
      OmniEval prog env jps h1 k Q → OmniEval prog env jps h kb (OrLift n₀ h.nextAddr Q)
  | .rcDec src m kRest, kb, env, jps, h, h1, w, Q, hc, hx, hI, H0, hE, hJ, hEv => by
    simp only [cancelReadOnlyBorrow?] at hc
    by_cases hs : src = x
    · subst hs
      simp only [beq_self_eq_true, ↓reduceIte] at hc
      cases hEv with
      | rcDec hl hD hk =>
        rw [hx] at hl; cases hl
        by_cases hmN : m = N
        · subst hmN
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hc
          subst hc
          by_cases hp : ∃ a, w = .ptr a
          · obtain ⟨a, rfl⟩ := hp
            obtain ⟨o, ho, rfl⟩ := heapRcInc_ptr hN hI
            unfold heapRcDec at hD
            rw [heapRcDecAux_back ho hN] at hD
            cases hD
            have H1 := heapRel_writeBack H0 ho
            have hR := omniEval_rename hX hk H1 hE (fun _ hm => absurd hm List.not_mem_nil) hJ
            exact OmniEval.mono hR (fun _ _ hq => Or.inr hq)
          · have hw : ∀ a, w ≠ .ptr a := fun a e => hp ⟨a, e⟩
            obtain rfl := heapRcInc_nonptr hw hN hI
            unfold heapRcDec at hD
            rw [heapRcDecAux_nonptr hw hN] at hD
            cases hD
            exact OmniEval.mono hk (fun _ _ hq => Or.inl hq)
        · have hmN' : (m == N) = false := by simpa using hmN
          simp only [hmN', Bool.false_eq_true, ↓reduceIte] at hc
          by_cases hlt : N < m
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at hc
            subst hc
            refine .rcDec hx ?_ (OmniEval.mono hk (fun _ _ hq => Or.inl hq))
            by_cases hp : ∃ a, w = .ptr a
            · obtain ⟨a, rfl⟩ := hp
              obtain ⟨o, ho, rfl⟩ := heapRcInc_ptr hN hI
              unfold heapRcDec at hD
              rw [heapRcDecAux_shift ho hlt] at hD
              exact heapRcDec_of_aux hD
            · have hw : ∀ a, w ≠ .ptr a := fun a e => hp ⟨a, e⟩
              obtain rfl := heapRcInc_nonptr hw hN hI
              unfold heapRcDec at hD
              rw [heapRcDecAux_nonptr hw (show m ≠ 0 by omega)] at hD
              cases hD
              unfold heapRcDec
              exact heapRcDecAux_nonptr hw (by omega) _ _
          · simp [hlt] at hc
    · have : (src == x) = false := by simpa using hs
      simp [this] at hc
  | .letLit dst ty lit k, kb, env, jps, h, h1, w, Q, hc, hx, hI, H0, hE, hJ, hEv => by
    simp only [cancelReadOnlyBorrow?] at hc
    by_cases hd : dst = x
    · subst hd; simp at hc
    · have hd' : (dst == x) = false := by simpa using hd
      simp only [hd', Bool.false_eq_true, ↓reduceIte] at hc
      cases hk : cancelReadOnlyBorrow? x N k with
      | none => simp [hk] at hc
      | some kb' =>
        simp only [hk, Option.map_some, Option.some.injEq] at hc
        subst hc
        cases hEv with
        | letLit hk' =>
          refine .letLit (cancel_eval hX hN k hk ?_ hI H0
            (envRel_bind' dst (valRel_refl_nonptr (evalLit_ne_ptr lit)) hE) hJ hk')
          rw [lookup_bind]; simp only [Ne.symm hd, ↓reduceIte]; exact hx
  | .letOp dst ty op args k, kb, env, jps, h, h1, w, Q, hc, hx, hI, H0, hE, hJ, hEv => by
    simp only [cancelReadOnlyBorrow?] at hc
    by_cases hd : (dst == x || op == .isShared) = true
    · simp [hd] at hc
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hd
      cases hk : cancelReadOnlyBorrow? x N k with
      | none => simp [hk] at hc
      | some kb' =>
        simp only [hk, Option.map_some, Option.some.injEq] at hc
        subst hc
        cases hEv with
        | letOp hargs hop hk' =>
          rename_i argVals v
          have hop' : evalPrimOp op argVals h = some v := by
            by_cases hp : ∃ a, w = .ptr a
            · obtain ⟨a, rfl⟩ := hp
              obtain ⟨o, ho, rfl⟩ := heapRcInc_ptr hN hI
              rwa [evalPrimOp_rcShift (fun e => hd.2 (by subst e; rfl)) ho] at hop
            · obtain rfl := heapRcInc_nonptr (fun a e => hp ⟨a, e⟩) hN hI
              exact hop
          obtain ⟨ws, hws, hrel⟩ := mapM_rel hE (fun _ _ hm => absurd hm List.not_mem_nil) hargs
          rw [hargs] at hws; cases hws
          obtain ⟨v', hv', hvv⟩ := evalPrimOp_rel H0 hrel hop'
          rw [hop'] at hv'; cases hv'
          refine .letOp hargs hop' (cancel_eval hX hN k hk ?_ hI H0 (envRel_bind' dst hvv hE) hJ hk')
          rw [lookup_bind]; simp only [Ne.symm hd.1, ↓reduceIte]; exact hx
  | .ret _, _, _, _, _, _, _, _, hc, _, _, _, _, _, _ => by simp [cancelReadOnlyBorrow?] at hc
  | .alloc .., _, _, _, _, _, _, _, hc, _, _, _, _, _, _ => by simp [cancelReadOnlyBorrow?] at hc
  | .reuse .., _, _, _, _, _, _, _, hc, _, _, _, _, _, _ => by simp [cancelReadOnlyBorrow?] at hc
  | .rcInc .., _, _, _, _, _, _, _, hc, _, _, _, _, _, _ => by simp [cancelReadOnlyBorrow?] at hc
  | .call .., _, _, _, _, _, _, _, hc, _, _, _, _, _, _ => by simp [cancelReadOnlyBorrow?] at hc
  | .cases .., _, _, _, _, _, _, _, hc, _, _, _, _, _, _ => by simp [cancelReadOnlyBorrow?] at hc
  | .jp .., _, _, _, _, _, _, _, hc, _, _, _, _, _, _ => by simp [cancelReadOnlyBorrow?] at hc
  | .jmp .., _, _, _, _, _, _, _, hc, _, _, _, _, _, _ => by simp [cancelReadOnlyBorrow?] at hc
  | .guard .., _, _, _, _, _, _, _, hc, _, _, _, _, _, _ => by simp [cancelReadOnlyBorrow?] at hc
  | .unreachable, _, _, _, _, _, _, _, hc, _, _, _, _, _, _ => by simp [cancelReadOnlyBorrow?] at hc

/-! ## The `rcInc` case of `perceusCode` -/

/-- Cancel the borrow of `src` by `n` in `k'` when possible, else keep `rcInc src n k'`. -/
def cancelOr (src : VarId) (n : Nat) (k' : Code) : Code :=
  match cancelReadOnlyBorrow? src n k' with
  | some kb => kb
  | none => .rcInc src n k'

/-- What `perceusCode` emits for `rcInc src n k` with `n ≠ 0` and transformed continuation `k'`. -/
def incOut (src : VarId) (n : Nat) (k' : Code) : Code :=
  match k' with
  | .rcInc src2 m k2 => if src == src2 then cancelOr src (n + m) k2 else cancelOr src n k'
  | _ => cancelOr src n k'

theorem perceusCode_rcInc (ov : List VarId) (src : VarId) (n : Nat) (k : Code) :
    perceusCode ov (.rcInc src n k) =
      if n == 0 then perceusCode ov k else incOut src n (perceusCode ov k) := by
  rw [perceusCode]
  split
  · rfl
  · generalize perceusCode ov k = k'
    cases k' <;> rfl

theorem orLift_mono {n₀ N : Nat} {Q Q' : Val → Heap → Prop} (hq : ∀ v h, Q v h → Q' v h) {v : Val}
    {h : Heap} (h1 : OrLift n₀ N Q v h) : OrLift n₀ N Q' v h := by
  rcases h1 with h1 | ⟨ρ', he, v', h', hq', hv, H⟩
  · exact Or.inl (hq _ _ h1)
  · exact Or.inr ⟨ρ', he, v', h', hq _ _ hq', hv, H⟩

theorem cancelOr_eval {n₀ : Nat} {prog : ProgEnv} (hX : ExtRename n₀ prog) {src : VarId} {N : Nat}
    (hN : N ≠ 0) {k : Code} {env : VarEnv} {jps : JPEnv} {h h1 : Heap} {w : Val}
    {Q : Val → Heap → Prop} (hl : env.lookup? src = some w) (hI : heapRcInc h w N = some h1)
    (H0 : HeapRel n₀ (idBelow h.nextAddr) h h) (hE : EnvRel (idBelow h.nextAddr) [] env env)
    (hJ : RJpsRel (idBelow h.nextAddr) jps jps) (hk : OmniEval prog env jps h1 k Q) :
    OmniEval prog env jps h (cancelOr src N k) (OrLift n₀ h.nextAddr Q) := by
  unfold cancelOr
  cases hc : cancelReadOnlyBorrow? src N k with
  | some kb => exact cancel_eval hX hN k hc hl hI H0 hE hJ hk
  | none => exact .rcInc hl hI (OmniEval.mono hk (fun _ _ hq => Or.inl hq))

/-- **The `rcInc` case of Perceus on the optimized side**: elision is excluded by `n ≠ 0`;
    merging and borrow cancellation keep the behaviour up to the identity renaming. -/
theorem incOut_eval {n₀ : Nat} {prog : ProgEnv} (hX : ExtRename n₀ prog) {src : VarId} {n : Nat}
    (hn : n ≠ 0) {k' : Code} {env : VarEnv} {jps : JPEnv} {h h1 : Heap} {w : Val}
    {Q : Val → Heap → Prop} (hl : env.lookup? src = some w) (hI : heapRcInc h w n = some h1)
    (H0 : HeapRel n₀ (idBelow h.nextAddr) h h) (hE : EnvRel (idBelow h.nextAddr) [] env env)
    (hJ : RJpsRel (idBelow h.nextAddr) jps jps) (hk : OmniEval prog env jps h1 k' Q) :
    OmniEval prog env jps h (incOut src n k') (OrLift n₀ h.nextAddr Q) := by
  unfold incOut
  split
  · rename_i src2 m k2
    by_cases hs : src = src2
    · subst hs
      simp only [beq_self_eq_true, ↓reduceIte]
      cases hk with
      | rcInc hl2 hI2 hk2 =>
        rw [hl] at hl2; cases hl2
        exact cancelOr_eval hX (by omega) hl (PerceusRC.heapRcInc_add hI hI2) H0 hE hJ hk2
    · have : (src == src2) = false := by simpa using hs
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      exact cancelOr_eval hX hn hl hI H0 hE hJ hk
  · exact cancelOr_eval hX hn hl hI H0 hE hJ hk

end LeanNative.Proofs.Passes.PerceusSim
