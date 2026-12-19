import LeanNative.Dataflow.Recurrence

/-!
# Soundness of checked recurrences and wavefronts

Accepted companion proposals compute `LinRec.seqTerm`, hence every solution of the source
recurrence, with `O(L³ log n)` semiring operations beyond the initial window. Accepted skews
compute `GridDP.val` on every grid cell. Rejected proposals fall back to the sequential definition.
Both gates reject a proposal whose list shape exceeds the source budget before the checker runs,
after scanning at most `budget + 1` list cells, and otherwise accept exactly what the checker
accepts (for wavefronts: with no more scheduled dependences than the source has).
-/

namespace LeanNative.Dataflow
open Lean.Grind

variable {α : Type}

theorem length_tabulate {β : Type} (n : Nat) (f : Nat → β) : (tabulate n f).length = n := by
  simp [tabulate]

theorem tabulate_getD {β : Type} {n i : Nat} (f : Nat → β) (d : β) (h : i < n) :
    (tabulate n f).getD i d = f i := by
  simp [tabulate, h]

theorem tabulate_congr {β : Type} {n : Nat} {f g : Nat → β} (h : ∀ i, i < n → f i = g i) :
    tabulate n f = tabulate n g :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

theorem tabulate_succ {β : Type} (n : Nat) (f : Nat → β) :
    tabulate (n + 1) f = f 0 :: tabulate n (fun i => f (i + 1)) := by
  simp [tabulate, List.range_succ_eq_map]

theorem tabulate_getD_self {β : Type} (l : List β) (d : β) : tabulate l.length (l.getD · d) = l :=
  List.ext_getElem (length_tabulate _ _) fun i _ h => by simp [tabulate, List.getElem?_eq_getElem h]

/-! ## Witness budgets -/

theorem cells_cons {β : Type} (row : List β) (rest : List (List β)) :
    cells (row :: rest) = row.length + 1 + cells rest := by
  simp [cells]

theorem cells_tabulate {β : Type} (n m : Nat) (f : Nat → List β) (h : ∀ i, (f i).length = m) :
    cells (tabulate n f) = n * (m + 1) := by
  induction n generalizing f with
  | zero => simp [tabulate, cells]
  | succ n ih => rw [tabulate_succ, cells_cons, ih _ fun i => h _, h]; grind

/-- The scan returns the capped cell count after visiting at most `cap + 1` rows and entries,
whatever the size of `m`. -/
theorem cellsCapScan_spec {β : Type} (cap : Nat) (m : List (List β)) :
    (cellsCapScan cap m).1 = min (cells m) (cap + 1) ∧ (cellsCapScan cap m).2 ≤ cap + 1 := by
  induction m generalizing cap with
  | nil => simp [cellsCapScan, cells]
  | cons row rest ih =>
    rw [cellsCapScan, cells_cons]
    dsimp only
    have := List.length_take (l := row) (i := cap)
    split
    · have := ih (cap - ((row.take cap).length + 1)); dsimp only; omega
    · dsimp only; omega

theorem cellsCap_eq {β : Type} (cap : Nat) (m : List (List β)) :
    cellsCap cap m = min (cells m) (cap + 1) := (cellsCapScan_spec cap m).1

theorem cellsCapVisits_le {β : Type} (cap : Nat) (m : List (List β)) :
    cellsCapVisits cap m ≤ cap + 1 := (cellsCapScan_spec cap m).2

/-- Once `cellsCap` has hit its cap, rows appended afterwards are never inspected. -/
theorem cellsCap_append_of_full {β : Type} {cap : Nat} {m : List (List β)}
    (h : cellsCap cap m = cap + 1) (rest : List (List β)) : cellsCap cap (m ++ rest) = cap + 1 := by
  rw [cellsCap_eq] at h ⊢
  have : cells (m ++ rest) = cells m + cells rest := by simp [cells]
  omega

section Gate
open Transform.CertifiedGate
variable {β ω : Type}

theorem gate_evalGate_oversize (g : Transform.CertifiedGate β ω) (input : β) {w : ω} (cand : β)
    (h : g.maxWitnessSize < g.witnessSize w) : g.evalGate input w cand = none := by
  simp [evalGate, h]

theorem gate_withFallback_cases (g : Transform.CertifiedGate β ω) (input : β) (w : ω) (cand : β) :
    g.withFallback input w cand = input ∨ (g.witnessSize w ≤ g.maxWitnessSize ∧
      g.check input w cand = true ∧ g.withFallback input w cand = cand) := by
  unfold withFallback evalGate
  split
  · simp
  · split
    · exact .inr ⟨by omega, by assumption, rfl⟩
    · simp

theorem gate_withFallback_accept (g : Transform.CertifiedGate β ω) (input : β) {w : ω} {cand : β}
    (hw : g.witnessSize w ≤ g.maxWitnessSize) (hc : g.check input w cand = true) :
    g.withFallback input w cand = cand := by
  simp [withFallback, evalGate, Nat.not_lt.2 hw, hc]

end Gate

section Semiring
variable [Semiring α]

theorem sumN_congr {f g : Nat → α} {n : Nat} (h : ∀ k, k < n → f k = g k) :
    sumN f n = sumN g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih fun k hk => h k (by omega), h n (by omega)]

theorem sumN_zero (n : Nat) : sumN (fun _ => (0 : α)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih, Semiring.add_zero]

theorem sumN_add (f g : Nat → α) (n : Nat) :
    sumN (fun k => f k + g k) n = sumN f n + sumN g n := by
  induction n with
  | zero => simp [sumN, Semiring.add_zero]
  | succ n ih => simp only [sumN, ih]; grind

theorem mul_sumN (a : α) (f : Nat → α) (n : Nat) : a * sumN f n = sumN (fun k => a * f k) n := by
  induction n with
  | zero => exact Semiring.mul_zero a
  | succ n ih => simp only [sumN, Semiring.left_distrib, ih]

theorem sumN_mul (a : α) (f : Nat → α) (n : Nat) : sumN f n * a = sumN (fun k => f k * a) n := by
  induction n with
  | zero => exact Semiring.zero_mul a
  | succ n ih => simp only [sumN, Semiring.right_distrib, ih]

theorem sumN_comm (f : Nat → Nat → α) (m n : Nat) :
    sumN (fun i => sumN (f i) m) n = sumN (fun j => sumN (f · j) n) m := by
  induction n with
  | zero => exact (sumN_zero m).symm
  | succ n ih => simp only [sumN, ih, ← sumN_add]

theorem sumN_single (f : Nat → α) (i n : Nat) :
    sumN (fun k => if k = i then f k else 0) n = if i < n then f i else 0 := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    simp only [sumN, ih]
    by_cases h : i < n
    · simp [h, Nat.ne_of_gt h, Nat.lt_succ_of_lt h, Semiring.add_zero]
    · by_cases h' : n = i
      · subst h'; simp [Semiring.add_comm, Semiring.add_zero]
      · simp [h, h', show ¬i < n + 1 by omega, Semiring.add_zero]

theorem entry_tabulate (L : Nat) (f : Nat → Nat → α) {i j : Nat} (hi : i < L) (hj : j < L) :
    Mat.entry (tabulate L fun i => tabulate L (f i)) i j = f i j := by
  simp [Mat.entry, tabulate, hi, hj]

theorem length_apply (L : Nat) (A : Mat α) (v : List α) : (Mat.apply L A v).length = L :=
  length_tabulate _ _

/-- Matrix-vector products compose: `(A B) v = A (B v)`. -/
theorem apply_mul (L : Nat) (A B : Mat α) (v : List α) :
    Mat.apply L (Mat.mul L A B) v = Mat.apply L A (Mat.apply L B v) := by
  refine tabulate_congr fun i hi => ?_
  calc sumN (fun k => (Mat.mul L A B).entry i k * v.getD k 0) L
      = sumN (fun k => sumN (fun m => A.entry i m * (B.entry m k * v.getD k 0)) L) L :=
        sumN_congr fun k hk => by
          rw [Mat.mul, entry_tabulate _ _ hi hk, sumN_mul]
          exact sumN_congr fun _ _ => Semiring.mul_assoc _ _ _
    _ = sumN (fun m => A.entry i m * sumN (fun k => B.entry m k * v.getD k 0) L) L := by
        rw [sumN_comm]; exact sumN_congr fun _ _ => (mul_sumN _ _ _).symm
    _ = _ := sumN_congr fun m hm => by rw [Mat.apply, tabulate_getD _ _ hm]

theorem apply_ident {L : Nat} (v : List α) (hv : v.length = L) : Mat.apply L (Mat.ident L) v = v := by
  conv => rhs; rw [← tabulate_getD_self v 0, hv]
  refine tabulate_congr fun i hi => ?_
  calc sumN (fun k => (Mat.ident L).entry i k * v.getD k 0) L
      = sumN (fun k => if k = i then v.getD k 0 else 0) L := sumN_congr fun k hk => by
        rw [Mat.ident, entry_tabulate _ _ hi hk]
        by_cases h : k = i
        · simp [h, Semiring.one_mul]
        · simp [h, Ne.symm h, Semiring.zero_mul]
    _ = _ := by rw [sumN_single, ite_eq_left hi]

theorem getD_dropLast (s : List α) {i : Nat} (h : i + 1 < s.length) :
    s.dropLast.getD i 0 = s.getD i 0 := by
  have h1 : i < s.dropLast.length := by simp; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem (by omega : i < s.length), List.getElem_dropLast]

/-- The companion matrix performs one sequential step. -/
theorem apply_companion (r : LinRec α) (s : List α) (hL : 0 < r.order) (hs : s.length = r.order) :
    Mat.apply r.order (companion r.coeffs) s = r.step s := by
  obtain ⟨L, hL'⟩ : ∃ L, r.order = L + 1 := ⟨r.order - 1, by omega⟩
  have hd : s.dropLast = tabulate L (s.getD · 0) := by
    conv => lhs; rw [← tabulate_getD_self s.dropLast 0]
    rw [List.length_dropLast, hs, hL', Nat.add_sub_cancel]
    exact tabulate_congr fun i hi => getD_dropLast s (by omega)
  have hc : companion r.coeffs = tabulate r.order fun i => tabulate r.order fun j =>
      if i = 0 then r.coeffs.getD j 0 else if j + 1 = i then 1 else 0 := rfl
  rw [Mat.apply, LinRec.step, hd, hL', tabulate_succ, hc, hL']
  congr 1
  · exact sumN_congr fun k hk => by rw [entry_tabulate _ _ (by omega) hk, ite_eq_left rfl]
  · refine tabulate_congr fun i hi => ?_
    calc sumN (fun k => Mat.entry (tabulate (L + 1) fun i => tabulate (L + 1) fun j =>
            if i = 0 then r.coeffs.getD j 0 else if j + 1 = i then 1 else 0) (i + 1) k *
            s.getD k 0) (L + 1)
        = sumN (fun k => if k = i then s.getD k 0 else 0) (L + 1) := sumN_congr fun k hk => by
          rw [entry_tabulate _ _ (by omega) hk]
          by_cases h : k = i
          · simp [h, Semiring.one_mul]
          · simp [h, Semiring.zero_mul]
      _ = _ := by rw [sumN_single, ite_eq_left (by omega)]

theorem repeat_add {β : Type} (f : β → β) (m n : Nat) (x : β) :
    Nat.repeat f (m + n) x = Nat.repeat f m (Nat.repeat f n x) := by
  induction m with
  | zero => simp [Nat.repeat]
  | succ m ih => rw [Nat.add_right_comm]; simp only [Nat.repeat, ih]

/-- Binary powering of a matrix that implements `T` on length-`L` vectors iterates `T`. -/
theorem binPow_apply (L : Nat) (C : Mat α) (T : List α → List α)
    (hC : ∀ s, s.length = L → Mat.apply L C s = T s) :
    ∀ k s, s.length = L → Mat.apply L (binPow L C k).1 s = Nat.repeat T k s := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro s hs
    match k, ih with
    | 0, _ => simp [binPow, Nat.repeat, apply_ident s hs]
    | 1, _ => simp [binPow, Nat.repeat, hC s hs]
    | k + 2, ih =>
      have hh := ih ((k + 2) / 2) (by omega)
      have sq : ∀ s, s.length = L → Mat.apply L (Mat.mul L (binPow L C ((k + 2) / 2)).1
          (binPow L C ((k + 2) / 2)).1) s = Nat.repeat T ((k + 2) / 2 * 2) s := by
        intro s hs
        rw [apply_mul, hh _ (length_apply _ _ _), hh s hs, Nat.mul_two, repeat_add]
      rw [binPow]
      split
      · rw [sq s hs]; congr 1; omega
      · rw [apply_mul, hC _ (length_apply _ _ _), sq s hs]
        show Nat.repeat T ((k + 2) / 2 * 2 + 1) s = _
        congr 1; omega

/-- `binPow` performs at most `2 log₂ k` matrix products of `2 L³` operations each. -/
theorem binPow_ops (L : Nat) (C : Mat α) (k : Nat) :
    (binPow L C k).2 ≤ 2 * matMulOps L * Nat.log2 k := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [binPow]
    | 1, _ => simp [binPow]
    | k + 2, ih =>
      have hh := ih ((k + 2) / 2) (by omega)
      have hl : Nat.log2 (k + 2) = Nat.log2 ((k + 2) / 2) + 1 := by
        rw [Nat.log2_def, ite_eq_left (by omega)]
      rw [binPow, hl, Nat.mul_add, Nat.mul_one]
      split <;> dsimp only <;> omega

/-- Operations beyond the initial window: `O(L³ log n)`. -/
theorem termOps_bound (p : RecProposal α) (hL : 0 < p.order) (n : Nat) :
    (p.termOps n).2 ≤ 2 * matMulOps p.order * Nat.log2 n + 2 * p.order ^ 2 := by
  unfold RecProposal.termOps
  split
  · exact Nat.zero_le _
  · have := binPow_ops p.order p.matrix (n + 1 - p.order)
    have : Nat.log2 (n + 1 - p.order) ≤ Nat.log2 n := by
      by_cases h0 : n + 1 - p.order = 0
      · rw [h0, Nat.log2_zero]; exact Nat.zero_le _
      · exact (Nat.le_log2 (by omega)).2 (Nat.le_trans (Nat.log2_self_le h0) (by omega))
    have := Nat.mul_le_mul_left (2 * matMulOps p.order) this
    dsimp only; omega

section Checked
variable [DecidableEq α]

theorem checkRec_spec {r : LinRec α} {p : RecProposal α} (h : checkRec r p = true) :
    0 < r.order ∧ p.order = r.order ∧ r.init.length = r.order ∧ p.window = r.init ∧
      p.matrix = companion r.coeffs := by
  unfold checkRec recReject? at h
  repeat' split at h
  all_goals simp_all
  omega

/-- An accepted companion proposal computes the sequential term at every index. -/
theorem recTerm_sound {r : LinRec α} {p : RecProposal α} (h : checkRec r p = true) (n : Nat) :
    p.term n = r.seqTerm n := by
  obtain ⟨hL, ho, hi, hw, hm⟩ := checkRec_spec h
  simp only [RecProposal.term, RecProposal.termOps, LinRec.seqTerm, ho, hw, hm]
  split
  · rfl
  · rw [binPow_apply r.order _ r.step (fun s hs => apply_companion r s hL hs) _ _
      (by rw [List.length_reverse, hi])]

omit [DecidableEq α] in
/-- The sliding-window state after `k` steps of a solution `f`. -/
theorem repeat_step (r : LinRec α) (f : Nat → α) (hf : r.Satisfies f) (hL : 0 < r.order)
    (hi : r.init.length = r.order) (k : Nat) :
    Nat.repeat r.step k r.init.reverse = tabulate r.order fun i => f (k + r.order - 1 - i) := by
  induction k with
  | zero =>
    rw [← tabulate_getD_self r.init.reverse 0, List.length_reverse, hi]
    refine tabulate_congr fun i h => ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega : i < r.init.length)]
    rw [hf.1 _ (by omega), List.getD_eq_getElem?_getD, hi]; congr 2; omega
  | succ k ih =>
    obtain ⟨L, hL'⟩ : ∃ L, r.order = L + 1 := ⟨r.order - 1, by omega⟩
    have h2 := hf.2 (k + L + 1) (by omega)
    simp only [Nat.repeat, ih, LinRec.step, hL'] at h2 ⊢
    have hd : (tabulate (L + 1) fun i => f (k + (L + 1) - 1 - i)).dropLast =
        tabulate L fun i => f (k + (L + 1) - 1 - i) := by
      simp [tabulate, List.range_succ, List.map_append]
    rw [hd]
    conv => rhs; rw [tabulate_succ]
    congr 1
    · rw [show k + 1 + (L + 1) - 1 - 0 = k + L + 1 by omega, h2]
      exact sumN_congr fun j hj => by
        rw [tabulate_getD _ _ hj]; congr 2
    · exact tabulate_congr fun i _ => by congr 1; omega

omit [DecidableEq α] in
/-- The sequential evaluation agrees with every solution of the source recurrence. -/
theorem seqTerm_eq {r : LinRec α} {f : Nat → α} (hf : r.Satisfies f) (hL : 0 < r.order)
    (hi : r.init.length = r.order) (n : Nat) : r.seqTerm n = f n := by
  unfold LinRec.seqTerm
  split
  · exact (hf.1 n (by assumption)).symm
  · rw [repeat_step r f hf hL hi, tabulate_getD _ _ hL]; congr 1; omega

/-- An accepted proposal computes any recursive definition satisfying the source recurrence. -/
theorem term_eq_source {r : LinRec α} {p : RecProposal α} {f : Nat → α} (h : checkRec r p = true)
    (hf : r.Satisfies f) (n : Nat) : p.term n = f n := by
  obtain ⟨hL, -, hi, -⟩ := checkRec_spec h
  rw [recTerm_sound h, seqTerm_eq hf hL hi]

/-- The gate keeps the sequential term on rejection and agrees with it on acceptance. -/
theorem checkedRec_sound (r : LinRec α) (cand : Option (RecProposal α)) (n : Nat) :
    execRec r (checkedRec r cand) n = r.seqTerm n := by
  rcases gate_withFallback_cases (recGate r) none cand cand with h | ⟨-, hc, h⟩
  · rw [checkedRec, h]; rfl
  · rw [checkedRec, h]
    cases cand with
    | none => rfl
    | some p =>
      simp only [recGate, beq_self_eq_true, Option.all_some, Bool.true_and] at hc
      rw [execRec, recTerm_sound hc]

/-- The checker only passes the witness whose shape the budget measured. -/
theorem recGate_check_witness (r : LinRec α) {input w cand : Option (RecProposal α)}
    (h : (recGate r).check input w cand = true) : cand = w := by
  simp only [recGate, Bool.and_eq_true, beq_iff_eq] at h; exact h.1

/-- An oversize proposal is rejected on its shape alone, before `checkRec` runs. -/
theorem recGate_oversize (r : LinRec α) {p : RecProposal α}
    (h : recBudget r < cells (p.window :: p.matrix)) (input cand : Option (RecProposal α)) :
    (recGate r).evalGate input (some p) cand = none :=
  gate_evalGate_oversize _ _ _ <| by
    simp only [recGate, Option.elim, recWitnessSize, cellsCap_eq]; omega

/-- The budget loses no accepted proposal: the gate accepts exactly what `checkRec` accepts. -/
theorem checkedRec_some_iff (r : LinRec α) (p : RecProposal α) :
    checkedRec r (some p) = some p ↔ checkRec r p = true := by
  constructor
  · intro h
    rcases gate_withFallback_cases (recGate r) none (some p) (some p)
      with h' | ⟨-, hc, -⟩
    · rw [checkedRec, h'] at h; cases h
    · simpa [recGate] using hc
  · intro hc
    obtain ⟨-, -, hi, hw, hm⟩ := checkRec_spec hc
    refine gate_withFallback_accept _ _ ?_ (by simp [recGate, hc])
    have : cells (p.window :: p.matrix) = (r.order + 1) ^ 2 := by
      rw [cells_cons, hw, hm, hi, companion,
        cells_tabulate _ r.coeffs.length _ fun _ => length_tabulate _ _]
      simp only [LinRec.order]; grind
    simp only [recGate, Option.elim, recWitnessSize, cellsCap_eq, recBudget]; omega

/-- The untrusted solver's companion proposal fits the budget and is accepted. -/
theorem checkedRec_solveRec {r : LinRec α} (hL : 0 < r.order) (hi : r.init.length = r.order) :
    checkedRec r (some (solveRec r)) = some (solveRec r) := by
  rw [checkedRec_some_iff]
  have hrows : ∀ row ∈ companion r.coeffs, row.length = r.order := by
    simp [companion, tabulate, LinRec.order]
  have : (companion r.coeffs).length = r.order := length_tabulate _ _
  simpa [checkRec, recReject?, solveRec, hi, this, Nat.pos_iff_ne_zero.1 hL] using hrows

end Checked
end Semiring

/-! ## Two-dimensional wavefronts -/

namespace GridDP
variable (g : GridDP α)

theorem val_eq (i j : Nat) : g.val i j = g.cell i j (g.inputs g.val i j) := by
  rw [val, inputs]; simp only [dite_eq_ite]

theorem look_waveStep (cells : List (Nat × Nat)) (t : List ((Nat × Nat) × α)) (i j : Nat) :
    g.look (g.waveStep cells t) i j =
      if (i, j) ∈ cells then g.cell i j (g.inputs (g.look t) i j) else g.look t i j := by
  simp only [look, waveStep, List.find?_append, List.find?_map]
  split
  · rename_i hm
    obtain ⟨c, hc⟩ : ∃ c, cells.find? (fun c => c == (i, j)) = some c :=
      Option.ne_none_iff_exists'.1 fun hn => List.find?_eq_none.1 hn _ hm (by simp)
    have := List.find?_some hc
    simp only [beq_iff_eq] at this
    subst this
    simp [Function.comp_def, hc]
  · rename_i hm
    have : cells.find? (fun c => c == (i, j)) = none :=
      List.find?_eq_none.2 fun c hc he => hm (by simp only [beq_iff_eq] at he; exact he ▸ hc)
    simp [Function.comp_def, this]

end GridDP

theorem mem_intRange {lo hi q : Int} : q ∈ intRange lo hi ↔ lo ≤ q ∧ q ≤ hi := by
  simp only [intRange, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro h; exact ⟨(q - lo).toNat, by omega, by omega⟩

theorem linSpan_bound (c : Int) {x : Int} {n : Nat} (h0 : 0 ≤ x) (h1 : x ≤ n) :
    (linSpan c n).1 ≤ c * x ∧ c * x ≤ (linSpan c n).2 := by
  simp only [linSpan]
  by_cases hc : 0 ≤ c
  · have := Int.mul_nonneg hc h0
    have := Int.mul_le_mul_of_nonneg_left h1 hc
    omega
  · have := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt (Int.not_le.1 hc)) h0
    have := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt (Int.not_le.1 hc)) h1
    simp only [Int.mul_zero] at *
    omega

theorem span_bound (c e : Int) {rows cols i j : Nat} (hi : i < rows) (hj : j < cols) :
    (WaveProposal.span c e rows cols).1 ≤ c * i + e * j ∧
      c * i + e * j ≤ (WaveProposal.span c e rows cols).2 := by
  have := linSpan_bound c (x := i) (n := rows - 1) (by omega) (by omega)
  have := linSpan_bound e (x := j) (n := cols - 1) (by omega) (by omega)
  simp only [WaveProposal.span]; omega

namespace WaveProposal
variable (p : WaveProposal)

/-- Wave `t` holds exactly the grid cells at time `t` when the skew is unimodular. -/
theorem mem_waveCells (hd : p.det * p.det = 1) {rows cols i j : Nat} {t : Int} :
    (i, j) ∈ p.waveCells rows cols t ↔ i < rows ∧ j < cols ∧ p.time i j = t := by
  have hD : p.det = p.entry 0 0 * p.entry 1 1 - p.entry 0 1 * p.entry 1 0 := rfl
  simp only [waveCells, List.mem_filterMap, mem_intRange, time]
  constructor
  · rintro ⟨q, -, hq⟩
    split at hq
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      refine ⟨by omega, by omega, ?_⟩
      rw [Int.toNat_of_nonneg hc.1, Int.toNat_of_nonneg hc.2.2.1]
      grind
    · simp at hq
  · rintro ⟨hi, hj, rfl⟩
    refine ⟨p.entry 1 0 * i + p.entry 1 1 * j, span_bound _ _ hi hj, ?_⟩
    have ei : p.det * (p.entry 1 1 * (p.entry 0 0 * i + p.entry 0 1 * j) -
        p.entry 0 1 * (p.entry 1 0 * i + p.entry 1 1 * j)) = i := by grind
    have ej : p.det * (p.entry 0 0 * (p.entry 1 0 * i + p.entry 1 1 * j) -
        p.entry 1 0 * (p.entry 0 0 * i + p.entry 0 1 * j)) = j := by grind
    simp only [ei, ej]
    rw [ite_eq_left (by omega)]
    simp

theorem time_sub (i j : Nat) (d : Nat × Nat) (h1 : d.1 ≤ i) (h2 : d.2 ≤ j) :
    p.time ↑(i - d.1) ↑(j - d.2) = p.time i j - p.time d.1 d.2 := by
  simp only [time, Int.ofNat_sub h1, Int.ofNat_sub h2]; grind

theorem checkWave_spec {g : GridDP α} (h : checkWave g p = true) :
    p.det * p.det = 1 ∧ ∀ d ∈ g.deps, 0 < p.time d.1 d.2 := by
  unfold checkWave reject? at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i hu
  refine ⟨by rcases (by omega : p.det = 1 ∨ p.det = -1) with e | e <;> rw [e] <;> rfl, ?_⟩
  split at h
  · simp at h
  rename_i hm
  split at h
  · simp at h
  rename_i hp
  intro d hd
  have hc := List.find?_eq_none.1 hm d hd
  simp only [Bool.not_eq_true'] at hc
  have := List.find?_eq_none.1 hp d (by simpa using hc)
  simpa using this

/-- An accepted wavefront computes the sequential definition on every grid cell. -/
theorem run_sound {g : GridDP α} (h : checkWave g p = true) {i j : Nat} (hi : i < g.rows)
    (hj : j < g.cols) : p.run g i j = g.val i j := by
  obtain ⟨hd, hdep⟩ := p.checkWave_spec h
  have inv : ∀ w : Nat, ∀ i j, i < g.rows → j < g.cols →
      p.time i j < (span (p.entry 0 0) (p.entry 0 1) g.rows g.cols).1 + w →
      g.look (((List.range w).map fun k : Nat =>
        (span (p.entry 0 0) (p.entry 0 1) g.rows g.cols).1 + k).foldl
          (fun t w => g.waveStep (p.waveCells g.rows g.cols w) t) []) i j = g.val i j := by
    intro w
    induction w with
    | zero =>
      intro i j hi hj ht
      have := span_bound (p.entry 0 0) (p.entry 0 1) hi hj
      simp only [time] at ht; omega
    | succ w ih =>
      intro i j hi hj ht
      rw [List.range_succ, List.map_append, List.foldl_append]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
      rw [g.look_waveStep]
      split <;> rename_i hw <;> rw [p.mem_waveCells hd] at hw
      · rw [g.val_eq]
        congr 1
        refine List.map_congr_left fun d hdm => ?_
        split
        · rename_i hr
          refine ih _ _ (by omega) (by omega) ?_
          rw [p.time_sub i j d hr.2.1 hr.2.2]
          have := hdep d hdm; omega
        · rfl
      · exact ih i j hi hj (by omega)
  have := span_bound (p.entry 0 0) (p.entry 0 1) hi hj
  unfold run times intRange
  exact inv _ i j hi hj (by simp only [time]; omega)

end WaveProposal

theorem checkedWave_sound (g : GridDP α) (cand : Option WaveProposal) {i j : Nat}
    (hi : i < g.rows) (hj : j < g.cols) : execWave g (checkedWave g cand) i j = g.val i j := by
  rcases gate_withFallback_cases (waveGate g) none cand cand with h | ⟨-, hc, h⟩
  · rw [checkedWave, h]; rfl
  · rw [checkedWave, h]
    cases cand with
    | none => rfl
    | some p =>
      simp only [waveGate, beq_self_eq_true, Option.all_some, Bool.true_and] at hc
      rw [execWave, p.run_sound hc hi hj]

theorem waveWitnessSize_eq (cap : Nat) (p : WaveProposal) :
    waveWitnessSize cap p = min (cells p.skew) (cap + 1) + min p.deps.length (cap + 1) := by
  simp [waveWitnessSize, cellsCap_eq, Nat.min_comm]

/-- The checker only passes the witness whose shape the budget measured. -/
theorem waveGate_check_witness (g : GridDP α) {input w cand : Option WaveProposal}
    (h : (waveGate g).check input w cand = true) : cand = w := by
  simp only [waveGate, Bool.and_eq_true, beq_iff_eq] at h; exact h.1

/-- An oversize skew or dependence list is rejected on its shape alone, before `checkWave` runs. -/
theorem waveGate_oversize (g : GridDP α) {p : WaveProposal}
    (h : waveBudget g < cells p.skew + p.deps.length) (input cand : Option WaveProposal) :
    (waveGate g).evalGate input (some p) cand = none :=
  gate_evalGate_oversize _ _ _ <| by
    simp only [waveGate, Option.elim, waveWitnessSize_eq]; omega

theorem checkWave_shape {g : GridDP α} {p : WaveProposal} (h : checkWave g p = true) :
    cells p.skew = 6 := by
  unfold checkWave WaveProposal.reject? at h
  split at h
  · simp at h
  rename_i hs
  simp only [_root_.not_or, Decidable.not_not, List.any_eq_true, bne_iff_ne, _root_.not_exists,
    _root_.not_and,
    Decidable.not_not] at hs
  obtain ⟨h2, hr⟩ := hs
  match hp : p.skew, h2 with
  | [a, b], _ =>
    rw [hp] at hr
    simp [cells, hr a (by simp), hr b (by simp)]

/-- The budget loses only proposals that schedule more dependences than the source has. -/
theorem checkedWave_some_iff (g : GridDP α) (p : WaveProposal) :
    checkedWave g (some p) = some p ↔ checkWave g p = true ∧ p.deps.length ≤ g.deps.length := by
  constructor
  · intro h
    rcases gate_withFallback_cases (waveGate g) none (some p) (some p)
      with h' | ⟨hw, hc, -⟩
    · rw [checkedWave, h'] at h; cases h
    · simp only [waveGate, beq_self_eq_true, Option.all_some, Bool.true_and] at hc
      have := checkWave_shape hc
      simp only [waveGate, Option.elim, waveWitnessSize_eq, waveBudget] at hw
      exact ⟨hc, by omega⟩
  · rintro ⟨hc, hd⟩
    have := checkWave_shape hc
    refine gate_withFallback_accept _ _ ?_ (by simp [waveGate, hc])
    simp only [waveGate, Option.elim, waveWitnessSize_eq, waveBudget]; omega

/-! ## Consumers and mutants -/

/-- Fibonacci as an ordinary recursive definition. -/
def fibSeq : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fibSeq n + fibSeq (n + 1)

def fibRec : LinRec Nat := ⟨[1, 1], [0, 1]⟩

theorem fibSeq_satisfies : fibRec.Satisfies fibSeq := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · match n, hn with
    | 0, _ | 1, _ => rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by simp [LinRec.order, fibRec] at hn; omega⟩
    show fibSeq m + fibSeq (m + 1) = 0 + 1 * fibSeq (m + 2 - 1 - 0) + 1 * fibSeq (m + 2 - 1 - 1)
    simp only [Nat.zero_add, Nat.one_mul, show m + 2 - 1 - 0 = m + 1 by omega,
      show m + 2 - 1 - 1 = m by omega]
    exact Nat.add_comm _ _

/-- Non-symmetric order three: `a (n + 3) = 2 a (n + 2) - a (n + 1) + 3 a n`. -/
def tribSeq : Nat → Int
  | 0 => 1
  | 1 => 4
  | 2 => -2
  | n + 3 => 2 * tribSeq (n + 2) - tribSeq (n + 1) + 3 * tribSeq n

def tribRec : LinRec Int := ⟨[2, -1, 3], [1, 4, -2]⟩

theorem tribSeq_satisfies : tribRec.Satisfies tribSeq := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · match n, hn with
    | 0, _ | 1, _ | 2, _ => rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by simp [LinRec.order, tribRec] at hn; omega⟩
    show _ = 0 + 2 * tribSeq (m + 3 - 1 - 0) + -1 * tribSeq (m + 3 - 1 - 1) +
      3 * tribSeq (m + 3 - 1 - 2)
    simp only [show m + 3 - 1 - 0 = m + 2 by omega, show m + 3 - 1 - 1 = m + 1 by omega,
      show m + 3 - 1 - 2 = m by omega, tribSeq]
    omega

theorem fib_checked (cand : Option (RecProposal Nat)) (n : Nat) :
    execRec fibRec (checkedRec fibRec cand) n = fibSeq n := by
  rw [checkedRec_sound, seqTerm_eq fibSeq_satisfies (by decide) rfl]

theorem trib_checked (cand : Option (RecProposal Int)) (n : Nat) :
    execRec tribRec (checkedRec tribRec cand) n = tribSeq n := by
  rw [checkedRec_sound, seqTerm_eq tribSeq_satisfies (by decide) rfl]

/-- Mutant: a wrong companion coefficient is rejected and computes a different term. -/
def fibCoeffMutant : RecProposal Nat := ⟨2, [[1, 2], [1, 0]], [0, 1]⟩

theorem fibCoeffMutant_refuted :
    checkRec fibRec fibCoeffMutant = false ∧ fibCoeffMutant.term 3 ≠ fibSeq 3 := by
  refine ⟨by decide, ?_⟩
  rw [recTerm_sound (r := ⟨[1, 2], [0, 1]⟩) (by decide)]
  decide

/-- Mutant: the time row `i` leaves the west dependence inside one wave. -/
def westRow : GridDP Nat := ⟨1, 2, [(0, 1)], 0, fun _ _ xs => xs.sum + 1⟩
def sameWaveMutant : WaveProposal := ⟨[[1, 0], [0, 1]], [(0, 1)]⟩

theorem sameWaveMutant_refuted :
    checkWave westRow sameWaveMutant = false ∧ sameWaveMutant.run westRow 0 1 ≠ westRow.val 0 1 := by
  refine ⟨by decide, ?_⟩
  have h0 : westRow.val 0 0 = 1 := by rw [GridDP.val_eq]; rfl
  have h1 : westRow.val 0 1 = 2 := by
    simp only [westRow] at h0
    rw [GridDP.val_eq]; simp [GridDP.inputs, westRow, h0]
  rw [h1]
  decide

end LeanNative.Dataflow
