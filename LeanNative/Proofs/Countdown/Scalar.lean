/-
Gate 0 isolated proof slice: scalar countdown fold.

Scope: this module proves a restricted mathematical statement about an
executable *model* of a tagged-counter countdown loop under the
Lean64NatABI conventions (low bit 1 = immediate scalar `2*n+1`, low bit 0 =
heap pointer). It is NOT a proof about the actual Lean ABI, the compiler,
generated code, or any machine. `step` is a pure parameter, intended to be
instantiated later with a checked expression.

Self-contained: imports only `Init` (implicit); no project modules.
-/

namespace LeanNative.Countdown

/-! ## Source semantics -/

/-- Source fold: `F 0 a = a`, `F (n+1) a = F n (step a n)`. -/
def srcFold (step : UInt64 → UInt64 → UInt64) : Nat → UInt64 → UInt64
  | 0, a => a
  | n + 1, a => srcFold step n (step a (UInt64.ofNat n))

/-! ## Heap model and tagged reference operations -/

/-- Abstract heap: entries `(address, payload, refcount)`. Ownership is the
refcount. -/
abbrev Heap := List (UInt64 × UInt64 × Nat)

/-- Low bit 1 means immediate scalar. -/
def isScalar (t : UInt64) : Bool := (t &&& 1) == 1

/-- Boxed immediate representation of `n`: `2*n+1`. -/
def box (n : Nat) : UInt64 := UInt64.ofNat (2 * n + 1)

/-- Boxed zero and boxed one. -/
def boxedZero : UInt64 := 1
def boxedOne : UInt64 := 3

/-- Scalar comparison against boxed zero (tagged words compared directly). -/
def isZeroT (t : UInt64) : Bool := t == boxedZero

/-- Tagged subtraction of boxed one: `box a - box b = (ta - tb) + 1`,
i.e. with `boxedOne = 3`, subtract `2` from the tagged word. Only used on a
positive (non-`boxedZero`) counter. -/
def subOneT (t : UInt64) : UInt64 := t - (boxedOne - 1)

/-- Conversion of a tagged immediate to its unboxed word: logical shift right by 1. -/
def unbox (t : UInt64) : UInt64 := t >>> 1

/-- Decrement the refcount of the heap object at address `p` (model). -/
def decRef (h : Heap) (p : UInt64) : Heap :=
  h.map fun e => if e.1 == p then (e.1, e.2.1, e.2.2 - 1) else e

/-- Release: no-op on immediates, decrement on heap pointers. -/
def release (h : Heap) (t : UInt64) : Heap :=
  if isScalar t then h else decRef h t

/-! ## Machine states -/

inductive Pc
  | entry
  | loop
  | halt
  | fallback
  deriving DecidableEq, Repr

/-- Machine state: tagged counter `tag`, unboxed counter word `w`,
word accumulator `acc`, heap. -/
structure St where
  pc   : Pc
  tag  : UInt64
  w    : UInt64
  acc  : UInt64
  heap : Heap
  deriving DecidableEq, Repr

def init (t a : UInt64) (h : Heap) : St := ⟨.entry, t, 0, a, h⟩

/-! ## Target machine (the actual transition)

At entry the tag is tested; an even (heap) word falls back with all data
unchanged; an immediate is unboxed once (`unbox`, logical shift right 1) and
the loop runs on the unboxed word. -/

def tr (step : UInt64 → UInt64 → UInt64) (s : St) : St :=
  match s.pc with
  | .entry =>
      if isScalar s.tag then { s with pc := .loop, w := unbox s.tag }
      else { s with pc := .fallback }
  | .loop =>
      if s.w == 0 then { s with pc := .halt }
      else
        let p := s.w - 1
        { s with w := p, acc := step s.acc p }
  | .halt => s
  | .fallback => s

/-- Fuelled runner. `halt` and `fallback` are fixpoints of `tr`. -/
def run (step : UInt64 → UInt64 → UInt64) : Nat → St → St
  | 0, s => s
  | k + 1, s => run step k (tr step s)

/-! ## Tagged reference machine (bridge)

Runs directly on the tagged counter using the tagged reference operations:
compare with `boxedZero`, `subOneT`, `release`, `unbox` of the predecessor. -/

def rtr (step : UInt64 → UInt64 → UInt64) (s : St) : St :=
  match s.pc with
  | .entry =>
      if isScalar s.tag then { s with pc := .loop }
      else { s with pc := .fallback }
  | .loop =>
      if isZeroT s.tag then { s with pc := .halt }
      else
        let t' := subOneT s.tag
        { s with tag := t', acc := step s.acc (unbox t'),
                 heap := release s.heap s.tag }
  | .halt => s
  | .fallback => s

def rrun (step : UInt64 → UInt64 → UInt64) : Nat → St → St
  | 0, s => s
  | k + 1, s => rrun step k (rtr step s)

/-! ## Arithmetic lemmas (Nat + UInt64 conversions) -/

theorem box_toNat {n : Nat} (hn : n < 2 ^ 63) : (box n).toNat = 2 * n + 1 := by
  unfold box
  exact UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)

/-- The initial tag `2*n+1` fits in 64 bits for every `n < 2^63`. -/
theorem tag_fits {n : Nat} (hn : n < 2 ^ 63) : 2 * n + 1 < 2 ^ 64 := by omega

theorem isScalar_box {n : Nat} (hn : n < 2 ^ 63) : isScalar (box n) = true := by
  unfold isScalar
  have h : ((box n) &&& 1).toNat = (1 : UInt64).toNat := by
    rw [UInt64.toNat_and, box_toNat hn, UInt64.toNat_one, Nat.and_one_is_mod]
    omega
  simp [UInt64.toNat_inj.mp h]

theorem unbox_box {n : Nat} (hn : n < 2 ^ 63) : unbox (box n) = UInt64.ofNat n := by
  unfold unbox
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, box_toNat hn, UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]
  simp [Nat.shiftRight_eq_div_pow]
  omega

theorem ofNat_toNat_lt {n : Nat} (hn : n < 2 ^ 63) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)

theorem isZeroT_box {n : Nat} (hn : n < 2 ^ 63) : isZeroT (box n) = (n == 0) := by
  unfold isZeroT boxedZero
  by_cases h0 : n = 0
  · subst h0; decide
  · have : box n ≠ 1 := by
      intro h
      have := congrArg UInt64.toNat h
      rw [box_toNat hn, UInt64.toNat_one] at this
      omega
    have h1 : (box n == 1) = false := by simpa using this
    have h2 : (n == 0) = false := by simpa using h0
    rw [h1, h2]

/-- Tagged subtraction of boxed one only on a successor: no underflow. -/
theorem subOneT_box_succ {k : Nat} (hk : k + 1 < 2 ^ 63) :
    subOneT (box (k + 1)) = box k := by
  unfold subOneT boxedOne
  apply UInt64.toNat_inj.mp
  have hle : (3 - 1 : UInt64) ≤ box (k + 1) := by
    have h2 : ((3 : UInt64) - 1).toNat = 2 := by decide
    rw [UInt64.le_iff_toNat_le, box_toNat hk, h2]; omega
  have h2 : ((3 : UInt64) - 1).toNat = 2 := by decide
  rw [UInt64.toNat_sub_of_le _ _ hle, box_toNat hk, box_toNat (by omega), h2]
  omega

theorem release_scalar (h : Heap) {t : UInt64} (ht : isScalar t = true) :
    release h t = h := by
  simp [release, ht]

theorem release_box (h : Heap) {n : Nat} (hn : n < 2 ^ 63) : release h (box n) = h :=
  release_scalar h (isScalar_box hn)

/-- Unboxed predecessor: for a nonzero word, `w - 1` has `toNat = w.toNat - 1`. -/
theorem pred_toNat {w : UInt64} (hw : w ≠ 0) : (w - 1).toNat = w.toNat - 1 := by
  have h1 : (1 : UInt64) ≤ w := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]
    have : w.toNat ≠ 0 := fun h => hw (UInt64.toNat_inj.mp (by simpa using h))
    omega
  rw [UInt64.toNat_sub_of_le _ _ h1, UInt64.toNat_one]

theorem ne_zero_of_toNat {w : UInt64} {k : Nat} (h : w.toNat = k + 1) : w ≠ 0 := by
  intro hw; subst hw; simp at h

/-! ## Transition-level facts about the actual machine `tr` -/

/-- Predecessor strictly decreases: one loop step of the actual transition on
a nonzero word yields a strictly smaller word (exactly one less). -/
theorem tr_loop_pred_lt (step : UInt64 → UInt64 → UInt64) (s : St)
    (hpc : s.pc = .loop) (hw : s.w ≠ 0) :
    (tr step s).pc = .loop ∧ (tr step s).w.toNat < s.w.toNat ∧
    (tr step s).w.toNat = s.w.toNat - 1 := by
  have hne : (s.w == 0) = false := by simpa using hw
  have hpos : 0 < s.w.toNat := by
    have : s.w.toNat ≠ 0 := fun h => hw (UInt64.toNat_inj.mp (by simpa using h))
    omega
  simp only [tr, hpc, hne]
  refine ⟨rfl, ?_, ?_⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte, pred_toNat hw] <;> omega

/-- The loop step on the actual transition never touches the heap. -/
theorem tr_loop_heap (step : UInt64 → UInt64 → UInt64) (s : St) (hpc : s.pc = .loop) :
    (tr step s).heap = s.heap := by
  simp only [tr, hpc]; split <;> rfl

/-- Entry on an immediate: unbox once by logical shift right 1. -/
theorem tr_entry_box (step : UInt64 → UInt64 → UInt64) {n : Nat} (hn : n < 2 ^ 63)
    (a : UInt64) (h : Heap) :
    tr step (init (box n) a h) = ⟨.loop, box n, UInt64.ofNat n, a, h⟩ := by
  simp [tr, init, isScalar_box hn, unbox_box hn]

/-- Fallback: on an even (heap) word at entry, the transition only changes
`pc`; pointer, payload, accumulator and ownership (the heap) are unchanged. -/
theorem tr_entry_even (step : UInt64 → UInt64 → UInt64) (p a : UInt64) (h : Heap)
    (hp : p % 2 = 0) :
    tr step (init p a h) = ⟨.fallback, p, 0, a, h⟩ := by
  have : isScalar p = false := by
    unfold isScalar
    have hnat : (p &&& 1).toNat = 0 := by
      rw [UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod]
      have := congrArg UInt64.toNat hp
      simpa [UInt64.toNat_mod] using this
    have : (p &&& 1) ≠ 1 := by
      intro e; rw [e, UInt64.toNat_one] at hnat; omega
    simpa using this
  simp [tr, init, this]

theorem run_fallback_fix (step : UInt64 → UInt64 → UInt64) :
    ∀ (k : Nat) (s : St), s.pc = .fallback → run step k s = s
  | 0, _, _ => rfl
  | k + 1, s, hs => by
      have : tr step s = s := by simp [tr, hs]
      simp only [run, this]; exact run_fallback_fix step k s hs

theorem run_halt_fix (step : UInt64 → UInt64 → UInt64) :
    ∀ (k : Nat) (s : St), s.pc = .halt → run step k s = s
  | 0, _, _ => rfl
  | k + 1, s, hs => by
      have : tr step s = s := by simp [tr, hs]
      simp only [run, this]; exact run_halt_fix step k s hs

/-- Fallback is the identity on data for an even pointer, for any fuel ≥ 1:
the pointer, payload, accumulator and ownership are all unchanged. -/
theorem run_even_fallback (step : UInt64 → UInt64 → UInt64) (p a : UInt64) (h : Heap)
    (hp : p % 2 = 0) (fuel : Nat) (hf : 1 ≤ fuel) :
    run step fuel (init p a h) = ⟨.fallback, p, 0, a, h⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  simp only [run, tr_entry_even step p a h hp]
  exact run_fallback_fix step k _ rfl

/-- Aligned heap pointers (multiple of 8) are even, hence fall back unchanged. -/
theorem run_aligned_fallback (step : UInt64 → UInt64 → UInt64) (p a : UInt64) (h : Heap)
    (hp : p.toNat % 8 = 0) (fuel : Nat) (hf : 1 ≤ fuel) :
    run step fuel (init p a h) = ⟨.fallback, p, 0, a, h⟩ := by
  apply run_even_fallback step p a h _ fuel hf
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_mod]; omega

/-! ## Loop correctness of the actual transition -/

theorem run_loop (step : UInt64 → UInt64 → UInt64) :
    ∀ (k : Nat) (t w a : UInt64) (h : Heap) (fuel : Nat),
      w.toNat = k → k + 1 ≤ fuel →
      run step fuel ⟨.loop, t, w, a, h⟩ = ⟨.halt, t, 0, srcFold step k a, h⟩
  | 0, t, w, a, h, fuel, hw, hf => by
      have w0 : w = 0 := UInt64.toNat_inj.mp (by simpa using hw)
      subst w0
      obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
      simp only [run, tr, beq_self_eq_true, ↓reduceIte]
      exact run_halt_fix step j _ rfl
  | k + 1, t, w, a, h, fuel, hw, hf => by
      have hne : w ≠ 0 := ne_zero_of_toNat hw
      obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
      have hb : (w == 0) = false := by simpa using hne
      have hp : (w - 1).toNat = k := by rw [pred_toNat hne]; omega
      have hpk : w - 1 = UInt64.ofNat k := by
        apply UInt64.toNat_inj.mp
        rw [hp, UInt64.toNat_ofNat_of_lt' (by have := UInt64.toNat_lt w; simp [UInt64.size]; omega)]
      simp only [run, tr, hb, Bool.false_eq_true, ↓reduceIte]
      rw [run_loop step k t (w - 1) (step a (w - 1)) h j hp (by omega), hpk]
      rfl

/-- **Main theorem (actual transition).** For every `n < 2^63`, starting at
entry with initial tag `2*n+1` (which fits), with fuel ≥ `n + 2`, the actual
machine takes the scalar branch, halts with result `srcFold step n a`, and
leaves the heap unchanged. -/
theorem run_correct (step : UInt64 → UInt64 → UInt64) {n : Nat} (hn : n < 2 ^ 63)
    (a : UInt64) (h : Heap) (fuel : Nat) (hf : n + 2 ≤ fuel) :
    (box n).toNat = 2 * n + 1 ∧
    isScalar (box n) = true ∧
    run step fuel (init (box n) a h) = ⟨.halt, box n, 0, srcFold step n a, h⟩ := by
  refine ⟨box_toNat hn, isScalar_box hn, ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
  simp only [run, tr_entry_box step hn a h]
  exact run_loop step n _ _ a h j (ofNat_toNat_lt hn) (by omega)

/-! ## Bridge: tagged reference operations ↔ unboxed target recurrence -/

/-- Simulation relation: same pc, accumulator and heap; in the loop, the
reference tag is `box` of the target's unboxed word. -/
def Rel (s r : St) : Prop :=
  s.pc = r.pc ∧ s.acc = r.acc ∧ s.heap = r.heap ∧
  (s.pc = .loop → s.w.toNat < 2 ^ 63 ∧ r.tag = box s.w.toNat)

/-- One-step loop bridge: the tagged reference step (`isZeroT`, `subOneT`,
`release`, `unbox`) and the unboxed target step agree. -/
theorem bridge_loop_step (step : UInt64 → UInt64 → UInt64) (s r : St)
    (hs : s.pc = .loop) (hR : Rel s r) : Rel (tr step s) (rtr step r) := by
  obtain ⟨hpc, hacc, hheap, hl⟩ := hR
  obtain ⟨hlt, htag⟩ := hl hs
  have hr : r.pc = .loop := hpc ▸ hs
  by_cases hw : s.w = 0
  · have hz : isZeroT r.tag = true := by
      rw [htag, isZeroT_box hlt, hw]; rfl
    have hb : (s.w == 0) = true := by simp [hw]
    simp only [tr, rtr, hs, hr, hz, hb, ↓reduceIte]
    exact ⟨rfl, hacc, hheap, fun h => nomatch h⟩
  · obtain ⟨k, hk⟩ : ∃ k, s.w.toNat = k + 1 := ⟨s.w.toNat - 1, by
      have : s.w.toNat ≠ 0 := fun h => hw (UInt64.toNat_inj.mp (by simpa using h))
      omega⟩
    have hz : isZeroT r.tag = false := by
      rw [htag, isZeroT_box hlt, hk]; rfl
    have hb : (s.w == 0) = false := by simpa using hw
    have hsub : subOneT r.tag = box k := by rw [htag, hk]; exact subOneT_box_succ (by omega)
    have hp : (s.w - 1).toNat = k := by rw [pred_toNat hw]; omega
    have hpk : s.w - 1 = UInt64.ofNat k := by
      apply UInt64.toNat_inj.mp; rw [hp, ofNat_toNat_lt (by omega)]
    have hrel : release r.heap r.tag = r.heap := by rw [htag]; exact release_box _ hlt
    simp only [tr, rtr, hs, hr, hz, hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨rfl, ?_, ?_, fun _ => ⟨by simp only; omega, ?_⟩⟩
    · simp only; rw [hsub, unbox_box (by omega), hpk, hacc]
    · simp only; rw [hrel, hheap]
    · simp only; rw [hsub, hp]

/-- Entry bridge: both machines enter the loop on `box n`, related. -/
theorem bridge_entry (step : UInt64 → UInt64 → UInt64) {n : Nat} (hn : n < 2 ^ 63)
    (a : UInt64) (h : Heap) :
    Rel (tr step (init (box n) a h)) (rtr step (init (box n) a h)) := by
  rw [tr_entry_box step hn]
  simp only [rtr, init, isScalar_box hn, ↓reduceIte]
  exact ⟨rfl, rfl, rfl, fun _ => ⟨by rw [ofNat_toNat_lt hn]; exact hn,
    by rw [ofNat_toNat_lt hn]⟩⟩

theorem rrun_halt_fix (step : UInt64 → UInt64 → UInt64) :
    ∀ (k : Nat) (s : St), s.pc = .halt → rrun step k s = s
  | 0, _, _ => rfl
  | k + 1, s, hs => by
      have : rtr step s = s := by simp [rtr, hs]
      simp only [rrun, this]; exact rrun_halt_fix step k s hs

/-- Lockstep bridge over the whole run, from any related loop states. -/
theorem bridge_run_loop (step : UInt64 → UInt64 → UInt64) :
    ∀ (fuel : Nat) (s r : St), s.pc = .loop → Rel s r →
      Rel (run step fuel s) (rrun step fuel r)
  | 0, _, _, _, hR => hR
  | k + 1, s, r, hs, hR => by
      have h1 := bridge_loop_step step s r hs hR
      simp only [run, rrun]
      by_cases hl : (tr step s).pc = .loop
      · exact bridge_run_loop step k _ _ hl h1
      · -- the target step left the loop, so it halted
        have hh : (tr step s).pc = .halt := by
          simp only [tr, hs] at hl ⊢; split at hl <;> simp_all
        have hh' : (rtr step r).pc = .halt := h1.1 ▸ hh
        rw [run_halt_fix step k _ hh, rrun_halt_fix step k _ hh']
        exact h1

/-- **Bridge theorem.** The tagged reference machine computes the same
result and heap as the actual unboxed target machine, hence `srcFold`. -/
theorem rrun_correct (step : UInt64 → UInt64 → UInt64) {n : Nat} (hn : n < 2 ^ 63)
    (a : UInt64) (h : Heap) (fuel : Nat) (hf : n + 2 ≤ fuel) :
    (rrun step fuel (init (box n) a h)).pc = .halt ∧
    (rrun step fuel (init (box n) a h)).acc = srcFold step n a ∧
    (rrun step fuel (init (box n) a h)).heap = h := by
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
  have hR := bridge_run_loop step j _ _ (by rw [tr_entry_box step hn]) (bridge_entry step hn a h)
  have hT := (run_correct step hn a h (j + 1) hf).2.2
  simp only [run] at hT
  rw [hT] at hR
  obtain ⟨p, ac, hp, -⟩ := hR
  exact ⟨p.symm, ac.symm, hp.symm⟩

/-! ## Executable guards (small fuel only; never iterate huge lengths) -/

/-- Concrete pure step for guards. -/
def gstep (a i : UInt64) : UInt64 := a * 31 + i + 7

def gheap : Heap := [(8, 42, 1), (16, 99, 2)]

-- n = 0 (tag 1)
example : run gstep 2 (init 1 5 gheap) = ⟨.halt, 1, 0, 5, gheap⟩ := by decide
example : (rrun gstep 2 (init 1 5 gheap)).acc = 5 := by decide
-- n = 1 (tag 3): F(1,5) = gstep 5 0 = 162
example : run gstep 3 (init 3 5 gheap) = ⟨.halt, 3, 0, 162, gheap⟩ := by decide
example : (run gstep 3 (init 3 5 gheap)).acc = srcFold gstep 1 5 := by decide
example : rrun gstep 3 (init 3 5 gheap) = ⟨.halt, 1, 0, 162, gheap⟩ := by decide
-- n = 3, positive
example : (run gstep 5 (init 7 5 gheap)).acc = srcFold gstep 3 5 := by decide
example : (rrun gstep 5 (init 7 5 gheap)).acc = srcFold gstep 3 5 := by decide
-- insufficient fuel is detectably not halted
example : (run gstep 2 (init 3 5 gheap)).pc = .loop := by decide
-- max scalar: n = 2^63 - 1, tag = 2^64 - 1 (only entry and one step)
example : box (2 ^ 63 - 1) = 0xFFFFFFFFFFFFFFFF := by decide
example : tr gstep (init 0xFFFFFFFFFFFFFFFF 5 gheap)
    = ⟨.loop, 0xFFFFFFFFFFFFFFFF, 0x7FFFFFFFFFFFFFFF, 5, gheap⟩ := by decide
example : run gstep 2 (init 0xFFFFFFFFFFFFFFFF 5 gheap)
    = ⟨.loop, 0xFFFFFFFFFFFFFFFF, 0x7FFFFFFFFFFFFFFE,
       gstep 5 0x7FFFFFFFFFFFFFFE, gheap⟩ := by decide
example : subOneT 0xFFFFFFFFFFFFFFFF = 0xFFFFFFFFFFFFFFFD ∧
    unbox 0xFFFFFFFFFFFFFFFD = 0x7FFFFFFFFFFFFFFE := by decide
example : (run gstep (2 ^ 63 + 1) (init (box (2 ^ 63 - 1)) 5 gheap)).acc
    = srcFold gstep (2 ^ 63 - 1) 5 := by
  rw [(run_correct (n := 2 ^ 63 - 1) gstep (by omega) 5 gheap (2 ^ 63 + 1) (by omega)).2.2]
-- even entry: fallback, everything unchanged
example : run gstep 3 (init 0 5 gheap) = ⟨.fallback, 0, 0, 5, gheap⟩ := by decide
example : run gstep 3 (init 8 5 gheap) = ⟨.fallback, 8, 0, 5, gheap⟩ := by decide
example : run gstep 3 (init 0xFFFFFFFFFFFFFFFE 5 gheap)
    = ⟨.fallback, 0xFFFFFFFFFFFFFFFE, 0, 5, gheap⟩ := by decide
-- release: no-op on immediates, effective on heap pointers
example : release gheap 3 = gheap := by decide
example : release gheap 8 = [(8, 42, 0), (16, 99, 2)] := by decide

/-! ### Mutation-sensitive guards

Each mutant changes one operation; a guard shows it disagrees with the
actual transition on a small input, so the theorems above are not vacuous
with respect to that operation. -/

/-- Mutant: entry test inverted. -/
def trM1 (step : UInt64 → UInt64 → UInt64) (s : St) : St :=
  match s.pc with
  | .entry => if !isScalar s.tag then { s with pc := .loop, w := unbox s.tag }
              else { s with pc := .fallback }
  | _ => tr step s
/-- Mutant: arithmetic (sign-preserving) shift instead of logical shift. -/
def trM2 (step : UInt64 → UInt64 → UInt64) (s : St) : St :=
  match s.pc with
  | .entry => if isScalar s.tag
              then { s with pc := .loop, w := (s.tag.toInt64 >>> 1).toUInt64 }
              else { s with pc := .fallback }
  | _ => tr step s
/-- Mutant: fold index uses the counter instead of its predecessor. -/
def trM3 (step : UInt64 → UInt64 → UInt64) (s : St) : St :=
  match s.pc with
  | .loop => if s.w == 0 then { s with pc := .halt }
             else { s with w := s.w - 1, acc := step s.acc s.w }
  | _ => tr step s
/-- Mutant: fallback clobbers the accumulator. -/
def trM4 (step : UInt64 → UInt64 → UInt64) (s : St) : St :=
  match s.pc with
  | .entry => if isScalar s.tag then { s with pc := .loop, w := unbox s.tag }
              else { s with pc := .fallback, acc := 0 }
  | _ => tr step s

example : tr gstep (init 3 5 gheap) ≠ trM1 gstep (init 3 5 gheap) := by decide
example : tr gstep (init 8 5 gheap) ≠ trM1 gstep (init 8 5 gheap) := by decide
example : tr gstep (init 0xFFFFFFFFFFFFFFFF 5 gheap)
    ≠ trM2 gstep (init 0xFFFFFFFFFFFFFFFF 5 gheap) := by decide
example : tr gstep ⟨.loop, 3, 1, 5, gheap⟩ ≠ trM3 gstep ⟨.loop, 3, 1, 5, gheap⟩ := by decide
example : tr gstep (init 8 5 gheap) ≠ trM4 gstep (init 8 5 gheap) := by decide

/-- Mutant tagged ops: subtracting boxed one literally (3) breaks the tag;
comparing with unboxed 0 misses boxed zero; release on immediate must not
touch the heap even when the immediate equals some address bit pattern. -/
example : (3 : UInt64) - 3 ≠ box 0 ∧ subOneT 3 = box 0 := by decide
example : isZeroT (box 0) = true ∧ ((box 0) == 0) = false := by decide
example : release [(3, 1, 1)] 3 = [(3, 1, 1)] ∧ decRef [(3, 1, 1)] 3 ≠ [(3, 1, 1)] := by decide

end LeanNative.Countdown

#print axioms LeanNative.Countdown.run_correct
#print axioms LeanNative.Countdown.rrun_correct
#print axioms LeanNative.Countdown.bridge_loop_step
#print axioms LeanNative.Countdown.tr_loop_pred_lt
#print axioms LeanNative.Countdown.run_even_fallback
#print axioms LeanNative.Countdown.run_aligned_fallback
#print axioms LeanNative.Countdown.subOneT_box_succ
#print axioms LeanNative.Countdown.tag_fits
