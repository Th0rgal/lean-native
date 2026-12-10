/-!
# Wave 3 dogfood target 3 — `lean-ui` SDF layout kernel (`sdfRoundedRect16`)

Extracted verbatim from `Th0rgal/lean-ui@f86c2c4` (`lean/LeanUI/Defs.lean:16` `Rect`,
`lean/LeanUI/Vulkan.lean:220` `CornerRadii`, `:275` `isqrt`, `:287` `sdfRoundedRect16`).

* `sdfRoundedRect16Ref` — the shipped kernel, unchanged.
* `sdfRoundedRect16Opt` — the certified kernel: when one clamped axis distance is `0`
  (interior pixels and the four straight edge bands, the bulk of every rounded-rectangle
  raster), the outside length is that of the other axis, so both Newton `isqrt` calls are
  skipped. Corner pixels take the shipped path unchanged.
* `isqrt_mul_self` — Newton convergence: the shipped 64-step `isqrt` returns `m` on `m * m`
  for every `m < 2 ^ 32` (error halving from a power-of-two start above `m`).
* `sdfRoundedRect16_csimp : @sdfRoundedRect16Ref = @sdfRoundedRect16Opt` — pure-kernel
  `@[csimp]` replacement, for all rectangles, radii and pixels.
-/

namespace Wave3Dogfood.Sdf

/-- `LeanUI.Rect`: axis-aligned rectangle; `w`/`h` are extents. -/
structure Rect where
  x : Int
  y : Int
  w : Int
  h : Int

/-- `LeanUI.CornerRadii`: `(tl, tr, br, bl)`. -/
abbrev CornerRadii := Nat × Nat × Nat × Nat

/-- Shipped integer square root (`lean/LeanUI/Vulkan.lean:275`). -/
@[inline] def isqrt (n : Nat) : Nat := Id.run do
  if n == 0 then return 0
  let mut x := 2 ^ (n.log2 / 2 + 1)
  for _ in [0:64] do
    let y := (x + n / x) / 2
    if y ≥ x then break
    x := y
  return x

/-- Shipped signed distance in `1/16` px (`lean/LeanUI/Vulkan.lean:287`). -/
def sdfRoundedRect16Ref (r : Rect) (radii : CornerRadii) (px py : Int) : Int :=
  let (tl, tr, br, bl) := radii
  let rw : Nat := r.w.toNat
  let rh : Nat := r.h.toNat
  let hx16 : Int := (rw : Int) * 8
  let hy16 : Int := (rh : Int) * 8
  let cx16 : Int := r.x * 16 + hx16
  let cy16 : Int := r.y * 16 + hy16
  let px16 : Int := px * 16 + 8
  let py16 : Int := py * 16 + 8
  let dx16 : Int := px16 - cx16
  let dy16 : Int := py16 - cy16
  let rawRad : Nat :=
    if dx16 < 0 then
      if dy16 < 0 then tl else bl
    else
      if dy16 < 0 then tr else br
  let maxR : Nat := min (rw / 2) (rh / 2)
  let rad : Nat := min rawRad maxR
  let rad16 : Int := (rad : Int) * 16
  let qx16 : Int := (dx16.natAbs : Int) - hx16 + rad16
  let qy16 : Int := (dy16.natAbs : Int) - hy16 + rad16
  let mx16 : Nat := if qx16 > 0 then qx16.toNat else 0
  let my16 : Nat := if qy16 > 0 then qy16.toNat else 0
  let isCircleCap : Bool := rad ≤ 1 || rawRad > maxR || (rw == rh && rawRad ≥ maxR)
  let outLen16 : Int :=
    if max mx16 my16 ≥ rad * 16 + 16 then
      (max mx16 my16 : Int)
    else if isCircleCap then
      (isqrt (mx16 * mx16 + my16 * my16) : Int)
    else
      let sx := mx16 * mx16
      let sy := my16 * my16
      (isqrt (isqrt (sx * sx + sy * sy)) : Int)
  let inMax16 : Int := min (max qx16 qy16) 0
  inMax16 + outLen16 - rad16

/-- Shipped outside length, as a function of the clamped axis distances. -/
@[inline] def outLenShipped (mx16 my16 rad : Nat) (isCircleCap : Bool) : Int :=
  if max mx16 my16 ≥ rad * 16 + 16 then
    (max mx16 my16 : Int)
  else if isCircleCap then
    (isqrt (mx16 * mx16 + my16 * my16) : Int)
  else
    let sx := mx16 * mx16
    let sy := my16 * my16
    (isqrt (isqrt (sx * sx + sy * sy)) : Int)

/-- Outside length with the axis-aligned fast path (no `isqrt` when one axis distance is `0`). -/
@[inline] def outLenFast (mx16 my16 rad : Nat) (isCircleCap : Bool) : Int :=
  if my16 == 0 && mx16 < 65536 then (mx16 : Int)
  else if mx16 == 0 && my16 < 65536 then (my16 : Int)
  else outLenShipped mx16 my16 rad isCircleCap

/-- Certified kernel: `@[csimp]` right-hand side. -/
def sdfRoundedRect16Opt (r : Rect) (radii : CornerRadii) (px py : Int) : Int :=
  let (tl, tr, br, bl) := radii
  let rw : Nat := r.w.toNat
  let rh : Nat := r.h.toNat
  let hx16 : Int := (rw : Int) * 8
  let hy16 : Int := (rh : Int) * 8
  let cx16 : Int := r.x * 16 + hx16
  let cy16 : Int := r.y * 16 + hy16
  let px16 : Int := px * 16 + 8
  let py16 : Int := py * 16 + 8
  let dx16 : Int := px16 - cx16
  let dy16 : Int := py16 - cy16
  let rawRad : Nat :=
    if dx16 < 0 then
      if dy16 < 0 then tl else bl
    else
      if dy16 < 0 then tr else br
  let maxR : Nat := min (rw / 2) (rh / 2)
  let rad : Nat := min rawRad maxR
  let rad16 : Int := (rad : Int) * 16
  let qx16 : Int := (dx16.natAbs : Int) - hx16 + rad16
  let qy16 : Int := (dy16.natAbs : Int) - hy16 + rad16
  let mx16 : Nat := if qx16 > 0 then qx16.toNat else 0
  let my16 : Nat := if qy16 > 0 then qy16.toNat else 0
  let isCircleCap : Bool := rad ≤ 1 || rawRad > maxR || (rw == rh && rawRad ≥ maxR)
  let inMax16 : Int := min (max qx16 qy16) 0
  inMax16 + outLenFast mx16 my16 rad isCircleCap - rad16

private theorem sub_mul_add_le (m d : Nat) (h : d ≤ m) : (m - d) * (m + d) ≤ m * m := by
  obtain ⟨e, rfl⟩ : ∃ e, m = d + e := ⟨m - d, by omega⟩
  rw [show d + e - d = e by omega]
  simp only [Nat.mul_add, Nat.add_mul]
  have := Nat.mul_comm d e
  omega

/-- Integer AM-GM: one Newton step from `x ≥ m` never drops below `m` on `m * m`. -/
private theorem newton_ge (m x : Nat) (hx : m ≤ x) (hpos : 0 < x) :
    m ≤ (x + m * m / x) / 2 := by
  have hdm := Nat.div_add_mod (m * m) x
  have hlt := Nat.mod_lt (m * m) hpos
  generalize m * m / x = q at hdm ⊢
  generalize m * m % x = r at hdm hlt
  suffices h : m * 2 ≤ x + q by omega
  apply Nat.le_of_not_lt
  intro hs
  have hd : x - m ≤ m := by omega
  have hq : q + 1 ≤ m - (x - m) := by omega
  have h1 : (q + 1) * x ≤ (m - (x - m)) * (m + (x - m)) := by
    rw [show m + (x - m) = x by omega]
    exact Nat.mul_le_mul_right x hq
  have h2 := sub_mul_add_le m (x - m) hd
  have h3 : (q + 1) * x = x * q + x := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q x]
  omega

/-- Above a positive root, a Newton step on `m * m` at least halves the error. -/
private theorem newton_step (m x : Nat) (hm : 0 < m) (hx : m < x) :
    (x + m * m / x) / 2 < x ∧ (x + m * m / x) / 2 - m ≤ (x - m - 1) / 2 := by
  have hmx : m * m < m * x := (Nat.mul_lt_mul_left hm).mpr hx
  have hq : m * m / x < m := (Nat.div_lt_iff_lt_mul (by omega)).mpr hmx
  generalize m * m / x = q at hq ⊢
  constructor <;> omega

/-- The shipped `isqrt` loop body. -/
private def newtonBody (n : Nat) : Nat → Nat → Id (ForInStep Nat) := fun _ x =>
  if (x + n / x) / 2 ≥ x then pure (ForInStep.done x) else pure (ForInStep.yield ((x + n / x) / 2))

private theorem newton_loop (m : Nat) (hm : 0 < m) : ∀ (l : List Nat) (x : Nat),
    m ≤ x → x - m < 2 ^ l.length → Id.run (forIn l x (newtonBody (m * m))) = m := by
  intro l
  induction l with
  | nil => intro x h1 h2; simp only [List.length_nil, Nat.pow_zero] at h2; simp; omega
  | cons a as ih =>
    intro x h1 h2
    rw [List.forIn_cons]
    by_cases hstop : (x + m * m / x) / 2 ≥ x
    · simp only [newtonBody, hstop, ↓reduceIte]
      show x = m
      rcases Nat.lt_or_eq_of_le h1 with hlt | heq
      · exact absurd hstop (Nat.not_le.mpr (newton_step m x hm hlt).1)
      · exact heq.symm
    · simp only [newtonBody, hstop, ↓reduceIte]
      have hlt : m < x := by
        rcases Nat.lt_or_eq_of_le h1 with h | h
        · exact h
        · subst h; exact absurd (newton_ge m m (Nat.le_refl m) hm) hstop
      have hs := newton_step m x hm hlt
      apply ih
      · exact newton_ge m x h1 (by omega)
      · simp only [List.length_cons, Nat.pow_succ] at h2
        omega

/-- Newton convergence on perfect squares: `isqrt (m * m) = m` for every `m < 2 ^ 32`. -/
theorem isqrt_mul_self (m : Nat) (hm : m < 2 ^ 32) : isqrt (m * m) = m := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; rfl
  have hn : m * m ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hsq : m * m < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_lt_of_le hm (Nat.le_of_lt hm) (by decide : 0 < 2 ^ 32)
    rwa [← Nat.pow_add] at this
  have hL : (m * m).log2 < 64 := (Nat.log2_lt hn).mpr hsq
  have hx0 : m < 2 ^ ((m * m).log2 / 2 + 1) := by
    apply Nat.mul_self_lt_mul_self_iff.mp
    rw [← Nat.pow_add]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
  have hx1 : 2 ^ ((m * m).log2 / 2 + 1) ≤ 2 ^ 33 := Nat.pow_le_pow_right (by decide) (by omega)
  have hloop := newton_loop m hpos (List.range' 0 64 1) (2 ^ ((m * m).log2 / 2 + 1))
    (Nat.le_of_lt hx0) (by rw [List.length_range']; omega)
  have hbne : (m * m == 0) = false := by simpa using hn
  simp only [isqrt, hbne, Std.Legacy.Range.forIn_eq_forIn_range']
  exact hloop

/-- The fast path returns the shipped outside length on every input. -/
theorem outLenFast_eq (mx16 my16 rad : Nat) (cap : Bool) :
    outLenFast mx16 my16 rad cap = outLenShipped mx16 my16 rad cap := by
  unfold outLenFast outLenShipped
  by_cases hy : my16 = 0 ∧ mx16 < 65536
  · obtain ⟨rfl, hx⟩ := hy
    have hsq : mx16 * mx16 < 2 ^ 32 := Nat.lt_of_lt_of_le (Nat.mul_self_lt_mul_self hx) (by decide)
    have h1 := isqrt_mul_self mx16 (by omega)
    have h2 := isqrt_mul_self (mx16 * mx16) hsq
    simp only [Nat.mul_zero, Nat.add_zero, h1, h2, Nat.max_zero, beq_self_eq_true,
      decide_eq_true hx, Bool.and_self, ↓reduceIte]
    split <;> (try split) <;> omega
  · have hy' : (my16 == 0 && decide (mx16 < 65536)) = false := by
      cases h : my16 == 0 <;> simp_all
    rw [hy']
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hx : mx16 = 0 ∧ my16 < 65536
    · obtain ⟨rfl, hyl⟩ := hx
      have hsq : my16 * my16 < 2 ^ 32 := Nat.lt_of_lt_of_le (Nat.mul_self_lt_mul_self hyl) (by decide)
      have h1 := isqrt_mul_self my16 (by omega)
      have h2 := isqrt_mul_self (my16 * my16) hsq
      simp only [Nat.mul_zero, Nat.zero_add, h1, h2, Nat.zero_max, beq_self_eq_true,
        decide_eq_true hyl, Bool.and_self, ↓reduceIte]
      split <;> (try split) <;> omega
    · have hx' : (mx16 == 0 && decide (my16 < 65536)) = false := by
        cases h : mx16 == 0 <;> simp_all
      rw [hx']
      rfl

theorem sdfRoundedRect16Ref_eq_opt (r : Rect) (radii : CornerRadii) (px py : Int) :
    sdfRoundedRect16Ref r radii px py = sdfRoundedRect16Opt r radii px py := by
  obtain ⟨tl, tr, br, bl⟩ := radii
  simp only [sdfRoundedRect16Ref, sdfRoundedRect16Opt, outLenFast_eq]
  rfl

/-- Pure-kernel `@[csimp]` constant replacement. -/
@[csimp] theorem sdfRoundedRect16_csimp : @sdfRoundedRect16Ref = @sdfRoundedRect16Opt := by
  funext r radii px py
  exact sdfRoundedRect16Ref_eq_opt r radii px py

/-- Benchmark scene: rounded rectangles as laid out by `lean-ui` (buttons, cards, avatar,
    chips, toggles, an asymmetric panel and a large modal). -/
def scene : Array (Rect × CornerRadii) := #[
  (⟨10, 10, 200, 40⟩, (8, 8, 8, 8)),
  (⟨20, 70, 320, 180⟩, (12, 12, 12, 12)),
  (⟨5, 260, 64, 64⟩, (32, 32, 32, 32)),
  (⟨100, 340, 120, 32⟩, (16, 16, 16, 16)),
  (⟨300, 10, 90, 48⟩, (6, 20, 6, 20)),
  (⟨400, 80, 24, 24⟩, (4, 4, 4, 4)),
  (⟨360, 200, 140, 90⟩, (0, 10, 24, 3)),
  (⟨40, 420, 480, 300⟩, (20, 20, 20, 20))]

/-- Rasterize every scene rect over its bounding box plus a 2 px exterior apron (interior,
    straight-edge, corner and exterior pixels), folding the `roundedClipCov`-style coverage and
    the raw distance into an FNV digest. Returns `(digest, pixel count)`. -/
def rasterDigest (sdf : Rect → CornerRadii → Int → Int → Int) (frames : Nat) : UInt64 × Nat :=
  Id.run do
  let mut acc : UInt64 := 0xcbf29ce484222325
  let mut cnt : Nat := 0
  for frame in [0:frames] do
    for (r, radii) in scene do
      let x0 := r.x - 2 + (frame % 3 : Nat)
      let y0 := r.y - 2
      for j in [0:(r.h.toNat + 4)] do
        for i in [0:(r.w.toNat + 4)] do
          let d := sdf r radii (x0 + i) (y0 + j)
          let cov : Nat := if d ≥ 8 then 0 else if d ≤ -8 then 255 else ((8 - d).toNat * 255) / 16
          acc := (acc ^^^ cov.toUInt64 ^^^ (d.toInt64.toUInt64 <<< 8)) * 0x100000001b3
          cnt := cnt + 1
  return (acc, cnt)

end Wave3Dogfood.Sdf

/-- Bench harness: prints `<work_units> <error_count> <digest>`; the error count is `1` if the centre
    pixel of a `10×10` rounded rect is not reported strictly inside. -/
def main : IO Unit := do
  let (d, n) := Wave3Dogfood.Sdf.rasterDigest Wave3Dogfood.Sdf.sdfRoundedRect16Ref 4
  let bad := if Wave3Dogfood.Sdf.sdfRoundedRect16Ref ⟨0, 0, 10, 10⟩ (2, 2, 2, 2) 5 5 < 0 then 0 else 1
  IO.println s!"{n} {bad} {d}"
