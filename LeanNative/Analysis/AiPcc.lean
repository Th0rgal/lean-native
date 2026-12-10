/-!
# `LN-A2`: Reduced-Product Abstract-Interpretation PCC (`LeanNative.Analysis.AiPcc`)

Pure `Init`-only definitions for a **proof-carrying abstract interpreter** over `LNIR0`:

1. `Tnum`: Linux-eBPF-style tristate bitmask (`value` = known-1 bits, `mask` = unknown bits).
2. `WrappedInterval`: 64-bit wrapped interval `[lo, lo + size)` with wrap-around.
3. `StridedCong`: value `≡ base (mod 2 ^ logStride)` alignment congruence.
4. `Initialized`: the initializedness lattice (`Init` / `Uninit` / `Maybe`).
5. `Abst`: the reduced product plus the **mutual reductions** that tighten each component.
6. Transfer functions for the `LNIR0` obligations named by the roadmap (`guard`, slice bounds,
   shift masks `b &&& 63`, alignment, `LLVMAst` `nuw` / `nsw` discharge).
7. `Wto`: the single-pass Bourdoncle weak-topological-ordering post-fixpoint checker.

Every type lives here (never in `LeanNative/Proofs/**`, which forbids `inductive` / `structure`);
`LeanNative/Proofs/Passes/AiPccProofs.lean` carries the soundness theorems only.
No `partial`, no `unsafe`, no `opaque`, no `bv_decide`, no `native_decide`.
-/

namespace LeanNative.Analysis

/-! ## Concrete 64-bit word semantics (`Nat` model, `mod 2 ^ 64`) -/

/-- Word width of the `LNIR0` scalar target (`Lit.word` carries a `BitVec 64`). -/
def wordBits : Nat := 64

/-- All-ones mask over the low `wordBits` bits. -/
def wordMask : Nat := 2 ^ wordBits - 1

/-- Wrapping 64-bit addition. -/
def wadd (a b : Nat) : Nat := (a + b) % 2 ^ wordBits

/-- Wrapping 64-bit negation (`-x` modulo `2 ^ 64`, i.e. two's complement). -/
def wneg (x : Nat) : Nat := (2 ^ wordBits - x % 2 ^ wordBits) % 2 ^ wordBits

/-- Wrapping 64-bit subtraction, defined as `a + (-b)` (two's complement, never truncating). -/
def wsub (a b : Nat) : Nat := wadd a (wneg b)

/-- Wrapping 64-bit multiplication. -/
def wmul (a b : Nat) : Nat := (a * b) % 2 ^ wordBits

/-- 64-bit bitwise and. -/
def wand (a b : Nat) : Nat := (a &&& b) % 2 ^ wordBits

/-- 64-bit bitwise or. -/
def wor (a b : Nat) : Nat := (a ||| b) % 2 ^ wordBits

/-- 64-bit bitwise xor. -/
def wxor (a b : Nat) : Nat := (a ^^^ b) % 2 ^ wordBits

/-- 64-bit bitwise complement (`x ^^^ wordMask`; `Nat` has no `Complement` instance). -/
def wnot (x : Nat) : Nat := (x ^^^ wordMask) % 2 ^ wordBits

/-- 64-bit logical left shift with the `LNIR0` / LLVM shift mask (`b &&& 63`). -/
def wshl (a b : Nat) : Nat := (a <<< (b % wordBits)) % 2 ^ wordBits

/-- 64-bit logical right shift with the `LNIR0` / LLVM shift mask (`b &&& 63`). -/
def wshr (a b : Nat) : Nat := (a >>> (b % wordBits)) % 2 ^ wordBits

/-! ## Bit-search helper (structural, computable, provably characterized) -/

/-- Smallest `i < n` with `m.testBit i = true`, or `n` when `m` has no set bit below `n`. -/
def firstSetBit (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if m.testBit 0 then 0 else firstSetBit (m / 2) n + 1

/-- Index of the lowest unknown bit of `u` (capped at `wordBits`), i.e. the width of the
    known low prefix shared by two operands whose unknown bits are `u`. -/
def lowestUnknown (u : Nat) : Nat := firstSetBit u wordBits

/-! ## `Tnum`: Linux-eBPF-style tristate bitmask -/

/-- Tristate bitmask: `value` holds the known-1 bits, `mask` the unknown bits.  A bit that is
    neither in `value` nor in `mask` is a known-0 bit.  Like eBPF's `tnum`, the domain has no
    bottom element (empty concretization is unrepresentable); "definitely uninitialized" is
    carried by the separate `Initialized` component of the reduced product. -/
structure Tnum where
  value : Nat
  mask  : Nat
  deriving Repr, DecidableEq, Inhabited

namespace Tnum

/-- Concretization: below `wordBits`, every bit that `t` declares known agrees with `v`.
    Bits above `wordBits` are unconstrained (they are outside the word). -/
def mem (t : Tnum) (v : Nat) : Prop :=
  ∀ i, i < wordBits → t.mask.testBit i = false → v.testBit i = t.value.testBit i

/-- `Tnum` for a constant: every bit known. -/
def ofNat (v : Nat) : Tnum := ⟨v % 2 ^ wordBits, 0⟩

/-- Top element: every bit unknown. -/
def top : Tnum := ⟨0, wordMask⟩

/-- Semantic order (`⊑`): every concretization of `t` is a concretization of `t'`. -/
def le (t t' : Tnum) : Prop := ∀ v, t.mem v → t'.mem v

/-- Computable syntactic order used by the checker: `t` must not be unknown where `t'` is
    known, and must agree with `t'` on every bit `t'` declares known. -/
def leB (t t' : Tnum) : Bool :=
  ((t.mask &&& wnot t'.mask) == 0) && ((t.value ^^^ t'.value) &&& wnot t'.mask) == 0

/-- Join (`⊔`): eBPF `tnum_union` — known bits survive only where both operands agree. -/
def join (a b : Tnum) : Tnum :=
  let m := (a.mask ||| b.mask) ||| (a.value ^^^ b.value)
  ⟨(a.value ||| b.value) &&& wnot m, m⟩

/-- Meet (`⊓`): keeps only bits known in both operands; disagreement becomes unknown. -/
def meet (a b : Tnum) : Tnum :=
  ⟨(a.value &&& b.value) &&& wnot (a.mask ||| b.mask), a.mask ||| b.mask⟩

end Tnum

/-! ## `Tnum` transfer functions -/

/-- Known-bits conjunction.  A result bit stays unknown only when it is unknown in an operand
    *and* neither operand already pins it to zero, so `b &&& 63` is known to be below `64`. -/
def tnumAnd (a b : Tnum) : Tnum :=
  ⟨a.value &&& b.value,
   (a.mask ||| b.mask) &&& (a.value ||| a.mask) &&& (b.value ||| b.mask)⟩

/-- Known-bits disjunction. -/
def tnumOr (a b : Tnum) : Tnum := ⟨a.value ||| b.value, a.mask ||| b.mask⟩

/-- Known-bits exclusive or. -/
def tnumXor (a b : Tnum) : Tnum := ⟨a.value ^^^ b.value, a.mask ||| b.mask⟩

/-- Known-bits left shift by a constant amount. -/
def tnumShl (a : Tnum) (k : Nat) : Tnum := ⟨a.value <<< k, a.mask <<< k⟩

/-- Known-bits logical right shift by a constant amount. -/
def tnumShr (a : Tnum) (k : Nat) : Tnum := ⟨a.value >>> k, a.mask >>> k⟩

/-- Known-bits addition.  The low `lowestUnknown (a.mask ||| b.mask)` bits of the sum are exact
    (no unknown operand bit can inject a carry below that position); every higher bit is
    unknown.  This is the carry-aware prefix refinement of eBPF's `tnum_add` closed form. -/
def tnumAdd (a b : Tnum) : Tnum :=
  let k := lowestUnknown (a.mask ||| b.mask)
  ⟨(a.value + b.value) % 2 ^ k, (2 ^ (wordBits - k) - 1) <<< k⟩

/-- Known-bits negation.  Two's-complement negation propagates a borrow through every unknown
    bit, so no bit of `-x` is known when `x` has an unknown bit; the value field keeps the
    negation of the known bits for the (fully known) `mask = 0` case. -/
def tnumNeg (a : Tnum) : Tnum := ⟨wneg a.value, wordMask⟩

/-- Known-bits subtraction `a - b = a + (-b)`.  Precision is inherited from `tnumAdd` on `a`
    together with `tnumNeg`; a borrow-aware prefix refinement would need a modular-subtraction
    lemma (`mod_sub_of_dvd`) that this slice deliberately leaves open. -/
def tnumSub (a b : Tnum) : Tnum := tnumAdd a (tnumNeg b)

/-- Known-bits multiplication by a constant power of two (`a * 2 ^ k`). -/
def tnumMulPow2 (a : Tnum) (k : Nat) : Tnum := tnumShl a k

/-! ## `WrappedInterval`: 64-bit wrapped interval `{ (base + i) mod 2 ^ 64 | i < size }` -/

/-- Wrapped interval: the `size` consecutive words starting at `base`, taken modulo `2 ^ 64`.
    `size = 0` is the empty interval; `size ≥ 2 ^ 64` is the full word range. -/
structure WInt where
  base : Nat
  size : Nat
  deriving Repr, DecidableEq, Inhabited

namespace WInt

/-- Concretization: `v` is one of the `size` words starting at `base` (mod `2 ^ 64`). -/
def mem (t : WInt) (v : Nat) : Prop := ∃ i, i < t.size ∧ v = (t.base + i) % 2 ^ wordBits

/-- Singleton interval for a constant. -/
def ofNat (v : Nat) : WInt := ⟨v % 2 ^ wordBits, 1⟩

/-- Top interval: every 64-bit word. -/
def top : WInt := ⟨0, 2 ^ wordBits⟩

/-- Semantic order. -/
def le (a b : WInt) : Prop := ∀ v, a.mem v → b.mem v

/-- Computable order used by the checker: `b` is the full range, or both start at the same word
    and `b` is at least as long.  Sound, deliberately coarse (shifted containment is not
    recognised; the checker only needs soundness). -/
def leB (a b : WInt) : Bool :=
  (b.size == 2 ^ wordBits && b.base % 2 ^ wordBits == 0) ||
    (a.base % 2 ^ wordBits == b.base % 2 ^ wordBits && decide (a.size ≤ b.size))

/-- Join: the larger interval when one contains the other, otherwise the full range. -/
def join (a b : WInt) : WInt :=
  if a.base ≤ b.base && b.base + b.size ≤ a.base + a.size then a
  else if b.base ≤ a.base && a.base + a.size ≤ b.base + b.size then b
  else top

/-- Widening.  Because `join` already falls back to `top` outside the containment cases, widening
    coincides with join on this domain (one step reaches the fixpoint). -/
def widen (a b : WInt) : WInt := join a b

end WInt

/-- Wrapped-interval addition: the sum of two intervals of sizes `sa`, `sb` has size
    `sa + sb - 1` (the extreme `sa - 1` plus `sb - 1` offset is reachable). -/
def wintAdd (a b : WInt) : WInt :=
  ⟨(a.base + b.base) % 2 ^ wordBits, a.size + b.size - 1⟩

/-- Wrapped-interval multiplication by a power of two (a left shift). -/
def wintMulPow2 (a : WInt) (k : Nat) : WInt :=
  ⟨(a.base <<< k) % 2 ^ wordBits, a.size <<< k⟩

/-- Wrapped-interval negation `-a`: the reversed run of `a.size` words ending at `-base`. -/
def wintNeg (a : WInt) : WInt :=
  ⟨(2 ^ wordBits - (a.base + (a.size - 1))) % 2 ^ wordBits, a.size⟩

/-- Wrapped-interval subtraction `a - b = a + (-b)`. -/
def wintSub (a b : WInt) : WInt := wintAdd a (wintNeg b)

/-! ## `StridedCong`: alignment congruence `v ≡ base (mod 2 ^ logStride)` -/

/-- Strided congruence class: the low `logStride` bits of a value are exactly those of `base`. -/
structure StridedCong where
  base      : Nat
  logStride : Nat
  deriving Repr, DecidableEq, Inhabited

namespace StridedCong

/-- Concretization. -/
def mem (t : StridedCong) (v : Nat) : Prop :=
  v % 2 ^ t.logStride = t.base % 2 ^ t.logStride

/-- Exact congruence class for a constant (`logStride = wordBits`). -/
def ofNat (v : Nat) : StridedCong := ⟨v % 2 ^ wordBits, wordBits⟩

/-- Top: no alignment information (`mod 1`). -/
def top : StridedCong := ⟨0, 0⟩

/-- Semantic order. -/
def le (a b : StridedCong) : Prop := ∀ v, a.mem v → b.mem v

/-- Computable order: `a` is at least as precise as `b` when its stride is finer and its base
    agrees with `b`'s modulo the coarser stride. -/
def leB (a b : StridedCong) : Bool :=
  decide (b.logStride ≤ a.logStride) &&
    (a.base % 2 ^ b.logStride == b.base % 2 ^ b.logStride)

/-- Join / addition: the coarsest stride that both operands refine, with the base sum. -/
def join (a b : StridedCong) : StridedCong :=
  ⟨(a.base + b.base) % 2 ^ min a.logStride b.logStride, min a.logStride b.logStride⟩

/-- Strided addition (identical to `join`: `a + b ≡ base_a + base_b (mod 2 ^ min)`). -/
def add (a b : StridedCong) : StridedCong := join a b

/-- Strided addition clamped to `wordBits`, so the result is always a representable congruence
    (the product never has to carry a stride wider than a word). -/
def addW (a b : StridedCong) : StridedCong :=
  let m := min (min a.logStride b.logStride) wordBits
  ⟨(a.base + b.base) % 2 ^ m, m⟩

/-- Least congruence class containing both operands: the finer of the two strides when the two
    bases agree modulo it, and `top` otherwise. -/
def hull (a b : StridedCong) : StridedCong :=
  let m := min a.logStride b.logStride
  if a.base % 2 ^ m == b.base % 2 ^ m then ⟨a.base % 2 ^ m, m⟩ else StridedCong.top

end StridedCong

/-! ## `Initialized`: the initializedness lattice -/

/-- Initializedness of a variable at a program point. -/
inductive Init where
  | init
  | uninit
  | maybe
  deriving Repr, DecidableEq, Inhabited

namespace Init

/-- Concretization over the concrete "holds an initialized value" flag. -/
def mem : Init → Bool → Prop
  | .init, b => b = true
  | .uninit, b => b = false
  | .maybe, _ => True

/-- Semantic order. -/
def le (a b : Init) : Prop := ∀ f, a.mem f → b.mem f

/-- Computable order. -/
def leB : Init → Init → Bool
  | .init, .init => true
  | .uninit, .uninit => true
  | .init, .maybe => true
  | .uninit, .maybe => true
  | .maybe, .maybe => true
  | .init, .uninit => false
  | .uninit, .init => false
  | .maybe, .init => false
  | .maybe, .uninit => false

/-- Join. -/
def join : Init → Init → Init
  | .init, .init => .init
  | .uninit, .uninit => .uninit
  | _, _ => .maybe

end Init

/-! ## `Abst`: the reduced product `Tnum × WInt × StridedCong × Init` -/

/-- Reduced product of the four domains. -/
structure Abst where
  tnum   : Tnum
  wint   : WInt
  stride : StridedCong
  init   : Init
  deriving Repr, DecidableEq, Inhabited

namespace Abst

/-- Concretization of the product: `v` is a 64-bit word and every component must contain the
    concrete value / initializedness flag. -/
def mem (a : Abst) (v : Nat) (f : Bool) : Prop :=
  v < 2 ^ wordBits ∧ a.tnum.mem v ∧ a.wint.mem v ∧ a.stride.mem v ∧ a.init.mem f

/-- Semantic order of the product. -/
def le (a b : Abst) : Prop := ∀ v f, a.mem v f → b.mem v f

/-- Computable order of the product (componentwise). -/
def leB (a b : Abst) : Bool :=
  a.tnum.leB b.tnum && a.wint.leB b.wint && a.stride.leB b.stride && a.init.leB b.init

/-- `Tnum` view of a stride congruence: the low `logStride` bits become known. -/
def tnumOfStride (s : StridedCong) : Tnum :=
  let ls := min s.logStride wordBits
  ⟨s.base % 2 ^ ls, (2 ^ (wordBits - ls) - 1) <<< ls⟩

/-- `StridedCong` view of a `Tnum`: a known low prefix is an alignment. -/
def strideOfTnum (t : Tnum) (ls : Nat) : StridedCong :=
  ⟨t.value % 2 ^ (min ls wordBits), min ls wordBits⟩

/-- The mutual reductions, applied to a fixpoint of `Abst`.  Each component is tightened from a
    different component, so the product is strictly more precise than the four domains apart. -/
def reduce (a : Abst) : Abst :=
  let ls := min a.stride.logStride wordBits
  let t1 := Tnum.meet a.tnum (tnumOfStride a.stride)
  let s1 := if (a.tnum.mask &&& (2 ^ ls - 1)) == 0 then strideOfTnum a.tnum ls else a.stride
  let w1 := if a.tnum.mask == 0 then WInt.ofNat a.tnum.value else a.wint
  { tnum := t1, wint := w1, stride := s1, init := a.init }

end Abst

/-! ## Reduced-product transfers -/

/-- Largest word a `Tnum` can represent: its known-1 bits with every unknown bit set. -/
def tnumMax (t : Tnum) : Nat := t.value ||| t.mask

namespace WInt

/-- Interval covering every concretization of a `Tnum` (`[0, tnumMax + 1)`). -/
def ofTnum (t : Tnum) : WInt := ⟨0, tnumMax t + 1⟩

end WInt

namespace Abst

/-- Top of the product: every 64-bit word, no alignment, maybe-initialized. -/
def top : Abst :=
  { tnum := Tnum.top, wint := WInt.top, stride := StridedCong.top, init := .maybe }

/-- Singleton product for a 64-bit constant. -/
def ofConst (v : Nat) : Abst :=
  { tnum := Tnum.ofNat v, wint := WInt.ofNat v, stride := StridedCong.ofNat v, init := .init }

/-- Bitwise conjunction of two products. -/
def band (a b : Abst) : Abst :=
  { tnum := tnumAnd a.tnum b.tnum
    wint := WInt.ofTnum (tnumAnd a.tnum b.tnum)
    stride := StridedCong.top
    init := Init.join a.init b.init }

/-- Wrapping addition of two products. -/
def add (a b : Abst) : Abst :=
  { tnum := tnumAdd a.tnum b.tnum
    wint := wintAdd a.wint b.wint
    stride := StridedCong.addW a.stride b.stride
    init := Init.join a.init b.init }

/-- Wrapping subtraction of two products (the interval component stays at `top`: the wrapped
    difference of two intervals is only exact when the subtrahend is known not to wrap). -/
def sub (a b : Abst) : Abst :=
  { tnum := tnumSub a.tnum b.tnum
    wint := WInt.top
    stride := StridedCong.top
    init := Init.join a.init b.init }

/-- Join of the computable order (componentwise). -/
def join (a b : Abst) : Abst :=
  { tnum := Tnum.join a.tnum b.tnum
    wint := WInt.join a.wint b.wint
    stride := StridedCong.hull a.stride b.stride
    init := Init.join a.init b.init }

/-- Widening: each component keeps `a` when `b` is already below it (computable order) and
    otherwise jumps to that component's top; initializedness joins (height 2).  Every component
    either stays or becomes top, so `rank` strictly drops on every change (termination). -/
def widen (a b : Abst) : Abst :=
  { tnum := if b.tnum.leB a.tnum then a.tnum else Tnum.top
    wint := if b.wint.leB a.wint then a.wint else WInt.top
    stride := if b.stride.leB a.stride then a.stride else StridedCong.top
    init := Init.join a.init b.init }

/-- Widening rank: number of components not yet at top. -/
def rank (a : Abst) : Nat :=
  (if a.tnum = Tnum.top then 0 else 1) + (if a.wint = WInt.top then 0 else 1) +
    (if a.stride = StridedCong.top then 0 else 1) + (if a.init = .maybe then 0 else 1)

end Abst

/-! ## Abstract environments -/

/-- Abstract environment: one product value per variable. -/
abbrev AEnv := Nat → Abst

/-- Concrete environment: a 64-bit word and an initializedness flag per variable. -/
structure CEnv where
  val : Nat → Nat
  init : Nat → Bool

namespace CEnv

/-- Assign a constant (always initialized, clamped to a 64-bit word). -/
def setVal (σ : CEnv) (x : Nat) (v : Nat) : CEnv :=
  { val := fun y => if y = x then v % 2 ^ wordBits else σ.val y
    init := fun y => if y = x then true else σ.init y }

/-- Assign the result of a binary word operation. -/
def setBin (σ : CEnv) (dst : Nat) (op : Nat → Nat → Nat) (a b : Nat) : CEnv :=
  { val := fun y => if y = dst then op (σ.val a) (σ.val b) else σ.val y
    init := fun y => if y = dst then σ.init a && σ.init b else σ.init y }

/-- Assign the result of a binary word operation with a constant right operand. -/
def setBinConst (σ : CEnv) (dst : Nat) (op : Nat → Nat → Nat) (a k : Nat) : CEnv :=
  { val := fun y => if y = dst then op (σ.val a) (k % 2 ^ wordBits) else σ.val y
    init := fun y => if y = dst then σ.init a else σ.init y }

end CEnv

namespace AEnv

/-- Concretization: every variable's product value contains the concrete word and flag. -/
def mem (ρ : AEnv) (σ : CEnv) : Prop := ∀ x, (ρ x).mem (σ.val x) (σ.init x)

/-- Concretization restricted to the first `n` variables (what the checker actually verifies). -/
def memN (n : Nat) (ρ : AEnv) (σ : CEnv) : Prop :=
  ∀ x, x < n → (ρ x).mem (σ.val x) (σ.init x)

/-- Semantic order. -/
def le (ρ σ : AEnv) : Prop := ∀ x, (ρ x).le (σ x)

/-- Computable order over the first `n` variables. -/
def leB (n : Nat) (ρ σ : AEnv) : Bool := (List.range n).all fun x => (ρ x).leB (σ x)

/-- Point update. -/
def set (ρ : AEnv) (x : Nat) (a : Abst) : AEnv := fun y => if y = x then a else ρ y

/-- Top environment. -/
def top : AEnv := fun _ => Abst.top

/-- `dst := v`. -/
def const (ρ : AEnv) (dst v : Nat) : AEnv := ρ.set dst (Abst.ofConst v)

/-- `dst := a &&& b`. -/
def band (ρ : AEnv) (dst a b : Nat) : AEnv := ρ.set dst (Abst.band (ρ a) (ρ b))

/-- `dst := a + b`. -/
def add (ρ : AEnv) (dst a b : Nat) : AEnv := ρ.set dst (Abst.add (ρ a) (ρ b))

/-- `dst := a - b`. -/
def sub (ρ : AEnv) (dst a b : Nat) : AEnv := ρ.set dst (Abst.sub (ρ a) (ρ b))

/-- `dst := a &&& k` for a constant mask `k` (the `LNIR0` shift mask `b &&& 63`). -/
def bandConst (ρ : AEnv) (dst a k : Nat) : AEnv := ρ.set dst (Abst.band (ρ a) (Abst.ofConst k))

/-- Pointwise join. -/
def join (ρ σ : AEnv) : AEnv := fun x => Abst.join (ρ x) (σ x)

/-- Pointwise widening. -/
def widen (ρ σ : AEnv) : AEnv := fun x => Abst.widen (ρ x) (σ x)

end AEnv

/-! ## Abstract guards -/

/-- The `LNIR0.guard` obligations this checker discharges: constants, and upper bounds on a
    variable (shift masks `b &&& 63` and slice bounds). -/
inductive AGuard where
  | always
  | ltConst (x k : Nat)
  deriving Repr, DecidableEq, Inhabited

namespace AGuard

/-- Concrete meaning of a guard. -/
def holds : AGuard → CEnv → Prop
  | .always, _ => True
  | .ltConst x k, σ => σ.val x < k

/-- Computable check of a guard against an abstract environment. -/
def checkB : AGuard → AEnv → Bool
  | .always, _ => true
  | .ltConst x k, ρ => decide (tnumMax (ρ x).tnum < k)

/-- Variables a guard reads must be inside the checked range. -/
def wf (n : Nat) : AGuard → Bool
  | .always => true
  | .ltConst x _ => decide (x < n)

end AGuard

/-! ## The checked mini-IR: instructions, blocks, control-flow graph -/

/-- The instructions the checker transfers (a `LNIR0` `letOp` / `letLit` subset). -/
inductive Instr where
  | const (dst v : Nat)
  | band (dst a b : Nat)
  | bandConst (dst a k : Nat)
  | add (dst a b : Nat)
  | sub (dst a b : Nat)
  deriving Repr, DecidableEq, Inhabited

namespace Instr

/-- Abstract transfer. -/
def transfer : Instr → AEnv → AEnv
  | .const dst v, ρ => AEnv.const ρ dst v
  | .band dst a b, ρ => AEnv.band ρ dst a b
  | .bandConst dst a k, ρ => AEnv.bandConst ρ dst a k
  | .add dst a b, ρ => AEnv.add ρ dst a b
  | .sub dst a b, ρ => AEnv.sub ρ dst a b

/-- Concrete transfer. -/
def exec : Instr → CEnv → CEnv
  | .const dst v, σ => CEnv.setVal σ dst v
  | .band dst a b, σ => CEnv.setBin σ dst wand a b
  | .bandConst dst a k, σ => CEnv.setBinConst σ dst wand a k
  | .add dst a b, σ => CEnv.setBin σ dst wadd a b
  | .sub dst a b, σ => CEnv.setBin σ dst wsub a b

/-- Every variable an instruction touches is inside the checked range. -/
def wf (n : Nat) : Instr → Bool
  | .const dst _ => decide (dst < n)
  | .band dst a b => decide (dst < n) && decide (a < n) && decide (b < n)
  | .bandConst dst a _ => decide (dst < n) && decide (a < n)
  | .add dst a b => decide (dst < n) && decide (a < n) && decide (b < n)
  | .sub dst a b => decide (dst < n) && decide (a < n) && decide (b < n)

end Instr

/-- A basic block: straight-line instructions followed by the guard to discharge. -/
structure Block where
  instrs : List Instr
  guard? : Option AGuard
  deriving Repr, DecidableEq, Inhabited

namespace Block

/-- Abstract transfer of a whole block. -/
def transfer (b : Block) (ρ : AEnv) : AEnv := b.instrs.foldl (fun ρ i => Instr.transfer i ρ) ρ

/-- Concrete execution of a whole block. -/
def exec (b : Block) (σ : CEnv) : CEnv := b.instrs.foldl (fun σ i => Instr.exec i σ) σ

/-- Well-formedness: every instruction stays inside the checked range. -/
def wf (n : Nat) (b : Block) : Bool := b.instrs.all (Instr.wf n)

/-- Well-formedness of the block's guard. -/
def guardWf (n : Nat) (b : Block) : Bool :=
  match b.guard? with
  | none => true
  | some gd => gd.wf n

end Block

/-- Control-flow graph: blocks and successor lists indexed by vertex id. -/
structure Cfg where
  blocks : Nat → Block
  succ : Nat → List Nat
  entry : Nat
  nv : Nat

/-- Invariant map: one abstract environment per vertex. -/
abbrev Inv := Nat → AEnv

/-- The post-fixpoint condition the checker verifies: the entry invariant covers the initial
    environment, and every vertex's invariant covers the transfer of each of its predecessors. -/
def postFixB (g : Cfg) (n : Nat) (I : Inv) (init : AEnv) : Bool :=
  init.leB n (I g.entry) &&
    (List.range g.nv).all fun w =>
      (g.blocks w).wf n && (g.blocks w).guardWf n &&
        (g.succ w).all fun v => (Block.transfer (g.blocks w) (I w)).leB n (I v)

/-- One Bourdoncle pass over a vertex order: each visited vertex absorbs the transfer of its
    own invariant. -/
def pass (g : Cfg) (order : List Nat) (I : Inv) : Inv :=
  order.foldl (fun I v => fun u =>
    if u = v then AEnv.join (I u) (Block.transfer (g.blocks v) (I v)) else I u) I

/-- Iterate the pass, stopping as soon as the candidate verifies as a post-fixpoint. -/
def iterate (g : Cfg) (n : Nat) (order : List Nat) (init : AEnv) : Nat → Inv → Inv
  | 0, I => I
  | k + 1, I =>
    let I' := pass g order I
    if postFixB g n I' init then I' else iterate g n order init k I'

/-- The checker: iterate to a candidate invariant map, then verify it. -/
def check (g : Cfg) (n : Nat) (order : List Nat) (fuel : Nat) (init : AEnv) : Option Inv :=
  let I := iterate g n order init fuel (fun _ => init)
  if postFixB g n I init then some I else none

/-- The guard of a block is discharged when the invariant of its *post* state proves it. -/
def guardOkB (g : Cfg) (I : Inv) (v : Nat) : Bool :=
  match (g.blocks v).guard? with
  | none => true
  | some gd => gd.checkB (Block.transfer (g.blocks v) (I v))

/-- The CFG is closed: the entry and every successor are vertices (`< nv`).  Without this an
    out-of-range vertex escapes both the post-fixpoint and the guard checks. -/
def closedB (g : Cfg) : Bool :=
  decide (g.entry < g.nv) &&
    (List.range g.nv).all fun w => (g.succ w).all fun v => decide (v < g.nv)

/-- The full PCC verdict: a closed CFG with a verified post-fixpoint that discharges every block
    guard. -/
def checkAll (g : Cfg) (n : Nat) (order : List Nat) (fuel : Nat) (init : AEnv) : Bool :=
  closedB g &&
    match check g n order fuel init with
    | some I => (List.range g.nv).all fun v => guardOkB g I v
    | none => false

/-- Concrete reachability: the entry state, and one block step along a CFG edge. -/
inductive Reach (g : Cfg) (σ0 : CEnv) : Nat → CEnv → Prop where
  | entry : Reach g σ0 g.entry σ0
  | step {w v : Nat} {σ : CEnv} :
      Reach g σ0 w σ → w < g.nv → v ∈ g.succ w → Reach g σ0 v (Block.exec (g.blocks w) σ)

/-! ## Positive witness: the `LNIR0` shift mask `b &&& 63` -/

/-- Two-vertex program: `x := b &&& 63` guarded by `x < 64`, then a sink block. -/
def witnessCfg : Cfg :=
  { nv := 2
    entry := 0
    blocks := fun v =>
      if v = 0 then
        { instrs := [.bandConst 1 0 63], guard? := some (.ltConst 1 64) }
      else
        { instrs := [], guard? := none }
    succ := fun v => if v = 0 then [1] else [] }

end LeanNative.Analysis
