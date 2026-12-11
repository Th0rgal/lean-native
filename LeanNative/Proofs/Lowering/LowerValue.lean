import LeanNative.Proofs.Lowering.LowerSim
import LeanNative.Proofs.Passes.ModRefines

/-!
# Track B: value correspondence and why inputs must be normalized

`ValLL ty v lv` relates an `LNIR0` value of type `ty` to an `LLVMAst` value. A word `word s bv`
corresponds to the `iN` bits of `bv` truncated to `N = (intWidthOfScalar s).bits`. `unit`
corresponds to `i8 0`. Objects are outside the scalar fragment.

`LowerSimClaim ext m ll` is the module-level simulation statement *without* a normalization
premise on the arguments. `lower_sim_needs_norm` shows that this claim is false for a
three-line fragment module. `matchCases` compares raw 64-bit payloads (`evalLit l.normalized == v`),
while the lowered `icmp` compares truncated values, so `word .i8 0x100` takes the default arm in
`LNIR0` and the `0` arm in LLVM. Every word that `LNIR0` itself produces is clamped (`evalLit`,
`evalPrimOp`), so the fix is the input premise `ArgsNorm`.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Proofs.Passes.ModRefines

/-- `LNIR0` value of type `ty` ↔ `LLVMAst` value (truncation for words, `i8 0` for `unit`). -/
def ValLL : LNIRType → Val → LLVMVal → Prop
  | .scalar s, .word s' bv, lv => s' = s ∧ lv = .bits (intWidthOfScalar s) (BitVec.ofNat _ bv.toNat)
  | .unit, .unit, lv => lv = .bits .i8 0
  | _, _, _ => False

/-- Pointwise `ValLL` against the parameter types. -/
def ArgsLL : List Param → List Val → List LLVMVal → Prop
  | [], [], [] => True
  | p :: ps, v :: vs, a :: as => ValLL p.ty v a ∧ ArgsLL ps vs as
  | _, _, _ => False

/-- A word is normalized when its payload is already clamped to its scalar width. -/
def ValNorm : Val → Prop
  | .word s bv => s.clamp bv = bv
  | _ => True

/-- Every argument is normalized. -/
def ArgsNorm (vals : List Val) : Prop := ∀ v ∈ vals, ValNorm v

/-- The module-level simulation claim with no normalization premise (shown false below). -/
def LowerSimClaim (ext : ExtOracle) (m : Module) (ll : LLVMModule) : Prop :=
  ∀ d fn vals args env h Q, m.decls.find? (·.name == d.name) = some d →
    ll.fns.find? (·.name == d.name) = some fn → ArgsLL d.params vals args →
    bindParamList d.params vals [] = some env → OmniEval (progOf ext m) env [] h d.body Q →
    ∃ fuel lv v h', execFn ll fn args fuel = .returned (some lv) ∧ Q v h' ∧ ValLL d.retTy v lv

/-! ## Width algebra: every unsigned / ring / bitwise `evalPrimOp` result commutes with truncation -/

/-- LLVM bit width of scalar `s`. -/
abbrev W (s : ScalarTy) : Nat := (intWidthOfScalar s).bits

/-- Truncation of a 64-bit `LNIR0` payload to the LLVM width of `s`. -/
def tr (s : ScalarTy) (bv : BitVec 64) : BitVec (W s) := bv.setWidth (W s)

theorem W_le (s : ScalarTy) : W s ≤ 64 := by cases s <;> decide
theorem W_pos (s : ScalarTy) : 0 < W s := by cases s <;> decide

theorem mask64_toNat (s : ScalarTy) : s.mask64.toNat = 2 ^ W s - 1 := by cases s <;> rfl

theorem clamp_toNat (s : ScalarTy) (a : BitVec 64) : (s.clamp a).toNat = a.toNat % 2 ^ W s := by
  simp [ScalarTy.clamp, BitVec.toNat_and, mask64_toNat, Nat.and_two_pow_sub_one_eq_mod]

theorem tr_toNat (s : ScalarTy) (a : BitVec 64) : (tr s a).toNat = a.toNat % 2 ^ W s :=
  BitVec.toNat_setWidth _ _

theorem pow_W_dvd (s : ScalarTy) : 2 ^ W s ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (W_le s)

theorem tr_ofNat_toNat (s : ScalarTy) (a : BitVec 64) : BitVec.ofNat (W s) a.toNat = tr s a :=
  BitVec.ofNat_toNat _ _

theorem tr_clamp (s : ScalarTy) (a : BitVec 64) : tr s (s.clamp a) = tr s a := by
  apply BitVec.eq_of_toNat_eq; simp [tr_toNat, clamp_toNat]

theorem clamp_eq_iff (s : ScalarTy) (a b : BitVec 64) : s.clamp a = s.clamp b ↔ tr s a = tr s b := by
  constructor
  · intro h; rw [← tr_clamp s a, h, tr_clamp]
  · intro h; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h; simp only [tr_toNat] at this; simp [clamp_toNat, this]

theorem clamp_beq (s : ScalarTy) (a b : BitVec 64) : (s.clamp a == s.clamp b) = (tr s a == tr s b) := by
  cases h1 : (s.clamp a == s.clamp b) <;> cases h2 : (tr s a == tr s b) <;>
    simp_all [clamp_eq_iff]

theorem clamp_ult (s : ScalarTy) (a b : BitVec 64) :
    (s.clamp a).ult (s.clamp b) = (tr s a).ult (tr s b) := by
  simp [BitVec.ult, clamp_toNat, tr_toNat]

theorem clamp_ule (s : ScalarTy) (a b : BitVec 64) :
    (s.clamp a).ule (s.clamp b) = (tr s a).ule (tr s b) := by
  simp [BitVec.ule, clamp_toNat, tr_toNat]

theorem clamp_ne_zero (s : ScalarTy) (a : BitVec 64) : (s.clamp a != 0#64) = (tr s a != 0#(W s)) := by
  have := clamp_beq s a 0#64
  rw [show s.clamp 0#64 = 0#64 by apply BitVec.eq_of_toNat_eq; simp [clamp_toNat]] at this
  rw [show tr s 0#64 = 0#(W s) by apply BitVec.eq_of_toNat_eq; simp [tr_toNat]] at this
  simp [bne, this]

theorem tr_add (s : ScalarTy) (a b : BitVec 64) : tr s (s.clamp (a + b)) = tr s a + tr s b := by
  rw [tr_clamp]; exact BitVec.setWidth_add a b (W_le s)

theorem tr_mul (s : ScalarTy) (a b : BitVec 64) : tr s (s.clamp (a * b)) = tr s a * tr s b := by
  rw [tr_clamp]; exact BitVec.setWidth_mul a b (W_le s)

theorem tr_and (s : ScalarTy) (a b : BitVec 64) : tr s (s.clamp (a &&& b)) = tr s a &&& tr s b := by
  rw [tr_clamp]; exact BitVec.setWidth_and

theorem tr_or (s : ScalarTy) (a b : BitVec 64) : tr s (s.clamp (a ||| b)) = tr s a ||| tr s b := by
  rw [tr_clamp]; exact BitVec.setWidth_or

theorem tr_xor (s : ScalarTy) (a b : BitVec 64) : tr s (s.clamp (a ^^^ b)) = tr s a ^^^ tr s b := by
  rw [tr_clamp]; exact BitVec.setWidth_xor

theorem tr_not (s : ScalarTy) (a : BitVec 64) : tr s (s.clamp (~~~a)) = ~~~tr s a := by
  rw [tr_clamp]; exact BitVec.setWidth_not (W_le s)

theorem tr_sub (s : ScalarTy) (a b : BitVec 64) : tr s (s.clamp (a - b)) = tr s a - tr s b := by
  rw [tr_clamp]
  have := BitVec.setWidth_add (a - b) b (W_le s)
  rw [BitVec.sub_add_cancel] at this
  exact (BitVec.eq_sub_iff_add_eq.mpr this.symm)

theorem tr_neg (s : ScalarTy) (a : BitVec 64) : tr s (s.clamp (-a)) = -tr s a := by
  have := tr_sub s 0#64 a
  simp only [BitVec.zero_sub] at this
  rw [this]; apply BitVec.eq_of_toNat_eq; simp [tr_toNat]

theorem tr_udiv (s : ScalarTy) (a b : BitVec 64) :
    tr s (s.clamp (s.clamp a / s.clamp b)) = tr s a / tr s b := by
  rw [tr_clamp]; apply BitVec.eq_of_toNat_eq
  have hb : b.toNat % 2 ^ W s < 2 ^ W s := Nat.mod_lt _ (Nat.two_pow_pos _)
  simp only [tr_toNat, BitVec.toNat_udiv, clamp_toNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (Nat.two_pow_pos _)))

theorem tr_umod (s : ScalarTy) (a b : BitVec 64) :
    tr s (s.clamp (s.clamp a % s.clamp b)) = tr s a % tr s b := by
  rw [tr_clamp]; apply BitVec.eq_of_toNat_eq
  simp only [tr_toNat, BitVec.toNat_umod, clamp_toNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (Nat.two_pow_pos _)))

/-- Holds for every pair of widths (`evalPrimOp` additionally requires `s1.bits ≤ s2.bits`). -/
theorem tr_zext (s1 s2 : ScalarTy) (a : BitVec 64) :
    tr s2 (s2.clamp (s1.clamp a)) = (tr s1 a).setWidth (W s2) := by
  rw [tr_clamp]; apply BitVec.eq_of_toNat_eq
  simp only [tr_toNat, BitVec.toNat_setWidth, clamp_toNat]

theorem tr_trunc (s1 s2 : ScalarTy) (h : W s2 ≤ W s1) (a : BitVec 64) :
    tr s2 (s2.clamp a) = (tr s1 a).setWidth (W s2) := by
  rw [tr_clamp]; exact (BitVec.setWidth_setWidth_of_le a h).symm


theorem valLL_word {s bv lv} : ValLL (.scalar s) (.word s bv) lv ↔ lv = .bits (intWidthOfScalar s) (tr s bv) := by
  simp [ValLL]; rfl

/-! ## The smallest counterexample -/

/-- `f (x : i8) := cases x [0 ↦ ret 1] (default ↦ ret 2)`. -/
def normCexDecl : Decl where
  name := "f"
  params := [{ id := 0, name := "x", ty := .scalar .i8 }]
  retTy := .scalar .i8
  body := .cases 0 [.litAlt (.word .i8 0) (.letLit 1 (.scalar .i8) (.word .i8 1) (.ret 1))]
    (some (.letLit 2 (.scalar .i8) (.word .i8 2) (.ret 2)))

def normCexModule : Module := { moduleName := "norm_cex", decls := [normCexDecl] }

def normCexLL : LLVMModule := (lowerModuleChecked normCexModule).getD default

set_option maxRecDepth 32768 in
theorem normCex_lowers : lowerModuleChecked normCexModule = some normCexLL := by rfl

theorem normCex_frag : lfCode normCexDecl.body = true := by decide

def normCexFn : LLVMFn := normCexLL.fns.headD default

set_option maxRecDepth 32768 in
theorem normCex_fn : normCexLL.fns.find? (·.name == normCexDecl.name) = some normCexFn := by rfl

set_option maxRecDepth 32768 in
/-- LLVM sees `x = i8 0` and returns `1`, at every fuel that returns at all. -/
theorem normCex_exec (fuel : Nat) :
    execFn normCexLL normCexFn [.bits .i8 0] (fuel + 2) = .returned (some (.bits .i8 1)) := by rfl

set_option maxRecDepth 32768 in
theorem normCex_exec_small (fuel : Nat) (h : fuel < 2) :
    execFn normCexLL normCexFn [.bits .i8 0] fuel = .outOfFuel := by
  match fuel, h with
  | 0, _ => rfl
  | 1, _ => rfl

/-- **The unnormalized simulation claim is false.** `word .i8 0x100` ↔ `i8 0` under `ValLL`, but
    `LNIR0` takes the default arm (returns `2`) and LLVM takes the `0` arm (returns `1`). -/
theorem lower_sim_needs_norm (ext : ExtOracle) : ¬ LowerSimClaim ext normCexModule normCexLL := by
  intro hc
  have hE : OmniEval (progOf ext normCexModule) (VarEnv.bind [] 0 (.word .i8 0x100#64)) [] {}
      normCexDecl.body (fun v _ => v = .word .i8 2#64) := by
    refine OmniEval.cases (scrutVal := .word .i8 0x100#64) rfl (by rfl) ?_
    refine OmniEval.letLit ?_
    exact OmniEval.ret (v := .word .i8 2#64) rfl rfl rfl
  obtain ⟨fuel, lv, v, h', hx, hq, hv⟩ :=
    hc normCexDecl normCexFn [.word .i8 0x100#64] [.bits .i8 0] _ {} _ rfl normCex_fn
      ⟨⟨rfl, rfl⟩, trivial⟩ rfl hE
  subst hq
  obtain ⟨-, rfl⟩ := hv
  by_cases hf : fuel < 2
  · rw [normCex_exec_small fuel hf] at hx; cases hx
  · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 2 := ⟨fuel - 2, by omega⟩
    rw [normCex_exec k] at hx
    have := congrArg (fun o => match o with
      | ExecOutcome.returned (some (.bits _ b)) => b.toNat | _ => 0) hx
    simp [intWidthOfScalar, Backend.TargetIR.IntWidth.bits] at this

end LeanNative.Proofs.Lowering.LowerSim
