import LeanNative.Proofs.Lowering.ObjInit

/-!
# Track B (object lowering 12/n): `HeapMemS` across `inc` / `dec`

`heapMemS_frame` (#198) needs three things beyond the `ShimOwn` frame clauses:
1. surviving cells keep their field count and scalars;
2. bytes outside live regions are unchanged;
3. `nextAlloc` does not decrease.

(1) is a property of the source semantics: `heapRcInc` and `heapRcDec` only rewrite `rc` or erase cells
(`heapRcInc_subS`, `heapRcDec_subS`). (2) is the `ShimOwn` frame clause. (3) is the new clause
`ShimMono`, which `rtOracleA` and `rtOracleB` satisfy (`memDec_nextAlloc`). Together they give
`heapMemS_inc` and `heapMemS_dec`.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.RcSplit

/-- Every live cell of `h'` is live in `h` with the same field count and scalars. -/
def SubS (h' h : Heap) : Prop :=
  ∀ b o', h'.lookup? b = some o' → ∃ o, h.lookup? b = some o ∧ o'.objs.length = o.objs.length ∧ o'.scalars = o.scalars

theorem subS_refl (h : Heap) : SubS h h := fun _ o hb => ⟨o, hb, rfl, rfl⟩

theorem subS_trans {h1 h2 h3 : Heap} (h12 : SubS h1 h2) (h23 : SubS h2 h3) : SubS h1 h3 := by
  intro b o1 hb
  obtain ⟨o2, hb2, e1, e2⟩ := h12 b o1 hb
  obtain ⟨o3, hb3, e3, e4⟩ := h23 b o2 hb2
  exact ⟨o3, hb3, e1.trans e3, e2.trans e4⟩

theorem subS_setRc {h : Heap} {a : Addr} {o : HeapObj} (k : Nat) (hk : 1 ≤ k) (hl : h.lookup? a = some o) :
    SubS (h.writeCell a { o with rc := k }) h := by
  intro b o' hb
  rcases (lookup_writeCell_iff h a b _ o' hk).1 hb with ⟨rfl, rfl⟩ | ⟨_, hb'⟩
  · exact ⟨o, hl, rfl, rfl⟩
  · exact ⟨o', hb', rfl, rfl⟩

theorem subS_erase (h : Heap) (a : Addr) : SubS (h.eraseCell a) h := fun _ o hb =>
  ⟨o, (lookup_erase_some hb).1, rfl, rfl⟩

theorem heapRcInc_subS {h h' : Heap} {v : Val} (hi : heapRcInc h v 1 = some h') : SubS h' h := by
  cases v with
  | ptr a =>
    simp only [heapRcInc, Nat.one_ne_zero, beq_iff_eq, ite_false] at hi
    cases hl : h.lookup? a with
    | none => simp [hl] at hi
    | some o =>
      simp only [hl, Option.some.injEq] at hi; subst hi
      exact subS_setRc _ (by omega) hl
  | _ => simp [heapRcInc] at hi; subst hi; exact subS_refl _

theorem heapRcDec_subS : ∀ f : Nat,
    (∀ h v n r, heapRcDecAux f h v n = some r → SubS r h) ∧
    (∀ vs h r, heapRcDecList f h vs = some r → SubS r h) := by
  have hL : ∀ f, (∀ h v n r, heapRcDecAux f h v n = some r → SubS r h) →
      ∀ vs h r, heapRcDecList f h vs = some r → SubS r h := by
    intro f hA vs
    induction vs with
    | nil => intro h r H; rw [decList_nil] at H; cases H; exact subS_refl _
    | cons v vs ih =>
      intro h r H
      rw [decList_cons] at H
      cases hx : heapRcDecAux f h v 1 with
      | none => simp [hx] at H
      | some h1 =>
        simp only [hx, Option.bind_some] at H
        exact subS_trans (ih h1 r H) (hA h v 1 h1 hx)
  intro f
  induction f with
  | zero =>
    have hA : ∀ h v n r, heapRcDecAux 0 h v n = some r → SubS r h := by
      intro h v n r H
      cases n with
      | zero =>
        simp only [heapRcDecAux] at H
        split at H <;> simp_all [subS_refl]
      | succ n =>
        cases v with
        | ptr a =>
          simp only [heapRcDecAux] at H
          cases hl : h.lookup? a with
          | none => simp [hl] at H
          | some o =>
            simp only [hl, bind, Option.bind] at H
            split at H
            · cases H
            · split at H
              · cases H; exact subS_setRc _ (by omega) hl
              · cases H
        | _ => simp only [heapRcDecAux, Option.some.injEq] at H; subst H; exact subS_refl _
    exact ⟨hA, hL 0 hA⟩
  | succ f ih =>
    have hA : ∀ h v n r, heapRcDecAux (f + 1) h v n = some r → SubS r h := by
      intro h v n r H
      cases n with
      | zero =>
        simp only [heapRcDecAux] at H
        split at H <;> simp_all [subS_refl]
      | succ n =>
        cases v with
        | ptr a =>
          simp only [heapRcDecAux] at H
          cases hl : h.lookup? a with
          | none => simp [hl] at H
          | some o =>
            simp only [hl, bind, Option.bind] at H
            split at H
            · cases H
            · split at H
              · cases H; exact subS_setRc _ (by omega) hl
              · exact subS_trans (ih.2 _ _ _ H) (subS_erase h a)
        | _ => simp only [heapRcDecAux, Option.some.injEq] at H; subst H; exact subS_refl _
    exact ⟨hA, hL (f + 1) hA⟩

theorem memDec_nextAlloc : ∀ f : Nat,
    (∀ σ p σ', memDecAux f σ p = some σ' → σ'.nextAlloc = σ.nextAlloc) ∧
    (∀ ws σ σ', memDecList f σ ws = some σ' → σ'.nextAlloc = σ.nextAlloc) := by
  have hL : ∀ f, (∀ σ p σ', memDecAux f σ p = some σ' → σ'.nextAlloc = σ.nextAlloc) →
      ∀ ws σ σ', memDecList f σ ws = some σ' → σ'.nextAlloc = σ.nextAlloc := by
    intro f hA ws
    induction ws with
    | nil => intro σ σ' H; rw [memDecList] at H; cases H; rfl
    | cons w ws ih =>
      intro σ σ' H
      rw [memDecList] at H
      split at H
      · cases H
      · rename_i σ1 h1; rw [ih σ1 σ' H, hA σ w σ1 h1]
  intro f
  induction f with
  | zero =>
    have hA : ∀ σ p σ', memDecAux 0 σ p = some σ' → σ'.nextAlloc = σ.nextAlloc := by
      intro σ p σ' H
      rw [memDecAux] at H
      split at H
      · cases H; rfl
      · split at H
        · cases H
        · split at H
          · cases H
          · split at H
            · cases H; exact writeBytesAt_nextAlloc _ _ _
            · cases H
    exact ⟨hA, hL 0 hA⟩
  | succ f ih =>
    have hA : ∀ σ p σ', memDecAux (f + 1) σ p = some σ' → σ'.nextAlloc = σ.nextAlloc := by
      intro σ p σ' H
      rw [memDecAux] at H
      split at H
      · cases H; rfl
      · split at H
        · cases H
        · split at H
          · cases H
          · split at H
            · cases H; exact writeBytesAt_nextAlloc _ _ _
            · split at H
              · cases H
              · split at H
                · cases H
                · rename_i heq _ _ _
                  cases Nat.succ.inj heq
                  exact ih.2 _ _ _ H
    exact ⟨hA, hL (f + 1) hA⟩

/-- **`nextAlloc` monotonicity clause.** `inc` and `dec` never lower the allocation frontier. -/
def ShimMono (oracle : Oracle) : Prop :=
  (∀ σ lv r, oracle "lean_native_rt_inc" [lv] σ = some r → σ.nextAlloc ≤ r.mem.nextAlloc) ∧
  (∀ σ lv r, oracle "lean_native_rt_dec" [lv] σ = some r → σ.nextAlloc ≤ r.mem.nextAlloc)

theorem rtOracle_shimMono : ShimMono rtOracle := by
  refine ⟨fun σ lv r H => ?_, fun σ lv r H => ?_⟩
  · cases lv with
    | ptr p =>
      by_cases hp : p.toNat % 2 = 1
      · simp [rtOracle, hp] at H; subst H; exact Nat.le_refl _
      · cases hd : decode8 (σ.readBytesAt p.toNat 8) with
        | none => simp [rtOracle, hp, hd] at H
        | some w => simp [rtOracle, hp, hd] at H; subst H; simp [writeBytesAt_nextAlloc]
    | _ => simp [rtOracle] at H
  · cases lv with
    | ptr p =>
      rw [rtOracle_dec_eq] at H
      cases hm : memDecAux decFuel σ p with
      | none => simp [hm] at H
      | some σ' =>
        simp only [hm, Option.map_some, Option.some.injEq] at H; subst H
        exact Nat.le_of_eq ((memDec_nextAlloc decFuel).1 σ p σ' hm).symm
    | _ => simp [rtOracle] at H

theorem rtOracleA_shimMono : ShimMono rtOracleA :=
  ⟨fun σ lv r H => rtOracle_shimMono.1 σ lv r H, fun σ lv r H => rtOracle_shimMono.2 σ lv r H⟩

theorem rtOracleB_shimMono : ShimMono rtOracleB :=
  ⟨fun σ lv r H => rtOracle_shimMono.1 σ lv r H, fun σ lv r H => rtOracle_shimMono.2 σ lv r H⟩

/-- **`inc` keeps `HeapMemS`.** -/
theorem heapMemS_inc {oracle : Oracle} (hO : ShimOwn oracle) (hM : ShimMono oracle) {φ : AddrMap}
    {h h' : Heap} {σ : ByteMem} {v : Val} {lv : LLVMVal} (HS : HeapMemS φ h σ) (hv : ValRel φ v lv)
    (hi : heapRcInc h v 1 = some h') :
    ∃ σ', oracle "lean_native_rt_inc" [lv] σ = some { dst := none, mem := σ' } ∧ HeapMemS φ h' σ' := by
  obtain ⟨σ', ho, H'⟩ := hO.1 φ h σ v lv h' HS.1 hv hi
  refine ⟨σ', ho, heapMemS_frame HS H' (heapRcInc_subS hi) (fun x n hx => ?_) (hM.1 σ lv _ ho)⟩
  exact hO.2.2.2.2.2.1 φ h σ v lv h' _ HS.1 hv hi ho x n hx

/-- **`dec` keeps `HeapMemS`.** -/
theorem heapMemS_dec {oracle : Oracle} (hO : ShimOwn oracle) (hM : ShimMono oracle) {φ : AddrMap}
    {h h' : Heap} {σ : ByteMem} {v : Val} {lv : LLVMVal} (HS : HeapMemS φ h σ) (hb : RcBound h)
    (hlen : h.cells.length ≤ decFuel) (hv : ValRel φ v lv) (hd : heapRcDec h v 1 = some h') :
    ∃ σ', oracle "lean_native_rt_dec" [lv] σ = some { dst := none, mem := σ' } ∧ HeapMemS φ h' σ' := by
  obtain ⟨σ', ho, H'⟩ := hO.2.1 φ h σ v lv h' HS.1 hb hlen hv hd
  refine ⟨σ', ho, heapMemS_frame HS H' ((heapRcDec_subS _).1 h v 1 h' hd) (fun x n hx => ?_) (hM.2 σ lv _ ho)⟩
  exact hO.2.2.2.2.2.2.1 φ h σ v lv h' _ HS.1 hb hlen hv hd ho x n hx

/-! ## 32-bit box shims

For `s = .i32`, `box` / `unbox` lower to `lean_native_rt_box_uint32` / `lean_native_rt_unbox_uint32`
(no `zext` / `trunc`). -/

/-- **32-bit box clause.** `box_uint32 n` is `imm n`, and `unbox_uint32 (imm n)` returns the low 32 bits of
`n` (which is what the source `unbox .i32` clamps to, `unbox32_bridge`). Memory is unchanged. -/
def ShimBox32 (oracle : Oracle) : Prop :=
  (∀ φ σ (n : BitVec 32), ∃ lv, oracle "lean_native_rt_box_uint32" [.bits .i32 n] σ = some { dst := some lv, mem := σ } ∧
      ValRel φ (.imm n.toNat) lv) ∧
  (∀ φ σ n lv, ValRel φ (.imm n) lv →
      oracle "lean_native_rt_unbox_uint32" [lv] σ = some { dst := some (.bits .i32 (BitVec.ofNat 32 n)), mem := σ })

/-- `rtOracleB` plus the 32-bit box shims. -/
def rtOracleC : Oracle := fun f args σ =>
  if f = "lean_native_rt_box_uint32" then
    match args with
    | [.bits .i32 n] => some { dst := some (.ptr (BitVec.ofNat 64 (2 * n.toNat + 1))), mem := σ }
    | _ => none
  else if f = "lean_native_rt_unbox_uint32" then
    match args with
    | [.ptr p] => some { dst := some (.bits .i32 (BitVec.ofNat 32 (p.toNat / 2))), mem := σ }
    | _ => none
  else rtOracleB f args σ

theorem rtOracleC_shimBox32 : ShimBox32 rtOracleC := by
  refine ⟨fun φ σ n => ⟨_, by simp [rtOracleC]; rfl, _, ⟨rfl, ?_⟩, rfl⟩, fun φ σ n lv hv => ?_⟩
  · have := n.isLt; omega
  · obtain ⟨p, ⟨rfl, hb⟩, rfl⟩ := hv
    have : (BitVec.ofNat 64 (2 * n + 1)).toNat = 2 * n + 1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hb
    simp only [rtOracleC, this]
    simp
    rw [show (2 * n + 1) / 2 = n by omega]

theorem rtOracleC_eq {f : String} (h1 : f ≠ "lean_native_rt_box_uint32") (h2 : f ≠ "lean_native_rt_unbox_uint32")
    (args : List LLVMVal) (σ : ByteMem) : rtOracleC f args σ = rtOracleB f args σ := by
  simp only [rtOracleC, h1, h2, ite_false]

theorem rtOracleC_fun {f : String} (h1 : f ≠ "lean_native_rt_box_uint32") (h2 : f ≠ "lean_native_rt_unbox_uint32") :
    rtOracleC f = rtOracleB f := funext fun args => funext fun σ => rtOracleC_eq h1 h2 args σ

/-- One oracle satisfies every Track B clause. -/
theorem rtOracleC_all : ShimOwn rtOracleC ∧ ShimMono rtOracleC ∧ ShimAllocS rtOracleC ∧ ShimCSet rtOracleC ∧
    ShimSGet rtOracleC ∧ ShimSSet rtOracleC ∧ ShimBox32 rtOracleC := by
  have e1 := rtOracleC_fun (f := "lean_native_rt_inc") (by decide) (by decide)
  have e2 := rtOracleC_fun (f := "lean_native_rt_dec") (by decide) (by decide)
  have e3 := rtOracleC_fun (f := "lean_native_rt_alloc_ctor") (by decide) (by decide)
  have e4 := rtOracleC_fun (f := "lean_native_rt_box") (by decide) (by decide)
  have e5 := rtOracleC_fun (f := "lean_native_rt_unbox") (by decide) (by decide)
  have e6 := rtOracleC_fun (f := "lean_native_rt_ctor_set") (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rtOracleC_shimBox32⟩
  · simp only [ShimOwn, e1, e2, e3, e4, e5]; exact rtOracleB_shimOwn
  · simp only [ShimMono, e1, e2]; exact rtOracleB_shimMono
  · simp only [ShimAllocS, e3]; exact rtOracleB_shimAllocS
  · simp only [ShimCSet, e6]; exact rtOracleB_shimCSet
  · intro φ h σ a o lv off s r sym w H hv hl hoff hr hoff31 hsh
    have e : rtOracleC sym = rtOracleB sym := by
      apply rtOracleC_fun <;>
        cases s <;> simp [ctorGetScalarShim?] at hsh <;> obtain ⟨rfl, rfl⟩ := hsh <;> decide
    rw [e]; exact rtOracleB_shimSGet φ h σ a o lv off s r sym w H hv hl hoff hr hoff31 hsh
  · intro σ p off s sym w v hsh hoff
    have e : rtOracleC sym = rtOracleB sym := by
      apply rtOracleC_fun <;>
        cases s <;> simp [ctorSetScalarShim?] at hsh <;> obtain ⟨rfl, rfl⟩ := hsh <;> decide
    rw [e]; exact rtOracleB_shimSSet σ p off s sym w v hsh hoff

/-- The source `box .i32` value of `ValLL (.scalar .i32) (.word .i32 a)`'s LLVM word: the `imm` payloads agree. -/
theorem box32_bridge (a : BitVec 64) : (BitVec.ofNat 32 a.toNat).toNat = (ScalarTy.i32.clamp a).toNat := by
  have h := Nat.and_two_pow_sub_one_eq_mod a.toNat 32
  simp only [Nat.reducePow, Nat.reduceSub] at h
  simp [ScalarTy.clamp, ScalarTy.mask64, BitVec.toNat_and, h]

/-- The `unbox_uint32` result is `ValLL`-related to the source `unbox .i32` value. -/
theorem unbox32_bridge (n : Nat) :
    BitVec.ofNat 32 n = BitVec.ofNat 32 (ScalarTy.i32.clamp (BitVec.ofNat 64 n)).toNat := by
  have h := Nat.and_two_pow_sub_one_eq_mod (n % 2 ^ 64) 32
  simp only [Nat.reducePow, Nat.reduceSub] at h
  apply BitVec.eq_of_toNat_eq
  simp [ScalarTy.clamp, ScalarTy.mask64, BitVec.toNat_and, h]

end LeanNative.Proofs.Lowering.ObjRel
