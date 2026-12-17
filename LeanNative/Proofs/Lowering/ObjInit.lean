import LeanNative.Proofs.Lowering.ObjAllocS

/-!
# Track B (object lowering 11/n): constructor initialisation with object and scalar fields

`emitCtorInitSeq` (no reuse slot) emits:
- `alloc_ctor(tag, nObjs, scBytes)`;
- `ctor_set(dst, i, obj_i)` for each object field;
- `ctor_set_uintN(dst, nObjs*8 + cursor, v)` for each scalar field.

This file adds:
- `ShimCSet oracle`, the separate clause for `ctor_set`: write the 8-byte pointer word at `p + 8 + 8i`,
  keep `nextAlloc`, and leave disjoint bytes unchanged.
- `rtOracleB`, which is `rtOracleA` plus a `ctor_set` branch. It satisfies every clause used so far.
- `heapMemS_alloc`: a general (object and scalar field) `heapAlloc` re-establishes `HeapMemS` under
  `φ[h.nextAddr ↦ a]` and keeps `PtrsBelow`.
- `CSetsRun` and `csetsRun_fields`: the object-field loop lays out the field words.
- `allocInit_sim`: alloc, then object sets, then scalar sets, at oracle level.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim

/-- **`ctor_set` clause.** `lean_native_rt_ctor_set p i q` writes `bytes8 q` at `p + 8 + 8i`. -/
def ShimCSet (oracle : Oracle) : Prop :=
  ∀ σ (p q : BitVec 64) (i : Nat), i < 2 ^ 31 →
    ∃ σ', oracle "lean_native_rt_ctor_set" [.ptr p, .bits .i32 (BitVec.ofNat 32 i), .ptr q] σ =
        some { dst := none, mem := σ' } ∧
      σ'.readBytesAt (p.toNat + 8 + 8 * i) 8 = bytes8 q ∧ σ'.nextAlloc = σ.nextAlloc ∧
      ∀ x n, rangesDisjoint (p.toNat + 8 + 8 * i) 8 x n = true → σ'.readBytesAt x n = σ.readBytesAt x n

/-- `rtOracleA` plus the `ctor_set` branch. -/
def rtOracleB : Oracle := fun f args σ =>
  if f = "lean_native_rt_ctor_set" then
    match args with
    | [.ptr p, .bits .i32 i, .ptr q] =>
      some { dst := none, mem := σ.writeBytesAt (p.toNat + 8 + 8 * i.toNat) (bytes8 q) }
    | _ => none
  else rtOracleA f args σ

theorem rtOracleB_shimCSet : ShimCSet rtOracleB := by
  intro σ p q i hi
  have hot : @BitVec.toNat IntWidth.i32.bits (BitVec.ofNat 32 i) = i := by
    show (BitVec.ofNat 32 i).toNat = i
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  refine ⟨σ.writeBytesAt (p.toNat + 8 + 8 * i) (bytes8 q), by simp only [rtOracleB, ite_true]; rw [hot], ?_,
    writeBytesAt_nextAlloc _ _ _, fun x n hd => ?_⟩
  · rw [← bytes8_length q, ByteMem.readBytesAt_writeBytesAt_same]
  · exact ByteMem.readBytesAt_writeBytesAt_disjoint _ _ _ _ _ (by rw [bytes8_length]; exact hd)

theorem rtOracleB_eq {f : String} (hf : f ≠ "lean_native_rt_ctor_set") (args : List LLVMVal) (σ : ByteMem) :
    rtOracleB f args σ = rtOracleA f args σ := by
  simp only [rtOracleB, hf, ite_false]

theorem rtOracleB_shimOwn : ShimOwn rtOracleB := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := rtOracleA_shimOwn
  have e : ∀ f, f ≠ "lean_native_rt_ctor_set" → rtOracleB f = rtOracleA f := fun f hf =>
    funext fun args => funext fun σ => rtOracleB_eq hf args σ
  simp only [ShimOwn, e "lean_native_rt_inc" (by decide), e "lean_native_rt_dec" (by decide),
    e "lean_native_rt_alloc_ctor" (by decide), e "lean_native_rt_box" (by decide),
    e "lean_native_rt_unbox" (by decide)]
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩

theorem rtOracleB_shimAllocS : ShimAllocS rtOracleB := by
  intro φ h σ tag k sz H hroom
  rw [rtOracleB_eq (by decide)]; exact rtOracleA_shimAllocS φ h σ tag k sz H hroom

theorem rtOracleB_shimSSet : ShimSSet rtOracleB := by
  intro σ p off s sym w v hsh hoff
  have e : sym ≠ "lean_native_rt_ctor_set" := by
    cases s <;> simp [ctorSetScalarShim?] at hsh <;> obtain ⟨rfl, rfl⟩ := hsh <;> decide
  rw [rtOracleB_eq e]; exact rtOracleA_shimSSet σ p off s sym w v hsh hoff

theorem rtOracleB_shimSGet : ShimSGet rtOracleB := by
  intro φ h σ a o lv off s r sym w H hv hl hoff hr hoff31 hsh
  have e : sym ≠ "lean_native_rt_ctor_set" := by
    cases s <;> simp [ctorGetScalarShim?] at hsh <;> obtain ⟨rfl, rfl⟩ := hsh <;> decide
  rw [rtOracleB_eq e]; exact rtOracleA_shimSGet φ h σ a o lv off s r sym w H hv hl hoff hr hoff31 hsh

/-- **General allocation re-establishes `HeapMemS` under `φ[h.nextAddr ↦ a]`.** Assumes the fresh region
`[a, a + 8 + 8·|objs| + scBytes scs)` is bounded, below `nextAlloc` and disjoint from live regions,
and holds:
- the header;
- each field word (related to its value under the old `φ`);
- the `ScalarsAt` payload. -/
theorem heapMemS_alloc {φ : AddrMap} {h h' : Heap} {σ : ByteMem} {a tag : Nat} {objs : List Val}
    {scs : List (ScalarTy × BitVec 64)} {v : Val}
    (HS : HeapMemS φ h σ) (hP : PtrsBelow h) (h8 : a % 8 = 0) (hpos : 0 < a)
    (hlt : a + (8 + 8 * objs.length + scBytes scs) < 2 ^ 63)
    (hna : a + (8 + 8 * objs.length + scBytes scs) ≤ σ.nextAlloc)
    (hdisj : ∀ b o, h.lookup? b = some o →
      rangesDisjoint (φ b) (objSizeS o) a (8 + 8 * objs.length + scBytes scs) = true)
    (hlen : objs.length < 2 ^ 8) (htag : tag < 2 ^ 8)
    (hrc : ∃ mid, σ.readBytesAt a 8 = bytes8 (hdrWord 1 objs.length tag mid))
    (hfld : ∀ i w, objs[i]? = some w → ∃ p, ValBits φ w p ∧ σ.readBytesAt (a + 8 + 8 * i) 8 = bytes8 p)
    (hsc : ScalarsAt σ (a + 8 + 8 * objs.length) scs) (hal : heapAlloc h tag objs scs = some (v, h')) :
    v = .ptr h.nextAddr ∧ HeapMemS (extendφ φ h.nextAddr a) h' σ ∧ PtrsBelow h' ∧
      h'.nextAddr = h.nextAddr + 1 ∧ (∀ b, b < h.nextAddr → extendφ φ h.nextAddr a b = φ b) := by
  have hw : objs.all (valWellFormed h) = true := by
    cases hw' : objs.all (valWellFormed h)
    · simp [heapAlloc, hw'] at hal
    · rfl
  simp only [heapAlloc, hw, Bool.not_true, Bool.false_eq_true, ite_false, Option.some.injEq,
    Prod.mk.injEq] at hal
  obtain ⟨rfl, rfl⟩ := hal
  have hob : ∀ c, Val.ptr c ∈ objs → c < h.nextAddr := by
    intro c hc
    have := List.all_eq_true.1 hw _ hc
    simp only [valWellFormed, Heap.isLive, Option.isSome_iff_exists] at this
    obtain ⟨o, ho⟩ := this
    exact (hP c o ho).1
  have hφn : extendφ φ h.nextAddr a h.nextAddr = a := by simp [extendφ]
  have hφo : ∀ b, b ≠ h.nextAddr → extendφ φ h.nextAddr a b = φ b := fun b hb => by simp [extendφ, hb]
  have hL := lookup_alloc h { rc := 1, tag := tag, objs := objs, scalars := scs } (Nat.le_refl 1)
  have hsz : objSizeS { rc := 1, tag := tag, objs := objs, scalars := scs } =
      8 + 8 * objs.length + scBytes scs := by simp [objSizeS, objSize]
  obtain ⟨⟨H1, H2, H3, H4⟩, HS2, HS3⟩ := HS
  have hdisj0 : ∀ b o, h.lookup? b = some o → rangesDisjoint (φ b) (objSize o) a (8 + 8 * objs.length) = true := by
    intro b o hb
    have := hdisj b o hb
    unfold rangesDisjoint objSizeS at this; unfold rangesDisjoint
    simp only [decide_eq_true_eq] at this ⊢; omega
  refine ⟨rfl, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, rfl, fun b hb => hφo b (Nat.ne_of_lt hb)⟩
  · intro b o hb
    rcases (hL b o).1 hb with ⟨rfl, rfl⟩ | ⟨hne, hb⟩
    · rw [hφn]; exact ⟨h8, hpos, by simp only [objSize]; omega, hlen, htag⟩
    · rw [hφo b hne]; exact H1 b o hb
  · intro b c ob oc hb hc hbc
    rcases (hL b ob).1 hb with ⟨rfl, rfl⟩ | ⟨hbn, hb⟩ <;>
      rcases (hL c oc).1 hc with ⟨rfl, rfl⟩ | ⟨hcn, hc⟩
    · exact absurd rfl hbc
    · rw [hφn, hφo c hcn]; exact disj_comm (by simpa [objSize] using hdisj0 c oc hc)
    · rw [hφn, hφo b hbn]; simpa [objSize] using hdisj0 b ob hb
    · rw [hφo b hbn, hφo c hcn]; exact H2 b c ob oc hb hc hbc
  · intro b o hb
    rcases (hL b o).1 hb with ⟨rfl, rfl⟩ | ⟨hne, hb⟩
    · rw [hφn]
      obtain ⟨mid, hr⟩ := hrc
      refine ⟨_, hr, hdrRc_hdrWord, hdrOther_hdrWord, hdrTag_hdrWord, fun i w hw' => ?_⟩
      obtain ⟨p, hp, hr⟩ := hfld i w hw'
      refine ⟨p, valBits_extend (fun c hc => ?_) hp, hr⟩
      subst hc
      exact hob c (List.mem_of_getElem? hw')
    · rw [hφo b hne]
      obtain ⟨w, R1, R2, R3, R4, R6⟩ := H3 b o hb
      refine ⟨w, R1, R2, R3, R4, fun i w hw' => ?_⟩
      obtain ⟨p, hp, hr⟩ := R6 i w hw'
      refine ⟨p, valBits_extend (fun c hc => ?_) hp, hr⟩
      subst hc
      exact (hP b o hb).2 c (List.mem_of_getElem? hw')
  · intro b o hb
    rcases (hL b o).1 hb with ⟨rfl, rfl⟩ | ⟨hne, hb⟩
    · rw [hφn]; simp only [objSize]; omega
    · rw [hφo b hne]; exact H4 b o hb
  · intro b o hb
    rcases (hL b o).1 hb with ⟨rfl, rfl⟩ | ⟨hne, hb⟩
    · rw [hφn, hsz]; exact ⟨by omega, by omega, hsc⟩
    · rw [hφo b hne]; exact HS2 b o hb
  · intro b c ob oc hb hc hbc
    rcases (hL b ob).1 hb with ⟨rfl, rfl⟩ | ⟨hbn, hb⟩ <;>
      rcases (hL c oc).1 hc with ⟨rfl, rfl⟩ | ⟨hcn, hc⟩
    · exact absurd rfl hbc
    · rw [hφn, hφo c hcn, hsz]; exact disj_comm (hdisj c oc hc)
    · rw [hφn, hφo b hbn, hsz]; exact hdisj b ob hb
    · rw [hφo b hbn, hφo c hcn]; exact HS3 b c ob oc hb hc hbc
  · intro b o hb
    rcases (hL b o).1 hb with ⟨rfl, rfl⟩ | ⟨_, hb⟩
    · exact ⟨Nat.lt_succ_self _, fun c hc => Nat.lt_succ_of_lt (hob c hc)⟩
    · obtain ⟨hb1, hb2⟩ := hP b o hb
      exact ⟨Nat.lt_succ_of_lt hb1, fun c hc => Nat.lt_succ_of_lt (hb2 c hc)⟩

/-- The oracle runs of `emitCtorInitSeq`'s object-field loop: `ctor_set(p, i, q_i)` for consecutive `i`. -/
def CSetsRun (oracle : Oracle) (p : BitVec 64) : Nat → List (BitVec 64) → ByteMem → ByteMem → Prop
  | _, [], σ, σ' => σ' = σ
  | i, q :: rest, σ, σ' => ∃ σ1,
      oracle "lean_native_rt_ctor_set" [.ptr p, .bits .i32 (BitVec.ofNat 32 i), .ptr q] σ =
        some { dst := none, mem := σ1 } ∧ CSetsRun oracle p (i + 1) rest σ1 σ'

/-- **Object-field loop lays out the field words.** -/
theorem csetsRun_fields {oracle : Oracle} (hC : ShimCSet oracle) (p : BitVec 64) :
    ∀ (qs : List (BitVec 64)) (i : Nat) (σ σ' : ByteMem), CSetsRun oracle p i qs σ σ' → i + qs.length ≤ 2 ^ 31 →
      (∀ j q, qs[j]? = some q → σ'.readBytesAt (p.toNat + 8 + 8 * (i + j)) 8 = bytes8 q) ∧
      σ'.nextAlloc = σ.nextAlloc ∧
      ∀ x n, rangesDisjoint (p.toNat + 8 + 8 * i) (8 * qs.length) x n = true →
        σ'.readBytesAt x n = σ.readBytesAt x n
  | [], _, σ, σ', hr, _ => by
    simp only [CSetsRun] at hr; subst hr
    exact ⟨fun j q h => by simp at h, rfl, fun _ _ _ => rfl⟩
  | q :: rest, i, σ, σ', ⟨σ1, ho, hr⟩, hb => by
    simp only [List.length_cons] at hb
    obtain ⟨σ2, ho2, hrd, hna, hfr⟩ := hC σ p q i (by omega)
    rw [ho] at ho2; cases ho2
    obtain ⟨hf, hna', hfr'⟩ := csetsRun_fields hC p rest (i + 1) σ1 σ' hr (by omega)
    refine ⟨fun j q' hj => ?_, by rw [hna', hna], fun x n hd => ?_⟩
    · cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
        rw [hfr' _ _ (by unfold rangesDisjoint; simp only [decide_eq_true_eq]; omega)]
        simp only [Nat.add_zero]; exact hrd
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj
        rw [show i + (j + 1) = i + 1 + j by omega]; exact hf j q' hj
    · simp only [List.length_cons] at hd
      rw [hfr' x n (by unfold rangesDisjoint at hd ⊢; simp only [decide_eq_true_eq] at hd ⊢; omega),
        hfr x n (by unfold rangesDisjoint at hd ⊢; simp only [decide_eq_true_eq] at hd ⊢; omega)]

/-- **Constructor initialisation with object and scalar fields (oracle level).** Run `alloc_ctor(t,
|objs|, scBytes scs)`, then the `ctor_set` run over the field words `qs` (with `ValBits φ objs[j] qs[j]`),
then the scalar-set run at byte offset `|objs|*8`. Under `ShimAllocS`, `ShimCSet` and `ShimSSet`, this
implements `heapAlloc h tag objs scs` under an extension `φ'` of `φ`, and re-establishes `HeapMemS` and
`PtrsBelow`. -/
theorem allocInit_sim {oracle : Oracle} (hA : ShimAllocS oracle) (hC : ShimCSet oracle) (hS : ShimSSet oracle)
    {φ : AddrMap} {h h' : Heap} {σ σ1 σ2 σ3 : ByteMem} {tag : Nat} {objs : List Val} {qs : List (BitVec 64)}
    {scs : List (ScalarTy × BitVec 64)} {v : Val} {lv : LLVMVal} (t : BitVec 32)
    (HS : HeapMemS φ h σ) (hP : PtrsBelow h)
    (hlen : objs.length < 2 ^ 8) (htag : tag < 2 ^ 8) (ht : tag = t.toNat)
    (hroom : σ.nextAlloc + 16 + 8 * objs.length + scBytes scs < 2 ^ 63)
    (hsz : objs.length * 8 + scBytes scs < 2 ^ 31)
    (hqs : qs.length = objs.length ∧ ∀ (j : Nat) (w : Val), objs[j]? = some w → ∃ q, qs[j]? = some q ∧ ValBits φ w q)
    (ho : oracle "lean_native_rt_alloc_ctor" [.bits .i32 t, .bits .i32 (BitVec.ofNat 32 objs.length),
      .bits .i32 (BitVec.ofNat 32 (scBytes scs))] σ = some { dst := some lv, mem := σ1 })
    (hrun1 : ∀ p, lv = .ptr p → CSetsRun oracle p 0 qs σ1 σ2)
    (hrun2 : ∀ p, lv = .ptr p → SetsRun oracle p (objs.length * 8) scs σ2 σ3)
    (hal : heapAlloc h tag objs scs = some (v, h')) :
    ∃ φ', HeapMemS φ' h' σ3 ∧ PtrsBelow h' ∧ ValRel φ' v lv ∧ (∀ b, b < h.nextAddr → φ' b = φ b) := by
  have hkt : (BitVec.ofNat 32 objs.length).toNat = objs.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hst : (BitVec.ofNat 32 (scBytes scs)).toNat = scBytes scs := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨σ', a, ho', HS1, h8, hpos, hlt, hna, hdisj, hrc⟩ :=
    hA φ h σ t (BitVec.ofNat 32 objs.length) (BitVec.ofNat 32 (scBytes scs)) HS
      (by rw [← ht]; exact htag) (by rw [hkt, hst]; omega)
  rw [ho] at ho'
  have hmem : σ1 = σ' := by
    have h := congrArg (fun o : Option ExtResult => o.map ExtResult.mem) ho'
    simpa using h
  have hdst : some lv = some (.ptr (BitVec.ofNat 64 a)) := by
    have h := congrArg (fun o : Option ExtResult => o.map ExtResult.dst) ho'
    simpa using h
  have hlv : lv = .ptr (BitVec.ofNat 64 a) := Option.some.inj hdst
  subst hmem hlv
  simp only [hkt, hst] at hlt hna hdisj hrc
  rw [← ht] at hrc
  have hpa : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨hf, hna2, hfr2⟩ := csetsRun_fields hC _ qs 0 σ1 σ2 (hrun1 _ rfl) (by omega)
  obtain ⟨hsc, hna3, hfr3⟩ := setsRun_scalarsAt hS _ scs (objs.length * 8) σ2 σ3 (hrun2 _ rfl) (by omega)
  rw [hpa] at hf hfr2 hsc hfr3
  rw [hqs.1] at hfr2
  have HS2 : HeapMemS φ h σ2 := heapMemS_frame_away HS1 (by omega)
    (fun b o hb => disj_sub (hdisj b o hb) (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega)) hfr2
  have HS3 : HeapMemS φ h σ3 := heapMemS_frame_away HS2 (by omega)
    (fun b o hb => disj_sub (hdisj b o hb) (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega)) hfr3
  have hrd : ∀ x n, x + n ≤ a + 8 → σ3.readBytesAt x n = σ1.readBytesAt x n := fun x n hx => by
    rw [hfr3 x n (by unfold rangesDisjoint; simp only [decide_eq_true_eq]; omega),
      hfr2 x n (by unfold rangesDisjoint; simp only [decide_eq_true_eq]; omega)]
  obtain ⟨rfl, H'', hP', -, hag⟩ := heapMemS_alloc HS3 hP h8 hpos (by omega) (by omega) hdisj
    hlen htag (by rw [hrd _ _ (by omega)]; exact hrc)
    (fun i w hw => by
      obtain ⟨q, hq, hb⟩ := hqs.2 i w hw
      have hi : i < objs.length := (List.getElem?_eq_some_iff.1 hw).1
      refine ⟨q, hb, ?_⟩
      rw [hfr3 _ _ (by unfold rangesDisjoint; simp only [decide_eq_true_eq]; omega)]
      have := hf i q hq
      rwa [Nat.zero_add] at this)
    (by rw [show a + 8 + 8 * objs.length = a + 8 + objs.length * 8 by omega]; exact hsc) hal
  refine ⟨extendφ φ h.nextAddr a, H'', hP', ⟨_, ?_, rfl⟩, hag⟩
  show BitVec.ofNat 64 a = BitVec.ofNat 64 (if h.nextAddr = h.nextAddr then a else φ h.nextAddr)
  simp

end LeanNative.Proofs.Lowering.ObjRel
