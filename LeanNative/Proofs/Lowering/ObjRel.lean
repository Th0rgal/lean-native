import LeanNative.Proofs.Lowering.RcDecSplit
import LeanNative.Backend.LLVMAst.Eval

/-!
# Track B (object lowering 3/n): object value relation, heap ↔ `ByteMem`, and `ShimOwn`

Spec Brief #149, Change 2: Track B takes a hypothesis `ShimOwn oracle` on the external-call oracle,
and never adds it to `TRUSTED.md`. Every object access in `LLVMLower` output goes through a
`lean_native_rt_*` call (`inc`, `dec`, `alloc_ctor`, `ctor_get/set`, `obj_tag`, `box`, `unbox`, …), so
the memory layout below only has to agree with the oracle. Checking it against `runtime/*.c` is out
of scope, as the brief says.

* `ValBits φ v p`: an `OmniEval` object value `v` is the 64-bit word `p`. A cell `a` is the 8-aligned
  address `φ a`, and `imm n` / `unit` are the odd words `2n+1` / `1` (`lean_box`).
* `HeapMem φ h σ`: live cells have pairwise disjoint regions `[φ a, φ a + 8 + 8·|objs|)`, holding the
  8-byte `<lean/lean.h>` `lean_object` header (`m_rc : i32` @+0, `m_cs_sz : u16` @+4, `m_other : u8` =
  `|objs|` @+6, `m_tag : u8` @+7) and the field words at `+8 + 8·i`.
* `ShimOwn oracle`: clauses for `inc`, `dec`, `alloc_ctor`, `box` and `unbox`.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Proofs.Lowering.RcSplit

/-- Little-endian bytes of a 64-bit word. -/
def bytes8 (v : BitVec 64) : List MemByte :=
  [.init (v.extractLsb' 0 8), .init (v.extractLsb' 8 8), .init (v.extractLsb' 16 8),
   .init (v.extractLsb' 24 8), .init (v.extractLsb' 32 8), .init (v.extractLsb' 40 8),
   .init (v.extractLsb' 48 8), .init (v.extractLsb' 56 8)]

/-- Decode 8 initialized little-endian bytes. -/
def decode8 : List MemByte → Option (BitVec 64)
  | [.init b0, .init b1, .init b2, .init b3, .init b4, .init b5, .init b6, .init b7] =>
    some (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)
  | _ => none

theorem decode8_bytes8 (v : BitVec 64) : decode8 (bytes8 v) = some v := by
  simp only [bytes8, decode8, Option.some.injEq]
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  rw [← BitVec.getLsbD_eq_getElem]
  repeat (split; (congr 1; omega))
  congr 1; omega

theorem bytes8_length (v : BitVec 64) : (bytes8 v).length = 8 := rfl

/-- Address map from `OmniEval` cells to byte addresses. -/
abbrev AddrMap := Addr → Nat

/-- The 64-bit word representing an object value (`word` scalars are not object values). -/
def ValBits (φ : AddrMap) : Val → BitVec 64 → Prop
  | .ptr a, p => p = BitVec.ofNat 64 (φ a)
  | .imm n, p => p = BitVec.ofNat 64 (2 * n + 1) ∧ 2 * n + 1 < 2 ^ 64
  | .unit, p => p = 1#64
  | .word _ _, _ => False

/-- Object value relation: `v` is the LLVM pointer value `.ptr p`. -/
def ValRel (φ : AddrMap) (v : Val) (lv : LLVMVal) : Prop :=
  ∃ p, ValBits φ v p ∧ lv = .ptr p

/-- Byte footprint of a live cell: the 8-byte `lean_object` header plus one 8-byte word per object
field (`m_objs`). -/
def objSize (o : HeapObj) : Nat := 8 + 8 * o.objs.length

/-- Packed header after updating the three ST fields. `mid` comes from the block. -/
def hdrWord (rc n tag mid : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (rc % 2 ^ 32 + mid % 2 ^ 16 * 2 ^ 32 + n % 256 * 2 ^ 48 + tag % 256 * 2 ^ 56)

/-- `m_rc` (the low 32 bits of the header word). -/
def hdrRc (w : BitVec 64) : Nat := w.toNat % 2 ^ 32

/-- `m_other` (= `num_objs`, byte 2 of the high word). -/
def hdrOther (w : BitVec 64) : Nat := w.toNat / 2 ^ 48 % 2 ^ 8

/-- `m_tag` (byte 3 of the high word). -/
def hdrTag (w : BitVec 64) : Nat := w.toNat / 2 ^ 56 % 2 ^ 8

/-- Unconstrained allocator bytes, preserved by ST header updates. -/
def hdrMid (w : BitVec 64) : Nat := w.toNat / 2 ^ 32 % 2 ^ 16

theorem hdrWord_toNat {rc n tag mid : Nat} :
    (hdrWord rc n tag mid).toNat = rc % 2 ^ 32 + mid % 2 ^ 16 * 2 ^ 32 +
      n % 256 * 2 ^ 48 + tag % 256 * 2 ^ 56 := by
  rw [hdrWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem hdrRc_hdrWord {rc n tag mid : Nat} : hdrRc (hdrWord rc n tag mid) = rc % 2 ^ 32 := by
  rw [hdrRc, hdrWord_toNat]; omega

theorem hdrOther_hdrWord {rc n tag mid : Nat} : hdrOther (hdrWord rc n tag mid) = n % 2 ^ 8 := by
  rw [hdrOther, hdrWord_toNat]; omega

theorem hdrTag_hdrWord {rc n tag mid : Nat} : hdrTag (hdrWord rc n tag mid) = tag % 2 ^ 8 := by
  rw [hdrTag, hdrWord_toNat]; omega

theorem hdrMid_hdrWord {rc n tag mid : Nat} : hdrMid (hdrWord rc n tag mid) = mid % 2 ^ 16 := by
  rw [hdrMid, hdrWord_toNat]; omega

/-- Fresh blocks supply arbitrary concrete bytes. Preserve existing non-poison bytes. -/
def blockMid (σ : ByteMem) (a : Nat) : Nat :=
  let byte := fun i => match σ.readByte (a + i) with | .init b => b.toNat | _ => 0
  byte 4 + byte 5 * 256


/-- Heap ↔ memory correspondence (`<lean/lean.h>` 8-byte header layout). -/
def HeapMem (φ : AddrMap) (h : Heap) (σ : ByteMem) : Prop :=
  (∀ a o, h.lookup? a = some o → φ a % 8 = 0 ∧ 0 < φ a ∧ φ a + objSize o < 2 ^ 63 ∧
      o.objs.length < 2 ^ 8 ∧ o.tag < 2 ^ 8) ∧
  (∀ a b oa ob, h.lookup? a = some oa → h.lookup? b = some ob → a ≠ b →
      rangesDisjoint (φ a) (objSize oa) (φ b) (objSize ob) = true) ∧
  (∀ a o, h.lookup? a = some o →
      ∃ w, σ.readBytesAt (φ a) 8 = bytes8 w ∧ hdrRc w = o.rc % 2 ^ 32 ∧
        hdrOther w = o.objs.length % 2 ^ 8 ∧ hdrTag w = o.tag % 2 ^ 8 ∧
      ∀ i v, o.objs[i]? = some v → ∃ p, ValBits φ v p ∧ σ.readBytesAt (φ a + 8 + 8 * i) 8 = bytes8 p) ∧
  (∀ a o, h.lookup? a = some o → φ a + objSize o ≤ σ.nextAlloc)

theorem heapMem_field {φ : AddrMap} {h : Heap} {σ : ByteMem} {a : Addr} {o : HeapObj}
    (H : HeapMem φ h σ) (hl : h.lookup? a = some o) {i : Nat} {v : Val}
    (hv : o.objs[i]? = some v) :
    ∃ p, ValBits φ v p ∧ σ.readBytesAt (φ a + 8 + 8 * i) 8 = bytes8 p := by
  obtain ⟨_, _, _, _, _, hf⟩ := H.2.2.1 a o hl
  exact hf i v hv

theorem heapMem_hdr {φ : AddrMap} {h : Heap} {σ : ByteMem} {a : Addr} {o : HeapObj}
    (H : HeapMem φ h σ) (hl : h.lookup? a = some o) :
    ∃ w, σ.readBytesAt (φ a) 8 = bytes8 w ∧ hdrRc w = o.rc % 2 ^ 32 ∧
      hdrOther w = o.objs.length % 2 ^ 8 ∧ hdrTag w = o.tag % 2 ^ 8 := by
  obtain ⟨w, hr, hc, ho, ht, _⟩ := H.2.2.1 a o hl
  exact ⟨w, hr, hc, ho, ht⟩

/-- Fuel of the `dec` model, which must be at least the heap fuel `h.cells.length`. -/
def decFuel : Nat := 2 ^ 64

/-- Every live reference count fits the 32-bit `m_rc` field. -/
def RcBound (h : Heap) : Prop := ∀ a o, h.lookup? a = some o → o.rc < 2 ^ 32

/-- `[x, x+n)` is disjoint from every live object region of `h`. -/
def Outside (φ : AddrMap) (h : Heap) (x n : Nat) : Prop :=
  ∀ a o, h.lookup? a = some o → rangesDisjoint (φ a) (objSize o) x n = true

abbrev Oracle := GlobalSym → List LLVMVal → ByteMem → Option ExtResult

/-- **`ShimOwn oracle`**: the external oracle implements the `OmniEval` heap step of each object shim
`LLVMLower` emits, up to `HeapMem` and `ValRel`. It is a hypothesis of Track B theorems, never a
trusted fact. -/
def ShimOwn (oracle : Oracle) : Prop :=
  -- `lean_native_rt_inc x` is `heapRcInc h v 1`
  (∀ φ h σ v lv h', HeapMem φ h σ → ValRel φ v lv → heapRcInc h v 1 = some h' →
      ∃ σ', oracle "lean_native_rt_inc" [lv] σ = some { dst := none, mem := σ' } ∧ HeapMem φ h' σ') ∧
  -- `lean_native_rt_dec x` is `heapRcDec h v 1` (including erase + recursive child decrements)
  -- side conditions: every live `rc` fits 64 bits, and `h.cells.length ≤ decFuel = 2^64`
  (∀ φ h σ v lv h', HeapMem φ h σ → RcBound h → h.cells.length ≤ decFuel → ValRel φ v lv →
      heapRcDec h v 1 = some h' →
      ∃ σ', oracle "lean_native_rt_dec" [lv] σ = some { dst := none, mem := σ' } ∧ HeapMem φ h' σ') ∧
  -- `lean_native_rt_alloc_ctor tag k sz` returns a fresh cell with `rc = 1` and `k` field slots
  (∀ φ h σ tag k sz, HeapMem φ h σ →
      ∃ σ' a, oracle "lean_native_rt_alloc_ctor" [.bits .i32 tag, .bits .i32 k, .bits .i32 sz] σ =
          some { dst := some (.ptr (BitVec.ofNat 64 a)), mem := σ' } ∧
        HeapMem φ h σ' ∧ a % 8 = 0 ∧ 0 < a ∧
        (∀ b o, h.lookup? b = some o → rangesDisjoint (φ b) (objSize o) a (8 + 8 * k.toNat) = true) ∧
        (∃ mid, σ'.readBytesAt a 8 = bytes8 (hdrWord 1 k.toNat tag.toNat mid))) ∧
  -- `lean_native_rt_box n` is `imm n`, memory unchanged
  (∀ φ σ (n : BitVec 64), 2 * n.toNat + 1 < 2 ^ 64 →
      ∃ lv, oracle "lean_native_rt_box" [.bits .i64 n] σ = some { dst := some lv, mem := σ } ∧
        ValRel φ (.imm n.toNat) lv) ∧
  -- `lean_native_rt_unbox` inverts `box`
  (∀ φ σ n lv, ValRel φ (.imm n) lv →
      oracle "lean_native_rt_unbox" [lv] σ = some { dst := some (.bits .i64 (BitVec.ofNat 64 n)), mem := σ }) ∧
  -- memory frame: `inc` / `dec` leave bytes outside live object regions unchanged, `alloc_ctor`
  -- leaves every byte below `nextAlloc` unchanged (box/unbox return `σ` itself, above)
  (∀ φ h σ v lv h' r, HeapMem φ h σ → ValRel φ v lv → heapRcInc h v 1 = some h' →
      oracle "lean_native_rt_inc" [lv] σ = some r →
      ∀ x n, Outside φ h x n → r.mem.readBytesAt x n = σ.readBytesAt x n) ∧
  (∀ φ h σ v lv h' r, HeapMem φ h σ → RcBound h → h.cells.length ≤ decFuel → ValRel φ v lv →
      heapRcDec h v 1 = some h' → oracle "lean_native_rt_dec" [lv] σ = some r →
      ∀ x n, Outside φ h x n → r.mem.readBytesAt x n = σ.readBytesAt x n) ∧
  (∀ φ h σ (tag k sz : BitVec 32) r, HeapMem φ h σ →
      oracle "lean_native_rt_alloc_ctor" [.bits .i32 tag, .bits .i32 k, .bits .i32 sz] σ = some r →
      ∀ x n, x + n ≤ σ.nextAlloc → r.mem.readBytesAt x n = σ.readBytesAt x n)

/-! ## A concrete oracle (non-vacuity witness) -/

/-- Read `k` consecutive little-endian words starting at `base`. -/
def readWords (σ : ByteMem) : Nat → Nat → Option (List (BitVec 64))
  | _, 0 => some []
  | base, k + 1 =>
    match decode8 (σ.readBytesAt base 8), readWords σ (base + 8) k with
    | some w, some ws => some (w :: ws)
    | _, _ => none

mutual
/-- Memory model of one `lean_native_rt_dec`. Odd words are scalars and are left alone. The header
word at `p` carries `m_rc`, `m_other` (the number of field slots) and `m_tag`. If `m_rc > 1`, it is
decremented in place (only `m_rc` changes). If `m_rc = 1`, the field words at `p + 8` are read
*first* and each one is decremented (the cell's own bytes are left, unreachable). It mirrors
`heapRcDecAux` fuel for fuel. -/
def memDecAux (fuel : Nat) (σ : ByteMem) (p : BitVec 64) : Option ByteMem :=
  if p.toNat % 2 = 1 then some σ
  else match decode8 (σ.readBytesAt p.toNat 8) with
    | none => none
    | some r =>
      if hdrRc r = 0 then none
      else if 1 < hdrRc r then
        some (σ.writeBytesAt p.toNat (bytes8 (hdrWord (hdrRc r - 1) (hdrOther r) (hdrTag r) (hdrMid r))))
      else match fuel with
        | 0 => none
        | f + 1 =>
          match readWords σ (p.toNat + 8) (hdrOther r) with
          | none => none
          | some ws => memDecList f σ ws
  termination_by (fuel, 0)

def memDecList (fuel : Nat) (σ : ByteMem) : List (BitVec 64) → Option ByteMem
  | [] => some σ
  | w :: ws =>
    match memDecAux fuel σ w with
    | none => none
    | some σ1 => memDecList fuel σ1 ws
  termination_by ws => (fuel, ws.length + 1)
end

theorem memDecAux_odd (f : Nat) (σ : ByteMem) (p : BitVec 64) (hp : p.toNat % 2 = 1) :
    memDecAux f σ p = some σ := by
  rw [memDecAux.eq_def]; simp [hp]

theorem memDecAux_shared (f : Nat) (σ : ByteMem) (p r : BitVec 64) (hp : p.toNat % 2 = 0)
    (hr : decode8 (σ.readBytesAt p.toNat 8) = some r) (h1 : 1 < hdrRc r) :
    memDecAux f σ p =
      some (σ.writeBytesAt p.toNat (bytes8 (hdrWord (hdrRc r - 1) (hdrOther r) (hdrTag r) (hdrMid r)))) := by
  rw [memDecAux.eq_def]; simp [hp, hr, h1, show hdrRc r ≠ 0 by omega]

theorem memDecAux_free (f : Nat) (σ : ByteMem) (p r : BitVec 64) (ws : List (BitVec 64))
    (hp : p.toNat % 2 = 0) (hr : decode8 (σ.readBytesAt p.toNat 8) = some r) (h1 : hdrRc r = 1)
    (hw : readWords σ (p.toNat + 8) (hdrOther r) = some ws) :
    memDecAux (f + 1) σ p = memDecList f σ ws := by
  rw [memDecAux.eq_def]; simp [hp, hr, h1, hw]

theorem memDecList_nil (f : Nat) (σ : ByteMem) : memDecList f σ [] = some σ := by
  rw [memDecList]

theorem memDecList_cons (f : Nat) (σ : ByteMem) (w : BitVec 64) (ws : List (BitVec 64)) :
    memDecList f σ (w :: ws) = (memDecAux f σ w).bind (fun σ1 => memDecList f σ1 ws) := by
  rw [memDecList]; cases memDecAux f σ w <;> rfl

/-- Bump allocation: the next 8-aligned address strictly above `nextAlloc`. -/
def allocBase (σ : ByteMem) : Nat := (σ.nextAlloc / 8 + 1) * 8

def freshHeader (σ : ByteMem) (k tag : Nat) := hdrWord 1 k tag (blockMid σ (allocBase σ))

/-- Memory after allocating a `k`-field cell: bump `nextAlloc` and write the 8-byte
`lean_object` header (`m_rc = 1`, `m_cs_sz` preserved via `blockMid`, `m_other = k`, `m_tag = tag`). -/
def allocMem (σ : ByteMem) (k tag : Nat) : ByteMem :=
  let a := allocBase σ
  ({ σ with nextAlloc := a + 8 + 8 * k } : ByteMem).writeBytesAt a (bytes8 (freshHeader σ k tag))

/-- Concrete shim model: `box`/`unbox` as `2n+1` tagging, and `inc`/`dec` as an in-place update of
the 8-byte `rc` word (odd words are scalars and left untouched), and `alloc_ctor` as bump allocation.
On `rc = 1`, `dec` reads the field words and decrements each one recursively (`memDecAux`); the
freed cell's bytes are left in place (they are outside every live region afterwards). -/
def rtOracle : Oracle := fun f args σ =>
  if f == "lean_native_rt_box" then
    match args with
    | [.bits .i64 n] => some { dst := some (.ptr (BitVec.ofNat 64 (2 * n.toNat + 1))), mem := σ }
    | _ => none
  else if f == "lean_native_rt_unbox" then
    match args with
    | [.ptr p] => some { dst := some (.bits .i64 (BitVec.ofNat 64 (p.toNat / 2))), mem := σ }
    | _ => none
  else if f == "lean_native_rt_inc" then
    match args with
    | [.ptr p] =>
      if p.toNat % 2 = 1 then some { dst := none, mem := σ }
      else match decode8 (σ.readBytesAt p.toNat 8) with
        | some r => some { dst := none, mem := σ.writeBytesAt p.toNat (bytes8 (hdrWord (hdrRc r + 1) (hdrOther r) (hdrTag r) (hdrMid r))) }
        | none => none
    | _ => none
  else if f == "lean_native_rt_alloc_ctor" then
    match args with
    | [.bits .i32 tag, .bits .i32 k, .bits .i32 _] =>
      some { dst := some (.ptr (BitVec.ofNat 64 (allocBase σ))), mem := allocMem σ k.toNat tag.toNat }
    | _ => none
  else if f == "lean_native_rt_dec" then
    match args with
    | [.ptr p] => (memDecAux decFuel σ p).map fun σ' => { dst := none, mem := σ' }
    | _ => none
  else if f == "lean_native_rt_ctor_get" then
    match args with
    | [.ptr p, .bits .i32 i] =>
      (decode8 (σ.readBytesAt (p.toNat + 8 + 8 * i.toNat) 8)).map fun w => { dst := some (.ptr w), mem := σ }
    | _ => none
  else none

theorem rtOracle_dec_eq (σ : ByteMem) (p : BitVec 64) :
    rtOracle "lean_native_rt_dec" [.ptr p] σ = (memDecAux decFuel σ p).map fun σ' => { dst := none, mem := σ' } := by
  simp [rtOracle]

theorem rtOracle_box (φ : AddrMap) (σ : ByteMem) (n : BitVec 64) (hn : 2 * n.toNat + 1 < 2 ^ 64) :
    ∃ lv, rtOracle "lean_native_rt_box" [.bits .i64 n] σ = some { dst := some lv, mem := σ } ∧
      ValRel φ (.imm n.toNat) lv :=
  ⟨_, rfl, _, ⟨rfl, hn⟩, rfl⟩

theorem rtOracle_unbox (φ : AddrMap) (σ : ByteMem) (n : Nat) (lv : LLVMVal) (h : ValRel φ (.imm n) lv) :
    rtOracle "lean_native_rt_unbox" [lv] σ = some { dst := some (.bits .i64 (BitVec.ofNat 64 n)), mem := σ } := by
  obtain ⟨p, ⟨rfl, hb⟩, rfl⟩ := h
  have : (BitVec.ofNat 64 (2 * n + 1)).toNat = 2 * n + 1 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hb
  simp only [rtOracle, this]
  simp
  rw [show (2 * n + 1) / 2 = n by omega]

theorem disj_sub {a1 s1 b1 t1 a2 s2 b2 t2 : Nat} (h : rangesDisjoint a1 s1 b1 t1 = true)
    (ha : a1 ≤ a2) (ha' : a2 + s2 ≤ a1 + s1) (hb : b1 ≤ b2) (hb' : b2 + t2 ≤ b1 + t1) :
    rangesDisjoint a2 s2 b2 t2 = true := by
  unfold rangesDisjoint at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  omega

theorem lookup_writeCell_iff (h : Heap) (a b : Addr) (o ob : HeapObj) (ho : 1 ≤ o.rc) :
    (h.writeCell a o).lookup? b = some ob ↔ (b = a ∧ ob = o) ∨ (b ≠ a ∧ h.lookup? b = some ob) := by
  by_cases hb : b = a
  · subst hb; rw [lookup_writeCell _ _ _ ho]; simp [eq_comm]
  · rw [lookup_writeCell_ne _ _ _ _ (Ne.symm hb)]; simp [hb]

theorem writeBytesAt_nextAlloc (m : ByteMem) (base : Nat) (bs : List MemByte) :
    (m.writeBytesAt base bs).nextAlloc = m.nextAlloc := by
  induction bs generalizing m base with
  | nil => rfl
  | cons b bs ih => simp only [ByteMem.writeBytesAt]; rw [ih]; rfl

theorem readBytesAt_cells (m m' : ByteMem) (hc : m'.cells = m.cells) (base n : Nat) :
    m'.readBytesAt base n = m.readBytesAt base n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    simp only [ByteMem.readBytesAt, ByteMem.readByte, ByteMem.readAt, hc, ih]

theorem heapMem_setRc {φ : AddrMap} {h : Heap} {σ : ByteMem} {a : Addr} {o : HeapObj} (k mid : Nat)
    (H : HeapMem φ h σ) (hl : h.lookup? a = some o) (hk : 1 ≤ k) :
    HeapMem φ (h.writeCell a { o with rc := k })
      (σ.writeBytesAt (φ a) (bytes8 (hdrWord k o.objs.length o.tag mid))) := by
  obtain ⟨H1, H2, H3, H4⟩ := H
  have hlk := fun b ob => lookup_writeCell_iff h a b { o with rc := k } ob hk
  have hsz : objSize { o with rc := k } = objSize o := rfl
  obtain ⟨h1a, h1b, h1c, h1e⟩ := H1 _ _ hl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b ob hb
    rcases (hlk b ob).1 hb with ⟨rfl, rfl⟩ | ⟨_, hb⟩
    · rw [hsz]; exact ⟨h1a, h1b, h1c, h1e⟩
    · exact H1 _ _ hb
  · intro b c ob oc hb hc hne
    rcases (hlk b ob).1 hb with ⟨hba, hob⟩ | ⟨hba, hb'⟩ <;>
      rcases (hlk c oc).1 hc with ⟨hca, hoc⟩ | ⟨hca, hc'⟩
    · exact absurd (hba.trans hca.symm) hne
    · subst hba hob; rw [hsz]; exact H2 _ _ _ _ hl hc' hne
    · subst hca hoc; rw [hsz]; exact H2 _ _ _ _ hb' hl hne
    · exact H2 _ _ _ _ hb' hc' hne
  · intro b ob hb
    have hlen := bytes8_length (hdrWord k o.objs.length o.tag mid)
    rcases (hlk b ob).1 hb with ⟨rfl, rfl⟩ | ⟨hba, hb⟩
    · obtain ⟨w, R1, Rc, Ro, Rt, R3⟩ := H3 _ _ hl
      refine ⟨hdrWord k o.objs.length o.tag mid, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hlen, ByteMem.readBytesAt_writeBytesAt_same]
      · exact hdrRc_hdrWord
      · exact hdrOther_hdrWord
      · exact hdrTag_hdrWord
      · intro i v hv
        obtain ⟨p, hp, hr⟩ := R3 i v hv
        refine ⟨p, hp, ?_⟩
        rw [ByteMem.readBytesAt_writeBytesAt_disjoint _ _ _ _ _ (by
          rw [hlen]; unfold rangesDisjoint; simp)]
        exact hr
    · obtain ⟨w, R1, Rc, Ro, Rt, R3⟩ := H3 _ _ hb
      have hd := H2 _ _ _ _ hl hb (Ne.symm hba)
      unfold objSize at hd
      refine ⟨w, ?_, Rc, Ro, Rt, ?_⟩
      · rw [ByteMem.readBytesAt_writeBytesAt_disjoint _ _ _ _ _ (by
          rw [hlen]; exact disj_sub hd (Nat.le_refl _) (by omega) (Nat.le_refl _) (by omega))]
        exact R1
      · intro i v hv
        have hi : i < ob.objs.length := (List.getElem?_eq_some_iff.1 hv).1
        obtain ⟨p, hp, hr⟩ := R3 i v hv
        refine ⟨p, hp, ?_⟩
        rw [ByteMem.readBytesAt_writeBytesAt_disjoint _ _ _ _ _ (by
          rw [hlen]; exact disj_sub hd (Nat.le_refl _) (by omega) (by omega) (by omega))]
        exact hr
  · intro b ob hb
    rw [writeBytesAt_nextAlloc]
    rcases (hlk b ob).1 hb with ⟨rfl, rfl⟩ | ⟨_, hb⟩
    · rw [hsz]; exact H4 _ _ hl
    · exact H4 _ _ hb

theorem toNat_ptr {φ : AddrMap} {h : Heap} {σ : ByteMem} {a : Addr} {o : HeapObj}
    (H : HeapMem φ h σ) (hl : h.lookup? a = some o) :
    (BitVec.ofNat 64 (φ a)).toNat = φ a ∧ φ a % 2 = 0 := by
  obtain ⟨h8, -, hlt, -⟩ := H.1 _ _ hl
  refine ⟨?_, by omega⟩
  rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega

theorem toNat_ptr_bounds {φ : AddrMap} {h : Heap} {σ : ByteMem} {a : Addr} {o : HeapObj}
    (H : HeapMem φ h σ) (hl : h.lookup? a = some o) :
    (BitVec.ofNat 64 (φ a)).toNat = φ a ∧ φ a % 2 = 0 ∧ o.objs.length < 2 ^ 8 ∧ o.tag < 2 ^ 8 := by
  obtain ⟨ht, he⟩ := toNat_ptr H hl
  obtain ⟨-, -, -, hlen, htag⟩ := H.1 a o hl
  exact ⟨ht, he, hlen, htag⟩

theorem heapRcInc_ptr_one {h h' : Heap} {a : Addr} (H : heapRcInc h (.ptr a) 1 = some h') :
    ∃ o, h.lookup? a = some o ∧ h' = h.writeCell a { o with rc := o.rc + 1 } := by
  simp only [heapRcInc] at H
  cases hl : h.lookup? a with
  | none => simp [hl] at H
  | some o => simp [hl] at H; exact ⟨o, rfl, H.symm⟩

/-- **`rtOracle` satisfies the `inc` clause of `ShimOwn`.** -/
theorem rtOracle_inc : ∀ φ h σ v lv h', HeapMem φ h σ → ValRel φ v lv → heapRcInc h v 1 = some h' →
    ∃ σ', rtOracle "lean_native_rt_inc" [lv] σ = some { dst := none, mem := σ' } ∧ HeapMem φ h' σ' := by
  intro φ h σ v lv h' H hv hi
  obtain ⟨p, hp, rfl⟩ := hv
  cases v with
  | word => exact absurd hp id
  | imm n =>
    obtain ⟨rfl, hb⟩ := hp
    simp [heapRcInc] at hi; subst hi
    have : (BitVec.ofNat 64 (2 * n + 1)).toNat = 2 * n + 1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hb
    refine ⟨σ, ?_, H⟩
    simp only [rtOracle, this]; simp
  | unit =>
    subst hp
    simp [heapRcInc] at hi; subst hi
    exact ⟨σ, by simp [rtOracle], H⟩
  | ptr a =>
    subst hp
    obtain ⟨o, hl, rfl⟩ := heapRcInc_ptr_one hi
    obtain ⟨ht, he⟩ := toNat_ptr H hl
    obtain ⟨h1a, h1b, h1c, hlen⟩ := H.1 _ _ hl
    obtain ⟨w, hr, hrcw, how, htw, -⟩ := H.2.2.1 _ _ hl
    have hword : hdrWord (hdrRc w + 1) (hdrOther w) (hdrTag w) (hdrMid w) =
        hdrWord (o.rc + 1) o.objs.length o.tag (hdrMid w) := by
      rw [hrcw, how, htw]
      have hrcm : (o.rc % 2 ^ 32 + 1) % 2 ^ 32 = (o.rc + 1) % 2 ^ 32 :=
        ((Nat.add_mod o.rc 1 (2 ^ 32)).trans (by rw [Nat.mod_eq_of_lt (show (1 : Nat) < 2 ^ 32 by decide)])).symm
      unfold hdrWord
      rw [hrcm]
      simp only [Nat.mod_mod]
    refine ⟨σ.writeBytesAt (φ a) (bytes8 (hdrWord (o.rc + 1) o.objs.length o.tag (hdrMid w))),
      ?_, heapMem_setRc _ _ H hl (by omega)⟩
    simp only [rtOracle, ht, he, hr]
    rw [decode8_bytes8]
    simp only [hword]
    rfl
/-- Writing outside every live region preserves the `HeapMem` read facts. -/
theorem heapMem_frame {φ : AddrMap} {h : Heap} {σ σ' : ByteMem}
    (H : HeapMem φ h σ) (hna : σ.nextAlloc ≤ σ'.nextAlloc)
    (hread : ∀ q n, q + n ≤ σ.nextAlloc → σ'.readBytesAt q n = σ.readBytesAt q n) :
    HeapMem φ h σ' := by
  obtain ⟨H1, H2, H3, H4⟩ := H
  refine ⟨H1, H2, ?_, fun a o hl => Nat.le_trans (H4 a o hl) hna⟩
  intro a o hl
  have h4 := H4 a o hl
  unfold objSize at h4
  obtain ⟨w, R1, Rc, Ro, Rt, R3⟩ := H3 a o hl
  refine ⟨w, by rw [hread _ _ (by omega)]; exact R1, Rc, Ro, Rt, ?_⟩
  intro i v hv
  have hi : i < o.objs.length := (List.getElem?_eq_some_iff.1 hv).1
  obtain ⟨p, hp, hr⟩ := R3 i v hv
  exact ⟨p, hp, by rw [hread _ _ (by omega)]; exact hr⟩

/-- **`rtOracle` satisfies the `alloc_ctor` clause of `ShimOwn`.** -/
theorem rtOracle_alloc : ∀ (φ : AddrMap) h σ (tag k sz : BitVec 32), HeapMem φ h σ →
    ∃ σ' a, rtOracle "lean_native_rt_alloc_ctor" [.bits .i32 tag, .bits .i32 k, .bits .i32 sz] σ =
        some { dst := some (.ptr (BitVec.ofNat 64 a)), mem := σ' } ∧
      HeapMem φ h σ' ∧ a % 8 = 0 ∧ 0 < a ∧
      (∀ b o, h.lookup? b = some o → rangesDisjoint (φ b) (objSize o) a (8 + 8 * k.toNat) = true) ∧
      ∃ mid, σ'.readBytesAt a 8 = bytes8 (hdrWord 1 k.toNat tag.toNat mid) := by
  intro φ h σ tag k sz H
  have hab : σ.nextAlloc < allocBase σ := by unfold allocBase; omega
  have hlen := bytes8_length (freshHeader σ k.toNat tag.toNat)
  refine ⟨allocMem σ k.toNat tag.toNat, allocBase σ, by simp [rtOracle]; rfl, ?_, by unfold allocBase; omega,
    by unfold allocBase; omega, ?_, ?_⟩
  · apply heapMem_frame H
    · simp only [allocMem, writeBytesAt_nextAlloc]; omega
    · intro q n hq
      simp only [allocMem]
      rw [ByteMem.readBytesAt_writeBytesAt_disjoint _ _ _ _ _ (by
            rw [hlen]; unfold rangesDisjoint; simp; omega)]
      exact readBytesAt_cells σ { σ with nextAlloc := allocBase σ + 8 + 8 * k.toNat } rfl q n
  · intro b o hb
    have := H.2.2.2 b o hb
    unfold rangesDisjoint; simp; omega
  · refine ⟨blockMid σ (allocBase σ), ?_⟩
    simp only [allocMem]
    rw [← hlen, ByteMem.readBytesAt_writeBytesAt_same]
    rfl

end LeanNative.Proofs.Lowering.ObjRel
