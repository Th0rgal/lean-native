import LeanNative.Semantics.RV32Anf

set_option autoImplicit false

namespace LeanNative.RV32Anf

/-! ### Symbolic Bytes (`SymByte`) -/

def bitByte (b : Bool) (k : Nat) : UInt8 := if b then UInt8.ofNat (2 ^ k) else 0

def pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : UInt8 :=
  bitByte b0 0 ||| bitByte b1 1 ||| bitByte b2 2 ||| bitByte b3 3 |||
  bitByte b4 4 ||| bitByte b5 5 ||| bitByte b6 6 ||| bitByte b7 7

inductive SymByte where
  | const (v : UInt8)
  | bits (b0 b1 b2 b3 b4 b5 b6 b7 : Anf)
  deriving DecidableEq, Repr

def SymByte.zero : SymByte := .const 0
def SymByte.var (base : Nat) : SymByte :=
  .bits (.var base) (.var (base + 1)) (.var (base + 2)) (.var (base + 3))
        (.var (base + 4)) (.var (base + 5)) (.var (base + 6)) (.var (base + 7))

def SymByte.eval (env : Nat → Bool) : SymByte → UInt8
  | .const v => v
  | .bits b0 b1 b2 b3 b4 b5 b6 b7 =>
    pack8 (b0.eval env) (b1.eval env) (b2.eval env) (b3.eval env)
          (b4.eval env) (b5.eval env) (b6.eval env) (b7.eval env)

def SymByte.bit (b : SymByte) (k : Nat) : Anf :=
  match b with
  | .const v => Anf.ofBool (v.toBitVec.getLsbD k)
  | .bits b0 b1 b2 b3 b4 b5 b6 b7 =>
    match k with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7 | _ => .zero

def SymByte.ofBits (b0 b1 b2 b3 b4 b5 b6 b7 : Anf) : SymByte :=
  if b0.isConst && b1.isConst && b2.isConst && b3.isConst &&
     b4.isConst && b5.isConst && b6.isConst && b7.isConst then
    .const (pack8 b0.const b1.const b2.const b3.const b4.const b5.const b6.const b7.const)
  else .bits b0 b1 b2 b3 b4 b5 b6 b7

def SymByte.xor (a b : SymByte) : SymByte :=
  match a, b with
  | .const x, .const y => .const (x ^^^ y)
  | .const 0, y => y | x, .const 0 => x
  | x, y => .ofBits ((x.bit 0).xor (y.bit 0)) ((x.bit 1).xor (y.bit 1))
                    ((x.bit 2).xor (y.bit 2)) ((x.bit 3).xor (y.bit 3))
                    ((x.bit 4).xor (y.bit 4)) ((x.bit 5).xor (y.bit 5))
                    ((x.bit 6).xor (y.bit 6)) ((x.bit 7).xor (y.bit 7))

def SymByte.zipBits? (f : Anf → Anf → Option Anf) (x y : SymByte) : Option SymByte :=
  match f (x.bit 0) (y.bit 0), f (x.bit 1) (y.bit 1), f (x.bit 2) (y.bit 2), f (x.bit 3) (y.bit 3),
        f (x.bit 4) (y.bit 4), f (x.bit 5) (y.bit 5), f (x.bit 6) (y.bit 6), f (x.bit 7) (y.bit 7) with
  | some r0, some r1, some r2, some r3, some r4, some r5, some r6, some r7 =>
    some (.ofBits r0 r1 r2 r3 r4 r5 r6 r7)
  | _, _, _, _, _, _, _, _ => none

def SymByte.and? (a b : SymByte) : Option SymByte :=
  match a, b with
  | .const x, .const y => some (.const (x &&& y))
  | .const 0, _ => some (.const 0) | _, .const 0 => some (.const 0)
  | .const 0xff, y => some y | x, .const 0xff => some x
  | x, y => zipBits? Anf.and? x y

def SymByte.or? (a b : SymByte) : Option SymByte :=
  match a, b with
  | .const x, .const y => some (.const (x ||| y))
  | .const 0, y => some y | x, .const 0 => some x
  | .const 0xff, _ => some (.const 0xff) | _, .const 0xff => some (.const 0xff)
  | x, y => zipBits? Anf.or? x y

private theorem bitByte_lsb : ∀ (b : Bool) (j k : Fin 8),
    (bitByte b j.val).toBitVec.getLsbD k.val = (b && (j.val == k.val)) := by decide
private theorem uint8_ff_and : ∀ x : UInt8, (0xff : UInt8) &&& x = x := by decide
private theorem uint8_and_ff : ∀ x : UInt8, x &&& (0xff : UInt8) = x := by decide
private theorem uint8_ff_or : ∀ x : UInt8, (0xff : UInt8) ||| x = 0xff := by decide
private theorem uint8_or_ff : ∀ x : UInt8, x ||| (0xff : UInt8) = 0xff := by decide

theorem pack8_getLsbD (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (k : Nat) (hk : k < 8) :
    (pack8 b0 b1 b2 b3 b4 b5 b6 b7).toBitVec.getLsbD k =
      match k with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7 := by
  simp only [pack8, UInt8.toBitVec_or, BitVec.getLsbD_or,
    bitByte_lsb b0 ⟨0, by decide⟩ ⟨k, hk⟩, bitByte_lsb b1 ⟨1, by decide⟩ ⟨k, hk⟩,
    bitByte_lsb b2 ⟨2, by decide⟩ ⟨k, hk⟩, bitByte_lsb b3 ⟨3, by decide⟩ ⟨k, hk⟩,
    bitByte_lsb b4 ⟨4, by decide⟩ ⟨k, hk⟩, bitByte_lsb b5 ⟨5, by decide⟩ ⟨k, hk⟩,
    bitByte_lsb b6 ⟨6, by decide⟩ ⟨k, hk⟩, bitByte_lsb b7 ⟨7, by decide⟩ ⟨k, hk⟩]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first
    | (simp only [Bool.and_true, show (0 == 0) = true by rfl, show (1 == 1) = true by rfl,
        show (2 == 2) = true by rfl, show (3 == 3) = true by rfl, show (4 == 4) = true by rfl,
        show (5 == 5) = true by rfl, show (6 == 6) = true by rfl, show (7 == 7) = true by rfl] <;> decide +revert)
    | omega

theorem pack8_eq_of_bits (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (v : UInt8)
    (h0 : b0 = v.toBitVec.getLsbD 0) (h1 : b1 = v.toBitVec.getLsbD 1)
    (h2 : b2 = v.toBitVec.getLsbD 2) (h3 : b3 = v.toBitVec.getLsbD 3)
    (h4 : b4 = v.toBitVec.getLsbD 4) (h5 : b5 = v.toBitVec.getLsbD 5)
    (h6 : b6 = v.toBitVec.getLsbD 6) (h7 : b7 = v.toBitVec.getLsbD 7) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 = v := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [pack8_getLsbD _ _ _ _ _ _ _ _ k hk]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | omega

theorem SymByte.eval_bit (env : Nat → Bool) (b : SymByte) (k : Nat) (hk : k < 8) :
    (b.bit k).eval env = (b.eval env).toBitVec.getLsbD k := by
  cases b with
  | const v => exact Anf.eval_ofBool env _
  | bits b0 b1 b2 b3 b4 b5 b6 b7 =>
    simp only [SymByte.eval, pack8_getLsbD _ _ _ _ _ _ _ _ k hk, SymByte.bit]
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | rfl | omega

theorem SymByte.eval_ofBits (env : Nat → Bool) (b0 b1 b2 b3 b4 b5 b6 b7 : Anf) :
    (SymByte.ofBits b0 b1 b2 b3 b4 b5 b6 b7).eval env =
      pack8 (b0.eval env) (b1.eval env) (b2.eval env) (b3.eval env)
            (b4.eval env) (b5.eval env) (b6.eval env) (b7.eval env) := by
  unfold SymByte.ofBits; split
  · rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
    simp only [SymByte.eval, Anf.eval_isConst env b0 h0, Anf.eval_isConst env b1 h1,
      Anf.eval_isConst env b2 h2, Anf.eval_isConst env b3 h3, Anf.eval_isConst env b4 h4,
      Anf.eval_isConst env b5 h5, Anf.eval_isConst env b6 h6, Anf.eval_isConst env b7 h7]
  · rfl

private theorem eval_zipBits? (env : Nat → Bool) (f : Anf → Anf → Option Anf) (g : Bool → Bool → Bool)
    (op : UInt8 → UInt8 → UInt8)
    (hf : ∀ a b c, f a b = some c → c.eval env = g (a.eval env) (b.eval env))
    (hop : ∀ x y k, k < 8 → (op x y).toBitVec.getLsbD k = g (x.toBitVec.getLsbD k) (y.toBitVec.getLsbD k))
    {x y c : SymByte} (h : SymByte.zipBits? f x y = some c) :
    c.eval env = op (x.eval env) (y.eval env) := by
  unfold SymByte.zipBits? at h
  cases h0 : f (x.bit 0) (y.bit 0) with | none => simp [h0] at h | some r0 =>
  cases h1 : f (x.bit 1) (y.bit 1) with | none => simp [h0, h1] at h | some r1 =>
  cases h2 : f (x.bit 2) (y.bit 2) with | none => simp [h0, h1, h2] at h | some r2 =>
  cases h3 : f (x.bit 3) (y.bit 3) with | none => simp [h0, h1, h2, h3] at h | some r3 =>
  cases h4 : f (x.bit 4) (y.bit 4) with | none => simp [h0, h1, h2, h3, h4] at h | some r4 =>
  cases h5 : f (x.bit 5) (y.bit 5) with | none => simp [h0, h1, h2, h3, h4, h5] at h | some r5 =>
  cases h6 : f (x.bit 6) (y.bit 6) with | none => simp [h0, h1, h2, h3, h4, h5, h6] at h | some r6 =>
  cases h7 : f (x.bit 7) (y.bit 7) with | none => simp [h0, h1, h2, h3, h4, h5, h6, h7] at h | some r7 =>
  simp [h0, h1, h2, h3, h4, h5, h6, h7] at h; subst h; rw [SymByte.eval_ofBits]
  apply pack8_eq_of_bits
  · rw [hf _ _ _ h0, hop _ _ 0 (by decide), SymByte.eval_bit env x 0 (by decide), SymByte.eval_bit env y 0 (by decide)]
  · rw [hf _ _ _ h1, hop _ _ 1 (by decide), SymByte.eval_bit env x 1 (by decide), SymByte.eval_bit env y 1 (by decide)]
  · rw [hf _ _ _ h2, hop _ _ 2 (by decide), SymByte.eval_bit env x 2 (by decide), SymByte.eval_bit env y 2 (by decide)]
  · rw [hf _ _ _ h3, hop _ _ 3 (by decide), SymByte.eval_bit env x 3 (by decide), SymByte.eval_bit env y 3 (by decide)]
  · rw [hf _ _ _ h4, hop _ _ 4 (by decide), SymByte.eval_bit env x 4 (by decide), SymByte.eval_bit env y 4 (by decide)]
  · rw [hf _ _ _ h5, hop _ _ 5 (by decide), SymByte.eval_bit env x 5 (by decide), SymByte.eval_bit env y 5 (by decide)]
  · rw [hf _ _ _ h6, hop _ _ 6 (by decide), SymByte.eval_bit env x 6 (by decide), SymByte.eval_bit env y 6 (by decide)]
  · rw [hf _ _ _ h7, hop _ _ 7 (by decide), SymByte.eval_bit env x 7 (by decide), SymByte.eval_bit env y 7 (by decide)]

theorem SymByte.eval_xor (env : Nat → Bool) (a b : SymByte) :
    (a.xor b).eval env = a.eval env ^^^ b.eval env := by
  unfold SymByte.xor; split
  · rfl
  · simp [SymByte.eval]
  · simp [SymByte.eval]
  · rw [SymByte.eval_ofBits]; apply pack8_eq_of_bits <;>
      (rw [Anf.eval_xor, UInt8.toBitVec_xor, BitVec.getLsbD_xor,
           SymByte.eval_bit env a _ (by decide), SymByte.eval_bit env b _ (by decide)])

theorem SymByte.eval_and? (env : Nat → Bool) {a b c : SymByte} (h : a.and? b = some c) :
    c.eval env = (a.eval env &&& b.eval env) := by
  unfold SymByte.and? at h; split at h
  · cases h; rfl
  · cases h; simp [SymByte.eval]
  · cases h; simp [SymByte.eval]
  · cases h; exact (uint8_ff_and (b.eval env)).symm
  · cases h; exact (uint8_and_ff (a.eval env)).symm
  · exact eval_zipBits? env Anf.and? and (· &&& ·) (fun _ _ _ => Anf.eval_and? env)
      (fun x y k _ => by rw [UInt8.toBitVec_and, BitVec.getLsbD_and]) h

theorem SymByte.eval_or? (env : Nat → Bool) {a b c : SymByte} (h : a.or? b = some c) :
    c.eval env = (a.eval env ||| b.eval env) := by
  unfold SymByte.or? at h; split at h
  · cases h; rfl
  · cases h; simp [SymByte.eval]
  · cases h; simp [SymByte.eval]
  · cases h; exact (uint8_ff_or (b.eval env)).symm
  · cases h; exact (uint8_or_ff (a.eval env)).symm
  · exact eval_zipBits? env Anf.or? or (· ||| ·) (fun _ _ _ => Anf.eval_or? env)
      (fun x y k _ => by rw [UInt8.toBitVec_or, BitVec.getLsbD_or]) h

end LeanNative.RV32Anf
