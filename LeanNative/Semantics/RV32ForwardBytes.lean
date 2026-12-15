import LeanNative.Semantics.RV32ArenaSource

set_option autoImplicit false

namespace LeanNative.RV32ForwardBytes

open RV32Memory RV32CopyRange RV32Buffers

def forward (data : Bytes) (base src dst index : UInt32) : Nat → Bytes
  | 0 => data
  | count + 1 => forward (put data (base + (dst + index)) (data (base + (src + index))))
      base src dst (index + 1) count

theorem forward_frame (data : Bytes) (base src dst index : UInt32) (count : Nat) (address : UInt32)
    (outside : ∀ offset : Nat, offset < count → address ≠ base + (dst + (index + UInt32.ofNat offset))) :
    forward data base src dst index count address = data address := by
  induction count generalizing index data with
  | zero => rfl
  | succ count ih =>
    rw [forward, ih, put, ite_eq_right (by simpa using outside 0 (Nat.zero_lt_succ count))]
    intro offset bound
    simpa [UInt32.ofNat_add, UInt32.add_assoc] using
      outside (1 + offset) (by omega)

theorem forward_interval (data : Bytes) (base src dst index protectedOffset : UInt32) (count : Nat)
    (fits : dst.toNat + index.toNat + count ≤ 2^32)
    (outside : protectedOffset.toNat < dst.toNat + index.toNat ∨
      dst.toNat + index.toNat + count ≤ protectedOffset.toNat) :
    forward data base src dst index count (base + protectedOffset) = data (base + protectedOffset) := by
  apply forward_frame
  intro offset below equal
  rw [UInt32.add_right_inj] at equal
  have same := congrArg UInt32.toNat equal
  rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_ofNat'] at same
  omega

structure Kernel (Buffer : Type) where
  view : Buffer → ByteArray
  step : Buffer → UInt32 → UInt32 → Buffer
  loop : Buffer → UInt32 → UInt32 → UInt32 → UInt32 → Buffer
  byte : ∀ buf src dst (hs : src.toNat < (view buf).size) (hd : dst.toNat < (view buf).size),
    view (step buf src dst) = (view buf).set dst.toNat (view buf)[src.toNat] hd
  unfoldLoop : ∀ buf src dst len index, loop buf src dst len index =
    if index < len then loop (step buf (src + index) (dst + index)) src dst len (index + 1) else buf

variable {Buffer : Type} (kernel : Kernel Buffer) {data : Bytes} {base : UInt32}

theorem Kernel.step_represents (buf : Buffer) (src dst : UInt32)
    (initial : Represents data base (kernel.view buf))
    (hs : src.toNat < (kernel.view buf).size) (hd : dst.toNat < (kernel.view buf).size) :
    Represents (put data (base + dst) (data (base + src))) base (kernel.view (kernel.step buf src dst)) ∧
      (kernel.view (kernel.step buf src dst)).size = (kernel.view buf).size := by
  have read := initial.byte src.toNat hs
  rw [Array.getElem?_eq_getElem (show src.toNat < (kernel.view buf).data.size from hs),
    addr, UInt32.ofNat_toNat] at read
  rw [kernel.byte buf src dst hs hd, ← Option.some.inj read]
  have frame := (RV32ArenaGuard.put_set initial dst.toNat (kernel.view buf)[src.toNat] hd).1
  rw [addr, UInt32.ofNat_toNat] at frame
  exact ⟨frame, by simp only [ByteArray.size, ByteArray.data_set, Array.size_set]⟩

theorem Kernel.forward_represents (buf : Buffer) (src dst len index : UInt32)
    (initial : Represents data base (kernel.view buf))
    (srcEnd : src.toNat + len.toNat ≤ (kernel.view buf).size)
    (dstEnd : dst.toNat + len.toNat ≤ (kernel.view buf).size) :
    Represents (forward data base src dst index (len.toNat - index.toNat)) base
      (kernel.view (kernel.loop buf src dst len index)) ∧
    (kernel.view (kernel.loop buf src dst len index)).size = (kernel.view buf).size := by
  generalize remaining : len.toNat - index.toNat = count
  induction count generalizing index data buf with
  | zero =>
    have done : ¬index < len := by rw [UInt32.lt_iff_toNat_lt]; omega
    rw [kernel.unfoldLoop, ite_eq_right done]
    exact ⟨initial, rfl⟩
  | succ count ih =>
    have more : index < len := by rw [UInt32.lt_iff_toNat_lt]; omega
    have limit := len.toNat_lt
    have fits := initial.fits
    have hs : (src + index).toNat < (kernel.view buf).size := by
      rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
    have hd : (dst + index).toNat < (kernel.view buf).size := by
      rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
    have next : len.toNat - (index + 1).toNat = count := by
      rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨mapped, size⟩ := kernel.step_represents buf (src + index) (dst + index) initial hs hd
    rw [kernel.unfoldLoop, ite_eq_left more, forward]
    obtain ⟨result, same⟩ := ih _ _ mapped (by rwa [size]) (by rwa [size]) next
    exact ⟨result, same.trans size⟩

end LeanNative.RV32ForwardBytes
