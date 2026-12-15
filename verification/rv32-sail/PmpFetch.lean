import PmpSlice

set_option autoImplicit false

open Sail Sail.ArchSem
namespace LeanRV32D.Functions.StrictPmp

abbrev Config := Vector (BitVec 8) 64
abbrev Addresses := Vector (BitVec 32) 64
abbrev Check := SailM (Option ExceptionType)

inductive ReadThen (reg : Register) (value : RegisterType reg) (post : Check → Prop) : Check → Prop where
  | step {next : RegisterType reg → Check} (rest : post (next value)) :
      ReadThen reg value post (.impure (.inl (.ok (.regRead reg none))) next)

def FirstEntry (cfg : Config) (addresses : Addresses) (result : Option ExceptionType) : Check → Prop :=
  ReadThen .pmpcfg_n cfg (ReadThen .pmpcfg_n cfg (ReadThen .pmpaddr_n addresses
    (fun rest => rest = FreeM.pure result)))

def mask (entry : BitVec 32) := entry ^^^ BitVec.addInt entry 1
def lower (entry : BitVec 32) := (entry &&& ~~~(mask entry)).toNat * 4
def upper (entry : BitVec 32) := ((entry &&& ~~~(mask entry)).toNat + (mask entry).toNat + 1) * 4

theorem region {start limit : Nat} (addr width : Nat) (low : start ≤ addr) (high : addr + width ≤ limit) (pos : 0 < width) :
    pmpRangeMatch start limit addr width = .PMP_Match := by
  have big := Nat.lt_of_le_of_lt low (Nat.lt_add_of_pos_right pos)
  have small := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) high
  have cast : (addr : Int) + width = ((addr + width : Nat) : Int) := rfl
  simp only [pmpRangeMatch, cast, Int.ofNat_le, Nat.not_le_of_lt big, Nat.not_le_of_lt small, low, high]
  rfl

local macro "entryZero" : tactic => `(tactic| (
  simp only [pmpCheck, forIn, forIn', IntRange.forIn']
  rw [IntRange.forIn'.loop, dite_eq_left (by decide)]
  apply ReadThen.step
  apply ReadThen.step
  apply ReadThen.step
  simp only [Int.toNat_zero, FreeM.bind, pure, bind]))

private theorem pageHit {start limit : Nat} (addr : BitVec 34) (width : Nat) (size : width = 2 ∨ width = 4)
    (low : start ≤ addr.toNat) (high : addr.toNat + width ≤ limit) :
    pmpRangeMatch start limit addr.toNat (to_bits (l := 32) width).toNat = .PMP_Match := by
  rcases size with rfl | rfl <;> exact region _ _ low high (by decide)

local macro "reduceMatch" : tactic => `(tactic| (conv =>
  lhs
  arg 1
  arg 1
  arg 1
  whnf))

theorem allow (priv : Privilege) (cfg : Config) (addresses : Addresses) (addr : BitVec 34) (width : Nat)
    (hc : cfg[0]! = 0x9c#8 ∨ cfg[0]! = 0x9d#8) (size : width = 2 ∨ width = 4)
    (low : lower addresses[0]! ≤ addr.toNat) (high : addr.toNat + width ≤ upper addresses[0]!) :
    FirstEntry cfg addresses none (pmpCheck (.Physaddr addr) width (.InstructionFetch ()) priv) := by
  rcases hc with hc | hc
  · have hi : cfg[(0:Int)]! = 0x9c#8 := hc
    entryZero
    simp only [hi, hc]
    reduceMatch
    erw [pageHit addr width size low high]
    rfl
  · have hi : cfg[(0:Int)]! = 0x9d#8 := hc
    entryZero
    simp only [hi, hc]
    reduceMatch
    erw [pageHit addr width size low high]
    rfl

theorem deny (priv : Privilege) (cfg : Config) (addresses : Addresses) (addr : BitVec 34) (width : Nat)
    (hc : cfg[0]! = 0x98#8) (size : width = 2 ∨ width = 4)
    (low : lower addresses[0]! ≤ addr.toNat) (high : addr.toNat + width ≤ upper addresses[0]!) :
    FirstEntry cfg addresses (some (.E_Fetch_Access_Fault ()))
      (pmpCheck (.Physaddr addr) width (.InstructionFetch ()) priv) := by
  have hi : cfg[(0:Int)]! = 0x98#8 := hc
  entryZero
  simp only [hi, hc]
  reduceMatch
  erw [pageHit addr width size low high]
  cases priv <;> rfl

theorem crossing (priv : Privilege) (cfg : Config) (addresses : Addresses)
    (hc : cfg[0]! = 0x9c#8) (ha : addresses[0]! = 0x81ff#32) :
    FirstEntry cfg addresses (some (.E_Fetch_Access_Fault ()))
      (pmpCheck (.Physaddr 0x20ffe#34) 4 (.InstructionFetch ()) priv) := by
  have hi : cfg[(0:Int)]! = 0x9c#8 := hc
  entryZero
  simp only [hi, hc, ha]
  rfl
theorem bounds : lower 0x81ff#32 = 0x20000 ∧ upper 0x81ff#32 = 0x21000 := ⟨rfl, rfl⟩
theorem signerBounds : lower 0x5fff#32 = 0x10000 ∧ upper 0x5fff#32 = 0x20000 := ⟨rfl, rfl⟩

theorem lastHalf : FirstEntry (Vector.replicate 64 0x9c#8) (Vector.replicate 64 0x81ff#32) none
    (pmpCheck (.Physaddr 0x20ffe#34) 2 (.InstructionFetch ()) .User) :=
  allow _ _ _ _ _ (.inl rfl) (.inl rfl) (by decide) (by decide)

theorem machineDenied : FirstEntry (Vector.replicate 64 0x98#8) (Vector.replicate 64 0x81ff#32)
    (some (.E_Fetch_Access_Fault ())) (pmpCheck (.Physaddr 0x20020#34) 4 (.InstructionFetch ()) .Machine) :=
  deny _ _ _ _ _ rfl (.inr rfl) (by decide) (by decide)

def permits (cfg : Config) (addresses : Addresses) (action : Check) : Bool :=
  match action with
  | .impure (.inl (.ok (.regRead .pmpcfg_n none))) first =>
    match first cfg with
    | .impure (.inl (.ok (.regRead .pmpcfg_n none))) second =>
      match second cfg with
      | .impure (.inl (.ok (.regRead .pmpaddr_n none))) finish =>
        match finish addresses with
        | .pure none => true
        | _ => false
      | _ => false
    | _ => false
  | _ => false

theorem ReadThen.expose {reg : Register} {value : RegisterType reg} {post : Check → Prop} {action : Check}
    (trace : ReadThen reg value post action) :
    ∃ next : RegisterType reg → Check, action = .impure (.inl (.ok (.regRead reg none))) next ∧ post (next value) := by
  cases trace with | step rest => exact ⟨_, rfl, rest⟩

theorem response {cfg : Config} {addresses : Addresses} {action : Check} {result : Option ExceptionType}
    (trace : FirstEntry cfg addresses result action) : permits cfg addresses action = result.isNone := by
  obtain ⟨first, rfl, next⟩ := ReadThen.expose trace
  obtain ⟨second, secondRead, last⟩ := ReadThen.expose next
  obtain ⟨finish, addressRead, reply⟩ := ReadThen.expose last
  simp only [permits, secondRead, addressRead, reply]
  cases result <;> rfl

theorem permits_iff (cfg : Config) (addresses : Addresses) (action : Check) :
    permits cfg addresses action = true ↔ FirstEntry cfg addresses none action := by
  constructor
  · unfold permits
    iterate 4 (split; case h_2 => exact fun impossible => nomatch impossible)
    intro _
    rename_i _ secondRead _ _ addressRead _ reply _
    apply ReadThen.step
    rw [secondRead]
    apply ReadThen.step
    rw [addressRead]
    apply ReadThen.step
    exact reply
  · exact fun trace => response trace

end LeanRV32D.Functions.StrictPmp
