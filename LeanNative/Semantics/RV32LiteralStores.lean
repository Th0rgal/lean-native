import LeanNative.Semantics.RV32MemoryLoaded

set_option autoImplicit false

namespace LeanNative.RV32LiteralStores

open RV32Leaf RV32Scalar RV32Memory

abbrev Known := Reg → Option UInt32
abbrev Effect := UInt32 × UInt8

def read (known : Known) (reg : Reg) := if reg = 0 then some 0 else known reg

def assign (known : Known) (dst : Reg) (value : UInt32) : Known :=
  fun reg => if reg ≠ 0 ∧ reg = dst then some value else known reg

def realize (initial : Reg → UInt32) (known : Known) (reg : Reg) := (known reg).getD (initial reg)

def applyByte (data : Bytes) (effect : Effect) := put data effect.1 effect.2

def lookup (effects : List Effect) (loc : UInt32) : Option UInt8 :=
  effects.foldl (fun prior effect => if loc = effect.1 then some effect.2 else prior) none

theorem byte_at (effects : List Effect) (data : Bytes) (loc : UInt32) :
    effects.foldl applyByte data loc = (lookup effects loc).getD (data loc) := by
  suffices ∀ prior : Option UInt8, ∀ current : Bytes, current loc = prior.getD (data loc) →
      effects.foldl applyByte current loc =
        (effects.foldl (fun prev effect => if loc = effect.1 then some effect.2 else prev) prior).getD (data loc) from
    this none data rfl
  induction effects with
  | nil => exact fun _ _ same => same
  | cons effect rest ih =>
    intro prior current same
    rw [List.foldl_cons, List.foldl_cons]; apply ih
    unfold applyByte put; split <;> first | rfl | exact same

def scan (code : Fetch) : Nat → UInt32 → Known → Option (List Effect × Known)
  | 0, _, known => some ([], known)
  | fuel + 1, pc, known =>
    match fetchInst code pc with
    | some (.immediate dst src imm) => do
      let value ← read known src
      scan code fuel (pc + 4) (assign known dst (value + imm))
    | some _ => none
    | none => do
      let store ← storeAt code pc
      let base ← read known store.base
      let value ← read known store.src
      let rest ← scan code fuel (pc + 4) known
      return ((base + store.displacement, value.toUInt8) :: rest.1, rest.2)

theorem read_sound {known : Known} {reg : Reg} {value : UInt32}
    (hit : read known reg = some value) (initial : Reg → UInt32) (pc : UInt32) :
    (State.mk pc (realize initial known)).read reg = value := by
  by_cases zero : reg = 0
  · simp [read, zero] at hit; exact (by simp [State.read, zero, hit])
  · simp [read, zero] at hit; simp [State.read, zero, realize, hit]

theorem scan_sound {code : Fetch} {fuel : Nat} {pc : UInt32} {known result : Known} {effects : List Effect}
    (scanned : scan code fuel pc known = some (effects, result))
    (initial : Reg → UInt32) (data : Bytes) (readable writable : Writable)
    (access : ∀ effect ∈ effects, writable effect.1 = true) :
    RV32Permissions.run code readable writable fuel ⟨⟨pc, realize initial known⟩, data⟩ =
      some ⟨⟨pc + UInt32.ofNat fuel * 4, realize initial result⟩, effects.foldl applyByte data⟩ := by
  induction fuel generalizing pc known effects data with
  | zero =>
    simp only [scan, Option.some.injEq, Prod.mk.injEq] at scanned
    obtain ⟨rfl, rfl⟩ := scanned
    simp [RV32Permissions.run]
  | succ fuel ih =>
    rw [scan] at scanned
    have next : pc + UInt32.ofNat (fuel + 1) * 4 = pc + 4 + UInt32.ofNat fuel * 4 := by
      rw [UInt32.ofNat_add, UInt32.add_mul, UInt32.add_comm (UInt32.ofNat fuel * 4), UInt32.add_assoc]; rfl
    rw [next, RV32Permissions.run]
    split at scanned
    · rename_i dst src imm decoded
      obtain ⟨value, found, tail⟩ := Option.bind_eq_some_iff.mp scanned
      have step : RV32Permissions.step code readable writable ⟨⟨pc, realize initial known⟩, data⟩ =
          some ⟨⟨pc + 4, realize initial (assign known dst (value + imm))⟩, data⟩ := by
        simp [RV32Permissions.step, RV32Leaf.step, decoded, execute, read_sound found, State.write]
        funext reg; simp only [realize, assign]; split <;> rfl
      rw [step, Option.bind_some]; exact ih tail data access
    · contradiction
    · rename_i noInst
      obtain ⟨store, decoded, rest⟩ := Option.bind_eq_some_iff.mp scanned
      obtain ⟨base, baseHit, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨value, valueHit, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨⟨writes, final⟩, tail, eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      have allowed : writable (base + store.displacement) = true := access _ List.mem_cons_self
      simp [RV32Permissions.step, RV32Leaf.step, noInst, decoded, Store.address, read_sound baseHit,
        read_sound valueHit, allowed, guard, write]
      exact ih tail _ (fun effect mem => access effect (List.mem_cons_of_mem _ mem))

def check (pc : UInt32) (bytes : List UInt8) (fuel : Nat) (effects : List Effect)
    (outputs : List (Reg × Option UInt32)) : Bool :=
  decide (0 < fuel ∧ bytes.length = fuel * 4 ∧ pc.toNat + bytes.length < 2^32) &&
  match scan (image pc bytes) fuel pc (fun _ => none) with
  | none => false
  | some (writes, result) => decide (writes = effects) && outputs.all (fun item => decide (result item.1 = item.2))

theorem checked_run {pc bytes fuel effects outputs} (valid : check pc bytes fuel effects outputs = true)
    {fetch : Fetch} (loaded : Loaded fetch pc bytes) (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable) (access : ∀ effect ∈ effects, writable effect.1 = true) :
    ∃ result, RV32Permissions.run fetch readable writable fuel ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + UInt32.ofNat fuel * 4, result⟩, effects.foldl applyByte data⟩ ∧
      ∀ item ∈ outputs, result item.1 = item.2.getD (regs item.1) := by
  rw [check, Bool.and_eq_true_iff] at valid
  obtain ⟨_, scanned⟩ := valid
  split at scanned
  · contradiction
  · rename_i writes result found
    rw [Bool.and_eq_true_iff, decide_eq_true_eq] at scanned
    obtain ⟨rfl, out⟩ := scanned
    refine ⟨realize regs result, (RV32Permissions.run_loaded loaded (scan_sound found regs data readable writable access)).1, ?_⟩
    intro item member
    rw [realize, of_decide_eq_true (List.all_eq_true.mp out item member)]

end LeanNative.RV32LiteralStores
