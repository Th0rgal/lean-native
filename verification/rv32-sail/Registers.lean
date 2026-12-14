import LeanRV32D.BaseInsts
import LeanNative.Semantics.RV32Leaf

set_option autoImplicit false

namespace LeanNative.RV32Sail

open LeanRV32D LeanRV32D.Functions RV32Leaf

def index (reg : Reg) : regidx := .Regidx (BitVec.ofFin reg)

structure Port where
  name : Register
  word : RegisterType name = BitVec 32

def port (reg : Reg) : Option Port :=
  match reg.val with
  | 0 => none
  | 1 => some ⟨.x1, rfl⟩
  | 2 => some ⟨.x2, rfl⟩
  | 3 => some ⟨.x3, rfl⟩
  | 4 => some ⟨.x4, rfl⟩
  | 5 => some ⟨.x5, rfl⟩
  | 6 => some ⟨.x6, rfl⟩
  | 7 => some ⟨.x7, rfl⟩
  | 8 => some ⟨.x8, rfl⟩
  | 9 => some ⟨.x9, rfl⟩
  | 10 => some ⟨.x10, rfl⟩
  | 11 => some ⟨.x11, rfl⟩
  | 12 => some ⟨.x12, rfl⟩
  | 13 => some ⟨.x13, rfl⟩
  | 14 => some ⟨.x14, rfl⟩
  | 15 => some ⟨.x15, rfl⟩
  | 16 => some ⟨.x16, rfl⟩
  | 17 => some ⟨.x17, rfl⟩
  | 18 => some ⟨.x18, rfl⟩
  | 19 => some ⟨.x19, rfl⟩
  | 20 => some ⟨.x20, rfl⟩
  | 21 => some ⟨.x21, rfl⟩
  | 22 => some ⟨.x22, rfl⟩
  | 23 => some ⟨.x23, rfl⟩
  | 24 => some ⟨.x24, rfl⟩
  | 25 => some ⟨.x25, rfl⟩
  | 26 => some ⟨.x26, rfl⟩
  | 27 => some ⟨.x27, rfl⟩
  | 28 => some ⟨.x28, rfl⟩
  | 29 => some ⟨.x29, rfl⟩
  | 30 => some ⟨.x30, rfl⟩
  | _ => some ⟨.x31, rfl⟩

def readPort (reg : Reg) : SailM (BitVec 32) := do
  match port reg with
  | none => pure 0
  | some slot => pure (cast slot.word (← readReg slot.name))

def writePort (reg : Reg) (value : BitVec 32) : SailM Unit := do
  match port reg with
  | none => pure ()
  | some slot => writeReg slot.name (cast slot.word.symm value)

theorem ports : ∀ reg : Reg, rX_bits (index reg) = readPort reg ∧
    ∀ value, wX_bits (index reg) value = writePort reg value := by
  repeat refine Fin.forall_fin_succ.mpr ⟨⟨rfl, fun _ => rfl⟩, ?_⟩
  exact Fin.forall_fin_zero.mpr trivial

theorem distinct : ∀ left right : Reg, (port left).map Port.name = (port right).map Port.name →
    left = right := by decide +kernel

open Sail.ArchSem

structure Bank (σ ι : Type) where
  lookup : ι → Option Port
  read : σ → ι → UInt32
  write : σ → ι → UInt32 → σ
  unique : ∀ left right, (lookup left).map Port.name = (lookup right).map Port.name → left = right

variable {σ ι : Type}

inductive Effects (bank : Bank σ ι) {α : Type} : SailM α → σ → α → σ → Prop where
  | done {state value} : Effects bank (pure value) state value state
  | read {state final result} (reg : ι) (slot : Port) (mapped : bank.lookup reg = some slot)
      (next : RegisterType slot.name → SailM α)
      (rest : Effects bank (next (cast slot.word.symm (bank.read state reg).toBitVec)) state result final) :
      Effects bank (.impure (.inl (.ok (.regRead slot.name none))) next) state result final
  | write {state final result} (reg : ι) (slot : Port) (mapped : bank.lookup reg = some slot)
      (value : BitVec 32) (next : PUnit → SailM α)
      (rest : Effects bank (next ⟨⟩) (bank.write state reg (UInt32.ofBitVec value)) result final) :
      Effects bank (.impure (.inl (.ok (.regWrite slot.name none (cast slot.word.symm value)))) next)
        state result final

variable {bank : Bank σ ι}

theorem Effects.bind {α β : Type} {state middle final : σ} {value : α} {result : β}
    {action : SailM α} {next : α → SailM β} (first : Effects bank action state value middle)
    (second : Effects bank (next value) middle result final) : Effects bank (action >>= next) state result final := by
  induction first with
  | done => exact second
  | read reg slot mapped cont _ ih =>
    exact .read reg slot mapped (fun word => cont word >>= next) (ih second)
  | write reg slot mapped word cont _ ih =>
    exact .write reg slot mapped word (fun token => cont token >>= next) (ih second)

private theorem cast_same {α β : Type} {lhs rhs : α} {types : α = β}
    (same : cast types lhs = cast types rhs) : lhs = rhs := by cases types; exact same

theorem Effects.deterministic {α : Type} {action : SailM α} {state left right : σ} {first second : α}
    (one : Effects bank action state first left) (two : Effects bank action state second right) :
    first = second ∧ left = right := by
  generalize eq : action = act at two
  induction one generalizing act second right with
  | done => cases eq; cases two; exact ⟨rfl, rfl⟩
  | read reg slot mapped next rest ih =>
    cases two with
    | read other target otherMap cont prior =>
      cases slot; cases target; cases eq
      have same := bank.unique reg other (by rw [mapped, otherMap])
      subst other
      exact ih _ rfl prior
    | _ => cases eq
  | write reg slot mapped value next rest ih =>
    cases two with
    | write other target otherMap word cont prior =>
      injection eq with eff contEq
      injection eff with eff
      injection eff with eff
      injection eff with names _ values
      cases slot; cases target
      simp only at names
      cases names
      have words : value = word := cast_same (eq_of_heq values)
      subst word
      subst cont
      have same := bank.unique reg other (by rw [mapped, otherMap])
      subst other
      exact ih _ rfl prior
    | _ => cases eq

def registers : Bank State Reg := ⟨port, State.read, State.write, distinct⟩

abbrev Runs {α : Type} := @Effects State Reg registers α

namespace Runs
export Effects (done bind deterministic)
end Runs

private theorem no_port (reg : Reg) (missing : port reg = none) : reg = 0 :=
  distinct reg 0 (congrArg (Option.map Port.name) missing)

theorem read (state : State) (reg : Reg) :
    Runs (rX_bits (index reg)) state (state.read reg).toBitVec state := by
  rw [(ports reg).1, readPort]
  cases found : port reg with
  | none => rw [no_port reg found]; exact .done
  | some slot =>
    refine .read reg slot found (fun word => pure (cast slot.word word)) ?_
    rw [cast_cast, cast_eq]
    exact .done

theorem write (state : State) (reg : Reg) (value : UInt32) :
    Runs (wX_bits (index reg) value.toBitVec) state () (state.write reg value) := by
  rw [(ports reg).2, writePort]
  cases found : port reg with
  | none =>
    rw [no_port reg found]
    have same : state.write 0 value = state := by simp [State.write]
    rw [same]; exact .done
  | some slot => exact .write reg slot found value.toBitVec (fun _ => pure ()) .done

end LeanNative.RV32Sail
