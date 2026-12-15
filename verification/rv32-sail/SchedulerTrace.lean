import SchedulerSlice

open Sail Sail.ArchSem
namespace LeanRV32D.Functions.Scheduler
open Register FetchBytes_Result FetchResult
local instance {width : Nat} : BEq (BitVec width) := ⟨fun lhs rhs => lhs.toNat == rhs.toNat⟩

abbrev Call := (Except (Sail.Error exception) InstructionEffect) ⊕ FinChoice
abbrev Reply := (call : Call) × Effect.ret call

inductive Runs {α : Type} : List Reply → SailM α → α → Prop where
  | done {value} : Runs [] (.pure value) value
  | step {call : Call} {reply : Effect.ret call} {next : Effect.ret call → SailM α}
      {rest result} (more : Runs rest (next reply) result) :
      Runs (⟨call, reply⟩ :: rest) (.impure call next) result

theorem via {α β : Type} {first last : List Reply} {action : SailM α} {value : α} {result : β}
    (before : Runs first action value) {next : α → SailME β β}
    (after : Runs last (SailME.run (next value)) result) :
    Runs (first ++ last) (SailME.run (liftM action >>= next)) result := by
  induction before with
  | done => exact after
  | step _ ih => exact Runs.step (ih after)

def reg (name : Register) (value : RegisterType name) : Reply :=
  ⟨.inl (.ok (.regRead name none)), value⟩

def headReads (pc : BitVec 32) (zcaTrace ziccifTrace : List Reply) :=
  [reg PC pc, reg PC pc, reg PC pc, reg PC pc] ++ (zcaTrace ++ (reg PC pc :: ziccifTrace))

def valid (pc : BitVec 32) (compressed : Bool) : Bool :=
  !((BitVec.access pc 0 != 0#1) || ((BitVec.access pc 1 != 0#1) && (not compressed)))

def base (halfword : BitVec 16) (compressed : Bool) : Bool :=
  !((not (Sail.BitVec.extractLsb halfword 1 0 == 0b11#2)) && compressed)

theorem rvcBase {zca : SailM Bool} {trace : List Reply} {compressed : Bool}
    (enabled : Runs trace zca compressed) (halfword : BitVec 16) (ok : base halfword compressed = true) :
    Runs trace (isRVC zca halfword) false := by
  unfold base at ok
  rw [Bool.not_eq_true'] at ok
  induction enabled with
  | done => rw [← ok]; exact Runs.done
  | step _ ih => exact Runs.step (ih ok)

theorem rvcTrue {zca : SailM Bool} {trace : List Reply}
    (enabled : Runs trace zca true) (halfword : BitVec 16) (rvc : base halfword true = false) :
    Runs trace (isRVC zca halfword) true := by
  unfold base at rvc
  rw [Bool.not_eq_false', Bool.and_true] at rvc
  generalize h : true = b at enabled
  induction enabled with
  | done =>
    subst h
    rw [isRVC]
    simp only [FreeM.bind, pure, bind, rvc]
    exact Runs.done
  | step _ ih => exact Runs.step (ih h)

theorem wide (bytes : Bytes) (fault : Fault) (external : External) (pc word : BitVec 32)
    {zca ziccif : SailM Bool} {ct it data : List Reply} {compressed : Bool}
    (enabled : Runs ct zca compressed) (atomic : Runs it ziccif true)
    (aligned : valid pc compressed = true) (widePC : is_aligned_vaddr (.Virtaddr pc) 4 = true)
    (read : Runs data (bytes pc pc 4) (.FetchBytes_Success word))
    (full : base (Sail.BitVec.extractLsb word 15 0) compressed = true) :
    Runs (headReads pc ct it ++ [reg PC pc, reg PC pc] ++ data ++ ct)
      (fetch bytes zca ziccif fault external ()) (.F_Base word) := by
  simp only [headReads, List.append_assoc, List.cons_append, List.nil_append]
  repeat' apply Runs.step
  apply via enabled
  unfold valid at aligned
  rw [Bool.not_eq_true'] at aligned
  rw [aligned, ite_eq_right (by decide)]
  apply Runs.step
  apply via atomic
  rw [widePC, ite_eq_left (by decide)]
  apply Runs.step; apply Runs.step
  apply via read
  rw [← List.append_nil ct]
  apply via (rvcBase enabled _ full)
  exact Runs.done

theorem rvcWide (bytes : Bytes) (fault : Fault) (external : External) (pc word : BitVec 32)
    {zca ziccif : SailM Bool} {ct it data : List Reply}
    (enabled : Runs ct zca true) (atomic : Runs it ziccif true)
    (aligned : valid pc true = true) (widePC : is_aligned_vaddr (.Virtaddr pc) 4 = true)
    (read : Runs data (bytes pc pc 4) (.FetchBytes_Success word))
    (rvc : base (Sail.BitVec.extractLsb word 15 0) true = false) :
    Runs (headReads pc ct it ++ [reg PC pc, reg PC pc] ++ data ++ ct)
      (fetch bytes zca ziccif fault external ()) (.F_RVC (Sail.BitVec.extractLsb word 15 0)) := by
  simp only [headReads, List.append_assoc, List.cons_append, List.nil_append]
  repeat' apply Runs.step
  apply via enabled
  unfold valid at aligned
  rw [Bool.not_eq_true'] at aligned
  rw [aligned, ite_eq_right (by decide)]
  apply Runs.step
  apply via atomic
  rw [widePC, ite_eq_left (by decide)]
  apply Runs.step; apply Runs.step
  apply via read
  rw [← List.append_nil ct]
  apply via (rvcTrue enabled _ rvc)
  exact Runs.done

theorem split (bytes : Bytes) (fault : Fault) (external : External) (pc : BitVec 32) (lo hi : BitVec 16)
    {zca ziccif : SailM Bool} {ct it low high : List Reply} {compressed indivisible : Bool}
    (enabled : Runs ct zca compressed) (atomic : Runs it ziccif indivisible)
    (aligned : valid pc compressed = true)
    (narrow : (is_aligned_vaddr (.Virtaddr pc) 4 && indivisible) = false)
    (first : Runs low (bytes pc pc 2) (.FetchBytes_Success lo))
    (full : base lo compressed = true)
    (second : Runs high (bytes pc (BitVec.addInt pc 2) 2) (.FetchBytes_Success hi)) :
    Runs (headReads pc ct it ++ [reg PC pc, reg PC pc] ++ low ++ ct ++ [reg PC pc, reg PC pc] ++ high)
      (fetch bytes zca ziccif fault external ()) (.F_Base (hi +++ lo)) := by
  simp only [headReads, List.append_assoc, List.cons_append, List.nil_append]
  repeat' apply Runs.step
  apply via enabled
  unfold valid at aligned
  rw [Bool.not_eq_true'] at aligned
  rw [aligned, ite_eq_right (by decide)]
  apply Runs.step
  apply via atomic
  rw [narrow, ite_eq_right (by decide)]
  apply Runs.step; apply Runs.step
  apply via first
  apply via (rvcBase enabled _ full)
  apply Runs.step; apply Runs.step
  rw [← List.append_nil high]
  apply via second
  exact Runs.done

theorem rvcNarrow (bytes : Bytes) (fault : Fault) (external : External) (pc : BitVec 32) (lo : BitVec 16)
    {zca ziccif : SailM Bool} {ct it low : List Reply} {indivisible : Bool}
    (enabled : Runs ct zca true) (atomic : Runs it ziccif indivisible)
    (aligned : valid pc true = true)
    (narrow : (is_aligned_vaddr (.Virtaddr pc) 4 && indivisible) = false)
    (first : Runs low (bytes pc pc 2) (.FetchBytes_Success lo))
    (rvc : base lo true = false) :
    Runs (headReads pc ct it ++ [reg PC pc, reg PC pc] ++ low ++ ct)
      (fetch bytes zca ziccif fault external ()) (.F_RVC lo) := by
  simp only [headReads, List.append_assoc, List.cons_append, List.nil_append]
  repeat' apply Runs.step
  apply via enabled
  unfold valid at aligned
  rw [Bool.not_eq_true'] at aligned
  rw [aligned, ite_eq_right (by decide)]
  apply Runs.step
  apply via atomic
  rw [narrow, ite_eq_right (by decide)]
  apply Runs.step; apply Runs.step
  apply via first
  rw [← List.append_nil ct]
  apply via (rvcTrue enabled _ rvc)
  exact Runs.done

theorem zcaRead (isa : BitVec 32) :
    Runs [reg misa isa] zcaModel (_get_Misa_C isa == 1#1) := by
  apply Runs.step
  change Runs [] (.pure (true && ((true && (_get_Misa_C isa == 1#1)) || false))) _
  simp only [Bool.true_and, Bool.or_false]
  exact Runs.done

theorem ziccifRead : Runs [] ziccifModel true := Runs.done

end LeanRV32D.Functions.Scheduler
