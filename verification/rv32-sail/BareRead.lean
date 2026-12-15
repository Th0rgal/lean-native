import BareSlice

open Sail Sail.ArchSem
namespace LeanRV32D.Functions.BareFetch
open Register Privilege MemoryAccessType page_based_mem_type

abbrev Response := Sigma RegisterType

inductive Reads {α : Type} : List Response → SailM α → SailM α → Prop where
  | done {rest} : Reads [] rest rest
  | step {reg : Register} {value : RegisterType reg} {responses : List Response}
      {next : RegisterType reg → SailM α} {rest : SailM α}
      (more : Reads responses (next value) rest) :
      Reads (⟨reg, value⟩ :: responses) (.impure (.inl (.ok (.regRead reg none))) next) rest

theorem implicitPrivilege (status : BitVec 64) (priv : Privilege) :
    effectivePrivilege (InstructionFetch ()) status priv = pure priv := by rfl

def machineReads (isa : BitVec 32) (senv menv : BitVec 64) : List Response :=
  [⟨misa, isa⟩, ⟨cur_privilege, Machine⟩, ⟨senvcfg, senv⟩, ⟨menvcfg, menv⟩,
   ⟨senvcfg, senv⟩, ⟨cur_privilege, Machine⟩, ⟨misa, isa⟩]

theorem machineTranslation (walk : Walk) (guest : Guest) (fault : Fault)
    (addr isa : BitVec 32) (senv menv : BitVec 64) :
    Reads (machineReads isa senv menv)
      (translateAddr walk guest fault (.Virtaddr addr) (InstructionFetch ()) Machine)
      (pure (.Ok (.Physaddr (addr.zeroExtend 34), PBMT_PMA, ()))) := by
  unfold machineReads
  repeat' apply Reads.step
  apply Reads.done

theorem machineFetch (walk : Walk) (guest : Guest) (fault : Fault) (reader : Reader)
    (start addr : BitVec 32) (width : Nat) (status : BitVec 64) (isa : BitVec 32) (senv menv : BitVec 64) :
    Reads (⟨mstatus, status⟩ :: ⟨cur_privilege, Machine⟩ :: machineReads isa senv menv)
      (fetch_bytes walk guest fault reader start addr width)
      (SailME.run (tailFetch reader addr width (InstructionFetch ()) Machine
        (.Physaddr (addr.zeroExtend 34)) PBMT_PMA)) := by
  unfold machineReads
  repeat' apply Reads.step
  apply Reads.done

def lowerReads (priv : Privilege) (senv menv : BitVec 64) : List Response :=
  [⟨misa, 0x4014112d#32⟩, ⟨satp, 0#32⟩, ⟨cur_privilege, priv⟩, ⟨senvcfg, senv⟩,
   ⟨menvcfg, menv⟩, ⟨senvcfg, senv⟩, ⟨cur_privilege, priv⟩, ⟨misa, 0x4014112d#32⟩, ⟨satp, 0#32⟩]

theorem lowerFetch (walk : Walk) (guest : Guest) (fault : Fault) (reader : Reader)
    (start addr : BitVec 32) (width : Nat) (status senv menv : BitVec 64)
    (priv : Privilege) (lower : priv = Supervisor ∨ priv = User) :
    Reads (⟨mstatus, status⟩ :: ⟨cur_privilege, priv⟩ :: lowerReads priv senv menv)
      (fetch_bytes walk guest fault reader start addr width)
      (SailME.run (tailFetch reader addr width (InstructionFetch ()) priv
        (.Physaddr (addr.zeroExtend 34)) PBMT_PMA)) := by
  unfold lowerReads
  rcases lower with rfl | rfl
  all_goals
    repeat' apply Reads.step
    apply Reads.done

theorem tailSuccess (reader : Reader) (addr : BitVec 32) (priv : Privilege) (width : Nat)
    (bytes : BitVec (8 * width))
    (response : reader (InstructionFetch ()) PBMT_PMA priv (.Physaddr (addr.zeroExtend 34))
      width false false false = pure (.Ok bytes)) :
    SailME.run (tailFetch reader addr width (InstructionFetch ()) priv
      (.Physaddr (addr.zeroExtend 34)) PBMT_PMA) = pure (.FetchBytes_Success bytes) := by
  unfold tailFetch
  rw [response]
  rfl
end LeanRV32D.Functions.BareFetch
