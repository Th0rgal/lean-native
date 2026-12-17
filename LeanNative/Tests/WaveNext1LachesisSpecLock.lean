import LeanNative.CUDA.LachesisBridge

open LeanNative.CUDA

#check (drf_cta_serial_equivalence : ∀ (k : PTXKernel) (n fuel : Nat) (m out : ByteMemory),
  evalCTA k n fuel m = .ok out →
  ∃ z, runCTA fuel k.body (initCTAState k {} { x := n } ⟨0,0,0⟩ m {}) = .ok z ∧
    z.globalMem = out)
#check (barExchangeKernel_eval : evalCTA barExchangeKernel 2 20 (.zeros 16) =
  .ok (.ofU64Words [1, 0]))
#check (dropBarExchangeKernel_race : evalCTA dropBarExchangeKernel 2 20 (.zeros 16) =
  .dataRace .shared 8)
#check (mapDoubleKernel_eval : evalCTA mapDoubleKernel 2 20 (.ofU64Words [3, 5]) =
  .ok (.ofU64Words [6, 10]))
#print axioms drf_cta_serial_equivalence
#print axioms barExchangeKernel_eval
#print axioms dropBarExchangeKernel_race
#print axioms mapDoubleKernel_eval
