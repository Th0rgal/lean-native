import LeanNative.CUDA.Eval

namespace LeanNative.CUDA

def exchangeBody (sync : Bool) : List PTXStmt :=
  ([.mul .lo .u64 "r0" (.sreg .tidX) (.immU64 8),
    .bitXor .b64 "r1" (.reg "r0") (.immU64 8),
    .stShared .u64 (.regOffset "r0" 0) (.sreg .tidX)] ++
   (if sync then [.barSync 0] else []) ++
   [.ldShared .u64 "r2" (.regOffset "r1" 0),
    .stGlobal .u64 (.regOffset "r0" 0) (.reg "r2"), .ret] : List PTXInstr).map (.instr none)

def barExchangeKernel : PTXKernel :=
  { name := "exchange", params := [], regDecls := [⟨.u64, "r", 3⟩],
    sharedDecls := [⟨8, .u64, "slots", 2⟩], body := exchangeBody true }

def dropBarExchangeKernel : PTXKernel :=
  { barExchangeKernel with body := exchangeBody false }

def mapDoubleKernel : PTXKernel :=
  { name := "double", params := [], regDecls := [⟨.u64, "r", 2⟩], body :=
    [ .instr none (.mul .lo .u64 "r0" (.sreg .tidX) (.immU64 8)),
      .instr none (.ldGlobal .u64 "r1" (.regOffset "r0" 0)),
      .instr none (.add .none .u64 "r1" (.reg "r1") (.reg "r1")),
      .instr none (.stGlobal .u64 (.regOffset "r0" 0) (.reg "r1")), .instr none .ret ] }

def evalCTA (k : PTXKernel) (n fuel : Nat) (m : ByteMemory) :=
  evalPTXKernel fuel k {} { x := n } m {}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem barExchangeKernel_eval : evalCTA barExchangeKernel 2 20 (.zeros 16) =
    .ok (.ofU64Words [1, 0]) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem dropBarExchangeKernel_race : evalCTA dropBarExchangeKernel 2 20 (.zeros 16) =
    .dataRace .shared 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mapDoubleKernel_eval : evalCTA mapDoubleKernel 2 20 (.ofU64Words [3, 5]) =
    .ok (.ofU64Words [6, 10]) := by decide +kernel

private theorem bindOk {α β : Type} {x : PTXOutcome α} {f : α → PTXOutcome β} {y : β}
    (h : x.bind f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp_all [PTXOutcome.bind]

private theorem eraseLog (body : List PTXStmt) (fuel : Nat) (s z : PTXCTAState)
    (saved log : List MemAccessLog)
    (h : runCTAWithGlobalLog fuel body s saved = .ok (z, log)) :
    runCTA fuel body s = .ok z := by
  induction fuel generalizing s saved with
  | zero => simp only [runCTAWithGlobalLog, runCTA] at *; split at h <;> simp_all
  | succ f ih =>
    rw [runCTAWithGlobalLog] at h
    obtain ⟨⟨done, next⟩, step, rest⟩ := bindOk h
    rw [runCTA, step]
    cases done
    · exact ih next _ rest
    · simp [PTXOutcome.bind] at rest ⊢; exact rest.1

/-- A successful epoch-checked single CTA has a first-ready serial execution
    with identical global bytes. All active lanes rendezvous before an epoch reset. -/
theorem drf_cta_serial_equivalence (k : PTXKernel) (n fuel : Nat) (m out : ByteMemory)
    (h : evalCTA k n fuel m = .ok out) :
    ∃ z, runCTA fuel k.body (initCTAState k {} { x := n } ⟨0,0,0⟩ m {}) = .ok z ∧
      z.globalMem = out := by
  unfold evalCTA evalPTXKernel at h
  change evalPTXKernelLoop fuel k {} { x := n } {} (.zeros 0) m [] [⟨0,0,0⟩] = _ at h
  rw [evalPTXKernelLoop] at h
  obtain ⟨⟨z, log⟩, ran, checked⟩ := bindOk h
  obtain ⟨_, _, eq⟩ := bindOk checked
  exact ⟨z, eraseLog _ _ _ _ _ _ ran, PTXOutcome.ok.inj eq⟩

end LeanNative.CUDA
