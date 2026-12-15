import LeanNative.Semantics.RV32MemoryLoaded

set_option autoImplicit false

namespace LeanNative.RV32StoreTrace

open RV32Leaf RV32Scalar RV32Memory RV32Block

abbrev Symbols := Reg → Expr

def read (symbols : Symbols) (reg : Reg) : Expr :=
  if reg = 0 then .literal 0 else symbols reg

def evaluate (args : Reg → UInt32) (symbols : Symbols) (reg : Reg) : UInt32 :=
  (symbols reg).eval args

theorem read_eval (args : Reg → UInt32) (symbols : Symbols) (pc : UInt32) (reg : Reg) :
    (State.mk pc (evaluate args symbols)).read reg = (read symbols reg).eval args := by
  unfold State.read read
  split <;> rfl

structure Test where
  left : Expr
  right : Expr
  same : Bool
  deriving DecidableEq, Repr

structure Effect where
  address : Expr
  value : Expr
  deriving DecidableEq, Repr

structure Summary where
  tests : List Test
  stores : List Effect
  result : Expr
  deriving DecidableEq, Repr

def Test.holds (args : Reg → UInt32) (test : Test) : Prop :=
  decide (test.left.eval args = test.right.eval args) = test.same

def Effect.apply (args : Reg → UInt32) (data : Bytes) (effect : Effect) : Bytes :=
  put data (effect.address.eval args) (effect.value.eval args).toUInt8

def Summary.Valid (summary : Summary) (args : Reg → UInt32) (writable : Writable) : Prop :=
  (∀ test ∈ summary.tests, test.holds args) ∧
  (∀ effect ∈ summary.stores, writable (effect.address.eval args) = true)

def effectOf (symbols : Symbols) (store : Store) : Effect :=
  ⟨.binary .add (read symbols store.base) (.literal store.displacement), read symbols store.src⟩

def scan (code : Fetch) : Nat → UInt32 → Symbols → List Bool → Option Summary
  | 0, _, _, _ => none
  | fuel + 1, pc, symbols, choices =>
    match fetchInst code pc with
    | none => do
      let store ← storeAt code pc
      let rest ← scan code fuel (pc + 4) symbols choices
      return { rest with stores := effectOf symbols store :: rest.stores }
    | some (.jr 1) | some (.jalr 0 1 0) =>
      if fuel = 0 ∧ choices = [] then some ⟨[], [], symbols 10⟩ else none
    | some (.equality compressed onEqual left right offset) => do
      let same :: tail := choices | none
      let delta := if same == onEqual then offset else if compressed then 2 else 4
      let rest ← scan code fuel (pc + delta) symbols tail
      return { rest with tests := ⟨read symbols left, read symbols right, same⟩ :: rest.tests }
    | some inst => do
      let assign ← assign? inst
      guard (scalar assign)
      scan code fuel (pc + width assign.action) (symbolic symbols assign) choices

theorem assign_step {inst : Inst} {assign : Assignment} (found : assign? inst = some assign)
    (args : Reg → UInt32) (symbols : Symbols) (pc : UInt32) :
    execute ⟨pc, evaluate args symbols⟩ inst =
      ⟨pc + width assign.action, evaluate args (symbolic symbols assign)⟩ := by
  cases inst <;> simp only [assign?, Option.some.injEq, reduceCtorEq] at found <;>
    first | contradiction | subst assign
  all_goals
    simp only [execute, State.write, width, read_eval, symbolic, evaluate, read]
    congr 1
    funext reg
    simp only [evaluate]
    split <;> rfl

theorem symbolic_frame {assign : Assignment} (ok : scalar assign = true) (symbols : Symbols)
    (reg : Reg) (saved : temporary reg = false) : symbolic symbols assign reg = symbols reg := by
  have different : reg ≠ assign.dst := by
    intro same
    rw [same, (Bool.and_eq_true_iff.mp ok).1] at saved
    contradiction
  simp [symbolic, different]

theorem scan_sound {code : Fetch} {fuel : Nat} {pc : UInt32} {symbols : Symbols}
    {choices : List Bool} {summary : Summary} (scanned : scan code fuel pc symbols choices = some summary)
    (args : Reg → UInt32) (readable writable : Writable) (data : Bytes)
    (valid : summary.Valid args writable) :
    ∃ out, RV32Permissions.run code readable writable fuel ⟨⟨pc, evaluate args symbols⟩, data⟩ =
      some ⟨⟨evaluate args symbols 1 &&& 0xfffffffe, out⟩, summary.stores.foldl (Effect.apply args) data⟩ ∧
      out 10 = summary.result.eval args ∧ ∀ reg, temporary reg = false → out reg = evaluate args symbols reg := by
  induction fuel generalizing pc symbols choices summary data with
  | zero => simp [scan] at scanned
  | succ fuel ih =>
    rw [scan] at scanned
    split at scanned
    · rename_i missing
      obtain ⟨store, decoded, rest⟩ := Option.bind_eq_some_iff.mp scanned
      obtain ⟨tail, tailScan, eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      have access := valid.2 _ List.mem_cons_self
      have next : tail.Valid args writable := ⟨valid.1, fun effect mem => valid.2 effect (List.mem_cons_of_mem _ mem)⟩
      have ran := ih tailScan (Effect.apply args data (effectOf symbols store)) next
      simp only [effectOf, Expr.eval, Op.eval] at access
      simpa [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, missing, decoded, guard,
        Store.address, read_eval, access, write, Effect.apply, effectOf, Expr.eval, Op.eval] using ran
    · rename_i ret
      split at scanned
      · rename_i done
        obtain ⟨rfl, _⟩ := done
        cases scanned
        exact ⟨evaluate args symbols, by simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step,
          ret, execute, State.read], rfl, fun _ _ => rfl⟩
      contradiction
    · rename_i ret
      split at scanned
      · rename_i done
        obtain ⟨rfl, _⟩ := done
        cases scanned
        refine ⟨evaluate args symbols, ?_, rfl, fun _ _ => rfl⟩
        simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, ret, execute, State.read, State.write]
      contradiction
    · rename_i compressed onEqual left right offset branch
      cases choices with
      | nil => contradiction
      | cons same tail =>
        obtain ⟨rest, tailScan, eq⟩ := Option.bind_eq_some_iff.mp scanned
        cases eq
        have test := valid.1 _ List.mem_cons_self
        simp only [Test.holds] at test
        have next : rest.Valid args writable := ⟨fun item mem => valid.1 item (List.mem_cons_of_mem _ mem), valid.2⟩
        simpa [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, branch, execute,
          read_eval, test] using ih tailScan data next
    · rename_i inst _ _ _ decoded
      obtain ⟨assign, found, rest⟩ := Option.bind_eq_some_iff.mp scanned
      have ok : scalar assign = true := by
        cases status : scalar assign with
        | false => simp [guard, status] at rest; cases rest
        | true => rfl
      simp [guard, ok] at rest
      obtain ⟨out, ran, result, kept⟩ := ih rest data valid
      have frame (reg : Reg) (saved : temporary reg = false) :
          evaluate args (symbolic symbols assign) reg = evaluate args symbols reg := by
        rw [evaluate, symbolic_frame ok symbols reg saved]; rfl
      rw [frame 1 (by decide)] at ran
      refine ⟨out, ?_, result, fun reg saved => (kept reg saved).trans (frame reg saved)⟩
      simpa [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, decoded, assign_step found] using ran

theorem loaded_trace {fetch : Fetch} {pc : UInt32} {bytes : List UInt8} {fuel : Nat}
    {choices : List Bool} {summary : Summary} (loaded : Loaded fetch pc bytes)
    (scanned : scan (image pc bytes) fuel pc Expr.input choices = some summary)
    (args : Reg → UInt32) (readable writable : Writable) (data : Bytes)
    (valid : summary.Valid args writable) :
    ∃ out, RV32Permissions.run fetch readable writable fuel ⟨⟨pc, args⟩, data⟩ =
      some ⟨⟨args 1 &&& 0xfffffffe, out⟩, summary.stores.foldl (Effect.apply args) data⟩ ∧
      out 10 = summary.result.eval args ∧ ∀ reg, temporary reg = false → out reg = args reg := by
  obtain ⟨out, ran, result⟩ := scan_sound scanned args readable writable data valid
  exact ⟨out, (RV32Permissions.run_loaded loaded ran).1, result⟩

end LeanNative.RV32StoreTrace
