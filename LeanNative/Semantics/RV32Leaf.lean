set_option autoImplicit false

namespace LeanNative.RV32Leaf

abbrev Reg := Fin 32
abbrev Fetch := UInt32 → Option UInt8

structure State where
  pc : UInt32
  regs : Reg → UInt32

def State.read (state : State) (reg : Reg) : UInt32 :=
  if reg = 0 then 0 else state.regs reg

def State.write (state : State) (dst : Reg) (value : UInt32) : State :=
  { state with regs := fun reg => if reg ≠ 0 ∧ reg = dst then value else state.regs reg }

inductive Op where
  | add | sub | sltu | xor | or | and | sll | srl | mul | mulhu
  deriving DecidableEq, Repr

def Op.eval (op : Op) (left right : UInt32) : UInt32 :=
  match op with
  | .add => left + right
  | .sub => left - right
  | .sltu => if left < right then 1 else 0
  | .xor => left ^^^ right
  | .or => left ||| right
  | .and => left &&& right
  | .sll => left <<< (right &&& 31)
  | .srl => left >>> (right &&& 31)
  | .mul => left * right
  | .mulhu => UInt32.ofNat (left.toNat * right.toNat / 2 ^ 32)

inductive Inst where
  | alu (op : Op) (dst src1 src2 : Reg)
  | compact (op : Op) (dst src1 src2 : Reg)
  | li (dst : Reg) (imm : UInt32)
  | auipc (dst : Reg) (imm : UInt32)
  | jalr (dst src : Reg) (imm : UInt32)
  | addi (dst : Reg) (imm : UInt32)
  | immediate (dst src : Reg) (imm : UInt32)
  | srli (dst src : Reg) (shamt : Fin 32)
  | slli (dst src : Reg) (shamt : Fin 32)
  | cshift (left : Bool) (dst : Reg) (shamt : Fin 32)
  | aluImm (op : Op) (dst src : Reg) (imm : UInt32)
  | jump (offset : UInt32)
  | branch (onLess : Bool) (src1 src2 : Reg) (offset : UInt32)
  | equality (compressed onEqual : Bool) (src1 src2 : Reg) (offset : UInt32)
  | jr (src : Reg)
  | candi (dst : Reg) (imm : UInt32)
  | jal (dst : Reg) (offset : UInt32)
  | signedBranch (onLess : Bool) (src1 src2 : Reg) (offset : UInt32)
  deriving DecidableEq, Repr

def regAt (bits shift : Nat) : Reg := ⟨bits / 2 ^ shift % 32, Nat.mod_lt _ (by decide)⟩

def decode32 (word : Nat) : Option Inst := do
  let opcode := word % 128
  let funct3 := word / 4096 % 8
  if opcode = 19 ∧ (funct3 = 1 ∨ funct3 = 5) then
    guard (word / 2 ^ 25 = 0)
    if funct3 = 1 then return .slli (regAt word 7) (regAt word 15) (regAt word 20)
    return .srli (regAt word 7) (regAt word 15) (regAt word 20)
  if (opcode = 55 ∨ opcode = 23) ∧ word < 2 ^ 32 then
    let upper := UInt32.ofNat (word / 4096 * 4096)
    if opcode = 23 then return .auipc (regAt word 7) upper
    return .immediate (regAt word 7) 0 upper
  if (opcode = 19 ∨ opcode = 103) ∧ word < 2 ^ 32 then
    let imm := UInt32.ofNat (word / 2 ^ 20 % 2048) - (if word / 2 ^ 31 = 1 then 2048 else 0)
    if opcode = 19 ∧ funct3 = 6 then return .aluImm .or (regAt word 7) (regAt word 15) imm
    if opcode = 19 ∧ funct3 = 4 then return .aluImm .xor (regAt word 7) (regAt word 15) imm
    if opcode = 19 ∧ (funct3 = 3 ∨ funct3 = 7) then
      return .aluImm (if funct3 = 3 then .sltu else .and) (regAt word 7) (regAt word 15) imm
    guard (funct3 = 0)
    if opcode = 103 then return .jalr (regAt word 7) (regAt word 15) imm
    return .immediate (regAt word 7) (regAt word 15) imm
  if opcode = 111 then
    guard (word < 2 ^ 32)
    let low := word / 2 ^ 21 % 1024 * 2 + word / 2 ^ 20 % 2 * 2048
    let offset := UInt32.ofNat (low + word / 4096 % 256 * 4096)
    return .jal (regAt word 7) (offset - (if word / 2 ^ 31 = 1 then 0x100000 else 0))
  if word % 128 = 99 then
    let kind := word / 4096 % 8
    guard (word < 2 ^ 32 ∧ (kind = 0 ∨ kind = 1 ∨ 4 ≤ kind))
    let offset := word / 256 % 16 * 2 + word / 2 ^ 25 % 64 * 32 + word / 128 % 2 * 2048
    let signed := UInt32.ofNat offset - (if word / 2 ^ 31 = 1 then 4096 else 0)
    if kind < 2 then return .equality false (kind == 0) (regAt word 15) (regAt word 20) signed
    if kind < 6 then return .signedBranch (kind == 4) (regAt word 15) (regAt word 20) signed
    return .branch (kind == 6) (regAt word 15) (regAt word 20) signed
  guard (word % 128 = 51)
  let op ← match word / 2 ^ 25, word / 2 ^ 12 % 8 with
    | 0, 0 => some Op.add
    | 0, 1 => some Op.sll
    | 0, 5 => some Op.srl
    | 1, 0 => some Op.mul
    | 1, 3 => some Op.mulhu
    | 32, 0 => some Op.sub
    | 0, 3 => some Op.sltu
    | 0, 4 => some Op.xor
    | 0, 6 => some Op.or
    | 0, 7 => some Op.and
    | _, _ => none
  return .alu op (regAt word 7) (regAt word 15) (regAt word 20)

def decode16 (half : Nat) : Option Inst := do
  let src := regAt half 7
  if half / 4096 = 0 ∧ half % 4 = 2 then
    guard (src ≠ 0 ∧ regAt half 2 ≠ 0)
    return .cshift true src (regAt half 2)
  if half / 1024 = 32 ∧ half % 4 = 1 then
    guard (regAt half 2 ≠ 0)
    return .cshift false (regAt (8 + half / 128 % 8) 0) (regAt half 2)
  if (half / 8192 = 6 ∨ half / 8192 = 7) ∧ half % 4 = 1 then
    let low := half / 8 % 4 * 2 + half / 1024 % 4 * 8 + half / 4 % 2 * 32
    let offset := UInt32.ofNat (low + half / 32 % 4 * 64) - (if half / 4096 % 2 = 1 then 256 else 0)
    return .equality true (half / 8192 == 6) (regAt (8 + half / 128 % 8) 0) 0 offset
  if half / 8192 = 5 ∧ half % 4 = 1 then
    let low := half / 8 % 8 * 2 + half / 2048 % 2 * 16 + half / 4 % 2 * 32
    let mid := half / 128 % 2 * 64 + half / 64 % 2 * 128 + half / 512 % 4 * 256
    let offset := UInt32.ofNat (low + mid + half / 256 % 2 * 1024)
    return .jump (offset - (if half / 4096 % 2 = 1 then 2048 else 0))
  let kind := half / 8192
  if kind = 4 ∧ half / 1024 % 4 = 2 ∧ half % 4 = 1 then
    let imm := UInt32.ofNat (half / 4 % 32) - (if half / 4096 % 2 = 1 then 32 else 0)
    return .candi (regAt (8 + half / 128 % 8) 0) imm
  if (kind = 0 ∨ kind = 2 ∨ kind = 3) ∧ half % 4 = 1 then
    if kind = 3 ∧ src = 2 then
      let low := half / 64 % 2 * 16 + half / 4 % 2 * 32 + half / 32 % 2 * 64
      let imm := UInt32.ofNat (low + half / 8 % 4 * 128) -
        (if half / 4096 % 2 = 1 then 512 else 0)
      guard (imm ≠ 0)
      return .addi 2 imm
    let imm := UInt32.ofNat (half / 4 % 32) - (if half / 4096 % 2 = 1 then 32 else 0)
    guard (src ≠ 0)
    if kind = 2 then return .li src imm
    guard (imm ≠ 0)
    if kind = 3 then
      guard (src ≠ 2)
      return .li src (imm * 4096)
    return .addi src imm
  if half / 1024 = 35 ∧ half % 4 = 1 then
    let dst := regAt (8 + half / 128 % 8) 0
    let rhs := regAt (8 + half / 4 % 8) 0
    let op := match half / 32 % 4 with
      | 0 => Op.sub | 1 => .xor | 2 => .or | _ => .and
    return .compact op dst dst rhs
  if half / 4096 = 9 ∧ half % 4 = 2 then
    let rhs := regAt half 2
    guard (src ≠ 0 ∧ rhs ≠ 0)
    return .compact .add src src rhs
  guard (half / 4096 = 8 ∧ half % 4 = 2 ∧ src ≠ 0)
  if regAt half 2 ≠ 0 then return .compact .add src 0 (regAt half 2)
  return .jr src

def halfword (fetch : Fetch) (pc : UInt32) : Option Nat := do
  let low ← fetch pc
  let high ← fetch (pc + 1)
  return low.toNat + 256 * high.toNat

def fetchInst (fetch : Fetch) (pc : UInt32) : Option Inst := do
  guard (pc.toNat % 2 = 0)
  let low ← halfword fetch pc
  if low % 4 = 3 then
    let high ← halfword fetch (pc + 2)
    decode32 (low + 65536 * high)
  else decode16 low

def execute (state : State) (inst : Inst) : State :=
  match inst with
  | .alu op dst src1 src2 =>
    let next := state.write dst (op.eval (state.read src1) (state.read src2))
    { next with pc := state.pc + 4 }
  | .compact op dst src1 src2 =>
    let next := state.write dst (op.eval (state.read src1) (state.read src2))
    { next with pc := state.pc + 2 }
  | .li dst imm => { state.write dst imm with pc := state.pc + 2 }
  | .auipc dst imm => { state.write dst (state.pc + imm) with pc := state.pc + 4 }
  | .jal dst offset => { state.write dst (state.pc + 4) with pc := state.pc + offset }
  | .jalr dst src imm =>
    { state.write dst (state.pc + 4) with pc := (state.read src + imm) &&& 0xfffffffe }
  | .addi dst imm =>
    { state.write dst (state.read dst + imm) with pc := state.pc + 2 }
  | .immediate dst src imm =>
    { state.write dst (state.read src + imm) with pc := state.pc + 4 }
  | .srli dst src shamt =>
    { state.write dst (state.read src >>> UInt32.ofNat shamt.val) with pc := state.pc + 4 }
  | .slli dst src shamt =>
    { state.write dst (state.read src <<< UInt32.ofNat shamt.val) with pc := state.pc + 4 }
  | .cshift left dst shamt =>
    let amount := UInt32.ofNat shamt.val
    let value := if left then state.read dst <<< amount else state.read dst >>> amount
    { state.write dst value with pc := state.pc + 2 }
  | .aluImm op dst src imm =>
    { state.write dst (op.eval (state.read src) imm) with pc := state.pc + 4 }
  | .candi dst imm =>
    { state.write dst (state.read dst &&& imm) with pc := state.pc + 2 }
  | .jump offset => { state with pc := state.pc + offset }
  | .equality compressed onEqual src1 src2 offset =>
    let taken := decide (state.read src1 = state.read src2) == onEqual
    { state with pc := state.pc + (if taken then offset else if compressed then 2 else 4) }
  | .signedBranch onLess src1 src2 offset =>
    let taken := decide ((state.read src1).toInt32 < (state.read src2).toInt32) == onLess
    { state with pc := state.pc + (if taken then offset else 4) }
  | .branch onLess src1 src2 offset =>
    let taken := decide (state.read src1 < state.read src2) == onLess
    { state with pc := state.pc + (if taken then offset else 4) }
  | .jr src => { state with pc := state.read src &&& 0xfffffffe }

def step (fetch : Fetch) (state : State) : Option State :=
  (fetchInst fetch state.pc).map (execute state)

def run (fetch : Fetch) : Nat → State → Option State
  | 0, state => some state
  | fuel + 1, state => (step fetch state).bind (run fetch fuel)

theorem run_next {fetch : Fetch} {state : State} {inst : Inst} {fuel : Nat}
    (decoded : fetchInst fetch state.pc = some inst) :
    run fetch (fuel + 1) state = run fetch fuel (execute state inst) := by
  simp [run, step, decoded]

def Reaches (fetch : Fetch) (steps : Nat) (state : State) (post : State → Prop) : Prop :=
  ∃ final, run fetch steps state = some final ∧ post final

theorem advance {fetch : Fetch} {state : State} {fuel : Nat} {post : State → Prop}
    (inst : Inst) (decoded : fetchInst fetch state.pc = some inst)
    (rest : Reaches fetch fuel (execute state inst) post) : Reaches fetch (fuel + 1) state post := by
  unfold Reaches
  rw [run_next decoded]
  exact rest

theorem branch_step {fetch : Fetch} {state : State} {fuel : Nat} {post : State → Prop}
    (onLess : Bool) (src1 src2 : Reg) (offset : UInt32) (less : Bool)
    (decoded : fetchInst fetch state.pc = some (.branch onLess src1 src2 offset))
    (cmp : decide (state.read src1 < state.read src2) = less)
    (rest : Reaches fetch fuel { state with pc := state.pc + (if less == onLess then offset else 4) } post) :
    Reaches fetch (fuel + 1) state post := by
  apply advance _ decoded
  simpa only [execute, cmp] using rest

theorem signedBranch_step {fetch : Fetch} {state : State} {fuel : Nat} {post : State → Prop}
    (onLess : Bool) (src1 src2 : Reg) (offset : UInt32) (less : Bool)
    (decoded : fetchInst fetch state.pc = some (.signedBranch onLess src1 src2 offset))
    (cmp : decide ((state.read src1).toInt32 < (state.read src2).toInt32) = less)
    (rest : Reaches fetch fuel { state with pc := state.pc + (if less == onLess then offset else 4) } post) :
    Reaches fetch (fuel + 1) state post := by
  apply advance _ decoded
  simpa only [execute, cmp] using rest

theorem equality_step {fetch : Fetch} {state : State} {fuel : Nat} {post : State → Prop}
    (compressed onEqual : Bool) (src1 src2 : Reg) (offset : UInt32) (equal : Bool)
    (decoded : fetchInst fetch state.pc = some (.equality compressed onEqual src1 src2 offset))
    (cmp : decide (state.read src1 = state.read src2) = equal)
    (rest : Reaches fetch fuel { state with pc := state.pc +
      (if equal == onEqual then offset else if compressed then 2 else 4) } post) :
    Reaches fetch (fuel + 1) state post := by
  apply advance _ decoded
  simpa only [execute, cmp] using rest

theorem run_append {fetch : Fetch} {start middle : State} {first : Nat}
    (ran : run fetch first start = some middle) (second : Nat) :
    run fetch (first + second) start = run fetch second middle := by
  induction first generalizing start with
  | zero => simp [run] at ran; simp [ran]
  | succ first ih =>
    rw [Nat.succ_add, run]
    rw [run] at ran
    cases next : step fetch start <;> simp [next] at ran ⊢
    exact ih ran

def Loaded (fetch : Fetch) (pc : UInt32) : List UInt8 → Prop
  | [] => True
  | first :: rest => fetch pc = some first ∧ Loaded fetch (pc + 1) rest

def Returns (fetch : Fetch) (steps : Nat) (state : State) (value : UInt32) : Prop :=
  ∃ final, run fetch steps state = some final ∧ final.pc = state.read 1 &&& 0xfffffffe ∧
    final.read 10 = value ∧ ∀ reg, reg ≠ 10 → final.read reg = state.read reg

theorem alu_return {fetch : Fetch} {state : State} {op : Op} {src1 src2 : Reg}
    (first : fetchInst fetch state.pc = some (.alu op 10 src1 src2))
    (second : fetchInst fetch (state.pc + 4) = some (.jr 1)) :
    Returns fetch 2 state (op.eval (state.read src1) (state.read src2)) := by
  let next := state.write 10 (op.eval (state.read src1) (state.read src2))
  refine ⟨{ next with pc := next.read 1 &&& 0xfffffffe }, ?_, ?_, ?_, ?_⟩
  · simp [run, step, execute, first, second, next, State.read, State.write]
  · simp [next, State.read, State.write]
  · simp [next, State.read, State.write]
  · intro reg different
    simp [next, State.read, State.write, different]

structure Code where
  lo0 : UInt8
  lo1 : UInt8
  hi0 : UInt8
  hi1 : UInt8
  ret0 : UInt8
  ret1 : UInt8

def Code.bytes (code : Code) := [code.lo0, code.lo1, code.hi0, code.hi1, code.ret0, code.ret1]

def Valid (code : Code) (op : Op) (src1 src2 : Reg) : Prop :=
  let low := code.lo0.toNat + 256 * code.lo1.toNat
  let high := code.hi0.toNat + 256 * code.hi1.toNat
  let ret := code.ret0.toNat + 256 * code.ret1.toNat
  low % 4 = 3 ∧ decode32 (low + 65536 * high) = some (.alu op 10 src1 src2) ∧
    ret % 4 ≠ 3 ∧ decode16 ret = some (.jr 1)

instance (code : Code) (op : Op) (src1 src2 : Reg) : Decidable (Valid code op src1 src2) := by
  unfold Valid
  infer_instance

theorem validate {code : Code} {op : Op} {src1 src2 : Reg} (valid : Valid code op src1 src2)
    (fetch : Fetch) (state : State) (aligned : state.pc.toNat % 2 = 0)
    (loaded : Loaded fetch state.pc code.bytes) :
    Returns fetch 2 state (op.eval (state.read src1) (state.read src2)) := by
  obtain ⟨wide, first, narrow, second⟩ := valid
  simp only [Code.bytes, Loaded, UInt32.add_assoc, UInt32.reduceAdd] at loaded
  obtain ⟨lo0, lo1, hi0, hi1, ret0, ret1, _⟩ := loaded
  have next : (state.pc.toNat + 4) % 2 = 0 := by omega
  apply alu_return
  · simp [fetchInst, aligned, halfword, lo0, lo1, hi0, hi1, UInt32.add_assoc, wide, first]
    rfl
  · simp [fetchInst, next, halfword, ret0, ret1, UInt32.add_assoc, narrow, second]
    rfl

end LeanNative.RV32Leaf
