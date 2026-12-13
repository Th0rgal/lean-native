import LeanNative.Semantics.RV32Buffers
import LeanNative.Semantics.RV32ReadLoaded
import LeanNative.Semantics.RV32ChecksumOffsets
import LeanNative.Semantics.RV32MemoryLoaded

set_option autoImplicit false

namespace LeanNative.RV32Checksum

open RV32Leaf RV32Memory RV32Scalar

abbrev Kernel (last : Nat) := (src : ByteArray) → last < src.size → UInt32

def byte (src : ByteArray) (index : Nat) := (src.data[index]?.getD 0).toUInt32

def Sums (last : Nat) (fn : Kernel last) : Prop :=
  ∀ src hs, fn src hs = evalOffsets (byte src) (List.range (last + 1))

abbrev Symbols := Reg → Option (List Nat)

def put (symbols : Symbols) (dst : Reg) (indices : List Nat) : Symbols :=
  fun reg => if reg = dst then some indices else symbols reg

structure Tracks (initial current : State) (read : Nat → UInt32) (symbols : Symbols) : Prop where
  original : ∀ reg, symbols reg = none → current.read reg = initial.read reg
  known : ∀ reg indices, symbols reg = some indices → current.read reg = evalOffsets read indices
  saved : ∀ reg, temporary reg = false → symbols reg = none

theorem Tracks.start (initial : State) (read : Nat → UInt32) :
    Tracks initial initial read (fun _ => none) :=
  ⟨fun _ _ => rfl, fun _ _ impossible => by contradiction, fun _ _ => rfl⟩

theorem Tracks.write {initial current : State} {read : Nat → UInt32} {symbols : Symbols}
    (tracks : Tracks initial current read symbols) {dst : Reg} (scratch : temporary dst = true)
    {value : UInt32} {indices : List Nat} (same : value = evalOffsets read indices) :
    Tracks initial {current.write dst value with pc := current.pc + 4} read (put symbols dst indices) := by
  have nonzero : dst ≠ 0 := by intro eq; subst dst; contradiction
  constructor
  · intro reg unchanged
    by_cases hit : reg = dst
    · simp [put, hit] at unchanged
    · simpa [State.read, State.write, hit] using tracks.original reg (by simpa [put, hit] using unchanged)
  · intro reg offsets found
    by_cases hit : reg = dst
    · subst reg
      simp [put] at found
      subst offsets
      simp [State.read, State.write, nonzero, same]
    · simpa [State.read, State.write, hit] using tracks.known reg offsets (by simpa [put, hit] using found)
  · intro reg keep
    have miss : reg ≠ dst := by intro eq; subst reg; simp [scratch] at keep
    simp [put, miss, tracks.saved reg keep]

variable {base : UInt32} {bytes : List UInt8} {fetch : Fetch} {initial current : State}
  {read : Nat → UInt32} {symbols : Symbols} {data : Bytes} {readable writable : Writable}

def Progress (fetch : Fetch) (readable writable : Writable) (initial current : State)
    (data : Bytes) (read : Nat → UInt32) (next : Symbols) : Prop :=
  ∃ after : State, RV32Permissions.step fetch readable writable ⟨current, data⟩ = some ⟨after, data⟩ ∧
    after.pc = current.pc + 4 ∧ Tracks initial after read next

theorem xor_step (loaded : Loaded fetch base bytes) (tracks : Tracks initial current read symbols)
    {dst left right : Reg} {first second : List Nat}
    (decoded : fetchInst (image base bytes) current.pc = some (.alu .xor dst left right))
    (scratch : temporary dst = true) (lhs : symbols left = some first) (rhs : symbols right = some second) :
    Progress fetch readable writable initial current data read (put symbols dst (first ++ second)) := by
  refine ⟨execute current (.alu .xor dst left right), ?_, rfl, tracks.write scratch ?_⟩
  · simp [RV32Permissions.step, RV32Leaf.step, fetch_loaded loaded decoded]
  · simp only [Op.eval, tracks.known left first lhs, tracks.known right second rhs, eval_append]

def Returns (fetch : Fetch) (readable writable : Writable) (initial current : State)
    (data : Bytes) (steps : Nat) (result : UInt32) : Prop :=
  ∃ final : State, RV32Permissions.run fetch readable writable steps ⟨current, data⟩ = some ⟨final, data⟩ ∧
    final.pc = initial.read 1 ∧ final.read 10 = result ∧
    ∀ reg, temporary reg = false → final.read reg = initial.read reg

theorem return_step (loaded : Loaded fetch base bytes) (tracks : Tracks initial current read symbols)
    (link : aligned false (initial.read 1)) {indices : List Nat} {count : Nat}
    (decoded : fetchInst (image base bytes) current.pc = some (.jalr 0 1 0))
    (result : symbols 10 = some indices) (complete : covers indices count = true) :
    Returns fetch readable writable initial current data 1 (evalOffsets read (List.range count)) := by
  refine ⟨execute current (.jalr 0 1 0), ?_, ?_, ?_, ?_⟩
  · simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, fetch_loaded loaded decoded]
  · simp [execute, State.write, tracks.original 1 (tracks.saved 1 (by decide)), aligned_mask link]
  · simpa [execute, State.write, State.read] using (tracks.known 10 indices result).trans (covers_correct read complete)
  · intro reg keep
    simpa [execute, State.write, State.read] using tracks.original reg (tracks.saved reg keep)

def scan (code : Fetch) (count : Nat) : Nat → UInt32 → Symbols → Bool
  | 0, here, symbols =>
    decide (fetchInst code here = some (.jalr 0 1 0)) &&
      match symbols 10 with
      | some indices => covers indices count
      | none => false
  | fuel + 1, here, symbols =>
    match fetchInst code here with
    | some (.alu .xor dst left right) =>
      match symbols left, symbols right with
      | some first, some second =>
        temporary dst && scan code count fuel (here + 4) (put symbols dst (first ++ second))
      | _, _ => false
    | _ =>
      match loadAt code here with
      | none => false
      | some op =>
        RV32ReadLoaded.check code here ⟨10, op.dst, op.displacement⟩ &&
        temporary op.dst && decide (symbols 10 = none ∧ op.displacement.toNat < count) &&
        scan code count fuel (here + 4) (put symbols op.dst [op.displacement.toNat])

def checkImage (base : UInt32) (bytes : List UInt8) (last : Nat) : Bool :=
  decide (base.toNat % 4 = 0 ∧ bytes.length = (last + 1) * 8 ∧ base.toNat + bytes.length ≤ 2^32) &&
    widthCheck false bytes && scan (image base bytes) (last + 1) (last * 2 + 1) base (fun _ => none)

structure Input (initial : State) (data : Bytes) (readable : Writable)
    (read : Nat → UInt32) (count : Nat) : Prop where
  access : ∀ index < count, readable (RV32CopyRange.addr (initial.read 10) index) = true
  contents : ∀ index < count, (data (RV32CopyRange.addr (initial.read 10) index)).toUInt32 = read index

theorem load_step (loaded : Loaded fetch base bytes) (tracks : Tracks initial current read symbols)
    {count : Nat} (input : Input initial data readable read count) {dst : Reg} {offset : UInt32}
    (decoded : RV32ReadLoaded.check (image base bytes) current.pc ⟨10, dst, offset⟩ = true)
    (scratch : temporary dst = true) (pointer : symbols 10 = none) (inside : offset.toNat < count) :
    Progress fetch readable writable initial current data read (put symbols dst [offset.toNat]) := by
  have address : Load.address ⟨10, dst, offset⟩ current = RV32CopyRange.addr (initial.read 10) offset.toNat := by
    simp [Load.address, RV32CopyRange.addr, tracks.original 10 pointer]
  refine ⟨(readByte ⟨current, data⟩ ⟨10, dst, offset⟩).cpu,
    RV32ReadLoaded.step_loaded loaded decoded (by rw [address]; exact input.access _ inside),
    rfl, tracks.write scratch ?_⟩
  simp [address, evalOffsets, input.contents _ inside]

theorem scan_correct (loaded : Loaded fetch base bytes) (tracks : Tracks initial current read symbols)
    {count fuel : Nat} (input : Input initial data readable read count) (link : aligned false (initial.read 1))
    (valid : scan (image base bytes) count fuel current.pc symbols = true) :
    Returns fetch readable writable initial current data (fuel + 1) (evalOffsets read (List.range count)) := by
  induction fuel generalizing current symbols with
  | zero =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨decoded, complete⟩ := valid
    split at complete
    · exact return_step loaded tracks link decoded (by assumption) complete
    · contradiction
  | succ fuel ih =>
    suffices ∃ next, Progress fetch readable writable initial current data read next ∧
        scan (image base bytes) count fuel (current.pc + 4) next = true by
      obtain ⟨next, ⟨after, stepped, advanced, invariant⟩, tail⟩ := this
      rw [← advanced] at tail
      obtain ⟨final, ran, post⟩ := ih invariant tail
      exact ⟨final, by rw [RV32Permissions.run, stepped, Option.bind_some]; exact ran, post⟩
    rw [scan] at valid
    split at valid
    · split at valid
      · obtain ⟨scratch, tail⟩ := Bool.and_eq_true_iff.mp valid
        exact ⟨_, xor_step loaded tracks (by assumption) scratch (by assumption) (by assumption), tail⟩
      · contradiction
    · split at valid
      · contradiction
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
        obtain ⟨⟨⟨decoded, scratch⟩, pointer, inside⟩, tail⟩ := valid
        exact ⟨_, load_step loaded tracks input decoded scratch pointer inside, tail⟩

structure PrefixRep (data : Bytes) (pointer : UInt32) (src : ByteArray) (last : Nat) : Prop where
  fits : pointer.toNat + (last + 1) ≤ 2^32
  byte : ∀ index ≤ last, src.data[index]? = some (data (RV32CopyRange.addr pointer index))

structure Placed (pc : UInt32) (code : List UInt8) (last : Nat) (fn : Kernel last) : Prop where
  sums : Sums last fn
  entry : pc.toNat % 4 = 0
  extent : code.length = (last + 1) * 8
  fits : pc.toNat + code.length ≤ 2^32
  widths : widthCheck false code = true
  witness : Loaded (image pc code) pc code
  prefixExecution : ∀ fetch, Loaded fetch pc code → ∀ initial : State, initial.pc = pc →
    aligned false (initial.read 1) → ∀ data readable writable src hs,
      PrefixRep data (initial.read 10) src last →
      (∀ index ≤ last, readable (RV32CopyRange.addr (initial.read 10) index) = true) →
      Returns fetch readable writable initial initial data ((last + 1) * 2) (fn src hs)

theorem source_correct {last : Nat} {fn : Kernel last} (spec : Sums last fn)
    (valid : checkImage base bytes last = true) : Placed base bytes last fn := by
  simp only [checkImage, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨entry, extent, fits⟩, widths⟩, checked⟩ := valid
  refine ⟨spec, entry, extent, fits, widths, image_loaded fits, ?_⟩
  intro fetch mapped initial start link data readable writable src hs represents access
  subst base
  have input : Input initial data readable (byte src) (last + 1) := by
    refine ⟨fun index inside => access index (Nat.le_of_lt_succ inside), ?_⟩
    intro index inside
    simp [byte, represents.byte index (by omega)]
  rw [spec, show (last + 1) * 2 = last * 2 + 1 + 1 by omega]
  exact scan_correct mapped (Tracks.start initial _) input link checked

theorem Placed.execution {last : Nat} {fn : Kernel last} (placed : Placed base bytes last fn)
    (fetch : Fetch) (mapped : Loaded fetch base bytes) (initial : State) (start : initial.pc = base)
    (link : aligned false (initial.read 1)) (data : Bytes) (readable writable : Writable)
    (src : ByteArray) (hs : last < src.size) (represents : RV32Buffers.Represents data (initial.read 10) src)
    (access : ∀ index ≤ last, readable (RV32CopyRange.addr (initial.read 10) index) = true) :
    Returns fetch readable writable initial initial data ((last + 1) * 2) (fn src hs) := by
  apply placed.prefixExecution fetch mapped initial start link data readable writable src hs _ access
  exact ⟨by have fits := represents.fits; omega, fun index bound => represents.byte index (by omega)⟩

theorem Placed.firstExit {last : Nat} {fn : Kernel last} (placed : Placed base bytes last fn)
    (mapped : Loaded fetch base bytes) (start : initial.pc = base)
    (link : aligned false (initial.read 1)) (external : image base bytes (initial.read 1) = none)
    {src : ByteArray} (hs : last < src.size) (represents : RV32Buffers.Represents data (initial.read 10) src)
    (access : ∀ index ≤ last, readable (RV32CopyRange.addr (initial.read 10) index) = true) :
    ∃ final : State, RV32Permissions.FirstExit fetch base bytes readable writable ((last + 1) * 2)
      ⟨initial, data⟩ ⟨final, data⟩ ∧ final.read 10 = fn src hs ∧
      ∀ reg, temporary reg = false → final.read reg = initial.read reg := by
  obtain ⟨final, ran, ret, value, saved⟩ := placed.execution _ placed.witness initial start link
    data readable writable src hs represents access
  exact ⟨final, RV32Permissions.firstExit mapped ran ret external, value, saved⟩

end LeanNative.RV32Checksum
