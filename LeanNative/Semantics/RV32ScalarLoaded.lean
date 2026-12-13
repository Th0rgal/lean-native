import LeanNative.Semantics.RV32Scalar

set_option autoImplicit false

namespace LeanNative.RV32Scalar

open RV32Leaf RV32Memory

private theorem loaded_byte {fetch : Fetch} {pc : UInt32} {bytes : List UInt8}
    (loaded : Loaded fetch pc bytes) {i : Nat} {b : UInt8} (found : bytes[i]? = some b) :
    fetch (pc + UInt32.ofNat i) = some b := by
  induction bytes generalizing pc i with
  | nil => simp at found
  | cons head tail ih =>
    cases i with
    | zero => simp_all [Loaded]
    | succ i =>
      have h := ih loaded.2 (i := i) (by simpa using found)
      rw [show pc + UInt32.ofNat (i + 1) = pc + 1 + UInt32.ofNat i by
        rw [UInt32.ofNat_add, UInt32.add_comm (UInt32.ofNat i), UInt32.add_assoc]
        rfl]
      exact h

theorem loaded_iff_bytes {fetch : Fetch} {pc : UInt32} {bytes : List UInt8} :
    Loaded fetch pc bytes ↔ ∀ index byte, bytes[index]? = some byte →
      fetch (pc + UInt32.ofNat index) = some byte := by
  refine ⟨fun loaded _ _ found => loaded_byte loaded found, ?_⟩
  induction bytes generalizing pc with
  | nil => exact fun _ => trivial
  | cons head tail ih =>
    intro mapped
    refine ⟨by simpa using mapped 0 head rfl, ih ?_⟩
    intro index byte found
    have next := mapped (index + 1) byte (by simpa using found)
    rw [UInt32.ofNat_add, UInt32.add_comm (UInt32.ofNat index), ← UInt32.add_assoc] at next
    exact next

theorem image_loaded {pc : UInt32} {bytes : List UInt8} (fits : pc.toNat + bytes.length ≤ 2^32) :
    Loaded (image pc bytes) pc bytes := by
  apply loaded_iff_bytes.mpr
  intro index byte found
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp found
  have size : index < UInt32.size := by change index < 2^32; omega
  unfold image
  rw [UInt32.add_comm, UInt32.add_sub_cancel]
  have index_eq : (UInt32.ofNat index).toNat = index := UInt32.toNat_ofNat_of_lt size
  rwa [index_eq]

private abbrev Extends (src dst : Fetch) :=
  ∀ addr b, src addr = some b → dst addr = some b

private theorem halfword_ext {src dst : Fetch} (ext : Extends src dst) {pc : UInt32} {n : Nat}
    (h : halfword src pc = some n) : halfword dst pc = some n := by
  cases a : src pc <;> cases b : src (pc + 1) <;> simp [halfword, a, b] at h
  simp [halfword, ext _ _ a, ext _ _ b, h]

private theorem inst_ext {src dst : Fetch} (ext : Extends src dst) {pc : UInt32} {inst : Inst}
    (h : fetchInst src pc = some inst) : fetchInst dst pc = some inst := by
  by_cases aligned : pc.toNat % 2 = 0
  case neg => simp [fetchInst, aligned, guard, failure, Alternative.failure, Option.bind] at h
  simp [fetchInst, aligned] at h ⊢
  cases low : halfword src pc <;> simp [low] at h
  rw [halfword_ext ext low]
  simp only [Option.bind_some]
  split at h
  · rename_i full
    cases high : halfword src (pc + 2) <;> simp [high] at h
    simp [full, halfword_ext ext high, h]
  · rename_i short
    simp [short, h]

private theorem run_ext {src dst : Fetch} (ext : Extends src dst) {fuel : Nat} {s t : State}
    (ran : RV32Leaf.run src fuel s = some t) : RV32Leaf.run dst fuel s = some t := by
  induction fuel generalizing s with
  | zero => exact ran
  | succ fuel ih =>
    cases decoded : fetchInst src s.pc with
    | none => simp [RV32Leaf.run, RV32Leaf.step, decoded] at ran
    | some inst => exact (run_next (inst_ext ext decoded)).trans (ih ((run_next decoded).symm.trans ran))

private theorem denied_step (fetch : Fetch) (s : Machine) :
    RV32Memory.step fetch (fun _ => false) s =
      (RV32Leaf.step fetch s.cpu).map (fun cpu => ⟨cpu, s.data⟩) := by
  unfold RV32Memory.step
  cases RV32Leaf.step fetch s.cpu <;> simp
  cases storeAt fetch s.cpu.pc <;> simp [guard]
  cases stackAt fetch s.cpu.pc <;> simp [wordAllowed]
  cases loadAt fetch s.cpu.pc <;> simp

private theorem denied_run {fetch : Fetch} {fuel : Nat} {s t : Machine}
    (ran : RV32Memory.run fetch (fun _ => false) fuel s = some t) :
    RV32Leaf.run fetch fuel s.cpu = some t.cpu := by
  induction fuel generalizing s with
  | zero => cases Option.some.inj ran; rfl
  | succ fuel ih =>
    rw [RV32Memory.run, denied_step] at ran
    cases next : RV32Leaf.step fetch s.cpu <;> simp [next] at ran
    simpa [RV32Leaf.run, next] using ih ran

private theorem image_ext {pc : UInt32} {bytes : List UInt8} {fetch : Fetch}
    (loaded : Loaded fetch pc bytes) : Extends (image pc bytes) fetch := by
  intro addr byte found
  have h := loaded_byte loaded (i := (addr - pc).toNat) found
  rw [UInt32.ofNat_toNat, UInt32.add_comm, UInt32.sub_add_cancel] at h
  exact h

theorem halfword_loaded {pc entry : UInt32} {bytes : List UInt8} {fetch : Fetch} {value : Nat}
    (loaded : Loaded fetch pc bytes) (found : halfword (image pc bytes) entry = some value) :
    halfword fetch entry = some value := halfword_ext (image_ext loaded) found

theorem fetch_loaded {pc entry : UInt32} {bytes : List UInt8} {fetch : Fetch} {inst : Inst}
    (loaded : Loaded fetch pc bytes) (found : fetchInst (image pc bytes) entry = some inst) :
    fetchInst fetch entry = some inst := inst_ext (image_ext loaded) found

theorem run_loaded {pc : UInt32} {bytes : List UInt8} {fetch : Fetch} {steps : Nat}
    {start final : State} {data : Bytes} (loaded : Loaded fetch pc bytes)
    (ran : RV32Memory.run (image pc bytes) (fun _ => false) steps ⟨start, data⟩ = some ⟨final, data⟩)
    (allowed : Writable) : RV32Memory.run fetch allowed steps ⟨start, data⟩ = some ⟨final, data⟩ :=
  lift_run (run_ext (image_ext loaded) (denied_run ran)) allowed data

private theorem prefix_decode {fetch : Fetch} {start final : State} {steps index : Nat}
    (ran : RV32Leaf.run fetch steps start = some final) (earlier : index < steps) :
    ∃ middle inst, RV32Leaf.run fetch index start = some middle ∧
      fetchInst fetch middle.pc = some inst := by
  induction index generalizing steps start with
  | zero =>
    cases steps with
    | zero => exact False.elim (Nat.not_lt_zero _ earlier)
    | succ steps =>
      cases decoded : fetchInst fetch start.pc with
      | none => simp [RV32Leaf.run, RV32Leaf.step, decoded] at ran
      | some inst => exact ⟨start, inst, rfl, decoded⟩
  | succ index ih =>
    cases steps with
    | zero => exact False.elim (Nat.not_lt_zero _ earlier)
    | succ steps =>
      cases decoded : fetchInst fetch start.pc with
      | none => simp [RV32Leaf.run, RV32Leaf.step, decoded] at ran
      | some inst =>
        rw [run_next decoded] at ran ⊢
        exact ih ran (Nat.lt_of_succ_lt_succ earlier)

theorem prefix_loaded {pc : UInt32} {bytes : List UInt8} {fetch : Fetch} {steps index : Nat}
    {start final : State} {data : Bytes} (loaded : Loaded fetch pc bytes)
    (ran : RV32Memory.run (image pc bytes) (fun _ => false) steps ⟨start, data⟩ = some ⟨final, data⟩)
    (earlier : index < steps) (allowed : Writable) :
    ∃ middle inst, RV32Memory.run fetch allowed index ⟨start, data⟩ = some ⟨middle, data⟩ ∧
      fetchInst (image pc bytes) middle.pc = some inst ∧ fetchInst fetch middle.pc = some inst := by
  obtain ⟨middle, inst, prefixRun, decoded⟩ := prefix_decode (denied_run ran) earlier
  exact ⟨middle, inst, lift_run (run_ext (image_ext loaded) prefixRun) allowed data,
    decoded, fetch_loaded loaded decoded⟩

theorem Refines.loaded {pc entry : UInt32} {bytes : List UInt8} {result : (Reg → UInt32) → UInt32}
    (impl : Refines (image pc bytes) entry result) {fetch : Fetch} (loaded : Loaded fetch pc bytes) :
    Refines fetch entry result := by
  obtain ⟨steps, positive, runs⟩ := impl
  refine ⟨steps, positive, ?_⟩
  intro regs allowed data
  obtain ⟨final, ran, post⟩ := runs regs (fun _ => false) data
  exact ⟨final, run_loaded loaded ran allowed, post⟩

theorem Implements.loaded {pc : UInt32} {bytes : List UInt8} {fn : UInt32 → UInt32 → UInt32}
    (impl : Implements pc bytes fn) {fetch : Fetch} (loaded : Loaded fetch pc bytes) :
    Refines fetch pc (fun regs => fn (regs 10) (regs 11)) :=
  Refines.loaded impl loaded

end LeanNative.RV32Scalar
