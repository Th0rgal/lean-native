import LeanNative.SPIRV.Syntax
import LeanNative.SPIRV.Binary
import LeanNative.SPIRV.Eval

/-!
# `LeanNative.SPIRV.Proofs` - Codec, validator, SIMT-evaluator and math semantics theorems

Proofs over the binary SPIR-V 1.5 compute codec (`LeanNative.SPIRV.Binary`) and the SIMT
evaluator (`LeanNative.SPIRV.Eval`): instruction-codec round trips, module decode/encode agreement,
header-predicate agreement between the evaluator and the validator, an exact `i32` vector-add
evaluator witness on concrete launches with a mutant refutation, and refutation of the codec
mutants (bad magic, zero word count, duplicate result ids). Every theorem depends only on the
pure kernel axioms and every `decide` check is a kernel reduction (no `native_decide`).
-/

namespace LeanNative.SPIRV

/-! ## 1. Instruction decoding appends through a proven prefix -/

theorem decodeInstrNonEmpty_append (w0 : UInt32) (ws L : List UInt32) (i : SPIRVInstr) (op : SPIRVOpcode)
    (h : decodeInstrNonEmpty w0 ws = some (i, []))
    (hof : SPIRVOpcode.ofWord? (w0 &&& 0xFFFF) = some op) :
    decodeInstrNonEmpty w0 (ws ++ L) = some (i, L) := by
  unfold decodeInstrNonEmpty at h ⊢
  rw [hof] at h ⊢
  dsimp only at h ⊢
  by_cases h0 : ((w0 >>> 16).toNat == 0) = true
  · rw [ite_eq_left h0] at h; simp at h
  · rw [ite_eq_right h0] at h ⊢
    by_cases h1 : ((w0 >>> 16).toNat == 1) = true
    · rw [ite_eq_left h1] at h ⊢
      have hp : ({ op := op }, ws) = (i, []) := Option.some.inj h
      obtain ⟨hi, hws⟩ := Prod.mk.inj hp
      subst hws; subst hi; rfl
    · rw [ite_eq_right h1] at h ⊢
      by_cases h2 : decide (ws.length < (w0 >>> 16).toNat - 1) = true
      · rw [ite_eq_left h2] at h; simp at h
      · rw [ite_eq_right h2] at h
        by_cases h3 : ((List.take ((w0 >>> 16).toNat - 1) ws).length == (w0 >>> 16).toNat - 1) = true
        · rw [ite_eq_left h3] at h
          have hp : ({ op := op, words := List.take ((w0 >>> 16).toNat - 1) ws },
              List.drop ((w0 >>> 16).toNat - 1) ws) = (i, []) := Option.some.inj h
          obtain ⟨hi, hdrop⟩ := Prod.mk.inj hp
          subst hi
          have hdrop' : List.drop ((w0 >>> 16).toNat - 1) ws = [] := hdrop
          have hk' : ws.length ≤ (w0 >>> 16).toNat - 1 := List.drop_eq_nil_iff.mp hdrop'
          have hk : (w0 >>> 16).toNat - 1 ≤ ws.length := by
            have h3' : (List.take ((w0 >>> 16).toNat - 1) ws).length = (w0 >>> 16).toNat - 1 := by simpa using h3
            rw [List.length_take] at h3'
            omega
          rw [List.drop_append_of_le_length hk, hdrop']
          simp only [beq_iff_eq] at h3
          rw [List.take_append_of_le_length hk, h3]
          have hgt : ¬ decide (((ws ++ L).length) < (w0 >>> 16).toNat - 1) = true := by
            rw [List.length_append]; simp only [decide_eq_true_eq]; omega
          rw [ite_eq_right hgt]
          simp
        · rw [ite_eq_right h3] at h; simp at h

theorem decodeInstr_append_of_decodeInstr (i : SPIRVInstr) (L : List UInt32)
    (h : decodeInstr (encodeInstr i) = some (i, [])) :
    decodeInstr (encodeInstr i ++ L) = some (i, L) := by
  have hne : encodeInstr i ≠ [] := by unfold encodeInstr; simp
  cases hw : encodeInstr i with
  | nil => exact absurd hw hne
  | cons w0 ws =>
    rw [hw] at h
    have h1 : decodeInstrNonEmpty w0 ws = some (i, []) := by
      simpa only [decodeInstr_cons, hw] using h
    cases hof : SPIRVOpcode.ofWord? (w0 &&& 0xFFFF) with
    | none =>
      unfold decodeInstrNonEmpty at h1
      rw [hof] at h1; simp at h1
    | some op =>
      show decodeInstr (w0 :: (ws ++ L)) = some (i, L)
      rw [decodeInstr_cons]
      exact decodeInstrNonEmpty_append w0 ws L i op h1 hof

/-! ## 2. Instruction-list and module codec round trips -/

theorem decodeInstrs_encodeInstrs_aux : ∀ (fuel : Nat) (is : List SPIRVInstr),
    is.length ≤ fuel →
    (∀ i ∈ is, decodeInstr (encodeInstr i) = some (i, [])) →
    decodeInstrs fuel (encodeInstrs is) = some is
  | 0, [], _, _ => by unfold decodeInstrs encodeInstrs; rfl
  | 0, _ :: _, hlen, _ => by simp at hlen
  | _ + 1, [], _, _ => by unfold decodeInstrs encodeInstrs; rfl
  | fuel + 1, i :: is, hlen, hdec => by
    have hflat : encodeInstrs (i :: is) = encodeInstr i ++ encodeInstrs is := by
      unfold encodeInstrs; simp
    rw [hflat]
    have hne : encodeInstr i ++ encodeInstrs is ≠ [] := by
      have hne' : encodeInstr i ≠ [] := by unfold encodeInstr; simp
      simp [hne']
    cases hs : encodeInstr i ++ encodeInstrs is with
    | nil => exact absurd hs hne
    | cons w rest =>
      rw [show decodeInstrs (fuel + 1) (w :: rest) =
        (match decodeInstr (w :: rest) with
          | none => none
          | some (i, rest) =>
            match decodeInstrs fuel rest with
            | none => none
            | some is => some (i :: is)) from rfl]
      have hstep : decodeInstr (w :: rest) = some (i, encodeInstrs is) := by
        rw [← hs]
        exact decodeInstr_append_of_decodeInstr i (encodeInstrs is) (hdec i (by simp))
      rw [hstep]
      dsimp only
      rw [decodeInstrs_encodeInstrs_aux fuel is (by simp at hlen; omega)
        (fun j hj => hdec j (by simp [hj]))]

theorem decodeInstrsAll_encodeInstrs (is : List SPIRVInstr)
    (hdec : ∀ i ∈ is, decodeInstr (encodeInstr i) = some (i, [])) :
    decodeInstrsAll (encodeInstrs is) = some is := by
  have hlen : (encodeInstrs is).length = (is.map (fun i => (encodeInstr i).length)).sum := by
    unfold encodeInstrs
    rw [List.length_flatMap]
  have hge : is.length ≤ (encodeInstrs is).length := by
    rw [hlen]
    clear hlen
    induction is with
    | nil => simp
    | cons i is ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hpos : 0 < (encodeInstr i).length := by
        unfold encodeInstr
        simp
      have := Nat.add_le_add_right (ih (fun j hj => hdec j (by simp [hj]))) 1
      simp at this
      omega
  unfold decodeInstrsAll
  exact decodeInstrs_encodeInstrs_aux _ is hge hdec

/-! ## 3. Header predicate agreement and module codec on a compute module -/

/-- A module whose header is not a SPIR-V 1.5 preamble is rejected by the evaluator before any
    invocation runs. -/
theorem evalSPIRVKernel_badHeader (m : SPIRVModule) (launch : SPIRVLaunch)
    (h : checkSPIRVHeader m.header = false) :
    evalSPIRVKernel m launch = .error (.badHeader "header is not a SPIR-V 1.5 preamble") := by
  unfold evalSPIRVKernel
  simp [h]

/-- A module with no `OpFunction` and no `OpEntryPoint` is rejected as `noEntryPoint`. -/
theorem evalSPIRVKernel_noEntryPoint (m : SPIRVModule) (launch : SPIRVLaunch)
    (hfn : m.instrs.find? (fun i => i.op == .opFunction) = none)
    (hep : m.instrs.find? (fun i => i.op == .opEntryPoint) = none)
    (hh : checkSPIRVHeader m.header = true) :
    evalSPIRVKernel m launch = .error .noEntryPoint := by
  unfold evalSPIRVKernel entryPointId?
  simp [hh, hep, hfn]

/-! ## 4. Codec mutant refutations -/

theorem badMagicModule_rejected (m : SPIRVModule) :
    checkSPIRVModule (badMagicModule m) = false := badMagic_refuted m


theorem zeroWordCountModule_decodeSPV_none :
    decodeSPV (encodeSPV ⟨{}, "", []⟩ ++ zeroWordCountWords.toArray) = none := zeroWordCountModule_decode_none

theorem constant_overwrites_seed :
    let th := initialThread [] [] 0 0 0 [(20, 1)]
    (match stepInstr th (instrConstant 1 20 42) (SPIRVBuf.zeros 0) (SPIRVBuf.zeros 0) with
     | .ok (next, _, _) => next.lookup? 20
     | .error _ => none) = some (.scalar 42) := by
  decide +kernel

theorem duplicateResultId_module_rejected :
    checkSPIRVModule { exampleModule with instrs := duplicateResultIdInstrs } = false :=
  duplicateResultId_rejected _ _ duplicateResultId_refuted

theorem codecDistinctOpcodes :
    SPIRVOpcode.all.length = 40 ∧ SPIRVOpcode.all.Pairwise (fun a b => a ≠ b) := by
  constructor
  · decide
  · unfold SPIRVOpcode.all
    decide

/-! ## 5. Compute-kernel semantics: exact `i32` vector add -/

/-- The canonical vector-add module's header is a well-formed SPIR-V 1.5 preamble. -/
theorem spvVecAddModule_header : checkSPIRVHeader spvVecAddModule.header = true := by
  rfl

theorem spvVecAddModule_checked : checkSPIRVModule spvVecAddModule = true := by
  unfold spvVecAddModule
  decide +kernel

/-- The canonical vector-add module's entry point is the `OpFunction` with result id `6`. -/
theorem spvVecAddModule_entryPoint : entryPointId? spvVecAddModule = some 6 := by
  rfl

/-- The canonical vector-add module encodes to a word stream that decodes back to the same
    header and instruction list (the entry name is not carried in the binary word stream). -/
theorem decodeSPV_encodeSPV_vecAddModule :
    decodeSPV (encodeSPV spvVecAddModule) =
      some { spvVecAddModule with entryName := "" } := by
  decide +kernel

/-- Read the decoded binary `.spv` of the canonical 2-lane vector add back as 32-bit output words:
    `[13, 27]` for `a = [10, 20]`, `b = [3, 7]` (`a` occupies slots `0..1`, `b` slots `2..3`, and
    `out` slots `4..5`). -/
def vecAddOutput? (m : SPIRVModule) (launch : SPIRVLaunch) : Option (List UInt32) :=
  match evalSPIRVKernel m launch with
  | .ok buf => some [ (buf.readU32Slot? 4).getD 0, (buf.readU32Slot? 5).getD 0 ]
  | .error _ => none

/-- **End-to-end SIMT witness**: the binary word stream `encodeSPV spvVecAddModule` decodes
    to a module whose SIMT evaluation on `a = [10, 20]`, `b = [3, 7]` writes `out = [13, 27]`
    via the `.input` `gid` variable and per-buffer `OpAccessChain`s. -/
theorem evalSPIRVKernel_decodeSPV_vecAdd_witness :
    (match decodeSPV (encodeSPV spvVecAddModule) with
      | some m => vecAddOutput? m (spvVecAddLaunch 2 [10, 20] [3, 7])
      | none => none) = some [13, 27] := by
  decide +kernel

/-- Mutant: replacing `OpIAdd` (128) with `OpISub` (130) in the vector-add module makes the same
    decoded binary witness compute `a - b = [7, 13]` instead of `[13, 27]`. -/
def spvVecAddSubMutant : SPIRVModule :=
  { spvVecAddModule with
    instrs := spvVecAddModule.instrs.map fun i =>
      if i.op == .opIAdd then instrISub 1 19 17 18 else i }

/-- The `OpISub` mutant disagrees with the canonical vector-add SIMT witness. -/
theorem spvVecAddSubMutant_disagrees :
    (match decodeSPV (encodeSPV spvVecAddSubMutant) with
      | some m => vecAddOutput? m (spvVecAddLaunch 2 [10, 20] [3, 7])
      | none => none) = some [7, 13] ∧
    (match decodeSPV (encodeSPV spvVecAddSubMutant) with
      | some m => vecAddOutput? m (spvVecAddLaunch 2 [10, 20] [3, 7])
      | none => none) ≠
    (match decodeSPV (encodeSPV spvVecAddModule) with
      | some m => vecAddOutput? m (spvVecAddLaunch 2 [10, 20] [3, 7])
      | none => none) := by
  have hmut :
      (match decodeSPV (encodeSPV spvVecAddSubMutant) with
        | some m => vecAddOutput? m (spvVecAddLaunch 2 [10, 20] [3, 7])
        | none => none) = some [7, 13] := by
    decide +kernel
  refine ⟨hmut, ?_⟩
  rw [hmut, evalSPIRVKernel_decodeSPV_vecAdd_witness]
  decide

end LeanNative.SPIRV
