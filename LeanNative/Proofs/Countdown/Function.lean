import LeanNative.Proofs.Countdown.Checked

/-!
# Whole-function countdown run (`LeanNative.Proofs.Countdown.Function`)

The odd dispatch of a `check`-accepted candidate, stated for the actual top-level entry point
`LLVMAst.execFn` instead of a hand-built starting state.

* `checked_execFn_odd`: if `check slow true step candidate = some true` and
  `initGlobals mod_ = some (mem, globals)`, then `execFn mod_ candidate` on the actual arguments
  `[.ptr (BitVec.ofNat 64 (2 * n + 1)), .bits .i64 seed]` with fuel `2 * n + 4 + k` returns
  `Fold.countdown step n seed`, for every `n < 2^63`, every seed, and every external-call oracle.
  The argument binding is discharged here: `execFn` binds the two parameters returned by
  acceptance, and their names are distinct by `Countdown.check_true_params_distinct` (acceptance
  requires `localNames slow` to be duplicate-free). There are no hypotheses on outcomes.
* `afterGuard_frame`: the entry guard state `Dispatch.afterGuard` keeps memory, globals, and the
  lookup of every register whose name does not start with `cd.`.
-/

namespace LeanNative.Countdown.Function

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Countdown.Entry (entryBlock)
open LeanNative.Countdown.Dispatch (dispatchFn afterGuard)

/-- **Frame of the entry guard.** `afterGuard` changes no memory or globals, and keeps the lookup
of every register outside the reserved `cd.` namespace. -/
theorem afterGuard_frame (st : ExecState) (pv : BitVec 64) (r : RegName)
    (hr : r.startsWith "cd." = false) :
    lookupReg (afterGuard st pv) r = lookupReg st r ∧
      (afterGuard st pv).mem = st.mem ∧ (afterGuard st pv).globals = st.globals := by
  obtain ⟨h1, h2, h3, _⟩ := Checked.not_cd_guard hr
  exact ⟨Dispatch.afterGuard_lookup st pv r h1 h2 h3, rfl, rfl⟩

/-- The state `execFn` builds by binding the two countdown arguments. -/
theorem bindArgs_two (mem : ByteMem) (globals : List (GlobalSym × BitVec 64))
    (p sd : LLVMParam) (a b : LLVMVal) :
    bindArgs { mem := mem, globals := globals } [p, sd] [a, b] =
      some { regs := [(sd.name, b), (p.name, a)], mem := mem, globals := globals } := rfl

/-- The same argument binding is used at top level and on recursive reentry.
Keep the returned memory in the statement so a caller can use the frame. -/
private theorem bound_odd {slow candidate : LLVMFn} {step : WordExpr}
    (h : check slow true step candidate = some true)
    (mem : ByteMem) (globals : List (GlobalSym × BitVec 64))
    (n k : Nat) (hn : n < 2 ^ 63) (seed : BitVec 64) :
    ∃ entry rest st, candidate.blocks = entry :: rest ∧
      bindArgs { mem := mem, globals := globals } candidate.params
        [.ptr (BitVec.ofNat 64 (2 * n + 1)), .bits .i64 seed] = some st ∧
      ∀ rc, execBlockBy rc candidate (2 * n + 4 + k) st entry =
        .returned (some (.bits .i64 (Fold.countdown step n seed))) mem := by
  obtain ⟨p, sd, hp, hc, hhead, hodd⟩ := Checked.checked_odd h
  obtain ⟨p', sd', hp', hne⟩ := check_true_params_distinct h
  rw [hp] at hp'
  obtain ⟨rfl, rfl⟩ : p = p' ∧ sd = sd' := by simpa using hp'
  have hparams : candidate.params = [p, sd] := by rw [hc]; exact hp
  obtain ⟨rest, hblocks⟩ : ∃ rest, candidate.blocks = entryBlock p.name :: rest := by
    revert hhead
    cases candidate.blocks with
    | nil => simp
    | cons b rest => intro hb; exact ⟨rest, by simpa using hb⟩
  let st : ExecState :=
    { regs := [(sd.name, .bits .i64 seed), (p.name, .ptr (BitVec.ofNat 64 (2 * n + 1)))],
      mem := mem, globals := globals }
  have hpb : (p.name == sd.name) = false := beq_false_of_ne hne
  have hptr : lookupReg st p.name = some (.ptr (BitVec.ofNat 64 (2 * n + 1))) := by
    simp [st, lookupReg, List.lookup, hpb]
  have hseed : lookupReg st sd.name = some (.bits .i64 seed) := by
    simp [st, lookupReg, List.lookup]
  exact ⟨_, rest, st, hblocks, by rw [hparams]; rfl,
    fun rc => hodd rc n k seed st hn hptr hseed⟩

/-- **Whole-function odd run.** For a candidate accepted by `check`, `execFn` on the tagged scalar
`2 * n + 1` (`n < 2^63`) and any `i64` seed returns the countdown fold, for every oracle. -/
theorem checked_execFn_odd {slow candidate : LLVMFn} {step : WordExpr} {mod_ : LLVMModule}
    {mem : ByteMem} {globals : List (GlobalSym × BitVec 64)}
    (h : check slow true step candidate = some true)
    (hg : initGlobals mod_ = some (mem, globals))
    (oracle : GlobalSym → List LLVMVal → ByteMem → Option ExtResult)
    (n k : Nat) (hn : n < 2 ^ 63) (seed : BitVec 64) :
    execFn mod_ candidate [.ptr (BitVec.ofNat 64 (2 * n + 1)), .bits .i64 seed]
        (2 * n + 4 + k) oracle =
      .returned (some (.bits .i64 (Fold.countdown step n seed))) := by
  obtain ⟨entry, rest, st, hb, ha, hr⟩ := bound_odd h mem globals n k hn seed
  unfold execFn
  rw [hg]
  simp only [hb, ha]
  unfold execBlock
  rw [hr]
  rfl

/-- An internal call with a tagged predecessor runs the checked scalar loop.
The caller receives the fold in the destination register and retains all other
state, including the memory supplied after the preceding runtime calls.
This does not establish how the caller obtained the predecessor or its seed. -/
theorem checked_runCall_odd {slow candidate : LLVMFn} {step : WordExpr} {mod_ : LLVMModule}
    (h : check slow true step candidate = some true)
    (resolve : mod_.fns.find? (fun f => f.name == candidate.name) = some candidate)
    (cc : candidate.cc = .ccc) (safe : candidate.name ≠ "llvm.trap")
    (oracle : GlobalSym → List LLVMVal → ByteMem → Option ExtResult)
    (caller : ExecState) (dst : RegName)
    (n k : Nat) (hn : n < 2 ^ 63) (seed : BitVec 64) :
    runCallWith mod_ (2 * n + 4 + k) caller (some dst) .ccc (.int .i64) candidate.name
        [.ptr (BitVec.ofNat 64 (2 * n + 1)), .bits .i64 seed] oracle =
      .inr (bindReg caller dst (.bits .i64 (Fold.countdown step n seed))) := by
  obtain ⟨entry, rest, st, hb, ha, hr⟩ := bound_odd h caller.mem caller.globals n k hn seed
  have hi : intrinsicResult candidate.name
      [.ptr (BitVec.ofNat 64 (2 * n + 1)), .bits .i64 seed] = none := by
    unfold intrinsicResult
    split <;> first | rfl | (rename_i hargs; cases hargs)
  have htrap := beq_false_of_ne safe
  have hf : 2 * n + 4 + k = (2 * n + 3 + k) + 1 := by omega
  rw [hf] at hr ⊢
  rw [runCallWith]
  simp only [htrap, Bool.false_eq_true, ↓reduceIte, hi, resolve, cc, bne_self_eq_false, hb, ha, hr]

end LeanNative.Countdown.Function

#print axioms LeanNative.Countdown.generate_accept_params_distinct
#print axioms LeanNative.Countdown.check_true_params_distinct
#print axioms LeanNative.Countdown.Function.afterGuard_frame
#print axioms LeanNative.Countdown.Function.bindArgs_two
#print axioms LeanNative.Countdown.Function.checked_execFn_odd
#print axioms LeanNative.Countdown.Function.checked_runCall_odd
