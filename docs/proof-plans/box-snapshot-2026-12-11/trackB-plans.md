

<!-- ===== source: trackB-plan.md ===== -->

# Track B: LNIR0 → LLVMAst lowering simulation (plan, Dec 11 2026, WET)

## Survey (what exists)
- `Backend/LLVMLower.lean` (frozen). `lowerModuleChecked m = assembleModule m >>= verifyModuleRoundtrip`.
  `lowerDeclToFn` threads a `LowerState`: registers come from a monotone `nextTmp` (`v<id>_<uid>`, `t<k>`),
  blocks are only ever appended (`addBlock`), `guard`/scalar `cases` restore `varTys/varOps/activeJps`
  lexically, `jp`s are deferred (`drainDeferredJPs`) and receive phis from recorded `incoming` (`attachJPPhis`).
- **Every heap operation lowers to a `lean_native_rt_*` shim call**: alloc/reuse/ctor_set/get, box/unbox,
  `imm` literals, `rcInc/rcDec` on objects, obj `cases`, `hasTag/isShared/ptrDisjoint` guards. There are no
  load/store/alloca in emitted code.
- `Backend/LLVMAst/Eval.lean`: fuel-indexed interpreter (`execBlockBy`, `runCallWith`, `execFn`, `ExecFnRel`).
  There is no `execModule`. The external fallback is `extOracle := fun _ _ _ => none`, so **every shim
  or extern call is `ub "unmodeled external call"`**. `stepInstrBy` calls `runCall` in exactly one case
  (`.call`), so fuel monotonicity is a local proof.
- `Proofs/IngestAndLoweringProofs.lean` (line-locked, read only): roundtrip lemmas (`lowerModuleChecked_parse_pp`),
  `validateRuntimeShimCall_sound`, and 64-bit-only algebra for the guarded div/rem/shift sequences.
- `Proofs/Lowering/LLVMSubset.lean`: a Bool LLVM subset, claimed for one concrete module only.
- `docs/proof-plans/B-lowering.md`: an older plan. Its "hardest lemma" (load after store) does not apply,
  because the emitter never uses memory.

## Statement (target)
```lean
-- scalar fragment, checked syntactically on the module (Bool, no inductive)
def LowFragModule (m : Module) : Bool          -- every decl body satisfies lfCode, calls are local only
theorem lower_sim {m : Module} {ll : LLVMModule} (hL : lowerModuleChecked m = some ll)
    (hF : LowFragModule m = true) {fn : String} {d : Decl} (hd : m.decls.find? (·.name == fn) = some d)
    {ext} {env h Q} (hE : OmniEval (progOf ext m) env [] h d.body Q)
    {args : List LLVMVal} (hArgs : ArgsRel d.params env args) :
    ∃ fuel lv v h', execFn ll (fnOf ll fn) args fuel = .returned (some lv) ∧ Q v h' ∧ ValLL d.retTy v lv
```
Track D composes it with Track A: `ModRefinesOn (· ∈ S) ext pipeOwnAdm m (optimizeModule m).1` turns an
`OmniEval` of `d ∈ S` in `m` into one in `optimizeModule m`, and `lower_sim` applies to the lowered
optimized module. The chain lemma is a few lines: `lower_after_pipeline` with hypotheses `pipeOwnOK`,
`LowFragModule ((optimizeModule m).1)` and `lowerModuleChecked ((optimizeModule m).1) = some ll`.

## Correspondence invariant
- `ValLL : LNIRType → Val → LLVMVal → Prop`: `word s bv ↦ bits (iw s) (ofNat (s.clamp bv).toNat)`
  (truncation, so LNIR words need not be normalized; every LNIR scalar op is mod-2^w consistent), and
  `unit ↦ bits i8 0`. Objects are not in the fragment.
- `EnvLL st env σ`: every `(x, op) ∈ st.varOps` in scope with `env.lookup? x = some v` satisfies
  `ValLL ty v (evalOperand σ op)`. Register names are globally fresh (monotone `nextTmp`, distinct
  prefixes `v`/`t`/`jphi`, `ppInt` is digits only), so later `bindReg`s never clobber a live operand.
- CFG invariant (**the hardest lemma**, `lower_shape`): for fragment code, if
  `lowerCodeCFG rt fuel lbl phis acc st c = some st'` then
  `st'.blocks = st.blocks ++ ({label := lbl, phis, body := acc ++ more, term} :: rest)`, every label in
  `rest` is `blkLabel n` with `st.nextBlk ≤ n < st'.nextBlk`, and `nextBlk` grows. This lets the semantic
  simulation say "we are in block `lbl` after `acc`" and `findBlock` the continuation blocks in the
  final function. (`attachJPPhis` changes only the phis of `jp` blocks; `drainDeferredJPs` appends.)
- Semantic motive (induction on `OmniEval`): from any `σ` with `EnvLL` that is in block `lbl` after
  `acc`, running the rest of that block and its successors returns `lv` with `ValLL rt v lv ∧ Q v h`.
  The `jp`/`jmp` case uses the recorded `incoming (predLbl, argOps)`: predecessor labels are distinct
  because block labels are, so the phi picks the jumping block's operands.
- Fuel: `execBlockBy`/`runCallWith` are monotone in fuel (a returned result is stable), proved once by
  mutual induction. The `.call` case of `stepInstrBy` is the only one that mentions `runCall`.

## Fragment (`lfCode`) and how it is enforced
Allowed: `ret`, `letLit (word|unit)`, `letOp` with
`copy/add/sub/mul/udiv/urem/sdiv/srem/band/bor/bxor/shl/lshr/ashr/eq/ne/ult/ule/slt/sle/not/neg/zext/sext/trunc/select`,
`guard` with `constBool/varTrue/wordEq/wordUlt/nonZero/conj`, `jp`, `jmp`, `cases` with a non-empty
list of `litAlt (word ..)` (and an optional default), and `call` of a name declared in the module that is
not a `lean_native_rt_*` shim.
Excluded: `letLit imm`, `alloc`, `reuse`, `rcInc`, `rcDec`, object `cases`, `box/unbox/proj*/ctorTag/
isShared/fnAddr`, `hasTag/isUniqueObj/ptrDisjoint` guards, and extern calls.
- **Extern/shim decision: phase 1 excludes every extern and shim call in lowered code.** With
  `extOracle = none` they are UB, so no shim is assumed correct. Phase 2 (objects) needs the LLVM
  interpreter to take an oracle parameter, plus a hypothesis `ShimOwn` mirroring `ExtOwn`
  (each `lean_native_rt_*` call simulates the corresponding `OmniEval` heap step under a heap/memory
  relation). That changes `Eval.lean` (`extOracle` is a constant), so it goes in a **Spec Brief**
  (`docs/proof-plans/B-shim-oracle.md`, own branch), not a direct edit.
- **Rejection.** `lowerModuleChecked` is frozen and accepts object code. So (a) the proof file defines
  the fail-closed entry point `lowerModuleFrag m := if LowFragModule m then lowerModuleChecked m else none`
  with `lowerModuleFrag_rejects : LowFragModule m = false → lowerModuleFrag m = none`, and (b) proves the
  smallest counterexample that the unrestricted claim is false: `f () := x := imm 0; ret x` succeeds
  under `OmniEval` while its lowering calls `lean_native_rt_box`, which is `ub`. Wiring `lowerModuleFrag`
  into the driver (or making `lowerModuleChecked` fail closed) is a Spec Brief item.

## Finding: inputs must be normalized (the unrestricted claim is false)
`matchCases` compares `evalLit l.normalized == scrut` on the raw 64-bit payload. The lowered code
compares the truncated `iN` value. Take `f (x : i8) := cases x [0 ↦ ret x] (default ↦ ret x)` called
with `x = word .i8 0x100`. `OmniEval` takes the default, while LLVM (`x` ↦ `bits i8 0`) takes the
`0` arm. Every value produced inside LNIR is clamped (`evalLit`, `evalPrimOp`), so the fix is an
input hypothesis `ArgsNorm` (each scalar argument has `bv = s.clamp bv`). `EnvLL` then carries
normalization. Counterexample lemma: `lower_sim_needs_norm` (next PR).

## Order of work (PRs ≤ 400 LOC, new files under `LeanNative/Proofs/Lowering/`)
1. **Hardest lemma first:** `lfCode`, `lowerCodeCFG_shape`. **Landed as PR #148** (opened 06:46 WET).
2. Value algebra: `ValLL` and every `lowerPrimOp`/`lowerGuardCond` case for all widths (generalizing the
   64-bit lemmas).
3. Fuel monotonicity, `execInstrsBy` append, `findBlock` in the final function (label uniqueness).
4. Semantic simulation for straight-line code, `guard`, scalar `cases`, then `jp/jmp` (phis), then calls.
5. `lower_sim`, `lowerModuleFrag_rejects`, the shim counterexample, a non-vacuity witness, and the Track A chain.

## Fallbacks
- If `jp/jmp` (deferred elaboration plus phis) resists after 3 attempts: drop `jp/jmp` from `lfCode`,
  prove the rest, and record the obstacle here.
- Otherwise, per-run validation: a checked certificate (a block map from LNIR subterms to labels and
  registers) that is checked against the produced `LLVMModule`, with a simulation lemma for certified
  pairs. The theorem then quantifies over certified outputs.
- Calls: if fuel interplay is too costly, restrict to call-free bodies first.

## Trusted, unchanged
clang/llc/lld and the CPU. Runtime shims are **not** trusted: phase 1 does not call them, and phase 2
states their behaviour as a hypothesis.

## Progress (Dec 11, WET)
- #148 block shape (06:46). #149 Spec Brief draft.
- #150 (06:56): `lower_sim_needs_norm`, the width algebra (unsigned, ring, bitwise, zext, trunc), and fuel monotonicity (`execFn_mono`).
- #151 (07:02): `lowerModuleFrag` and its rejection, `lower_sim_needs_frag` (imm/rt_box is ub), and the non-vacuity witness (guard + call + cases module, `witness_exec`).
- Coverage: 9/296 declarations in `lfCode` on the 8 benchmarks, the same raw and optimized. `lfModule` is false everywhere.
- #152: instruction-level simulation for add/sub/mul/and/or/xor/eq/ne/ult/ule.
- Open:
  - register freshness (`natDigits` injectivity; the repo's lemmas are private), then the `execInstrsBy` chain for straight-line code;
  - signed ops (`signExtendTo64` = `signExtend`) and the shift-amount lemma;
  - guard/cases block stepping via `lowerCodeCFG_shape` and `findBlock`;
  - jp/phi; calls.

## Progress 07:06–07:37 WET
- #153 LowerFresh (natDigits/varReg injectivity, RegBelow freshness) + LowerSL (EnvLL, sl_sim, sl_decl_sim, sl_execFn)
- #154 LowerGuard (guard_sim for constBool/wordEq/wordUlt/nonZero) + LowerTree (tCode, tree_struct, tree_sim)
- #155 LowerTreeFn (tCode_lf, LabelsNodup checked condition, tree_decl_sim, tree_execFn)
- #156 LowerTreeMod (lower_sim_tree module-level, lower_after_refines composing with ModRefinesOn, twModule witness) + LowerExclude
- Coverage: tCode 0/296 benchmark decls (lfCode 9/296). Next: scalar cases (icmp chain), jp/jmp+phis, internal calls (runCallWith + fuel mono), then widen fragment.

## Progress 2026-12-11 (07:36–08:13 WET)
- #157 (prover/trackB-ops, base trackB-tree-mod): LowerOps.lean (OpStep, op_step, opOK: isBin + not/copy/shl/lshr/zext/eq/ne/ult/ule); tCode letOp generalized; LowerExclude restated over opOK. Coverage per decl: optimized 7/9, raw 5/9.
- #158 (prover/trackB-cases, base trackB-ops): LowerCases.lean (cases_cmp, EnvLL.frameTmp); tCode/tAlts mutual with `cases x alts none`; tree_struct/tree_sim by strong fuel induction; alts_struct, alts_sim. Coverage: optimized 9/9, raw 6/9.
- #159 (prover/trackB-div, base trackB-cases): LowerDiv.lean (udiv_step, urem_step; opOK/op_step moved here). Coverage: optimized 9/9, raw 7/9.
- Remaining raw gaps: internal call only (swarHit -> swarZeroByte, hotCone -> hotStep).
- Next (internal calls), plan:
  1. `RSim R prog`: for every internal callee d with ArgsLL args, OmniEval of d.body with Qmid ⇒ the LLVM call via R returns lv with Qmid v h, ValLL d.retTy v lv, ValNorm v, memory unchanged.
  2. tCode gets `.call _ _ f _ k` for non-`lean_native_rt_` f; tree_sim takes `RSim R prog` (signature change ripples to tree_decl_sim/tree_execFn/lower_sim_tree).
  3. Discharge RSim for runCallWith m n by induction on n using tree_execFn per declaration (call-closed set from CovLow `callClosed`).
- LabelsNodup from Shape is still optional.


<!-- ===== source: trackB/trackB-plan.md ===== -->


## Round 08:29–08:56 WET (CallSim discharge)
- #162 https://github.com/Th0rgal/lean-native/pull/162 lower_sim_call_closed (no call hyp), callModOK check; raw 9/9, opt 9/9.
- #163 https://github.com/Th0rgal/lean-native/pull/163 non-vacuity witness callWitModule (callModOK by decide).
- Aliasing counterexample: NOT found. Probe backup/pr11/alias_probe.lean: dup-bits switch (usize 6 / i64 6) rejected by lowerModuleFrag. evalPrimOp checks tags, matchCases uses Val equality, so aliasing makes LNIR get stuck (vacuous) or pass bits through unchanged. The check seems needed by the proof technique, not for the theorem to be true. Unproven.


<!-- ===== source: trackB/trackB-plan2.md ===== -->

# Track B round 2: widen the lowering fragment with `cases` default arms and `jp`/`jmp` (09:28 WET)

## Measurement first (CovB2.lean / CovB3.lean, cov0.txt / cov3.txt)
I counted, per declaration, `pipeLowerFnOK` with `tCode`/`rcode` widened by (a) default arms, (b) jp/jmp, (c) both. Each was a hypothetical Bool mirror.
- base 9/296; +default 9; +jp 9; +both 9. **No failing declaration is blocked only by these two.**
- The first blocker of each of the 287, on the B side (callee closure in the optimized module):

  | blocker | count |
  |---|---|
  | `obj` return type | 263 |
  | `obj` parameter | 21 |
  | alloc | 2 |
  | rc | 1 |

  For 58 of these, Track A also rejects the declaration.
- Default and jp bodies appear only in R1 (6 default, 5 jp) and R3 (9 default, 7 jp), all in declarations with obj signatures.
- So neither feature raises coverage now. The real lever is obj values in the lowering simulation, which needs heap/shim semantics (#149, frozen Eval.lean shim oracle).
- Default arms were done first anyway: they are cheaper (no change to `rcode`/`omni_restrict`, and no phis) and will be needed once obj lands.

## Statement (default arm)
- `altsD_sim`: chain lemma for `emitScalarAlts` with `dflt : Option Code`. It is generic over a code predicate `ok`, with a structure bound `HS` and a simulation `HT : TSimG … ok`.
- `treeD_sim`: `tree_sim` restated over `tCodeD ⊇ tCode` (`tCode_tCodeD`).

## Invariant
- The miss block of the last compare holds the lowered default.
- Its state is `{cur with varTys/varOps/activeJps := saved}`, so `EnvLL` transfers by `EnvLL.congr`, and `nextTmp` only grows.
- `matchCases _ [] (some d) = some (env, d)`.

## jp/jmp (not started; design)
- Each `.jp` gets a uid. `jmp` records `(predLbl, argOps)` in `allJps[uid].incoming`.
- `drainDeferredJPs` lowers the body at `jpLabel uid` with params bound to `jpPhiReg uid p`, and `attachJPPhis` adds one phi per param.
- The invariant needs `JPEnv J` ↔ LLVM blocks: for each active jp `(id, uid)`, the block `jpLabel uid` simulates the body under `capVars` extended with the params.
- The phi for an incoming edge from `predLbl` evaluates to the operand of the jumping arg.
- Hardest lemma: phi evaluation at `jpLabel uid` with `prevBlock = predLbl`, which picks the right incoming (needs unique predecessor labels in `incoming`).
- `rcode`/`omni_restrict` must also admit jp/jmp (OmniEval with nonempty J).

## Fallback
- If jp is false for some shape, shrink to jp without jmp-arguments of mismatched width, and prove rejection.
- Default arms: no counterexample; proven.

## Progress
- #167 altsD_sim (LowerAltsDefault.lean), base prover/trackD-pipe-lower-decl. check.sh [true,[],3067].
- #168 treeD_sim (LowerTreeD.lean), base prover/trackB-cases-default. check.sh [true,[],3072].
- Coverage unchanged at 9/296 (measured). Next lever: obj values (#149), not default or jp.


<!-- ===== source: trackB/trackB-plan3.md ===== -->

# Track B plan 3: implement Spec Brief #149 (docs/proof-plans/B-spec-brief.md, main f6bd755)
Approval: relayed by the parent agent (Thomas, 2026-12-11 10:15 Lisbon). The brief file itself still says "Status: draft, not started".

## Brief scope vs task wording (discrepancy, flagged)
- The task asks for "runtime-shim semantics oracle in Eval.lean / Semantics/** replacing extOracle-none UB, covering objects, RC, heap ops".
- The brief says: `Semantics/**`, TRUSTED.md, SPEC_CARDS, lakefile and .github are NOT changed. Eval.lean is only *generalized* over an oracle, with the default `extOracle` (still UB). No shim is assumed correct: object, RC and heap meaning enters only as the hypothesis `ShimOwn oracle R` in Track B theorems.
- I follow the brief, not the wider wording. No shim semantics are hard-coded anywhere.

## PR 1 (this round): Change 2, parametric oracle
- `runCallWith`, `execBlock` (needed plumbing) and `execFn` get a trailing `(oracle := extOracle)`.
- The oracle type is `GlobalSym → List LLVMVal → ByteMem → Option ExtResult`, i.e. extOracle's own type. Brief inconsistency: it writes `String → List LLVMVal → ExecState → Option (Option LLVMVal × ExecState)` but also requires extOracle as the default, and extOracle does not have that type. I took extOracle's type (ExtResult = dst + mem), which is the only reading that satisfies "default = extOracle, theorems by rfl".
- The mirror verification/lean-mlir-bridge/.../Eval.lean must stay byte-identical (scripts/check_lean_mlir_bridge_sync.py), so it is copied.
- Invariant: every existing statement elaborates with oracle := extOracle. Partial applications `runCallWith m k` eta-expand to `fun .. => runCallWith m k .. extOracle`, which is defeq.

## PR 2: Change 1, fail-closed entry
- Needs the LLVMLower.lean wiring, moving `lfModule` to Backend/LowerFragment.lean, and a Driver flag `--verified-lowering`.
- Obstacle: Driver/Main.lean is line-locked in TRUSTED.md (240 lines). Adding the flag changes its line count, so TRUSTED.md must be updated, and the brief lists TRUSTED.md as "Not changed". The brief is insufficient here; this needs Thomas's call. The lowerModuleVerified definition and `lowerModuleVerified_rejects` can land without the Driver flag.

## Follow-ups: obj signatures / rc / projObj / alloc
- The hardest lemma is the ShimOwn-based heap correspondence: R h σ is preserved by rcInc/rcDec/alloc shim calls versus OmniEval heapRcInc/heapRcDec/heapAlloc.
- This needs an obj-value relation (LLVM ptr ↔ OmniEval Val.obj addr) threaded through the lowering simulation invariants (currently scalar-only).

## Status 10:58 WET
- PR 1 = #175 (3 files, +28/−14). Built clean on a main worktree (/workspace/trackB/lnmain, f6bd755 + patch); lint [true,0], self-test and fast-check pass; mission check.sh [true,[],3073].
- Change 1, layout constraint: `lfCode`/`lfOp`/`lfGuard`/`lfAlts`/`lfAlt`/`lfOpt` live in Proofs/Lowering/LowerSim.lean and `lfModule` in LowerReject.lean, all in namespace LeanNative.Proofs.Lowering.LowerSim. To keep every theorem statement literally unchanged, the move to Backend/LowerFragment.lean must keep that namespace (or LowerSim needs aliases, which risks `decide`/unfold proofs). Changing LLVMLower.lean triggers a full rebuild of about 13 min at 2 threads. Not started this round.
- Coverage (pipeLowerFnOK) is unchanged at 9/296 by construction: #175 changes no lowering.

## Status 11:05 WET
- #175 Change 2 (+ OracleWitness `imm_exec_oracle`), #176 Change 1 without Driver flag, #178 RcSplit (heapRcInc_succ, heapRcInc_eq_incSteps).
- Next hardest: `heapRcDec_succ`. The case o.rc = n+1 erases the cell; one-shot vs stepwise fuel differs (h.cells.length vs (writeCell ..).cells.length when duplicate addresses exist), so it needs fuel monotonicity of heapRcDecAux/heapRcDecList first.
- Then: define the obj value relation (Val.ptr a ↔ LLVMVal.ptr p via an injective addr map) and `ShimOwn oracle R`, with clauses for inc, dec, alloc_ctor, box, unbox.

## Status 11:24 WET (round 2)
- #180 RcDecSplit (retargeted to main after #178 merged); #182 ObjRel stacked on #180.
- Gaps: dec-free witness (recursive memory free + lockstep with heapRcDecAux), alloc_ctor witness, rc overflow bound, memory frame clause in ShimOwn.
- 11:26: #182 now also has rtOracle_alloc (bump allocator; HeapMem gained the bound "live regions below nextAlloc"). Clauses with an exact witness: inc, alloc_ctor, box, unbox; dec only when no cell is freed.
- Design for the dec-free witness (next): memDecAux/memDecList mutual over fuel, mirroring heapRcDecAux. On rc=1, the oracle reads ALL child words first (snapshot via |objs| at φa+8), then recurses over the snapshot list, so the erased parent's bytes need no frame invariant. Lockstep simulation with f ≤ g fuel. Needs: heapMem_erase, field snapshot = objs.map valWord (Forall2 ValBits), an RcBounded invariant (rc < 2^64), and oracle fuel ≥ h.cells.length (e.g. 2^64 with an explicit cells-length premise).

## Status 11:37 WET — PR #185 (objdec-free), stacked on #182
- memDecAux/memDecList lockstep (memDec_sim), rtOracle_dec (full, premises RcBound h, cells.length ≤ 2^64),
  memory frame clauses (inc/dec Outside, alloc below nextAlloc), rtOracle_shimOwn : ShimOwn rtOracle.
- Checks green on main 6e6c13f: build OK, lint [true,0], self-test, fast-check true, audit [true,[],3077].
- Next: projObj clauses ctor_get / ctor_set / obj_tag (needs tag word in layout), ctor_num_objs, is_exclusive, reuse.


<!-- ===== source: trackB/trackB-plan4.md ===== -->

# Track B plan 4 — obj signatures in the lowering simulation (11:36 WET round)

## 1. Measurement (done first)
Harness: /workspace/trackB/cov3/CovB5.lean (+ run5.sh, ana.py, rows.txt). It runs on the same 8 modules / 296
declarations as the 9/296 baseline, in the /workspace/lean-native checkout. That checkout has the Track D files:
`pipeLowerFnOK` lives in `PipeLowerDecl.lean`, which is **not on main**, and #164 is still open.

Per declaration `d` it mirrors `pipeLowerFnOK`:
- A side: `d ∈ S`, with S as in CovB4.
- Callee closure `T = closeOver d (optimizeModule m).1`.
- `closedB` and `callModOK` on `subOf … T`, with every instruction-kind check removed. Calls to
  `lean_native_rt_*` are allowed for the gate, and `topo` ignores them.
- Then it collects every instruction feature that the current `tCode`/`lfCode` rejects, over all bodies in T.
- `lowerModuleChecked (subOf … T)` is reported as a separate column. It never changed the counts.

A declaration passes under a hypothetical feature set F iff A ∧ gate ∧ low ∧ features(T) ⊆ F.

| widening (cumulative) | pass |
|---|---|
| baseline | 9 |
| + obj params/returns | 9 |
| + rcInc/rcDec | 9 |
| + imm literals | 9 |
| + box/unbox | 9 |
| + alloc_ctor without fields | 9 |
| + alloc with obj fields (ctor_set) | 9 |
| + alloc with scalar fields (sset) | 10 |
| + projObj (ctor_get) | 10 |
| + projScalar (sget) | 16 |
| + cases on ctor (obj_tag) | 16 |
| same + every `lean_native_rt_*` call as an opaque shim | 58 |

- The best additions on top of the ShimOwn set {objsig, rc, imm, box, unbox, alloc0}:
  - 1 feature: allocScalars → 10
  - 2 features: **allocScalars + projScalar → 16 (+7)**
  - 3 features: projObj + rt_apply_2 + rt_get_stdout → 25
- Gate failures that no widening fixes:
  - `tyInj` fails for 36 A-accepted declarations, because two LNIR types share an LLVM type (e.g. u64/usize, or bool/u8).
  - 100 more A-accepted declarations fail the structural gate: call order / topo (recursion) or `llvm.` names.
- **Conclusion:** the instructions that already have ShimOwn clauses unlock **0** new declarations (still 9/296).
  - The smallest set with a gain is scalar fields: `alloc` with scalars (`lean_native_rt_ctor_set_*` scalar shims)
    plus `projScalar` (`ctor_get_*` scalar shims), giving 16/296.
  - Beyond that, the lever is `projObj` (ctor_get) together with general rt calls, closures/apply and IO:
    58/296 if every rt call is admitted under a per-shim clause.
- So the order is: clauses first (ctor_get, then scalar get/set with a layout extension), then the simulation.

## 2. Generalized invariant
- `EnvLL φ env st`: the existing scalar relation, plus, for each obj variable x, `ValRel φ (env x) (regval x)`.
  Scalar entries are unchanged, so every existing `EnvLL` lemma is the φ-free special case.
- Threaded state: `Inv φ h σ := HeapMem φ h σ ∧ RcBound h ∧ h.cells.length ≤ decFuel`.
- φ only grows (`φ ⊑ φ'`, agreeing on the live addresses of h). On `alloc_ctor` with fresh address a, φ' = φ[a ↦ base].
  `ValRel φ v lv → ValRel φ' v lv` holds whenever v's address is live in h.
- The block/CFG simulation carries `Inv` across blocks. Phi nodes copy registers only, so `Inv` is unchanged.

## 3. How the scalar lemmas lift
- Scalar `letOp`/`letLit`/guard/cases-on-word lower to pure register instructions (no load/store/alloca):
  `σ' = σ`, `h' = h`, and `Inv` carries over as a frame.
- **Check alloca/locals:** `lowerCodeCFG` binds registers only. The lowering emits no `alloca` for locals,
  and stack memory is only touched by rt calls. So every scalar `*_sim` lemma lifts with `σ' = σ`.
  This must be confirmed per lemma: `OpStep` leaves `mem` unchanged (to verify against Eval's step for each instruction).
- rcInc/rcDec n: `heapRcInc_eq_incSteps` / `heapRcDec_eq_decSteps` split the step into n unit steps.
  Each step uses the ShimOwn inc/dec clause, and `RcBound` is preserved (inc needs `rc+n < 2^64`: a side condition to add).

## 4. Hardest lemma: the call case
For a local callee g with obj params and result, assuming `Inv φ h σ` and `ValRel φ` on the args:
- the callee run gives h' and result v;
- the LLVM callee returns σ' and lv with `Inv φ' h' σ'`, `φ ⊑ φ'` and `ValRel φ' v lv`.

Difficulties:
1. Existentially quantified φ' across the call, and threading it through the remaining code.
2. Caller-held obj registers must stay related: ValRel φ' for addresses still live in h'.
   Addresses dec'd to zero in the callee become dangling; Perceus ownership guarantees the caller holds no borrowed copy
   (track A `pipeOwnAdm`). This needs the A-side ownership invariant in the B theorem, or a weaker statement that only
   relates the result and the variables still live.
3. The memory frame: the ShimOwn frame clauses give "bytes outside live regions unchanged", which is enough for scalars
   kept in registers.

Proof shape: induction on the call depth (topo order, as in `LowerTreeMod`), with the IH quantified over φ.

## 5. Fallback
If the call case is out of reach within budget:
- (a) Prove the obj fragment for **call-free** bodies first (tCodeO without calls), with φ fixed except at alloc.
- (b) Or keep calls scalar-only (`tCodeO` admits obj only in call-free leaves).
- The extension stays a strict superset, `tCode → tCodeO`, and no existing theorem changes.
- Counterexamples are recorded as rejection theorems (e.g. `rcInc` with rc = 2^64−1 is rejected by RcBound+inc).

## 6. PR sequence
1. `ShimProj`: the ctor_get clause plus the `rtOracle` witness (this round), stacked on #185.
2. Scalar layout: extend `HeapMem` with a scalar region `[φ a + 16 + 8·|objs|, +sz)`, add sget/sset clauses
   and the alloc size.
3. `tCodeO` flag plus `tCode → tCodeO` (monotone), and `*_sim` lemmas for rc/box/unbox/imm/alloc/proj under `Inv`.
4. The call case (`call_sim_obj`), then `tree_sim_obj` and `pipeline_lower_sim_fn_obj`. The last depends on #164
   (PipeLowerDecl) landing on main.

## 7. Status 12:05 WET (end of round)
PRs, each based on main and independent of the others unless noted:
- #191 `ShimProj` (ctor_get clause) + `rtOracle_shimProj` + `rcInc_instrs_sim`. Adds a `ctor_get` branch to `rtOracle`.
- #193 `ShimAlloc` (strengthened alloc clause under memory-not-exhausted) + `PtrsBelow` + `extendφ`
  + `heapMem_alloc_nil` + `alloc_nil_step` (the φ-extension ingredient).
- #194 `rcDec_instrs_sim`, carrying HeapMem ∧ RcBound ∧ KeysNodup ∧ cells.length ≤ decFuel, + `heapRcDec_length_le`.
- #195 `immLit_instr_sim`.

Findings:
- The #182 alloc clause is too weak to re-establish HeapMem for the new cell: it has no bound and no nextAlloc
  placement. A bump allocator really can break the bound, so the premise `σ.nextAlloc + 24 + 8k < 2^63` is needed (#193).
- φ extension needs `PtrsBelow`: every live address and every pointer field is below `nextAddr`. Without it, a stale
  field pointing at `nextAddr` changes meaning.
- 32-bit box/unbox use `lean_native_rt_box_uint32` / `lean_native_rt_unbox_uint32`. ShimOwn has no clause for these.
- `pipeLowerFnOK` is now on main (#188 PipeLower, #190 PipeLowerDecl). Coverage is unchanged at 9/296: no fragment
  flag was widened this round, and the measurement shows widening to the ShimOwn set alone gains 0.

The call case, as targeted next (not yet proved):
```lean
-- CallSimObj: for g earlier in topo, for every φ h σ args vals with
--   Inv φ h σ ∧ PtrsBelow h ∧ ArgsRel φ vals args (ValRel for obj params, ValLL for scalar params),
-- the source run of g that ends in heap h' with result v gives
--   execFn ll g args k oracle = .returned (some lv) with final memory σ', and
--   ∃ φ', (∀ b < h.nextAddr, φ' b = φ b) ∧ Inv φ' h' σ' ∧ PtrsBelow h' ∧ RetRel φ' v lv.
```
- The callee memory is threaded through `runCallWith` (`execBlockBy … .returned rv mem'`), so the caller state after
  the call is `{st with mem := σ'}` plus the bound dst.
- Caller registers stay related because, for v pointing below `h.nextAddr`, `valBits_extend` shows ValRel φ → ValRel φ'.
- Residual obligation: addresses freed in the callee that the caller still holds. Track A ownership
  (`pipeOwnAdm`/Perceus) must exclude them; otherwise a weaker conclusion relates only live-held values.

## Round 3 status (12:05–12:25 WET)

### A. tyInj verdict: KEEP
- Counterexample to `CallSim` without tyInj: `g (x : u64) : usize := ret x`; caller `z : usize := call g [y]`. Both types are i64, so lowering accepts it. The source result is `.word u64 bv`, so `ValLL (.scalar usize) (.word u64 bv) lv` is False.
- A sound weaker check would be LNIR-exact typing of call args, dsts and `ret`; that needs a tree_sim refactor.
- Gain from dropping tyInj: 0/296 under every feature set. The only 4 gate-pass/tyInj-fail declarations are the Xxh64 readWord64U variants, and they also need byte_array_uget.

### B. Landed
- **#198** (base main): ObjScalar.lean + ObjScalarSet.lean, covering:
  - HeapMemS
  - scalarsAt_lookup, heapMemS_frame
  - ShimSGet / ShimSSet, rtOracleS / rtOracleSS and their witnesses
  - projScalar_instr_sim, ssetCall_step, setBytes_clamp
- **#200** (stacked on #198): ObjAllocS.lean (+321 lines; includes ssetInstrs_sim), covering:
  - ShimAllocS, rtOracleA (sz-honouring bump allocator)
  - witnesses for ShimOwn, ShimAllocS, ShimSGet and ShimSSet
  - heapMemS_frame_below / _away, heapMemS_alloc_nil, SetsRun, setsRun_scalarsAt
  - allocScalars_sim

### Next
1. Compose the alloc call step with ssetInstrs_sim into one execInstrsBy statement (ssetInstrs_sim is done).
2. Mixed obj + scalar alloc (`ctor_set` clause).
3. HeapMemS through inc/dec. heapMemS_frame needs nextAlloc monotonicity, which ShimOwn does not state; add a ShimOwnS clause.
4. tCodeO + tree sim + pipeline_lower_sim_fn_obj.

Coverage is still 9/296 actual (16/296 hypothetical with scalar fields).

## Round 4 (12:27–12:50 WET, 2026-12-11)
- #201 ObjInit (ShimCSet, rtOracleB, heapMemS_alloc, allocInit_sim)
- #202 ObjMono (ShimMono, heapMemS_inc/dec, ShimBox32 [unbox clause for all n], rtOracleC_all)
- #205 ObjEmit (emitCtorInitSeq_shape, ctorInit_instrs_sim)
- ObjPrim PR (projScalar/projObj/box32/unbox32 _prim_sim, rtOracleC_shimProj)
- Coverage: actual 9/296; with an obj tree sim, 16/296 (low), 57/296 (all rt shims)
- Next: EnvLLO env relation, heap threading (HeapMemS/PtrsBelow/RcBound/KeysNodup), obj letOp tree sim, obj CallSim, execFn oracle in the pipeline, then tCodeO + pipeline_lower_sim_fn_obj

## Round 5 (12:48–13:15 WET, 2026-12-11): item 5 groundwork
Tier-0 on main a87bfbb: success (Tier-0 Blocking PR Gate done 12:46:58 WET; audit-spec success). Checked through the cursor-github connector because `gh` on the box isn't logged in.
PRs (stacked): #214 ObjInvAlloc (ShimDecNA, heapAlloc_inv, projObj_ptrs), #207 ObjEnv (EnvLLO/VRel/EnvPtrs), #208 ObjLetOp (OpStepO, projObj/projScalar/box32/unbox32 steps),
#209 ObjRcEnv (rcDecS_instrs_sim, rcDec_env_step), #210 ObjAllocEnv (alloc_env_step, EnvLLO.agree),
#211 ObjCall (CallSimO, argsO_rel, call_env_step), #212 ObjCallBridge (callSimO_of_callSim + MemFrame),
#213 ObjInv (heapRcDec_preservesW, heapRcDec_ptrs, heapRcDec_noop, rcDec_env_inv).
The 16/296 target = 9 scalar fns + 7 `___boxed` wrappers (projScalar → rcDec → call scalar fn → alloc box → ret).
Remaining for the straight-line object sim `sCodeO` (design is settled):
- `sOpOK` letOps via OpStepO plus opO_ptrs (projObj child < nextAddr via PtrsBelow); ret via evalTyped_old.
- Alloc room: carry `budget c = 0 ∨ nextAlloc + budget c < 2^63`; needs a ShimDecNA clause (dec keeps nextAlloc;
  true for rtOracle via memDec_nextAlloc), CallRoom for calls (follows from MemFrame), and `budget k = 0` after an
  alloc (or export the nextAlloc bound from ctorInit_instrs_sim).
- HInv after alloc: RcBound (rc=1), KeysNodup (writeCell keeps it), and `cells.length+1 ≤ decFuel` (needs an extra invariant).
- MemFrame for lowered scalar callees (the call obstacle); then `execFn` oracle wiring + objsig params, tCodeO, pipeline_lower_sim_fn_obj.
- Scalar letOps in object code: OpStep is stated over EnvLL; lifting it to EnvLLO needs a generic env-relation
  refactor of LowerOps/LowerDiv, or per-op re-proofs. The 16-row target doesn't need it.

## Round 6 (13:15–14:00 WET)
- #214 ObjInvAlloc, #215 ObjSim (obj_sim), #216 ObjDecl, #217 ObjScalarOps (closed; rebuilt on main as #219 by merge worker), #218 ObjPipe (pipeline_lower_sim_fn_obj, 15/296), #220 ObjUnbox8 (unbox .i8, pack8___boxed → 16/296), base trackB-obj-pipe.
- Main has #198–#216 (squash-merged 13:44–13:45 WET by another worker, not me). #218 and #220 need retargeting to main after #219 lands.
- Open: MemFrame for lowered scalar callees (calls), RcBound after inc, box/unbox other widths, execFn-level mem0 premise, concrete witness theorem.

## Round 7 (13:53–14:25 WET)
- #223 ObjWitness (base main): swz_end_to_end — non-vacuity of pipeline_lower_sim_fn_obj_mem on real swarZeroByte___boxed with rtOracleC, concrete heap/mem; pipeLowerFnObjOK by decide +kernel (~60 s).
- #224 ObjMemFrame (base main): memFreeI/memFreeFn checked whitelist; memFrame_run, memFrame_RC : MemFrame (RC oracle mod_ k) cl.
- Coverage still 16/296. Harness CovB10: allowing calls to memory-free scalar callees adds 0 rows (optimizer already inlines them). CovB11 first-blocker census over 296: call 71, jp 65, letLit unit 64, cases 14, letLit imm 13+, inc 13, rt nat_dec_lt 11, alloc-tail 8, byte_array_size 5, ...
- Next: scalar CallSim for RC oracle ll k under lowerModuleChecked (port callsim_ind); letLit unit/imm in sCodeO; inc with an incBudget room premise (rc overflow is a genuine counterexample without a bound).
