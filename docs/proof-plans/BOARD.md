# Campaign board — end-to-end proof to LLVM IR

Mission `e3ec93f8-d9f3-4bc5-906c-5d7ed38017e1`. Repo `Th0rgal/lean-native`, base `94d6896`.
Plans: `docs/proof-plans/{A-passes,B-lowering,C-ingest}.md`.

| Track | Theorem | Proven | Open | Next |
| :--- | :--- | :--- | :--- | :--- |
| A WordPeephole | `rewriteOp_preserves_evalPrimOp` for every rule, then `wordPeephole_refines` on straight-line scalar code | nothing (samples in `PassProofsAndMutants.lean` are not this theorem) | generic lemma; per-rule `bv_decide`; `litThenOp` may fall out of fragment | worker: statement + `copy`/`lit` rules, test power-of-two rule first |
| A InlineCases | `inlineCases_refines` on acyclic supported calls | nothing | substitution lemma | after WordPeephole file lands |
| A Unbox | `unbox_refines` under `boxRel` | sample roundtrip only | non-escaping alloc | after InlineCases |
| A Perceus | RC borrow cancel, then reuse = alloc-after-free under uniqueness | sample `rcBorrowCancel_refines` | uniqueness invariant; expect failure | last |
| A compose | `optimizeModule_refines` via `RefinesOn.trans` | `optimizeModuleCore_eq` (pipeline shape only) | four pass lemmas | after the four |
| B subset | `InLLVMSubset`, `emitter_in_subset` | `ExecOutcome` exists; no `execModule`; `undef` maps to poison | subset `def`; emitter proof | worker: subset `def` + scalar emitter proof |
| B sim | `lower_sim` on `InLowerFragment` | per-op `veir64_*_agrees_llvmAst` | `execFn`; load/store roundtrip | after subset |
| B reject | `lowerModuleChecked = none` off fragment | not true today (checker is a parse roundtrip) | needs a Spec Brief to edit `LLVMLower.lean` | open the brief, do not edit yet |
| C ingest | `checker_sound` for the v4.36 `.impure` fragment | 1-to-1 ingest exists, unproved | semantics, checker, soundness | worker: `LCNFSem.lean` fragment + `rejected` |
| D top | composition registered in `AxiomAudit` | absent | A, B, C | blocked on A, B, C |
| Phase 2 | one certified speedup per dogfood target | receipts from #43 are `@[csimp]`, not `landDagModule` | D or an honest block | not started |

Frozen: `LeanNative/Semantics/**`, `TRUSTED.md`, `LeanNative/Backend/LLVMLower.lean`,
`AxiomAudit.lean`. New inductives are forbidden in `LeanNative/Proofs/**`.
