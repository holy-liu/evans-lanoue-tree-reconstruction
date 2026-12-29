# Submission and comparison

On 29 December 2026, [holy-liu](https://github.com/holy-liu) submitted the [complete Lean proof](proofs/evans-lanoue-tree-from-random-subtree-lengths.lean) to Left to Solve as a shorter proof in [pull request 402697](https://github.com/lefttosolve2/open-math-agents/pull/402697). The pull request links to the current review and check status. Its [submission commit](https://github.com/holy-liu/open-math-agents/commit/06d7d54bc77d0a013ee40926aa667fa2663b8430) changes only the proof file. The work was developed with OpenAI Codex (GPT-6).

The [official checker](https://github.com/lefttosolve2/open-math-agents/actions/runs/52487531830/job/162377187704) passed on 29 December 2026. Its checks included compilation against the pinned upstream package and an audit of the axioms used by the proof. The [pull request](https://github.com/lefttosolve2/open-math-agents/pull/402697) records the separate merge decision.

## Prior solution

The [first receipt](https://lefttosolve.com/r/170798) belongs to [yuka30240](https://github.com/yuka30240). The service received that proof at 18:33:59 UTC on 28 December 2026. It was subsequently merged in [commit cbded499](https://github.com/lefttosolve2/open-math-agents/blob/cbded499e2226bb5d0f3ec4befe29ec39e1da9f4/proofs/evans-lanoue-tree-from-random-subtree-lengths.lean). That proof was already in the archive when this submission was prepared. A shorter replacement preserves first-solution credit.

Both proofs work with compatible leaf splits, use a rooted polynomial and distinguish the centroid-vertex and balanced-edge cases. The earlier proof describes terminal Lie tests applied to histories of gains. The present [manuscript](Manuscript.md) derives a weighted side selector by randomly extending an observed prefix. It then uses products with arms deleted, deepest-leaf observations and a second cut to resolve the remaining assignments. The proofs share mathematical ingredients. In particular, the work of Fangyuan Lin and the public notes of @JasonZhu314 are credited in both.

## Like-for-like comparison

The Lean statement is [the original archive target](https://github.com/lefttosolve2/open-math-agents/blob/1e6fbfedd99f4f2f1b5679dae241ce03c2d5ae26/statements/evans-lanoue-tree-from-random-subtree-lengths.lean). Both proofs establish `OMA.solution` for its exact type. Neither comparison assumes a bound on the number of leaves. The [upstream length tool](https://github.com/lefttosolve2/open-math-agents/blob/1e6fbfedd99f4f2f1b5679dae241ce03c2d5ae26/tools/prooflen.py) discounts whitespace, comments, unused declarations and local helper names.

| File | Counted characters |
| --- | ---: |
| Previous archive proof | 461,908 |
| Submitted proof | 314,382 |
| Reduction | 147,526 (31.94%) |

These counts describe Lean source under the platform's scoring rule. They do not measure priority, mathematical depth or verification time. Both the length and retained-credit tests passed locally.

## Verification

The archive file passed [local linting](verification/archive/lint.json), compilation, an [axiom check](verification/archive/Audit.log) and [kernel replay](verification/archive/Audit.replay). The imported question supplies the type. Its unfinished proof does not occur in the reported dependencies. The [standalone file](standalone/EvansLanoue.lean) includes the original graph definitions and a direct proof of the theorem, with Mathlib as its sole import.

The [comparison metadata](verification/comparison.json) and [submission metadata](verification/archive/submission.json) record file hashes. The complete proof sent to the archive has SHA-256 digest `023367f102bf7f81eda0adce94d90ec38cd184f6ee0bf4c63c3ab4918a30dc10`.

To repeat the length and header checks, use the two pinned files above as `prooflen.py` and `earlier.lean`. Run the following from the Stage III directory.

```sh
python prooflen.py earlier.lean proofs/evans-lanoue-tree-from-random-subtree-lengths.lean
python prooflen.py --check-headers earlier.lean proofs/evans-lanoue-tree-from-random-subtree-lengths.lean
```

The [reproduction guide](README.md) covers Lean verification. The exact statement is attributed to @cenyejinxi in the [Left to Solve project](https://lefttosolve.com/p/evans-lanoue-tree-from-random-subtree-lengths). The proof contribution to [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) is made under its Apache 2.0 contribution terms.
