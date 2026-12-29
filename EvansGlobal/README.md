# Reconstruction of weighted trees

This is a research draft prepared for Zhipeng Liu with OpenAI Codex. It contains a proof of the affirmative version of [the Evans–Lanoue question](https://arxiv.org/abs/1506.01091). The scope is finite trees with at least two leaves, positive real edge lengths and no vertex of degree two. The observations are the joint lengths of successive spans in one uniform leaf order.

## Entry points

- [English manuscript](output/pdf/Reconstruction.pdf) and [source](Manuscript.md) present the argument and discuss failures of weaker observations.
- [Standalone proof](standalone/EvansLanoue.lean) contains the complete argument in one file with only Mathlib imported. The graph definitions and final theorem appear at the end.
- [Verification report](verification/standalone/verification.json), [axiom report](verification/standalone/EvansLanoue.log) and [kernel replay](verification/standalone/EvansLanoue.replay) refer to that exact standalone file.
- [Archive candidate](proofs/evans-lanoue-tree-from-random-subtree-lengths.lean) uses the supplied declaration as a type. Its local type and axiom check are in [Audit.log](verification/archive/Audit.log). The upstream statement is credited to @cenyejinxi. The [official checker](https://github.com/lefttosolve2/open-math-agents/actions/runs/52487531830/job/162377187704) passed. The [submission record](Submission.md) explains the earlier proof and links the corresponding platform records.
- [Reconstruction.lean](Reconstruction.lean) assembles the induction. [EvansLanoue.lean](EvansLanoue.lean) applies the resulting graph theorem. The modular files in this directory are an alternative presentation of the same proof.

## What was checked

The standalone file compiled in a fresh directory without warnings and was replayed with LeanChecker. The axiom report for the final theorem lists only propositional extensionality, classical choice and quotient soundness. The archive file compiled against the original problem module and passed local linting and kernel replay. The standalone version is independent of any external problem declaration.

A separate full rebuild and replay of all modular files was stopped during wrap-up. The extra modules were compiled individually. Their status is distinct from the completed standalone verification. The nine additional modules on centered lengths, products and flags also passed [individual kernel replay](verification/supplement/centered-replay.json). The supplemental results below are outside the dependency closure of the standalone theorem.

## Additional results

- [RealSplits.lean](RealSplits.lean) and [ArmCounts.lean](ArmCounts.lean) give simultaneous alignment of every split and equality of the multiplicities of the actual centered arm types. The balanced split is represented by two half-length stems. The theorem `ELModel.feasible_kernel` handles any additive target on these types.
- [ArmProducts.lean](ArmProducts.lean) and [CenterSpan.lean](CenterSpan.lean) give the exact product and additive correction over real lengths and verify the ordinary span against the graph definition.
- [FlagChange.lean](FlagChange.lean) factors the contribution of a single changed time in a nested sequence of subsets. [FlagType.lean](FlagType.lean) groups the contributions by unlabeled type.
- [FlagFormula.lean](FlagFormula.lean) proves `ELModel.real_product` and `ELModel.real_flags` for actual graphs. The second theorem gives a forward formula for joint sums on arbitrarily long nested chains of selections. No claim is made here about a smaller finite set of transform evaluations being sufficient.
- [SignedKernel.lean](SignedKernel.lean), [AllMixtures.lean](AllMixtures.lean) and [Quartets.lean](Quartets.lean) distinguish differences of two actual assemblies from arbitrary signed mixtures. The latter can require observations of several independent orders on the same sampled tree.
- [TVGap.lean](TVGap.lean) shows that for two nonisomorphic weighted trees on the same number n of leaves, some record event differs in probability by at least 2^(n−2)/n!. This bound concerns probabilities of exact records. Optimality and measurement noise are outside its scope.

## Reproduction

The toolchain is pinned to Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. With Elan, Lake and Python 3 available, run these commands in this directory. Obtaining Mathlib requires network access and disk space.

```sh
lake update
lake exe cache get
lake env python verify_lean.py --standalone --build .standalone-check
```

To rebuild the modular source and the extra results use a different build directory.

```sh
lake env python verify_lean.py --build .module-check
```

The script uses a fresh output directory by default. The optional `--resume` argument rechecks the hashes of earlier inputs and outputs. The command `python assemble.py` regenerates both single-file forms from the modular proof. The earlier proof by [@yuka30240](https://lefttosolve.com/r/170798) retains first-solution credit. Independent mathematical review is welcome.
