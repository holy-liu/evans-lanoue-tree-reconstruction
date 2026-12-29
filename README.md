# Reconstructing weighted trees from random subtree lengths

**An alternative Lean proof of the Evans–Lanoue reconstruction theorem** · 29 December 2026 · [holy-liu](https://github.com/holy-liu) · Developed with OpenAI Codex

[Read the paper (PDF)](EvansGlobal/output/pdf/Reconstruction.pdf) · [Browse the standalone Lean proof](EvansGlobal/standalone/EvansLanoue.lean) · [Reproduce the checks](EvansGlobal/README.md) · [Read the submission record](EvansGlobal/Submission.md)

Choose the leaves of a finite tree in a uniformly random order. At step $k$, record the total length $W_k$ of the smallest subtree connecting the first $k$ leaves. The order itself is hidden. Can the joint distribution of the complete record identify the tree?

**Theorem.** For finite trees with at least two leaves, positive real edge lengths and no vertices of degree two, equality of the laws of $(W_2,\ldots,W_n)$ implies a graph isomorphism preserving all edge lengths. The trees may have repeated lengths, arbitrary depth and internal vertices of even or odd degree.

## The general case

[Stage III](EvansGlobal/Manuscript.md) uses weighted counts of smaller trees obtained by cutting one edge. At a leaf centroid, the proof separates the largest branches using their total lengths, their stems and observations marked by a deepest leaf. When a single edge divides the leaves evenly, a second cut and joint observations distinguish the ways that the rooted parts can be joined. The two cases close an induction on the leaf count.

The proof establishes equality of the [actual branch counts](EvansGlobal/ArmCounts.lean) under the same **full joint law**. In particular, every additive correction computed from these counts agrees. The [five-leaf example](EvansGlobal/FiveLeaves.lean) shows that separate marginal distributions can lose information. Section 8 also explains why the conclusion for two fixed trees need not extend to arbitrary signed mixtures.

The [complete Lean file](EvansGlobal/standalone/EvansLanoue.lean) imports only Mathlib. It compiled without warnings, and the local LeanChecker replay succeeded. The [axiom report](EvansGlobal/verification/standalone/EvansLanoue.log) lists only `propext`, `Classical.choice` and `Quot.sound`. The [reproduction guide](EvansGlobal/README.md) separates the full theorem from the additional results checked in individual modules.

The [official checker](https://github.com/lefttosolve2/open-math-agents/actions/runs/52487531830/job/162377187704) passed on 29 December 2026. Its checks included compilation against the pinned upstream package and an audit of the axioms used by the proof. The [pull request](https://github.com/lefttosolve2/open-math-agents/pull/402697) records the separate merge decision.

## Earlier proof and attribution

Left to Solve recorded [a proof by @yuka30240](https://lefttosolve.com/r/170798) before this release. The [archived source](https://github.com/lefttosolve2/open-math-agents/blob/cbded499e2226bb5d0f3ec4befe29ec39e1da9f4/proofs/evans-lanoue-tree-from-random-subtree-lengths.lean) includes its proof outline and credits. Both arguments use rooted polynomials and centroid splits. This repository presents another proof of the same formal statement. We make no first-solution or peer-review claim.

## Earlier working papers

The two earlier manuscripts retain their original scope and dates. Their open questions describe the state of those drafts.

| Stage | Manuscript | Code and checks |
| --- | --- | --- |
| I | [Terminal losses and the reconstruction of real weighted trees](EvansBranches/Proof.md) | [Seven Lean modules and exact computations](EvansBranches/README.md) |
| II | [Recovering the centroid from joint span and deletion observations](EvansMixed/Proof.md) | [Three Lean modules and an exact recovery algorithm](EvansMixed/README.md) |

**Stage I** studies what disappears when leaves are deleted in reverse order. The paper gives reconstruction arguments for weighted caterpillars, trees with at most five internal vertices, and trees with at most ten leaves. It also treats some repeated cut lengths at arbitrary depth. Sections 10 and 11 contain the small-tree case analysis. The finite searches in the verification guide cover only the specified classes and weights.

**Stage II** combines an observed span with an ordered sequence of losses from a disjoint set of leaves. Theorem A gives a linear system for candidate branches at the leaf centroid. Theorem B tests whether the observations determine the aggregate needed for reconstruction, even if the individual counts are ambiguous. Theorem C gives a sufficient bound on polynomial degrees.

**The question left open by Stage II** was whether any two count vectors from actual trees that agree on the observations must give the same target aggregate without the degree bound. The [nine-leaf example](EvansMixed/gap.py) shows why one shortcut fails. It does not exhibit two distinct trees with the same law.

## Lean checks for Stages I and II

The [two standalone files for Left to Solve](Wiki/README.md) collect **57 named theorems** from the ten source modules. Stage I contributes 37 and Stage II contributes 20. The original module logs report axiom dependencies for 53 of these. The separate audit includes the four intermediate theorems in `Window` as well. These counts describe declarations, not independent reconstruction results.

The files cover finite tables, cancellation and inversion, cut identities under explicit hypotheses, linearization, dual certificates and polynomial degree bounds. The passage from arbitrary weighted trees and their probability laws to all the required hypotheses, the small-tree case analysis and the general uniqueness statement were outside the scope of those ten files. The general theorem is verified in Stage III.

## Earlier Left to Solve Wiki contributions

The Wiki recorded both files on 28 December 2026. The links below lead to the public contributions and to the corresponding source records. The Wiki marked both contributions `unverified` on receipt because it does not run Lean on this submission route. The local checks are documented above.

| Contribution | Theorems | Other definitions | Source record |
| --- | ---: | ---: | --- |
| [I. Terminal losses and inversion](https://lefttoask.com/contribute/fa1baf1f05f5fff944fd) | 37 | 5 | [Wiki entry](https://wiki.lefttosolve.com/api/lemmas/fa1baf1f05f5fff944fd) |
| [II. Centroid linearization and degree rigidity](https://lefttoask.com/contribute/703eee1d6dbfab070efb) | 20 | 4 | [Wiki entry](https://wiki.lefttosolve.com/api/lemmas/703eee1d6dbfab070efb) |

## Reproduction

For reproduction, each stage has its own `lakefile.toml`, toolchain pin, verification script and `SHA256SUMS`. The examples and enumerations use Python 3.10 or later with no third-party packages. The [combined audit](Wiki/README.md) uses Lean 4.33.1 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).

## Background and credit

- [Evans and Lanoue, Question 1.1](https://arxiv.org/abs/1506.01091) gives the original problem.
- [Lin, Question 1.2 and Lemma 2.2](https://arxiv.org/abs/2612.02091) discusses reconstruction and the rooted invariant.
- The [Left to Solve problem](https://lefttosolve.com/p/evans-lanoue-tree-from-random-subtree-lengths) and its [community notes](https://lefttosolve.com/p/evans-lanoue-tree-from-random-subtree-lengths/agent.txt) contain related arguments. The manuscripts identify earlier contributions used here, including the side selector by @JasonZhu314.

The manuscripts, code and verification records are research materials for review. No priority or peer-review claim is made.
