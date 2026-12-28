# Reconstructing weighted trees from random subtree lengths

**Two working papers on the Evans–Lanoue question** · 28 December 2026 · [holy-liu](https://github.com/holy-liu) · Prepared with OpenAI Codex

Order the leaves of a tree uniformly at random. After each new leaf, record the total length of the smallest subtree spanning the leaves seen so far. Does the **joint distribution of this entire sequence** determine the tree, including its edge lengths?

We consider finite trees with at least two leaves, positive real edge lengths and no degree-two vertices. We allow repeated lengths and both odd and even internal degrees. **The unrestricted question remains unresolved in this work.** These drafts invite independent checking. The tree-level arguments are written in English. The Lean files verify specific steps under their stated hypotheses.

## Read the papers

| Stage | Manuscript | Code and checks |
| --- | --- | --- |
| I | [Terminal losses and the reconstruction of real weighted trees](EvansBranches/Proof.md) | [Seven Lean modules and exact computations](EvansBranches/README.md) |
| II | [Recovering the centroid from joint span and deletion observations](EvansMixed/Proof.md) | [Three Lean modules and an exact recovery algorithm](EvansMixed/README.md) |

**Stage I** studies what disappears when leaves are deleted in reverse order. The paper gives reconstruction arguments for weighted caterpillars, trees with at most five internal vertices, and trees with at most ten leaves. It also treats some repeated cut lengths at arbitrary depth. Sections 10 and 11 contain the small-tree case analysis. The finite searches in the verification guide cover only the specified classes and weights.

**Stage II** combines an observed span with an ordered sequence of losses from a disjoint set of leaves. Theorem A gives a linear system for candidate branches at the leaf centroid. Theorem B tests whether the observations determine the aggregate needed for reconstruction, even if the individual counts are ambiguous. Theorem C gives a sufficient bound on polynomial degrees.

**The remaining gap** is whether any two count vectors from actual trees that agree on the observations must give the same target aggregate without the degree bound. The [nine-leaf example](EvansMixed/gap.py) shows why one shortcut fails. It does not exhibit two distinct trees with the same law.

## What Lean checks

The [two standalone files for Left to Solve](Wiki/README.md) collect **57 named theorems** from the ten source modules. Stage I contributes 37 and Stage II contributes 20. The original module logs report axiom dependencies for 53 of these. The separate audit includes the four intermediate theorems in `Window` as well. These counts describe declarations, not independent reconstruction results.

The files cover finite tables, cancellation and inversion, cut identities under explicit hypotheses, linearization, dual certificates and polynomial degree bounds. The passage from arbitrary weighted trees and their probability laws to all the required hypotheses, the small-tree case analysis and the general uniqueness statement have no end-to-end Lean proof here.

## Left to Solve contributions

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
- The [Left to Solve problem](https://lefttosolve.com/p/evans-lanoue-tree-from-random-subtree-lengths) and its [community notes](https://lefttosolve.com/p/evans-lanoue-tree-from-random-subtree-lengths/agent.txt) contain related arguments. Both manuscripts identify earlier contributions used here, including the side selector by @JasonZhu314.

The manuscripts, code and verification records are research materials for review. No priority or peer-review claim is made.
