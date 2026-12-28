# Evans–Lanoue research package · 28 December 2026

Read [Proof.md](Proof.md) for the precise hypotheses and arguments. This working draft awaits independent scrutiny. We make no claim of priority, peer review or formal verification of the full conjecture.

## Results

- Theorem A gives the linear system (3) for every reduced tree with positive real lengths. It combines an unrooted span with the ordered loss word for a disjoint tail.
- Theorem B gives the target-row test (6). It suffices to recover the aggregate needed for the centroid-rooted polynomial.
- Theorem C is a separate reconstruction theorem under a denominator degree bound. Its corollary covers sufficiently many copies from any fixed finite menu of planted branches. The number of copies needed can depend strongly on the menu.
- The example in gap.py disproves an unrestricted extension of padding by pendant lengths. It does not give two trees with identical laws.

The unresolved issue is whether every feasible difference of two count vectors always has zero image in the target when the degree bound is absent. Passing the linear test on examples does not establish this.

## Lean verification boundary

Three modules compiled individually with Lean 4.33.1 and pinned Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. Each module was replayed with leanchecker. All twenty printed results depend on at most propext, Classical.choice and Quot.sound. The source, axiom reports and replay output are included.

| File | Results | Formal content |
|---|---:|---|
| [ArmCuts.lean](ArmCuts.lean) | 5 | Missing lengths from finite cuts, agreement for large samples, localization and summing the one-arm correction |
| [CentroidMix.lean](CentroidMix.lean) | 7 | High-order products, Euler product rule, linearization, summation into candidate columns, exterior quotient and linear dual certificate |
| [DegreeRigidity.lean](DegreeRigidity.lean) | 8 | Clearing denominators for finite products with repetitions and the polynomial degree rigidity proof |

The finite cut model takes the descendant leaf sets, containment and arm separation as hypotheses. The series calculation takes an abstract commutative ring and Euler identities. The realization of those hypotheses from a graph, the full word-series counting argument, and rooted-tree uniqueness have not been fully formalized. None of these files states an end-to-end Lean theorem for the Evans–Lanoue problem.

After installing the pinned dependencies, the reproduction helper invokes the compiler and checker from this directory. On a fresh installation the first two commands require network and disk space. The original checks used the existing pinned checkout in the local workspace.

```sh
lake update
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.BigOperators.Group.Finset.Sigma Mathlib.Algebra.Polynomial.Derivative Mathlib.Algebra.Polynomial.Degree.Lemmas Mathlib.Data.Real.Basic Mathlib.Tactic.Ring Mathlib.Tactic.Linarith
lake env python -B verify_lean.py
```

## Exact computation

Run Python 3.10 or newer with assertions enabled. No third-party Python dependencies are required. The code uses integers and rational arithmetic. The executions cover integral weights. Rational data may be scaled. The theoretical statement includes arbitrary positive reals.

| Command | Record | Scope |
|---|---|---|
| `python -B gap.py` | [gap.log](gap.log) | Nine-leaf failure of naive padding, followed by correct centroid recovery |
| `python -B recover.py` | [recover.log](recover.log) | All 58 shapes on 3–8 leaves with one deterministic random weight assignment each, plus an eight-leaf example. Every recovered coefficient table compared directly to subset sums |
| `python -B verify.py small 9` | [small.log](small.log) | 131 shapes on 3–9 leaves with two assigned weight patterns each. Direct law, independent subset calculation and the arm recursion checked at two bases |
| `python -B verify.py deep 10` | [deep.log](deep.log) | Four nested arms, two copies of each kind, increasing the number of leaves per arm. This test uses synthetic observable summaries instead of enumerating every full permutation. The largest examples can take several minutes |

The small test produced unique count solutions on 262 instances. In 56 instances the specified side rows alone had smaller rank than the number of candidates, and the added equations gave full rank. The 524 checks use two evaluations for each instance. In the 40-leaf test the numbers of candidate columns, the rank using side rows, the rank after scalar equations, and the rank after one-loss equations were 101, 52, 89, and 101. Counts across different scripts overlap. These tests are neither a complete enumeration of all weight assignments nor an unrestricted proof.

## Using the inverse

[recover.py](recover.py) accepts a dictionary of complete reverse loss words with their permutation counts, for at least three leaves. Each word lists the losses from the last leaf back to the second leaf, including the final drop from the two-leaf distance to zero. Supply positive integer lengths and the exact full law. For example a three-leaf unit star has the following input.

```python
from recover import recover
report, polynomial = recover({(1, 2): 6}, depth=1, bases=(2,))
```

The return value contains a rank report and, when certified, the coefficient table indexed by cardinality and length. A failed linear test returns None for the table. That output is inconclusive. The helper assumes a valid law and is not a general validator of arbitrary dictionaries. Degree and catalogue growth make the method computationally expensive on large heterogeneous inputs.

[mixed.py](mixed.py) implements word shuffles, finite series division, rooted corrections and exact column elimination. [centered.py](centered.py) builds (3). [protocol.py](protocol.py) extracts side measures and the catalogue from an input record. [bench.py](bench.py) and [verify.py](verify.py) implement the independent checks. The SHA256SUMS file lists every other archived file.
