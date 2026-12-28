# Verification guide for Terminal losses and the reconstruction of real weighted trees

Public working draft · 28 December 2026

Read [Proof.md](Proof.md) for the mathematical statements, proofs, attribution and the remaining gap. These are research arguments awaiting independent checking. There is no claim of priority, a solution for all trees, peer review, or acceptance by a proof platform.

The observation is the joint history of the spanning lengths of successive uniformly sampled leaves without replacement. The setting is finite trees with positive real lengths, at least two leaves and no degree-two vertices. The statements put no parity condition on internal degrees. In all uniqueness statements the comparison tree ranges over that entire class.

## Main claims and location

| Topic | Paper argument |
|---|---|
| Diameter at most four in number of edges | Sections 1–4 |
| Minimum terminal stars at arbitrary depth | Section 3 |
| All weighted caterpillars, including proportional terminal signals | Section 5 |
| Arbitrary depth with distinct starts or finishes at each lower size | Section 7 |
| At most five internal vertices | Sections 6 and 8 |
| Mixed largest size and a band of mixed sizes with equal pendants | Section 9 |
| At most ten leaves, arbitrary real weights | Sections 10–11, using the preceding lemmas |

The strongest general tool in the note is (9). The signed deletion data at a whole size supply a correction to the rooted polynomial even when the individual side laws cannot be separated. The remaining obstacle is obtaining the baselines at several unresolved levels, especially when extra deletions can exhaust a different branch.

## Formal verification boundary

Seven standalone Lean 4 modules were compiled and their local declarations replayed with leanchecker. The 33 named results below are algebraic or finite-array lemmas. They do not formalize the complete passage from a graph and its probability law to the data in the hypotheses. In particular the tree-level theorems, the unrestricted Evans–Lanoue statement, the analytic separation argument for general dimension, and the full case analysis through ten leaves do not have end-to-end Lean proofs in this package.

| Module | Results with axiom reports | Scope |
|---|---:|---|
| [Window.lean](Window.lean) | 6 | Adjacent-window table inversion, two stems, finite differences and midpoint identities |
| [LeafFiber.lean](LeafFiber.lean) | 5 | Single shift against symmetric background, moment identities and marked recursion |
| [Spine.lean](Spine.lean) | 5 | Contrast separation, two reflections, tag expansion, pair product and factor recovery |
| [Resonance.lean](Resonance.lean) | 6 | Pair-tag discrepancy, reciprocal equations and normalized factors in Section 5.5 |
| [Peeling.lean](Peeling.lean) | 4 | Uniqueness of the interval count table for distinct starts |
| [Aggregate.lean](Aggregate.lean) | 5 | Signed summation, monomial cancellation, telescoping, balanced identity and triangular inversion |
| [Symmetry.lean](Symmetry.lean) | 2 | Two symmetric start planes for cherries and the third pendant calculation |

The attached logs contain the outputs of the axiom reports. Each uses a subset of propext, Classical.choice and Quot.sound. Each replay file records the local module name. The log for Resonance.lean is coupling.log. Source files, logs, toolchain pin and dependency specification are bundled. Compiled object files and third-party dependencies are excluded from the archive.

## Reproduction

The checked versions were Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6) and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. For a fresh directory with elan, Lake and Git, run the following from this directory. The first two commands fetch dependencies and may require substantial disk space. The local run used a preexisting pinned dependency checkout and its cached oleans.

```sh
lake update
lake exe cache get Mathlib.Data.Finset.Max Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Algebra.BigOperators.Group.Finset.Piecewise Mathlib.Algebra.BigOperators.Group.Finset.Sigma Mathlib.Tactic.Abel
lake env python -B verify_lean.py
```

The Python helper calls Lean with two threads and then leanchecker for each module, adding the current directory to LEAN_PATH. It expects a prepared Lake environment. It also checks the printed axiom names. The logs in this archive are from the individual compiler and checker calls.

## Exact computations

Use Python 3.10 or newer, with assertions enabled and no external Python dependencies. Run from this directory. Counts in different tests overlap.

| Command | Record | What was checked |
|---|---|---|
| `python -B screen.py 9` | [nine.log](nine.log) | All 167,219 reduced unrooted isomorphism classes on 3–9 leaves with edge weights 1 or 2. Of these, 167,022 have an odd-degree internal vertex. |
| `python -B resonance.py 11` | [search_ends.log](search_ends.log) | Caterpillars with the ends (1,1) and stem 2, (1,2) and stem 1, all other lengths 1 or 2, on 7–11 leaves. |
| `python -B check_moments.py` | [moments.log](moments.log) | 3,221 trees for marked recursions, including 3,195 with internal cuts for cubic identities. |
| `python -B check_windows.py` | [windows.log](windows.log) | 40 examples and 55 size levels in the adjacent-window decoder. |
| `python -B check_tags.py` | [tags.log](tags.log) | 36 identical-end caterpillars and 8,004 conditional rows for triple restoration. |
| `python -B check_coupling.py` | [coupling_test.log](coupling_test.log) | 120 proportional-end caterpillars and 2,162 distance rows for the two-cherry calculation. |
| `python -B check_peeling.py` | [interval_test.log](interval_test.log) | 7,630 size levels, 11,566 inversions over both directions and five coincident interval examples. |
| `python -B check_aggregate.py` | [aggregate_test.log](aggregate_test.log) | 2,285 test instances with strict cuts, including 592 multiple-level instances. Center coefficients at z = 4 and 9 and signed word extensions. |
| `python -B check_shapes.py` | [shapes.log](shapes.log) | 321 unweighted shapes on 3–10 leaves including 190 at ten leaves. The code checks structural branches and counting constraints. |

The two searches found no collision. In the first, necessary invariants are the number of leaves, total length, pendant inventory and pair distances. Candidate groups then use exact joint counts of the first lengths through successive prefix sizes. All groups separated by the fourth prefix or earlier. In the second, all groups separated by the third prefix or earlier. The additional cases on 10 and 11 leaves number 9,711 and 52,920. In total the searches cover 229,850 distinct weighted classes after removing the overlap at 7–9 leaves. There is no exhaustive weighted enumeration of all 10- or 11-leaf trees here.

The main enumeration roots each tree at its leaf centroid. Without a balanced cut there is an unordered multiset of arms containing strictly fewer than half the leaves each. A balanced cut gives an unordered pair of rooted halves and the cut weight. Arms are generated recursively with at least two child arms at each internal nonroot vertex. Sorting removes sibling permutations. In the specialized search the different ends select an orientation and the interior is a sequence of sorted nonempty pendant groups separated by positive edge lengths.

A finite computation cannot certify the statements over all positive real lengths. The small-leaf proof in Sections 10–11 is independent of the search. SHA256SUMS covers all other archived files.
