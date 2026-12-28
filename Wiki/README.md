# Standalone Lean files for Left to Solve

Each row gives one self-contained Lean source file, its axiom audit and the local checker record. The target is [Evans–Lanoue tree reconstruction](https://lefttosolve.com/p/evans-lanoue-tree-from-random-subtree-lengths). These contributions consist of reusable lemmas. Neither file proves or refutes the target theorem.

| Stage | Source | Theorems | Axiom audit | Local replay |
| --- | --- | ---: | --- | --- |
| I | [EvansBranches.lean](EvansBranches.lean) | 37 | [Commands](AuditEvansBranches.lean) · [Output](EvansBranches.log) | [leanchecker](EvansBranches.replay) |
| II | [EvansMixed.lean](EvansMixed.lean) | 20 | [Commands](AuditEvansMixed.lean) · [Output](EvansMixed.log) | [leanchecker](EvansMixed.replay) |

The files combine the original modules in the order below. Repeated imports appear once at the top. The axiom queries run separately so that the files sent to the Wiki contain no inspection commands. The declarations and proofs are unchanged.

- Stage I uses `Window`, `LeafFiber`, `Spine`, `Resonance`, `Peeling`, `Aggregate` and `Symmetry` from [EvansBranches](../EvansBranches/README.md).
- Stage II uses `ArmCuts`, `CentroidMix` and `DegreeRigidity` from [EvansMixed](../EvansMixed/README.md).

The audit covers every named theorem, including `Window.residual`, `Window.lower`, `Window.upper` and `Window.contrast`. These four were already part of the original module. Every reported dependency lies in the set `propext`, `Classical.choice`, `Quot.sound`. Some theorems use no axioms.

## Reproduce the local check

Use Lean 4.33.1 and the Mathlib revision pinned in [lakefile.toml](lakefile.toml). With elan, Git and Python 3 installed, run these commands from this directory. The dependency download can be large.

```sh
lake update
lake exe cache get
lake env python -B verify.py
```

The helper runs Lean and `leanchecker` on each file and compares the axiom reports with the saved logs. The original run used an existing checkout of the pinned Mathlib revision. The [checksum list](SHA256SUMS) covers the source files, audit commands and logs in this directory. The Wiki has its own moderation and verification status. A successful local check does not imply acceptance of a solution by Left to Solve.
