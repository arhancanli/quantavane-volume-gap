# A proof that the Ashtekar-Lewandowski volume operator has no gap

**Arhan Canli** (Quantavane). Preprint, 22 December 2026: [`paper/main.pdf`](paper/main.pdf). Proved in Lean 4. Not peer reviewed.

In loop quantum gravity the volume of a region of space can take only certain values. Is there a smallest one above zero?

**Theorem.** For the volume operator of Ashtekar and Lewandowski there is not. At every five-valent vertex in general position whose edges do not all point into one half of space, the operator has non-zero
eigenvalues as close to zero as one likes. With spins (½, j-½, j, j, j) and n = 2j, the smallest volume is 2√λ₁ in Planck units (up to a fixed constant), where

  ¾ n 2⁻ⁿ ≤ λ₁ ≤ n √(2n+1) 2⁻ⁿ,

so it falls exponentially with the spin and is never zero.

**What was known.** Brunnemann and Rideout ([arXiv 0706.0382](https://arxiv.org/abs/0706.0382), 2007) found this numerically: they saw that there is no gap for exactly this arrangement of edges, and for largest spin up to 9/2 with exactly
these spins. **New here** are the proof, the exact determinant, the two-sided bounds and the exact leading behaviour. We found no earlier proof. If you know one, please open an issue and it will be credited.

**What it does not say.** The statement is about the operator before the dynamics is imposed, not directly about physical states. Other arrangements of five edges, six or more edges in general position, the cubic vertex, and
other volume operators (Rovelli-Smolin, polyhedral) stay open.

## The proof is checked by Lean
The theorem is proved in Lean 4 with Mathlib, starting from the spin matrices, with nothing assumed and only the three standard axioms.

| Statement | Lean name |
|---|---|
| dimension, determinant, bounds, smallest non-zero volume | `QGVol.theorem1` |
| the constant √(3/(8 ln(4/3))) | `QGVol.Q_limit` |
| which arrangements of five edges are covered | `QGVol.geom` |
| volumes below every δ > 0 | `QGVol.volume_no_gap`, `QGVol.volume_no_gap_general` |

[The workflow "Lean proof"](https://github.com/arhancanli/quantavane-volume-gap/actions/workflows/lean.yml) builds everything from the sources on a GitHub machine, searches for gaps, prints the axioms and replays the files through Lean's kernel. To do it yourself (needs
[elan](https://github.com/leanprover/elan)): `cd lean && lake exe cache get && lake build && lake env lean Statements.lean`. What Lean cannot check is whether the definitions say what they should: see `spinM` in `lean/QGVolRep.lean`, `QBR` and `Vol` in
`lean/QGVolVol.lean`, `eps` and `tang` in `lean/QGVolGeom.lean`, and `Inv` in `lean/QGVolMain.lean`. The two corollaries of the paper are not formalised.

There are also two programs in exact arithmetic, Python standard library only: `programs/tensor_check.py` (the operator from its definition, n = 2..5) and `programs/closed_forms.py` (all formulas, n = 2..60). Both end with `ALL CHECKS PASSED`.

## Use of AI
AI tools were used for assistance in all parts of this work: finding and writing the proof, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.
Nobody outside the project has checked it yet.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs: MIT (`LICENSE-CODE`).
