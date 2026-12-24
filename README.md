# A second proof, checked in Lean 4, of Fitch's theorem that the Ashtekar-Lewandowski volume operator has no gap

**Arhan Canli** (Quantavane). Preprint, version 3.1, 24 December 2026: [`paper/main.pdf`](paper/main.pdf). Proved in Lean 4. Not peer reviewed.

**The theorem is due to John Zachary Fitch**: [The Volume Gap at Five-Valent Vertices](https://doi.org/10.5281/zenodo.23589734), dated 22 October 2026, public since 23 October 2026 ([code](https://github.com/johnzfitch/five-valent-volume-gap)).
Fitch has the same spins, the same upper bound, the same leading behaviour and a better lower bound. We found this work on 23 December 2026, after version 2.0 of this paper was public. This repository contains a second proof and a formal proof.

In loop quantum gravity the volume of a region of space can take only certain values. Is there a smallest one above zero?

**Theorem (Fitch).** For the volume operator of Ashtekar and Lewandowski there is not. At certain five-valent vertices the operator has non-zero eigenvalues as close to zero as one likes. With spins (½, j-½, j, j, j) and n = 2j, the smallest volume is 2√λ₁ in Planck units (up to a fixed constant), where

  ¾ n 2⁻ⁿ ≤ λ₁ ≤ n √(2n+1) 2⁻ⁿ,

so it falls exponentially with the spin and is never zero. The upper bound is Fitch's. The lower bound is the one proved here; Fitch's is better, ⅜ n √(2n+1) 2⁻ⁿ.

**What this repository adds**
- a proof in Lean 4 from the spin matrices, of the upper bound, the exact leading behaviour √(3/(8 ln(4/3))) n^(3/2) 2⁻ⁿ and the lower bound above;
- a second proof on paper, by an exact factorisation of the matrix, with closed formulas for the determinant and the inverse;
- the bound λ ≥ (√3/2)√(n+2) for all other eigenvalues;
- the vertices described by their shape: general position, edges not all pointing into one half of space (Fitch describes them by their signs);
- the step from one vertex to the volume of a region.

**What was known before.** Brunnemann and Rideout ([arXiv 0706.0382](https://arxiv.org/abs/0706.0382), 2007) found this numerically: they saw that there is no gap for exactly this arrangement of edges, and for largest spin up to 9/2 with exactly these spins.

**What it does not say.** The statement is about the operator before the dynamics is imposed, not directly about physical states. For other arrangements of edges see Fitch's paper and our preprints on [four to seven edges](https://github.com/arhancanli/quantavane-volume-gap-many-edges) and on [the last five-valent class](https://github.com/arhancanli/quantavane-volume-gap-five-edges).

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
`lean/QGVolVol.lean`, `eps` and `tang` in `lean/QGVolGeom.lean`, and `Inv` in `lean/QGVolMain.lean`. The two corollaries of the paper are not formalised, and neither are Fitch's better lower bound and other theorems.

There are also two programs in exact arithmetic, Python standard library only: `programs/tensor_check.py` (the operator from its definition, n = 2..5) and `programs/closed_forms.py` (all formulas, n = 2..60). Both end with `ALL CHECKS PASSED`.

## Versions
- 3.1 (24 December 2026): wording only; no statement, proof, number or program is changed.
- 3.0 (23 December 2026): the theorem is credited to J. Z. Fitch, whose work we found on this day. New title, abstract and introduction, credits at the theorems, corrected list of open questions. The proofs, the programs and the Lean files are unchanged.
- 2.0 (22 December 2026): proof in Lean 4. The text claimed the theorem as new; that was wrong.
- 1.0 (22 December 2026): first version, with the same wrong claim.

## Use of AI
AI tools were used for assistance in all parts of this work: finding and writing the proof, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.
Nobody outside the project has checked it yet.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs: MIT (`LICENSE-CODE`).
