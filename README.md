# The Spontaneous Magnetization of the 3D Ising Model Vanishes with Exponent Δ/(3−E)

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 17, 2026; This version: December 18, 2026 UTC)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25368701](https://doi.org/10.5281/zenodo.25368701) · [Zenodo (`v1`): 10.5281/zenodo.25367928](https://doi.org/10.5281/zenodo.25367928) · [latest version: 10.5281/zenodo.25367927](https://doi.org/10.5281/zenodo.25367927)  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_3d-ising-ordered-magnetization/tree/v2/lean

[Read the v2 paper](paper/3d_ising_ordered_magnetization_v2.pdf) · [v2 LaTeX source](paper/3d_ising_ordered_magnetization_v2.tex)

## Abstract

Building on the recent construction of the critical three-dimensional Ising conformal field theory, we prove that the spontaneous magnetization of the zero-field nearest-neighbor Ising ferromagnet on the cubic lattice vanishes at the Curie point with (logarithmic) exponent β_mag = Δ/(3 − E), where Δ is the scaling dimension of the spin field and E is the least positive scaling dimension in the spin-flip-even (ℤ₂-even) sector of this theory. We also determine the exponents of the magnetization and of the magnetic excess pressure as the inverse temperature β decreases to its critical value β_c in a positive field h, along every power-law approach h = (β − β_c)^{q+o(1)} with 0 < q < ∞; this includes the crossover to the critical isotherm. Combined with the previously established disordered-side exponents ν, γ and critical-isotherm exponent δ, this yields the Widom relation β_mag(δ − 1) = γ and the hyperscaling relation 2β_mag + γ = 3ν, with β_mag measured on the ordered side (β > β_c) and ν, γ on the disordered side (β < β_c). No scaling ansatz or numerical bootstrap data are assumed. To the extent permitted by Lean 4 (Mathlib), these results are formalized in Lean.

## Lean 4 Formalization

The folder [`lean/`](lean/) formalizes the deductions of this paper's main results from its lattice estimates in Lean 4 (7 unconditional theorems and 17 conditional theorems across 24 compared statements, zero custom axioms; checked with `lake comparator` against [`comparator/`](comparator/) using `nanoda 0.4.32`): Theorem 1.1(i)–(iii), Theorem 2.14, Corollary 2.3, Proposition 2.10, display (2.8), and the lower magnetization and pressure bounds of Section 6 are verified from the Ising-model estimates of Sections 2–6, which enter as explicit hypotheses together with the results of [Huang], [Goel], and [LMX] cited in Section 1; the Ising model itself is outside Lean's library. See [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact scope and verification instructions.

## License

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
