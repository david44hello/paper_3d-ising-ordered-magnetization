# The Spontaneous Magnetization of the 3D Ising Model Vanishes with Exponent Δ/(3−E)

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (First version: December 17, 2026; This version: December 18, 2026 UTC)  
**Preprint:** [Zenodo (`v3`): 10.5281/zenodo.25388306](https://doi.org/10.5281/zenodo.25388306) · [Zenodo (`v2`): 10.5281/zenodo.25368701](https://doi.org/10.5281/zenodo.25368701) · [Zenodo (`v1`): 10.5281/zenodo.25367928](https://doi.org/10.5281/zenodo.25367928) · [latest version: 10.5281/zenodo.25367927](https://doi.org/10.5281/zenodo.25367927)  
**Lean 4 formalization (`v3`):** https://github.com/david44hello/paper_3d-ising-ordered-magnetization/tree/v3/lean

[Read the v3 paper](paper/3d_ising_ordered_magnetization_v3.pdf) · [v3 LaTeX source](paper/3d_ising_ordered_magnetization_v3.tex)

## Abstract

We prove that the spontaneous magnetization of the zero-field nearest-neighbor Ising ferromagnet on the cubic lattice Z^3 vanishes at the Curie point beta_c with logarithmic exponent beta_mag = Delta/(3-E), where Delta is the spin scaling dimension and E is the least positive spin-even scaling dimension of the critical three-dimensional Ising conformal field theory. Along every power-law field approach h = (beta - beta_c)^(q+o(1)) with 0 < q < infinity as beta > beta_c decreases to beta_c, we also determine the logarithmic exponents of the magnetization and of the magnetic excess pressure, and we identify the crossover to the critical isotherm at q = (3-Delta)/(3-E). When we combine these exponents with the disordered-side exponents nu, gamma and the critical-isotherm exponent delta, we obtain the Widom identity beta_mag(delta - 1) = gamma and the two-sided hyperscaling relation 2*beta_mag + gamma = 3*nu with no scaling ansatz or numerical bootstrap input. To the extent permitted by Lean 4 (Mathlib), these results are formalized in Lean.

## Lean 4 Formalization

The folder [`lean/`](lean/) formalizes the deductions of this paper's main results from its lattice estimates in Lean 4 (7 unconditional theorems and 17 conditional theorems across 24 compared statements, zero custom axioms; checked with `lake comparator` against [`comparator/`](comparator/) using `nanoda 0.4.32`): Theorem 1.1(i)–(iii), Theorem 2.14, Corollary 2.3, Proposition 2.10, display (2.8), and the lower magnetization and pressure bounds of Section 6 are verified from the Ising-model estimates of Sections 2–6, which enter as explicit hypotheses together with the results of [Huang], [Goel], and [LMX] cited in Section 1; the Ising model itself is outside Lean's library. See [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact scope and verification instructions.

## License

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
