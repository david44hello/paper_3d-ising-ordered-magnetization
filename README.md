# The Spontaneous Magnetization of the 3D Ising Model Vanishes with Exponent Δ/(3−E)

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v5  
**Permanent record:** https://mathpreprints.org/RVIJG.XPKDM  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25549398  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25542439  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25367927

[Read the v5 paper](paper/3d_ising_ordered_magnetization_v5.pdf) · [v5 LaTeX source](paper/3d_ising_ordered_magnetization_v5.tex)

## Abstract

We prove that the spontaneous magnetization of the zero-field nearest-neighbor Ising ferromagnet on the cubic lattice Z^3 vanishes at the Curie point beta_c with logarithmic exponent beta_mag = Delta/(3-E), where Delta is the spin scaling dimension and E is the least positive spin-even scaling dimension of the critical three-dimensional Ising conformal field theory. Along every power-law field approach h = (beta - beta_c)^(q+o(1)) with 0 < q < infinity as beta > beta_c decreases to beta_c, we also determine the logarithmic exponents of the magnetization and of the magnetic excess pressure, and we identify the crossover to the critical isotherm at q = (3-Delta)/(3-E). When we combine these exponents with the disordered-side exponents nu, gamma and the critical-isotherm exponent delta, we obtain the Widom identity beta_mag(delta - 1) = gamma and the two-sided hyperscaling relation 2*beta_mag + gamma = 3*nu with no scaling ansatz or numerical bootstrap input.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_3d-ising-ordered-magnetization/tree/v3/lean (checked with `lake comparator` using `nanoda` 0.4.32). 7 of 24 checked statements are proved unconditionally (for critical exponents in the cited ranges, the algebraic identities between the exponents in Theorem 1.1(iii), the crossover formula in Theorem 1.1(ii), the inequality in Remark 2.12, and four consistency checks of the inputs), and 17 (including Theorem 1.1, Theorem 2.14, Corollary 2.3, and Proposition 2.10) are proved from standard properties of the Ising model and estimates that this paper proves by hand, and in part from cited results, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem 1.1, Corollary 2.3, Proposition 2.10, and Theorem 2.14 are not formalized as stated. See [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact scope and verification instructions.

## License

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:50:00 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981230** (`2026-12-22 21:44:16 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:34:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
