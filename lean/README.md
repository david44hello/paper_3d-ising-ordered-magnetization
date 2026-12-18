# Lean proofs: the spontaneous magnetization exponent of the three-dimensional Ising model

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_3d-ising-ordered-magnetization).

Lean 4 proves, with Lean's three standard axioms only and no custom axioms, the real-variable arguments of the paper, from the cited results, standard properties of the Ising model, and the paper's Ising-model estimates, which enter as explicit hypotheses:

- **Theorem 1.1(i)**: the spontaneous magnetization satisfies `m_+(β_c + t) = t^(Δ/(3 - E) + o(1))`, from the upper bound of Theorem 2.14 and the integration of Section 6.1. The strongest version derives Corollary 2.3 and the first assertion of Proposition 2.10 from pair and bond estimates, then obtains the lower bound directly from the arm estimates.
- **Theorem 1.1(ii)**: the ordered-phase equation of state and the magnetic excess pressure along every path `h = t^(q + o(1))`, with the crossover at `q = ν y_h`.
- **Theorem 1.1(iii)**: the Widom identity and magnetic hyperscaling, also for the exponents of the functions themselves.
- **Corollary 2.3**, **Proposition 2.10**, **Proposition 2.11** (display (2.8)), **Remark 2.12**, **Theorem 2.14**, the last clause of **Lemma 2.1(b)**, and the **Section 6** pressure bounds.

The Ising model on `ℤ³` and the critical conformal field theory are not in Lean's library, so the estimates of Sections 2–6 that rest on them are not formalized. What is proved, what each result assumes, and the definitions: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 24 distinct declarations across 24 mapped rows (14 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
