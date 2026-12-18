# What to read

This folder proves in Lean 4 the real-variable arguments by which the paper determines the spontaneous magnetization exponent of the three-dimensional Ising model and its ordered-phase equation of state: Theorem 1.1 (i)–(iii), Theorem 2.14, Proposition 2.10, display (2.8) of Proposition 2.11, Corollary 2.3, the last clause of Lemma 2.1(b), Remark 2.12, and the lower magnetization and pressure bounds of Section 6. The Ising model on `ℤ³`, its Gibbs states, random currents and random-cluster representation, and the critical conformal field theory are not in Lean's library and are not built here. The paper's objects enter as real functions, and the cited results, the standard properties of the Ising model, and the Ising-model estimates of the paper that each proof uses enter its statement as explicit, named hypotheses. No theorem uses an axiom other than Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`, and there are no custom axioms. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps the claims of the paper to their theorems, or says that a claim is not formalized.

## The definitions

`IsingOrderedPhase/Defs/Basic.lean`:

- All exponent statements are logarithmic. `LogLower f a` says `f t ≥ t^(a + ε)` for all small `t > 0`, for every `ε > 0`; `LogUpper f a` says `f t ≤ t^(a - ε)`; `LogExp f a` is both, that is `f t = t^(a + o(1))` as `t ↓ 0`. `PowerDecay A p` says `A_n = n^(-p + o(1))` as `n → ∞`.
- The exponents, from the spin dimension `Δ` and the least strictly positive spin-even dimension `E`: `ν = 1/(3 - E)`, `y_h = 3 - Δ`, `δ = y_h/Δ`, `γ = (3 - 2Δ)ν`, `β_mag = νΔ` and `w_+(q) = min {νΔ, qΔ/y_h}`.
- `windowRadius` is `r = ⌊t^(-ν + α)⌋`, and `eosRadius` is `l = ⌊min {r, h^(-1/y_h)}⌋`.

`IsingOrderedPhase/Defs/Hypotheses.lean` names the inputs. The functions are `m_+` (the spontaneous magnetization as a function of `β`), `m(β, h)` (the magnetization in a field `h > 0`), `P(β, h)` (the pressure), `A_r` (the averaged critical two-point function), `N(β, δ)` (the first excess scale), and the disordered-side susceptibility `χ` and correlation length `ξ`.

`IsingOrderedPhase/Defs/Lattice.lean` builds `ℤ³` with the maximum norm, takes the zero-field pair correlation `G(β, z)` as a real function, and defines the first excess scale `N(β, δ)` of Definition 2.2 from it: the least `n ≥ 1` such that some `z` with `|z| = n` has `G(β, z) - G(β_c, z) ≥ δ A_n`.

`IsingOrderedPhase/Defs/Arms.lean` states the scalar estimates of Section 6.1: with `r = ⌊t^(-ν + α)⌋`, `s = ⌊r^(1 - 3η)⌋` and `N_out = ⌈t^(-30)⌉`, there are an inner mass `I`, a cut sum `O` and an outer mass `F` with `I ≥ c A_r r^(-E - η)`, `O m (log N_out)^C ≥ c s³ A_s²`, `O ≤ F + C m r³ A_r`, and `c I F ≤ A_r² m'` once `I, F ≥ r^(-10)`, wherever `m² ≤ θ A_s` and `m' ≤ t^(-2)`.

`IsingOrderedPhase/Defs/Excess.lean` states the inputs of the proof of Proposition 2.10: the lower ratio bound of display (1.4), `A_v ≤ R (v/u)^(-p) A_u` with `p > 1`; and, for each `z` with `|z| = N`, a path `f` from the coupling `β_c` to `β_c + t` on the bonds inside `Q_{KN}` with `f(t) = G(β_c + t, z)`, `f(0) ≤ G(β_c, z) + D A_{(K-1)N}` (the exterior comparison), and derivative equal to a sum of bond responses, at most `C u²` bonds at each distance `u ≤ N` and at most `C (KN)³` farther away, each response at most `C A_N min(u, N)^(-E + κ)` (Lemma 2.9).

## Proved

Each item names the theorem, what it assumes, and what it proves.

Main results:

- **Theorem 1.1(i)** (`thm_1_1_i`). Inputs: the dimension bounds; `A_r = r^(-2Δ + o(1))`; `m_+` nondecreasing and positive above `β_c`; Corollary 2.3; the first assertion of Proposition 2.10; inequality (6.1). Proves: `m_+(β_c + t) = t^(β_mag + o(1))` with `β_mag = Δ/(3 - E)`.
- **Theorem 1.1(i), deeper forms.** `thm_1_1_i_lattice` replaces Corollary 2.3 by its own inputs: `m_+(β)² ≤ G(β, z)` (Lemma 2.1(b), first clause), `G ≤ 1`, and the parts of display (1.4) used, for the scale `N` of Definition 2.2. `thm_1_1_i_deep` also replaces inequality (6.1) by the scalar estimates of `Defs/Arms.lean`. `thm_1_1_i_deepest` also replaces the first assertion of Proposition 2.10 by the inputs of `Defs/Excess.lean`.
- **Theorem 1.1(ii)** (`thm_1_1_ii`, and `thm_1_1_ii_arms` with the scalar estimates in place of (6.1)). Inputs: those of the lower half of (i); Griffiths monotonicity of `m(β, h)` in `β` and in `h`, with `m_+(β) = lim_{h↓0} m(β, h)`; the box comparison of Section 6.2; the critical isotherm `m(β_c, h) = h^(1/δ + o(1))`; the pressure integral `P(β, h) - P(β, 0) = ∫_0^h m(β, s) ds`. Proves: for every `q > 0` and every field `h = t^(q + o(1))`, `m(β_c + t, h) = t^(w_+(q) + o(1))` and `P(β_c + t, h) - P(β_c + t, 0) = t^(q + w_+(q) + o(1))`. `thm_1_1_ii_crossover` proves that `w_+(q)` is `qΔ/y_h` up to `q = ν y_h` and `νΔ` from there on.
- **Theorem 1.1(iii)** (`thm_1_1_iii`): `β_mag(δ - 1) = γ` and `2β_mag + γ = 3ν`. `thm_1_1_iii_exponents` proves the same identities for the exponents of the functions themselves: if `m_+`, the critical isotherm, `χ` and `ξ` have logarithmic exponents `b`, `1/d`, `-g` and `-n`, then `b(d - 1) = g` and `2b + g = 3n`, given the inputs of (i), the critical isotherm, and the disordered-side exponents.

Section 2:

- **Lemma 2.1(b), last clause** (`lemma_2_1_b_axial`): a positive sequence `k ↦ G(β, k e₁)` that is at most one and satisfies `G(β, k e₁)² ≤ G(β, (k-1) e₁) G(β, (k+1) e₁)` is nonincreasing.
- **Corollary 2.3** (`cor_2_3`): `m_+(β_c + t)² ≤ C A_N` for the scale `N` of Definition 2.2. Lean also proves that the defining set of `N` is nonempty.
- **Proposition 2.10, first assertion** (`prop_2_10_i_lattice`): for the scale `N` of Definition 2.2, `t N(β_c + t, δ)^(3 - E + ε) ≥ c` for small `t`, from the inputs of `Defs/Excess.lean`, Lemma 2.1(b) (first clause) and display (1.4). Lean proves that `N` is attained, applies the mean value theorem along the path, sums the bond responses over the shells, chooses the enlargement `K`, and cancels `A_N`.
- **Proposition 2.10, second assertion** (`prop_2_10_ii`): from `t N^(3 - E + ε) ≥ c`, `N(β_c + t, δ) ≥ t^(-ν + α)` for small `t`.
- **Proposition 2.11, display (2.8)** (`prop_2_11`): `m_+(β_c + t) ≤ t^(Δ/(3 - 2Δ) - o(1))`, from Corollary 2.3 and `t N^(3 - 2Δ + o(1)) ≥ c`.
- **Remark 2.12** (`rem_2_12`): `Δ/(3 - 2Δ) < νΔ`.
- **Theorem 2.14** (`thm_2_14`, and `thm_2_14_lattice` for the scale of Definition 2.2): `m_+(β_c + t) ≤ t^(νΔ - o(1))`.

Section 6:

- **Section 6.1** (`sec_6_1_lower`): `m_+(β_c + t) ≥ t^(νΔ + o(1))` from inequality (6.1). Lean integrates the derivative of the nondecreasing function `m_+²` over `[β_c + t/2, β_c + t]`. Inequality (6.1) holds only where `m_+(β_c + t) ≤ t^(νΔ + ε)`, so this row credits the integration, not a derivation of (6.1).
- **Section 6.1 from the scalar estimates** (`sec_6_1_arm_lower`): the same lower bound from the estimates of `Defs/Arms.lean`. Lean does not pass through (6.1). Where `m_+(β_c + t) ≤ t^B` with `B = νΔ + ε`, it checks that the endpoints at distance below `r` can be dropped and that the joining floors are met, and derives `m' ≥ 4 t^(B - 1)` almost everywhere on `[β_c + t/2, β_c + t]`: from the joining bound where `m' ≤ t^(-2)`, and directly where `m' > t^(-2)`. Integrating `m'` gives the bound. The ghost cut, the inner arm and the remote joining themselves are not formalized.
- **Section 6.2, the pressure display** (`sec_6_2_pressure`): `(1/2) h m(β, h/2) ≤ P(β, h) - P(β, 0) ≤ h m(β, h)`.

Checks that are not claims of the paper. Each exhibits, for every allowed `(Δ, E)` and `β_c`, explicit functions that satisfy a set of hypotheses at once, so the theorems using that set are not empty:

- `hypotheses_consistent`: the eleven hypotheses on the real functions used by `thm_1_1_i`, `thm_1_1_ii` and `thm_1_1_iii_exponents`, with power laws. Inequality (6.1) holds there only vacuously, because its premise fails.
- `lattice_hypotheses_consistent`: the seven hypotheses of `thm_1_1_i_lattice`, with a model of the pair correlations on `ℤ³`.
- `deep_hypotheses_consistent`: the eleven hypotheses of `thm_1_1_i_deep` and `thm_1_1_ii_arms`, with the scalar arm estimates holding with both guards and both floors active.
- `excess_hypotheses_consistent`: the twelve model inputs of `thm_1_1_i_deepest`, `prop_2_10_i_lattice` and `thm_1_1_ii_arms`, including the bond-response path, together with the resulting first-excess estimate.

`lemma_2_1_b_axial` holds non-vacuously, for example with `G` identically one.

## What is taken as given

- **The critical three-dimensional Ising conformal field theory** (T. C. Huang, *Construction of the three-dimensional Ising conformal field theory*, hexagonmath.org/2612.02399, Theorem 1.1; C.-M. Chang, R. Liu, W.-J. Ma and F. Xu, hexagonmath.org/2612.03251, Theorem 2.1) and **the disordered-side exponents** (D. Goel, *Thermal critical exponents and hyperscaling proved for 3D Ising magnets*, hexagonmath.org/2612.03280, Theorem 1.1 and (1.3)–(1.4)): the bounds `1/2 < Δ < 3/4` and `2Δ < E < 2.71` (`CriticalDims`); `A_r = r^(-2Δ + o(1))` and the parts of display (1.4) used (`CriticalAverageDecay`, `CriticalPairBounds`); the exponents of `χ` and `ξ` (`DisorderedExponents`).
- **The critical isotherm** (X. Li, W. Mei and A. Xia, *Scaling relations for the three-dimensional Ising model*, arXiv:2612.27027, Corollary 1.2): `m(β_c, h) = h^(1/δ + o(1))` (`CriticalIsotherm`).
- **Standard properties of the Ising model**: Griffiths' second inequality (monotonicity of `m_+` and of `m(β, h)` in `β` and `h`); positivity of `m_+` above `β_c`; `m_+(β) = lim_{h↓0} m(β, h)`; positive association of the plus state with the free pair correlation of A. Raoufi (Ann. Probab. 48 (2020)), `m_+(β)² ≤ G(β, z)`; `G ≤ 1`; the reflection-positivity inequalities along an axis from the proof of Lemma 2.1(b).
- **The paper's Ising-model estimates**, which use the constructions above and are not formalized: Corollary 2.3 (in the rows that do not use `Defs/Lattice.lean`); the first assertion of Proposition 2.10 (in the rows that do not use `Defs/Excess.lean`), or in its place the exterior comparison, the derivative identity along the coupling path and Lemma 2.9; the first assertion of Proposition 2.11; inequality (6.1), or in its place the scalar conclusions of Lemma 4.1, Corollary 2.8, Proposition 5.3, the near-endpoint cost and display (3.2); the box comparison and the pressure integral of Section 6.2.

## Not formalized

Lemma 2.1(a) and (c), the comparison `G(β, z) ≤ G(β, |z| e₁)` and the reflection-positivity inequalities of Lemma 2.1(b), Definition 2.4, Theorem 2.5, Proposition 2.7, Corollary 2.8, Lemma 2.9, the exterior comparison and the coupling path in the proof of Proposition 2.10, the first assertion of Proposition 2.11, Remark 2.13, Lemmas 3.1, 4.1, 5.1 and 5.2, Proposition 5.3, the box comparison and the pressure integral of Section 6.2, and Theorem A.1 with Appendix A. These rest on the Ising model, random currents and the random-cluster representation, which are not in Lean's library. CLAIM_MAP.tsv lists them.

## Other routes

- Section 6.1: the paper argues by contradiction along a sequence. Lean argues directly: for each `ε > 0` and small `t`, either `m_+(β_c + t) > t^(νΔ + ε)` already, or the derivative bound holds on `[β_c + t/2, β_c + t]` and the integral of the derivative of `m_+²`, which is at most its increase, gives the bound.
- Section 6.1 from the scalar estimates: the paper combines the estimates into (6.1), a lower bound on `m m'`, and treats points with `m' > t^(-2)` with the mean-field bound of Duminil-Copin and Tassion. Lean instead bounds `m'` itself from below by `4 t^(B - 1)` on both kinds of points, using the bound on `m` at the upper endpoint, and needs no mean-field bound.
- Theorem 1.1(iii): Lean also proves that a logarithmic exponent is unique, so the identities hold for the exponents of the functions themselves.

## Comparing the statements

[../comparator/Challenge.lean](../comparator/Challenge.lean) repeats the statements of `Paper/Statements.lean` with their proofs left open. See [../comparator/README.md](../comparator/README.md).

## How this release was checked

We built the project from a clean checkout with Lean 4.35.0 and the pinned Mathlib release. For all 24 theorems, `#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`.

`leanchecker` replayed the compiled library. All seven checker runs on the full declaration export passed, using Lean's default and paranoid kernels, Lean4Lean, con-leche, con-ron, the bundled NanoDa and NanoDa 0.4.32.

`lake comparator` accepted all 24 statements in standard and `--paranoid` modes, with NanoDa 0.4.32. Comparator checks the proofs against the Lean statements. We checked the statements and definitions separately against the paper.
