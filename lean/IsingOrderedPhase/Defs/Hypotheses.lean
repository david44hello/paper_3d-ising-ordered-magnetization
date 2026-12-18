-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingOrderedPhase.Defs.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The inputs, as explicit hypotheses

The Ising model on `ℤ³`, its Gibbs states, random-current and random-cluster representations,
and the critical conformal field theory are not in Lean's library, and they are not built here.
The paper's objects enter as real functions:

* `βc : ℝ` is the critical inverse temperature;
* `mPlus : ℝ → ℝ` is the zero-field spontaneous magnetization `β ↦ m_+(β)`;
* `m : ℝ → ℝ → ℝ` is the magnetization `(β, h) ↦ m(β, h)` in a field `h > 0`;
* `P : ℝ → ℝ → ℝ` is the infinite-volume pressure `(β, h) ↦ P(β, h)`;
* `A : ℕ → ℝ` is the averaged critical two-point function `r ↦ A_r`;
* `N : ℝ → ℝ → ℕ` is the first excess scale `(β, δ) ↦ N(β, δ)` of Definition 2.2;
* `χ, ξ : ℝ → ℝ` are the zero-field susceptibility and correlation length on the disordered side.

Each definition below is one input: a cited result, a standard property of the Ising model, or an
estimate that the paper proves with Ising-model arguments (Sections 2–6). Each is a hypothesis of
the theorems that use it; the deductions from them are proved.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingOrderedPhase

/-- The dimension bounds `1/2 < Δ < 3/4` and `2Δ < E < 2.71` (that is, `1 < p < E < 2.71` and
`p < 3/2` with `p = 2Δ`) for the spin dimension `Δ` and the least strictly positive spin-even
dimension `E` of the critical three-dimensional Ising conformal field theory
([Huang, Theorem 1.1]; [Goel, Theorem 1.1]). -/
def CriticalDims (Δ E : ℝ) : Prop :=
  1 / 2 < Δ ∧ Δ < 3 / 4 ∧ 2 * Δ < E ∧ E < 271 / 100

/-- The averaged critical two-point function satisfies `A_r = r ^ (-p + o(1))` with `p = 2Δ`
(display (1.4) of the paper, from [Goel, (1.3)–(1.4)] and [Huang]). -/
def CriticalAverageDecay (A : ℕ → ℝ) (Δ : ℝ) : Prop :=
  PowerDecay A (2 * Δ)

/-- Standard properties of the spontaneous magnetization: `β ↦ m_+(β)` is nondecreasing above
`β_c` (Griffiths' second inequality) and positive there (`β_c` is the infimum of the `β` with
`m_+(β) > 0`). -/
def PlusMagnetizationBasic (mPlus : ℝ → ℝ) (βc : ℝ) : Prop :=
  MonotoneOn mPlus (Set.Ioi βc) ∧ ∀ β > βc, 0 < mPlus β

/-- Corollary 2.3 of the paper (upper bound from the first excess scale): for each tolerance
`δ ∈ (0, δ₀]` there is `C` with `m_+(β_c + t)^2 ≤ C A_{N(β_c + t, δ)}` for all small `t > 0`. -/
def FirstExcessUpper (mPlus : ℝ → ℝ) (A : ℕ → ℝ) (N : ℝ → ℝ → ℕ) (βc : ℝ) : Prop :=
  ∃ δ₀ > 0, ∀ δ ∈ Set.Ioc 0 δ₀, ∃ C > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    mPlus (βc + t) ^ 2 ≤ C * A (N (βc + t) δ)

/-- Proposition 2.10 of the paper, first assertion: for every `ε > 0` there is `δ₁(ε) > 0` such
that for each fixed `0 < δ ≤ δ₁(ε)` there is `c > 0` with `t N(β_c + t, δ) ^ (3 - E + ε) ≥ c` for
all small `t > 0`. -/
def FirstExcessScale (N : ℝ → ℝ → ℕ) (βc E : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ₁ > 0, ∀ δ ∈ Set.Ioc 0 δ₁, ∃ c > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    c ≤ t * (N (βc + t) δ : ℝ) ^ (3 - E + ε)

/-- Proposition 2.11 of the paper, first assertion: for every sufficiently small `δ > 0` there is
`c > 0` with `t N(β_c + t, δ) ^ (3 - p + o(1)) ≥ c` for all small `t > 0`, where `p = 2Δ`. -/
def FirstExcessScaleWeak (N : ℝ → ℝ → ℕ) (βc Δ : ℝ) : Prop :=
  ∃ δ₀ > 0, ∀ δ ∈ Set.Ioc 0 δ₀, ∃ c > 0, ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    c ≤ t * (N (βc + t) δ : ℝ) ^ (3 - 2 * Δ + ε)

/-- Inequality (6.1) of the paper (Section 6.1). Given `ε > 0`, for all small `η > 0` and then all
small `α > 0`: for all small `t > 0` with `m_+(β_c + t) ≤ t ^ (ν Δ + ε)`, at almost every
`s ∈ [β_c + t/2, β_c + t]`,
`m_+(s) m_+'(s) ≥ r ^ (3 - p - E - η (1 + 3 (3 - 2p)) + o(1))`, with `r = ⌊t ^ (-ν + α)⌋` and
`p = 2Δ`. The `o(1)` is as `t ↓ 0`: for every `κ > 0` the bound holds with exponent
`3 - p - E - η (1 + 3 (3 - 2p)) - κ` for all small `t`. -/
def OrderedDiffIneq (mPlus : ℝ → ℝ) (βc Δ E : ℝ) : Prop :=
  ∀ ε > 0, ∃ η₀ > 0, ∀ η ∈ Set.Ioo 0 η₀, ∃ α₀ > 0, ∀ α ∈ Set.Ioo 0 α₀, ∀ κ > 0,
    ∀ᶠ t in 𝓝[>] (0 : ℝ), mPlus (βc + t) ≤ t ^ (betaMag Δ E + ε) →
      ∀ᵐ s ∂(volume.restrict (Set.Icc (βc + t / 2) (βc + t))),
        (windowRadius E α t : ℝ) ^ (3 - 2 * Δ - E - η * (1 + 3 * (3 - 4 * Δ)) - κ) ≤
          mPlus s * deriv mPlus s

/-- Standard properties of the magnetization in a field: for `h > 0`, `β ↦ m(β, h)` is
nondecreasing on `[β_c, ∞)`; for `β ≥ β_c`, `h ↦ m(β, h)` is nondecreasing on `(0, ∞)` (Griffiths'
second inequality); and `m_+(β) = lim_{h ↓ 0} m(β, h)` for `β > β_c` (Section 1 of the paper). -/
def FieldMagnetizationBasic (m : ℝ → ℝ → ℝ) (mPlus : ℝ → ℝ) (βc : ℝ) : Prop :=
  (∀ h > 0, MonotoneOn (fun β => m β h) (Set.Ici βc)) ∧
  (∀ β ≥ βc, MonotoneOn (m β) (Set.Ioi 0)) ∧
  (∀ β > βc, Tendsto (m β) (𝓝[>] 0) (𝓝 (mPlus β)))

/-- The box comparison of Section 6.2 of the paper (first display there): for every small
`α > 0` there is `C` such that for all small `t > 0` and every field `h ∈ (0, 1]`,
`m(β_c + t, h) ≤ C (√A_l + h U_l)` with `U_l = l^3 A_l`, `l = ⌊min {r, h ^ (-1/y_h)}⌋` and
`r = ⌊t ^ (-ν + α)⌋`. -/
def EosBoxUpper (m : ℝ → ℝ → ℝ) (A : ℕ → ℝ) (βc Δ E : ℝ) : Prop :=
  ∃ α₀ > 0, ∀ α ∈ Set.Ioo 0 α₀, ∃ C > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ h ∈ Set.Ioc (0 : ℝ) 1,
    m (βc + t) h ≤
      C * (Real.sqrt (A (eosRadius Δ E α t h)) +
        h * ((eosRadius Δ E α t h : ℝ) ^ 3 * A (eosRadius Δ E α t h)))

/-- The critical isotherm `m(β_c, h) = h ^ (1/δ + o(1))` as `h ↓ 0`, with `δ = (3 - Δ)/Δ`
([LMX, Corollary 1.2], with the critical pair exponent of [Goel, (1.4)]). -/
def CriticalIsotherm (m : ℝ → ℝ → ℝ) (βc Δ : ℝ) : Prop :=
  LogExp (m βc) (1 / deltaIso Δ)

/-- Section 6.2 of the paper, last paragraph: for `β > β_c` and `h > 0` the pressure difference
is the integral of the plus magnetization over the field interval,
`P(β, h) - P(β, 0) = ∫_0^h m(β, s) ds`. -/
def PressureIntegral (P m : ℝ → ℝ → ℝ) (βc : ℝ) : Prop :=
  ∀ β > βc, ∀ h > 0, P β h - P β 0 = ∫ s in (0 : ℝ)..h, m β s

/-- The disordered-side exponents of [Goel, Theorem 1.1]: the zero-field susceptibility and the
correlation length satisfy `χ(β_c - t) = t ^ (-γ + o(1))` and `ξ(β_c - t) = t ^ (-ν + o(1))` as
`t ↓ 0`. -/
def DisorderedExponents (χ ξ : ℝ → ℝ) (βc Δ E : ℝ) : Prop :=
  LogExp (fun t => χ (βc - t)) (-gammaExp Δ E) ∧ LogExp (fun t => ξ (βc - t)) (-nu E)

end IsingOrderedPhase
