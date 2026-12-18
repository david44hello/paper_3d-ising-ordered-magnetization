-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Real

/-!
# Logarithmic exponents and the critical exponents

All exponent assertions of the paper are logarithmic. As `t ↓ 0`, `f t = t ^ (a + o(1))` means:
for every `ε > 0` and all sufficiently small `t > 0`,
`t ^ (a + ε) ≤ f t ≤ t ^ (a - ε)`. The two halves are `LogLower f a` (`f t ≥ t ^ (a + o(1))`) and
`LogUpper f a` (`f t ≤ t ^ (a - o(1))`); `LogExp f a` is their conjunction. For a sequence,
`PowerDecay A p` means `A n = n ^ (-p + o(1))` as `n → ∞`.

The exponents are expressed through the spin dimension `Δ` and the least strictly positive
spin-even dimension `E` of the critical conformal field theory, as in Section 1 of the paper:
`p = 2Δ`, `y_h = 3 - Δ`, `ν = 1 / (3 - E)`, `δ = y_h / Δ`, `γ = (3 - 2Δ) ν`, `β_mag = ν Δ`, and
`w_+(q) = min {ν Δ, q Δ / y_h}`.
-/

@[expose] public section

open Filter Topology

namespace IsingOrderedPhase

/-- `f t ≤ t ^ (a - o(1))` as `t ↓ 0`. -/
def LogUpper (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ t ^ (a - ε)

/-- `f t ≥ t ^ (a + o(1))` as `t ↓ 0`. -/
def LogLower (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ (a + ε) ≤ f t

/-- `f t = t ^ (a + o(1))` as `t ↓ 0`. -/
def LogExp (f : ℝ → ℝ) (a : ℝ) : Prop :=
  LogLower f a ∧ LogUpper f a

/-- `A n = n ^ (-p + o(1))` as `n → ∞`. -/
def PowerDecay (A : ℕ → ℝ) (p : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-p - ε) ≤ A n ∧ A n ≤ (n : ℝ) ^ (-p + ε)

/-- The correlation-length exponent `ν = 1 / (3 - E)`. -/
noncomputable def nu (E : ℝ) : ℝ := 1 / (3 - E)

/-- The magnetic scaling dimension `y_h = 3 - Δ`. -/
def yh (Δ : ℝ) : ℝ := 3 - Δ

/-- The critical isotherm exponent `δ = y_h / Δ = (3 - Δ) / Δ`. -/
noncomputable def deltaIso (Δ : ℝ) : ℝ := yh Δ / Δ

/-- The susceptibility exponent `γ = (3 - 2Δ) ν`. -/
noncomputable def gammaExp (Δ E : ℝ) : ℝ := (3 - 2 * Δ) * nu E

/-- The spontaneous magnetization exponent `β_mag = ν Δ`. -/
noncomputable def betaMag (Δ E : ℝ) : ℝ := nu E * Δ

/-- The ordered equation-of-state exponent `w_+(q) = min {ν Δ, q Δ / y_h}`. -/
noncomputable def wPlus (Δ E q : ℝ) : ℝ := min (nu E * Δ) (q * Δ / yh Δ)

/-- The radius `r = ⌊t ^ (-ν + α)⌋` of the stable window. -/
noncomputable def windowRadius (E α t : ℝ) : ℕ := ⌊t ^ (-nu E + α)⌋₊

/-- The box radius `l = ⌊min {r, h ^ (-1 / y_h)}⌋` of Section 6.2, with `r = ⌊t ^ (-ν + α)⌋`. -/
noncomputable def eosRadius (Δ E α t h : ℝ) : ℕ :=
  ⌊min (windowRadius E α t : ℝ) (h ^ (-1 / yh Δ))⌋₊

end IsingOrderedPhase
