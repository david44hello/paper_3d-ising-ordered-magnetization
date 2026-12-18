-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingOrderedPhase.Defs.Lattice
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Inputs for interpolation at the first excess scale

The critical decay ratio, the exterior estimate and the derivative along
the interior coupling path enter separately. The path derivative is the sum
of individual bond responses, grouped by integer distance from the nearer
of the two marks, with distances raised to at least one.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingOrderedPhase

/-- The lower ratio bound in (1.4), written without a quotient of averages. -/
def CriticalScaleRatio (A : ℕ → ℝ) : Prop :=
  ∃ p > (1 : ℝ), ∃ R > 0, ∀ u v : ℕ, 1 ≤ u → u ≤ v →
    A v ≤ R * ((v : ℝ) / u) ^ (-p) * A u

/-- For each shell through radius `n`, there are at most `C u²` bonds at
distance `u`. At most `C (K n)³` bonds lie farther away. The response of
each bond is bounded by Lemma 2.9. The response values may depend on the
path parameter, whereas the counts are fixed along the path. -/
def BondResponses (f : ℝ → ℝ) (t a E κ C : ℝ) (K n : ℕ) : Prop :=
  ∃ (count : ℕ → ℕ) (far : ℕ),
    (∀ u ∈ Finset.Icc 1 n, (count u : ℝ) ≤ C * (u : ℝ) ^ 2) ∧
    (far : ℝ) ≤ C * ((K : ℝ) * n) ^ 3 ∧
    ∀ s ∈ Ioo 0 t, ∃ (nearCov : (u : ℕ) → Fin (count u) → ℝ) (farCov : Fin far → ℝ),
      HasDerivAt f ((∑ u ∈ Finset.Icc 1 n, ∑ i, nearCov u i) + ∑ i, farCov i) s ∧
      (∀ u ∈ Finset.Icc 1 n, ∀ i, |nearCov u i| ≤ C * a * (u : ℝ) ^ (-E + κ)) ∧
      ∀ i, |farCov i| ≤ C * a * (n : ℝ) ^ (-E + κ)

/-- The path varies only the interior couplings on the way to `βc + t`.
Its starting value is bounded by the exterior comparison in the proof of
Proposition 2.10, with a constant independent of the enlargement `K`.
No excess inequality at the terminal site is assumed here. -/
def HeatedBondPath (G : ℝ → (Fin 3 → ℤ) → ℝ) (A : ℕ → ℝ) (βc E : ℝ) : Prop :=
  ∀ κ > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, ∃ D > 0, ∀ K : ℕ, 10 ≤ K →
    ∃ C > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      let n := firstExcessScale G A βc (βc + t) δ
      ∀ z, supNorm z = n →
        ∃ f : ℝ → ℝ, f t = G (βc + t) z ∧ f 0 ≤ G βc z + D * A ((K - 1) * n) ∧
          ContinuousOn f (Icc 0 t) ∧ BondResponses f t (A n) E κ C K n

end IsingOrderedPhase
