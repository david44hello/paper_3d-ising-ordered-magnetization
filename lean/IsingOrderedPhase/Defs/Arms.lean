-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingOrderedPhase.Defs.Hypotheses

/-!
# The two arm masses in the ordered phase

This interface keeps the inner mass, full outer mass and retained outer mass
separate. The inputs are the scalar estimates from the ghost cut, the cost of
dropping nearby endpoints, the inner arm and remote joining, with the joined
sum bounded by the thermal derivative. The graph and current constructions
yielding these estimates are not formalized here.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingOrderedPhase

/-- Radius of the bands in the ghost cut. -/
noncomputable def cutRadius (r : ℕ) (η : ℝ) : ℕ :=
  ⌊(r : ℝ) ^ (1 - 3 * η)⌋₊

/-- The logarithm of the outer observation radius. -/
noncomputable def observationLog (t : ℝ) : ℝ :=
  Real.log (⌈t ^ (-30 : ℝ)⌉₊ : ℝ)

/-- The scalar bounds used in Section 6.1 at a single temperature. Here `I` is
the inner mass, `O` the sum from the ghost cut, and `F` the outer mass left
after discarding endpoints at distance less than `r`. Remote joining is needed
only above polynomial floors. The exponent ten suffices because the constant
in Proposition 5.3 can be taken at least ten and enlarged to accommodate the
number and positions of the labels. -/
def ArmMassBounds (A : ℕ → ℝ) (E η c C t : ℝ) (r : ℕ) (m d : ℝ) : Prop :=
  let s := cutRadius r η
  ∃ I O F : ℝ,
    c * (A r * (r : ℝ) ^ (-E - η)) ≤ I ∧
    c * ((s : ℝ) ^ 3 * A s ^ 2) ≤ O * (m * observationLog t ^ C) ∧
    O ≤ F + C * (m * ((r : ℝ) ^ 3 * A r)) ∧
    ((r : ℝ) ^ (-10 : ℝ) ≤ I → (r : ℝ) ^ (-10 : ℝ) ≤ F →
      c * (I * F) ≤ A r ^ 2 * d)

/-- The arm estimates from Corollary 2.8, Lemma 4.1 and Proposition 5.3,
including the near-endpoint estimate of Section 6.1 and the derivative
comparison of Section 3. They are required only in the regime of the ghost cut.
Here `d` is the derivative of the spontaneous magnetization. -/
def OrderedArmEstimates (mPlus : ℝ → ℝ) (A : ℕ → ℝ) (βc E : ℝ) : Prop :=
  ∀ η ∈ Ioo (0 : ℝ) (1/10), ∃ α₀ ∈ Ioc (0 : ℝ) (nu E / 2), ∀ α ∈ Ioo 0 α₀,
    ∃ c > 0, ∃ C > 0, ∃ θ > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ᵐ β ∂(volume.restrict (Icc (βc + t / 2) (βc + t))),
        let r := windowRadius E α t
        mPlus β ^ 2 ≤ θ * A (cutRadius r η) → deriv mPlus β ≤ t ^ (-2 : ℝ) →
          ArmMassBounds A E η c C t r (mPlus β) (deriv mPlus β)

end IsingOrderedPhase
