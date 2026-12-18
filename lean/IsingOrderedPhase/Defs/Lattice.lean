-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingOrderedPhase.Defs.Hypotheses
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# The lattice `ℤ³` and the first excess scale

Sites of `ℤ³` are functions `Fin 3 → ℤ`, with the maximum norm `|z| = max_i |z_i|`. The zero-field
pair correlation `G β z = ⟨σ_0 σ_z⟩_β` enters as a real function `G : ℝ → (Fin 3 → ℤ) → ℝ`, with
`G_c = G β_c`. Definition 2.2 of the paper (the first excess scale) is then a definition here, and
the inputs about `G` that Corollary 2.3 and Lemma 2.1(b) use are explicit hypotheses.
-/

@[expose] public section

open Filter Topology

namespace IsingOrderedPhase

/-- The maximum norm `|z| = max_i |z_i|` of a site `z ∈ ℤ³`. -/
def supNorm (z : Fin 3 → ℤ) : ℕ :=
  Finset.univ.sup fun i => (z i).natAbs

/-- The site `k e₁ = (k, 0, 0)` of `ℤ³`. -/
def axisPoint (k : ℕ) : Fin 3 → ℤ :=
  fun i => if i = 0 then (k : ℤ) else 0

/-- Definition 2.2 of the paper: the first excess scale `N(β, δ)`, the least integer `n ≥ 1`
such that some `z` with `|z| = n` satisfies `G_β(z) - G_c(z) ≥ δ A_n` (and `0` if there is none). -/
noncomputable def firstExcessScale (G : ℝ → (Fin 3 → ℤ) → ℝ) (A : ℕ → ℝ) (βc β δ : ℝ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ ∃ z, supNorm z = n ∧ δ * A n ≤ G β z - G βc z}

/-- Lemma 2.1(b) of the paper, first clause: `m_+(β)^2 ≤ G_β(z)` for every `z` and `β > β_c`
(positive association of the plus state, with `G_β` the free pair correlation by [Raoufi]). -/
def PlusSquareBelowPair (mPlus : ℝ → ℝ) (G : ℝ → (Fin 3 → ℤ) → ℝ) (βc : ℝ) : Prop :=
  ∀ β > βc, ∀ z, mPlus β ^ 2 ≤ G β z

/-- Pair correlations of `±1` spins are at most one. -/
def PairAtMostOne (G : ℝ → (Fin 3 → ℤ) → ℝ) : Prop :=
  ∀ β z, G β z ≤ 1

/-- Display (1.4) of the paper (from [Goel, (1.3)–(1.4)] and [Huang]), the parts used here:
`A_r > 0` for `r ≥ 1`; `A_u / A_v ≤ C (v/u)^{p_+}` for `1 ≤ u ≤ v`; and `G_c(z) ≤ C A_{|z|}` for
`z ≠ 0`. -/
def CriticalPairBounds (G : ℝ → (Fin 3 → ℤ) → ℝ) (A : ℕ → ℝ) (βc : ℝ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → 0 < A n) ∧
  (∃ C > 0, ∃ pPlus : ℝ, ∀ u v : ℕ, 1 ≤ u → u ≤ v → A u ≤ C * ((v : ℝ) / u) ^ pPlus * A v) ∧
  (∃ C > 0, ∀ z, z ≠ 0 → G βc z ≤ C * A (supNorm z))

/-- The reflection-positivity inequalities in the proof of Lemma 2.1(b), along the first axis:
`G_β(k e₁)^2 ≤ G_β((k-1) e₁) G_β((k+1) e₁)` for `k ≥ 1`. -/
def AxialLogConvex (G : ℝ → (Fin 3 → ℤ) → ℝ) (β : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → G β (axisPoint k) ^ 2 ≤ G β (axisPoint (k - 1)) * G β (axisPoint (k + 1))

end IsingOrderedPhase
