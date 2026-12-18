-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingOrderedPhase.Proofs.ArmPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation of the orders in the ghost cut

If the endpoint is bounded by a power of order `B > ν Δ`, the near-endpoint
cost has strictly higher order than the full outer lower bound. The retained
inner and outer bounds then force more growth than the endpoint permits.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingOrderedPhase

/-- The five strict comparisons needed at the two radii: the smallness test,
the two polynomial floors, the near-endpoint loss and the integrated response. -/
def p1_Gaps (Δ E B η α : ℝ) : Prop :=
  let u := -nu E + α
  let v := u * (1 - 3 * η)
  let ar := u * -(2 * Δ)
  let av := v * -(2 * Δ)
  let i := ar + u * (-E - η)
  let o := v * 3 + av * 2 - B
  av < B * 2 ∧ i < u * (-10) ∧ o < u * (-10) ∧
    o < B + (u * 3 + ar) ∧ i + o - ar * 2 < B - 1

theorem p1_gaps_small {Δ E B : ℝ} (hdims : CriticalDims Δ E) (hB : nu E * Δ < B) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ α in 𝓝[>] (0 : ℝ), p1_Gaps Δ E B η α := by
  have hE : E < 3 := by linarith [hdims.2.2.2]
  have hν := p1_nu_pos hE
  have hzero : p1_Gaps Δ E B 0 0 := by
    have hΔ := hdims.2.1
    have h₁ := mul_lt_mul_of_pos_left hΔ hν
    have h₂ := mul_lt_mul_of_pos_left hE hν
    have h₃ := p1_nu_mul hE
    unfold p1_Gaps
    dsimp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hnear : ∀ᶠ x : ℝ × ℝ in 𝓝 (0, 0), p1_Gaps Δ E B x.1 x.2 := by
    unfold p1_Gaps
    dsimp only
    rcases hzero with ⟨h₁, h₂, h₃, h₄, h₅⟩
    refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_)))
    all_goals apply ContinuousAt.eventually_lt <;> first | fun_prop | assumption
  rw [nhds_prod_eq] at hnear
  exact (hnear.filter_mono (prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)).curry

/-- At one temperature, carry out the subtraction of the near mass and use
remote joining, once the scale comparisons have been checked. -/
theorem p1_join {A : ℕ → ℝ} {E η c C θ t m d D Y : ℝ} {r : ℕ}
    (hc : 0 < c) (hC : 0 < C) (hm : 0 < m) (hmD : m ≤ D)
    (hr : 0 < (r : ℝ)) (ha : 0 < A r) (hL : 0 < observationLog t ^ C)
    (hsmall : D ^ 2 < θ * A (cutRadius r η)) (hbig : Y < t ^ (-2 : ℝ))
    (harms : m ^ 2 ≤ θ * A (cutRadius r η) → d ≤ t ^ (-2 : ℝ) →
      ArmMassBounds A E η c C t r m d)
    (hcomp :
      let s := cutRadius r η
      let I₀ := c * (A r * (r : ℝ) ^ (-E - η))
      let U := c * ((s : ℝ) ^ 3 * A s ^ 2) / (2 * (D * observationLog t ^ C))
      (r : ℝ) ^ (-10 : ℝ) < I₀ ∧ (r : ℝ) ^ (-10 : ℝ) < U ∧
      C * (D * ((r : ℝ) ^ 3 * A r)) < U ∧ Y < c * (I₀ * U) / A r ^ 2) :
    Y ≤ d := by
  by_cases hd : d ≤ t ^ (-2 : ℝ)
  · obtain ⟨I, O, F, hi, ho, hn, hj⟩ :=
      harms ((pow_le_pow_left₀ hm.le hmD 2).trans hsmall.le) hd
    let s := cutRadius r η
    let T := c * ((s : ℝ) ^ 3 * A s ^ 2)
    let L := observationLog t ^ C
    let U := T / (2 * (D * L))
    obtain ⟨hI, hU, hnear, hY⟩ := hcomp
    have hD := hm.trans_le hmD
    have hO : 0 ≤ O :=
      nonneg_of_mul_nonneg_left (le_trans (show 0 ≤ T by unfold T; positivity) ho) (mul_pos hm hL)
    have hdouble : 2 * U ≤ O := by
      have hT : T ≤ O * (D * L) :=
        ho.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmD hL.le) hO)
      rw [show 2 * U = T / (D * L) by unfold U; rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]]
      exact (div_le_iff₀ (mul_pos hD hL)).mpr hT
    have hcost : C * (m * ((r : ℝ) ^ 3 * A r)) < U :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hmD (by positivity)) hC.le) hnear
    have hF : U ≤ F := by linarith only [hdouble, hcost, hn]
    have hf := Real.rpow_pos_of_pos hr (-10 : ℝ)
    have hj' := hj (hI.le.trans hi) (hU.le.trans hF)
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    rw [mul_comm _ Y]
    exact ((lt_div_iff₀ (sq_pos_of_pos ha)).mp hY).le.trans
      ((mul_le_mul_of_nonneg_left
        (mul_le_mul hi hF (hf.trans hU).le ((hf.trans hI).trans_le hi).le) hc.le).trans hj')
  · exact hbig.le.trans (not_le.mp hd).le

end IsingOrderedPhase
