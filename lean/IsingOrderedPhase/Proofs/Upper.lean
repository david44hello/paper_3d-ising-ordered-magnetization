-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingOrderedPhase.Proofs.PowerTools
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The first excess scale and the two upper bounds

A bound on the growth of the first excess scale forces a power bound on the
magnetization. The screened and unscreened arguments use the same deduction
with different exponents in the scale estimate.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingOrderedPhase

/-- Invert the lower bound on the product of temperature increment and scale power. -/
theorem p1_scale {βc E : ℝ} {N : ℝ → ℝ → ℕ} (hE : E < 3)
    (hN : FirstExcessScale N βc E) {α : ℝ} (hα : 0 < α) :
    ∃ δα > 0, ∀ δ ∈ Ioc 0 δα, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ^ (-nu E + α) ≤ (N (βc + t) δ : ℝ) := by
  obtain ⟨ε, hε, hgap⟩ := p1_perturb
    (f := fun ε => -(1 + (-nu E + α) * (3 - E + ε))) (b := 0) zero_lt_one
    (by fun_prop) (by nlinarith [p1_nu_mul hE, mul_pos hα (sub_pos.mpr hE)])
  have hpos : 0 < 3 - E + ε := add_pos (sub_pos.mpr hE) hε.1
  have hpow : 0 < 1 + (-nu E + α) * (3 - E + ε) := neg_neg_iff_pos.mp hgap
  obtain ⟨δα, hδα, hscale⟩ := hN ε hε.1
  refine ⟨δα, hδα, ?_⟩
  intro δ hδ
  obtain ⟨c, hc, hNδ⟩ := hscale δ hδ
  filter_upwards [self_mem_nhdsWithin, hNδ, p1_absorb hpow c⁻¹] with t ht hprod hsmall
  have ht' : 0 < t := ht
  rw [Real.rpow_zero, inv_mul_lt_iff₀ hc, mul_one, Real.rpow_add ht',
      Real.rpow_one, Real.rpow_mul ht'.le] at hsmall
  by_contra! h
  exact (not_lt.mpr hprod) ((mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (Nat.cast_nonneg _) h hpos) ht').trans hsmall)

/-- The scale estimate with the energy dimension. -/
theorem prop_2_10_ii_proof {βc Δ E : ℝ} {N : ℝ → ℝ → ℕ} (hdims : CriticalDims Δ E)
    (hN : FirstExcessScale N βc E) :
    ∀ α > 0, ∃ δα > 0, ∀ δ ∈ Set.Ioc 0 δα, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ^ (-nu E + α) ≤ (N (βc + t) δ : ℝ) := by
  exact fun _ hα => p1_scale (by linarith [hdims.2.2.2]) hN hα

/-- The comparison at the first excess scale only needs the upper half of
the critical power bound, since the scale diverges. -/
theorem p1_upper {βc Δ E : ℝ} {mPlus : ℝ → ℝ} {A : ℕ → ℝ} {N : ℝ → ℝ → ℕ}
    (hΔ : 0 < Δ) (hE : E < 3) (hA : CriticalAverageDecay A Δ)
    (hcor : FirstExcessUpper mPlus A N βc) (hN : FirstExcessScale N βc E) :
    LogUpper (fun t => mPlus (βc + t)) (nu E * Δ) := by
  intro ε hε
  obtain ⟨α, hα, hgap⟩ := p1_perturb
    (f := fun α => -((-nu E + α) * (-(2 * Δ) + α))) (b := -(2 * (nu E * Δ - ε)))
    (lt_min (p1_nu_pos hE) (mul_pos zero_lt_two hΔ)) (by fun_prop) (by linarith)
  have hneg : -nu E + α < 0 := by linarith [(lt_min_iff.mp hα.2).1]
  have hdec : -(2 * Δ) + α ≤ 0 := by linarith [(lt_min_iff.mp hα.2).2]
  obtain ⟨δα, hδα, hscale⟩ := p1_scale hE hN hα.1
  obtain ⟨δ₀, hδ₀, hbound⟩ := hcor
  let δ := min δα δ₀
  have hδ : 0 < δ := lt_min hδα hδ₀
  obtain ⟨C, hC, hcomp⟩ := hbound δ ⟨hδ, min_le_right _ _⟩
  have hrad := hscale δ ⟨hδ, min_le_left _ _⟩
  have hdiv : Tendsto (fun t => N (βc + t) δ) (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [hrad,
      (tendsto_rpow_neg_nhdsGT_zero hneg).eventually (eventually_ge_atTop (n : ℝ))]
      with t ht hn
    exact Nat.cast_le.mp (hn.trans ht)
  filter_upwards [self_mem_nhdsWithin, hrad, hcomp, hdiv.eventually (hA α hα.1),
    p1_absorb (neg_lt_neg_iff.mp hgap) C] with t ht hNt hm hAt hct
  have ht' : 0 < t := ht
  have hs : mPlus (βc + t) ^ 2 ≤ (t ^ (nu E * Δ - ε)) ^ 2 := by
    rw [p1_sq ht']
    refine hm.trans ((mul_le_mul_of_nonneg_left ?_ hC.le).trans hct.le)
    rw [Real.rpow_mul ht'.le]
    exact hAt.2.trans (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht' _) hNt hdec)
  exact le_of_sq_le_sq hs (Real.rpow_pos_of_pos ht' _).le

/-- Without screening, use the pair exponent in place of the energy dimension. -/
theorem prop_2_11_proof {βc Δ E : ℝ} {mPlus : ℝ → ℝ} {A : ℕ → ℝ} {N : ℝ → ℝ → ℕ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hcor : FirstExcessUpper mPlus A N βc) (hweak : FirstExcessScaleWeak N βc Δ) :
    LogUpper (fun t => mPlus (βc + t)) (Δ / (3 - 2 * Δ)) := by
  have hscale : FirstExcessScale N βc (2 * Δ) := by
    obtain ⟨δ₀, hδ₀, h⟩ := hweak
    intro ε hε
    refine ⟨δ₀, hδ₀, ?_⟩
    intro δ hδ
    obtain ⟨c, hc, H⟩ := h δ hδ
    exact ⟨c, hc, H ε hε⟩
  rw [show Δ / (3 - 2 * Δ) = nu (2 * Δ) * Δ by unfold nu; ring]
  exact p1_upper (by linarith [hdims.1]) (by linarith [hdims.2.1]) hA hcor hscale

/-- The sharp upper bound uses the screened power. -/
theorem thm_2_14_proof {βc Δ E : ℝ} {mPlus : ℝ → ℝ} {A : ℕ → ℝ} {N : ℝ → ℝ → ℕ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hcor : FirstExcessUpper mPlus A N βc) (hN : FirstExcessScale N βc E) :
    LogUpper (fun t => mPlus (βc + t)) (betaMag Δ E) := by
  exact p1_upper (by linarith [hdims.1]) (by linarith [hdims.2.2.2]) hA hcor hN

end IsingOrderedPhase
