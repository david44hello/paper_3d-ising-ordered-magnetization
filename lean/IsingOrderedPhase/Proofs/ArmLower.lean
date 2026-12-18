-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingOrderedPhase.Proofs.ArmGrowth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The spontaneous lower bound from the scalar arm estimates

On a half-interval where the endpoint is small, the same endpoint bound
controls the entire interval by monotonicity. We use it in the outer mass
denominator, obtaining a bound on the derivative itself. This also treats
large derivatives, for which the ghost cut is not available.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingOrderedPhase

/-- The ordered cut and joining estimates force a large derivative on the
small-endpoint branch. -/
theorem p1_arm_growth {Δ E B η α c C θ : ℝ} {A : ℕ → ℝ}
    (hA : CriticalAverageDecay A Δ) (hB : 0 < B) (hη : η < 1 / 10) (hα : α < nu E)
    (hc : 0 < c) (hC : 0 < C) (hθ : 0 < θ) (hgap : p1_Gaps Δ E B η α) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ m d : ℝ, 0 < m → m ≤ t ^ B →
      (m ^ 2 ≤ θ * A (cutRadius (windowRadius E α t) η) → d ≤ t ^ (-2 : ℝ) →
        ArmMassBounds A E η c C t (windowRadius E α t) m d) →
      4 * t ^ (B - 1) ≤ d := by
  have hu : -nu E + α < 0 := by linarith
  have hv : (-nu E + α) * (1 - 3 * η) < 0 := mul_neg_of_neg_of_pos hu (by linarith)
  have hR : p1_Rate (fun t => (windowRadius E α t : ℝ)) (-nu E + α) :=
    (p1_Rate.power _).floor hu
  have hS : p1_Rate (fun t => (cutRadius (windowRadius E α t) η : ℝ))
      ((-nu E + α) * (1 - 3 * η)) := (hR.rpow _).floor hv
  have hAr := hR.average hu hA
  have hAs := hS.average hv hA
  have hD := p1_Rate.power B
  have hL := p1_Rate.observation.rpow C
  have hc' := p1_Rate.const hc
  have hI := hc'.mul (hAr.mul (hR.rpow (-E - η)))
  have hU := (hc'.mul ((hS.npow 3).mul (hAs.npow 2))).div
    ((p1_Rate.const zero_lt_two).mul (hD.mul hL))
  have hfloor := hR.rpow (-10)
  have hnear := (p1_Rate.const hC).mul (hD.mul ((hR.npow 3).mul hAr))
  have hy := (p1_Rate.const (by norm_num : (0 : ℝ) < 4)).mul (p1_Rate.power (B - 1))
  have hjoin := (hc'.mul (hI.mul hU)).div (hAr.npow 2)
  have hguard := (p1_Rate.const hθ).mul hAs
  have hsquare := hD.npow 2
  simp only [zero_add, add_zero, zero_mul, Nat.cast_ofNat] at hI hU hnear hy hjoin hguard hsquare
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hgap
  filter_upwards [hR.1, hAr.1, hL.1, hsquare.lt hguard h₁,
    hy.lt (p1_Rate.power (-2)) (by linarith), hfloor.lt hI h₂, hfloor.lt hU h₃,
    hnear.lt hU h₄, hy.lt hjoin h₅] with t hr ha hl hg hb hi hu' hn hj
  intro m d hm hmD harms
  exact p1_join hc hC hm hmD hr ha hl hg hb harms ⟨hi, hu', hn, hj⟩

/-- A derivative lower bound on the half-interval contradicts a sufficiently
small endpoint, even for a monotone function with a singular part. -/
theorem p1_arm_integrate {mPlus : ℝ → ℝ} {βc t B : ℝ} (ht : 0 < t)
    (hbasic : PlusMagnetizationBasic mPlus βc)
    (hder : ∀ᵐ s ∂(volume.restrict (Icc (βc + t / 2) (βc + t))),
      4 * t ^ (B - 1) ≤ deriv mPlus s) :
    t ^ B ≤ mPlus (βc + t) := by
  let a := βc + t / 2
  let b := βc + t
  have ha : βc < a := by unfold a; linarith
  have hab : a ≤ b := by unfold a b; linarith
  have hmono : MonotoneOn mPlus (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hbasic.1.mono (fun _ hx => ha.trans_le hx.1)
  have htotal := hmono.intervalIntegral_deriv_mem_uIcc
  have hinc := hmono left_mem_uIcc right_mem_uIcc hab
  rw [uIcc_of_le (sub_nonneg.mpr hinc)] at htotal
  calc
    t ^ B ≤ 2 * t ^ B := by linarith [Real.rpow_pos_of_pos ht B]
    _ = ∫ _ in a..b, (4 * t ^ (B - 1)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show t ^ B = t ^ (B - 1) * t by rw [← Real.rpow_add_one ht.ne', sub_add_cancel]]
      unfold a b
      ring
    _ ≤ ∫ s in a..b, deriv mPlus s :=
      intervalIntegral.integral_mono_ae_restrict hab intervalIntegrable_const
        hmono.intervalIntegrable_deriv hder
    _ ≤ mPlus b - mPlus a := htotal.2
    _ ≤ mPlus b := sub_le_self _ (hbasic.2 _ ha).le

/-- Section 6.1 with the scalar cut and joining estimates in place of
the ordered differential inequality. -/
theorem sec_6_1_arm_lower_proof {βc Δ E : ℝ} {mPlus : ℝ → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hbasic : PlusMagnetizationBasic mPlus βc) (harms : OrderedArmEstimates mPlus A βc E) :
    LogLower (fun t => mPlus (βc + t)) (betaMag Δ E) := by
  intro ε hε
  let B := betaMag Δ E + ε
  have hν := p1_nu_pos (show E < 3 by linarith [hdims.2.2.2])
  have hB : nu E * Δ < B := lt_add_of_pos_right _ hε
  have hB' := lt_trans (mul_pos hν (show 0 < Δ by linarith [hdims.1])) hB
  obtain ⟨η, hη, hnear⟩ := ((eventually_mem_nhdsWithin.and
    (eventually_lt_nhds (show (0 : ℝ) < 1 / 10 by norm_num)
      |>.filter_mono nhdsWithin_le_nhds)).and (p1_gaps_small hdims hB)).exists
  obtain ⟨α₀, hα₀, hstep⟩ := harms η hη
  obtain ⟨α, hα, hgap⟩ := ((eventually_mem_nhdsWithin.and
    (eventually_lt_nhds hα₀.1 |>.filter_mono nhdsWithin_le_nhds)).and hnear).exists
  obtain ⟨c, hc, C, hC, θ, hθ, hbound⟩ := hstep α hα
  have hgrowth := p1_arm_growth hA hB' hη.2 (by linarith [hα.2, hα₀.2]) hc hC hθ hgap
  filter_upwards [self_mem_nhdsWithin, hbound, hgrowth] with t ht htarm hforce
  have ht' : 0 < t := ht
  rcases le_total (t ^ B) (mPlus (βc + t)) with h | h
  · exact h
  apply p1_arm_integrate ht' hbasic
  filter_upwards [htarm, ae_restrict_mem measurableSet_Icc] with s hs hmem
  have hs' : βc < s := by linarith [hmem.1]
  exact hforce _ _ (hbasic.2 _ hs') ((hbasic.1 hs' (by simp [ht']) hmem.2).trans h) hs

end IsingOrderedPhase
