-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingOrderedPhase.Proofs.PowerTools
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integration on the ordered side

The increasing square of the spontaneous magnetization need not be absolutely
continuous. Its total increase dominates the integral of its derivative.
The derivative lower bound is used only on the branch where the magnetization
at the upper endpoint is small.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingOrderedPhase

/-- Integrate a positive lower bound on the product of a function and its derivative.
The assumption holds almost everywhere on a single temperature interval. -/
theorem p1_integrate {f : ℝ → ℝ} {βc t L : ℝ} (ht : 0 < t) (hL : 0 < L)
    (hf : PlusMagnetizationBasic f βc)
    (hd : ∀ᵐ s ∂(volume.restrict (Icc (βc + t / 2) (βc + t))), L ≤ f s * deriv f s) :
    t * L ≤ (f (βc + t)) ^ 2 := by
  let a := βc + t / 2
  let b := βc + t
  have ha : βc < a := by unfold a; linarith
  have hab : a ≤ b := by unfold a b; linarith
  let g := fun s => (f s) ^ 2
  have hmono : MonotoneOn g (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro x hx y hy hxy
    have hx' := ha.trans_le hx.1
    have hy' := ha.trans_le hy.1
    exact pow_le_pow_left₀ (hf.2 x hx').le (hf.1 hx' hy' hxy) 2
  have hder : (fun _ => 2 * L) ≤ᵐ[volume.restrict (Icc a b)] deriv g := by
    filter_upwards [hd] with s hs
    have hdiff : DifferentiableAt ℝ f s := by
      by_contra hn
      rw [deriv_zero_of_not_differentiableAt hn, mul_zero] at hs
      exact (not_le.mpr hL) hs
    have hg : deriv g s = 2 * f s * deriv f s := by
      simpa [g, Pi.pow_def] using (hdiff.hasDerivAt.pow 2).deriv
    rw [hg, mul_assoc]
    exact mul_le_mul_of_nonneg_left hs zero_le_two
  have htotal := hmono.intervalIntegral_deriv_mem_uIcc
  have hinc : g a ≤ g b := hmono (left_mem_uIcc) (right_mem_uIcc) hab
  rw [uIcc_of_le (sub_nonneg.mpr hinc)] at htotal
  calc
    t * L = ∫ _ in a..b, (2 * L) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      unfold a b
      ring
    _ ≤ ∫ s in a..b, deriv g s :=
      intervalIntegral.integral_mono_ae_restrict hab intervalIntegrable_const
        hmono.intervalIntegrable_deriv hder
    _ ≤ g b - g a := htotal.2
    _ ≤ g b := sub_le_self _ (sq_nonneg _)

/-- Rounding a large positive radius down loses at most a fixed factor at any
real power. Negative powers require no loss. -/
theorem p1_floor_factor (z : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → x ^ z ≤ C * (⌊x⌋₊ : ℝ) ^ z := by
  rcases le_total 0 z with hz | hz
  · refine ⟨2 ^ z, Real.rpow_pos_of_pos zero_lt_two _, ?_⟩
    intro x hx
    rw [← Real.mul_rpow zero_le_two (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (by linarith) (by linarith [Nat.sub_one_lt_floor x]) hz
  · refine ⟨1, one_pos, ?_⟩
    intro x hx
    rw [one_mul]
    exact Real.rpow_le_rpow_of_nonpos (by linarith [Nat.sub_one_lt_floor x])
      (Nat.floor_le (by linarith)) hz

/-- A strict gap in exponents absorbs the rounding loss after integration. -/
theorem p1_window_lower {a E α z : ℝ} (hα : α < nu E)
    (hgap : 1 + (-nu E + α) * z < 2 * a) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (t ^ a) ^ 2 ≤ t * (windowRadius E α t : ℝ) ^ z ∧
      0 < (windowRadius E α t : ℝ) ^ z := by
  obtain ⟨C, hC, hfloor⟩ := p1_floor_factor z
  have hdiv := tendsto_rpow_neg_nhdsGT_zero (show -nu E + α < 0 by linarith)
  filter_upwards [self_mem_nhdsWithin, hdiv.eventually (eventually_ge_atTop 2),
    p1_absorb hgap C] with t ht hlarge hcmp
  have ht' : 0 < t := ht
  change (2 : ℝ) ≤ t ^ (-nu E + α) at hlarge
  constructor
  · rw [p1_sq ht']
    apply le_of_mul_le_mul_left _ hC
    rw [Real.rpow_add ht', Real.rpow_one, Real.rpow_mul ht'.le (-nu E + α) z] at hcmp
    refine hcmp.le.trans ?_
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hfloor _ hlarge) ht'.le
  · apply Real.rpow_pos_of_pos
    unfold windowRadius
    linarith [Nat.sub_one_lt_floor (t ^ (-nu E + α))]

/-- Integration with the three small parameters chosen in the order of
the differential estimate. -/
theorem sec_6_1_lower_proof {βc Δ E : ℝ} {mPlus : ℝ → ℝ} (hdims : CriticalDims Δ E)
    (hbasic : PlusMagnetizationBasic mPlus βc) (hineq : OrderedDiffIneq mPlus βc Δ E) :
    LogLower (fun t => mPlus (βc + t)) (betaMag Δ E) := by
  intro ε hε
  have hE : E < 3 := by linarith [hdims.2.2.2]
  let z := fun η : ℝ => 3 - 2 * Δ - E - η * (1 + 3 * (3 - 4 * Δ))
  let B := 2 * (betaMag Δ E + ε)
  have hbase : 1 + -nu E * z 0 < B := by
    unfold z B betaMag
    nlinarith [p1_nu_mul hE]
  obtain ⟨η₀, hη₀, hηstep⟩ := hineq ε hε
  obtain ⟨η, hη, hgapη⟩ := p1_perturb (f := fun η => 1 + -nu E * z η)
    hη₀ (by unfold z; fun_prop) hbase
  obtain ⟨α₀, hα₀, hαstep⟩ := hηstep η hη
  obtain ⟨α, hα, hgapα⟩ := p1_perturb (f := fun α => 1 + (-nu E + α) * z η)
    (b := B) (lt_min hα₀ (p1_nu_pos hE)) (by fun_prop) (by simpa using hgapη)
  obtain ⟨κ, hκ, hgapκ⟩ := p1_perturb (f := fun κ => 1 + (-nu E + α) * (z η - κ))
    (b := B) zero_lt_one (by fun_prop) (by simpa using hgapα)
  obtain ⟨hα₁, hα₂⟩ := lt_min_iff.mp hα.2
  have hsmall := hαstep α ⟨hα.1, hα₁⟩ κ hκ.1
  filter_upwards [self_mem_nhdsWithin, hsmall, p1_window_lower hα₂ hgapκ]
    with t ht htiny hwin
  have ht' : 0 < t := ht
  rcases le_total (t ^ (betaMag Δ E + ε)) (mPlus (βc + t)) with h | h
  · exact h
  · have hs := p1_integrate ht' hwin.2 hbasic (htiny h)
    exact le_of_sq_le_sq (hwin.1.trans hs) (hbasic.2 _ (by linarith)).le

end IsingOrderedPhase
