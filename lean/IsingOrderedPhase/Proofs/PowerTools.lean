-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingOrderedPhase.Defs.Hypotheses
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small perturbations of exponents

Strict exponent gaps absorb fixed factors as the temperature increment tends to zero.
The perturbation lemma allows each small parameter to depend on the preceding choices.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingOrderedPhase

theorem p1_absorb {a b : ℝ} (h : b < a) (C : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), C * t ^ a < t ^ b := by
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr h)).eventually (eventually_gt_atTop C)]
    with t ht hC
  have ht' : 0 < t := ht
  calc
    C * t ^ a < t ^ (b - a) * t ^ a :=
      mul_lt_mul_of_pos_right hC (Real.rpow_pos_of_pos ht' _)
    _ = t ^ b := by rw [← Real.rpow_add ht', sub_add_cancel]

theorem p1_perturb {f : ℝ → ℝ} {u b : ℝ} (hu : 0 < u)
    (hf : ContinuousAt f 0) (hb : f 0 < b) :
    ∃ x ∈ Ioo 0 u, f x < b := by
  have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
    hf.tendsto.mono_left nhdsWithin_le_nhds
  exact ((eventually_mem_nhdsWithin.and
    (eventually_lt_nhds hu |>.filter_mono nhdsWithin_le_nhds)).and
    (hlim.eventually (gt_mem_nhds hb))).exists

theorem p1_nu_pos {E : ℝ} (hE : E < 3) : 0 < nu E :=
  div_pos one_pos (sub_pos.mpr hE)

theorem p1_nu_mul {E : ℝ} (hE : E < 3) : nu E * (3 - E) = 1 :=
  div_mul_cancel₀ _ (sub_pos.mpr hE).ne'

theorem p1_sq {t : ℝ} (ht : 0 < t) (a : ℝ) : (t ^ a) ^ 2 = t ^ (2 * a) := by
  rw [two_mul, Real.rpow_add ht, sq]

end IsingOrderedPhase
