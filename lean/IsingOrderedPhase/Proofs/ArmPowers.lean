-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingOrderedPhase.Defs.Arms
public import IsingOrderedPhase.Proofs.PowerTools
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing powers in the arm estimates

We compute the logarithmic orders of the two rounded radii, the critical
averages at those radii and the logarithm of the observation radius. Strict
separation of orders then gives eventual inequalities including all constants.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingOrderedPhase

/-- Logarithmic order at positive temperature distance tending to zero. -/
def p1_Rate (f : ℝ → ℝ) (a : ℝ) : Prop :=
  (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t) ∧
  Tendsto (fun t => Real.log (f t) / Real.log t) (𝓝[>] (0 : ℝ)) (𝓝 a)

namespace p1_Rate

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem const {c : ℝ} (hc : 0 < c) : p1_Rate (fun _ => c) 0 :=
  ⟨Eventually.of_forall fun _ => hc, tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero⟩

theorem power (a : ℝ) : p1_Rate (fun t => t ^ a) a := by
  refine ⟨?_, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht using Real.rpow_pos_of_pos ht _
  · filter_upwards [self_mem_nhdsWithin, Real.tendsto_log_nhdsGT_zero.eventually
      (eventually_lt_atBot 0)] with t ht hl
    rw [Real.log_rpow (show 0 < t from ht), mul_div_cancel_right₀ _ (ne_of_lt hl)]

theorem mul (hf : p1_Rate f a) (hg : p1_Rate g b) :
    p1_Rate (fun t => f t * g t) (a + b) := by
  refine ⟨?_, (hf.2.add hg.2).congr' ?_⟩
  · filter_upwards [hf.1, hg.1] with t h k using mul_pos h k
  · filter_upwards [hf.1, hg.1] with t h k
    rw [Real.log_mul h.ne' k.ne', add_div]

theorem div (hf : p1_Rate f a) (hg : p1_Rate g b) :
    p1_Rate (fun t => f t / g t) (a - b) := by
  refine ⟨?_, (hf.2.sub hg.2).congr' ?_⟩
  · filter_upwards [hf.1, hg.1] with t h k using div_pos h k
  · filter_upwards [hf.1, hg.1] with t h k
    rw [Real.log_div h.ne' k.ne', sub_div]

theorem rpow (hf : p1_Rate f a) (z : ℝ) :
    p1_Rate (fun t => f t ^ z) (a * z) := by
  refine ⟨?_, (hf.2.mul (tendsto_const_nhds (x := z))).congr' ?_⟩
  · filter_upwards [hf.1] with t h using Real.rpow_pos_of_pos h _
  · filter_upwards [hf.1] with t h
    rw [Real.log_rpow h]
    ring

theorem npow (hf : p1_Rate f a) (n : ℕ) :
    p1_Rate (fun t => f t ^ n) (a * n) := by
  simpa only [Real.rpow_natCast] using hf.rpow n

/-- A larger order gives a smaller function because the denominator is negative. -/
theorem lt (hf : p1_Rate f a) (hg : p1_Rate g b) (h : b < a) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < g t := by
  filter_upwards [hf.1, hg.1, hg.2.eventually_lt hf.2 h,
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0)] with t hf' hg' hlt hl
  exact (Real.log_lt_log_iff hf' hg').mp ((div_lt_div_right_of_neg hl).mp hlt)

theorem diverges (hf : p1_Rate f a) (ha : a < 0) :
    Tendsto f (𝓝[>] (0 : ℝ)) atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [(const (show 0 < max n 1 from lt_of_lt_of_le one_pos (le_max_right _ _))).lt
    hf ha] with t ht using (le_max_left _ _).trans ht.le

theorem compare (hf : p1_Rate f a)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t / 2 ≤ g t ∧ g t ≤ 2 * f t) : p1_Rate g a := by
  have hu : p1_Rate (fun t => 2 * f t) a := by
    simpa only [zero_add] using (const zero_lt_two).mul hf
  have hl : p1_Rate (fun t => f t / 2) a := by
    simpa only [sub_zero] using hf.div (const zero_lt_two)
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t := by
    filter_upwards [h, hl.1] with t ht ht' using ht'.trans_le ht.1
  have hn := Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0)
  refine ⟨hp, hu.2.squeeze' hl.2 ?_ ?_⟩
  · filter_upwards [hp, hn, h] with t h₁ h₂ h₃
    exact div_le_div_of_nonpos_of_le h₂.le (Real.log_le_log h₁ h₃.2)
  · filter_upwards [hl.1, hn, h] with t h₁ h₂ h₃
    exact div_le_div_of_nonpos_of_le h₂.le (Real.log_le_log h₁ h₃.1)

theorem floor (hf : p1_Rate f a) (ha : a < 0) :
    p1_Rate (fun t => (⌊f t⌋₊ : ℝ)) a := by
  apply hf.compare
  filter_upwards [(hf.diverges ha).eventually (eventually_ge_atTop 2)] with t h
  have hl := Nat.sub_one_lt_floor (f t)
  have hu := Nat.floor_le (show 0 ≤ f t by linarith)
  constructor <;> linarith

/-- Composing the critical average with a divergent scale multiplies the orders. -/
theorem average {N : ℝ → ℕ} {A : ℕ → ℝ} {p : ℝ}
    (hn : p1_Rate (fun t => (N t : ℝ)) a) (ha : a < 0) (hA : PowerDecay A p) :
    p1_Rate (fun t => A (N t)) (a * -p) := by
  have htop := hn.diverges ha
  have hNat : Tendsto N (𝓝[>] (0 : ℝ)) atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [htop.eventually (eventually_ge_atTop (n : ℝ))] with t h
    exact Nat.cast_le.mp h
  have hl := htop.eventually (eventually_gt_atTop 1)
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < A (N t) := by
    filter_upwards [hNat.eventually (hA 1 one_pos), hn.1] with t h h'
    exact (Real.rpow_pos_of_pos h' _).trans_le h.1
  have hratio : Tendsto (fun t => Real.log (A (N t)) / Real.log (N t : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (-p)) := by
    apply tendsto_order.mpr
    constructor
    · intro u hu
      filter_upwards [hl, hNat.eventually (hA ((-p - u) / 2) (by linarith))] with t ht he
      have hpos : 0 < (N t : ℝ) := one_pos.trans ht
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hpos _) he.1
      rw [Real.log_rpow hpos] at hlog
      exact lt_of_lt_of_le (by linarith) ((le_div_iff₀ (Real.log_pos ht)).mpr hlog)
    · intro u hu
      filter_upwards [hl, hp, hNat.eventually (hA ((u + p) / 2) (by linarith))]
        with t ht hpos he
      have hlog := Real.log_le_log hpos he.2
      rw [Real.log_rpow (show 0 < (N t : ℝ) from one_pos.trans ht)] at hlog
      exact lt_of_le_of_lt ((div_le_iff₀ (Real.log_pos ht)).mpr hlog) (by linarith)
  refine ⟨hp, (hn.2.mul hratio).congr' ?_⟩
  filter_upwards [hl] with t ht
  rw [mul_comm, div_mul_div_cancel₀ (Real.log_pos ht).ne']

theorem observation : p1_Rate observationLog 0 := by
  let n := fun t : ℝ => (⌈t ^ (-30 : ℝ)⌉₊ : ℝ)
  have hn : p1_Rate n (-30) := by
    apply (power (-30)).compare
    filter_upwards [tendsto_rpow_neg_nhdsGT_zero (show (-30 : ℝ) < 0 by norm_num)
      |>.eventually (eventually_ge_atTop 1)] with t ht
    change 1 ≤ t ^ (-30 : ℝ) at ht
    have hu := Nat.ceil_lt_add_one (zero_le_one.trans ht)
    have hl := Nat.le_ceil (t ^ (-30 : ℝ))
    unfold n
    constructor <;> linarith
  have hg : Tendsto observationLog (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp (hn.diverges (by norm_num))
  have hp := hg.eventually (eventually_gt_atTop 0)
  have hsmall : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  refine ⟨hp, ?_⟩
  have hmul := (hsmall.comp hg).mul hn.2
  rw [zero_mul] at hmul
  apply hmul.congr'
  filter_upwards [hp] with t ht
  change Real.log (observationLog t) / observationLog t *
    (observationLog t / Real.log t) = _
  rw [div_mul_div_cancel₀ ht.ne']

end p1_Rate

end IsingOrderedPhase
