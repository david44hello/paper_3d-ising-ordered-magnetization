-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingOrderedPhase.Defs.Hypotheses
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The hypotheses are consistent

For every pair `(Δ, E)` satisfying the dimension bounds and every `βc`, explicit power laws
satisfy all eleven hypotheses at once, so the hypotheses are not contradictory. With
`ν = 1 / (3 - E)`, `y_h = 3 - Δ` and `τ = β - βc`, the model is:

* `m_+(β) = (max τ 0) ^ (ν Δ)`;
* `m(β, h) = max (m_+(β)) (h ^ (Δ / y_h))`;
* `P(β, h) = ∫_0^h m(β, s) ds`;
* `A_n = n ^ (-2Δ)`;
* `N(β, δ) = ⌈τ ^ (-ν)⌉`;
* `χ(β) = (βc - β) ^ (-γ)` and `ξ(β) = (βc - β) ^ (-ν)`.

The ordered differential inequality holds vacuously: its premise `m_+(βc + t) ≤ t ^ (ν Δ + ε)`
fails for `0 < t < 1`.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingOrderedPhase

/-! ### The model -/

/-- Model spontaneous magnetization `(max (β - βc) 0) ^ (ν Δ)`. -/
noncomputable def h3_mPlus (Δ E βc β : ℝ) : ℝ := (max (β - βc) 0) ^ (nu E * Δ)

/-- Model magnetization in a field: `max (m_+(β)) (h ^ (Δ / y_h))`. -/
noncomputable def h3_m (Δ E βc β h : ℝ) : ℝ := max (h3_mPlus Δ E βc β) (h ^ (Δ / yh Δ))

/-- Model pressure: `∫_0^h m(β, s) ds`. -/
noncomputable def h3_P (Δ E βc β h : ℝ) : ℝ := ∫ s in (0 : ℝ)..h, h3_m Δ E βc β s

/-- Model critical two-point average `n ^ (-2Δ)`. -/
noncomputable def h3_A (Δ : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-(2 * Δ))

/-- Model first excess scale `⌈(β - βc) ^ (-ν)⌉`, independent of the tolerance. -/
noncomputable def h3_N (E βc β _δ : ℝ) : ℕ := ⌈(β - βc) ^ (-nu E)⌉₊

/-! ### Elementary facts -/

/-- Small positive `t` lie in `(0, 1)`. -/
theorem h3_eventually_mem_Ioo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsGT one_pos

/-- The signs and the identity `ν (3 - E) = 1` that the dimension bounds give. -/
theorem h3_consts {Δ E : ℝ} (hdims : CriticalDims Δ E) :
    0 < Δ ∧ 0 < yh Δ ∧ 0 < nu E ∧ nu E * (3 - E) = 1 ∧ 1 < nu E * (3 - 2 * Δ) := by
  obtain ⟨h1, h2, h3, h4⟩ := hdims
  have hE : 0 < 3 - E := by linarith
  have hν : 0 < nu E := by unfold nu; positivity
  have hνE : nu E * (3 - E) = 1 := by unfold nu; field_simp
  refine ⟨by linarith, by unfold yh; linarith, hν, hνE, ?_⟩
  have : 3 - E < 3 - 2 * Δ := by linarith
  nlinarith

/-- A function equal to `t ^ a` for `t > 0` has logarithmic exponent `a`. -/
theorem h3_logExp_of_eq (f : ℝ → ℝ) (a : ℝ) (hf : ∀ t, 0 < t → f t = t ^ a) :
    LogExp f a := by
  refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · filter_upwards [h3_eventually_mem_Ioo] with t ht
    rw [hf t ht.1]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith)
  · filter_upwards [h3_eventually_mem_Ioo] with t ht
    rw [hf t ht.1]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith)

theorem h3_mPlus_add (Δ E βc : ℝ) {t : ℝ} (ht : 0 < t) :
    h3_mPlus Δ E βc (βc + t) = t ^ (nu E * Δ) := by
  unfold h3_mPlus
  rw [add_sub_cancel_left, max_eq_left ht.le]

theorem h3_mPlus_nonneg (Δ E βc β : ℝ) : 0 ≤ h3_mPlus Δ E βc β :=
  Real.rpow_nonneg (le_max_right _ _) _

theorem h3_mPlus_monotone {Δ E : ℝ} (βc : ℝ) (hνΔ : 0 < nu E * Δ) :
    Monotone (h3_mPlus Δ E βc) := by
  intro a b hab
  exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max (by linarith) le_rfl) hνΔ.le

theorem h3_mPlus_self {Δ E : ℝ} (βc : ℝ) (hνΔ : 0 < nu E * Δ) : h3_mPlus Δ E βc βc = 0 := by
  unfold h3_mPlus
  rw [sub_self, max_self, Real.zero_rpow hνΔ.ne']

/-- With `N = ⌈t ^ (-ν)⌉`: `(t ^ (ν Δ))^2 ≤ 2 ^ (2Δ) N ^ (-2Δ)` for `0 < t ≤ 1`. -/
theorem h3_ceil_upper {Δ ν t : ℝ} (hΔ : 0 < Δ) (hν : 0 < ν) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (t ^ (ν * Δ)) ^ 2 ≤ (2 : ℝ) ^ (2 * Δ) * (⌈t ^ (-ν)⌉₊ : ℝ) ^ (-(2 * Δ)) := by
  have hx1 : 1 ≤ t ^ (-ν) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by linarith)
  have hNpos : 0 < (⌈t ^ (-ν)⌉₊ : ℝ) := lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
  have hNle : (⌈t ^ (-ν)⌉₊ : ℝ) ≤ 2 * t ^ (-ν) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ t ^ (-ν))
    linarith
  have h1 : (2 * t ^ (-ν)) ^ (-(2 * Δ)) ≤ (⌈t ^ (-ν)⌉₊ : ℝ) ^ (-(2 * Δ)) :=
    Real.rpow_le_rpow_of_nonpos hNpos hNle (by linarith)
  have h2 : (2 * t ^ (-ν)) ^ (-(2 * Δ)) = (2 : ℝ) ^ (-(2 * Δ)) * t ^ (ν * Δ * 2) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ht0.le,
      show -ν * -(2 * Δ) = ν * Δ * 2 by ring]
  have h3 : (t ^ (ν * Δ)) ^ 2 = t ^ (ν * Δ * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
  have h4 : (2 : ℝ) ^ (2 * Δ) * (2 : ℝ) ^ (-(2 * Δ)) = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    simp
  calc (t ^ (ν * Δ)) ^ 2 = t ^ (ν * Δ * 2) := h3
    _ = (2 : ℝ) ^ (2 * Δ) * ((2 : ℝ) ^ (-(2 * Δ)) * t ^ (ν * Δ * 2)) := by
        rw [← mul_assoc, h4, one_mul]
    _ = (2 : ℝ) ^ (2 * Δ) * (2 * t ^ (-ν)) ^ (-(2 * Δ)) := by rw [h2]
    _ ≤ (2 : ℝ) ^ (2 * Δ) * (⌈t ^ (-ν)⌉₊ : ℝ) ^ (-(2 * Δ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

/-- With `N = ⌈t ^ (-ν)⌉` and `ν a ≥ 1`: `t N ^ a ≥ 1` for `0 < t ≤ 1`. -/
theorem h3_scale {ν a t : ℝ} (hν : 0 < ν) (ha : 1 ≤ ν * a) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    1 ≤ t * (⌈t ^ (-ν)⌉₊ : ℝ) ^ a := by
  have ha0 : 0 < a := by nlinarith
  have h1 : (t ^ (-ν)) ^ a ≤ (⌈t ^ (-ν)⌉₊ : ℝ) ^ a :=
    Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) ha0.le
  have h2 : t * (t ^ (-ν)) ^ a = t ^ (1 + -ν * a) := by
    rw [Real.rpow_add ht0, Real.rpow_one, ← Real.rpow_mul ht0.le]
  have h3 : 1 ≤ t ^ (1 + -ν * a) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by linarith)
  calc (1 : ℝ) ≤ t * (t ^ (-ν)) ^ a := h2 ▸ h3
    _ ≤ t * (⌈t ^ (-ν)⌉₊ : ℝ) ^ a := mul_le_mul_of_nonneg_left h1 ht0.le

/-- The box bound: for `0 < t ≤ 1`, `0 < α < ν` and `h ∈ (0, 1]`,
`max (t ^ (ν Δ)) (h ^ (Δ / y_h)) ≤ √(l ^ (-2Δ))` with `l` the box radius. -/
theorem h3_eos_key {Δ E α t h : ℝ} (hΔ : 0 < Δ) (hy : 0 < yh Δ) (hα0 : 0 < α)
    (hαν : α < nu E) (ht0 : 0 < t) (ht1 : t ≤ 1) (hh0 : 0 < h) (hh1 : h ≤ 1) :
    max (t ^ (nu E * Δ)) (h ^ (Δ / yh Δ)) ≤
      Real.sqrt ((eosRadius Δ E α t h : ℝ) ^ (-(2 * Δ))) := by
  have hr1 : 1 ≤ t ^ (-nu E + α) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by linarith)
  have hq1 : 1 ≤ h ^ (-1 / yh Δ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh0 hh1 (div_neg_of_neg_of_pos (by norm_num) hy).le
  have hw1 : (1 : ℝ) ≤ (windowRadius E α t : ℝ) := by
    unfold windowRadius
    exact_mod_cast (Nat.one_le_floor_iff _).mpr hr1
  have hwle : (windowRadius E α t : ℝ) ≤ t ^ (-nu E + α) := by
    unfold windowRadius
    exact Nat.floor_le (by linarith)
  have hmin1 : 1 ≤ min (windowRadius E α t : ℝ) (h ^ (-1 / yh Δ)) := le_min hw1 hq1
  have hl1 : (1 : ℝ) ≤ (eosRadius Δ E α t h : ℝ) := by
    unfold eosRadius
    exact_mod_cast (Nat.one_le_floor_iff _).mpr hmin1
  have hlle : (eosRadius Δ E α t h : ℝ) ≤ min (windowRadius E α t : ℝ) (h ^ (-1 / yh Δ)) := by
    unfold eosRadius
    exact Nat.floor_le (by linarith)
  have hlpos : 0 < (eosRadius Δ E α t h : ℝ) := by linarith
  have hsqrt : Real.sqrt ((eosRadius Δ E α t h : ℝ) ^ (-(2 * Δ))) =
      (eosRadius Δ E α t h : ℝ) ^ (-Δ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlpos.le]
    congr 1
    ring
  rw [hsqrt]
  apply max_le
  · calc t ^ (nu E * Δ) ≤ t ^ ((-nu E + α) * -Δ) :=
          Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by nlinarith)
      _ = (t ^ (-nu E + α)) ^ (-Δ) := Real.rpow_mul ht0.le _ _
      _ ≤ (eosRadius Δ E α t h : ℝ) ^ (-Δ) :=
          Real.rpow_le_rpow_of_nonpos hlpos ((hlle.trans (min_le_left _ _)).trans hwle)
            (by linarith)
  · calc h ^ (Δ / yh Δ) = (h ^ (-1 / yh Δ)) ^ (-Δ) := by
          rw [← Real.rpow_mul hh0.le]
          congr 1
          ring
      _ ≤ (eosRadius Δ E α t h : ℝ) ^ (-Δ) :=
          Real.rpow_le_rpow_of_nonpos hlpos (hlle.trans (min_le_right _ _)) (by linarith)

/-! ### The eleven hypotheses for the model -/

theorem h3_criticalAverageDecay (Δ : ℝ) : CriticalAverageDecay (h3_A Δ) Δ := by
  unfold CriticalAverageDecay PowerDecay
  intro ε hε
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨Real.rpow_le_rpow_of_exponent_le hn' (by linarith),
    Real.rpow_le_rpow_of_exponent_le hn' (by linarith)⟩

theorem h3_plusMagnetizationBasic {Δ E : ℝ} (hdims : CriticalDims Δ E) (βc : ℝ) :
    PlusMagnetizationBasic (h3_mPlus Δ E βc) βc := by
  obtain ⟨hΔ, -, hν, -, -⟩ := h3_consts hdims
  refine ⟨(h3_mPlus_monotone βc (mul_pos hν hΔ)).monotoneOn _, fun β hβ => ?_⟩
  have : β = βc + (β - βc) := by ring
  rw [this, h3_mPlus_add _ _ _ (by linarith)]
  exact Real.rpow_pos_of_pos (by linarith) _

theorem h3_firstExcessUpper {Δ E : ℝ} (hdims : CriticalDims Δ E) (βc : ℝ) :
    FirstExcessUpper (h3_mPlus Δ E βc) (h3_A Δ) (h3_N E βc) βc := by
  obtain ⟨hΔ, -, hν, -, -⟩ := h3_consts hdims
  refine ⟨1, one_pos, fun δ _ => ⟨(2 : ℝ) ^ (2 * Δ), by positivity, ?_⟩⟩
  filter_upwards [h3_eventually_mem_Ioo] with t ht
  rw [h3_mPlus_add _ _ _ ht.1]
  simp only [h3_A, h3_N, add_sub_cancel_left]
  exact h3_ceil_upper hΔ hν ht.1 ht.2.le

theorem h3_firstExcessScale {Δ E : ℝ} (hdims : CriticalDims Δ E) (βc : ℝ) :
    FirstExcessScale (h3_N E βc) βc E := by
  obtain ⟨-, -, hν, hνE, -⟩ := h3_consts hdims
  intro ε hε
  refine ⟨1, one_pos, fun δ _ => ⟨1, one_pos, ?_⟩⟩
  filter_upwards [h3_eventually_mem_Ioo] with t ht
  simp only [h3_N, add_sub_cancel_left]
  exact h3_scale hν (by nlinarith) ht.1 ht.2.le

theorem h3_firstExcessScaleWeak {Δ E : ℝ} (hdims : CriticalDims Δ E) (βc : ℝ) :
    FirstExcessScaleWeak (h3_N E βc) βc Δ := by
  obtain ⟨-, -, hν, -, hνΔ⟩ := h3_consts hdims
  refine ⟨1, one_pos, fun δ _ => ⟨1, one_pos, fun ε hε => ?_⟩⟩
  filter_upwards [h3_eventually_mem_Ioo] with t ht
  simp only [h3_N, add_sub_cancel_left]
  exact h3_scale hν (by nlinarith) ht.1 ht.2.le

theorem h3_orderedDiffIneq {Δ E : ℝ} (βc : ℝ) :
    OrderedDiffIneq (h3_mPlus Δ E βc) βc Δ E := by
  intro ε hε
  refine ⟨1, one_pos, fun η _ => ⟨1, one_pos, fun α _ κ _ => ?_⟩⟩
  filter_upwards [h3_eventually_mem_Ioo] with t ht hle
  exfalso
  rw [h3_mPlus_add _ _ _ ht.1] at hle
  have : t ^ (betaMag Δ E + ε) < t ^ (nu E * Δ) :=
    Real.rpow_lt_rpow_of_exponent_gt ht.1 ht.2 (by unfold betaMag; linarith)
  linarith

theorem h3_fieldMagnetizationBasic {Δ E : ℝ} (hdims : CriticalDims Δ E) (βc : ℝ) :
    FieldMagnetizationBasic (h3_m Δ E βc) (h3_mPlus Δ E βc) βc := by
  obtain ⟨hΔ, hy, hν, -, -⟩ := h3_consts hdims
  have hexp : 0 < Δ / yh Δ := div_pos hΔ hy
  refine ⟨fun h _ => ?_, fun β _ => ?_, fun β _ => ?_⟩
  · intro a _ b _ hab
    exact max_le_max (h3_mPlus_monotone βc (mul_pos hν hΔ) hab) le_rfl
  · intro a ha b _ hab
    exact max_le_max le_rfl (Real.rpow_le_rpow (Set.mem_Ioi.mp ha).le hab hexp.le)
  · have hc : ContinuousAt (fun h : ℝ => h ^ (Δ / yh Δ)) 0 :=
      Real.continuousAt_rpow_const 0 _ (Or.inr hexp.le)
    have hlim : Tendsto (fun h : ℝ => max (h3_mPlus Δ E βc β) (h ^ (Δ / yh Δ))) (𝓝 0)
        (𝓝 (max (h3_mPlus Δ E βc β) ((0 : ℝ) ^ (Δ / yh Δ)))) :=
      tendsto_const_nhds.max hc.tendsto
    rw [Real.zero_rpow hexp.ne', max_eq_left (h3_mPlus_nonneg _ _ _ _)] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds

theorem h3_eosBoxUpper {Δ E : ℝ} (hdims : CriticalDims Δ E) (βc : ℝ) :
    EosBoxUpper (h3_m Δ E βc) (h3_A Δ) βc Δ E := by
  obtain ⟨hΔ, hy, hν, -, -⟩ := h3_consts hdims
  refine ⟨nu E, hν, fun α hα => ⟨1, one_pos, ?_⟩⟩
  filter_upwards [h3_eventually_mem_Ioo] with t ht h hh
  have key := h3_eos_key (E := E) hΔ hy hα.1 hα.2 ht.1 ht.2.le hh.1 hh.2
  have hnn : 0 ≤ h * ((eosRadius Δ E α t h : ℝ) ^ 3 * h3_A Δ (eosRadius Δ E α t h)) :=
    mul_nonneg hh.1.le (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  simp only [h3_m, h3_mPlus_add _ _ _ ht.1]
  rw [one_mul]
  exact key.trans (le_add_of_nonneg_right hnn)

theorem h3_criticalIsotherm {Δ E : ℝ} (hdims : CriticalDims Δ E) (βc : ℝ) :
    CriticalIsotherm (h3_m Δ E βc) βc Δ := by
  obtain ⟨hΔ, -, hν, -, -⟩ := h3_consts hdims
  unfold CriticalIsotherm deltaIso
  rw [one_div_div]
  refine h3_logExp_of_eq _ _ (fun t ht => ?_)
  simp only [h3_m, h3_mPlus_self βc (mul_pos hν hΔ)]
  exact max_eq_right (Real.rpow_nonneg ht.le _)

theorem h3_pressureIntegral (Δ E βc : ℝ) : PressureIntegral (h3_P Δ E βc) (h3_m Δ E βc) βc := by
  intro β _ h _
  simp [h3_P]

theorem h3_disorderedExponents (Δ E βc : ℝ) :
    DisorderedExponents (fun β => (βc - β) ^ (-gammaExp Δ E)) (fun β => (βc - β) ^ (-nu E))
      βc Δ E :=
  ⟨h3_logExp_of_eq _ _ (fun t _ => by simp only [sub_sub_cancel]),
    h3_logExp_of_eq _ _ (fun t _ => by simp only [sub_sub_cancel])⟩

/-! ### Consistency -/

/-- The eleven hypotheses are satisfied simultaneously by the explicit power-law model, for every
`(Δ, E)` with the dimension bounds and every `βc`. -/
theorem hypotheses_consistent_proof {Δ E : ℝ} (hdims : CriticalDims Δ E) (βc : ℝ) :
    ∃ (mPlus χ ξ : ℝ → ℝ) (m P : ℝ → ℝ → ℝ) (A : ℕ → ℝ) (N : ℝ → ℝ → ℕ),
      CriticalAverageDecay A Δ ∧ PlusMagnetizationBasic mPlus βc ∧
      FirstExcessUpper mPlus A N βc ∧ FirstExcessScale N βc E ∧
      FirstExcessScaleWeak N βc Δ ∧ OrderedDiffIneq mPlus βc Δ E ∧
      FieldMagnetizationBasic m mPlus βc ∧ EosBoxUpper m A βc Δ E ∧
      CriticalIsotherm m βc Δ ∧ PressureIntegral P m βc ∧ DisorderedExponents χ ξ βc Δ E :=
  ⟨h3_mPlus Δ E βc, fun β => (βc - β) ^ (-gammaExp Δ E), fun β => (βc - β) ^ (-nu E),
    h3_m Δ E βc, h3_P Δ E βc, h3_A Δ, h3_N E βc,
    h3_criticalAverageDecay Δ, h3_plusMagnetizationBasic hdims βc,
    h3_firstExcessUpper hdims βc, h3_firstExcessScale hdims βc,
    h3_firstExcessScaleWeak hdims βc, h3_orderedDiffIneq βc,
    h3_fieldMagnetizationBasic hdims βc, h3_eosBoxUpper hdims βc,
    h3_criticalIsotherm hdims βc, h3_pressureIntegral Δ E βc,
    h3_disorderedExponents Δ E βc⟩

end IsingOrderedPhase
