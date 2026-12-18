-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingOrderedPhase.Proofs.ArmPowers
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import IsingOrderedPhase.Defs.Lattice
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Order.Lattice.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power data with active cut and joining inequalities

The model `m = (β - βc) ^ (ν Δ)` above criticality satisfies the scalar arm
estimates with every critical average of the prescribed decay. Both tests
for applying the ghost cut hold on the entire half-interval for small
temperature increments. The two masses meet the polynomial floors and
satisfy the joining inequality there.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingOrderedPhase

/-- Model spontaneous magnetization `(max (β - βc) 0) ^ (ν Δ)`. -/
noncomputable def p1_mPlus (Δ E βc β : ℝ) : ℝ := (max (β - βc) 0) ^ (nu E * Δ)

/-- Model magnetization in a field: `max (m_+(β)) (h ^ (Δ / y_h))`. -/
noncomputable def p1_m (Δ E βc β h : ℝ) : ℝ := max (p1_mPlus Δ E βc β) (h ^ (Δ / yh Δ))

/-- Model pressure: `∫_0^h m(β, s) ds`. -/
noncomputable def p1_P (Δ E βc β h : ℝ) : ℝ := ∫ s in (0 : ℝ)..h, p1_m Δ E βc β s

/-- Model critical two-point average `n ^ (-2Δ)`. -/
noncomputable def p1_A (Δ : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-(2 * Δ))

theorem p1_eventually_mem_Ioo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsGT one_pos

/-- The signs and the identity `ν (3 - E) = 1` that the dimension bounds give. -/
theorem p1_consts {Δ E : ℝ} (hdims : CriticalDims Δ E) :
    0 < Δ ∧ 0 < yh Δ ∧ 0 < nu E ∧ nu E * (3 - E) = 1 ∧ 1 < nu E * (3 - 2 * Δ) := by
  obtain ⟨h1, h2, h3, h4⟩ := hdims
  have hE : 0 < 3 - E := by linarith
  have hν : 0 < nu E := by unfold nu; positivity
  have hνE : nu E * (3 - E) = 1 := by unfold nu; field_simp
  refine ⟨by linarith, by unfold yh; linarith, hν, hνE, ?_⟩
  have : 3 - E < 3 - 2 * Δ := by linarith
  nlinarith

/-- A function equal to `t ^ a` for `t > 0` has logarithmic exponent `a`. -/
theorem p1_logExp_of_eq (f : ℝ → ℝ) (a : ℝ) (hf : ∀ t, 0 < t → f t = t ^ a) :
    LogExp f a := by
  refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · filter_upwards [p1_eventually_mem_Ioo] with t ht
    rw [hf t ht.1]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith)
  · filter_upwards [p1_eventually_mem_Ioo] with t ht
    rw [hf t ht.1]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith)

theorem p1_mPlus_add (Δ E βc : ℝ) {t : ℝ} (ht : 0 < t) :
    p1_mPlus Δ E βc (βc + t) = t ^ (nu E * Δ) := by
  unfold p1_mPlus
  rw [add_sub_cancel_left, max_eq_left ht.le]

theorem p1_mPlus_nonneg (Δ E βc β : ℝ) : 0 ≤ p1_mPlus Δ E βc β :=
  Real.rpow_nonneg (le_max_right _ _) _

theorem p1_mPlus_monotone {Δ E : ℝ} (βc : ℝ) (hνΔ : 0 < nu E * Δ) :
    Monotone (p1_mPlus Δ E βc) := by
  intro a b hab
  exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max (by linarith) le_rfl) hνΔ.le

theorem p1_mPlus_self {Δ E : ℝ} (βc : ℝ) (hνΔ : 0 < nu E * Δ) : p1_mPlus Δ E βc βc = 0 := by
  unfold p1_mPlus
  rw [sub_self, max_self, Real.zero_rpow hνΔ.ne']

/-- The box bound: for `0 < t ≤ 1`, `0 < α < ν` and `h ∈ (0, 1]`,
`max (t ^ (ν Δ)) (h ^ (Δ / y_h)) ≤ √(l ^ (-2Δ))` with `l` the box radius. -/
theorem p1_eos_key {Δ E α t h : ℝ} (hΔ : 0 < Δ) (hy : 0 < yh Δ) (hα0 : 0 < α)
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

theorem p1_fieldMagnetizationBasic {Δ E : ℝ} (hdims : CriticalDims Δ E) (βc : ℝ) :
    FieldMagnetizationBasic (p1_m Δ E βc) (p1_mPlus Δ E βc) βc := by
  obtain ⟨hΔ, hy, hν, -, -⟩ := p1_consts hdims
  have hexp : 0 < Δ / yh Δ := div_pos hΔ hy
  refine ⟨fun h _ => ?_, fun β _ => ?_, fun β _ => ?_⟩
  · intro a _ b _ hab
    exact max_le_max (p1_mPlus_monotone βc (mul_pos hν hΔ) hab) le_rfl
  · intro a ha b _ hab
    exact max_le_max le_rfl (Real.rpow_le_rpow (Set.mem_Ioi.mp ha).le hab hexp.le)
  · have hc : ContinuousAt (fun h : ℝ => h ^ (Δ / yh Δ)) 0 :=
      Real.continuousAt_rpow_const 0 _ (Or.inr hexp.le)
    have hlim : Tendsto (fun h : ℝ => max (p1_mPlus Δ E βc β) (h ^ (Δ / yh Δ))) (𝓝 0)
        (𝓝 (max (p1_mPlus Δ E βc β) ((0 : ℝ) ^ (Δ / yh Δ)))) :=
      tendsto_const_nhds.max hc.tendsto
    rw [Real.zero_rpow hexp.ne', max_eq_left (p1_mPlus_nonneg _ _ _ _)] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds

theorem p1_eosBoxUpper {Δ E : ℝ} (hdims : CriticalDims Δ E) (βc : ℝ) :
    EosBoxUpper (p1_m Δ E βc) (p1_A Δ) βc Δ E := by
  obtain ⟨hΔ, hy, hν, -, -⟩ := p1_consts hdims
  refine ⟨nu E, hν, fun α hα => ⟨1, one_pos, ?_⟩⟩
  filter_upwards [p1_eventually_mem_Ioo] with t ht h hh
  have key := p1_eos_key (E := E) hΔ hy hα.1 hα.2 ht.1 ht.2.le hh.1 hh.2
  have hnn : 0 ≤ h * ((eosRadius Δ E α t h : ℝ) ^ 3 * p1_A Δ (eosRadius Δ E α t h)) :=
    mul_nonneg hh.1.le (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  simp only [p1_m, p1_mPlus_add _ _ _ ht.1]
  rw [one_mul]
  exact key.trans (le_add_of_nonneg_right hnn)

theorem p1_criticalIsotherm {Δ E : ℝ} (hdims : CriticalDims Δ E) (βc : ℝ) :
    CriticalIsotherm (p1_m Δ E βc) βc Δ := by
  obtain ⟨hΔ, -, hν, -, -⟩ := p1_consts hdims
  unfold CriticalIsotherm deltaIso
  rw [one_div_div]
  refine p1_logExp_of_eq _ _ (fun t ht => ?_)
  simp only [p1_m, p1_mPlus_self βc (mul_pos hν hΔ)]
  exact max_eq_right (Real.rpow_nonneg ht.le _)

theorem p1_pressureIntegral (Δ E βc : ℝ) : PressureIntegral (p1_P Δ E βc) (p1_m Δ E βc) βc := by
  intro β _ h _
  simp [p1_P]

/-- The model derivative, expressed without division. -/
theorem p1_model_deriv {Δ E βc β : ℝ} (hβ : βc < β) :
    deriv (p1_mPlus Δ E βc) β * (β - βc) = nu E * Δ * p1_mPlus Δ E βc β := by
  have hx := sub_pos.mpr hβ
  have hd : HasDerivAt (p1_mPlus Δ E βc)
      (1 * (nu E * Δ) * (β - βc) ^ (nu E * Δ - 1)) β := by
    refine (((hasDerivAt_id' β).sub_const βc).rpow_const
      (Or.inl hx.ne')).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hβ] with s hs
    simp [p1_mPlus, max_eq_left (sub_pos.mpr hs).le]
  rw [hd.deriv, one_mul, mul_assoc, ← Real.rpow_add_one hx.ne', sub_add_cancel]
  simp [p1_mPlus, max_eq_left hx.le]

/-- The positive loss in the inner arm exponent absorbs fixed factors.
The choice of the smaller thermal parameter works for either sign of
`3 - 2 Δ - E`. -/
theorem p1_model_gap {Δ E η α : ℝ} (hdims : CriticalDims Δ E)
    (hη : η ∈ Ioo (0 : ℝ) (1/10)) (hα : α ∈ Ioo (0 : ℝ) (nu E * η / 4)) :
    let u := -nu E + α
    let v := u * (1 - 3 * η)
    let ar := u * -(2 * Δ)
    let av := v * -(2 * Δ)
    let b := nu E * Δ
    let i := ar + u * (-E - η)
    let o := v * 3 + av * 2 - b
    av < b * 2 ∧ i < u * (-10) ∧ o < u * (-10) ∧ ar * 2 + (b - 1) < i + o := by
  obtain ⟨hΔ, _, hν, hνE, _⟩ := p1_consts hdims
  have hα' : α < nu E / 2 := by nlinarith [hα.2, hη.2]
  have hu : -nu E + α < 0 := by linarith
  have hv : (-nu E + α) * (1 - 3 * η) < 0 := mul_neg_of_neg_of_pos hu (by linarith [hη.2])
  have h₁ := mul_pos (show 0 < nu E - α by linarith) hη.1
  have h₂ := mul_pos h₁ (show 0 < 3 - 4 * Δ by linarith [hdims.2.1])
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [mul_pos (add_pos hα.1 (mul_pos (by norm_num : (0:ℝ) < 3) h₁)) hΔ]
  · linarith only [mul_neg_of_neg_of_pos hu
      (show 0 < 10 - 2 * Δ - E - η by linarith [hdims.2.1, hdims.2.2.2, hη.2])]
  · linarith only [mul_neg_of_neg_of_pos hv (show 0 < 3 - 4 * Δ by linarith [hdims.2.1]),
      mul_pos hν hΔ, hu]
  · linarith only [mul_pos hα.1 (show 0 < 3 - 2 * Δ - E + 2 by linarith [hdims.2.1, hdims.2.2.2]),
      mul_pos (sub_pos.mpr hα') hη.1, h₂, hνE, hα.2]

/-- For each allowed temperature, the displayed inner mass and outer
mass satisfy the cut and joining bounds. No near mass is needed here. -/
theorem p1_model_masses {A : ℕ → ℝ} {E η t m d : ℝ} {r : ℕ}
    (hm : 0 < m) (ha : 0 < A r) (hr : 0 < (r : ℝ)) (hL : 1 ≤ observationLog t)
    (hactive :
      let s := cutRadius r η
      let I := A r * (r : ℝ) ^ (-E - η)
      ∃ O : ℝ, (r : ℝ) ^ (-10 : ℝ) ≤ I ∧ (r : ℝ) ^ (-10 : ℝ) ≤ O ∧
        (s : ℝ) ^ 3 * A s ^ 2 ≤ O * m ∧ I * O ≤ A r ^ 2 * d) :
    ArmMassBounds A E η 1 1 t r m d := by
  obtain ⟨O, _, hO, hcut, hj⟩ := hactive
  have hO' := (Real.rpow_pos_of_pos hr _).trans_le hO
  refine ⟨A r * (r : ℝ) ^ (-E - η), O, O, by rw [one_mul], ?_, ?_, ?_⟩
  · rw [one_mul, Real.rpow_one]
    exact hcut.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hm.le hL) hO'.le)
  · exact le_add_of_nonneg_right (by positivity)
  · intro _ _
    rwa [one_mul]

/-- Both cut tests and both mass floors are active for power data. The two
bounds on the derivative use its exact formula throughout the half-interval. -/
theorem p1_active_model {Δ E η α : ℝ} {A : ℕ → ℝ} (hdims : CriticalDims Δ E)
    (hA : CriticalAverageDecay A Δ) (βc : ℝ)
    (hη : η ∈ Ioo (0 : ℝ) (1/10)) (hα : α ∈ Ioo (0 : ℝ) (nu E * η / 4)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ β ∈ Icc (βc + t / 2) (βc + t),
      let r := windowRadius E α t
      let s := cutRadius r η
      let m := p1_mPlus Δ E βc β
      let d := deriv (p1_mPlus Δ E βc) β
      let I := A r * (r : ℝ) ^ (-E - η)
      m ^ 2 ≤ A s ∧ d ≤ t ^ (-2 : ℝ) ∧
        (∃ O : ℝ, (r : ℝ) ^ (-10 : ℝ) ≤ I ∧ (r : ℝ) ^ (-10 : ℝ) ≤ O ∧
          (s : ℝ) ^ 3 * A s ^ 2 ≤ O * m ∧ I * O ≤ A r ^ 2 * d) ∧
        ArmMassBounds A E η 1 1 t r m d := by
  obtain ⟨hΔ, _, hν, _, _⟩ := p1_consts hdims
  let b := nu E * Δ
  have hb : 0 < b := mul_pos hν hΔ
  have hu : -nu E + α < 0 := by nlinarith [hα.2, hη.2]
  have hv : (-nu E + α) * (1 - 3 * η) < 0 := mul_neg_of_neg_of_pos hu (by linarith [hη.2])
  have hR : p1_Rate (fun t => (windowRadius E α t : ℝ)) (-nu E + α) :=
    (p1_Rate.power _).floor hu
  have hS : p1_Rate (fun t => (cutRadius (windowRadius E α t) η : ℝ))
      ((-nu E + α) * (1 - 3 * η)) := (hR.rpow _).floor hv
  have hAr := hR.average hu hA
  have hAs := hS.average hv hA
  have hI := hAr.mul (hR.rpow (-E - η))
  have hfloor := hR.rpow (-10)
  have hid : p1_Rate (fun t => t) 1 := by
    simpa only [Real.rpow_one] using p1_Rate.power 1
  have hhalf := hid.div (p1_Rate.const zero_lt_two)
  have hlow := hhalf.rpow b
  have hhigh := p1_Rate.power b
  have hO := ((hS.npow 3).mul (hAs.npow 2)).div hlow
  have hU := ((p1_Rate.const hb).mul hhigh).div hhalf
  have hD := ((p1_Rate.const hb).mul hlow).div hid
  have hj := (hAr.npow 2).mul hD
  have hsq := hhigh.npow 2
  simp only [zero_add, sub_zero, one_mul, Nat.cast_ofNat] at hsq hO hU hj
  obtain ⟨h₁, h₂, h₃, h₄⟩ := p1_model_gap hdims hη hα
  have hlog : Tendsto observationLog (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_nat_ceil_atTop.comp (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-30:ℝ) < 0))))
  filter_upwards [self_mem_nhdsWithin, hR.1, hAr.1, hlow.1, hO.1,
    hlog.eventually (eventually_ge_atTop 1), hfloor.lt hI h₂, hfloor.lt hO h₃, hsq.lt hAs h₁,
    hU.lt (p1_Rate.power (-2)) (by linarith), (hI.mul hO).lt hj h₄]
    with t ht hr ha hl ho hL hi hfloorO hcut hupper hjoin
  intro β hβ
  have ht' : 0 < t := ht
  have hβ' : βc < β := by linarith [hβ.1]
  have hx := sub_pos.mpr hβ'
  let m := p1_mPlus Δ E βc β
  let d := deriv (p1_mPlus Δ E βc) β
  have hm : 0 < m := by
    unfold m p1_mPlus
    rw [max_eq_left hx.le]
    exact Real.rpow_pos_of_pos hx _
  have hml : (t / 2) ^ b ≤ m := by
    unfold m p1_mPlus
    rw [max_eq_left hx.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith [hβ.1]) hb.le
  have hmu : m ≤ t ^ b := by
    unfold m p1_mPlus
    rw [max_eq_left hx.le]
    exact Real.rpow_le_rpow hx.le (by linarith [hβ.2]) hb.le
  have hd : d * (β - βc) = b * m := p1_model_deriv hβ'
  have hdpos : 0 < d := pos_of_mul_pos_left (hd.symm ▸ mul_pos hb hm) hx.le
  have hdl : b * (t / 2) ^ b / t ≤ d := by
    rw [div_le_iff₀ ht']
    exact (mul_le_mul_of_nonneg_left hml hb.le).trans
      (hd.ge.trans (mul_le_mul_of_nonneg_left (by linarith [hβ.2]) hdpos.le))
  have hdu : d ≤ b * t ^ b / (t / 2) := by
    rw [le_div_iff₀ (half_pos ht')]
    exact (mul_le_mul_of_nonneg_left (by linarith [hβ.1]) hdpos.le).trans
      (hd.le.trans (mul_le_mul_of_nonneg_left hmu hb.le))
  refine ⟨(pow_le_pow_left₀ hm.le hmu 2).trans hcut.le, hdu.trans hupper.le, ?_⟩
  suffices hactive :
      let r := windowRadius E α t
      let s := cutRadius r η
      let I := A r * (r : ℝ) ^ (-E - η)
      ∃ O : ℝ, (r : ℝ) ^ (-10 : ℝ) ≤ I ∧ (r : ℝ) ^ (-10 : ℝ) ≤ O ∧
        (s : ℝ) ^ 3 * A s ^ 2 ≤ O * m ∧ I * O ≤ A r ^ 2 * d from
    ⟨hactive, p1_model_masses hm ha hr hL hactive⟩
  refine ⟨_, hi.le, hfloorO.le, ?_, hjoin.le.trans (mul_le_mul_of_nonneg_left hdl (sq_nonneg _))⟩
  exact (div_mul_cancel₀ _ hl.ne').ge.trans (mul_le_mul_of_nonneg_left hml ho.le)

/-- The arm estimates are compatible with the same power model as the
other hypotheses, for any admissible dimensions and critical point. -/
theorem p1_model_arms {Δ E : ℝ} {A : ℕ → ℝ} (hdims : CriticalDims Δ E)
    (hA : CriticalAverageDecay A Δ) (βc : ℝ) :
    OrderedArmEstimates (p1_mPlus Δ E βc) A βc E := by
  obtain ⟨_, _, hν, _, _⟩ := p1_consts hdims
  intro η hη
  refine ⟨nu E * η / 4, ⟨div_pos (mul_pos hν hη.1) (by norm_num),
    by nlinarith [hη.2]⟩, ?_⟩
  intro α hα
  refine ⟨1, one_pos, 1, one_pos, 1, one_pos, ?_⟩
  filter_upwards [p1_active_model hdims hA βc hη hα] with t h
  filter_upwards [ae_restrict_mem measurableSet_Icc] with β hβ
  exact fun _ _ => (h β hβ).2.2.2

/-! ## Coupling the power example to a bounded magnetization and field model -/

/-- The site `n e₁` has maximum norm `n`. -/
theorem p1_supNorm_axisPoint (n : ℕ) : supNorm (axisPoint n) = n := by
  unfold supNorm axisPoint
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    split_ifs <;> simp
  · have h := Finset.le_sup (f := fun i : Fin 3 => (if i = 0 then (n : ℤ) else 0).natAbs)
      (Finset.mem_univ 0)
    simpa using h

/-- The site `n e₁` is not the origin when `n ≥ 1`. -/
theorem p1_axisPoint_ne_zero {n : ℕ} (hn : 1 ≤ n) : axisPoint n ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [axisPoint] at h0
  omega

/-- The origin has maximum norm `0`. -/
theorem p1_supNorm_zero : supNorm (0 : Fin 3 → ℤ) = 0 := by
  simp [supNorm]

/-- `A_n → 0`: from `A_n = n ^ (-2Δ + o(1))` with `Δ > 0`, eventually `A_n < η`. -/
theorem p1_eventually_A_lt {A : ℕ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (hA : CriticalAverageDecay A Δ)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, A n < η := by
  have h1 := hA Δ hΔ
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-Δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hΔ).comp tendsto_natCast_atTop_atTop
  have h3 := h2.eventually (Iio_mem_nhds hη)
  filter_upwards [h1, h3] with n hn1 hn3
  have hexp : -(2 * Δ) + Δ = -Δ := by ring
  calc A n ≤ (n : ℝ) ^ (-(2 * Δ) + Δ) := hn1.2
    _ = (n : ℝ) ^ (-Δ) := by rw [hexp]
    _ < η := hn3

/-- The defining set of the first excess scale is nonempty above `β_c`. -/
theorem p1_excess_set_nonempty {βc Δ : ℝ} {mPlus : ℝ → ℝ} {G : ℝ → (Fin 3 → ℤ) → ℝ}
    {A : ℕ → ℝ} (hΔ : 0 < Δ) (hA : CriticalAverageDecay A Δ)
    (hbasic : PlusMagnetizationBasic mPlus βc) (hpa : PlusSquareBelowPair mPlus G βc)
    {C₁ : ℝ} (hC₁ : 0 < C₁) (hGc : ∀ z, z ≠ 0 → G βc z ≤ C₁ * A (supNorm z))
    {δ : ℝ} (hδ : 0 < δ) {β : ℝ} (hβ : βc < β) :
    {n : ℕ | 1 ≤ n ∧ ∃ z, supNorm z = n ∧ δ * A n ≤ G β z - G βc z}.Nonempty := by
  have hm : 0 < mPlus β := hbasic.2 β hβ
  have hη : 0 < mPlus β ^ 2 / (C₁ + δ) := by positivity
  obtain ⟨n, hn⟩ := ((p1_eventually_A_lt hΔ hA hη).and (eventually_ge_atTop 1)).exists
  refine ⟨n, hn.2, axisPoint n, p1_supNorm_axisPoint n, ?_⟩
  have h1 := hpa β hβ (axisPoint n)
  have h2 := hGc (axisPoint n) (p1_axisPoint_ne_zero hn.2)
  rw [p1_supNorm_axisPoint] at h2
  have h3 : A n * (C₁ + δ) < mPlus β ^ 2 := (lt_div_iff₀ (by positivity)).1 hn.1
  nlinarith

/-- The model magnetization: `min {1, (β - β_c)^b}` for `β > β_c`, and `0` otherwise. -/
noncomputable def p1_modelM (βc b β : ℝ) : ℝ :=
  if βc < β then min 1 ((β - βc) ^ b) else 0

/-- The model critical average `A_n = n ^ (-2Δ)` (so `A_0 = 0`; only `n ≥ 1` matters). -/
noncomputable def p1_modelA (Δ : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-(2 * Δ))

/-- The model pair correlation: `1` at the origin, and `max {A_{|z|}, m(β)^2}` elsewhere. -/
noncomputable def p1_modelG (βc b Δ β : ℝ) (z : Fin 3 → ℤ) : ℝ :=
  if z = 0 then 1 else max (p1_modelA Δ (supNorm z)) (p1_modelM βc b β ^ 2)

theorem p1_modelM_nonneg (βc b β : ℝ) : 0 ≤ p1_modelM βc b β := by
  unfold p1_modelM
  split_ifs with h
  · exact le_min zero_le_one (Real.rpow_nonneg (by linarith) _)
  · exact le_rfl

theorem p1_modelM_le_one (βc b β : ℝ) : p1_modelM βc b β ≤ 1 := by
  unfold p1_modelM
  split_ifs
  · exact min_le_left _ _
  · exact zero_le_one

theorem p1_modelM_pos {βc b β : ℝ} (hβ : βc < β) : 0 < p1_modelM βc b β := by
  unfold p1_modelM
  rw [ite_eq_left hβ]
  exact lt_min one_pos (Real.rpow_pos_of_pos (by linarith) _)

theorem p1_modelM_le_rpow {βc b β : ℝ} (hβ : βc < β) : p1_modelM βc b β ≤ (β - βc) ^ b := by
  unfold p1_modelM
  rw [ite_eq_left hβ]
  exact min_le_right _ _

theorem p1_modelM_eq {βc b β : ℝ} (hβ : βc < β) (hle : β - βc ≤ 1) (hb : 0 ≤ b) :
    p1_modelM βc b β = (β - βc) ^ b := by
  unfold p1_modelM
  rw [ite_eq_left hβ]
  exact min_eq_right (Real.rpow_le_one (by linarith) hle hb)

theorem p1_modelM_self (βc b : ℝ) : p1_modelM βc b βc = 0 := by
  simp [p1_modelM]

theorem p1_modelA_nonneg (Δ : ℝ) (n : ℕ) : 0 ≤ p1_modelA Δ n :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

theorem p1_modelA_pos {Δ : ℝ} {n : ℕ} (hn : 1 ≤ n) : 0 < p1_modelA Δ n :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _

theorem p1_modelA_le_one {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) : p1_modelA Δ n ≤ 1 := by
  unfold p1_modelA
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using Real.zero_rpow_le_one (-(2 * Δ))
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)

/-- The model average has exact power decay `A_n = n ^ (-2Δ)`. -/
theorem p1_modelA_decay (Δ : ℝ) : CriticalAverageDecay (p1_modelA Δ) Δ := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨Real.rpow_le_rpow_of_exponent_le h1 (by linarith),
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)⟩

/-- The exact ratio `A_u = (v/u)^{2Δ} A_v` of the model average. -/
theorem p1_modelA_ratio {Δ : ℝ} {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) :
    p1_modelA Δ u = ((v : ℝ) / u) ^ (2 * Δ) * p1_modelA Δ v := by
  unfold p1_modelA
  have hu' : (0 : ℝ) < u := Nat.cast_pos.mpr (by omega)
  have hv' : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  rw [Real.div_rpow hv'.le hu'.le, Real.rpow_neg hu'.le, Real.rpow_neg hv'.le]
  have h1 : 0 < (u : ℝ) ^ (2 * Δ) := Real.rpow_pos_of_pos hu' _
  have h2 : 0 < (v : ℝ) ^ (2 * Δ) := Real.rpow_pos_of_pos hv' _
  field_simp

theorem p1_modelM_basic {βc b : ℝ} (hb : 0 < b) : PlusMagnetizationBasic (p1_modelM βc b) βc := by
  refine ⟨fun x hx y hy hxy => ?_, fun β hβ => p1_modelM_pos hβ⟩
  have hx' : βc < x := hx
  have hy' : βc < y := hy
  unfold p1_modelM
  rw [ite_eq_left hx', ite_eq_left hy']
  exact min_le_min_left _ (Real.rpow_le_rpow (by linarith) (by linarith) hb.le)

theorem p1_modelG_squareBelow {βc b Δ : ℝ} :
    PlusSquareBelowPair (p1_modelM βc b) (p1_modelG βc b Δ) βc := by
  intro β _ z
  unfold p1_modelG
  split_ifs
  · exact pow_le_one₀ (p1_modelM_nonneg _ _ _) (p1_modelM_le_one _ _ _)
  · exact le_max_right _ _

theorem p1_modelG_le_one {βc b Δ : ℝ} (hΔ : 0 ≤ Δ) : PairAtMostOne (p1_modelG βc b Δ) := by
  intro β z
  unfold p1_modelG
  split_ifs
  · exact le_rfl
  · exact max_le (p1_modelA_le_one hΔ _)
      (pow_le_one₀ (p1_modelM_nonneg _ _ _) (p1_modelM_le_one _ _ _))

/-- At `β_c` the model pair correlation is `A_{|z|}` off the origin. -/
theorem p1_modelG_crit {βc b Δ : ℝ} {z : Fin 3 → ℤ} (hz : z ≠ 0) :
    p1_modelG βc b Δ βc z = p1_modelA Δ (supNorm z) := by
  unfold p1_modelG
  rw [ite_eq_right hz, p1_modelM_self, zero_pow two_ne_zero]
  exact max_eq_left (p1_modelA_nonneg _ _)

theorem p1_model_crit_le {βc b Δ : ℝ} {z : Fin 3 → ℤ} (hz : z ≠ 0) :
    p1_modelG βc b Δ βc z ≤ 1 * p1_modelA Δ (supNorm z) := by
  rw [p1_modelG_crit hz, one_mul]

theorem p1_model_pairBounds {βc b Δ : ℝ} :
    CriticalPairBounds (p1_modelG βc b Δ) (p1_modelA Δ) βc :=
  ⟨fun _ hn => p1_modelA_pos hn,
    ⟨1, one_pos, 2 * Δ, fun _ _ hu huv => by rw [one_mul]; exact (p1_modelA_ratio hu huv).le⟩,
    ⟨1, one_pos, fun _ hz => p1_model_crit_le hz⟩⟩

/-- If `x^{-2Δ} ≤ (t^{νΔ})^2` with `x, t, Δ > 0`, then `x t^ν ≥ 1`. -/
theorem p1_one_le_mul {x t ν Δ : ℝ} (hx : 0 < x) (ht : 0 < t) (hΔ : 0 < Δ)
    (h : x ^ (-(2 * Δ)) ≤ (t ^ (ν * Δ)) ^ 2) : 1 ≤ x * t ^ ν := by
  by_contra hlt
  push Not at hlt
  have hbase : 0 ≤ x * t ^ ν := by positivity
  have h1 : (x * t ^ ν) ^ (2 * Δ) < 1 := Real.rpow_lt_one hbase hlt (by linarith)
  have h2 : (x * t ^ ν) ^ (2 * Δ) = x ^ (2 * Δ) * (t ^ (ν * Δ)) ^ 2 := by
    rw [Real.mul_rpow hx.le (by positivity), ← Real.rpow_mul ht.le, ← Real.rpow_natCast,
      ← Real.rpow_mul ht.le, show ν * (2 * Δ) = ν * Δ * ((2 : ℕ) : ℝ) by push_cast; ring]
  have h3 : x ^ (2 * Δ) * x ^ (-(2 * Δ)) = 1 := by
    rw [← Real.rpow_add hx]; simp
  have h4 : 0 < x ^ (2 * Δ) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h h4.le
  linarith

/-- From `x t^ν ≥ 1` with `ν (3 - E) = 1`: `t x^{3-E+ε} ≥ 1` for `x ≥ 1`, `ε > 0`. -/
theorem p1_one_le_scale {x t E ε : ℝ} (hx : 1 ≤ x) (ht : 0 < t) (hE : E < 3) (hε : 0 < ε)
    (h : 1 ≤ x * t ^ nu E) : 1 ≤ t * x ^ (3 - E + ε) := by
  have hE' : 0 < 3 - E := by linarith
  have h1 : 1 ≤ (x * t ^ nu E) ^ (3 - E) := Real.one_le_rpow h hE'.le
  have hν : nu E * (3 - E) = 1 := by
    unfold nu; exact one_div_mul_cancel hE'.ne'
  have h2 : (x * t ^ nu E) ^ (3 - E) = x ^ (3 - E) * t := by
    rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul ht.le, hν, Real.rpow_one]
  have h3 : x ^ (3 - E) ≤ x ^ (3 - E + ε) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h4 := mul_le_mul_of_nonneg_right h3 ht.le
  rw [h2] at h1
  linarith

/-- Every member `N` of the model's excess set at `β_c + t` satisfies `t N^{3-E+ε} ≥ 1`. -/
theorem p1_model_member_bound {βc Δ E ε δ t : ℝ} (hΔ : 0 < Δ) (hE : E < 3) (hε : 0 < ε)
    (hδ : 0 < δ) (ht : 0 < t) {N : ℕ} (hN1 : 1 ≤ N) {z : Fin 3 → ℤ} (hzN : supNorm z = N)
    (hexc : δ * p1_modelA Δ N ≤
      p1_modelG βc (nu E * Δ) Δ (βc + t) z - p1_modelG βc (nu E * Δ) Δ βc z) :
    1 ≤ t * (N : ℝ) ^ (3 - E + ε) := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [p1_supNorm_zero] at hzN
    omega
  rw [p1_modelG_crit hz0] at hexc
  unfold p1_modelG at hexc
  rw [ite_eq_right hz0, hzN] at hexc
  have hAN : 0 < p1_modelA Δ N := p1_modelA_pos hN1
  have hle : p1_modelA Δ N ≤ p1_modelM βc (nu E * Δ) (βc + t) ^ 2 := by
    rcases le_total (p1_modelA Δ N) (p1_modelM βc (nu E * Δ) (βc + t) ^ 2) with h | h
    · exact h
    · rw [max_eq_left h] at hexc
      nlinarith [mul_pos hδ hAN]
  have hm := p1_modelM_le_rpow (b := nu E * Δ) (show βc < βc + t by linarith)
  rw [show βc + t - βc = t by ring] at hm
  have hsq := pow_le_pow_left₀ (p1_modelM_nonneg βc (nu E * Δ) (βc + t)) hm 2
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have key := p1_one_le_mul (x := (N : ℝ)) (by linarith) ht hΔ (hle.trans hsq)
  exact p1_one_le_scale hN ht hE hε key

/-- The model satisfies Proposition 2.10's lower bound on the first excess scale (with
`δ₁ = 1` and `c = 1`, for every `t > 0`). -/
theorem p1_model_excessScale {βc Δ E : ℝ} (hΔ : 0 < Δ) (hb : 0 < nu E * Δ) (hE : E < 3) :
    FirstExcessScale (firstExcessScale (p1_modelG βc (nu E * Δ) Δ) (p1_modelA Δ) βc) βc E := by
  intro ε hε
  refine ⟨1, one_pos, fun δ hδ => ⟨1, one_pos, ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) < t := ht
  have hne := p1_excess_set_nonempty (G := p1_modelG βc (nu E * Δ) Δ) hΔ (p1_modelA_decay Δ)
    (p1_modelM_basic hb) p1_modelG_squareBelow one_pos (fun _ hz => p1_model_crit_le hz) hδ.1
    (show βc < βc + t by linarith)
  obtain ⟨hN1, z, hzN, hexc⟩ := Nat.sInf_mem hne
  exact p1_model_member_bound hΔ hE hε hδ.1 ht0 hN1 hzN hexc

theorem p1_clipped_mean {Δ E βc β : ℝ} (hb : 0 < nu E * Δ) (hβ : βc < β) :
    p1_modelM βc (nu E * Δ) β = p1_mPlus Δ E βc (min β (βc + 1)) := by
  rcases le_total β (βc + 1) with h | h
  · rw [min_eq_left h, p1_modelM_eq hβ (by linarith) hb.le]
    simp [p1_mPlus, max_eq_left (sub_pos.mpr hβ).le]
  · rw [min_eq_right h, p1_mPlus_add _ _ _ one_pos, Real.one_rpow]
    unfold p1_modelM
    rw [ite_eq_left hβ, min_eq_left (Real.one_le_rpow (by linarith) hb.le)]

theorem p1_clipped_arms {Δ E βc : ℝ} (hdims : CriticalDims Δ E) :
    OrderedArmEstimates (p1_modelM βc (nu E * Δ)) (p1_modelA Δ) βc E := by
  obtain ⟨hΔ, _, hν, _, _⟩ := p1_consts hdims
  intro η hη
  obtain ⟨α₀, hα₀, h⟩ := p1_model_arms hdims (p1_modelA_decay Δ) βc η hη
  refine ⟨α₀, hα₀, ?_⟩
  intro α hα
  obtain ⟨c, hc, C, hC, θ, hθ, hm⟩ := h α hα
  refine ⟨c, hc, C, hC, θ, hθ, ?_⟩
  filter_upwards [hm, p1_eventually_mem_Ioo] with t ht hsmall
  filter_upwards [ht, ae_restrict_mem measurableSet_Icc] with β hβ hmem
  have heq : p1_modelM βc (nu E * Δ) =ᶠ[𝓝 β] p1_mPlus Δ E βc := by
    filter_upwards [Ioo_mem_nhds (show βc < β by linarith [hmem.1, hsmall.1])
      (show β < βc + 1 by linarith [hmem.2, hsmall.2])] with x hx
    rw [p1_clipped_mean (mul_pos hν hΔ) hx.1, min_eq_left hx.2.le]
  rw [heq.eq_of_nhds, heq.deriv_eq]
  exact hβ

/-- One concrete family satisfying the scalar hypotheses of both the
spontaneous exponent and the positive-field consequences. -/
theorem deep_hypotheses_consistent_proof {Δ E : ℝ} (hdims : CriticalDims Δ E) (βc : ℝ) :
    ∃ (mPlus : ℝ → ℝ) (m P : ℝ → ℝ → ℝ) (G : ℝ → (Fin 3 → ℤ) → ℝ) (A : ℕ → ℝ),
      CriticalAverageDecay A Δ ∧ PlusMagnetizationBasic mPlus βc ∧
      PlusSquareBelowPair mPlus G βc ∧ PairAtMostOne G ∧ CriticalPairBounds G A βc ∧
      FirstExcessScale (firstExcessScale G A βc) βc E ∧ OrderedArmEstimates mPlus A βc E ∧
      FieldMagnetizationBasic m mPlus βc ∧ EosBoxUpper m A βc Δ E ∧
      CriticalIsotherm m βc Δ ∧ PressureIntegral P m βc := by
  obtain ⟨hΔ, _, hν, _, _⟩ := p1_consts hdims
  have hb := mul_pos hν hΔ
  have hE : E < 3 := by linarith [hdims.2.2.2]
  let clip := fun β : ℝ => min β (βc + 1)
  have hclip : ∀ β > βc, βc < clip β := fun _ h => lt_min h (by linarith)
  refine ⟨p1_modelM βc (nu E * Δ), fun β => p1_m Δ E βc (clip β),
    fun β => p1_P Δ E βc (clip β), p1_modelG βc (nu E * Δ) Δ, p1_modelA Δ,
    p1_modelA_decay Δ, p1_modelM_basic hb, p1_modelG_squareBelow, p1_modelG_le_one hΔ.le,
    p1_model_pairBounds, p1_model_excessScale hΔ hb hE, p1_clipped_arms hdims,
    ?_, ?_, ?_, ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := p1_fieldMagnetizationBasic hdims βc
    have hle : ∀ β ≥ βc, βc ≤ clip β := fun _ h => le_min h (by linarith)
    refine ⟨fun h hh x hx y hy hxy => h₁ h hh (hle x hx) (hle y hy)
      (min_le_min_right _ hxy), fun β hβ => h₂ _ (hle β hβ), ?_⟩
    intro β hβ
    rw [p1_clipped_mean hb hβ]
    exact h₃ _ (hclip β hβ)
  · obtain ⟨a, ha, h⟩ := p1_eosBoxUpper hdims βc
    refine ⟨a, ha, ?_⟩
    intro α hα
    obtain ⟨C, hC, hbox⟩ := h α hα
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbox, p1_eventually_mem_Ioo] with t ht hsmall
    rw [show clip (βc + t) = βc + t from min_eq_left (by linarith [hsmall.2])]
    exact ht
  · simp only [CriticalIsotherm]
    rw [show clip βc = βc from min_eq_left (by linarith)]
    exact p1_criticalIsotherm hdims βc
  · exact fun β hβ => p1_pressureIntegral Δ E βc _ (hclip β hβ)

end IsingOrderedPhase
