-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingOrderedPhase.Proofs.ArmWitness
public import IsingOrderedPhase.Defs.Excess
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A scalar interpolation for the bounded power model

Use a linear path between the two pair values. Split its nonnegative
derivative equally among a number of far indices equal to the cube of the radius. This checks compatibility of
the scalar path assumption with the explicit model used for the arm bounds.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingOrderedPhase

theorem p1_pair_size {βc b Δ β δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ)
    {n : ℕ} (hn : 1 ≤ n)
    (heq : n = firstExcessScale (p1_modelG βc b Δ) (p1_modelA Δ) βc β δ)
    {z : Fin 3 → ℤ} (hz : supNorm z = n) :
    p1_modelG βc b Δ β z - p1_modelG βc b Δ βc z ≤
      (1 + (1 + δ) * (2 : ℝ) ^ (2 * Δ)) * p1_modelA Δ n := by
  have hne : z ≠ 0 := by
    rintro rfl
    rw [p1_supNorm_zero] at hz
    omega
  have ha := p1_modelA_pos (Δ := Δ) hn
  have hcost := mul_pos (add_pos one_pos hδ) (Real.rpow_pos_of_pos zero_lt_two (2 * Δ))
  rw [p1_modelG_crit hne, hz]
  by_cases h1 : n = 1
  · rw [h1]
    have hub := p1_modelG_le_one (βc := βc) (b := b) hΔ.le β z
    simp only [p1_modelA, Nat.cast_one, Real.one_rpow, mul_one]
    linarith
  have hpred : 1 ≤ n - 1 := by omega
  have hl : n - 1 < firstExcessScale (p1_modelG βc b Δ) (p1_modelA Δ) βc β δ := by
    rw [← heq]
    omega
  have hlt : p1_modelG βc b Δ β (axisPoint (n-1)) - p1_modelG βc b Δ βc (axisPoint (n-1))
      < δ * p1_modelA Δ (n - 1) := by
    apply lt_of_not_ge
    intro h
    exact Nat.notMem_of_lt_sInf hl ⟨hpred, _, p1_supNorm_axisPoint _, h⟩
  rw [p1_modelG_crit (p1_axisPoint_ne_zero hpred), p1_supNorm_axisPoint] at hlt
  have hm : p1_modelM βc b β ^ 2 ≤ (1 + δ) * p1_modelA Δ (n-1) := by
    unfold p1_modelG at hlt
    rw [ite_eq_right (p1_axisPoint_ne_zero hpred), p1_supNorm_axisPoint] at hlt
    linarith [le_max_right (p1_modelA Δ (n-1)) (p1_modelM βc b β ^ 2)]
  have hu : (n : ℝ) / (↑(n-1) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hpred : 0 < (↑(n-1) : ℝ))]
    exact_mod_cast (show n ≤ 2 * (n - 1) by omega)
  have hr : p1_modelA Δ (n-1) ≤ (2 : ℝ) ^ (2 * Δ) * p1_modelA Δ n := by
    rw [p1_modelA_ratio hpred (Nat.sub_le n 1)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hu (by linarith)) ha.le
  have hfinal := hm.trans (mul_le_mul_of_nonneg_left hr (by linarith))
  unfold p1_modelG
  rw [ite_eq_right hne, hz, sub_le_iff_le_add]
  exact max_le (by nlinarith [mul_pos hcost ha]) (by linarith)

theorem p1_model_ratio {Δ E : ℝ} (hdims : CriticalDims Δ E) :
    CriticalScaleRatio (p1_modelA Δ) := by
  refine ⟨2 * Δ, by linarith [hdims.1], 1, one_pos, ?_⟩
  intro u v hu huv
  have hu' : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hv' : (0 : ℝ) < v := hu'.trans_le (Nat.cast_le.mpr huv)
  unfold p1_modelA
  rw [one_mul, Real.div_rpow hv'.le hu'.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hu' _).ne']

/-- A constant slope can be realized with no near indices and `n³` equal
far responses. This is a witness for the scalar inequalities only. -/
theorem p1_linear_responses {f : ℝ → ℝ} {n K : ℕ} {t q C a κ E : ℝ}
    (hn : 1 ≤ n) (hK : 10 ≤ K) (hC : 1 ≤ C)
    (hf : ∀ s, HasDerivAt f q s) (hq : 0 ≤ q)
    (hbound : q ≤ C * a * ((n : ℝ) ^ 3 * (n : ℝ) ^ (-E + κ))) :
    BondResponses f t a E κ C K n := by
  have hn' : 0 < (n : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hn) _
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  refine ⟨fun _ => 0, n ^ 3, ?_, ?_, ?_⟩
  · intro u _
    rw [Nat.cast_zero]
    exact mul_nonneg (zero_le_one.trans hC) (sq_nonneg _)
  · rw [Nat.cast_pow]
    have hkn := le_mul_of_one_le_left (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hK'
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hkn 3).trans
      (le_mul_of_one_le_left (by positivity) hC)
  intro s _
  refine ⟨fun _ _ => 0, fun _ => q / (n : ℝ) ^ 3, ?_, fun _ _ i => Fin.elim0 i, ?_⟩
  · simpa [mul_div_cancel₀ _ hn'.ne'] using hf s
  · intro _
    rw [abs_of_nonneg (div_nonneg hq hn'.le), div_le_iff₀ hn']
    exact hbound.trans_eq (by ring)

/-- Every site on the first excess shell has an admissible scalar path. -/
theorem p1_model_path {Δ E βc : ℝ} (hdims : CriticalDims Δ E) :
    HeatedBondPath (p1_modelG βc (nu E * Δ) Δ) (p1_modelA Δ) βc E := by
  obtain ⟨hΔ, _, hν, _, _⟩ := p1_consts hdims
  have hE : E < 3 := by linarith [hdims.2.2.2]
  intro κ hκ
  refine ⟨1, one_pos, ?_⟩
  intro δ hδ
  let C := 1 + (1 + δ) * (2 : ℝ) ^ (2 * Δ)
  have hC : 1 ≤ C := le_add_of_nonneg_right
    (mul_pos (add_pos one_pos hδ.1) (Real.rpow_pos_of_pos zero_lt_two (2 * Δ))).le
  refine ⟨1, one_pos, fun K hk => ⟨C, one_pos.trans_le hC, ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  let G := p1_modelG βc (nu E * Δ) Δ
  let A := p1_modelA Δ
  let n := firstExcessScale G A βc (βc + t) δ
  have hne := p1_excess_set_nonempty (G := G) hΔ (p1_modelA_decay Δ)
    (p1_modelM_basic (mul_pos hν hΔ)) p1_modelG_squareBelow one_pos
    (fun _ hz => p1_model_crit_le hz) hδ.1 (show βc < βc + t by linarith)
  obtain ⟨hn, z₀, hz₀, hexcess⟩ := Nat.sInf_mem hne
  have hn' : 1 ≤ n := hn
  have ha : 0 < A n := p1_modelA_pos hn'
  have hscale := p1_model_member_bound hΔ hE hκ hδ.1 ht' hn hz₀ hexcess
  dsimp only
  intro z hz
  let q := (G (βc + t) z - G βc z) / t
  let f := fun s : ℝ => G βc z + s * q
  have hf : ∀ s, HasDerivAt f q s := by
    intro s
    simpa [f] using (((hasDerivAt_id' s).mul_const q).const_add (G βc z))
  refine ⟨f, ?_, ?_, fun s _ => (hf s).continuousAt.continuousWithinAt,
    p1_linear_responses hn' hk hC hf ?_ ?_⟩
  · unfold f q
    rw [mul_div_cancel₀ _ ht'.ne']
    unfold G
    ring
  · unfold f
    rw [zero_mul, add_zero, one_mul]
    exact le_add_of_nonneg_right (p1_modelA_nonneg _ _)
  · apply div_nonneg _ ht'.le
    apply sub_nonneg.mpr
    have hz' : z ≠ 0 := by
      rintro rfl
      rw [p1_supNorm_zero] at hz
      change 0 = n at hz
      omega
    unfold G
    rw [p1_modelG_crit hz']
    unfold p1_modelG
    rw [ite_eq_right hz']
    exact le_max_left _ _
  · have hbound : G (βc + t) z - G βc z ≤ C * A n :=
      p1_pair_size hΔ hδ.1 hn' rfl hz
    have hlast : (n : ℝ) ^ (3 - E + κ) = (n : ℝ) ^ 3 * (n : ℝ) ^ (-E + κ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (Nat.cast_pos.mpr hn' : 0 < (n : ℝ))]
      congr 1
      push_cast
      ring
    refine (div_le_div_of_nonneg_right hbound ht'.le).trans ?_
    rw [← hlast, div_le_iff₀ ht', mul_assoc, mul_comm _ t]
    exact le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hC) ha.le) hscale

/-- Joint consistency including the ratio and interpolation hypotheses. -/
theorem excess_hypotheses_consistent_proof {Δ E : ℝ} (hdims : CriticalDims Δ E) (βc : ℝ) :
    ∃ (mPlus : ℝ → ℝ) (m P : ℝ → ℝ → ℝ) (G : ℝ → (Fin 3 → ℤ) → ℝ) (A : ℕ → ℝ),
      CriticalAverageDecay A Δ ∧ PlusMagnetizationBasic mPlus βc ∧
      PlusSquareBelowPair mPlus G βc ∧ PairAtMostOne G ∧ CriticalPairBounds G A βc ∧
      CriticalScaleRatio A ∧ HeatedBondPath G A βc E ∧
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
    p1_model_pairBounds, p1_model_ratio hdims, p1_model_path hdims,
    p1_model_excessScale hΔ hb hE, p1_clipped_arms hdims,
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
