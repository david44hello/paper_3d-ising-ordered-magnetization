-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingOrderedPhase.Defs.Basic
public import IsingOrderedPhase.Defs.Hypotheses
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The ordered equation of state

This file proves two results on the ordered side `β > β_c`, in a positive field `h`.

* `sec_6_2_pressure_proof`: the pressure difference `P(β, h) - P(β, 0) = ∫_0^h m(β, s) ds` lies
  between `(1/2) h m(β, h/2)` and `h m(β, h)`. The magnetization is nondecreasing in the field
  and bounded below by the spontaneous magnetization `m_+(β) > 0`, so it is integrable on
  `[0, h]`, and the two bounds follow by comparing it with constants.
* `thm_1_1_ii_of`: for a field `h = t ^ (q + o(1))`, the magnetization at `β_c + t` is
  `t ^ (w_+(q) + o(1))` and the pressure difference is `t ^ (q + w_+(q) + o(1))`, given the
  lower bound `m_+(β_c + t) ≥ t ^ (ν Δ + o(1))` as a hypothesis. The lower bound on the
  magnetization is the larger of `m_+(β_c + t)` and `m(β_c, h)` (monotonicity); the upper bound
  is the box comparison at the radius `l = ⌊min {r, h ^ (-1/y_h)}⌋`, which gives
  `m ≤ l ^ (-Δ + o(1))`.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingOrderedPhase

/-! ### Powers near zero -/

lemma h1_tendsto_rpow {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => t ^ c) (𝓝[>] 0) (𝓝 0) := by
  have h := ((Real.continuousAt_rpow_const 0 c (Or.inr hc.le)).tendsto).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa [Real.zero_rpow hc.ne'] using h

lemma h1_eventually_rpow_lt {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ c < K :=
  (h1_tendsto_rpow hc).eventually (eventually_lt_nhds hK)

lemma h1_eventually_le_rpow_neg {c : ℝ} (hc : c < 0) (B : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), B ≤ t ^ c := by
  have hB : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  filter_upwards [h1_eventually_rpow_lt (neg_pos.mpr hc) (inv_pos.mpr hB), self_mem_nhdsWithin]
    with t h1 ht
  have ht' : 0 < t := ht
  have hpos : 0 < t ^ (-c) := Real.rpow_pos_of_pos ht' _
  have heq : t ^ c = (t ^ (-c))⁻¹ := by rw [Real.rpow_neg ht'.le, inv_inv]
  rw [heq]
  exact (le_max_left B 1).trans ((le_inv_comm₀ hB hpos).mpr h1.le)

/-! ### Logarithmic exponents -/

lemma h1_pos_of_logLower {f : ℝ → ℝ} {a : ℝ} (hf : LogLower f a) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t := by
  filter_upwards [hf 1 one_pos, self_mem_nhdsWithin] with t h1 ht
  exact (Real.rpow_pos_of_pos ht _).trans_le h1

lemma h1_logLower_mono {f g : ℝ → ℝ} {a : ℝ} (hg : LogLower g a)
    (hgf : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ f t) : LogLower f a := fun ε hε => by
  filter_upwards [hg ε hε, hgf] with t h1 h2
  exact h1.trans h2

lemma h1_logUpper_mono {f g : ℝ → ℝ} {a : ℝ} (hg : LogUpper g a)
    (hfg : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ g t) : LogUpper f a := fun ε hε => by
  filter_upwards [hg ε hε, hfg] with t h1 h2
  exact h2.trans h1

lemma h1_logLower_of_bigO {f : ℝ → ℝ} {a K : ℝ} (hK : 0 < K)
    (hf : ∀ᶠ t in 𝓝[>] (0 : ℝ), K * t ^ a ≤ f t) : LogLower f a := fun ε hε => by
  filter_upwards [hf, h1_eventually_rpow_lt hε hK, self_mem_nhdsWithin] with t h1 h2 ht
  have ht' : 0 < t := ht
  calc t ^ (a + ε) = t ^ ε * t ^ a := by rw [Real.rpow_add ht']; ring
    _ ≤ K * t ^ a := mul_le_mul_of_nonneg_right h2.le (Real.rpow_nonneg ht'.le _)
    _ ≤ f t := h1

lemma h1_logUpper_of_bigO {f : ℝ → ℝ} {a K : ℝ}
    (hf : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ K * t ^ a) : LogUpper f a := fun ε hε => by
  have hlim : Tendsto (fun t : ℝ => K * t ^ ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h1_tendsto_rpow hε).const_mul K
  filter_upwards [hf, hlim.eventually (eventually_lt_nhds one_pos), self_mem_nhdsWithin]
    with t h1 h2 ht
  have ht' : 0 < t := ht
  calc f t ≤ K * t ^ a := h1
    _ = (K * t ^ ε) * t ^ (a - ε) := by
        rw [mul_assoc, ← Real.rpow_add ht']; ring_nf
    _ ≤ 1 * t ^ (a - ε) := mul_le_mul_of_nonneg_right h2.le (Real.rpow_nonneg ht'.le _)
    _ = t ^ (a - ε) := one_mul _

lemma h1_logUpper_of_approx {f : ℝ → ℝ} {w : ℝ}
    (H : ∀ ε > 0, ∃ a, w - ε ≤ a ∧ LogUpper f a) : LogUpper f w := fun ε hε => by
  obtain ⟨a, ha, hf⟩ := H (ε / 2) (half_pos hε)
  filter_upwards [hf (ε / 2) (half_pos hε), Ioo_mem_nhdsGT one_pos] with t h1 ht
  exact h1.trans (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith))

lemma h1_logLower_min {f : ℝ → ℝ} {a b : ℝ} (ha : LogLower f a) (hb : LogLower f b) :
    LogLower f (min a b) := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

lemma h1_logExp_mul {f g : ℝ → ℝ} {a b : ℝ} (hf : LogExp f a) (hg : LogExp g b) :
    LogExp (fun t => f t * g t) (a + b) := by
  refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · filter_upwards [hf.1 (ε / 2) (half_pos hε), hg.1 (ε / 2) (half_pos hε), self_mem_nhdsWithin]
      with t h1 h2 ht
    have ht' : 0 < t := ht
    calc t ^ (a + b + ε) = t ^ (a + ε / 2) * t ^ (b + ε / 2) := by
          rw [← Real.rpow_add ht']; ring_nf
      _ ≤ f t * g t := mul_le_mul h1 h2 (Real.rpow_nonneg ht'.le _)
          ((Real.rpow_nonneg ht'.le _).trans h1)
  · filter_upwards [hf.2 (ε / 2) (half_pos hε), hg.2 (ε / 2) (half_pos hε),
      h1_pos_of_logLower hg.1, self_mem_nhdsWithin] with t h1 h2 h3 ht
    have ht' : 0 < t := ht
    calc f t * g t ≤ t ^ (a - ε / 2) * t ^ (b - ε / 2) :=
          mul_le_mul h1 h2 h3.le (Real.rpow_nonneg ht'.le _)
      _ = t ^ (a + b - ε) := by rw [← Real.rpow_add ht']; ring_nf

lemma h1_logExp_const_mul {f : ℝ → ℝ} {a c : ℝ} (hc : 0 < c) (hf : LogExp f a) :
    LogExp (fun t => c * f t) a := by
  refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · have hL : LogLower (fun t => c * f t) (a + ε / 2) := h1_logLower_of_bigO hc
      ((hf.1 (ε / 2) (half_pos hε)).mono fun t ht => mul_le_mul_of_nonneg_left ht hc.le)
    filter_upwards [hL (ε / 2) (half_pos hε)] with t ht
    calc t ^ (a + ε) = t ^ (a + ε / 2 + ε / 2) := by ring_nf
      _ ≤ c * f t := ht
  · have hU : LogUpper (fun t => c * f t) (a - ε / 2) := h1_logUpper_of_bigO
      ((hf.2 (ε / 2) (half_pos hε)).mono fun t ht => mul_le_mul_of_nonneg_left ht hc.le)
    filter_upwards [hU (ε / 2) (half_pos hε)] with t ht
    calc c * f t ≤ t ^ (a - ε / 2 - ε / 2) := ht
      _ = t ^ (a - ε) := by ring_nf

lemma h1_tendsto_of_logExp {h : ℝ → ℝ} {q : ℝ} (hq : 0 < q) (hh : LogExp h q) :
    Tendsto h (𝓝[>] 0) (𝓝[>] 0) := by
  have hpos := h1_pos_of_logLower hh.1
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, hpos⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h1_tendsto_rpow (half_pos hq)) (hpos.mono fun t ht => ht.le) ?_
  filter_upwards [hh.2 (q / 2) (half_pos hq)] with t ht
  calc h t ≤ t ^ (q - q / 2) := ht
    _ = t ^ (q / 2) := by ring_nf

/-- A lower exponent `a ≥ 0` of `g` at `0+`, composed with `h = t ^ (q + o(1))`. -/
lemma h1_logLower_comp {g h : ℝ → ℝ} {a q : ℝ} (hg : LogLower g a) (ha : 0 ≤ a) (hq : 0 < q)
    (hh : LogExp h q) : LogLower (fun t => g (h t)) (q * a) := fun ε hε => by
  have hqa : 0 < q + a + 1 := by linarith
  set η := min 1 (ε / (q + a + 1)) with hη_def
  have hη0 : 0 < η := lt_min one_pos (div_pos hε hqa)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η * (q + a + 1) ≤ ε := (le_div_iff₀ hqa).mp (min_le_right _ _)
  have hexp : (q + η) * (a + η) ≤ q * a + ε := by
    nlinarith [mul_le_mul_of_nonneg_left hη1 hη0.le]
  filter_upwards [(h1_tendsto_of_logExp hq hh).eventually (hg η hη0), hh.1 η hη0,
    Ioo_mem_nhdsGT one_pos] with t h1 h2 ht
  calc t ^ (q * a + ε) ≤ t ^ ((q + η) * (a + η)) :=
        Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hexp
    _ = (t ^ (q + η)) ^ (a + η) := Real.rpow_mul ht.1.le _ _
    _ ≤ (h t) ^ (a + η) := Real.rpow_le_rpow (Real.rpow_nonneg ht.1.le _) h2 (by linarith)
    _ ≤ g (h t) := h1

/-! ### Monotonicity of the magnetization -/

lemma h1_mPlus_le_m {βc : ℝ} {mPlus : ℝ → ℝ} {m : ℝ → ℝ → ℝ}
    (hfield : FieldMagnetizationBasic m mPlus βc) {β s : ℝ} (hβ : βc < β) (hs : 0 < s) :
    mPlus β ≤ m β s := by
  refine le_of_tendsto (hfield.2.2 β hβ) ?_
  filter_upwards [Ioo_mem_nhdsGT hs] with u hu
  exact hfield.2.1 β hβ.le hu.1 hs hu.2.le

lemma h1_mcrit_le_m {βc : ℝ} {mPlus : ℝ → ℝ} {m : ℝ → ℝ → ℝ}
    (hfield : FieldMagnetizationBasic m mPlus βc) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) :
    m βc s ≤ m (βc + t) s :=
  hfield.1 s hs (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (by linarith)

/-- The magnetization in the field on `(0, ∞)`, extended to the field `0` by `m_+(β)`, is
nondecreasing on `[0, ∞)`. -/
lemma h1_ext_monotoneOn {βc : ℝ} {mPlus : ℝ → ℝ} {m : ℝ → ℝ → ℝ}
    (hfield : FieldMagnetizationBasic m mPlus βc) {β : ℝ} (hβ : βc < β) :
    MonotoneOn (fun s => if 0 < s then m β s else mPlus β) (Set.Ici 0) := by
  intro a _ b _ hab
  by_cases ha0 : 0 < a
  · have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
    simp only [ha0, hb0, ↓reduceIte]
    exact hfield.2.1 β hβ.le ha0 hb0 hab
  · simp only [ha0, ↓reduceIte]
    by_cases hb0 : 0 < b
    · simp only [hb0, ↓reduceIte]
      exact h1_mPlus_le_m hfield hβ hb0
    · simp [hb0]

/-! ### The pressure display -/

/-- For `β > β_c` and `h > 0`, `(1/2) h m(β, h/2) ≤ P(β, h) - P(β, 0) ≤ h m(β, h)`. -/
theorem sec_6_2_pressure_proof {βc : ℝ} {mPlus : ℝ → ℝ} {m P : ℝ → ℝ → ℝ}
    (hbasic : PlusMagnetizationBasic mPlus βc) (hfield : FieldMagnetizationBasic m mPlus βc)
    (hP : PressureIntegral P m βc) {β h : ℝ} (hβ : βc < β) (hh : 0 < h) :
    1 / 2 * h * m β (h / 2) ≤ P β h - P β 0 ∧ P β h - P β 0 ≤ h * m β h := by
  set g : ℝ → ℝ := fun s => if 0 < s then m β s else mPlus β with hg_def
  have hmono : MonotoneOn g (Set.Ici 0) := h1_ext_monotoneOn hfield hβ
  have hint : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable g volume a b := fun a b ha hb =>
    (hmono.mono fun x hx => Set.mem_Ici.mpr ((le_inf ha hb).trans hx.1)).intervalIntegrable
  have hgm : ∀ s, 0 < s → g s = m β s := fun s hs => by simp [hg_def, hs]
  have hlow : ∀ s, 0 ≤ s → mPlus β ≤ g s := fun s hs => by
    rcases hs.lt_or_eq with hs | hs
    · rw [hgm s hs]
      exact h1_mPlus_le_m hfield hβ hs
    · subst hs
      simp [hg_def]
  have heq : ∫ s in (0 : ℝ)..h, m β s = ∫ s in (0 : ℝ)..h, g s := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
    rw [Set.uIoc_of_le hh.le] at hs
    exact (hgm s hs.1).symm
  have hpos := hbasic.2 β hβ
  rw [hP β hβ h hh, heq]
  have hh2 : 0 < h / 2 := by positivity
  constructor
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (h / 2) le_rfl hh2.le)
      (hint (h / 2) h hh2.le hh.le)]
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..h / 2, g s :=
      intervalIntegral.integral_nonneg hh2.le fun s hs => hpos.le.trans (hlow s hs.1)
    have h2 : ∫ _ in (h / 2)..h, g (h / 2) ≤ ∫ s in (h / 2)..h, g s :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hint (h / 2) h hh2.le hh.le)
        fun s hs => hmono (Set.mem_Ici.mpr hh2.le) (Set.mem_Ici.mpr (by linarith [hs.1])) hs.1
    rw [intervalIntegral.integral_const, smul_eq_mul, hgm (h / 2) hh2] at h2
    have h3 : (h - h / 2) * m β (h / 2) = 1 / 2 * h * m β (h / 2) := by ring
    linarith
  · have h3 : ∫ s in (0 : ℝ)..h, g s ≤ ∫ _ in (0 : ℝ)..h, g h :=
      intervalIntegral.integral_mono_on hh.le (hint 0 h le_rfl hh.le) intervalIntegrable_const
        fun s hs => hmono hs.1 (Set.mem_Ici.mpr hh.le) hs.2
    rw [intervalIntegral.integral_const, smul_eq_mul, hgm h hh] at h3
    linarith

/-! ### The lower bound on the magnetization -/

lemma h1_mag_lower {βc Δ E : ℝ} {mPlus : ℝ → ℝ} {m : ℝ → ℝ → ℝ}
    (hdims : CriticalDims Δ E)
    (hlow : LogLower (fun t => mPlus (βc + t)) (betaMag Δ E))
    (hfield : FieldMagnetizationBasic m mPlus βc) (hiso : CriticalIsotherm m βc Δ)
    {q : ℝ} (hq : 0 < q) {h : ℝ → ℝ} (hh : LogExp h q) :
    LogLower (fun t => m (βc + t) (h t)) (wPlus Δ E q) := by
  obtain ⟨hΔ1, hΔ2, -, -⟩ := hdims
  have hy : 0 < yh Δ := by unfold yh; linarith
  have hΔ : 0 < Δ := by linarith
  have hpos := h1_pos_of_logLower hh.1
  have hA : LogLower (fun t => m (βc + t) (h t)) (nu E * Δ) := by
    refine h1_logLower_mono hlow ?_
    filter_upwards [hpos, self_mem_nhdsWithin] with t h1 ht
    exact h1_mPlus_le_m hfield (lt_add_of_pos_right βc (Set.mem_Ioi.mp ht)) h1
  have hB : LogLower (fun t => m (βc + t) (h t)) (q * Δ / yh Δ) := by
    have hd : 0 < 1 / deltaIso Δ := one_div_pos.mpr (div_pos hy hΔ)
    have hc := h1_logLower_comp hiso.1 hd.le hq hh
    have heq : q * (1 / deltaIso Δ) = q * Δ / yh Δ := by
      unfold deltaIso
      rw [one_div_div]
      ring
    rw [heq] at hc
    refine h1_logLower_mono hc ?_
    filter_upwards [hpos, self_mem_nhdsWithin] with t h1 ht
    exact h1_mcrit_le_m hfield (Set.mem_Ioi.mp ht).le h1
  exact h1_logLower_min hA hB

/-! ### The upper bound on the magnetization -/

lemma h1_eosRadius_le {Δ E α t h : ℝ} (hh : 0 ≤ h) :
    (eosRadius Δ E α t h : ℝ) ≤ h ^ (-1 / yh Δ) := by
  unfold eosRadius
  exact (Nat.floor_le (le_min (Nat.cast_nonneg _) (Real.rpow_nonneg hh _))).trans
    (min_le_right _ _)

lemma h1_eosRadius_gt {Δ E α t h : ℝ} :
    min (t ^ (-nu E + α)) (h ^ (-1 / yh Δ)) - 2 < (eosRadius Δ E α t h : ℝ) := by
  have h1 := Nat.sub_one_lt_floor (t ^ (-nu E + α))
  have h2 := Nat.sub_one_lt_floor (min (⌊t ^ (-nu E + α)⌋₊ : ℝ) (h ^ (-1 / yh Δ)))
  have h3 : min (t ^ (-nu E + α)) (h ^ (-1 / yh Δ)) - 1 ≤
      min (⌊t ^ (-nu E + α)⌋₊ : ℝ) (h ^ (-1 / yh Δ)) := by
    rw [← min_sub_sub_right]
    exact min_le_min h1.le (by linarith)
  unfold eosRadius windowRadius
  linarith

/-- One scale of the box comparison: if `A_l ≤ l ^ (-2Δ + η)` and `v ≤ l ^ (-y_h)`, then
`√A_l + v l^3 A_l ≤ 2 l ^ (-Δ + η)`. -/
lemma h1_box_term_le {Δ η l v a : ℝ} (hl : 1 ≤ l) (hv : 0 < v) (hy : 0 < yh Δ) (hη : 0 ≤ η)
    (hvl : l ≤ v ^ (-1 / yh Δ)) (ha : a ≤ l ^ (-(2 * Δ) + η)) :
    Real.sqrt a + v * (l ^ 3 * a) ≤ 2 * l ^ (-Δ + η) := by
  have hl0 : 0 < l := by linarith
  have hs : Real.sqrt a ≤ l ^ (-Δ + η) := by
    calc Real.sqrt a ≤ Real.sqrt (l ^ (-(2 * Δ) + η)) := Real.sqrt_le_sqrt ha
      _ = l ^ ((-(2 * Δ) + η) * (1 / 2)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hl0.le]
      _ ≤ l ^ (-Δ + η) := Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  have hvl' : v * l ^ (yh Δ) ≤ 1 := by
    have h1 : l ^ (yh Δ) ≤ (v ^ (-1 / yh Δ)) ^ (yh Δ) := Real.rpow_le_rpow hl0.le hvl hy.le
    rw [← Real.rpow_mul hv.le, div_mul_cancel₀ _ hy.ne', Real.rpow_neg_one] at h1
    calc v * l ^ (yh Δ) ≤ v * v⁻¹ := mul_le_mul_of_nonneg_left h1 hv.le
      _ = 1 := mul_inv_cancel₀ hv.ne'
  have hp : v * (l ^ 3 * a) ≤ l ^ (-Δ + η) := by
    have h3 : l ^ 3 * l ^ (-(2 * Δ) + η) = l ^ (yh Δ) * l ^ (-Δ + η) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hl0, ← Real.rpow_add hl0]
      congr 1
      unfold yh
      push_cast
      ring
    calc v * (l ^ 3 * a) ≤ v * (l ^ 3 * l ^ (-(2 * Δ) + η)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (pow_nonneg hl0.le 3)) hv.le
      _ = (v * l ^ (yh Δ)) * l ^ (-Δ + η) := by rw [h3]; ring
      _ ≤ 1 * l ^ (-Δ + η) := mul_le_mul_of_nonneg_right hvl' (Real.rpow_nonneg hl0.le _)
      _ = l ^ (-Δ + η) := one_mul _
  linarith

lemma h1_rpow_neg_le_of_half {l M s : ℝ} (hM : 0 < M) (hl : M / 2 ≤ l) (hs : 0 ≤ s) :
    l ^ (-s) ≤ 2 ^ s * M ^ (-s) := by
  calc l ^ (-s) ≤ (M / 2) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by positivity) hl (by linarith)
    _ = 2 ^ s * M ^ (-s) := by
        rw [Real.div_rpow hM.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) s,
          div_inv_eq_mul, mul_comm]

lemma h1_min_rpow_neg_le {T H s : ℝ} (hT : 0 ≤ T) (hH : 0 ≤ H) :
    (min T H) ^ (-s) ≤ T ^ (-s) + H ^ (-s) := by
  rcases min_choice T H with h | h <;> rw [h]
  · linarith [Real.rpow_nonneg hH (-s)]
  · linarith [Real.rpow_nonneg hT (-s)]

/-- The upper bound at fixed small parameters `α = η`: with `h ≤ t ^ (q - η)`,
`m(β_c + t, h) ≤ K t ^ min {(ν - η)(Δ - η), (q - η)(Δ - η)/y_h}` for all small `t`. -/
lemma h1_mag_upper_core {βc Δ E : ℝ} {m : ℝ → ℝ → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    {η C q : ℝ} (hη : 0 < η) (hην : η < nu E) (hηΔ : η < Δ) (hηq : η < q) (hC : 0 < C)
    (hbt : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v ∈ Set.Ioc (0 : ℝ) 1,
      m (βc + t) v ≤ C * (Real.sqrt (A (eosRadius Δ E η t v)) +
        v * ((eosRadius Δ E η t v : ℝ) ^ 3 * A (eosRadius Δ E η t v))))
    {h : ℝ → ℝ} (hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < h t)
    (hup : ∀ᶠ t in 𝓝[>] (0 : ℝ), h t ≤ t ^ (q - η)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), m (βc + t) (h t) ≤
      (C * 2 * 2 ^ (Δ - η) * 2) *
        t ^ (min ((nu E - η) * (Δ - η)) ((q - η) * (Δ - η) / yh Δ)) := by
  have hy : 0 < yh Δ := by unfold yh; linarith [hdims.2.1]
  have hs : 0 < Δ - η := by linarith
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hA η hη)
  have hyneg : -1 / yh Δ < 0 := div_neg_of_neg_of_pos (by norm_num) hy
  have hT := h1_eventually_le_rpow_neg (c := -nu E + η) (by linarith) (2 * N0 + 4)
  have hH := h1_eventually_le_rpow_neg (c := (q - η) * (-1 / yh Δ))
    (mul_neg_of_pos_of_neg (by linarith) hyneg) (2 * N0 + 4)
  filter_upwards [hbt, hpos, hup, hT, hH, Ioo_mem_nhdsGT one_pos] with t hbt' hp hu hT' hH' ht
  obtain ⟨ht0, ht1⟩ := ht
  have hv1 : h t ≤ 1 := hu.trans (Real.rpow_le_one ht0.le ht1.le (by linarith))
  have hHge : 2 * (N0 : ℝ) + 4 ≤ h t ^ (-1 / yh Δ) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hp hu hyneg.le
    rw [← Real.rpow_mul ht0.le] at h1
    linarith
  have hM : 2 * (N0 : ℝ) + 4 ≤ min (t ^ (-nu E + η)) (h t ^ (-1 / yh Δ)) := le_min hT' hHge
  have hlgt := h1_eosRadius_gt (Δ := Δ) (E := E) (α := η) (t := t) (h := h t)
  have hlle := h1_eosRadius_le (Δ := Δ) (E := E) (α := η) (t := t) hp.le
  have hN0' : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _
  have hl1 : (1 : ℝ) ≤ eosRadius Δ E η t (h t) := by linarith
  have hlN : N0 ≤ eosRadius Δ E η t (h t) := by
    have h1 : (N0 : ℝ) ≤ eosRadius Δ E η t (h t) := by linarith
    exact_mod_cast h1
  have hAl := (hN0 _ hlN).2
  have hb2 := h1_box_term_le hl1 hp hy hη.le hlle hAl
  have hb3 : (eosRadius Δ E η t (h t) : ℝ) ^ (-Δ + η) ≤
      2 ^ (Δ - η) * (min (t ^ (-nu E + η)) (h t ^ (-1 / yh Δ))) ^ (-(Δ - η)) := by
    rw [show -Δ + η = -(Δ - η) by ring]
    exact h1_rpow_neg_le_of_half (by linarith) (by linarith) hs.le
  have hb4 := h1_min_rpow_neg_le (s := Δ - η) (Real.rpow_nonneg ht0.le (-nu E + η))
    (Real.rpow_nonneg hp.le (-1 / yh Δ))
  set e := min ((nu E - η) * (Δ - η)) ((q - η) * (Δ - η) / yh Δ) with he
  have hb5 : (t ^ (-nu E + η)) ^ (-(Δ - η)) ≤ t ^ e := by
    rw [← Real.rpow_mul ht0.le]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le
      ((min_le_left _ _).trans (le_of_eq (by ring)))
  have hb6 : (h t ^ (-1 / yh Δ)) ^ (-(Δ - η)) ≤ t ^ e := by
    rw [← Real.rpow_mul hp.le]
    calc h t ^ (-1 / yh Δ * -(Δ - η)) ≤ (t ^ (q - η)) ^ (-1 / yh Δ * -(Δ - η)) :=
          Real.rpow_le_rpow hp.le hu (mul_pos_of_neg_of_neg hyneg (by linarith)).le
      _ = t ^ ((q - η) * (-1 / yh Δ * -(Δ - η))) := (Real.rpow_mul ht0.le _ _).symm
      _ ≤ t ^ e := Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le
          ((min_le_right _ _).trans (le_of_eq (by ring)))
  have hchain : 2 * (eosRadius Δ E η t (h t) : ℝ) ^ (-Δ + η) ≤
      2 * (2 ^ (Δ - η) * (t ^ e + t ^ e)) := by
    have h1 := hb3.trans
      (mul_le_mul_of_nonneg_left (hb4.trans (add_le_add hb5 hb6)) (by positivity))
    linarith
  refine (hbt' (h t) ⟨hp, hv1⟩).trans ?_
  rw [show C * 2 * 2 ^ (Δ - η) * 2 * t ^ e = C * (2 * (2 ^ (Δ - η) * (t ^ e + t ^ e))) by ring]
  exact mul_le_mul_of_nonneg_left (hb2.trans hchain) hC.le

lemma h1_mag_upper {βc Δ E : ℝ} {m : ℝ → ℝ → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ) (hbox : EosBoxUpper m A βc Δ E)
    {q : ℝ} (hq : 0 < q) {h : ℝ → ℝ} (hh : LogExp h q) :
    LogUpper (fun t => m (βc + t) (h t)) (wPlus Δ E q) := by
  obtain ⟨α₀, hα₀, hbox'⟩ := hbox
  have hν : 0 < nu E := by
    unfold nu
    exact one_div_pos.mpr (by linarith [hdims.2.2.2])
  have hΔ : 0 < Δ := by linarith [hdims.1]
  have hpos := h1_pos_of_logLower hh.1
  refine h1_logUpper_of_approx fun ε hε => ?_
  set F : ℝ → ℝ := fun η => min ((nu E - η) * (Δ - η)) ((q - η) * (Δ - η) / yh Δ) with hF
  have hFc : Continuous F := by
    refine Continuous.min ?_ ?_
    · exact (continuous_const.sub continuous_id).mul (continuous_const.sub continuous_id)
    · exact ((continuous_const.sub continuous_id).mul
        (continuous_const.sub continuous_id)).div_const _
  have hF0 : F 0 = wPlus Δ E q := by simp [hF, wPlus]
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), wPlus Δ E q - ε < F η := by
    have h1 := (hFc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rw [hF0] at h1
    exact h1.eventually (lt_mem_nhds (by linarith))
  have hc0 : 0 < min (min α₀ (nu E)) (min Δ q) := lt_min (lt_min hα₀ hν) (lt_min hΔ hq)
  obtain ⟨η, hηF, hη0, hηc⟩ := (hev.and (Ioo_mem_nhdsGT hc0)).exists
  simp only [lt_min_iff] at hηc
  obtain ⟨⟨hηα, hην⟩, hηΔ, hηq⟩ := hηc
  obtain ⟨C, hC, hbt⟩ := hbox' η ⟨hη0, hηα⟩
  refine ⟨F η, hηF.le, h1_logUpper_of_bigO (K := C * 2 * 2 ^ (Δ - η) * 2) ?_⟩
  exact h1_mag_upper_core hdims hA hη0 hην hηΔ hηq hC hbt hpos (hh.2 η hη0)

/-! ### The equation of state -/

lemma h1_mag_logExp {βc Δ E : ℝ} {mPlus : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hlow : LogLower (fun t => mPlus (βc + t)) (betaMag Δ E))
    (hfield : FieldMagnetizationBasic m mPlus βc) (hbox : EosBoxUpper m A βc Δ E)
    (hiso : CriticalIsotherm m βc Δ) {q : ℝ} (hq : 0 < q) {h : ℝ → ℝ} (hh : LogExp h q) :
    LogExp (fun t => m (βc + t) (h t)) (wPlus Δ E q) :=
  ⟨h1_mag_lower hdims hlow hfield hiso hq hh, h1_mag_upper hdims hA hbox hq hh⟩

/-- The ordered equation of state and the magnetic excess pressure, with the lower bound
`m_+(β_c + t) ≥ t ^ (ν Δ + o(1))` as a hypothesis: for `q > 0` and `h = t ^ (q + o(1))`,
`m(β_c + t, h) = t ^ (w_+(q) + o(1))` and
`P(β_c + t, h) - P(β_c + t, 0) = t ^ (q + w_+(q) + o(1))`. -/
theorem thm_1_1_ii_of {βc Δ E : ℝ} {mPlus : ℝ → ℝ} {m P : ℝ → ℝ → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hbasic : PlusMagnetizationBasic mPlus βc)
    (hlow : LogLower (fun t => mPlus (βc + t)) (betaMag Δ E))
    (hfield : FieldMagnetizationBasic m mPlus βc) (hbox : EosBoxUpper m A βc Δ E)
    (hiso : CriticalIsotherm m βc Δ) (hP : PressureIntegral P m βc)
    {q : ℝ} (hq : 0 < q) {h : ℝ → ℝ} (hh : LogExp h q) :
    LogExp (fun t => m (βc + t) (h t)) (wPlus Δ E q) ∧
      LogExp (fun t => P (βc + t) (h t) - P (βc + t) 0) (q + wPlus Δ E q) := by
  have hm := h1_mag_logExp hdims hA hlow hfield hbox hiso hq hh
  have hh2 : LogExp (fun t => h t / 2) q := by
    have heq : (fun t => h t / 2) = fun t => 1 / 2 * h t := by
      funext t
      ring
    rw [heq]
    exact h1_logExp_const_mul (by norm_num) hh
  have hm2 := h1_mag_logExp hdims hA hlow hfield hbox hiso hq hh2
  have hup := h1_logExp_mul hh hm
  have hlo := h1_logExp_const_mul (c := 1 / 2) (by norm_num) (h1_logExp_mul hh hm2)
  have hpos := h1_pos_of_logLower hh.1
  refine ⟨hm, ⟨h1_logLower_mono hlo.1 ?_, h1_logUpper_mono hup.2 ?_⟩⟩
  · filter_upwards [hpos, self_mem_nhdsWithin] with t h1 ht
    have h2 := (sec_6_2_pressure_proof hbasic hfield hP
      (lt_add_of_pos_right βc (Set.mem_Ioi.mp ht)) h1).1
    calc 1 / 2 * (h t * m (βc + t) (h t / 2)) = 1 / 2 * h t * m (βc + t) (h t / 2) := by ring
      _ ≤ _ := h2
  · filter_upwards [hpos, self_mem_nhdsWithin] with t h1 ht
    exact (sec_6_2_pressure_proof hbasic hfield hP
      (lt_add_of_pos_right βc (Set.mem_Ioi.mp ht)) h1).2

end IsingOrderedPhase
