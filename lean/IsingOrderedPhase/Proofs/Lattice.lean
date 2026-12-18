-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingOrderedPhase.Defs.Basic
public import IsingOrderedPhase.Defs.Hypotheses
public import IsingOrderedPhase.Defs.Lattice
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Lattice.Nat

/-!
# The lattice part: monotone axial correlations and the first excess scale

This file proves three statements about the lattice inputs.

* A positive sequence `f k = G_β(k e₁)` that is bounded by one and log-convex
  (`f(k)^2 ≤ f(k-1) f(k+1)` for `k ≥ 1`) is nonincreasing (Lemma 2.1(b), axial clause).
* Corollary 2.3: `m_+(β_c + t)^2 ≤ C A_N` with `N` the first excess scale of Definition 2.2.
  The first excess scale is attained, since `G_β ≥ m_+^2 > 0` while `G_c ≤ C A` and `A_n → 0`.
  If `N = 1` we use `G_β ≤ 1`; if `N ≥ 2` we use the excess bound at the site `(N - 1) e₁`
  and the ratio bound for `A`.
* The seven lattice hypotheses can hold together: an explicit model with
  `m_+(β_c + t) = min {1, t^{ν Δ}}`, `A_n = n^{-2Δ}` and
  `G_β(z) = max {A_{|z|}, m_+(β)^2}` for `z ≠ 0` satisfies all of them.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingOrderedPhase

/-! ### Lemma 2.1(b), axial clause -/

/-- Once one ratio `f (n+1) / f n` is at least `r`, all later ratios are: log-convexity propagates
the bound `r * f (n + j) ≤ f (n + j + 1)`. -/
theorem h4_ratio_propagates {f : ℕ → ℝ} (hpos : ∀ k, 0 < f k)
    (hlc : ∀ k : ℕ, 1 ≤ k → f k ^ 2 ≤ f (k - 1) * f (k + 1)) {n : ℕ} {r : ℝ}
    (hr : r * f n ≤ f (n + 1)) : ∀ j : ℕ, r * f (n + j) ≤ f (n + j + 1) := by
  intro j
  induction j with
  | zero => simpa using hr
  | succ j ih =>
    have hk := hlc (n + j + 1) (by omega)
    have hsub : n + j + 1 - 1 = n + j := by omega
    rw [hsub] at hk
    have h1 : 0 < f (n + j) := hpos _
    have h2 : 0 < f (n + j + 1) := hpos _
    have h3 : f (n + j) * (r * f (n + j + 1)) ≤ f (n + j) * f (n + j + 1 + 1) := by
      nlinarith
    have h4 := le_of_mul_le_mul_left h3 h1
    simpa [add_assoc] using h4

/-- The geometric growth `r ^ j * f n ≤ f (n + j)` that follows from a ratio bound `r ≥ 0`. -/
theorem h4_geometric_growth {f : ℕ → ℝ} {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hstep : ∀ j : ℕ, r * f (n + j) ≤ f (n + j + 1)) : ∀ j : ℕ, r ^ j * f n ≤ f (n + j) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    calc r ^ (j + 1) * f n = r * (r ^ j * f n) := by ring
      _ ≤ r * f (n + j) := mul_le_mul_of_nonneg_left ih hr0
      _ ≤ f (n + j + 1) := hstep j
      _ = f (n + (j + 1)) := by rw [add_assoc]

/-- A positive, log-convex sequence bounded by one is nonincreasing. -/
theorem h4_antitone_of_logConvex {f : ℕ → ℝ} (hpos : ∀ k, 0 < f k) (hone : ∀ k, f k ≤ 1)
    (hlc : ∀ k : ℕ, 1 ≤ k → f k ^ 2 ≤ f (k - 1) * f (k + 1)) : Antitone f := by
  refine antitone_nat_of_succ_le fun n => ?_
  by_contra hlt
  push Not at hlt
  set r := f (n + 1) / f n with hr_def
  have hfn := hpos n
  have hr1 : 1 < r := by rw [hr_def, one_lt_div hfn]; exact hlt
  have hr : r * f n ≤ f (n + 1) := by rw [hr_def, div_mul_cancel₀ _ hfn.ne']
  have hgrow := h4_geometric_growth (by linarith) (h4_ratio_propagates hpos hlc hr)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / f n) hr1
  have hbig : 1 < r ^ j * f n := by rwa [div_lt_iff₀ hfn] at hj
  linarith [hgrow j, hone (n + j)]

/-- Lemma 2.1(b) of the paper, axial clause: `k ↦ G_β(k e₁)` is nonincreasing. -/
theorem lemma_2_1_b_axial_proof {G : ℝ → (Fin 3 → ℤ) → ℝ} {β : ℝ}
    (hpos : ∀ k : ℕ, 0 < G β (axisPoint k)) (hone : PairAtMostOne G)
    (hlc : AxialLogConvex G β) :
    Antitone fun k : ℕ => G β (axisPoint k) :=
  h4_antitone_of_logConvex hpos (fun k => hone β (axisPoint k)) hlc

/-! ### Corollary 2.3 -/

/-- The site `n e₁` has maximum norm `n`. -/
theorem h4_supNorm_axisPoint (n : ℕ) : supNorm (axisPoint n) = n := by
  unfold supNorm axisPoint
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    split_ifs <;> simp
  · have h := Finset.le_sup (f := fun i : Fin 3 => (if i = 0 then (n : ℤ) else 0).natAbs)
      (Finset.mem_univ 0)
    simpa using h

/-- The site `n e₁` is not the origin when `n ≥ 1`. -/
theorem h4_axisPoint_ne_zero {n : ℕ} (hn : 1 ≤ n) : axisPoint n ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [axisPoint] at h0
  omega

/-- The origin has maximum norm `0`. -/
theorem h4_supNorm_zero : supNorm (0 : Fin 3 → ℤ) = 0 := by
  simp [supNorm]

/-- `A_n → 0`: from `A_n = n ^ (-2Δ + o(1))` with `Δ > 0`, eventually `A_n < η`. -/
theorem h4_eventually_A_lt {A : ℕ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (hA : CriticalAverageDecay A Δ)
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

/-- If `1 ≤ r ≤ 2` then `r ^ p ≤ max 1 (2 ^ p)`, whatever the sign of `p`. -/
theorem h4_rpow_le_max {r p : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 2) : r ^ p ≤ max 1 ((2 : ℝ) ^ p) := by
  rcases le_total 0 p with hp | hp
  · exact le_max_of_le_right (Real.rpow_le_rpow (by linarith) h2 hp)
  · exact le_max_of_le_left (Real.rpow_le_one_of_one_le_of_nonpos h1 hp)

/-- The defining set of the first excess scale is nonempty above `β_c`. -/
theorem h4_excess_set_nonempty {βc Δ : ℝ} {mPlus : ℝ → ℝ} {G : ℝ → (Fin 3 → ℤ) → ℝ}
    {A : ℕ → ℝ} (hΔ : 0 < Δ) (hA : CriticalAverageDecay A Δ)
    (hbasic : PlusMagnetizationBasic mPlus βc) (hpa : PlusSquareBelowPair mPlus G βc)
    {C₁ : ℝ} (hC₁ : 0 < C₁) (hGc : ∀ z, z ≠ 0 → G βc z ≤ C₁ * A (supNorm z))
    {δ : ℝ} (hδ : 0 < δ) {β : ℝ} (hβ : βc < β) :
    {n : ℕ | 1 ≤ n ∧ ∃ z, supNorm z = n ∧ δ * A n ≤ G β z - G βc z}.Nonempty := by
  have hm : 0 < mPlus β := hbasic.2 β hβ
  have hη : 0 < mPlus β ^ 2 / (C₁ + δ) := by positivity
  obtain ⟨n, hn⟩ := ((h4_eventually_A_lt hΔ hA hη).and (eventually_ge_atTop 1)).exists
  refine ⟨n, hn.2, axisPoint n, h4_supNorm_axisPoint n, ?_⟩
  have h1 := hpa β hβ (axisPoint n)
  have h2 := hGc (axisPoint n) (h4_axisPoint_ne_zero hn.2)
  rw [h4_supNorm_axisPoint] at h2
  have h3 : A n * (C₁ + δ) < mPlus β ^ 2 := (lt_div_iff₀ (by positivity)).1 hn.1
  nlinarith

/-- Corollary 2.3 at a fixed `β > β_c` and tolerance `δ > 0`, with an explicit constant. -/
theorem h4_mPlus_sq_le {βc Δ : ℝ} {mPlus : ℝ → ℝ} {G : ℝ → (Fin 3 → ℤ) → ℝ} {A : ℕ → ℝ}
    (hΔ : 0 < Δ) (hA : CriticalAverageDecay A Δ)
    (hbasic : PlusMagnetizationBasic mPlus βc) (hpa : PlusSquareBelowPair mPlus G βc)
    (hone : PairAtMostOne G) (hApos : ∀ n : ℕ, 1 ≤ n → 0 < A n)
    {C₂ p : ℝ} (hC₂ : 0 < C₂)
    (hratio : ∀ u v : ℕ, 1 ≤ u → u ≤ v → A u ≤ C₂ * ((v : ℝ) / u) ^ p * A v)
    {C₁ : ℝ} (hC₁ : 0 < C₁) (hGc : ∀ z, z ≠ 0 → G βc z ≤ C₁ * A (supNorm z))
    {δ : ℝ} (hδ : 0 < δ) {β : ℝ} (hβ : βc < β) :
    mPlus β ^ 2 ≤
      max (1 / A 1) ((C₁ + δ) * C₂ * max 1 ((2 : ℝ) ^ p)) * A (firstExcessScale G A βc β δ) := by
  set S := {n : ℕ | 1 ≤ n ∧ ∃ z, supNorm z = n ∧ δ * A n ≤ G β z - G βc z} with hS
  have hne : S.Nonempty := h4_excess_set_nonempty hΔ hA hbasic hpa hC₁ hGc hδ hβ
  have hN : firstExcessScale G A βc β δ = sInf S := rfl
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  have hleast : ∀ k, k < sInf S → k ∉ S := fun k hk => Nat.notMem_of_lt_sInf hk
  rw [hN]
  generalize sInf S = N at hmem hleast
  obtain ⟨hN1, -⟩ := hmem
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rcases Nat.eq_zero_or_pos M with hM | hM
  · -- `N = 1`: `m_+^2 ≤ G_β(0) ≤ 1 = (1 / A_1) A_1`.
    subst hM
    have hA1 : 0 < A 1 := hApos 1 le_rfl
    have h1 : mPlus β ^ 2 ≤ 1 := (hpa β hβ 0).trans (hone β 0)
    calc mPlus β ^ 2 ≤ 1 := h1
      _ = 1 / A 1 * A 1 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hA1.le
  · -- `N = M + 1 ≥ 2`: the excess at `M e₁` is below `δ A_M`.
    have hM1 : 1 ≤ M := hM
    have hnot := hleast M (by omega)
    have hz : ¬ δ * A M ≤ G β (axisPoint M) - G βc (axisPoint M) := fun h =>
      hnot ⟨hM1, axisPoint M, h4_supNorm_axisPoint M, h⟩
    push Not at hz
    have hGcM := hGc (axisPoint M) (h4_axisPoint_ne_zero hM1)
    rw [h4_supNorm_axisPoint] at hGcM
    have hpaM := hpa β hβ (axisPoint M)
    have hstep1 : mPlus β ^ 2 ≤ (C₁ + δ) * A M := by nlinarith
    have hrat := hratio M (M + 1) hM1 (by omega)
    have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have hr1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ (by linarith)]; push_cast; linarith
    have hr2 : ((M + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; push_cast; linarith
    have hpow := h4_rpow_le_max (p := p) hr1 hr2
    have hAM1 : 0 < A (M + 1) := hApos (M + 1) (by omega)
    calc mPlus β ^ 2 ≤ (C₁ + δ) * A M := hstep1
      _ ≤ (C₁ + δ) * (C₂ * (((M + 1 : ℕ) : ℝ) / (M : ℝ)) ^ p * A (M + 1)) := by
          gcongr
      _ ≤ (C₁ + δ) * (C₂ * max 1 ((2 : ℝ) ^ p) * A (M + 1)) := by
          gcongr
      _ = (C₁ + δ) * C₂ * max 1 ((2 : ℝ) ^ p) * A (M + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hAM1.le

/-- Corollary 2.3 of the paper: `m_+(β_c + t)^2 ≤ C A_{N(β_c + t, δ)}` (here for every `t > 0`,
with tolerance bound `δ₀ = 1`). -/
theorem cor_2_3_proof {βc Δ E : ℝ} {mPlus : ℝ → ℝ} {G : ℝ → (Fin 3 → ℤ) → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hbasic : PlusMagnetizationBasic mPlus βc) (hpa : PlusSquareBelowPair mPlus G βc)
    (hone : PairAtMostOne G) (hcrit : CriticalPairBounds G A βc) :
    FirstExcessUpper mPlus A (firstExcessScale G A βc) βc := by
  obtain ⟨hApos, ⟨C₂, hC₂, p, hratio⟩, ⟨C₁, hC₁, hGc⟩⟩ := hcrit
  have hΔ : 0 < Δ := by linarith [hdims.1]
  refine ⟨1, one_pos, fun δ hδ => ⟨max (1 / A 1) ((C₁ + δ) * C₂ * max 1 ((2 : ℝ) ^ p)), ?_, ?_⟩⟩
  · have hA1 := hApos 1 le_rfl
    exact lt_max_of_lt_left (by positivity)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    exact h4_mPlus_sq_le hΔ hA hbasic hpa hone hApos hC₂ hratio hC₁ hGc hδ.1 (by linarith)

/-! ### Consistency of the lattice hypotheses: an explicit model -/

/-- The model magnetization: `min {1, (β - β_c)^b}` for `β > β_c`, and `0` otherwise. -/
noncomputable def h4_modelM (βc b β : ℝ) : ℝ :=
  if βc < β then min 1 ((β - βc) ^ b) else 0

/-- The model critical average `A_n = n ^ (-2Δ)` (so `A_0 = 0`; only `n ≥ 1` matters). -/
noncomputable def h4_modelA (Δ : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-(2 * Δ))

/-- The model pair correlation: `1` at the origin, and `max {A_{|z|}, m(β)^2}` elsewhere. -/
noncomputable def h4_modelG (βc b Δ β : ℝ) (z : Fin 3 → ℤ) : ℝ :=
  if z = 0 then 1 else max (h4_modelA Δ (supNorm z)) (h4_modelM βc b β ^ 2)

theorem h4_modelM_nonneg (βc b β : ℝ) : 0 ≤ h4_modelM βc b β := by
  unfold h4_modelM
  split_ifs with h
  · exact le_min zero_le_one (Real.rpow_nonneg (by linarith) _)
  · exact le_rfl

theorem h4_modelM_le_one (βc b β : ℝ) : h4_modelM βc b β ≤ 1 := by
  unfold h4_modelM
  split_ifs
  · exact min_le_left _ _
  · exact zero_le_one

theorem h4_modelM_pos {βc b β : ℝ} (hβ : βc < β) : 0 < h4_modelM βc b β := by
  unfold h4_modelM
  rw [ite_eq_left hβ]
  exact lt_min one_pos (Real.rpow_pos_of_pos (by linarith) _)

theorem h4_modelM_le_rpow {βc b β : ℝ} (hβ : βc < β) : h4_modelM βc b β ≤ (β - βc) ^ b := by
  unfold h4_modelM
  rw [ite_eq_left hβ]
  exact min_le_right _ _

theorem h4_modelM_eq {βc b β : ℝ} (hβ : βc < β) (hle : β - βc ≤ 1) (hb : 0 ≤ b) :
    h4_modelM βc b β = (β - βc) ^ b := by
  unfold h4_modelM
  rw [ite_eq_left hβ]
  exact min_eq_right (Real.rpow_le_one (by linarith) hle hb)

theorem h4_modelM_self (βc b : ℝ) : h4_modelM βc b βc = 0 := by
  simp [h4_modelM]

theorem h4_modelA_nonneg (Δ : ℝ) (n : ℕ) : 0 ≤ h4_modelA Δ n :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

theorem h4_modelA_pos {Δ : ℝ} {n : ℕ} (hn : 1 ≤ n) : 0 < h4_modelA Δ n :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _

theorem h4_modelA_le_one {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) : h4_modelA Δ n ≤ 1 := by
  unfold h4_modelA
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using Real.zero_rpow_le_one (-(2 * Δ))
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)

/-- The model average has exact power decay `A_n = n ^ (-2Δ)`. -/
theorem h4_modelA_decay (Δ : ℝ) : CriticalAverageDecay (h4_modelA Δ) Δ := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨Real.rpow_le_rpow_of_exponent_le h1 (by linarith),
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)⟩

/-- The exact ratio `A_u = (v/u)^{2Δ} A_v` of the model average. -/
theorem h4_modelA_ratio {Δ : ℝ} {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) :
    h4_modelA Δ u = ((v : ℝ) / u) ^ (2 * Δ) * h4_modelA Δ v := by
  unfold h4_modelA
  have hu' : (0 : ℝ) < u := Nat.cast_pos.mpr (by omega)
  have hv' : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  rw [Real.div_rpow hv'.le hu'.le, Real.rpow_neg hu'.le, Real.rpow_neg hv'.le]
  have h1 : 0 < (u : ℝ) ^ (2 * Δ) := Real.rpow_pos_of_pos hu' _
  have h2 : 0 < (v : ℝ) ^ (2 * Δ) := Real.rpow_pos_of_pos hv' _
  field_simp

theorem h4_modelM_basic {βc b : ℝ} (hb : 0 < b) : PlusMagnetizationBasic (h4_modelM βc b) βc := by
  refine ⟨fun x hx y hy hxy => ?_, fun β hβ => h4_modelM_pos hβ⟩
  have hx' : βc < x := hx
  have hy' : βc < y := hy
  unfold h4_modelM
  rw [ite_eq_left hx', ite_eq_left hy']
  exact min_le_min_left _ (Real.rpow_le_rpow (by linarith) (by linarith) hb.le)

theorem h4_modelG_squareBelow {βc b Δ : ℝ} :
    PlusSquareBelowPair (h4_modelM βc b) (h4_modelG βc b Δ) βc := by
  intro β _ z
  unfold h4_modelG
  split_ifs
  · exact pow_le_one₀ (h4_modelM_nonneg _ _ _) (h4_modelM_le_one _ _ _)
  · exact le_max_right _ _

theorem h4_modelG_le_one {βc b Δ : ℝ} (hΔ : 0 ≤ Δ) : PairAtMostOne (h4_modelG βc b Δ) := by
  intro β z
  unfold h4_modelG
  split_ifs
  · exact le_rfl
  · exact max_le (h4_modelA_le_one hΔ _)
      (pow_le_one₀ (h4_modelM_nonneg _ _ _) (h4_modelM_le_one _ _ _))

/-- At `β_c` the model pair correlation is `A_{|z|}` off the origin. -/
theorem h4_modelG_crit {βc b Δ : ℝ} {z : Fin 3 → ℤ} (hz : z ≠ 0) :
    h4_modelG βc b Δ βc z = h4_modelA Δ (supNorm z) := by
  unfold h4_modelG
  rw [ite_eq_right hz, h4_modelM_self, zero_pow two_ne_zero]
  exact max_eq_left (h4_modelA_nonneg _ _)

theorem h4_model_crit_le {βc b Δ : ℝ} {z : Fin 3 → ℤ} (hz : z ≠ 0) :
    h4_modelG βc b Δ βc z ≤ 1 * h4_modelA Δ (supNorm z) := by
  rw [h4_modelG_crit hz, one_mul]

theorem h4_model_pairBounds {βc b Δ : ℝ} :
    CriticalPairBounds (h4_modelG βc b Δ) (h4_modelA Δ) βc :=
  ⟨fun _ hn => h4_modelA_pos hn,
    ⟨1, one_pos, 2 * Δ, fun _ _ hu huv => by rw [one_mul]; exact (h4_modelA_ratio hu huv).le⟩,
    ⟨1, one_pos, fun _ hz => h4_model_crit_le hz⟩⟩

/-- If `x^{-2Δ} ≤ (t^{νΔ})^2` with `x, t, Δ > 0`, then `x t^ν ≥ 1`. -/
theorem h4_one_le_mul {x t ν Δ : ℝ} (hx : 0 < x) (ht : 0 < t) (hΔ : 0 < Δ)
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
theorem h4_one_le_scale {x t E ε : ℝ} (hx : 1 ≤ x) (ht : 0 < t) (hE : E < 3) (hε : 0 < ε)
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
theorem h4_model_member_bound {βc Δ E ε δ t : ℝ} (hΔ : 0 < Δ) (hE : E < 3) (hε : 0 < ε)
    (hδ : 0 < δ) (ht : 0 < t) {N : ℕ} (hN1 : 1 ≤ N) {z : Fin 3 → ℤ} (hzN : supNorm z = N)
    (hexc : δ * h4_modelA Δ N ≤
      h4_modelG βc (nu E * Δ) Δ (βc + t) z - h4_modelG βc (nu E * Δ) Δ βc z) :
    1 ≤ t * (N : ℝ) ^ (3 - E + ε) := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [h4_supNorm_zero] at hzN
    omega
  rw [h4_modelG_crit hz0] at hexc
  unfold h4_modelG at hexc
  rw [ite_eq_right hz0, hzN] at hexc
  have hAN : 0 < h4_modelA Δ N := h4_modelA_pos hN1
  have hle : h4_modelA Δ N ≤ h4_modelM βc (nu E * Δ) (βc + t) ^ 2 := by
    rcases le_total (h4_modelA Δ N) (h4_modelM βc (nu E * Δ) (βc + t) ^ 2) with h | h
    · exact h
    · rw [max_eq_left h] at hexc
      nlinarith [mul_pos hδ hAN]
  have hm := h4_modelM_le_rpow (b := nu E * Δ) (show βc < βc + t by linarith)
  rw [show βc + t - βc = t by ring] at hm
  have hsq := pow_le_pow_left₀ (h4_modelM_nonneg βc (nu E * Δ) (βc + t)) hm 2
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have key := h4_one_le_mul (x := (N : ℝ)) (by linarith) ht hΔ (hle.trans hsq)
  exact h4_one_le_scale hN ht hE hε key

/-- The model satisfies Proposition 2.10's lower bound on the first excess scale (with
`δ₁ = 1` and `c = 1`, for every `t > 0`). -/
theorem h4_model_excessScale {βc Δ E : ℝ} (hΔ : 0 < Δ) (hb : 0 < nu E * Δ) (hE : E < 3) :
    FirstExcessScale (firstExcessScale (h4_modelG βc (nu E * Δ) Δ) (h4_modelA Δ) βc) βc E := by
  intro ε hε
  refine ⟨1, one_pos, fun δ hδ => ⟨1, one_pos, ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) < t := ht
  have hne := h4_excess_set_nonempty (G := h4_modelG βc (nu E * Δ) Δ) hΔ (h4_modelA_decay Δ)
    (h4_modelM_basic hb) h4_modelG_squareBelow one_pos (fun _ hz => h4_model_crit_le hz) hδ.1
    (show βc < βc + t by linarith)
  obtain ⟨hN1, z, hzN, hexc⟩ := Nat.sInf_mem hne
  exact h4_model_member_bound hΔ hE hε hδ.1 ht0 hN1 hzN hexc

/-- The model satisfies inequality (6.1) vacuously: for `0 < t < 1` its magnetization is
`t^{νΔ} > t^{νΔ + ε}`, so the premise of (6.1) fails. -/
theorem h4_model_diffIneq {βc Δ E : ℝ} (hb : 0 < nu E * Δ) :
    OrderedDiffIneq (h4_modelM βc (nu E * Δ)) βc Δ E := by
  intro ε hε
  refine ⟨1, one_pos, fun η _ => ⟨1, one_pos, fun α _ κ _ => ?_⟩⟩
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht hm
  exfalso
  obtain ⟨ht0, ht1⟩ := ht
  have heq : h4_modelM βc (nu E * Δ) (βc + t) = t ^ (nu E * Δ) := by
    rw [h4_modelM_eq (by linarith) (by linarith) hb.le, show βc + t - βc = t by ring]
  rw [heq] at hm
  have hlt : t ^ (betaMag Δ E + ε) < t ^ (nu E * Δ) :=
    Real.rpow_lt_rpow_of_exponent_gt ht0 ht1 (by unfold betaMag; linarith)
  linarith

/-- The seven lattice hypotheses are consistent: for every admissible `(Δ, E)` and every `β_c`,
the explicit model above satisfies all of them at once. -/
theorem lattice_hypotheses_consistent_proof {Δ E : ℝ} (hdims : CriticalDims Δ E) (βc : ℝ) :
    ∃ (mPlus : ℝ → ℝ) (G : ℝ → (Fin 3 → ℤ) → ℝ) (A : ℕ → ℝ),
      CriticalAverageDecay A Δ ∧ PlusMagnetizationBasic mPlus βc ∧
      PlusSquareBelowPair mPlus G βc ∧ PairAtMostOne G ∧ CriticalPairBounds G A βc ∧
      FirstExcessScale (firstExcessScale G A βc) βc E ∧ OrderedDiffIneq mPlus βc Δ E := by
  obtain ⟨hΔ1, -, hE1, hE2⟩ := hdims
  have hΔ : 0 < Δ := by linarith
  have hE : E < 3 := by linarith
  have hν : 0 < nu E := by unfold nu; exact one_div_pos.mpr (by linarith)
  have hb : 0 < nu E * Δ := mul_pos hν hΔ
  exact ⟨h4_modelM βc (nu E * Δ), h4_modelG βc (nu E * Δ) Δ, h4_modelA Δ,
    h4_modelA_decay Δ, h4_modelM_basic hb, h4_modelG_squareBelow, h4_modelG_le_one hΔ.le,
    h4_model_pairBounds, h4_model_excessScale hΔ hb hE, h4_model_diffIneq hb⟩

end IsingOrderedPhase
