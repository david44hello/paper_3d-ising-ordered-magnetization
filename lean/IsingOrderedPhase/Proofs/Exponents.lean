-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingOrderedPhase.Defs.Basic
public import IsingOrderedPhase.Defs.Hypotheses
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Identities between the critical exponents

This file proves the algebraic facts about the exponents `ν`, `y_h`, `δ`, `γ`, `β_mag` and `w_+`
under the dimension bounds `1/2 < Δ < 3/4` and `2Δ < E < 2.71`:

* the crossover of `w_+(q) = min {ν Δ, q Δ / y_h}` at `q = ν y_h`;
* the Widom identity `β_mag (δ - 1) = γ` and magnetic hyperscaling `2 β_mag + γ = 3ν`;
* the strict inequality `Δ / (3 - 2Δ) < ν Δ`.

It also proves that a logarithmic exponent of a function as `t ↓ 0` is unique, and deduces the
two identities for the exponents of the four functions themselves (the spontaneous
magnetization, the critical isotherm, the susceptibility and the correlation length), once those
functions are known to have the exponents `β_mag`, `1/δ`, `-γ` and `-ν`.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingOrderedPhase

/-- The consequences of the dimension bounds used below: `Δ > 0`, `3 - E > 0`,
`3 - E < 3 - 2Δ` and `y_h > 0`. -/
lemma h2_dims_facts {Δ E : ℝ} (hdims : CriticalDims Δ E) :
    0 < Δ ∧ 0 < 3 - E ∧ 3 - E < 3 - 2 * Δ ∧ 0 < yh Δ := by
  obtain ⟨h1, h2, h3, h4⟩ := hdims
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  unfold yh
  linarith

/-- Theorem 1.1(ii), the crossover of `w_+(q)` at `q = ν y_h`. -/
theorem thm_1_1_ii_crossover_proof {Δ E : ℝ} (hdims : CriticalDims Δ E) {q : ℝ} (_hq : 0 < q) :
    (q ≤ nu E * yh Δ → wPlus Δ E q = q * Δ / yh Δ) ∧
      (nu E * yh Δ ≤ q → wPlus Δ E q = nu E * Δ) := by
  -- The sign of `q` is not needed: the crossover holds for every real `q`.
  obtain ⟨hΔ, -, -, hy⟩ := h2_dims_facts hdims
  constructor
  · intro hle
    unfold wPlus
    apply min_eq_right
    rw [div_le_iff₀ hy]
    have := mul_le_mul_of_nonneg_right hle hΔ.le
    linarith
  · intro hle
    unfold wPlus
    apply min_eq_left
    rw [le_div_iff₀ hy]
    have := mul_le_mul_of_nonneg_right hle hΔ.le
    linarith

/-- Theorem 1.1(iii): `β_mag (δ - 1) = γ` and `2 β_mag + γ = 3ν`. -/
theorem thm_1_1_iii_proof {Δ E : ℝ} (hdims : CriticalDims Δ E) :
    betaMag Δ E * (deltaIso Δ - 1) = gammaExp Δ E ∧ 2 * betaMag Δ E + gammaExp Δ E = 3 * nu E := by
  obtain ⟨hΔ, hE, -, -⟩ := h2_dims_facts hdims
  have hΔ0 : Δ ≠ 0 := hΔ.ne'
  have hE0 : 3 - E ≠ 0 := hE.ne'
  unfold betaMag deltaIso gammaExp nu yh
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- Remark 2.12: `Δ / (3 - 2Δ) < ν Δ`. -/
theorem rem_2_12_proof {Δ E : ℝ} (hdims : CriticalDims Δ E) :
    Δ / (3 - 2 * Δ) < betaMag Δ E := by
  obtain ⟨hΔ, hE, hlt, -⟩ := h2_dims_facts hdims
  have hbeta : betaMag Δ E = Δ / (3 - E) := by
    unfold betaMag nu
    ring
  rw [hbeta]
  exact div_lt_div_of_pos_left hΔ hE hlt

/-- If `f` has logarithmic exponents `a` (from below) and `b` (from above) as `t ↓ 0`,
then `b ≤ a`. -/
lemma h2_logUpper_le_logLower {f : ℝ → ℝ} {a b : ℝ} (ha : LogLower f a) (hb : LogUpper f b) :
    b ≤ a := by
  refine le_of_not_gt fun hlt => ?_
  have hε : 0 < (b - a) / 4 := by linarith
  have hunit : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, hlow, hup, ht⟩ := ((ha _ hε).and ((hb _ hε).and hunit)).exists
  have hpow : t ^ (a + (b - a) / 4) ≤ t ^ (b - (b - a) / 4) := hlow.trans hup
  rw [Real.rpow_le_rpow_left_iff_of_base_lt_one ht.1 ht.2] at hpow
  linarith

/-- A logarithmic exponent as `t ↓ 0` is unique. -/
lemma h2_logExp_unique {f : ℝ → ℝ} {a b : ℝ} (ha : LogExp f a) (hb : LogExp f b) : a = b :=
  le_antisymm (h2_logUpper_le_logLower hb.1 ha.2) (h2_logUpper_le_logLower ha.1 hb.2)

/-- Theorem 1.1(iii) for the exponents of the four functions: if the spontaneous magnetization
has exponent `β_mag`, then any exponents `b`, `1/d`, `-g`, `-n` of the spontaneous
magnetization, the critical isotherm, the susceptibility and the correlation length satisfy
`b (d - 1) = g` and `2b + g = 3n`. -/
theorem thm_1_1_iii_exponents_of {βc Δ E : ℝ} {mPlus χ ξ : ℝ → ℝ} {m : ℝ → ℝ → ℝ}
    (hdims : CriticalDims Δ E)
    (hmag : LogExp (fun t => mPlus (βc + t)) (betaMag Δ E))
    (hiso : CriticalIsotherm m βc Δ) (hdis : DisorderedExponents χ ξ βc Δ E)
    {b d g n : ℝ} (hb : LogExp (fun t => mPlus (βc + t)) b) (hd : LogExp (m βc) (1 / d))
    (hg : LogExp (fun t => χ (βc - t)) (-g)) (hn : LogExp (fun t => ξ (βc - t)) (-n)) :
    b * (d - 1) = g ∧ 2 * b + g = 3 * n := by
  obtain ⟨hχ, hξ⟩ := hdis
  have hb' : b = betaMag Δ E := h2_logExp_unique hb hmag
  have hd' : 1 / d = 1 / deltaIso Δ := h2_logExp_unique hd hiso
  rw [one_div, one_div, inv_inj] at hd'
  have hg' : g = gammaExp Δ E := neg_inj.1 (h2_logExp_unique hg hχ)
  have hn' : n = nu E := neg_inj.1 (h2_logExp_unique hn hξ)
  rw [hb', hd', hg', hn']
  exact thm_1_1_iii_proof hdims

end IsingOrderedPhase
