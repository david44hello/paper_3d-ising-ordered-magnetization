-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingOrderedPhase.Defs.Excess
public import IsingOrderedPhase.Proofs.ArmWitness
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first excess bound by interpolation

Use the bond response bound with half the available exponent error. The
rest gives a summable majorant for the normalized shell contributions.
This covers both signs of the exponent of a shell, including zero.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingOrderedPhase

theorem p1_shell_bound {E ε : ℝ} (hE : E < 3) (hε : 0 < ε) :
    ∃ B > 0, ∀ n : ℕ, 1 ≤ n →
      (∑ u ∈ Finset.Icc 1 n, (u : ℝ) ^ 2 * (u : ℝ) ^ (-E + ε / 2)) +
        (n : ℝ) ^ 3 * (n : ℝ) ^ (-E + ε / 2) ≤ B * (n : ℝ) ^ (3 - E + ε) := by
  let w := fun u : ℕ => (u : ℝ) ^ (-1 - ε / 2)
  have hw : Summable w := Real.summable_nat_rpow.mpr (by linarith)
  have hw₀ : ∀ u, 0 ≤ w u := fun u => Real.rpow_nonneg (Nat.cast_nonneg u) _
  refine ⟨(∑' u, w u) + 1, add_pos_of_nonneg_of_pos (tsum_nonneg hw₀) one_pos, ?_⟩
  intro n hn
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := one_pos.trans_le hnr
  rw [add_mul, one_mul]
  apply add_le_add
  · apply le_trans _ (mul_le_mul_of_nonneg_right
      (hw.sum_le_tsum (Finset.Icc 1 n) (fun u _ => hw₀ u)) (Real.rpow_pos_of_pos hn₀ _).le)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun u hu => ?_
    have hu₀ : 0 < (u : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hu).1
    have hu₁ : (u : ℝ) ≤ n := Nat.cast_le.mpr (Finset.mem_Icc.mp hu).2
    calc
      _ = w u * (u : ℝ) ^ (3 - E + ε) := by
        unfold w
        rw [← Real.rpow_natCast, ← Real.rpow_add hu₀, ← Real.rpow_add hu₀]
        congr 1
        push_cast
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hu₀.le hu₁ (by linarith)) (hw₀ u)
  · rw [← Real.rpow_natCast, ← Real.rpow_add hn₀]
    apply Real.rpow_le_rpow_of_exponent_le hnr
    push_cast
    linarith

/-- Sum the individual response bounds in each distance shell. At most
`C (K n)³` bonds use the far estimate. -/
theorem p1_bond_sum {f : ℝ → ℝ} {t a E κ C : ℝ} {K n : ℕ}
    (ha : 0 < a) (hC : 0 < C) (hK : 10 ≤ K)
    (hresp : BondResponses f t a E κ C K n) :
    DifferentiableOn ℝ f (Ioo 0 t) ∧
    ∀ s ∈ Ioo 0 t, deriv f s ≤ C ^ 2 * (K : ℝ) ^ 3 * a *
      ((∑ u ∈ Finset.Icc 1 n, (u : ℝ) ^ 2 * (u : ℝ) ^ (-E + κ)) +
        (n : ℝ) ^ 3 * (n : ℝ) ^ (-E + κ)) := by
  obtain ⟨count, far, hcount, hfar, h⟩ := hresp
  constructor
  · intro s hs
    obtain ⟨_, _, hd, _⟩ := h s hs
    exact hd.differentiableAt.differentiableWithinAt
  intro s hs
  obtain ⟨X, Y, hd, hx, hy⟩ := h s hs
  rw [hd.deriv, mul_add, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun u hu => ?_) ?_
  · have hK' : 1 ≤ (K : ℝ) ^ 3 :=
      one_le_pow₀ (show (1 : ℝ) ≤ K by exact_mod_cast (show 1 ≤ K by omega))
    calc
      ∑ i, X u i ≤ ∑ _i : Fin (count u), C * a * (u : ℝ) ^ (-E + κ) :=
        Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hx u hu i)
      _ = (count u : ℝ) * (C * a * (u : ℝ) ^ (-E + κ)) := by simp
      _ ≤ C * (u : ℝ) ^ 2 * (C * a * (u : ℝ) ^ (-E + κ)) :=
        mul_le_mul_of_nonneg_right (hcount u hu) (by positivity)
      _ ≤ C * (u : ℝ) ^ 2 * (C * a * (u : ℝ) ^ (-E + κ)) * (K : ℝ) ^ 3 :=
        le_mul_of_one_le_right (by positivity) hK'
      _ = _ := by ring
  · calc
      ∑ i, Y i ≤ ∑ _i : Fin far, C * a * (n : ℝ) ^ (-E + κ) :=
        Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hy i)
      _ = (far : ℝ) * (C * a * (n : ℝ) ^ (-E + κ)) := by simp
      _ ≤ C * ((K : ℝ) * n) ^ 3 * (C * a * (n : ℝ) ^ (-E + κ)) :=
        mul_le_mul_of_nonneg_right hfar (by positivity)
      _ = _ := by ring

/-- Choose a single exterior enlargement for all radii, after fixing the
tolerance and before restricting the temperature. -/
theorem p1_enlarge {A : ℕ → ℝ} {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (hratio : CriticalScaleRatio A) (ha : ∀ n, 1 ≤ n → 0 < A n) :
    ∃ K : ℕ, 10 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → D * A ((K - 1) * n) ≤ δ / 2 * A n := by
  obtain ⟨p, hp, R, hR, hv⟩ := hratio
  have ht : Tendsto (fun k : ℕ => D * R * (k : ℝ) ^ (-p)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using ((tendsto_rpow_neg_atTop (show 0 < p by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (D * R)
  obtain ⟨k, hk, hsmall⟩ := ((eventually_ge_atTop 9).and
    (ht.eventually (eventually_lt_nhds (half_pos hδ)))).exists
  refine ⟨k + 1, by omega, ?_⟩
  intro n hn
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hkn : n ≤ k * n := Nat.le_mul_of_pos_left n (by omega)
  have he := hv n _ hn hkn
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ hn₀.ne'] at he
  rw [Nat.add_sub_cancel]
  calc
    _ ≤ D * (R * (k : ℝ) ^ (-p) * A n) := mul_le_mul_of_nonneg_left he hD.le
    _ = D * R * (k : ℝ) ^ (-p) * A n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le (ha n hn).le

/-- Proposition 2.10, first assertion, starting from interpolation and
the bond response estimates. The excess site exists by the square bound
on magnetization and the critical decay. -/
theorem prop_2_10_i_lattice_proof {βc Δ E : ℝ} {mPlus : ℝ → ℝ} {G : ℝ → (Fin 3 → ℤ) → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hbasic : PlusMagnetizationBasic mPlus βc) (hpa : PlusSquareBelowPair mPlus G βc)
    (hcrit : CriticalPairBounds G A βc) (hratio : CriticalScaleRatio A)
    (hpath : HeatedBondPath G A βc E) :
    FirstExcessScale (firstExcessScale G A βc) βc E := by
  intro ε hε
  obtain ⟨B, hB, hsum⟩ := p1_shell_bound (show E < 3 by linarith [hdims.2.2.2]) hε
  obtain ⟨δ₀, hδ₀, hstep⟩ := hpath (ε / 2) (half_pos hε)
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ
  obtain ⟨D, hD, hK⟩ := hstep δ hδ
  obtain ⟨K, hk, hext⟩ := p1_enlarge hD hδ.1 hratio hcrit.1
  obtain ⟨C, hC, hcomp⟩ := hK K hk
  have hk₀ : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let M := C ^ 2 * (K : ℝ) ^ 3
  have hMB : 0 < M * B := by unfold M; positivity
  refine ⟨δ / 2 / (M * B), div_pos (half_pos hδ.1) hMB, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hcomp] with t ht h
  let n := firstExcessScale G A βc (βc + t) δ
  have ht' : 0 < t := ht
  obtain ⟨C₁, hC₁, hpair⟩ := hcrit.2.2
  have hne := p1_excess_set_nonempty (show 0 < Δ by linarith [hdims.1]) hA hbasic hpa
    hC₁ hpair hδ.1 (show βc < βc + t by linarith)
  obtain ⟨hn, z, hz, hexcess⟩ := Nat.sInf_mem hne
  have hn' : 1 ≤ n := hn
  have ha := hcrit.1 n hn'
  obtain ⟨f, hend, hstart, hcont, hresp⟩ := h z hz
  obtain ⟨hdiff, hder⟩ := p1_bond_sum ha hC hk hresp
  obtain ⟨s, hs, hmean⟩ := exists_deriv_eq_slope f ht' hcont hdiff
  rw [sub_zero] at hmean
  have hsmall : δ / 2 * A n ≤ f t - f 0 := by
    rw [hend]
    change δ * A n ≤ _ at hexcess
    linarith only [hexcess, hstart, hext n hn']
  have hupper := (hder s hs).trans
    (mul_le_mul_of_nonneg_left (hsum n hn') (by positivity))
  rw [hmean, div_le_iff₀ ht'] at hupper
  rw [div_le_iff₀ hMB]
  apply le_of_mul_le_mul_right _ ha
  refine (hsmall.trans hupper).trans_eq ?_
  change M * A n * (B * (n : ℝ) ^ (3 - E + ε)) * t =
    t * (n : ℝ) ^ (3 - E + ε) * (M * B) * A n
  ring

end IsingOrderedPhase
