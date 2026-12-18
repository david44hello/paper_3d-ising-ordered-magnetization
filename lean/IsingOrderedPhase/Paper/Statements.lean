-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingOrderedPhase.Defs.Hypotheses
public import IsingOrderedPhase.Defs.Lattice
public import IsingOrderedPhase.Proofs.Exponents
public import IsingOrderedPhase.Proofs.Consistency
public import IsingOrderedPhase.Proofs.Upper
public import IsingOrderedPhase.Proofs.Lower
public import IsingOrderedPhase.Proofs.Lattice
public import IsingOrderedPhase.Proofs.EquationOfState
public import IsingOrderedPhase.Proofs.ArmLower
public import IsingOrderedPhase.Proofs.ArmWitness
public import IsingOrderedPhase.Proofs.Excess
public import IsingOrderedPhase.Proofs.ExcessModel
public import IsingOrderedPhase.Defs.Arms
public import IsingOrderedPhase.Defs.Excess

/-!
# The formalized results

Each theorem states one result of the paper, named by its number there. The Ising model on
`ℤ³` and the critical conformal field theory are not formalized (see
`IsingOrderedPhase.Defs.Hypotheses`). The magnetizations, the pressure, the critical two-point
average and the first excess scale are real functions; the cited results, the standard properties
of the Ising model, and the paper's Ising-model estimates of Sections 2–6 that a proof uses enter
its statement as explicit hypotheses. The paper's deductions from them, and the identities between
the exponents, are proved. The results of Section 2 come first, then those of Section 6, then
Theorem 1.1, which is assembled from them.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingOrderedPhase

/-! ## Section 2: the first excess scale and the upper bound -/

/-- Lemma 2.1(b), last clause: `k ↦ G_β(k e₁)` is nonincreasing, given that it is positive, at most
one, and log-convex (the reflection-positivity inequalities of the printed proof). -/
theorem lemma_2_1_b_axial {G : ℝ → (Fin 3 → ℤ) → ℝ} {β : ℝ}
    (hpos : ∀ k : ℕ, 0 < G β (axisPoint k)) (hone : PairAtMostOne G)
    (hlc : AxialLogConvex G β) :
    Antitone fun k : ℕ => G β (axisPoint k) :=
  lemma_2_1_b_axial_proof hpos hone hlc

/-- Corollary 2.3 for the first excess scale `N(β, δ)` of Definition 2.2:
`m_+(β_c + t)^2 ≤ C A_N`, from Lemma 2.1(b) (first clause) and display (1.4). -/
theorem cor_2_3 {βc Δ E : ℝ} {mPlus : ℝ → ℝ} {G : ℝ → (Fin 3 → ℤ) → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hbasic : PlusMagnetizationBasic mPlus βc) (hpa : PlusSquareBelowPair mPlus G βc)
    (hone : PairAtMostOne G) (hcrit : CriticalPairBounds G A βc) :
    FirstExcessUpper mPlus A (firstExcessScale G A βc) βc :=
  cor_2_3_proof hdims hA hbasic hpa hone hcrit

/-- Proposition 2.10, second assertion: for every `α > 0` there is `δ(α) > 0` such that for each
fixed `0 < δ ≤ δ(α)`, `N(β_c + t, δ) ≥ t ^ (-ν + α)` for all small `t > 0`. -/
theorem prop_2_10_ii {βc Δ E : ℝ} {N : ℝ → ℝ → ℕ} (hdims : CriticalDims Δ E)
    (hN : FirstExcessScale N βc E) :
    ∀ α > 0, ∃ δα > 0, ∀ δ ∈ Set.Ioc 0 δα, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ^ (-nu E + α) ≤ (N (βc + t) δ : ℝ) :=
  prop_2_10_ii_proof hdims hN

/-- Proposition 2.10, first assertion, for the first excess scale `N(β, δ)` of Definition 2.2:
for every `ε > 0` there is `δ₁(ε) > 0` such that for each fixed `0 < δ ≤ δ₁(ε)` there is `c > 0`
with `t N(β_c + t, δ) ^ (3 - E + ε) ≥ c` for all small `t > 0`. From the inputs of its printed
proof: the exterior comparison, the derivative along the interior coupling path as a sum of bond
responses bounded by Lemma 2.9 with the bond counts per shell, and display (1.4). -/
theorem prop_2_10_i_lattice {βc Δ E : ℝ} {mPlus : ℝ → ℝ} {G : ℝ → (Fin 3 → ℤ) → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hbasic : PlusMagnetizationBasic mPlus βc) (hpa : PlusSquareBelowPair mPlus G βc)
    (hcrit : CriticalPairBounds G A βc) (hratio : CriticalScaleRatio A)
    (hpath : HeatedBondPath G A βc E) :
    FirstExcessScale (firstExcessScale G A βc) βc E :=
  prop_2_10_i_lattice_proof hdims hA hbasic hpa hcrit hratio hpath

/-- Proposition 2.11, display (2.8): `m_+(β_c + t) ≤ t ^ (Δ/(3 - 2Δ) - o(1))` as `t ↓ 0`. -/
theorem prop_2_11 {βc Δ E : ℝ} {mPlus : ℝ → ℝ} {A : ℕ → ℝ} {N : ℝ → ℝ → ℕ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hcor : FirstExcessUpper mPlus A N βc) (hweak : FirstExcessScaleWeak N βc Δ) :
    LogUpper (fun t => mPlus (βc + t)) (Δ / (3 - 2 * Δ)) :=
  prop_2_11_proof hdims hA hcor hweak

/-- Remark 2.12: the exponent `Δ/(3 - 2Δ)` of Proposition 2.11 is strictly smaller than the sharp
exponent `ν Δ = Δ/(3 - E)`. -/
theorem rem_2_12 {Δ E : ℝ} (hdims : CriticalDims Δ E) :
    Δ / (3 - 2 * Δ) < betaMag Δ E :=
  rem_2_12_proof hdims

/-- Theorem 2.14 (sharp upper bound): `m_+(β_c + t) ≤ t ^ (ν Δ - o(1))` as `t ↓ 0`. -/
theorem thm_2_14 {βc Δ E : ℝ} {mPlus : ℝ → ℝ} {A : ℕ → ℝ} {N : ℝ → ℝ → ℕ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hcor : FirstExcessUpper mPlus A N βc) (hN : FirstExcessScale N βc E) :
    LogUpper (fun t => mPlus (βc + t)) (betaMag Δ E) :=
  thm_2_14_proof hdims hA hcor hN

/-- Theorem 2.14 for the first excess scale of Definition 2.2, with Corollary 2.3 replaced by its
inputs (Lemma 2.1(b), first clause, and display (1.4)). -/
theorem thm_2_14_lattice {βc Δ E : ℝ} {mPlus : ℝ → ℝ} {G : ℝ → (Fin 3 → ℤ) → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hbasic : PlusMagnetizationBasic mPlus βc) (hpa : PlusSquareBelowPair mPlus G βc)
    (hone : PairAtMostOne G) (hcrit : CriticalPairBounds G A βc)
    (hN : FirstExcessScale (firstExcessScale G A βc) βc E) :
    LogUpper (fun t => mPlus (βc + t)) (betaMag Δ E) :=
  thm_2_14 hdims hA (cor_2_3 hdims hA hbasic hpa hone hcrit) hN

/-! ## Section 6: the lower bound, the equation of state and the pressure -/

/-- Section 6.1 (integration on the ordered side): `m_+(β_c + t) ≥ t ^ (ν Δ + o(1))` as `t ↓ 0`. -/
theorem sec_6_1_lower {βc Δ E : ℝ} {mPlus : ℝ → ℝ} (hdims : CriticalDims Δ E)
    (hbasic : PlusMagnetizationBasic mPlus βc) (hineq : OrderedDiffIneq mPlus βc Δ E) :
    LogLower (fun t => mPlus (βc + t)) (betaMag Δ E) :=
  sec_6_1_lower_proof hdims hbasic hineq

/-- Section 6.1, with inequality (6.1) replaced by the scalar estimates from which the paper
derives it (Lemma 4.1, the near-endpoint cost, Corollary 2.8, Proposition 5.3 and display (3.2)):
`m_+(β_c + t) ≥ t ^ (ν Δ + o(1))` as `t ↓ 0`. -/
theorem sec_6_1_arm_lower {βc Δ E : ℝ} {mPlus : ℝ → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hbasic : PlusMagnetizationBasic mPlus βc) (harms : OrderedArmEstimates mPlus A βc E) :
    LogLower (fun t => mPlus (βc + t)) (betaMag Δ E) :=
  sec_6_1_arm_lower_proof hdims hA hbasic harms

/-- Section 6.2, the pressure display: for `β > β_c` and `h > 0`,
`(1/2) h m(β, h/2) ≤ P(β, h) - P(β, 0) ≤ h m(β, h)`. -/
theorem sec_6_2_pressure {βc : ℝ} {mPlus : ℝ → ℝ} {m P : ℝ → ℝ → ℝ}
    (hbasic : PlusMagnetizationBasic mPlus βc) (hfield : FieldMagnetizationBasic m mPlus βc)
    (hP : PressureIntegral P m βc) {β h : ℝ} (hβ : βc < β) (hh : 0 < h) :
    1 / 2 * h * m β (h / 2) ≤ P β h - P β 0 ∧ P β h - P β 0 ≤ h * m β h :=
  sec_6_2_pressure_proof hbasic hfield hP hβ hh

/-! ## Theorem 1.1 -/

/-- Theorem 1.1(i), display (1.1): the spontaneous magnetization exponent,
`m_+(β_c + t) = t ^ (β_mag + o(1)) = t ^ (Δ/(3 - E) + o(1))` as `t ↓ 0`. -/
theorem thm_1_1_i {βc Δ E : ℝ} {mPlus : ℝ → ℝ} {A : ℕ → ℝ} {N : ℝ → ℝ → ℕ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hbasic : PlusMagnetizationBasic mPlus βc) (hcor : FirstExcessUpper mPlus A N βc)
    (hN : FirstExcessScale N βc E) (hineq : OrderedDiffIneq mPlus βc Δ E) :
    LogExp (fun t => mPlus (βc + t)) (betaMag Δ E) ∧ betaMag Δ E = Δ / (3 - E) :=
  ⟨⟨sec_6_1_lower hdims hbasic hineq, thm_2_14 hdims hA hcor hN⟩, by unfold betaMag nu; ring⟩

/-- Theorem 1.1(i) for the first excess scale of Definition 2.2, with Corollary 2.3 replaced by its
inputs (Lemma 2.1(b), first clause, and display (1.4)). -/
theorem thm_1_1_i_lattice {βc Δ E : ℝ} {mPlus : ℝ → ℝ} {G : ℝ → (Fin 3 → ℤ) → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hbasic : PlusMagnetizationBasic mPlus βc) (hpa : PlusSquareBelowPair mPlus G βc)
    (hone : PairAtMostOne G) (hcrit : CriticalPairBounds G A βc)
    (hN : FirstExcessScale (firstExcessScale G A βc) βc E)
    (hineq : OrderedDiffIneq mPlus βc Δ E) :
    LogExp (fun t => mPlus (βc + t)) (betaMag Δ E) ∧ betaMag Δ E = Δ / (3 - E) :=
  thm_1_1_i hdims hA hbasic (cor_2_3 hdims hA hbasic hpa hone hcrit) hN hineq

/-- Theorem 1.1(i) from the deepest inputs used here: Corollary 2.3 replaced by Lemma 2.1(b)
(first clause) and display (1.4) for the first excess scale of Definition 2.2, and inequality
(6.1) replaced by the scalar estimates from which the paper derives it. -/
theorem thm_1_1_i_deep {βc Δ E : ℝ} {mPlus : ℝ → ℝ} {G : ℝ → (Fin 3 → ℤ) → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hbasic : PlusMagnetizationBasic mPlus βc) (hpa : PlusSquareBelowPair mPlus G βc)
    (hone : PairAtMostOne G) (hcrit : CriticalPairBounds G A βc)
    (hN : FirstExcessScale (firstExcessScale G A βc) βc E)
    (harms : OrderedArmEstimates mPlus A βc E) :
    LogExp (fun t => mPlus (βc + t)) (betaMag Δ E) ∧ betaMag Δ E = Δ / (3 - E) :=
  ⟨⟨sec_6_1_arm_lower hdims hA hbasic harms, thm_2_14_lattice hdims hA hbasic hpa hone hcrit hN⟩,
    by unfold betaMag nu; ring⟩

/-- Theorem 1.1(i) with Proposition 2.10 (first assertion) also replaced by the inputs of its
printed proof: the spontaneous magnetization exponent from Lemma 2.1(b) (first clause), display
(1.4), the exterior comparison and bond responses of Proposition 2.10, and the scalar estimates
of Section 6.1. -/
theorem thm_1_1_i_deepest {βc Δ E : ℝ} {mPlus : ℝ → ℝ} {G : ℝ → (Fin 3 → ℤ) → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hbasic : PlusMagnetizationBasic mPlus βc) (hpa : PlusSquareBelowPair mPlus G βc)
    (hone : PairAtMostOne G) (hcrit : CriticalPairBounds G A βc)
    (hratio : CriticalScaleRatio A) (hpath : HeatedBondPath G A βc E)
    (harms : OrderedArmEstimates mPlus A βc E) :
    LogExp (fun t => mPlus (βc + t)) (betaMag Δ E) ∧ betaMag Δ E = Δ / (3 - E) :=
  thm_1_1_i_deep hdims hA hbasic hpa hone hcrit
    (prop_2_10_i_lattice hdims hA hbasic hpa hcrit hratio hpath) harms

/-- Theorem 1.1(ii), display (1.2): the ordered-phase equation of state and the magnetic excess
pressure. For every fixed `q > 0` and every positive field `h = t ^ (q + o(1))`,
`m(β_c + t, h) = t ^ (w_+(q) + o(1))` and
`P(β_c + t, h) - P(β_c + t, 0) = t ^ (q + w_+(q) + o(1))`. -/
theorem thm_1_1_ii {βc Δ E : ℝ} {mPlus : ℝ → ℝ} {m P : ℝ → ℝ → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hbasic : PlusMagnetizationBasic mPlus βc) (hineq : OrderedDiffIneq mPlus βc Δ E)
    (hfield : FieldMagnetizationBasic m mPlus βc) (hbox : EosBoxUpper m A βc Δ E)
    (hiso : CriticalIsotherm m βc Δ) (hP : PressureIntegral P m βc)
    {q : ℝ} (hq : 0 < q) {h : ℝ → ℝ} (hh : LogExp h q) :
    LogExp (fun t => m (βc + t) (h t)) (wPlus Δ E q) ∧
      LogExp (fun t => P (βc + t) (h t) - P (βc + t) 0) (q + wPlus Δ E q) :=
  thm_1_1_ii_of hdims hA hbasic (sec_6_1_lower hdims hbasic hineq) hfield hbox hiso hP hq hh

/-- Theorem 1.1(ii), display (1.2), with inequality (6.1) replaced by the scalar estimates from
which the paper derives it. -/
theorem thm_1_1_ii_arms {βc Δ E : ℝ} {mPlus : ℝ → ℝ} {m P : ℝ → ℝ → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hbasic : PlusMagnetizationBasic mPlus βc) (harms : OrderedArmEstimates mPlus A βc E)
    (hfield : FieldMagnetizationBasic m mPlus βc) (hbox : EosBoxUpper m A βc Δ E)
    (hiso : CriticalIsotherm m βc Δ) (hP : PressureIntegral P m βc)
    {q : ℝ} (hq : 0 < q) {h : ℝ → ℝ} (hh : LogExp h q) :
    LogExp (fun t => m (βc + t) (h t)) (wPlus Δ E q) ∧
      LogExp (fun t => P (βc + t) (h t) - P (βc + t) 0) (q + wPlus Δ E q) :=
  thm_1_1_ii_of hdims hA hbasic (sec_6_1_arm_lower hdims hA hbasic harms) hfield hbox hiso hP hq hh

/-- Theorem 1.1(ii), the crossover to the critical isotherm at `q = ν y_h`:
`w_+(q) = q Δ / y_h` for `q ≤ ν y_h`, and `w_+(q) = ν Δ` for `q ≥ ν y_h`. -/
theorem thm_1_1_ii_crossover {Δ E : ℝ} (hdims : CriticalDims Δ E) {q : ℝ} (hq : 0 < q) :
    (q ≤ nu E * yh Δ → wPlus Δ E q = q * Δ / yh Δ) ∧
      (nu E * yh Δ ≤ q → wPlus Δ E q = nu E * Δ) :=
  thm_1_1_ii_crossover_proof hdims hq

/-- Theorem 1.1(iii), display (1.3), as identities between the exponents:
`β_mag (δ - 1) = γ` and `2 β_mag + γ = 3ν`. -/
theorem thm_1_1_iii {Δ E : ℝ} (hdims : CriticalDims Δ E) :
    betaMag Δ E * (deltaIso Δ - 1) = gammaExp Δ E ∧ 2 * betaMag Δ E + gammaExp Δ E = 3 * nu E :=
  thm_1_1_iii_proof hdims

/-- Theorem 1.1(iii), display (1.3), for the exponents of the four functions themselves: if the
spontaneous magnetization, the critical isotherm, the disordered-side susceptibility and the
disordered-side correlation length have logarithmic exponents `b`, `1/d`, `-g` and `-n`, then
`b (d - 1) = g` and `2b + g = 3n` (the Widom identity and magnetic hyperscaling). -/
theorem thm_1_1_iii_exponents {βc Δ E : ℝ} {mPlus χ ξ : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {A : ℕ → ℝ}
    {N : ℝ → ℝ → ℕ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hbasic : PlusMagnetizationBasic mPlus βc) (hcor : FirstExcessUpper mPlus A N βc)
    (hN : FirstExcessScale N βc E) (hineq : OrderedDiffIneq mPlus βc Δ E)
    (hiso : CriticalIsotherm m βc Δ) (hdis : DisorderedExponents χ ξ βc Δ E)
    {b d g n : ℝ} (hb : LogExp (fun t => mPlus (βc + t)) b) (hd : LogExp (m βc) (1 / d))
    (hg : LogExp (fun t => χ (βc - t)) (-g)) (hn : LogExp (fun t => ξ (βc - t)) (-n)) :
    b * (d - 1) = g ∧ 2 * b + g = 3 * n :=
  thm_1_1_iii_exponents_of hdims (thm_1_1_i hdims hA hbasic hcor hN hineq).1 hiso hdis hb hd hg hn

/-! ## Consistency of the hypotheses (not claims of the paper) -/

/-- Not a claim of the paper: the eleven hypotheses on the real functions `m_+`, `m`, `P`, `A`,
`N`, `χ`, `ξ` (all those of `thm_1_1_i`, `thm_1_1_ii` and `thm_1_1_iii_exponents`) can hold at
once, for every pair `(Δ, E)` allowed by `CriticalDims` and every `β_c`. The lattice rows are
covered by `lattice_hypotheses_consistent`; `lemma_2_1_b_axial` holds non-vacuously, for example
with `G` identically one. -/
theorem hypotheses_consistent {Δ E : ℝ} (hdims : CriticalDims Δ E) (βc : ℝ) :
    ∃ (mPlus χ ξ : ℝ → ℝ) (m P : ℝ → ℝ → ℝ) (A : ℕ → ℝ) (N : ℝ → ℝ → ℕ),
      CriticalAverageDecay A Δ ∧ PlusMagnetizationBasic mPlus βc ∧
      FirstExcessUpper mPlus A N βc ∧ FirstExcessScale N βc E ∧
      FirstExcessScaleWeak N βc Δ ∧ OrderedDiffIneq mPlus βc Δ E ∧
      FieldMagnetizationBasic m mPlus βc ∧ EosBoxUpper m A βc Δ E ∧
      CriticalIsotherm m βc Δ ∧ PressureIntegral P m βc ∧ DisorderedExponents χ ξ βc Δ E :=
  hypotheses_consistent_proof hdims βc

/-- Not a claim of the paper: the hypotheses of `thm_1_1_i_lattice` can all hold at once, for every
pair `(Δ, E)` allowed by `CriticalDims` and every `β_c`, so that theorem is not empty. -/
theorem lattice_hypotheses_consistent {Δ E : ℝ} (hdims : CriticalDims Δ E) (βc : ℝ) :
    ∃ (mPlus : ℝ → ℝ) (G : ℝ → (Fin 3 → ℤ) → ℝ) (A : ℕ → ℝ),
      CriticalAverageDecay A Δ ∧ PlusMagnetizationBasic mPlus βc ∧
      PlusSquareBelowPair mPlus G βc ∧ PairAtMostOne G ∧ CriticalPairBounds G A βc ∧
      FirstExcessScale (firstExcessScale G A βc) βc E ∧ OrderedDiffIneq mPlus βc Δ E :=
  lattice_hypotheses_consistent_proof hdims βc

/-- Not a claim of the paper: the hypotheses of `thm_1_1_i_deep` and `thm_1_1_ii_arms` can all hold
at once, for every pair `(Δ, E)` allowed by `CriticalDims` and every `β_c`, so neither theorem is
empty. -/
theorem deep_hypotheses_consistent {Δ E : ℝ} (hdims : CriticalDims Δ E) (βc : ℝ) :
    ∃ (mPlus : ℝ → ℝ) (m P : ℝ → ℝ → ℝ) (G : ℝ → (Fin 3 → ℤ) → ℝ) (A : ℕ → ℝ),
      CriticalAverageDecay A Δ ∧ PlusMagnetizationBasic mPlus βc ∧
      PlusSquareBelowPair mPlus G βc ∧ PairAtMostOne G ∧ CriticalPairBounds G A βc ∧
      FirstExcessScale (firstExcessScale G A βc) βc E ∧ OrderedArmEstimates mPlus A βc E ∧
      FieldMagnetizationBasic m mPlus βc ∧ EosBoxUpper m A βc Δ E ∧
      CriticalIsotherm m βc Δ ∧ PressureIntegral P m βc :=
  deep_hypotheses_consistent_proof hdims βc

/-- Not a claim of the paper: the hypotheses of `thm_1_1_i_deepest`, `prop_2_10_i_lattice` and
`thm_1_1_ii_arms` can all hold at once, for every pair `(Δ, E)` allowed by `CriticalDims` and every
`β_c`, so none of these theorems is empty. -/
theorem excess_hypotheses_consistent {Δ E : ℝ} (hdims : CriticalDims Δ E) (βc : ℝ) :
    ∃ (mPlus : ℝ → ℝ) (m P : ℝ → ℝ → ℝ) (G : ℝ → (Fin 3 → ℤ) → ℝ) (A : ℕ → ℝ),
      CriticalAverageDecay A Δ ∧ PlusMagnetizationBasic mPlus βc ∧
      PlusSquareBelowPair mPlus G βc ∧ PairAtMostOne G ∧ CriticalPairBounds G A βc ∧
      CriticalScaleRatio A ∧ HeatedBondPath G A βc E ∧
      FirstExcessScale (firstExcessScale G A βc) βc E ∧ OrderedArmEstimates mPlus A βc E ∧
      FieldMagnetizationBasic m mPlus βc ∧ EosBoxUpper m A βc Δ E ∧
      CriticalIsotherm m βc Δ ∧ PressureIntegral P m βc :=
  excess_hypotheses_consistent_proof hdims βc

end IsingOrderedPhase
