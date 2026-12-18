# Kernel axiom audit

Lean reported dependencies for 24 distinct declarations in 24 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 14.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `IsingOrderedPhase.cor_2_3` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.deep_hypotheses_consistent` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.excess_hypotheses_consistent` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.hypotheses_consistent` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.lattice_hypotheses_consistent` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.lemma_2_1_b_axial` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.prop_2_10_i_lattice` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.prop_2_10_ii` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.prop_2_11` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.rem_2_12` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.sec_6_1_arm_lower` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.sec_6_1_lower` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.sec_6_2_pressure` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.thm_1_1_i` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.thm_1_1_i_deep` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.thm_1_1_i_deepest` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.thm_1_1_i_lattice` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.thm_1_1_ii` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.thm_1_1_ii_arms` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.thm_1_1_ii_crossover` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.thm_1_1_iii` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.thm_1_1_iii_exponents` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.thm_2_14` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingOrderedPhase.thm_2_14_lattice` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
