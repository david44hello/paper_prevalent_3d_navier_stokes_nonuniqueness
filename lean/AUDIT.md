# Kernel axiom audit

Lean reported dependencies for 15 distinct declarations in 15 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `NavierStokesPrevalence.corollary_7_1` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `NavierStokesPrevalence.lemma_3_1` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `NavierStokesPrevalence.lemma_4_1` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `NavierStokesPrevalence.proposition_5_1` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `NavierStokesPrevalence.sec2_curl_cross_eq_self` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `NavierStokesPrevalence.sec2_localized_field_and_defect` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `NavierStokesPrevalence.sec3_spectral_split_and_lyapunov` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `NavierStokesPrevalence.sec6_ae_centered_bound` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `NavierStokesPrevalence.sec6_strong_initial_trace` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `NavierStokesPrevalence.sec6_switched_limit_to_suitable_LH` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `NavierStokesPrevalence.sec7_holder_and_dimH_lower_bound` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `NavierStokesPrevalence.theorem_1_1a` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `NavierStokesPrevalence.theorem_1_1b` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `NavierStokesPrevalence.theorem_1_1c` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `NavierStokesPrevalence.theorem_1_1d` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
