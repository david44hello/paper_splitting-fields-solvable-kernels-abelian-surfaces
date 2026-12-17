# Kernel axiom audit

Lean reported dependencies for 38 distinct declarations in 38 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 7.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SFSK.appA1_phase` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.appA2_path_form` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.appA3_exterior_square_sym_cube` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.appB1_exponents` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.appB2_recurrence` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.appB3_hasse_coefficient` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.appB4_rows` | 43 | `Quot.sound`, `propext` |
| `SFSK.appB4_trace_det` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.appB5_curve_eleven` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec5_1_splitting_groups` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec5_1b_quadratic_radicand` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec5_1c_exchanging_quartic` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec5_1c_trace_count` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec5_1d_multiquadratic_degree` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec6_1a_partition` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec6_1a_parts` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec6_3c_transposition_obstruction` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec6_4_folded_semicircle` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec6_4c_square_difference` | 25 | `Quot.sound`, `propext` |
| `SFSK.sec6_6c_group` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec6_6c_quartic` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec6_6c_wreath` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec6_7_realization` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec6_7a_sign_kernel` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec6_7c_involutions_conjugate` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec6_8b_normal_two_subgroup` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec6_8b_odd_order` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec6_8c_twice_odd` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec7_1a_direction_bound` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec7_2c_cosine_modes` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec7_4b_odd_vector` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec7_4b_totient` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec7_4c_fourier_coefficients` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec7_4c_obstruction_measure` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec7_character_bounds` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.sec7_integer_vectors` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.thmC_simultaneous_splitting` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `SFSK.thmC_splitting_density` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
