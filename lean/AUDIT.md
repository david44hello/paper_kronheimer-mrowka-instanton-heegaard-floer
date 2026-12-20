# Kernel axiom audit

Lean reported dependencies for 17 distinct declarations in 17 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `KronheimerMrowkaFloerComparison.cor_5_2_qhs3_comparison` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `KronheimerMrowkaFloerComparison.cor_5_3_knots_qhs3_comparison` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `KronheimerMrowkaFloerComparison.core_admissibility_and_winding_separation` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `KronheimerMrowkaFloerComparison.core_exact_triangle_and_linear_slope` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `KronheimerMrowkaFloerComparison.core_homological_vanishing_suite` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `KronheimerMrowkaFloerComparison.core_laurent_cancellation_and_ss_collapse` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `KronheimerMrowkaFloerComparison.core_rem_5_4_obstructions` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `KronheimerMrowkaFloerComparison.core_sign_gauge_and_triangular_chain_iso` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `KronheimerMrowkaFloerComparison.lem_2_1_alex_graded_knot` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `KronheimerMrowkaFloerComparison.lem_2_2_handlebody_to_seifert` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `KronheimerMrowkaFloerComparison.lem_3_1_connected_reduction` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `KronheimerMrowkaFloerComparison.lem_3_2_vertical_drilling` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `KronheimerMrowkaFloerComparison.lem_3_3_shi_slope` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `KronheimerMrowkaFloerComparison.nonvacuity_interface_models` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `KronheimerMrowkaFloerComparison.thm_2_3_handlebody_base_case` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `KronheimerMrowkaFloerComparison.thm_4_1_sfh_slope` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `KronheimerMrowkaFloerComparison.thm_5_1_main_sutured_comparison` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
