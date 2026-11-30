# E231–E238 — sondes de fermeture du but `:399` (HORS build)

Chaque module reprend les hypothèses de `radial_conservation_anchored` (comme `e230_terminal_closure_challenge`). Il compose les
théorèmes FERMÉS de la route (dont `Terminal/TwoGapWindow.lean`) et laisse le but tel que le compilateur l'affiche. Aucun `sorry`,
`admit` ni axiome.

Chaque module se compile seul par `lake env lean experiments/e231_e238_lean_closure_probes/<module>.lean`. Les journaux sont dans
`<module>.out.txt` (EXIT=1 : but volontairement non fermé).

| Module | Route | Composé (fermé) | But résiduel (compilateur) | Classement |
|---|---|---|---|---|
| `ProbeE231_ContactSign` | signe sur les contacts | `gapPairDeformation_*` (signe par segment, parité, `= G_d − G_0`), `pair_integrand_re`, `contact_eq_line_mul_radial` | `radialFactor ⟨p.zLaterMember, hL⟩ = 1` | REFUTED (signe fixé par la phase) |
| `ProbeE232_TwoGapCharge` | charge de deux écarts | `windowCharge_log_eq_zero_iff` sur (2, 3, 5), `windowChargeLog_ne_zero`, `fibre_transport_product_off` | `(1/2 − β_l)·log(3²/(2·5)) = 0` (charge nulle, ⟺ le but) | REFUTED (la grammaire ne contient pas `d`) |
| `ProbeE233_SixBeats` | six battements | `mirror_beat_modulus`, `pair_modulus_sum`, `mirrorPairTerm_even`, `mirrorPairTerm_first_order_blind` | idem `:399` | DIAGNOSTIC |
| `ProbeE234_NonCompensation` | non-compensation | `tail_window_increment_bound`, `remainder_eq_preceding_add_following`, `smoothedRemainder_linear_growth`, `primeGap_ge_classFloor` | idem | REFUTED (C_auth démontré contient le complément) |
| `ProbeE235_Determinant` | déterminant | `twoGapDet_self`, `twoGapDet_swap`, `twoGap_reading_swap_blind`, `signatureGap_ne_zero` | idem | DIAGNOSTIC |
| `ProbeE236_Raccord` | raccords | `towerRaccord_reverses_of_sameHeight`, `raccord_norm_equalities_false_of_vertical`, `fibre_transport_product_off`, `transport_ratio_eq_at_two_points_iff` | idem | CIRCULAR |
| `ProbeE237_FirstOff` | première rupture | `remainder_eq_preceding_add_following`, `insertTwo_not_reconstruct`, `cpow_series_fibre_sum_zero`, `radial_le_of_remainder_growth` | idem | REFUTED (fenêtre) / CIRCULAR (global) |
| `ProbeE238_Counting` | comptage | `passage_count_step_eq_fiber`, `mirror_fixed_iff_onLine`, `two_le_fiberCount_of_low` | idem | DIAGNOSTIC |
| `ProbeEuler_Gram` | produit eulérien | `weighted_gram_nonneg`, `shiftedWorld_weight_ge` | idem | REFUTED (vrai pour `W_δ`) |

**Résultat.** Les neuf sondes laissent exactement le but de `:399`. Celle de l'E232 le présente sous la forme équivalente « charge
nulle ». Aucune propriété composée ne lit la position radiale de l'arrivée sans être le but lui-même.
