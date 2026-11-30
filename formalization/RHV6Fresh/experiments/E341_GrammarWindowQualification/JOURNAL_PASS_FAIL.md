# E341 — journal PASS / FAIL

Les FAIL sont déclarés : ce sont des limites établies, pas des erreurs masquées.

| Groupe | Test | Statut | Détail |
|---|---|---|---|
| grammaire | `grammar_class_transition` | PASS | 0 violation |
| grammaire | `grammar_tiling_closed_balanced` | PASS | 9395 FFM contiguës, équilibrées, avance ≡ 0 mod 6 |
| grammaire | `E340_36_window_closed` | FAIL | [2,157] : entrée 5, sortie 1, #τ15 − #τ51 = −1 (fenêtre non fermée ; constat) |
| non-circularité | `static_scan_producer` | PASS | aucun motif interdit |
| non-circularité | `guarded_rerun_exit` | PASS | code 0 |
| non-circularité | `guarded_rerun_identical_outputs` | PASS | inverse_results.json: 5b61f13e241f→5b61f13e241f; minimal_closed_windows.csv: 42811fee21f2→42811fee21f2; candidate_windows.csv: 938914b85058→938914b85058 |
| non-circularité | `producer_does_not_use_mpmath` | PASS | le producteur n'importe pas mpmath |
| validateur | `Ei_branch_real_part` | PASS | /mpmath − scipy/ = 0.00e+00 en x = 97 |
| validateur | `telescoping_E340_36` | PASS | /Σ D_n − Δ(J0 − F)/ = 3.1e-15 |
| validateur | `telescoping_init+FFM_1..4` | PASS | /Σ D_n − Δ(J0 − F)/ = 3.1e-15 |
| validateur | `telescoping_init+FFM_1..12` | PASS | /Σ D_n − Δ(J0 − F)/ = 3.6e-15 |
| validateur | `per_gap_complement_not_absolutely_controlled` | PASS | moyenne de Σ_j<=N /d_jn/ : N=1000 → 10.136, N=5000 → 16.103 (croissance ~ log² N : pas de convergence absolue par écart) ; RMS R_n : N=3: 0.4509, N=10: 0.3956, N=100: 0.1864, N=1000: 0.0331, N=5000: 0.0102 |
| validateur | `counting_plane_integrated_hierarchy` | PASS | max/c_j/ sur [1e5,1e6] : [9.61, 6.811, 5.635] ; rapports 0.709, 0.586 contre /ρ1///ρj/ = 0.673, 0.565 (hiérarchie compilée = ‖x^ρ/ρ‖, ON) |
| validateur | `contact_families_distinct` | PASS | écart logarithmique minimal Z (c=0) / C (tangentiel) pour Z1 : 0.1008 (familles distinctes) |
| validateur | `bound_dominates_real_complement_41` | PASS | /complément réel/ = [2.28e-05 8.55e-04 3.00e-02] <= B = [ 0.06  0.77 13.86] |
| validateur | `truth_inside_producer_box_modes12_41` | PASS | /T̂−T/ = [0.   0.02] (≤ [0.03 1.72]), /β̂−½/ = [0.   0.02] (≤ [0.03 1.72]) |
| validateur | `bound_dominates_real_complement_167` | PASS | /complément réel/ = [7.73e-07 4.10e-05 2.92e-03] <= B = [4.13e-03 2.30e-01 2.08e+01] |
| validateur | `truth_inside_producer_box_modes12_167` | PASS | /T̂−T/ = [0. 0.] (≤ [0.   0.67]), /β̂−½/ = [1.55e-05 6.01e-03] (≤ [0.   0.67]) |
| validateur | `bound_dominates_real_complement_617` | PASS | /complément réel/ = [4.81e-09 1.66e-06 2.03e-04] <= B = [3.14e-04 7.10e-02 2.98e+01] |
| validateur | `truth_inside_producer_box_modes12_617` | PASS | /T̂−T/ = [1.67e-06 7.02e-04] (≤ [6.26e-05 3.03e-01]), /β̂−½/ = [1.26e-05 1.70e-03] (≤ [6.26e-05 3.03e-01]) |
| validateur | `bound_dominates_real_complement_1997` | PASS | /complément réel/ = [5.59e-10 8.38e-08 3.27e-05] <= B = [2.64e-05 2.39e-02 4.13e+01] |
| validateur | `truth_inside_producer_box_modes12_1997` | PASS | /T̂−T/ = [1.16e-08 6.43e-04] (≤ [4.34e-06 1.55e-01]), /β̂−½/ = [2.02e-06 2.84e-04] (≤ [4.34e-06 1.55e-01]) |
| validateur | `bound_dominates_real_complement_10067` | PASS | /complément réel/ = [6.63e-11 1.75e-09 1.63e-05] <= B = [1.55e-06 5.62e-03 5.54e+01] |
| validateur | `truth_inside_producer_box_modes12_10067` | PASS | /T̂−T/ = [4.45e-08 2.99e-05] (≤ [1.70e-07 3.98e-02]), /β̂−½/ = [4.66e-08 1.24e-04] (≤ [1.70e-07 3.98e-02]) |
| validateur | `bound_dominates_real_complement_100019` | PASS | /complément réel/ = [1.77e-11 4.76e-11 2.95e-07] <= B = [3.55e-07 1.29e-03 3.20e+01] |
| validateur | `truth_inside_producer_box_modes12_100019` | PASS | /T̂−T/ = [1.35e-12 1.01e-06] (≤ [2.39e-08 2.35e-04]), /β̂−½/ = [9.67e-14 3.72e-07] (≤ [2.39e-08 2.35e-04]) |
| validateur | `bound_dominates_real_complement_999959` | PASS | /complément réel/ = [5.16e-14 1.65e-08 1.79e-08] <= B = [1.34e-07 4.87e-04 1.24e+01] |
| validateur | `truth_inside_producer_box_modes12_999959` | PASS | /T̂−T/ = [8.88e-15 8.52e-10] (≤ [6.26e-09 2.33e-05]), /β̂−½/ = [2.89e-15 1.29e-09] (≤ [6.26e-09 2.33e-05]) |
| validateur | `linearization_mode1_41` | PASS | terme d'ordre 2 / B = 1.11e-01 (boîte linéarisée cohérente) |
| validateur | `linearization_mode2_41` | FAIL | terme d'ordre 2 / B = 1.74e+03 (boîte linéarisée NON cohérente : intervalle non qualifié) |
| validateur | `linearization_mode1_167` | PASS | terme d'ordre 2 / B = 4.74e-03 (boîte linéarisée cohérente) |
| validateur | `linearization_mode2_167` | FAIL | terme d'ordre 2 / B = 2.02e+02 (boîte linéarisée NON cohérente : intervalle non qualifié) |
| validateur | `linearization_mode1_617` | PASS | terme d'ordre 2 / B = 2.55e-04 (boîte linéarisée cohérente) |
| validateur | `linearization_mode2_617` | FAIL | terme d'ordre 2 / B = 8.41e+01 (boîte linéarisée NON cohérente : intervalle non qualifié) |
| validateur | `linearization_mode1_1997` | PASS | terme d'ordre 2 / B = 2.14e-05 (boîte linéarisée cohérente) |
| validateur | `linearization_mode2_1997` | FAIL | terme d'ordre 2 / B = 5.94e+01 (boîte linéarisée NON cohérente : intervalle non qualifié) |
| validateur | `linearization_mode1_10067` | PASS | terme d'ordre 2 / B = 9.03e-07 (boîte linéarisée cohérente) |
| validateur | `linearization_mode2_10067` | FAIL | terme d'ordre 2 / B = 1.67e+01 (boîte linéarisée NON cohérente : intervalle non qualifié) |
| validateur | `linearization_mode1_100019` | PASS | terme d'ordre 2 / B = 1.49e-07 (boîte linéarisée cohérente) |
| validateur | `linearization_mode2_100019` | PASS | terme d'ordre 2 / B = 4.00e-03 (boîte linéarisée cohérente) |
| validateur | `linearization_mode1_999959` | PASS | terme d'ordre 2 / B = 4.66e-08 (boîte linéarisée cohérente) |
| validateur | `linearization_mode2_999959` | PASS | terme d'ordre 2 / B = 1.79e-04 (boîte linéarisée cohérente) |
| validateur | `bound_dominates_real_complement_band` | PASS | fenêtre [2, 617], ω ∈ [5, 27.5] : max(complément/B) = 1.46e-03 |
| validateur | `pair_vs_simple_separated_smoothed` | PASS | fenêtre [2, 999959] : /Δ/ / B = 2.21e+07 (paire contre simple) |
| validateur | `double_vs_pair_second_order` | PASS | rapport des écarts (d=0.05)/(d=0.01) = 25.3 (≈ 25 attendu : ordre d²) |
| validateur | `per_gap_pair_vs_R3_d0.05` | PASS | remplacement simple→paire (d=0.05) : RMS Δd_n = 0.138 contre RMS R3 = 0.451 (complément de troncature à 3 zéros) — mesure, sans seuil |
| validateur | `per_gap_pair_vs_R3_d0.1` | PASS | remplacement simple→paire (d=0.1) : RMS Δd_n = 0.159 contre RMS R3 = 0.451 (complément de troncature à 3 zéros) — mesure, sans seuil |
| validateur | `closure_has_no_spectral_role` | PASS | estimations sur fenêtres fermées et non fermées de même taille : [2,157] /ΔT1/=1.8e-06 vs [2,167] /ΔT1/=6.2e-08; [2,97] /ΔT1/=3.7e-05 vs [2,89] /ΔT1/=1.3e-05; [2,601] /ΔT1/=1.6e-08 vs [2,617] /ΔT1/=1.8e-08 |

**Total : 42 PASS, 6 FAIL.**

Conditions non résolues : certificat N(30) = 3 (mode 3) ; intervalles non linéaires certifiés (Arb) ; formule explicite pour g lisse et borne du complément non compilées dans Lean ; constantes de Trudgian externes.
