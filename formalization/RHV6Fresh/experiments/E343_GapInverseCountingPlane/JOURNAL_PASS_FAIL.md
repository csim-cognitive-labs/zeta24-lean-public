# E343 — journal PASS / FAIL / DIAG / MESURE (généré)
Total : 13 PASS, 1 FAIL, 2 DIAG, 5 MESURE.

## non-circularité
- **PASS** `static_scan_producer` — aucun motif interdit
- **PASS** `guarded_rerun_exit` — codes 0, 0
- **PASS** `guarded_rerun_deterministic` — 399af256b41c942d
- **PASS** `guarded_rerun_matches_published_K3` — couples K=3 identiques aux sorties publiées

## validateur
- **PASS** `three_lowest_recovered_ranks_1_2_3` — lt_1e5, K=12 : rangs [1, 2, 3] ; T̂ = 14.13527, 21.01671, 25.00843
- **PASS** `three_lowest_T_within_rounding` — |ΔT| = 5.42e-04, 5.33e-03, 2.43e-03
- **PASS** `three_lowest_beta_within_rounding_no_prior` — β̂ = 0.49931, 0.49428, 0.50316 (β libre dans ]0,1[, jamais fixé)
- **PASS** `extrapolated_modes_match_published_zeros` — 9/9 modes supplémentaires à |ΔT| < 0,05 et |Δβ| < 0,05 : rangs 4(30.428, 0.500), 5(32.927, 0.505), 6(37.580, 0.504), 7(40.912, 0.500), 8(43.318, 0.498), 9(48.007, 0.513), 10(49.764, 0.493), 12(56.458, 0.519), 14(60.827, 0.502)
- **MESURE** `first_three_stable_under_K_growth` — dispersion sur les trois derniers K ([10, 11, 12]) : T 1.75e-03, β 8.57e-04
- **FAIL** `36_consecutive_first_blind_peak_is_T1` — premier pic aveugle de la réduction T = 32.92 (certifié 14.1347) ; 36 écarts [11, 229]
- **DIAG** `36_consecutive_three_couples` — K=12 : rang 1 (12.655, 0.220), rang 1 (14.059, 0.422), rang 2 (22.468, 0.341)
- **MESURE** `consecutive_36_from_29_first_peak` — premier pic T = 14.08, fenêtre [29, 241], L = 2.12
- **MESURE** `consecutive_36_from_53_first_peak` — premier pic T = 14.08, fenêtre [53, 277], L = 1.65
- **MESURE** `consecutive_36_from_101_first_peak` — premier pic T = 14.12, fenêtre [101, 337], L = 1.20
- **MESURE** `consecutive_36_from_211_first_peak` — premier pic T = 13.04, fenêtre [211, 457], L = 0.77
- **DIAG** `scattered_36_aliasing` — 36 écarts dispersés sur [10, 10⁶] : pics 62.76, 49.64, 21.92, 33.08 ; K=5 rangs [2, 3, 11] — 36 nombres pour ≈ 45 composantes d'amplitude > 10 % : repliement, aucun couple fiable
- **PASS** `errors_decrease_with_sample_size` — 36 écarts : |ΔT| ≤ 1.5e+00, |Δβ| ≤ 2.8e-01, rangs [1, 1, 2] ; 108 écarts : |ΔT| ≤ 4.3e-02, |Δβ| ≤ 6.2e-02, rangs [1, 2, 3] ; 360 écarts : |ΔT| ≤ 9.9e-03, |Δβ| ≤ 1.6e-02, rangs [1, 2, 3] ; 1179 écarts : |ΔT| ≤ 1.2e-02, |Δβ| ≤ 1.0e-02, rangs [1, 2, 3] ; 9486 écarts : |ΔT| ≤ 5.3e-03, |Δβ| ≤ 5.7e-03, rangs [1, 2, 3]
- **PASS** `rule_R1_meeting_spacing_reads_frequency` — T lu sur l'espacement des rencontres avec li : 14.1362 (T̂ 14.1353), 21.0173 (T̂ 21.0167), 25.0089 (T̂ 25.0084)
- **PASS** `rule_R2_envelope_reads_radial_exponent` — β lu sur la croissance de l'enveloppe (x^β/log x) : 0.4993 (β̂ 0.4993), 0.4943 (β̂ 0.4943), 0.5031 (β̂ 0.5032)
- **PASS** `rule_R3_meetings_match_certified_curves` — max |Δ log x| des rencontres avec li, reconstruite contre certifiée (tolérance d'arrondi 1e-2, cohérente avec |ΔT| < 0,01) : 4.3e-04, 2.9e-03, 1.1e-03
- **PASS** `rule_R4_gap_contributions_match` — 36 écarts [11, 229] : max |Δ(contribution par écart)| reconstruite − certifiée = 1.1e-02 (tolérance 5e-2, contributions d'ordre 0,1 à 1) ; fréquence locale T̂/p de 1.285 à 0.062 par unité de x
