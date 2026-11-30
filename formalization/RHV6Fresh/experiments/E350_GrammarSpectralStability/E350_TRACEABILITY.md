# E350 — Traçabilité : propriété grammaticale → équation spectrale → résultat expérimental

| propriété grammaticale | définition / théorème Lean | équation spectrale où elle entre | résultat expérimental (E350) |
|---|---|---|---|
| écart g = p_{k+1} − p_k | `prime_gap_eq_weight_difference`, Δu = log(p_{k+1}/p_k) | bornes et pas de quadrature de P_T ; quadrature « événements premiers » = Σ g(u_k) e^{−iTu_k} Δu_k | la quadrature aux seuls écarts aliase (β̂₁ 0,33 contre 0,4996 dense) |
| magnitude a, classe c ∈ {0,2,4} | `gapClass6_*`, `primeGap_eq_magnitude_class` | aucune (P_T ne dépend que de g(u) et de [U, U+L]) | R²(D ~ transitions + magnitude) 0,003 |
| état s = p mod 6 | `GoodMod6`, `state6`, `state6_eq_iff_mod6` | restriction de la mesure Λ(p)p^{−1/2}δ_p par étiquette | parts 0,197 / 0,308 / 0,314 / 0,193 du pic T̂₁, phases ±0,26 |
| transitions τ ⟺ classes | `transitionOf_cls`, `pairTransition` | idem | projections par étiquette de même amplitude ; σ(ΔI)/⟨I⟩ 0,6–1,0 |
| verrou |#τ15 − #τ51| ≤ 1 | `ab_ba_channel_lock_abs_le_one` | définit les bornes des fenêtres « complètes » | 3520/3520 |
| retour d'état ⟺ Σ g ≡ 0 (6) ⟺ #AB = #BA | `window_return_iff_gap_sum_mod6`, `complete_window_criteria_agree` (E350) | choix des bornes de fenêtre, pas l'intégrande | marge retour / non-retour 0,0009 / 0,0011 (L≈1,78), p = 0,28 |
| cycles de pattern (mot de classes répété) | définition KVM8 | choix des bornes | marge 0,0007 à L≈1,78 (= longueur) |
| planchers p_{n+m} − p_n ≥ 3m | `primeAtRank_window_ge_three_mul`, `primeWindow_log_ge` | longueur minimale en u d'une fenêtre de m écarts | m = 128 : L_u 2,75 (x = 50) → 0,12 (x = 10⁴) |
| contacts C_k | `contactMinusAt`, `contactOffset`, `beat_window_interference_vanishes` (bornes) | bornes aux contacts ; interférence au battement | 8 contacts : 0,0012 ; battement 1–2 : 0,047 contre 0,065 (4 demi-tours) |
| positivité Λ ≥ 0 | `smoothedRemainder_linear_growth`, `normalizedSignal_projection_le_exponent_one` | ‖P_T(U, L)‖ ≤ C e^{(U+L)/2} L | seule borne démontrée ; exposant 1 |
| canal commun / différentiel χ₃ (E052/E056) | transformée exacte des états | projection de Λ(n)χ₃(n)n^{−1/2} | pics 8,03 ; 11,30 ; 15,67 ; 20,44 (L(χ₃)), 0,64 à T̂₁ contre 41,6 |
| progression d'Abel sur fenêtre | `window_abel_all_sameHeight` | aucune | — |
| synchronisation par écart D(W) = Σ_ρ d_ρ(W) | `localSynchronization` | D(W) = ΔR(W) ; décomposition D3 | R²(D ~ 5 modes) 0,63 ; télescopage 4·10⁻¹⁶ |
| identité de translation | `isolatedMode_projection_translate` | β = 1/2 + (1/H) log ratio | β̂ à 10⁻³ (mesure) ; perturbation δ lue comme δ (B5) |
| projection stable | `stableProjection_iff_onLine` | ‖P(U+H)‖ = ‖P(U)‖ ⟺ β = 1/2 | caractérisation du but ; pas une loi |
