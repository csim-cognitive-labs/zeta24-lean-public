# E184 — Retrait exact du premier membre : mécanique collective, grammaire, interaction complète, perturbations contrôlées

Script : `e184_first_removal_collective_mechanics.py` ; durée 7.6 s ; Python 3.12.3, numpy 2.5.3.
Données : 300 zéros publiés (mesures) et 5000 (queue lissée), β = 1/2, m = 1 ; premiers ≤ 10⁴ ; ψ₀ au milieu des sauts (canal brut) ; reste lissé exact (canal lissé).
Configuration ENTIÈREMENT ON : la prémisse réduite y est vide. Les perturbations du §6 sont hypothétiques : aucune n'est un vrai zéro de zêta. Rien ici ne démontre RH ni la captivité.

## 0. Objets vérifiés avant les expériences (signatures du build, portée de chaque borne)

| contrainte demandée | théorème disponible | canal / portée / statut | utilisation effective ici | raccord manquant |
|---|---|---|---|---|
| prémisse actuelle | `hGainRes : ∀ n ≥ 1, ¬ InsideField (canonicalZero 1) (canonicalZero n) → collectiveGain c R n ≤ collectiveGain c R 1` (porteurs : ligne PREMISE_CARRIERS du statut) ; `∀ i, 1 < xs i`, `0 < m` | brut normalisé ; hypothèse explicite, non dérivée ; vide aux rangs ON sous l'ancre | aucune (données ON : antécédent faux partout) | dérivation aux rangs hors du champ |
| contribution canonique, multiplicités, normalisation | `canonicalContributions xs n = m_n • normalizedSupportContribution xs (canonicalZero n)`, `normalizedPairContribution z x = pairContribution z x / √x`, `pairContribution_eq`, `canonicalContributions_apply` | brut ; démontré | c_n = −m A_n cos(T_n log x − φ_n), m = 1 | — |
| reste arithmétique utilisé | brut : `normalizedRawRemainderVector xs` (`rawRemainder = chebyshevMidpoint − rawBackground`, /√x) ; lissé : `normalizedSmoothedRemainder x = Re(smoothedRemainder x)/√x` | brut : défini, aucune borne ; lissé : défini, borne `C·x` démontrée (`smoothedRemainder_linear_growth`, x > 1) | les deux, séparément | — |
| représentation par les contributions | lissé : `smoothedCanonical_hasSum`, `normalizedSmoothedPairContribution_hasSum` (HasSum, x > 1) ; brut : `PM9aMidpointIdentity` nommée, jamais prouvée ; ordonnée formalisée (`partialRemainder_tendsto_zero`) | lissé : DÉMONTRÉE ; brut : NON | lissé vérifié numériquement (max |ε̃_5000| ci-dessous) ; brut : résidu par différence seulement | représentation brute |
| bornes disponibles | `smoothedRemainder_linear_growth` (lissé, x > 1, démontrée, C explicitée ≈ 11,35) ; `normalizedSmoothedRemainder_abs_le_sqrt` (|R̃| ≤ C√x) ; `interaction_abs_le_tail_add_residual` (tout canal, support fixé, démontrée) ; `smoothed_term_abs_le_sqrt` (|c̃_j| ≤ 2m√x/(‖ρ‖‖ρ+1‖), x ≥ 1, β ≤ 1) ; `smoothed_residual_abs_le_tsum` (|ε̃_N| ≤ Σ_{j≥N}|c̃_j|) ; `following_onLine_of_followingSum_sqrt`, `followingSum_le_budget_of_le_half` (lissé, CONDITIONNELLES à β ≤ 1/2) ; aucune borne dans le canal de comptage | voir colonne | la borne démontrée du lissé est utilisée sur x > 1 ; la queue au-delà de 5000 zéros n'est pas calculable (aucun N(T)) | borne en √x (⟺ RH) |
| fermeture depuis la domination individuelle | `riemannHypothesis_of_individual_domination` (`∀ w x, 0 < x → A_w ≤ A_{z₁}` → RH), `_onLine`, `riemannHypothesis_of_captivity_onLine`, `riemannHypothesis_of_canonical_insideField` | démontrées, axiomes standard ; hypothèse = conclusion du raccord ouvert | aucune | le raccord lui-même |
| ancre ON du premier membre | `rZeroRadialPosition (canonicalZero 1).1 = 1/2` : AUCUN terme Lean ; lien `canonicalZero_one_bottom` ; certification externe E176 (Arb, trois premiers zéros) hors Lean | non compilée | aucune (données ON) | terme Lean |

## Contrôles (identités et inégalités démontrées, vérifiées numériquement)

- PASS — c_n(x) = −m A_n cos(T_n log x − φ_n) = −2m Re(x^ρ/ρ)/√x (300 membres × 300 premiers) : écart < 1e-12
- PASS — c̃_n(x) = 2Re(−m x^ρ/(ρ(ρ+1)))/√x = Re(facteur −m/(ρ+1) × Tour brute)·2/√x (normalizedSmoothedPairContribution_eq) : identité membre par membre
- PASS — représentation ACQUISE du canal lissé vérifiée numériquement : |R̃ − Σ_{300}| et |R̃ − Σ_{5000}| sur 4000 points de [2,5, 10⁴] : max |ε̃_300| = 3.78e-04, max |ε̃_5000| = 3.70e-05 (résidus calculés par DIFFÉRENCE)
- PASS — borne DÉMONTRÉE du canal lissé |R̃(x)| ≤ C√x avec la constante de la preuve compilée explicitée (C = log 4 + 4 + 1/2 + log 2π + |ζ'/ζ(−1)| + π²/6) : C = 11.354 ; max |R̃| observé 0.0208 ; la borne démontrée tient avec un facteur ≥ 946 : elle ne contraint pas les marges à cette échelle
- PASS — |ε̃_300(x)| ≤ √x · Σ_{300<j≤5000} 2/(|ρ_j||ρ_j+1|) sur les 4000 points (cohérence de la borne démontrée, part calculable) : la queue au-delà de 5000 ne peut qu'augmenter la borne
- PASS — R̃ = c̃_1 + S̃_300 + ε̃_300 exactement (identité de retrait, résidu conservé) : first_removed_eq_tail_add_residual
- PASS — intervalle signé sous la borne DÉMONTRÉE : −B − c̃_1 ≤ S̃ ≤ B − c̃_1 partout ; marges haute + basse = 2B (signed_margins_sum) : marge min haute 17.94, basse 17.96 (échelle C√x ≫ données)
- PASS — extrema de c_n = contacts authentiques C_{n,k} (|c_n(C_{n,k})| = m A_n(C_{n,k}), abs_normalizedPairContribution_at_contact) : contacts des membres 1, 38, …
- PASS — [brut] contacts (30 membres complets + 270 sous-échantillonnés) (17641 points) : R = c_1 + S_300 + ε_300 (résidu par différence, aucune borne démontrée dans ce canal) : identité
- PASS — [brut] premiers ≤ 10⁴ (milieu des sauts) (1229 points) : R = c_1 + S_300 + ε_300 (résidu par différence, aucune borne démontrée dans ce canal) : identité
- PASS — [brut] puissances de premiers (milieu des sauts) (51 points) : R = c_1 + S_300 + ε_300 (résidu par différence, aucune borne démontrée dans ce canal) : identité
- PASS — [brut] grille logarithmique 4000 (4000 points) : R = c_1 + S_300 + ε_300 (résidu par différence, aucune borne démontrée dans ce canal) : identité
- PASS — [brut] trois conventions de saut aux puissances de premiers : ψ(q⁻), ψ₀(q) (milieu, convention du build), ψ(q) ; la différence entre côtés vaut Λ(q)/√q exactement : identité
- PASS — chaînes de 3 dans S (rangs ≥ 2) : chaque pas de hauteur > 0 (vérification explicite) : 297 chaînes
- PASS — chaînes de 4 dans S (rangs ≥ 2) : chaque pas de hauteur > 0 (vérification explicite) : 296 chaînes
- PASS — chaînes de 10 dans S (rangs ≥ 2) : chaque pas de hauteur > 0 (vérification explicite) : 290 chaînes
- PASS — chaînes de 12 dans S (rangs ≥ 2) : chaque pas de hauteur > 0 (vérification explicite) : 288 chaînes
- PASS — g_r = 6M_r + a_r, a_r ∈ {0, 2, 4} pour tout premier p_r > 3 (primeGap_eq_magnitude_class, eventClass_mem) : 1248 événements
- PASS — L_r ≥ log(1 + plancher(a_r)/p_r) (primeGapLogRatio_ge_classFloor) sur tous les événements p_r > 3 : plancher 6 / 2 / 4
- PASS — fenêtre 12 : Σ_r (T_n − T_j) L_r = (T_n − T_j) log(p_fin/p_début) exactement ; Σ|ΔΘ_n − ΔΘ_j| ≥ |T_n − T_j| Σ log(1 + plancher/p_r) ; Σ(ΔΘ_n + ΔΘ_j) ≥ (T_n + T_j) Σ log(1 + plancher/p_r) (planchers compilés) : 168 fenêtres, paires (2,1) et (10,1)
- PASS — fenêtre 24 : Σ_r (T_n − T_j) L_r = (T_n − T_j) log(p_fin/p_début) exactement ; Σ|ΔΘ_n − ΔΘ_j| ≥ |T_n − T_j| Σ log(1 + plancher/p_r) ; Σ(ΔΘ_n + ΔΘ_j) ≥ (T_n + T_j) Σ log(1 + plancher/p_r) (planchers compilés) : 84 fenêtres, paires (2,1) et (10,1)
- PASS — fenêtre 36 : Σ_r (T_n − T_j) L_r = (T_n − T_j) log(p_fin/p_début) exactement ; Σ|ΔΘ_n − ΔΘ_j| ≥ |T_n − T_j| Σ log(1 + plancher/p_r) ; Σ(ΔΘ_n + ΔΘ_j) ≥ (T_n + T_j) Σ log(1 + plancher/p_r) (planchers compilés) : 56 fenêtres, paires (2,1) et (10,1)
- PASS — hauteurs égales : aucune paire T_n = T_j parmi les 300 zéros publiés (min ΔT > 0) ; le cas compilé normalizedPairContribution_mul_sameHeight est testé sur un DOUBLON SYNTHÉTIQUE (hypothétique) : min ΔT = 0.4182
- PASS — [synthétique] à hauteur égale, c_z c_w = A_zA_w/2 [cos(φ_z − φ_w) + cos(2T u − (φ_z + φ_w))] : terme CONSTANT cos(φ_z − φ_w), la phase de différence n'avance pas (normalizedPairContribution_mul_sameHeight) : terme constant = 0.7648 × A²/2 ; moyenne du produit sur 300 premiers 0.00727 contre constante 0.00765
- PASS — support 16 : D_n = E_n + 2I_n ; D_n ≤ D_1 ⟺ (E_n − D_1)/2 ≤ −I_n (masked_gain_iff_interaction) sur 300 rangs : identité et équivalence
- PASS — support 16 : compensation nécessaire (E_n − D_1)/2 ≤ majoration acquise Σ_{n<j≤300}|⟨c_j,c_n⟩| + ‖r_300‖‖c_n‖ à tout rang masqué (masked_exceedance_le_acquired_bound) : 300/300 rangs masqués (D_n ≤ D_1)
- PASS — support 16 : Σ_{a≤n≤b} 2I_n = ‖r_{a−1}‖² − ‖r_b‖² − Σ E_n sur toutes les chaînes (chain_interaction_telescope) : identité
- PASS — support 100 : D_n = E_n + 2I_n ; D_n ≤ D_1 ⟺ (E_n − D_1)/2 ≤ −I_n (masked_gain_iff_interaction) sur 300 rangs : identité et équivalence
- PASS — support 100 : compensation nécessaire (E_n − D_1)/2 ≤ majoration acquise Σ_{n<j≤300}|⟨c_j,c_n⟩| + ‖r_300‖‖c_n‖ à tout rang masqué (masked_exceedance_le_acquired_bound) : 300/300 rangs masqués (D_n ≤ D_1)
- PASS — support 100 : Σ_{a≤n≤b} 2I_n = ‖r_{a−1}‖² − ‖r_b‖² − Σ E_n sur toutes les chaînes (chain_interaction_telescope) : identité
- PASS — support 300 : D_n = E_n + 2I_n ; D_n ≤ D_1 ⟺ (E_n − D_1)/2 ≤ −I_n (masked_gain_iff_interaction) sur 300 rangs : identité et équivalence
- PASS — support 300 : compensation nécessaire (E_n − D_1)/2 ≤ majoration acquise Σ_{n<j≤300}|⟨c_j,c_n⟩| + ‖r_300‖‖c_n‖ à tout rang masqué (masked_exceedance_le_acquired_bound) : 300/300 rangs masqués (D_n ≤ D_1)
- PASS — support 300 : Σ_{a≤n≤b} 2I_n = ‖r_{a−1}‖² − ‖r_b‖² − Σ E_n sur toutes les chaînes (chain_interaction_telescope) : identité
- PASS — support 1229 : D_n = E_n + 2I_n ; D_n ≤ D_1 ⟺ (E_n − D_1)/2 ≤ −I_n (masked_gain_iff_interaction) sur 300 rangs : identité et équivalence
- PASS — support 1229 : compensation nécessaire (E_n − D_1)/2 ≤ majoration acquise Σ_{n<j≤300}|⟨c_j,c_n⟩| + ‖r_300‖‖c_n‖ à tout rang masqué (masked_exceedance_le_acquired_bound) : 300/300 rangs masqués (D_n ≤ D_1)
- PASS — support 1229 : Σ_{a≤n≤b} 2I_n = ‖r_{a−1}‖² − ‖r_b‖² − Σ E_n sur toutes les chaînes (chain_interaction_telescope) : identité
- PASS — support 300 : I_n = interne + externe + résidu pour toutes les chaînes de 3 (interaction_eq_chain_add_external_add_residual) : 891 lignes
- PASS — support 300 : I_n = interne + externe + résidu pour toutes les chaînes de 4 (interaction_eq_chain_add_external_add_residual) : 1184 lignes
- PASS — support 300 : I_n = interne + externe + résidu pour toutes les chaînes de 10 (interaction_eq_chain_add_external_add_residual) : 2900 lignes
- PASS — support 300 : I_n = interne + externe + résidu pour toutes les chaînes de 12 (interaction_eq_chain_add_external_add_residual) : 3456 lignes
- PASS — perturbation (deux membres DISTINCTS insérés, rangs décalés de deux) : identités compilées de la section 22 vérifiées numériquement — r'_{k+2} = r_k − Δ, I'_{k+2} = I_k − ⟨Δ,c_k⟩, D'_{k+2} = D_k − 2⟨Δ,c_k⟩, D'_1 invariant, D'_p + D'_{p+1} = ‖r_{p−1}‖² − ‖r_{p−1} − Δ‖², r'_{N+2} = r_N − Δ (insertTwo_*, à 1e−9) : 200 = 50 perturbations × 4 supports
- PASS — perturbation : rang central des chaînes corrigé (L = 3 : a + 1 ; L = 4 : a + 1) et insertion aux rangs p = j + 1 (bas), p + 1 (haut), ordre lexicographique hauteur puis position radiale : 50 perturbations

## Mesures (observations ; aucun seuil posé ; aucune impossibilité universelle)

- PASS — mesure : borne démontrée de la queue lissée, part calculable Σ_{300<j≤5000} 2/(|ρ_j||ρ_j+1|) et résidu observé |ε̃_300|/√x : Σ_{300<j≤5000} = 2.745e-03 (×√x) ; observé max |ε̃_300|/√x = 1.80e-04 ≤ borne calculable ; la part au-delà de 5000 zéros n'est PAS calculable dans le build (aucun théorème de comptage N(T))
- PASS — mesure : intervalle signé sous l'ENVELOPPE NUMÉRIQUE de grille B_grid = max|R̃| sur 4000 points (observation, non démontrée) : marges min haute / basse, point de marge minimale : B_grid = 0.0208 ; marge min haute 0.0025, basse 0.0000 ; marge minimale en x = 3.00 ; sur la grille S̃ ∈ [−B−c̃_1, B−c̃_1] par construction (cohérence, pas preuve)
- PASS — mesure : raffinement adaptatif (2000 points) autour de la marge minimale lissée : un maximum échantillonné n'est PAS un supremum : [2.98, 3.02] : marges min sous B_grid haute 0.03938, basse -0.00007 (négative : le raffinement dépasse l'enveloppe de grille de 6.8e-05) ; enveloppe réévaluée B_ref = 0.02086 ; |c̃_1| médian 0.0099, |S̃| médian 0.0100
- PASS — mesure : part du premier membre dans le canal lissé : médiane |c̃_1|/|R̃|, fraction des points où |S̃| > |c̃_1| : 0.868 ; |S̃| > |c̃_1| sur 0.276 des points ; compensation c̃_1 contre S̃ (signes opposés) sur 0.491 des points
- PASS — mesure : [brut] contacts (30 membres complets + 270 sous-échantillonnés) : médiane |ε_300|/|R| , max |ε_300| , médiane |c_1|/|R| , fraction |S| > |c_1| : 0.108 ; 0.3586 ; 0.569 ; 0.640
- PASS — mesure : [brut] premiers ≤ 10⁴ (milieu des sauts) : médiane |ε_300|/|R| , max |ε_300| , médiane |c_1|/|R| , fraction |S| > |c_1| : 0.197 ; 0.1433 ; 0.617 ; 0.628
- PASS — mesure : [brut] puissances de premiers (milieu des sauts) : médiane |ε_300|/|R| , max |ε_300| , médiane |c_1|/|R| , fraction |S| > |c_1| : 0.108 ; 0.1005 ; 0.763 ; 0.588
- PASS — mesure : [brut] grille logarithmique 4000 : médiane |ε_300|/|R| , max |ε_300| , médiane |c_1|/|R| , fraction |S| > |c_1| : 0.109 ; 0.3307 ; 0.572 ; 0.640
- PASS — mesure : [brut] résidu ε_300 selon la convention (médiane |ε|) : gauche / milieu / droite : 0.0750 / 0.0266 / 0.0735 ; le milieu minimise le résidu (lecture de la convention, pas une borne)
- PASS — mesure : chaînes de 3 — compensation interne |Σ c_j|/Σ|c_j| sur la grille (médiane des médianes, min, max) ; part de S expliquée par la chaîne (médiane, max) : 0.434, 0.304, 0.513 ; 0.0015, 0.2854 ; rétrécissement W_a − W_b min 0.00002, atténuation A_b/A_a min 0.6911
- PASS — mesure : chaînes de 4 — compensation interne |Σ c_j|/Σ|c_j| sur la grille (médiane des médianes, min, max) ; part de S expliquée par la chaîne (médiane, max) : 0.385, 0.243, 0.447 ; 0.0021, 0.3333 ; rétrécissement W_a − W_b min 0.00003, atténuation A_b/A_a min 0.6384
- PASS — mesure : chaînes de 10 — compensation interne |Σ c_j|/Σ|c_j| sur la grille (médiane des médianes, min, max) ; part de S expliquée par la chaîne (médiane, max) : 0.228, 0.172, 0.267 ; 0.0052, 0.5063 ; rétrécissement W_a − W_b min 0.00013, atténuation A_b/A_a min 0.3970
- PASS — mesure : chaînes de 12 — compensation interne |Σ c_j|/Σ|c_j| sur la grille (médiane des médianes, min, max) ; part de S expliquée par la chaîne (médiane, max) : 0.207, 0.164, 0.245 ; 0.0062, 0.5443 ; rétrécissement W_a − W_b min 0.00015, atténuation A_b/A_a min 0.3543
- PASS — mesure : fenêtres de 12 événements premiers (203 fenêtres) : ‖S‖/‖c_1‖ médiane, ‖ε_300‖/‖S‖ médiane : 1.728 ; 0.248
- PASS — mesure : fenêtres de 24 événements premiers (101 fenêtres) : ‖S‖/‖c_1‖ médiane, ‖ε_300‖/‖S‖ médiane : 1.736 ; 0.249
- PASS — mesure : fenêtres de 36 événements premiers (67 fenêtres) : ‖S‖/‖c_1‖ médiane, ‖ε_300‖/‖S‖ médiane : 1.667 ; 0.238
- PASS — mesure : fenêtre 12 — cellules de différence parcourues (min/méd/max) contre annulation mesurée |Σcos|/Σ|cos| : différence (méd), somme (méd), produit (méd) ; plancher grammatical réalisé/plancher (méd) : 0.02/0.18/25.42 ; 1.000, 1.000, 0.984 ; 1.92 — la grammaire fixe le plancher de la sollicitation, elle ne borne pas la somme oscillante ; une annulation proche de 1 = PEU de compensation dans ces données, aucune impossibilité
- PASS — mesure : fenêtre 24 — cellules de différence parcourues (min/méd/max) contre annulation mesurée |Σcos|/Σ|cos| : différence (méd), somme (méd), produit (méd) ; plancher grammatical réalisé/plancher (méd) : 0.06/0.38/34.32 ; 1.000, 0.628, 0.758 ; 1.94 — la grammaire fixe le plancher de la sollicitation, elle ne borne pas la somme oscillante ; une annulation proche de 1 = PEU de compensation dans ces données, aucune impossibilité
- PASS — mesure : fenêtre 36 — cellules de différence parcourues (min/méd/max) contre annulation mesurée |Σcos|/Σ|cos| : différence (méd), somme (méd), produit (méd) ; plancher grammatical réalisé/plancher (méd) : 0.09/0.57/39.80 ; 0.924, 0.419, 0.594 ; 2.00 — la grammaire fixe le plancher de la sollicitation, elle ne borne pas la somme oscillante ; une annulation proche de 1 = PEU de compensation dans ces données, aucune impossibilité
- PASS — mesure : support 16 — rangs avec E_n > D_1 (compensation nécessaire > 0) ; rapport nécessaire/acquis (max sur ces rangs) ; ‖r_300‖ ; part résidu dans l'acquis (médiane) : 1/300 ; 0.042 ; 0.0164 ; 0.039 — l'inégalité à démontrer pour exclure un masquage hors du champ est l'inverse strict : Σ|⟨c_j,c_n⟩| + ‖r_N‖‖c_n‖ < (E_n − D_1)/2 ; aucune borne compilée ne la fournit
- PASS — mesure : support 100 — rangs avec E_n > D_1 (compensation nécessaire > 0) ; rapport nécessaire/acquis (max sur ces rangs) ; ‖r_300‖ ; part résidu dans l'acquis (médiane) : 1/300 ; 0.057 ; 0.1728 ; 0.310 — l'inégalité à démontrer pour exclure un masquage hors du champ est l'inverse strict : Σ|⟨c_j,c_n⟩| + ‖r_N‖‖c_n‖ < (E_n − D_1)/2 ; aucune borne compilée ne la fournit
- PASS — mesure : support 300 — rangs avec E_n > D_1 (compensation nécessaire > 0) ; rapport nécessaire/acquis (max sur ces rangs) ; ‖r_300‖ ; part résidu dans l'acquis (médiane) : 0/300 ; nan ; 0.4645 ; 0.554 — l'inégalité à démontrer pour exclure un masquage hors du champ est l'inverse strict : Σ|⟨c_j,c_n⟩| + ‖r_N‖‖c_n‖ < (E_n − D_1)/2 ; aucune borne compilée ne la fournit
- PASS — mesure : support 1229 — rangs avec E_n > D_1 (compensation nécessaire > 0) ; rapport nécessaire/acquis (max sur ces rangs) ; ‖r_300‖ ; part résidu dans l'acquis (médiane) : 0/300 ; nan ; 1.4739 ; 0.769 — l'inégalité à démontrer pour exclure un masquage hors du champ est l'inverse strict : Σ|⟨c_j,c_n⟩| + ‖r_N‖‖c_n‖ < (E_n − D_1)/2 ; aucune borne compilée ne la fournit
- PASS — mesure : [hypothétique] support 16 — membre HAUT inséré (rang p+1) : D'_{p+1} > D'_1 (prémisse au miroir violée SUR CE SUPPORT) : 0/50 ; membre bas : 0/50 ; E'_{p+1} > D_1 : 4/50 ; D'_{p+1} < 0 : 50/50 ; coût du masquage au rang haut violé : 0/50 ; rangs ultérieurs k ≥ p dont le masquage D'_{k+2} ≤ D'_1 est violé : 0/11330 ; points au-delà de l'horizon du membre haut : min 0, max 12 : aucune violation de D'_{p+1} ≤ D'_1 au rang haut inséré : son gain est négatif (il dégrade la reconstruction) ; la prémisse seule ne lit pas la sortie du champ, le défaut de reconstruction Δ la lit (résidu r'_{N+2} = r_N − Δ) ; résultat sur ce support, aucune impossibilité universelle
- PASS — mesure : [hypothétique] support 16 — défaut de reconstruction ‖Δ‖/‖r_300‖ (min/méd/max) ; ‖r'_302‖/‖r_300‖ (méd/max) ; compensation requise ‖K‖/max‖c_k‖ (méd) ; résidu de projection de K = −Δ sur les 300 vrais membres (méd/min) : 1.767/5.555/29.082 ; 5.221/28.899 ; 0.246 ; 0.000/0.000 — sur un support de ≤ 300 points la projection sur 300 membres est exacte ou quasi exacte par comptage : non informative
- PASS — mesure : [hypothétique] support 100 — membre HAUT inséré (rang p+1) : D'_{p+1} > D'_1 (prémisse au miroir violée SUR CE SUPPORT) : 0/50 ; membre bas : 0/50 ; E'_{p+1} > D_1 : 6/50 ; D'_{p+1} < 0 : 50/50 ; coût du masquage au rang haut violé : 0/50 ; rangs ultérieurs k ≥ p dont le masquage D'_{k+2} ≤ D'_1 est violé : 2/11330 ; points au-delà de l'horizon du membre haut : min 0, max 96 : aucune violation de D'_{p+1} ≤ D'_1 au rang haut inséré : son gain est négatif (il dégrade la reconstruction) ; la prémisse seule ne lit pas la sortie du champ, le défaut de reconstruction Δ la lit (résidu r'_{N+2} = r_N − Δ) ; résultat sur ce support, aucune impossibilité universelle
- PASS — mesure : [hypothétique] support 100 — défaut de reconstruction ‖Δ‖/‖r_300‖ (min/méd/max) ; ‖r'_302‖/‖r_300‖ (méd/max) ; compensation requise ‖K‖/max‖c_k‖ (méd) ; résidu de projection de K = −Δ sur les 300 vrais membres (méd/min) : 0.390/1.625/15.459 ; 1.948/15.435 ; 0.285 ; 0.000/0.000 — sur un support de ≤ 300 points la projection sur 300 membres est exacte ou quasi exacte par comptage : non informative
- PASS — mesure : [hypothétique] support 300 — membre HAUT inséré (rang p+1) : D'_{p+1} > D'_1 (prémisse au miroir violée SUR CE SUPPORT) : 0/50 ; membre bas : 0/50 ; E'_{p+1} > D_1 : 6/50 ; D'_{p+1} < 0 : 50/50 ; coût du masquage au rang haut violé : 0/50 ; rangs ultérieurs k ≥ p dont le masquage D'_{k+2} ≤ D'_1 est violé : 0/11330 ; points au-delà de l'horizon du membre haut : min 0, max 296 : aucune violation de D'_{p+1} ≤ D'_1 au rang haut inséré : son gain est négatif (il dégrade la reconstruction) ; la prémisse seule ne lit pas la sortie du champ, le défaut de reconstruction Δ la lit (résidu r'_{N+2} = r_N − Δ) ; résultat sur ce support, aucune impossibilité universelle
- PASS — mesure : [hypothétique] support 300 — défaut de reconstruction ‖Δ‖/‖r_300‖ (min/méd/max) ; ‖r'_302‖/‖r_300‖ (méd/max) ; compensation requise ‖K‖/max‖c_k‖ (méd) ; résidu de projection de K = −Δ sur les 300 vrais membres (méd/min) : 0.264/1.453/14.424 ; 1.726/14.460 ; 0.399 ; 0.000/0.000 — sur un support de ≤ 300 points la projection sur 300 membres est exacte ou quasi exacte par comptage : non informative
- PASS — mesure : [hypothétique] support 1229 — membre HAUT inséré (rang p+1) : D'_{p+1} > D'_1 (prémisse au miroir violée SUR CE SUPPORT) : 0/50 ; membre bas : 0/50 ; E'_{p+1} > D_1 : 12/50 ; D'_{p+1} < 0 : 50/50 ; coût du masquage au rang haut violé : 0/50 ; rangs ultérieurs k ≥ p dont le masquage D'_{k+2} ≤ D'_1 est violé : 0/11330 ; points au-delà de l'horizon du membre haut : min 0, max 1225 : aucune violation de D'_{p+1} ≤ D'_1 au rang haut inséré : son gain est négatif (il dégrade la reconstruction) ; la prémisse seule ne lit pas la sortie du champ, le défaut de reconstruction Δ la lit (résidu r'_{N+2} = r_N − Δ) ; résultat sur ce support, aucune impossibilité universelle
- PASS — mesure : [hypothétique] support 1229 — défaut de reconstruction ‖Δ‖/‖r_300‖ (min/méd/max) ; ‖r'_302‖/‖r_300‖ (méd/max) ; compensation requise ‖K‖/max‖c_k‖ (méd) ; résidu de projection de K = −Δ sur les 300 vrais membres (méd/min) : 0.172/1.241/14.594 ; 1.590/14.628 ; 0.526 ; 0.666/0.310 — sur 1229 points une repondération des 300 vrais membres ne fournit pas K (résidu de projection > 0) ; une reconstruction libre du résidu n'est pas admise ; aucun vrai zéro n'est perturbé ici
- PASS — mesure : [hypothétique] fenêtres de 12 événements, paire insérée après le membre 11 à d = 0,1 : défaut ‖Δ‖ par fenêtre / résidu ε_300 par fenêtre (méd, max) ; croissance du défaut avec la position (dernière/première fenêtre) : 1.76, 14.08 ; 1.15 (le membre haut croît comme x^{d}, le membre bas décroît comme x^{−d} ; le rapport mesuré est une lecture de position radiale sur ces fenêtres, pas une loi ni une interdiction)
- PASS — mesure : [hypothétique] fenêtres de 24 événements, paire insérée après le membre 11 à d = 0,1 : défaut ‖Δ‖ par fenêtre / résidu ε_300 par fenêtre (méd, max) ; croissance du défaut avec la position (dernière/première fenêtre) : 1.68, 7.89 ; 0.91 (le membre haut croît comme x^{d}, le membre bas décroît comme x^{−d} ; le rapport mesuré est une lecture de position radiale sur ces fenêtres, pas une loi ni une interdiction)
- PASS — mesure : [hypothétique] fenêtres de 36 événements, paire insérée après le membre 11 à d = 0,1 : défaut ‖Δ‖ par fenêtre / résidu ε_300 par fenêtre (méd, max) ; croissance du défaut avec la position (dernière/première fenêtre) : 1.75, 5.82 ; 0.91 (le membre haut croît comme x^{d}, le membre bas décroît comme x^{−d} ; le rapport mesuré est une lecture de position radiale sur ces fenêtres, pas une loi ni une interdiction)

## 1. Chaînes dans S = R − c_1 (canal brut, grille logarithmique) : compensation interne et part de S

| L | chaînes | |Σc_j|/Σ|c_j| (méd / min / max) | part de S expliquée (méd / max) | W_a − W_b min | A_b/A_a min |
|---|---|---|---|---|---|
| 3 | 297 | 0.434 / 0.304 / 0.513 | 0.0015 / 0.2854 | 0.00002 | 0.6911 |
| 4 | 296 | 0.385 / 0.243 / 0.447 | 0.0021 / 0.3333 | 0.00003 | 0.6384 |
| 10 | 290 | 0.228 / 0.172 / 0.267 | 0.0052 / 0.5063 | 0.00013 | 0.3970 |
| 12 | 288 | 0.207 / 0.164 / 0.245 | 0.0062 / 0.5443 | 0.00015 | 0.3543 |

Lecture : un rapport proche de 1 indique PEU de compensation interne à la chaîne sur ces points ; une chaîne explique une part faible de S ; rétrécissement et atténuation
télescopent (lecture de hauteur). Aucune borne séparée des compensations n'en découle.

## 2. Coût du masquage : compensation nécessaire contre majoration acquise

| support | D_1 | rangs E_n > D_1 | ‖r_300‖ | max nécessaire/acquis (rangs E_n > D_1) | part résidu dans l'acquis (méd) |
|---|---|---|---|---|---|
| 16 | 0.08528 | 1 | 0.0164 | 0.042 | 0.039 |
| 100 | 0.81072 | 1 | 0.1728 | 0.057 | 0.310 |
| 300 | 3.59704 | 0 | 0.4645 | nan | 0.554 |
| 1229 | 13.37654 | 0 | 1.4739 | nan | 0.769 |

Démontré (section 20) : à tout rang masqué, (E_n − D_1)/2 ≤ Σ_{n<j≤N}|⟨c_j,c_n⟩| + ‖r_N‖‖c_n‖. L'inégalité EXACTE encore nécessaire pour interdire le masquage d'un
membre hors du champ est l'inverse strict : Σ_{n<j≤N}|⟨c_j,c_n⟩| + ‖r_N‖‖c_n‖ < (E_n − D_1)/2, c'est-à-dire une majoration des sommes oscillantes de phase et du
résidu plus petite que la compensation requise ; elle doit contrôler les termes Σ_i (A_nA_j/2)(x_i)[cos((T_n−T_j)u_i − Δφ) + cos((T_n+T_j)u_i − Σφ)] et ‖r_N‖. Aucune borne compilée ne la fournit.

## 3. Perturbations contrôlées, CORRIGÉES (HYPOTHÉTIQUES ; paire miroir β = 1/2 ± d INSÉRÉE comme DEUX MEMBRES DISTINCTS aux rangs p = j + 1 (bas) et p + 1 (haut), hauteur (T_j + T_{j+1})/2, reste exact conservé, rangs ≥ p décalés de deux ; m = 1)

Correction de l'auteur (2026-10-08) : l'ancienne version regroupait la paire en une seule contribution remplaçant le membre j et prenait pour milieu de la chaîne de 3 son premier membre. Les identités compilées de la section 22 (`insertTwo_*`) sont vérifiées numériquement sur chaque perturbation et chaque support.

| a | L | j | p | d | horizon du membre haut (‖ρ_haut‖/‖ρ_1‖)^{1/d} | support | points > horizon | D'_p − D'_1 (bas) | D'_{p+1} − D'_1 (haut) | E'_{p+1} − D_1 | −I'_{p+1} | prémisse violée au rang haut | rangs ultérieurs masquage violé | coût masquage tenu | ‖Δ‖/‖r_300‖ | ‖r'_302‖/‖r_300‖ | résidu projection K |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 2 | 3 | 3 | 4 | 0.02 | 4.11e+14 | 16 | 0 | -0.0931 | -0.1530 | -0.0536 | +0.0497 | non | 0/297 | oui | 20.586 | 20.421 | 0.000 |
| 2 | 3 | 3 | 4 | 0.02 | 4.11e+14 | 300 | 0 | -3.8702 | -5.7200 | -2.5914 | +1.5643 | non | 0/297 | oui | 3.827 | 3.954 | 0.000 |
| 2 | 3 | 3 | 4 | 0.02 | 4.11e+14 | 1229 | 0 | -15.9685 | -24.3717 | -9.0705 | +7.6506 | non | 0/297 | oui | 2.428 | 2.625 | 0.894 |
| 2 | 3 | 3 | 4 | 0.05 | 7.01e+05 | 16 | 0 | -0.0913 | -0.1561 | -0.0479 | +0.0541 | non | 0/297 | oui | 20.763 | 20.598 | 0.000 |
| 2 | 3 | 3 | 4 | 0.05 | 7.01e+05 | 300 | 0 | -3.7428 | -6.0971 | -2.1103 | +1.9934 | non | 0/297 | oui | 3.999 | 4.121 | 0.000 |
| 2 | 3 | 3 | 4 | 0.05 | 7.01e+05 | 1229 | 0 | -15.0405 | -27.1945 | -6.3679 | +10.4133 | non | 0/297 | oui | 2.597 | 2.782 | 0.895 |
| 2 | 3 | 3 | 4 | 0.1 | 838 | 16 | 0 | -0.0892 | -0.1632 | -0.0357 | +0.0638 | non | 0/297 | oui | 21.404 | 21.237 | 0.000 |
| 2 | 3 | 3 | 4 | 0.1 | 838 | 300 | 155 | -3.6316 | -7.2535 | -0.7214 | +3.2661 | non | 0/297 | oui | 4.642 | 4.748 | 0.000 |
| 2 | 3 | 3 | 4 | 0.1 | 838 | 1229 | 1084 | -14.1927 | -36.3741 | +2.5393 | +19.4567 | non | 0/297 | oui | 3.240 | 3.390 | 0.895 |
| 2 | 3 | 3 | 4 | 0.2 | 29 | 16 | 7 | -0.0870 | -0.1892 | +0.0039 | +0.0965 | non | 0/297 | oui | 24.105 | 23.931 | 0.000 |
| 2 | 3 | 3 | 4 | 0.2 | 29 | 300 | 291 | -3.5724 | -14.5876 | +7.4249 | +11.0063 | non | 0/297 | oui | 7.655 | 7.720 | 0.000 |
| 2 | 3 | 3 | 4 | 0.2 | 29 | 1229 | 1220 | -13.5960 | -105.5858 | +70.7811 | +88.1834 | non | 0/297 | oui | 6.456 | 6.532 | 0.896 |
| 2 | 3 | 3 | 4 | 0.3 | 9.43 | 16 | 12 | -0.0862 | -0.2444 | +0.0788 | +0.1616 | non | 0/297 | oui | 29.082 | 28.899 | 0.000 |
| 2 | 3 | 3 | 4 | 0.3 | 9.43 | 300 | 296 | -3.5740 | -45.2003 | +39.7119 | +42.4561 | non | 0/297 | oui | 14.424 | 14.460 | 0.000 |
| 2 | 3 | 3 | 4 | 0.3 | 9.43 | 1229 | 1225 | -13.4452 | -479.8819 | +443.0699 | +461.4759 | non | 0/297 | oui | 14.594 | 14.628 | 0.895 |
| 10 | 3 | 11 | 12 | 0.02 | 2.38e+29 | 16 | 0 | -0.0987 | -0.1209 | -0.0746 | +0.0231 | non | 0/289 | oui | 11.847 | 11.296 | 0.000 |
| 10 | 3 | 11 | 12 | 0.02 | 2.38e+29 | 300 | 0 | -3.6443 | -4.0926 | -3.3476 | +0.3725 | non | 0/289 | oui | 1.907 | 2.146 | 0.000 |
| 10 | 3 | 11 | 12 | 0.02 | 2.38e+29 | 1229 | 0 | -14.6141 | -17.0661 | -12.2500 | +2.4081 | non | 0/289 | oui | 1.241 | 1.598 | 0.808 |
| 10 | 3 | 11 | 12 | 0.05 | 5.63e+11 | 16 | 0 | -0.0966 | -0.1240 | -0.0724 | +0.0258 | non | 0/289 | oui | 11.973 | 11.420 | 0.000 |
| 10 | 3 | 11 | 12 | 0.05 | 5.63e+11 | 300 | 0 | -3.6186 | -4.1750 | -3.2286 | +0.4732 | non | 0/289 | oui | 1.992 | 2.222 | 0.000 |
| 10 | 3 | 11 | 12 | 0.05 | 5.63e+11 | 1229 | 0 | -14.2341 | -18.0708 | -11.5404 | +3.2652 | non | 0/289 | oui | 1.328 | 1.666 | 0.805 |
| 10 | 3 | 11 | 12 | 0.1 | 7.5e+05 | 16 | 0 | -0.0938 | -0.1306 | -0.0676 | +0.0315 | non | 0/289 | oui | 12.425 | 11.868 | 0.000 |
| 10 | 3 | 11 | 12 | 0.1 | 7.5e+05 | 300 | 0 | -3.5977 | -4.4355 | -2.8851 | +0.7752 | non | 0/289 | oui | 2.311 | 2.512 | 0.000 |
| 10 | 3 | 11 | 12 | 0.1 | 7.5e+05 | 1229 | 0 | -13.8544 | -21.1265 | -9.1974 | +5.9646 | non | 0/289 | oui | 1.659 | 1.941 | 0.795 |
| 10 | 3 | 11 | 12 | 0.2 | 866 | 16 | 0 | -0.0901 | -0.1513 | -0.0518 | +0.0497 | non | 0/289 | oui | 14.315 | 13.747 | 0.000 |
| 10 | 3 | 11 | 12 | 0.2 | 866 | 300 | 150 | -3.5896 | -6.1535 | -0.8703 | +2.6416 | non | 0/289 | oui | 3.808 | 3.932 | 0.000 |
| 10 | 3 | 11 | 12 | 0.2 | 866 | 1229 | 1079 | -13.5379 | -42.0376 | +8.8125 | +25.4250 | non | 0/289 | oui | 3.314 | 3.467 | 0.768 |
| 10 | 3 | 11 | 12 | 0.3 | 90.9 | 16 | 0 | -0.0880 | -0.1893 | -0.0209 | +0.0842 | non | 0/289 | oui | 17.756 | 17.175 | 0.000 |
| 10 | 3 | 11 | 12 | 0.3 | 90.9 | 300 | 276 | -3.5920 | -13.5241 | +7.1267 | +10.3254 | non | 0/289 | oui | 7.178 | 7.244 | 0.000 |
| 10 | 3 | 11 | 12 | 0.3 | 90.9 | 1229 | 1205 | -13.4355 | -147.8423 | +107.4028 | +127.6226 | non | 0/289 | oui | 7.507 | 7.579 | 0.741 |
| 100 | 3 | 101 | 102 | 0.02 | 2.3e+61 | 16 | 0 | -0.0860 | -0.0873 | -0.0846 | +0.0013 | non | 0/199 | oui | 2.935 | 2.821 | 0.000 |
| 100 | 3 | 101 | 102 | 0.02 | 2.3e+61 | 300 | 0 | -3.5957 | -3.6181 | -3.5839 | +0.0171 | non | 0/199 | oui | 0.437 | 1.088 | 0.000 |
| 100 | 3 | 101 | 102 | 0.02 | 2.3e+61 | 1229 | 0 | -13.3653 | -13.4635 | -13.3168 | +0.0733 | non | 0/199 | oui | 0.286 | 1.038 | 0.514 |
| 100 | 3 | 101 | 102 | 0.05 | 3.5e+24 | 16 | 0 | -0.0859 | -0.0874 | -0.0845 | +0.0015 | non | 0/199 | oui | 2.962 | 2.846 | 0.000 |
| 100 | 3 | 101 | 102 | 0.05 | 3.5e+24 | 300 | 0 | -3.5951 | -3.6214 | -3.5776 | +0.0219 | non | 0/199 | oui | 0.457 | 1.096 | 0.000 |
| 100 | 3 | 101 | 102 | 0.05 | 3.5e+24 | 1229 | 0 | -13.3627 | -13.4845 | -13.2790 | +0.1028 | non | 0/199 | oui | 0.306 | 1.044 | 0.515 |
| 100 | 3 | 101 | 102 | 0.1 | 1.87e+12 | 16 | 0 | -0.0857 | -0.0877 | -0.0843 | +0.0017 | non | 0/199 | oui | 3.061 | 2.939 | 0.000 |
| 100 | 3 | 101 | 102 | 0.1 | 1.87e+12 | 300 | 0 | -3.5949 | -3.6328 | -3.5593 | +0.0367 | non | 0/199 | oui | 0.531 | 1.129 | 0.000 |
| 100 | 3 | 101 | 102 | 0.1 | 1.87e+12 | 1229 | 0 | -13.3634 | -13.5702 | -13.1539 | +0.2082 | non | 0/199 | oui | 0.383 | 1.068 | 0.517 |
| 100 | 3 | 101 | 102 | 0.2 | 1.37e+06 | 16 | 0 | -0.0856 | -0.0887 | -0.0834 | +0.0027 | non | 0/199 | oui | 3.484 | 3.341 | 0.000 |
| 100 | 3 | 101 | 102 | 0.2 | 1.37e+06 | 300 | 0 | -3.5955 | -3.7166 | -3.4507 | +0.1329 | non | 0/199 | oui | 0.881 | 1.330 | 0.000 |
| 100 | 3 | 101 | 102 | 0.2 | 1.37e+06 | 1229 | 0 | -13.3688 | -14.3836 | -12.1889 | +1.0974 | non | 0/199 | oui | 0.766 | 1.256 | 0.527 |
| 100 | 3 | 101 | 102 | 0.3 | 1.23e+04 | 16 | 0 | -0.0855 | -0.0907 | -0.0816 | +0.0045 | non | 0/199 | oui | 4.281 | 4.114 | 0.000 |
| 100 | 3 | 101 | 102 | 0.3 | 1.23e+04 | 300 | 0 | -3.5962 | -4.0994 | -3.0154 | +0.5420 | non | 0/199 | oui | 1.671 | 1.945 | 0.000 |
| 100 | 3 | 101 | 102 | 0.3 | 1.23e+04 | 1229 | 0 | -13.3728 | -19.3292 | -6.8879 | +6.2207 | non | 0/199 | oui | 1.740 | 2.001 | 0.538 |

Protocole 1 (reste exact conservé) : le défaut de reconstruction Δ = d_bas + d_haut est transmis à tout rang ultérieur (r'_{k+2} = r_k − Δ) et lu par le résidu final (r'_{N+2} = r_N − Δ, au lieu de r_N → 0) ;
il croît avec d et avec x par le membre haut (certificat x^{d} de la position radiale). La condition de masquage d'un rang ultérieur est exactement D_k − D_1 ≤ 2⟨Δ, c_k⟩ (`insertTwo_masked_iff`) : elle est
lue rang par rang dans la colonne « rangs ultérieurs masquage violé ». Le membre haut inséré a un gain négatif ou dominé sur les supports testés ; la prémisse au miroir ne lit pas la sortie du champ,
c'est le défaut Δ qui la lit : c'est la jonction visée par le verrou, non démontrée. Une violation sur un support serait un résultat sur ce support. Protocole 2 (compensation recherchée) : K = −Δ ;
D'_1 est invariant (compilé) ; le résidu de projection de K sur les 300 vrais membres mesure ce qu'une repondération ne peut pas fournir sur le support ; aucune reconstruction libre du résidu n'est admise.
Aucune perturbation n'est un vrai zéro.

## Règles candidates et statut Lean

| règle | signature | statut |
|---|---|---|
| retrait signé du premier, forme tronquée, marges, inclusion, témoin | `signed_removal_bounds`, `signed_removal_truncated_bounds`, `signed_margins_sum`, `signed_interval_subset_symmetric`, `signed_interval_not_abs_witness` | DÉMONTRÉES, intégrées (section 20) |
| décomposition vectorielle avec résidu, normes | `first_removed_eq`, `first_removed_eq_tail_add_residual`, `first_removed_norm_le`, `first_removed_norm_ge` | DÉMONTRÉES, intégrées |
| invariance du gain du premier | `collectiveGain_one_eq`, `collectiveGain_one_congr` | DÉMONTRÉES, intégrées |
| canal lissé : borne √x du reste normalisé, retrait signé, S̃ = Σ_{n≥2}, sommabilité absolue, borne du résidu, borne des termes | `normalizedSmoothedRemainder_abs_le_sqrt`, `smoothed_first_removed_signed_bounds`, `smoothed_first_removed_hasSum`, `smoothed_first_removed_vector_hasSum`, `normalizedSmoothedPairContribution_abs_summable`, `smoothed_residual_abs_le_tsum`, `smoothed_term_abs_le_sqrt` | DÉMONTRÉES, intégrées |
| interactions complètes par chaîne | `chain_interaction_telescope` | DÉMONTRÉE, intégrée |
| masquage ⟺ compensation nécessaire ; nécessaire ≤ acquis | `masked_gain_iff_interaction`, `masked_exceedance_le_acquired_bound` | DÉMONTRÉES, intégrées |
| inverse strict (acquis < nécessaire) pour un rang hors du champ | — | NON DÉMONTRÉE : inégalité exacte encore nécessaire |
| enveloppe numérique B_num du reste lissé ou brut | — | OBSERVATION, non intégrée |
| violations de la prémisse par les perturbations | — | RÉSULTATS SUR SUPPORTS, hypothétiques, non intégrés |

Figures : `e184_first_removal_collective_mechanics.png`, `e184_first_removal_zoom.png` ; données : `data/e184_*.csv`.

## Bilan

Déjà compilé : décomposition du gain, interaction par queue + résidu, coût du masquage, chaînes, grammaire mod 6, représentation lissée, borne linéaire du reste lissé.
Nouvellement démontré (section 20) : retrait signé exact du premier membre avec résidu conservé, borne √x du reste lissé normalisé, borne démontrée du résidu de troncature
lissé par la queue absolue, borne des termes lissés pour x ≥ 1, interactions complètes par chaîne, invariance du gain du premier, compensation nécessaire ≤ majoration acquise.
Observé : résidus par différence, marges sous enveloppe numérique, peu de compensation interne aux chaînes, grammaire aux planchers, perturbations hypothétiques (corrigées le 2026-10-08 : deux membres distincts insérés, rangs décalés, identités de la section 22 vérifiées).
Inégalité exacte encore nécessaire : Σ_{n<j≤N}|⟨c_j,c_n⟩| + ‖r_N‖‖c_n‖ < (E_n − D_1)/2 à tout rang hors du champ. Aucune nouvelle contrainte démontrée ne réduit le raccord ouvert :
ce tour améliore les mesures, les identités et les bornes de queue, pas la fermeture.
