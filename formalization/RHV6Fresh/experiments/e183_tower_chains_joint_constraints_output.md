# E183 — Chaînes de 3, 4, 10 et 12 Tours : hauteur, contacts, couplage, reconstruction collective, grammaire mod 6

Script : `e183_tower_chains_joint_constraints.py` ; durée 5.1 s ; Python 3.12.3, numpy 2.5.3.
Données : 300 zéros publiés d'Odlyzko (β = 1/2, m = 1), premiers ≤ 10⁴, psi au milieu des sauts, supports 16/100/300 premiers, 300 membres.
Toutes les fenêtres consécutives de 3, 4, 10, 12 zéros (298, 297, 291, 289 chaînes), aucune sélection. Configuration ENTIÈREMENT ON : la prémisse
réduite y est vide ; ces mesures ne prouvent pas la captivité de tous les vrais membres. Aucun minimum observé n'est un théorème.

## Contrôles (identités et inégalités démontrées, vérifiées numériquement)

- PASS — c_j(x) = −m_j A_j(x) cos(T_j log x − φ_j) coïncide avec −2 m Re(x^ρ/ρ)/√x (300 × 300 premiers) : écart < 1e-12
- PASS — φ_j = arctan(T_j/β_j) = arg ρ_j (β = 1/2) : 300 membres
- PASS — A_j = 2/√(1/4 + T_j²) = 2W_j/√(π² + W_j²/4) (identité ON) : 300 membres
- PASS — chaque pas T_{j+1} − T_j > 0 sur les 299 passages (vérification explicite, aucun pas nul) : min ΔT = 0.418224 (passage 298 → 299), max 6.8873
- PASS — s(T) = 2π/log(T/2π) : décroissante sur les 300 hauteurs, s(T_1) = 7.7498, s(T_300) = 1.4097 : échelle moyenne, pas une séparation minimale
- PASS — chaînes de 3 : toutes les 298 fenêtres consécutives ; chaque pas > 0 dans chaque chaîne : aucun pas nul
- PASS — chaînes de 4 : toutes les 297 fenêtres consécutives ; chaque pas > 0 dans chaque chaîne : aucun pas nul
- PASS — chaînes de 10 : toutes les 291 fenêtres consécutives ; chaque pas > 0 dans chaque chaîne : aucun pas nul
- PASS — chaînes de 12 : toutes les 289 fenêtres consécutives ; chaque pas > 0 dans chaque chaîne : aucun pas nul
- PASS — nombre de contacts sur [log 2, log 10⁴] : |n_j − (U1 − U0)/W_j| ≤ 1 pour les 300 Tours : n_1 = 38, n_300 = 1469 ; indices authentiques k conservés
- PASS — log C_{j,k+1} − log C_{j,k} = W_j = π/T_j (changement d'intervalle lu entre Tours, pas dans une Tour) : 300 Tours
- PASS — chaînes de 3 : Σ (W_j − W_{j+1}) = W_a − W_b (télescopage du rétrécissement) sur 298 chaînes : identité
- PASS — chaînes de 3 : contacts de j+1 par cellule de j ∈ {⌊T_{j+1}/T_j⌋, ⌊T_{j+1}/T_j⌋ + 1} (recouvrement par le seul rapport des hauteurs) : toutes les cellules de la plage
- PASS — chaînes de 4 : Σ (W_j − W_{j+1}) = W_a − W_b (télescopage du rétrécissement) sur 297 chaînes : identité
- PASS — chaînes de 4 : contacts de j+1 par cellule de j ∈ {⌊T_{j+1}/T_j⌋, ⌊T_{j+1}/T_j⌋ + 1} (recouvrement par le seul rapport des hauteurs) : toutes les cellules de la plage
- PASS — chaînes de 10 : Σ (W_j − W_{j+1}) = W_a − W_b (télescopage du rétrécissement) sur 291 chaînes : identité
- PASS — chaînes de 10 : contacts de j+1 par cellule de j ∈ {⌊T_{j+1}/T_j⌋, ⌊T_{j+1}/T_j⌋ + 1} (recouvrement par le seul rapport des hauteurs) : toutes les cellules de la plage
- PASS — chaînes de 12 : Σ (W_j − W_{j+1}) = W_a − W_b (télescopage du rétrécissement) sur 289 chaînes : identité
- PASS — chaînes de 12 : contacts de j+1 par cellule de j ∈ {⌊T_{j+1}/T_j⌋, ⌊T_{j+1}/T_j⌋ + 1} (recouvrement par le seul rapport des hauteurs) : toutes les cellules de la plage
- PASS — rapports successifs : W_{j+1}/W_j = T_j/T_{j+1}, f_{j+1}/f_j = T_{j+1}/T_j, A_{j+1}/A_j = √((1/4+T_j²)/(1/4+T_{j+1}²)) (299 passages) : identités onLine_coupling_ratios
- PASS — T_j/T_{j+1} < A_{j+1}/A_j < 1 (onLine_amplitude_ratio_between) sur 299 passages : min A-ratio 0.6726, min W-ratio 0.6724
- PASS — chaînes de 3 : Π rapports = rapport des bouts (fréquence et enveloppe) : télescopage multiplicatif
- PASS — chaînes de 4 : Π rapports = rapport des bouts (fréquence et enveloppe) : télescopage multiplicatif
- PASS — chaînes de 10 : Π rapports = rapport des bouts (fréquence et enveloppe) : télescopage multiplicatif
- PASS — chaînes de 12 : Π rapports = rapport des bouts (fréquence et enveloppe) : télescopage multiplicatif
- PASS — support 16 premiers : D_j = E_j + 2 I_j (300 membres) : identité
- PASS — support 16 : Σ_{a≤j≤b} D_j = ‖r_{a−1}‖² − ‖r_b‖² sur toutes les chaînes (chain_gain_telescope) : identité de télescopage
- PASS — support 16 : E_j − D_1 ≤ 2‖r_j‖‖c_j‖ à tout rang où D_j ≤ D_1 (masked_gain_requires_residual ; 300/300 rangs) : inégalité démontrée, vérifiée
- PASS — support 100 premiers : D_j = E_j + 2 I_j (300 membres) : identité
- PASS — support 100 : Σ_{a≤j≤b} D_j = ‖r_{a−1}‖² − ‖r_b‖² sur toutes les chaînes (chain_gain_telescope) : identité de télescopage
- PASS — support 100 : E_j − D_1 ≤ 2‖r_j‖‖c_j‖ à tout rang où D_j ≤ D_1 (masked_gain_requires_residual ; 300/300 rangs) : inégalité démontrée, vérifiée
- PASS — support 300 premiers : D_j = E_j + 2 I_j (300 membres) : identité
- PASS — support 300 : Σ_{a≤j≤b} D_j = ‖r_{a−1}‖² − ‖r_b‖² sur toutes les chaînes (chain_gain_telescope) : identité de télescopage
- PASS — support 300 : E_j − D_1 ≤ 2‖r_j‖‖c_j‖ à tout rang où D_j ≤ D_1 (masked_gain_requires_residual ; 300/300 rangs) : inégalité démontrée, vérifiée
- PASS — chaînes de 3 : I_j = Σ_{j<ℓ≤b}⟨c_ℓ,c_j⟩ + Σ_{b<ℓ≤300}⟨c_ℓ,c_j⟩ + ⟨r_300,c_j⟩ (interne + externe + résidu, support 300) : interaction_eq_chain_add_external_add_residual
- PASS — chaînes de 3 : troncature N = b contre N = 300 : même I_j, résidu' = externe + résidu (invariance de la troncature) : interaction_tail_decomposition_truncation_invariant
- PASS — chaînes de 4 : I_j = Σ_{j<ℓ≤b}⟨c_ℓ,c_j⟩ + Σ_{b<ℓ≤300}⟨c_ℓ,c_j⟩ + ⟨r_300,c_j⟩ (interne + externe + résidu, support 300) : interaction_eq_chain_add_external_add_residual
- PASS — chaînes de 4 : troncature N = b contre N = 300 : même I_j, résidu' = externe + résidu (invariance de la troncature) : interaction_tail_decomposition_truncation_invariant
- PASS — chaînes de 10 : I_j = Σ_{j<ℓ≤b}⟨c_ℓ,c_j⟩ + Σ_{b<ℓ≤300}⟨c_ℓ,c_j⟩ + ⟨r_300,c_j⟩ (interne + externe + résidu, support 300) : interaction_eq_chain_add_external_add_residual
- PASS — chaînes de 10 : troncature N = b contre N = 300 : même I_j, résidu' = externe + résidu (invariance de la troncature) : interaction_tail_decomposition_truncation_invariant
- PASS — chaînes de 12 : I_j = Σ_{j<ℓ≤b}⟨c_ℓ,c_j⟩ + Σ_{b<ℓ≤300}⟨c_ℓ,c_j⟩ + ⟨r_300,c_j⟩ (interne + externe + résidu, support 300) : interaction_eq_chain_add_external_add_residual
- PASS — chaînes de 12 : troncature N = b contre N = 300 : même I_j, résidu' = externe + résidu (invariance de la troncature) : interaction_tail_decomposition_truncation_invariant
- PASS — quantité cible X_j = (E_j − E_1) − 2(I_1 − I_j) = D_j − D_1 (gain_excess_iff) sur 300 rangs, support 300 : identité
- PASS — support 16 : marge minimale D_1 − D_j = −max_j (D_j − D_1) = D_1 − D_j au rang affiché (cohérence valeur / rang) : valeur et rang lus sur le même membre ; marge minimale ≤ marge maximale
- PASS — support 100 : marge minimale D_1 − D_j = −max_j (D_j − D_1) = D_1 − D_j au rang affiché (cohérence valeur / rang) : valeur et rang lus sur le même membre ; marge minimale ≤ marge maximale
- PASS — support 300 : marge minimale D_1 − D_j = −max_j (D_j − D_1) = D_1 − D_j au rang affiché (cohérence valeur / rang) : valeur et rang lus sur le même membre ; marge minimale ≤ marge maximale
- PASS — g = 6M + a, a ∈ {0, 2, 4} sur les événements p ≥ 5 : 1227 événements
- PASS — alternance des changements d'état : AB et BA alternent strictement : 756 changements
- PASS — fenêtres de 12 événements : Σ_r (T_j − T_ℓ) L_r = (T_j − T_ℓ) log(p_fin/p_début) et idem pour la somme (relative_phase_window_sum) sur 102 blocs × 6 paires : identité
- PASS — fenêtres de 12 : plancher p_{a+W} − p_a ≥ 36 (primeAtRank_even_window_ge) et verrou |#AB − #BA| ≤ 1 : 102 blocs
- PASS — fenêtres de 24 événements : Σ_r (T_j − T_ℓ) L_r = (T_j − T_ℓ) log(p_fin/p_début) et idem pour la somme (relative_phase_window_sum) sur 51 blocs × 6 paires : identité
- PASS — fenêtres de 24 : plancher p_{a+W} − p_a ≥ 72 (primeAtRank_even_window_ge) et verrou |#AB − #BA| ≤ 1 : 51 blocs
- PASS — fenêtres de 36 événements : Σ_r (T_j − T_ℓ) L_r = (T_j − T_ℓ) log(p_fin/p_début) et idem pour la somme (relative_phase_window_sum) sur 34 blocs × 6 paires : identité
- PASS — fenêtres de 36 : plancher p_{a+W} − p_a ≥ 108 (primeAtRank_even_window_ge) et verrou |#AB − #BA| ≤ 1 : 34 blocs
- PASS — mod 6 (i) : tout premier p ≥ 5 du support est ≡ 1 ou 5 (deux états A/B) : 1227 événements, 1228 premiers
- PASS — mod 6 (ii) : g_r ≡ 0, 2, 4 (classe a_r ∈ {0, 2, 4}) sur tous les événements : primeGap_eq_magnitude_class, eventClass_mem
- PASS — mod 6 (iii) : a = 2 ⟺ A→B, a = 4 ⟺ B→A, a = 0 ⟺ état gardé (gapClass6_eq_two_iff / _four_iff / _zero_iff) : tous les événements
- PASS — mod 6 (iv) : les changements AB et BA alternent strictement (eventClass_alternates) : 756 changements
- PASS — mod 6 (v) : deux changements consécutifs : r − p = 6(M + M' + 1) ≥ 6 (alternating_two_step_gap) : 441 paires
- PASS — mod 6 (vi) : retour à l'état de départ ⟺ avance cumulée ≡ 0 mod 6, pour tout premier de toute fenêtre (state_return_iff_two_step_mod6) : fenêtres 12/24/36
- PASS — mod 6 (vii) : plancher par classe g_r ≥ 6 (maintien), ≥ 2 (AB), ≥ 4 (BA) sur tous les événements (primeGap_ge_classFloor) : tous les événements
- PASS — mod 6 (viii) : plancher à deux pas g_r + g_{r+1} ≥ 6 sur tous les événements : primeAtRank_two_step_ge_six
- PASS — mod 6 (ix) : planchers de fenêtre p_{a+m} − p_a ≥ 3m (m pair) sur toutes les fenêtres de 12/24/36 (primeAtRank_even_window_ge) : toutes
- PASS — mod 6 (x) : verrou des canaux |#AB − #BA| ≤ 1 sur toutes les fenêtres (window_channel_lock) : toutes
- PASS — mod 6 (xi) : variation obligatoire de l'argument de différence |ΔΘ_j − ΔΘ_ℓ| ≥ |T_j − T_ℓ| log(1 + plancher/p_r), 66 paires × tous les événements : relative_phaseIncrement_abs_ge_classFloor
- PASS — mod 6 (xii) : variation obligatoire de l'argument de somme ΔΘ_j + ΔΘ_ℓ ≥ (T_j + T_ℓ) log(1 + plancher/p_r) : sum_phaseIncrement_ge_classFloor
- PASS — mod 6 (xiii) : fenêtres de 12 — cellules réalisées de l'argument de différence ≥ Σ planchers par classe ET ≥ plancher 3m (deux minorants distincts, relative_phase_window_ge) : 102 blocs
- PASS — mod 6 (xiii) : fenêtres de 24 — cellules réalisées de l'argument de différence ≥ Σ planchers par classe ET ≥ plancher 3m (deux minorants distincts, relative_phase_window_ge) : 51 blocs
- PASS — mod 6 (xiii) : fenêtres de 36 — cellules réalisées de l'argument de différence ≥ Σ planchers par classe ET ≥ plancher 3m (deux minorants distincts, relative_phase_window_ge) : 34 blocs

## Mesures (observations ; aucun seuil posé)

- PASS — mesure : progression normalisée cumulée Σ ΔT_j/s(T_j) sur 2 passages — min 1.159 (chaîne 298–300), médiane 1.993, max 2.941 (chaîne 213–215) ; attendu ≈ 2 si ΔT ≈ s : minimum OBSERVÉ sur une grille finie, aucun théorème ; min du pas normalisé dans la chaîne la plus serrée 0.296
- PASS — mesure : progression normalisée cumulée Σ ΔT_j/s(T_j) sur 3 passages — min 2.091 (chaîne 289–292), médiane 2.996, max 3.835 (chaîne 286–289) ; attendu ≈ 3 si ΔT ≈ s : minimum OBSERVÉ sur une grille finie, aucun théorème ; min du pas normalisé dans la chaîne la plus serrée 0.354
- PASS — mesure : progression normalisée cumulée Σ ΔT_j/s(T_j) sur 9 passages — min 7.981 (chaîne 127–136), médiane 8.985, max 10.004 (chaîne 280–289) ; attendu ≈ 9 si ΔT ≈ s : minimum OBSERVÉ sur une grille finie, aucun théorème ; min du pas normalisé dans la chaîne la plus serrée 0.372
- PASS — mesure : progression normalisée cumulée Σ ΔT_j/s(T_j) sur 11 passages — min 9.860 (chaîne 289–300), médiane 10.978, max 11.803 (chaîne 64–75) ; attendu ≈ 11 si ΔT ≈ s : minimum OBSERVÉ sur une grille finie, aucun théorème ; min du pas normalisé dans la chaîne la plus serrée 0.296
- PASS — mesure : fraction des 299 pas avec ΔT < s(T) (le pas est sous l'échelle moyenne) : 0.572 ; min ΔT/s = 0.291, max 1.992 ; une échelle moyenne n'est pas une séparation individuelle
- PASS — mesure : chaînes de 3 — fraction des cellules de j recouvertes par ≥ 1 contact de j+1 : min 1.000, médiane 1.000 ; persistance (première / seconde moitié de la plage) min 1.000 / 1.000 : recouvrement intégral dès que T_{j+1} ≥ T_j (⌊T_{j+1}/T_j⌋ ≥ 1) ; lecture de hauteur, identique pour toute position radiale ; le recouvrement des cellules n'est PAS la captivité : il ne dit rien de l'enfermement de l'amplitude ni de la conservation du régime
- PASS — mesure : chaînes de 4 — fraction des cellules de j recouvertes par ≥ 1 contact de j+1 : min 1.000, médiane 1.000 ; persistance (première / seconde moitié de la plage) min 1.000 / 1.000 : recouvrement intégral dès que T_{j+1} ≥ T_j (⌊T_{j+1}/T_j⌋ ≥ 1) ; lecture de hauteur, identique pour toute position radiale ; le recouvrement des cellules n'est PAS la captivité : il ne dit rien de l'enfermement de l'amplitude ni de la conservation du régime
- PASS — mesure : chaînes de 10 — fraction des cellules de j recouvertes par ≥ 1 contact de j+1 : min 1.000, médiane 1.000 ; persistance (première / seconde moitié de la plage) min 1.000 / 1.000 : recouvrement intégral dès que T_{j+1} ≥ T_j (⌊T_{j+1}/T_j⌋ ≥ 1) ; lecture de hauteur, identique pour toute position radiale ; le recouvrement des cellules n'est PAS la captivité : il ne dit rien de l'enfermement de l'amplitude ni de la conservation du régime
- PASS — mesure : chaînes de 12 — fraction des cellules de j recouvertes par ≥ 1 contact de j+1 : min 1.000, médiane 1.000 ; persistance (première / seconde moitié de la plage) min 1.000 / 1.000 : recouvrement intégral dès que T_{j+1} ≥ T_j (⌊T_{j+1}/T_j⌋ ≥ 1) ; lecture de hauteur, identique pour toute position radiale ; le recouvrement des cellules n'est PAS la captivité : il ne dit rien de l'enfermement de l'amplitude ni de la conservation du régime
- PASS — translation de phase ≠ changement d'intervalle : écart des positions d'indice 0 (φ_{j+1}/T_{j+1} − φ_j/T_j) et W_j − W_{j+1} sont deux lectures distinctes : sur 299 passages, W décroît 299/299 ; la translation de phase est négative 299/299 fois (φ/T décroît car φ → π/2 et T croît)
- PASS — mesure : chaînes de 3 — variation du rapport de fréquence f_{j+1}/f_j entre passages : rapport croissant à chaque passage (« accélération ») dans 149/298 chaînes, décroissant dans 149/298, mixte dans 0 : augmentation de fréquence acquise (rapport > 1 partout) ; aucune accélération comme loi
- PASS — mesure : chaînes de 4 — variation du rapport de fréquence f_{j+1}/f_j entre passages : rapport croissant à chaque passage (« accélération ») dans 41/297 chaînes, décroissant dans 41/297, mixte dans 215 : augmentation de fréquence acquise (rapport > 1 partout) ; aucune accélération comme loi
- PASS — mesure : chaînes de 10 — variation du rapport de fréquence f_{j+1}/f_j entre passages : rapport croissant à chaque passage (« accélération ») dans 0/291 chaînes, décroissant dans 0/291, mixte dans 291 : augmentation de fréquence acquise (rapport > 1 partout) ; aucune accélération comme loi
- PASS — mesure : chaînes de 12 — variation du rapport de fréquence f_{j+1}/f_j entre passages : rapport croissant à chaque passage (« accélération ») dans 0/289 chaînes, décroissant dans 0/289, mixte dans 289 : augmentation de fréquence acquise (rapport > 1 partout) ; aucune accélération comme loi
- PASS — mesure : chaînes de 3 — parts médianes |interne| / |externe| / |résidu| dans |interne| + |externe| + |résidu| : 0.26 / 0.43 / 0.22 : l'interaction d'un membre de la chaîne est portée surtout par les membres extérieurs à la chaîne et par le résidu ; une chaîne courte n'isole pas son interaction
- PASS — mesure : chaînes de 4 — parts médianes |interne| / |externe| / |résidu| dans |interne| + |externe| + |résidu| : 0.32 / 0.39 / 0.21 : l'interaction d'un membre de la chaîne est portée surtout par les membres extérieurs à la chaîne et par le résidu ; une chaîne courte n'isole pas son interaction
- PASS — mesure : chaînes de 10 — parts médianes |interne| / |externe| / |résidu| dans |interne| + |externe| + |résidu| : 0.40 / 0.32 / 0.21 : l'interaction d'un membre de la chaîne est portée surtout par les membres extérieurs à la chaîne et par le résidu ; une chaîne courte n'isole pas son interaction
- PASS — mesure : chaînes de 12 — parts médianes |interne| / |externe| / |résidu| dans |interne| + |externe| + |résidu| : 0.41 / 0.31 / 0.21 : l'interaction d'un membre de la chaîne est portée surtout par les membres extérieurs à la chaîne et par le résidu ; une chaîne courte n'isole pas son interaction
- PASS — observation : X_j ≤ 0 à tous les rangs 2..300 (support 300 premiers) — aucun rang hors du champ dans les données ON, l'antécédent ¬InsideField est faux partout : ceci ne teste pas l'obligation d'excès : max X_j (j ≥ 2) = -2.45960 au rang 2 ; min = -3.64289
- PASS — mesure : marge minimale D_1 − D_j (j ≥ 2, 300 membres) par support et violations D_j > D_1 : 16 premiers : 0.04915 (rang 5), violations 0 ; 100 premiers : 0.44535 (rang 2), violations 0 ; 300 premiers : 2.45960 (rang 2), violations 0 : stabilité selon le support ; minima observés, pas de théorème
- PASS — mesure : rangs (2..300) où le signe de D_j − D_1 diffère entre support 16 et support 300 : 0 rangs
- PASS — mesure : fenêtres de 12, paire (1, 2) — cellules parcourues par l'argument de différence : min 0.02, max 4.91 ; |Σcos|/Σ|cos| différence médiane 1.000, somme 1.000, produit complet 1.000 : proche de 1 = PEU de compensation sur la fenêtre ; une valeur arrondie à 1 ne démontre aucune impossibilité de borne ; la fréquence de différence seule ne contrôle pas le produit (les deux arguments sont lus)
- PASS — mesure : fenêtres de 12 — part médiane de Σ L_r par canal (AA/BB/AB/BA) : 0.20/0.21/0.23/0.31 : les canaux répartissent la sollicitation, ils ne la bornent pas
- PASS — mesure : fenêtres de 24, paire (1, 2) — cellules parcourues par l'argument de différence : min 0.04, max 6.63 ; |Σcos|/Σ|cos| différence médiane 1.000, somme 0.976, produit complet 1.000 : proche de 1 = PEU de compensation sur la fenêtre ; une valeur arrondie à 1 ne démontre aucune impossibilité de borne ; la fréquence de différence seule ne contrôle pas le produit (les deux arguments sont lus)
- PASS — mesure : fenêtres de 24 — part médiane de Σ L_r par canal (AA/BB/AB/BA) : 0.23/0.23/0.22/0.31 : les canaux répartissent la sollicitation, ils ne la bornent pas
- PASS — mesure : fenêtres de 36, paire (1, 2) — cellules parcourues par l'argument de différence : min 0.07, max 7.69 ; |Σcos|/Σ|cos| différence médiane 1.000, somme 0.754, produit complet 0.998 : proche de 1 = PEU de compensation sur la fenêtre ; une valeur arrondie à 1 ne démontre aucune impossibilité de borne ; la fréquence de différence seule ne contrôle pas le produit (les deux arguments sont lus)
- PASS — mesure : fenêtres de 36 — part médiane de Σ L_r par canal (AA/BB/AB/BA) : 0.22/0.21/0.23/0.32 : les canaux répartissent la sollicitation, ils ne la bornent pas
- PASS — longueur d'une chaîne de zéros (3, 4, 10, 12 membres) ≠ longueur d'une fenêtre première (12, 24, 36 événements) : objets distincts, mesurés séparément : aucune identification
- PASS — mesure : chaîne 1..12, 66 paires × 102 fenêtres de 12 — annulation médiane de l'argument de différence quand il parcourt < 1/2 demi-tour : 1.000 (5951 cas) ; > 4 demi-tours : 0.163 (99 cas) : une médiane proche de 1 indique PEU de compensation dans ces données sur une fenêtre où l'argument de différence avance de moins d'un demi-tour ; elle ne prouve aucune impossibilité universelle, et aucun horizon minimal n'en découle ; l'obligation manquante (borne uniforme des sommes oscillantes sur des plages de fenêtres) reste non dérivée
- PASS — mesure : événements atteignant exactement leur plancher de classe (g = plancher) : AA 156/238, BB 143/233, AB 204/378, BA 202/378 : les planchers sont atteints dans chaque classe : aucun plancher plus fort par classe n'est vrai
- PASS — mesure : rapport réalisé/plancher L_r / log(1 + plancher/p_r) par classe (médiane ; min = 1 atteint) : AA 1.00 (min 1.000, n = 238), BB 1.00 (min 1.000, n = 233), AB 1.00 (min 1.000, n = 378), BA 1.00 (min 1.000, n = 378) : la grammaire fixe le plancher de chaque sollicitation, la réalisation dépasse le plancher d'un facteur variable : aucune borne supérieure lue
- PASS — mesure : réalisé / obligatoire (Σ planchers par classe) par fenêtre, paire (1, 2) : W = 12 : médiane 1.96, min 1.00 (contre plancher 3m : médiane 2.65 ; classes plus fortes sur 101/102 blocs), W = 24 : médiane 1.97, min 1.02 (contre plancher 3m : médiane 2.73 ; classes plus fortes sur 51/51 blocs), W = 36 : médiane 2.00, min 1.06 (contre plancher 3m : médiane 2.71 ; classes plus fortes sur 34/34 blocs) : deux minorants distincts (Σ planchers par classe, plancher 3m), aucun ne domine l'autre ; les cellules obligatoires n'empêchent aucune annulation au-delà du plancher
- PASS — mesure : sollicitation moyenne p·L_r ≈ écart moyen par classe : AA 9.18, BB 9.89, AB 6.28, BA 8.23 : AB et BA (changements) sont plus courts en moyenne que les maintiens AA/BB

## 1. Progression des hauteurs par longueur de chaîne (progression normalisée Σ ΔT_j/s(T_j))

| L | chaînes | min | médiane | max | min par tiers des hauteurs (bas / milieu / haut) | chaîne du min | pas min dans cette chaîne |
|---|---|---|---|---|---|---|---|
| 3 | 298 | 1.159 | 1.993 | 2.941 | 1.268 / 1.233 / 1.159 | 298–300 | 0.4182 |
| 4 | 297 | 2.091 | 2.996 | 3.835 | 2.283 / 2.122 / 2.091 | 289–292 | 0.5026 |
| 10 | 291 | 7.981 | 8.985 | 10.004 | 8.299 / 7.981 / 8.235 | 127–136 | 0.6079 |
| 12 | 289 | 9.860 | 10.978 | 11.803 | 10.209 / 10.306 / 9.860 | 289–300 | 0.4182 |

Lecture : la progression normalisée croît avec L (somme de L − 1 pas) ; son minimum par tiers varie : minimum observé, stabilité limitée, aucune séparation
minimale individuelle n'en découle. Chaque pas est strictement positif dans toutes les chaînes (vérifié explicitement) ; une progression cumulée positive seule
ne l'aurait pas garanti (cumulative_pos_not_strict_witness).

## 2. Contacts (plage [log 2, log 10⁴]) : rétrécissement cumulé W_a − W_b, translation de phase cumulée, recouvrement et persistance

| L | W_a − W_b (min / max) | translation de phase cumulée (min / max) | recouvrement min | persistance min (½ / ½) |
|---|---|---|---|---|
| 3 | 0.00002 / 0.09665 | -0.04662 / -0.00001 | 1.000 | 1.000 / 1.000 |
| 4 | 0.00003 / 0.11900 | -0.05754 / -0.00002 | 1.000 | 1.000 / 1.000 |
| 10 | 0.00013 / 0.15914 | -0.07727 / -0.00007 | 1.000 | 1.000 / 1.000 |
| 12 | 0.00015 / 0.16660 | -0.08096 / -0.00008 | 1.000 | 1.000 / 1.000 |

Changement d'intervalle (W_j − W_{j+1} > 0 sur tous les passages) et translation de phase (position d'indice 0) sont deux lectures distinctes ; le recouvrement des
cellules est intégral et persistant dès que la hauteur augmente : c'est une lecture de hauteur, vraie pour toute position radiale, elle ne sépare rien. Le recouvrement des cellules
n'est pas la captivité : il ne démontre ni l'enfermement de l'amplitude de la Tour suivante ni l'obligation de conserver le régime.

## 3. Couplage : rapports par passage et leur variation (chaînes)

| L | chaînes | rapport de fréquence croissant à chaque passage | décroissant à chaque passage | mixte |
|---|---|---|---|---|
| 3 | 298 | 149 | 149 | 0 |
| 4 | 297 | 41 | 41 | 215 |
| 10 | 291 | 0 | 0 | 291 |
| 12 | 289 | 0 | 0 | 289 |

Sur les 299 passages : f_{j+1}/f_j > 1 partout (acquis), A_{j+1}/A_j ∈ ]T_j/T_{j+1}, 1[ partout ; variation du rapport de fréquence > 0 sur 149/298,
< 0 sur 149/298 : aucune accélération comme loi.

## 4. Reconstruction collective (support 300 premiers, 300 membres) : interaction interne / externe / résidu par longueur de chaîne

| L | lignes (chaîne, membre) | part médiane interne | externe | résidu | max |interne|/|I_j| |
|---|---|---|---|---|---|
| 3 | 894 | 0.26 | 0.43 | 0.22 | 93.1 |
| 4 | 1188 | 0.32 | 0.39 | 0.21 | 93.1 |
| 10 | 2910 | 0.40 | 0.32 | 0.21 | 93.1 |
| 12 | 3468 | 0.41 | 0.31 | 0.21 | 93.1 |

Marge minimale D_1 − D_j (j ≥ 2) et violations par support : 16 premiers : 0.04915 (rang 5), 0 violation(s) ; 100 premiers : 0.44535 (rang 2), 0 violation(s) ; 300 premiers : 2.45960 (rang 2), 0 violation(s) ; signes différents 16 contre 300 : 0 rangs.
La quantité cible X_j = (E_j − E_1) − 2(I_1 − I_j) = D_j − D_1 est ≤ 0 à tous les rangs : dans les données ON, aucun rang n'est hors du champ, l'antécédent de
l'obligation d'excès est faux partout ; l'observation ne la teste pas. Le coût d'un masquage (E_j − D_1 ≤ 2‖r_j‖‖c_j‖, démontré) est vérifié à tous les rangs ; c'est une
condition NÉCESSAIRE au masquage, pas son interdiction : aucune borne acquise ne montre que le reste est trop petit pour la compensation requise, et sur le support de 300
premiers aucun membre testé ne satisfait la condition d'excès E_j > D_1 qui rendrait ce coût contraignant.

## 5. Grammaire mod 6 sur fenêtres de 12 / 24 / 36 événements : arguments (T_j ∓ T_ℓ) L_r, paire (1, 2)

| W | blocs | cellules de différence (min / max) | cellules de somme (min / max) | annulation différence (méd.) | somme (méd.) | produit (méd.) | planchers et verrou |
|---|---|---|---|---|---|---|---|
| 12 | 102 | 0.02 / 4.91 | 0.1 / 25.1 | 1.000 | 1.000 | 1.000 | tous |
| 24 | 51 | 0.04 / 6.63 | 0.2 / 33.9 | 1.000 | 0.976 | 1.000 | tous |
| 36 | 34 | 0.07 / 7.69 | 0.3 / 39.3 | 1.000 | 0.754 | 0.998 | tous |

Les sommes des deux arguments sur une fenêtre sont exactes ((T_j ∓ T_ℓ) log(p_fin/p_début)) ; la fenêtre répartit la sollicitation entre les quatre canaux sans la borner.
Un rapport |Σ cos|/Σ|cos| proche de 1 indique PEU de compensation sur la fenêtre ; une valeur arrondie à 1 ne démontre aucune impossibilité de borne ; la
fréquence de différence seule ne contrôle pas le produit (colonnes somme et produit).

## 5b. Variations obligatoires de la grammaire mod 6 : toutes vérifiées (contrôles (i)–(xiii)) et impacts par classe

| classe | transition | plancher d'écart | événements | atteignant le plancher | médiane L_r / plancher | p·L_r moyen |
|---|---|---|---|---|---|---|
| a = 0 | AA | 6 | 238 | 156 | 1.00 (min 1.000) | 9.18 |
| a = 0 | BB | 6 | 233 | 143 | 1.00 (min 1.000) | 9.89 |
| a = 2 | AB | 2 | 378 | 204 | 1.00 (min 1.000) | 6.28 |
| a = 4 | BA | 4 | 378 | 202 | 1.00 (min 1.000) | 8.23 |

Impacts obligatoires sur les deux arguments à chaque événement : |ΔΘ_j − ΔΘ_ℓ| ≥ |T_j − T_ℓ| log(1 + plancher/p_r) et ΔΘ_j + ΔΘ_ℓ ≥ (T_j + T_ℓ) log(1 + plancher/p_r)
(compilés : relative_phaseIncrement_abs_ge_classFloor, sum_phaseIncrement_ge_classFloor) ; par fenêtre : cellules réalisées ≥ Σ planchers par classe et ≥ plancher 3m (deux minorants distincts) :
W = 12 : réalisé / Σ planchers par classe médiane 1.96, min 1.00 ; réalisé / plancher 3m médiane 2.65 ; Σ planchers par classe plus fort que 3m sur 101/102 blocs ; W = 24 : réalisé / Σ planchers par classe médiane 1.97, min 1.02 ; réalisé / plancher 3m médiane 2.73 ; Σ planchers par classe plus fort que 3m sur 51/51 blocs ; W = 36 : réalisé / Σ planchers par classe médiane 2.00, min 1.06 ; réalisé / plancher 3m médiane 2.71 ; Σ planchers par classe plus fort que 3m sur 34/34 blocs.
La grammaire impose ces variations minimales ; elle ne fixe pas la réalisation au-delà du plancher et ne borne pas les sommes oscillantes.

## Règles candidates et statut Lean

| règle | signature proposée | dépendances | statut |
|---|---|---|---|
| télescopage des gains sur une chaîne | `chain_gain_telescope (c R) (ha : 1 ≤ a) (hab : a ≤ b) : Σ_{Ico a b} D_n = ‖r_a‖² − ‖r_b‖²` | collectiveGain_eq_energy_drop | DÉMONTRÉE, intégrée |
| interaction interne / externe / résidu | `interaction_eq_chain_add_external_add_residual (hnb : n ≤ b) (hbN : b ≤ N)` | interaction_eq_tail_add, Finset.sum_Ioc_consecutive | DÉMONTRÉE, intégrée |
| invariance de la troncature | `interaction_tail_decomposition_truncation_invariant (hnN) (hnN')` | interaction_eq_tail_add | DÉMONTRÉE, intégrée |
| coût d'un masquage | `masked_gain_requires_interaction`, `masked_gain_requires_residual (hD : D_n ≤ D_1) : ‖c_n‖² − D_1 ≤ 2‖r_n‖‖c_n‖` ; instance `canonical_masked_exceedance_requires_residual (hGainRes) (hNot)` | collectiveGain_eq_ownEnergy_add_interaction, abs_real_inner_le_norm | DÉMONTRÉE, intégrée (conséquence de la prémisse, pas sa dérivation) |
| progression cumulée = somme des pas ; stricte ⟹ positive ; positive ⇏ stricte | `cumulative_height_eq_sum_steps`, `cumulative_height_pos_of_strict`, `cumulative_pos_not_strict_witness` | Finset.sum_range_sub, Finset.sum_pos | DÉMONTRÉES, intégrées |
| rétrécissement cumulé des intervalles | `pitch_chain_telescope (z : ℕ → TrueZero) (a k)` | Finset.sum_range_sub' | DÉMONTRÉE, intégrée |
| planchers par classe mod 6 et variations obligatoires des deux arguments | `primeGap_ge_classFloor`, `gapClass6_eq_two_iff/_four_iff/_zero_iff`, `primeGapLogRatio_ge_classFloor`, `relative_phaseIncrement_abs_ge_classFloor`, `sum_phaseIncrement_ge_classFloor` | primeGap_eq_magnitude_class, eventClass_mem, relative_phaseIncrement, phaseIncrement_eq_height_mul_ratio | DÉMONTRÉES, intégrées |
| séparation normalisée minimale Σ ΔT/s(T) ≥ c | aucune | — | OBSERVATION (minimum de grille), non intégrée |
| recouvrement intégral des cellules | aucune nouvelle (⌊T_{j+1}/T_j⌋ ≥ 1) | windingContact_strictAnti_height | lecture de hauteur, déjà compilée en substance, non séparatrice |
| obligation d'excès ¬InsideField ⟹ (E_j − E_1) − 2(I_1 − I_j) > 0 | `canonical_insideField_of_gain_excess` la reçoit en HYPOTHÈSE | — | NON DÉMONTRÉE ; jamais ajoutée comme prémisse |
| borne uniforme des sommes oscillantes sur des plages de fenêtres | aucune | — | NON DÉMONTRÉE (obligation exacte manquante) |

Figure : `e183_tower_chains_joint_constraints.png` ; données : `data/e183_*.csv`.

## Réponse à la question posée

Aucune preuve de la suffisance des contraintes conjointes compilées (chaque pas de hauteur positif, rétrécissement et atténuation télescopés, recouvrement des cellules,
découpage exact de l'interaction) à interdire une sortie du champ masquée n'a été produite ; leur insuffisance mathématique n'est pas établie non plus. Le coût d'un masquage
est démontré comme condition nécessaire (une énergie propre au-dessus de D_1 exige une interaction négative d'au moins (E_j − D_1)/2 et un reste après le rang de norme au
moins (‖c_j‖² − D_1)/(2‖c_j‖)) ; aucune borne acquise ne montre que ce reste est trop petit. Les données entièrement ON ne testent pas une sortie du champ. L'obligation
d'excès reste non dérivée ; la borne uniforme des sommes oscillantes sur des plages de fenêtres reste non dérivée.
