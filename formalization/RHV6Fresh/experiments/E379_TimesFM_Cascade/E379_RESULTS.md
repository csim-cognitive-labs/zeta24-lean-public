# E379–E382 — Résultats (2026-10-27) — plan `../PLAN_FABLE_TIMESFM_CASCADE_20261027.md` (+ §8)

Horloge unique = rang n (`Occ(z_n)=p_n`). Bases : zeros6 Odlyzko (2 001 052 zéros, SHA-256 `2ef7b752…e7c6`), premiers du crible E327.
Séries non versionnées (`series/`, ignorées) ; régénérables par `e379_build_series.py`.

## Étape 0 — inventaire Lean des `hβ` (`lean_hbeta_inventory.json`, coût nul)
Sans `hβ` (valables pour toute position radiale) : `imposed_contribution_eq`, `localSynchronization`, `mirror_amplitude_ratio` (dépend de β par l'amplitude q^{1−2β}),
`secondTower_cell_contains_own_expected`, `dwell_character_variation`, `cascadeIncrement_neg`, `arrival_meetings_inward_by_height`.
Avec `hβ` (conséquences de OFF, pas contraintes qu'il violerait) : `low_arrival_freezes_cascade`, `off_disturbance_profile`, `low_member_band_of_height`,
`mirror_contacts_never_coincide`, `consecutivePairArithmeticChain`. ⇒ **E384 (matrice de séparation D_j) annulée** (critère pré-enregistré §8.3).

## E379 — rigidité de l'identification rang à rang : NÉGATIF
- Jumeau (`e379_twin.py`) : corrélation et information mutuelle entre F_k (spacing zéros − 1) et G_{k+s}, s∈{−5..5}, 4 fenêtres, réel/perm64/Cramér : tout sous 4σ, MI excédentaire ≈ 1e-4.
- TimesFM 3.0 (`e379_run_timesfm.py`, ctx 512, H 32, 60 origines/fenêtre, 3 180 prévisions, 10 786 s ; arrêté pendant w4 sur demande de l'auteur : fenêtres w1–w3 complètes, w4 partielle) :
  gain relatif avec covariables −0,35 % à −1,7 % (IC95 contenant 0 sauf w4 s=−5, négatif), identique à tous décalages, identique sur témoins perm64/Cramér ; cible p̂ (G1 depuis F) : gain −0,07 % à +0,09 %.
  Agrégat : `e379_aggregate.json`, `e379_report.txt`. Jumeau OLS en contexte ≥ TimesFM en MAE (non meilleur que la référence zéro).
- Critère §5.1 : profil plat ⇒ voie « la grammaire des écarts porte le rang » fermée ; **E383 annulée**.

## E381 — la cellule du miroir lit-elle deux écarts : voie « théorème de cellule » FERMÉE
Calcul exact (`e381_cell_reads_two_gaps.py`, vérifié mpmath 50 chiffres, 0 écart sur 4 000 rangs, `e380_e381_verify.py`).
Taux de `L_n=[p_{n+1} ≤ C⁻(z*)]` : 0,381 (T≈6e3) → 0,279 → 0,232 → 0,209 → 0,2005 → 0,194 (T≈1e6) ; théorie `min(1,T·log(p_{n+2}/p_{n+1})/π)` à 1e-3 près.
Identique pour ON et OFF δ∈{0,05 ; 0,2} (β-aveugle). Décroissance en ~1/log n, jamais nulle (dernier L=1 au rang 2 001 043).
⇒ `C_lecture` n'est pas une conséquence de la géométrie de cellule ; dépend de la phase et de la lecture arithmétique (pas le critère « 0,45 stable », mais non exclu).

## E380 — bilans de grammaire : aucune contrainte nouvelle
- Identité exacte vérifiée (2 M rangs, écart ≤1) : `A_k = N11−N55 = Σ_{p≤p_k}χ₃(p) − B_k` ; `|B|≤1` ; `A ≤ 0` sur tous les rangs (min −690) ; Hurst 0,405 (Cramér complet 0,49–0,50, 5 réalisations). = biais de Chebyshev (déjà connu), pas un théorème.
- TimesFM quantiles (`e380_run_timesfm.py` réduit : w2, w4, 20 origines, réel + signe i.i.d.) : largeur q10–q90 ≈ 0,7× le jumeau empirique, couverture 0,55–0,70 pour 0,80 nominal ; erreur ponctuelle ≈ |incrément| (persistance). Sous-calibré.

## E382 — bilan demi-échelle aux occurrences : OFF invisible
`h(p_n)` avec 5 000 zéros : bilan dominé par une dérive de moyenne (Hurst ≈ 0,97). Différence OFF−ON (hProfile, β∈{0,45 ; 0,30}, n0∈{10³,10⁵}) : rapport signal/bruit ≤ 0,0024 (seuil de visibilité connu).

## Conclusion
Aucun résultat ne remplit le critère §5.3 (identité/inégalité exacte, nouvelle, sur les hypothèses du but, vraie sur les 2 M de rangs). **Décision L inchangée** ; `authentic_engaged_cascade_forbids_insertion` reste ouvert, aucune modification Lean, aucun axiome/`sorry`.
Gain réel : voies fermées avec preuves chiffrées et jumeaux déterministes ; obligation restante = prémisse arithmétique `hGeometricImplication` / lecture `C_lecture`.
Ressources : E379 a pris ≈ 3 h CPU partagé (4 s/prévision avec covariables) ; à borner à une fenêtre à l'avenir.

## E385 — table TabICL sur 2 001 049 rangs (2026-10-27, nuit) : NÉGATIF
Table exacte (`e385_build_table.py`, 30 colonnes, non versionnée) : grammaire (états 11/15/51/55, bilans A,B, séjour), écarts, géométrie de la Tour de z_n lue sur p_{n+1}, p_{n+2} (fraction et parité d'anneau, largeur w, L_n), plus contrôles T_{n+2} et T permuté.
Jumeau exact sur les 2 001 049 lignes (`e385_twin.json`, apprentissage blocs pairs / test blocs impairs) :
- Y1 (changement de classe mod 6) : constante 0,24584 ; Markov (états) 0,24536 ; +bilans 0,24535 ; +parité d'anneau réelle 0,24530 ; contrôles décalé/permuté 0,24531 ⇒ les contacts n'apportent RIEN au-delà des contrôles.
- Y2 (phase u depuis la grammaire) : MAE 0,25003 = constante 0,25002 ⇒ aucun contrôle de phase par la grammaire.
- Y3 (L_n) : déterminé par w seul (Brier 0,1359 vs 0,1665 constante) ; ajouter la grammaire dégrade (0,1360).
TabICL v2 (régresseur seul disponible, CPU, 4 096 lignes de contexte, 20 000 requêtes par groupe, `e385_run_tabicl.py`) : Brier M1 0,24568 / M2 0,24571 / M2perm 0,24584 / M2sh2 0,24565 (constante 0,24607) : écarts ≤ 3·10⁻⁴, dans le bruit (ET ≈ 1,8·10⁻³).
Coût : ≈ 4 ms par ligne requêtée ⇒ 1 M requêtes par groupe ≈ 75 min, 4 groupes ≈ 5 h ; NON lancé (l'auteur a refusé les runs longs). Le jumeau exact couvre déjà les 2 M de lignes avec une résolution supérieure.
Conclusion : la phase des contacts (parité d'anneau) est indépendante de la grammaire de classe ; le contrôle de phase nécessaire à `C_lecture` (E381) ne vient pas de la grammaire.

### E385 bis — inférence pure sur les 2 001 049 lignes (`e385_inference_cells.py`, ≈ 6 min au total)
Les colonnes étant discrètes (21 cellules pour M1, 81 pour M2), TabICL (contexte 8 192 lignes, 8 estimateurs, CPU, sans entraînement) prédit seulement les cellules distinctes ; la prédiction est projetée sur toutes les lignes.
Évaluation sur les 1 M lignes des blocs impairs (constante 0,24607) : Brier M1 0,24564, M2 (contacts réels) 0,24569, M2perm 0,24567, M2sh2 voir `e385_inference_cells.json` ; sur les 2 M lignes M1 0,24560 / M2 0,24565 / M2perm 0,24562.
⇒ les contacts réels n'améliorent rien, pas plus que les contrôles ; TabICL ≥ jumeau à même contexte (0,2459–0,2472). Confirme le jumeau exact.
