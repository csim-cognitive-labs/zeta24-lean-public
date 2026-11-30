# E186 — Défaut d'insertion contre déformation propre d'une paire miroir ; compensation par le complément complet sur des fenêtres adaptées aux battements

Script : `e186_insertion_defect_vs_pair_deformation.py` ; durée 3.4 s ; Python 3.12.3, numpy 2.5.3.

Directive de l'auteur (2026-10-08, six points, point 5 ; relecture E181–E185). Lean (build principal, `Terminal/InsertionExclusion.lean`) : `insertTwo_sum_tendsto`, `defect_zero_of_insertTwo_reconstructs`,
`insertTwo_not_reconstruct` (aveugle à la position radiale : `insertTwo_not_reconstruct_onLine_pair`), `complement_modification_tendsto`, `grouped_profiles_not_identically_zero`,
`hypothetical_mirror_pair_insertion_excluded`, `no_representation_carries_intruder`, `authentic_weight_rigid`. Correction majeure de l'auteur : interdire une insertion dans une représentation
complète ne suffit pas à interdire une rupture du régime ; une insertion ON supplémentaire provoque elle aussi un défaut de reconstruction ; ce défaut doit être distingué de l'effet propre
d'une paire miroir. Toutes les insertions sont HYPOTHÉTIQUES (aucun vrai zéro). Un résidu défini par différence n'est jamais une compensation démontrée admissible.

## Contrôles (8/8 PASS) et mesures (18)

- PASS — insertion (deux membres distincts, rangs décalés de deux) : r'_{N+2} = r_N − Δ et D'_{k+2} = D_k − 2⟨Δ,c_k⟩ ; remplacement : r''_{N+1} = r_N − (Δ − c_j) ; contrôle ON : mêmes identités (section 22 ; aveugles à β) : 50 configurations × 4 supports
- PASS — D'_1 invariant par insertion (paire ou ON) sur tous les supports (insertTwo_collectiveGain_one) : identité
- PASS — insertion ≠ remplacement : les défauts Δ_ins = d_bas + d_haut et Δ_rep = Δ_ins − c_j diffèrent sur chaque support (‖Δ_ins − Δ_rep‖ = ‖c_j‖ > 0) : distinction tenue
- PASS — défaut d'insertion non nul pour la paire miroir ET pour le contrôle ON (deux membres ON à même hauteur) sur tous les supports : une insertion ON provoque elle aussi un défaut de reconstruction (correction de l'auteur, relecture E184) : min ‖Δ_pair‖ = 2.898e-02, min ‖Δ_ON‖ = 2.893e-02
- PASS — [lissé, représentation acquise] résidu après insertion = ε_5000 − Δ exactement (paire et contrôle ON) ; Δ_pair et Δ_ON non identiquement nuls sur la grille (hypothetical_mirror_pair_smoothed_not_identically_zero ; insertTwo_residual_tendsto) : d=0.02: max|Δ_pair| 1.357e-03, max|Δ_ON| 1.336e-03, max|Δ_pair − Δ_ON| 2.250e-05, max|ε_5000| 2.6e-05 ; d=0.05: max|Δ_pair| 1.474e-03, max|Δ_ON| 1.336e-03, max|Δ_pair − Δ_ON| 1.427e-04, max|ε_5000| 2.6e-05 ; d=0.1: max|Δ_pair| 1.931e-03, max|Δ_ON| 1.336e-03, max|Δ_pair − Δ_ON| 6.016e-04, max|ε_5000| 2.6e-05 ; d=0.2: max|Δ_pair| 4.280e-03, max|Δ_ON| 1.336e-03, max|Δ_pair − Δ_ON| 2.951e-03, max|ε_5000| 2.6e-05 ; d=0.3: max|Δ_pair| 1.050e-02, max|Δ_ON| 1.336e-03, max|Δ_pair − Δ_ON| 9.175e-03, max|ε_5000| 2.6e-05
- PASS — chaînes de 3/4/10/12 : la compensation interne médiane décroît avec la longueur (E184 : 0,43 → 0,21 ; valeurs à conserver dans l'analyse) : L=3: 0.433 / L=4: 0.386 / L=10: 0.228 / L=12: 0.206
- PASS — ⟨Δ, c_k⟩ = Σ_fenêtres [cosinus de différence + cosinus de somme pondérés] + résidu (points hors fenêtres) — identité sur support 1229, Δ = paire (bas + haut) : 24 décompositions (d ∈ {0,05 ; 0,2}, k ∈ {1, 10}, 6 types de fenêtres)
- PASS — ajustement du complément (299 coefficients réels libres) sur le support initial : résidu relatif ≈ 0 sur ce support (système sous-déterminé) ; sans réajustement, le résidu relatif sur les supports suivants (100/300/1229) n'est pas nul : 18 ajustements
- mesure : support 16 — ‖Δ_pair‖/‖Δ_ON‖ (min/méd/max) ; déformation propre de la paire ‖Δ_pair − Δ_ON‖/‖Δ_ON‖ (méd ; par d : d=0.02: 0.002, d=0.05: 0.013, d=0.1: 0.053, d=0.2: 0.218, d=0.3: 0.518) ; cos(Δ_pair, Δ_ON) (min) : 1.002/1.045/1.502 ; 0.053 ; 0.981 — le défaut d'insertion est commun aux deux ; seule la différence Δ_pair − Δ_ON isole la modification conjointe des phases et amplitudes
- mesure : support 16 — gains des deux membres insérés et de toute la suite : D'_{p+1} − D'_1 (haut, max), D'_p − D'_1 (bas, max), contrôle ON max(D'_p, D'_{p+1}) − D'_1 (max) ; rangs ultérieurs D'_{k+2} > D'_1 : paire 0/11330, ON 0/11330 ; variation max des gains ultérieurs |D'_{k+2} − D_k| (paire méd / ON méd) : -0.0861 ; -0.0854 ; -0.0857 ; 0.0031 / 0.0028 — toute la suite est modifiée par 2⟨Δ,c_k⟩, pour la paire comme pour le contrôle ON
- mesure : support 100 — ‖Δ_pair‖/‖Δ_ON‖ (min/méd/max) ; déformation propre de la paire ‖Δ_pair − Δ_ON‖/‖Δ_ON‖ (méd ; par d : d=0.02: 0.006, d=0.05: 0.036, d=0.1: 0.148, d=0.2: 0.640, d=0.3: 1.643) ; cos(Δ_pair, Δ_ON) (min) : 1.005/1.140/2.646 ; 0.148 ; 0.967 — le défaut d'insertion est commun aux deux ; seule la différence Δ_pair − Δ_ON isole la modification conjointe des phases et amplitudes
- mesure : support 100 — gains des deux membres insérés et de toute la suite : D'_{p+1} − D'_1 (haut, max), D'_p − D'_1 (bas, max), contrôle ON max(D'_p, D'_{p+1}) − D'_1 (max) ; rangs ultérieurs D'_{k+2} > D'_1 : paire 2/11330, ON 0/11330 ; variation max des gains ultérieurs |D'_{k+2} − D_k| (paire méd / ON méd) : -0.8137 ; -0.8089 ; -0.8105 ; 0.0291 / 0.0255 — toute la suite est modifiée par 2⟨Δ,c_k⟩, pour la paire comme pour le contrôle ON
- mesure : support 300 — ‖Δ_pair‖/‖Δ_ON‖ (min/méd/max) ; déformation propre de la paire ‖Δ_pair − Δ_ON‖/‖Δ_ON‖ (méd ; par d : d=0.02: 0.009, d=0.05: 0.056, d=0.1: 0.231, d=0.2: 1.041, d=0.3: 2.841) ; cos(Δ_pair, Δ_ON) (min) : 1.008/1.223/3.857 ; 0.231 ; 0.965 — le défaut d'insertion est commun aux deux ; seule la différence Δ_pair − Δ_ON isole la modification conjointe des phases et amplitudes
- mesure : support 300 — gains des deux membres insérés et de toute la suite : D'_{p+1} − D'_1 (haut, max), D'_p − D'_1 (bas, max), contrôle ON max(D'_p, D'_{p+1}) − D'_1 (max) ; rangs ultérieurs D'_{k+2} > D'_1 : paire 0/11330, ON 0/11330 ; variation max des gains ultérieurs |D'_{k+2} − D_k| (paire méd / ON méd) : -3.6096 ; -3.5724 ; -3.5966 ; 0.0615 / 0.0280 — toute la suite est modifiée par 2⟨Δ,c_k⟩, pour la paire comme pour le contrôle ON
- mesure : support 1229 — ‖Δ_pair‖/‖Δ_ON‖ (min/méd/max) ; déformation propre de la paire ‖Δ_pair − Δ_ON‖/‖Δ_ON‖ (méd ; par d : d=0.02: 0.014, d=0.05: 0.086, d=0.1: 0.362, d=0.2: 1.727, d=0.3: 5.168) ; cos(Δ_pair, Δ_ON) (min) : 1.013/1.354/6.169 ; 0.362 ; 0.967 — le défaut d'insertion est commun aux deux ; seule la différence Δ_pair − Δ_ON isole la modification conjointe des phases et amplitudes
- mesure : support 1229 — gains des deux membres insérés et de toute la suite : D'_{p+1} − D'_1 (haut, max), D'_p − D'_1 (bas, max), contrôle ON max(D'_p, D'_{p+1}) − D'_1 (max) ; rangs ultérieurs D'_{k+2} > D'_1 : paire 0/11330, ON 0/11330 ; variation max des gains ultérieurs |D'_{k+2} − D_k| (paire méd / ON méd) : -13.4502 ; -13.3030 ; -13.3051 ; 0.4566 / 0.3239 — toute la suite est modifiée par 2⟨Δ,c_k⟩, pour la paire comme pour le contrôle ON
- mesure : chaînes de 3 avec complément (297) — compensation interne |Σc|/Σ|c| (méd) ; cos(chaîne, complément) (méd/min) ; ‖S‖/(‖chaîne‖ + ‖complément‖) (méd) ; classes mod 6 des événements de la chaîne (0/2/4, total) ; magnitudes Σ⌊g/6⌋ (méd) : 0.433 ; -0.001/-0.016 ; 0.963 ; 313/290/288 ; 2 — la compensation collective par le complément est substantielle (médianes 0,43 → 0,21 de E184 conservées dans l'analyse) ; le complément lu par différence contient le résidu
- mesure : chaînes de 4 avec complément (296) — compensation interne |Σc|/Σ|c| (méd) ; cos(chaîne, complément) (méd/min) ; ‖S‖/(‖chaîne‖ + ‖complément‖) (méd) ; classes mod 6 des événements de la chaîne (0/2/4, total) ; magnitudes Σ⌊g/6⌋ (méd) : 0.386 ; -0.001/-0.017 ; 0.957 ; 416/385/383 ; 3 — la compensation collective par le complément est substantielle (médianes 0,43 → 0,21 de E184 conservées dans l'analyse) ; le complément lu par différence contient le résidu
- mesure : chaînes de 10 avec complément (290) — compensation interne |Σc|/Σ|c| (méd) ; cos(chaîne, complément) (méd/min) ; ‖S‖/(‖chaîne‖ + ‖complément‖) (méd) ; classes mod 6 des événements de la chaîne (0/2/4, total) ; magnitudes Σ⌊g/6⌋ (méd) : 0.228 ; -0.000/-0.015 ; 0.935 ; 1029/936/935 ; 8 — la compensation collective par le complément est substantielle (médianes 0,43 → 0,21 de E184 conservées dans l'analyse) ; le complément lu par différence contient le résidu
- mesure : chaînes de 12 avec complément (288) — compensation interne |Σc|/Σ|c| (méd) ; cos(chaîne, complément) (méd/min) ; ‖S‖/(‖chaîne‖ + ‖complément‖) (méd) ; classes mod 6 des événements de la chaîne (0/2/4, total) ; magnitudes Σ⌊g/6⌋ (méd) : 0.206 ; -0.000/-0.014 ; 0.930 ; 1224/1116/1116 ; 9 — la compensation collective par le complément est substantielle (médianes 0,43 → 0,21 de E184 conservées dans l'analyse) ; le complément lu par différence contient le résidu
- mesure : d = 0.05, interaction ⟨Δ, c_1⟩ (total +0.1660) — par type de fenêtre : nombre, part des points couverts, Σ cos-différence, Σ cos-somme, résidu hors fenêtres, annulation médiane |Σcos_d|/Σ|cos_d| par fenêtre (battement : longueur log d'un demi-tour 0.077) : 12: 102 fen., 1.00, +0.1284, +0.0836, -0.0460, 1.000 ; 24: 51 fen., 1.00, +0.1284, +0.0836, -0.0460, 0.867 ; 36: 34 fen., 1.00, +0.1284, +0.0836, -0.0460, 0.699 ; battement×1: 60 fen., 0.99, +0.1158, +0.0625, -0.0123, 0.729 ; battement×2: 36 fen., 0.99, +0.1211, +0.0589, -0.0141, 0.081 ; battement×4: 20 fen., 1.00, +0.1113, +0.0593, -0.0046, 0.086 — l'annulation observée augmente avec la longueur de battement couverte ; aucune borne uniforme n'en découle
- mesure : d = 0.05, interaction ⟨Δ, c_10⟩ (total +0.3479) — par type de fenêtre : nombre, part des points couverts, Σ cos-différence, Σ cos-somme, résidu hors fenêtres, annulation médiane |Σcos_d|/Σ|cos_d| par fenêtre (battement : longueur log d'un demi-tour 0.637) : 12: 102 fen., 1.00, +0.3481, +0.0058, -0.0060, 1.000 ; 24: 51 fen., 1.00, +0.3481, +0.0058, -0.0060, 1.000 ; 36: 34 fen., 1.00, +0.3481, +0.0058, -0.0060, 1.000 ; battement×1: 13 fen., 1.00, +0.3491, -0.0012, +0.0000, 0.505 ; battement×2: 7 fen., 1.00, +0.3491, -0.0012, +0.0000, 0.049 ; battement×4: 4 fen., 1.00, +0.3491, -0.0012, +0.0000, 0.231 — l'annulation observée augmente avec la longueur de battement couverte ; aucune borne uniforme n'en découle
- mesure : d = 0.2, interaction ⟨Δ, c_1⟩ (total +0.4586) — par type de fenêtre : nombre, part des points couverts, Σ cos-différence, Σ cos-somme, résidu hors fenêtres, annulation médiane |Σcos_d|/Σ|cos_d| par fenêtre (battement : longueur log d'un demi-tour 0.077) : 12: 102 fen., 1.00, +0.3427, +0.2505, -0.1346, 1.000 ; 24: 51 fen., 1.00, +0.3427, +0.2505, -0.1346, 0.869 ; 36: 34 fen., 1.00, +0.3427, +0.2505, -0.1346, 0.695 ; battement×1: 60 fen., 0.99, +0.2791, +0.1924, -0.0129, 0.733 ; battement×2: 36 fen., 0.99, +0.2859, +0.1878, -0.0152, 0.081 ; battement×4: 20 fen., 1.00, +0.2750, +0.1884, -0.0048, 0.084 — l'annulation observée augmente avec la longueur de battement couverte ; aucune borne uniforme n'en découle
- mesure : d = 0.2, interaction ⟨Δ, c_10⟩ (total +0.9983) — par type de fenêtre : nombre, part des points couverts, Σ cos-différence, Σ cos-somme, résidu hors fenêtres, annulation médiane |Σcos_d|/Σ|cos_d| par fenêtre (battement : longueur log d'un demi-tour 0.637) : 12: 102 fen., 1.00, +1.0063, +0.0094, -0.0174, 1.000 ; 24: 51 fen., 1.00, +1.0063, +0.0094, -0.0174, 1.000 ; 36: 34 fen., 1.00, +1.0063, +0.0094, -0.0174, 1.000 ; battement×1: 13 fen., 1.00, +1.0093, -0.0110, +0.0000, 0.531 ; battement×2: 7 fen., 1.00, +1.0093, -0.0110, +0.0000, 0.053 ; battement×4: 4 fen., 1.00, +1.0093, -0.0110, +0.0000, 0.270 — l'annulation observée augmente avec la longueur de battement couverte ; aucune borne uniforme n'en découle
- mesure : ajustement sur 16 premiers puis test SANS réajustement — résidu relatif ‖−Δ − C^Tδ‖/‖Δ‖ (coefficients réels : méd par support 16/100/300/1229 ; essai 1 arrondi entier δm ∈ ℕ : méd ; essai 2 descente par coordonnées δm ∈ ℕ : méd) ; max|δ| réel (méd) ; multiplicités modifiées essai 1 / essai 2 (méd, max) ; sur les cas où l'essai 2 modifie des multiplicités : résidu min sur le support d'ajustement, résidu min hors de ce support : réels 0.000/1.051/1.072/1.084 ; essai 1 1.000/1.000/1.000/1.000 ; essai 2 0.046/1.328/1.355/1.273 ; 0.40 ; 0 (5) / 40 (68) ; 0.015 ; 1.052 — certains ajustements entiers MODIFIENT des multiplicités et abaissent le résidu sur le support d'ajustement ; hors de ce support, sans réajustement, le défaut de reconstruction reste de l'ordre de ‖Δ‖ ; deux ajustements essayés ne sont pas une recherche exhaustive ; un résidu par différence n'est pas une compensation démontrée
- mesure : ajustement sur 100 premiers puis test SANS réajustement — résidu relatif ‖−Δ − C^Tδ‖/‖Δ‖ (coefficients réels : méd par support 16/100/300/1229 ; essai 1 arrondi entier δm ∈ ℕ : méd ; essai 2 descente par coordonnées δm ∈ ℕ : méd) ; max|δ| réel (méd) ; multiplicités modifiées essai 1 / essai 2 (méd, max) ; sur les cas où l'essai 2 modifie des multiplicités : résidu min sur le support d'ajustement, résidu min hors de ce support : réels 0.000/0.000/1.165/1.347 ; essai 1 0.759/0.742/1.081/1.193 ; essai 2 0.270/0.296/1.292/1.447 ; 1.12 ; 36 (97) / 101 (157) ; 0.174 ; 1.147 — certains ajustements entiers MODIFIENT des multiplicités et abaissent le résidu sur le support d'ajustement ; hors de ce support, sans réajustement, le défaut de reconstruction reste de l'ordre de ‖Δ‖ ; deux ajustements essayés ne sont pas une recherche exhaustive ; un résidu par différence n'est pas une compensation démontrée

## 1. Insertion contre remplacement ; paire miroir contre contrôle ON (support 1229, d et rang)

| a | L | j | p | d | ‖Δ_pair‖ | ‖Δ_ON‖ | ‖Δ_pair − Δ_ON‖ | ‖Δ_rep‖ | D'_p − D'_1 (bas) | D'_{p+1} − D'_1 (haut) | ON : max − D'_1 | ultérieurs violés paire / ON |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 2 | 3 | 3 | 4 | 0.02 | 3.5790 | 3.5323 | 0.0480 | 4.0529 | -15.9685 | -24.3717 | -16.8802 | 0 / 0 sur 297 |
| 2 | 3 | 3 | 4 | 0.05 | 3.8280 | 3.5323 | 0.3038 | 4.2686 | -15.0405 | -27.1945 | -16.8802 | 0 / 0 sur 297 |
| 2 | 3 | 3 | 4 | 0.1 | 4.7748 | 3.5323 | 1.2711 | 5.1154 | -14.1927 | -36.3741 | -16.8802 | 0 / 0 sur 297 |
| 2 | 3 | 3 | 4 | 0.2 | 9.5153 | 3.5323 | 6.0645 | 9.6318 | -13.5960 | -105.5858 | -16.8802 | 0 / 0 sur 297 |
| 2 | 3 | 3 | 4 | 0.3 | 21.5109 | 3.5323 | 18.1149 | 21.4808 | -13.4452 | -479.8819 | -16.8802 | 0 / 0 sur 297 |
| 10 | 3 | 11 | 12 | 0.02 | 1.8298 | 1.8059 | 0.0247 | 2.2973 | -14.6141 | -17.0661 | -14.9681 | 0 / 0 sur 289 |
| 10 | 3 | 11 | 12 | 0.05 | 1.9579 | 1.8059 | 0.1562 | 2.4212 | -14.2341 | -18.0708 | -14.9681 | 0 / 0 sur 289 |
| 10 | 3 | 11 | 12 | 0.1 | 2.4448 | 1.8059 | 0.6534 | 2.8957 | -13.8544 | -21.1265 | -14.9681 | 0 / 0 sur 289 |
| 10 | 3 | 11 | 12 | 0.2 | 4.8844 | 1.8059 | 3.1195 | 5.3112 | -13.5379 | -42.0376 | -14.9681 | 0 / 0 sur 289 |
| 10 | 3 | 11 | 12 | 0.3 | 11.0643 | 1.8059 | 9.3268 | 11.4861 | -13.4355 | -147.8423 | -14.9681 | 0 / 0 sur 289 |
| 100 | 3 | 101 | 102 | 0.02 | 0.4213 | 0.4157 | 0.0057 | 0.4157 | -13.3653 | -13.4635 | -13.3696 | 0 / 0 sur 199 |
| 100 | 3 | 101 | 102 | 0.05 | 0.4510 | 0.4157 | 0.0362 | 0.4428 | -13.3627 | -13.4845 | -13.3696 | 0 / 0 sur 199 |
| 100 | 3 | 101 | 102 | 0.1 | 0.5638 | 0.4157 | 0.1514 | 0.5482 | -13.3634 | -13.5702 | -13.3696 | 0 / 0 sur 199 |
| 100 | 3 | 101 | 102 | 0.2 | 1.1296 | 0.4157 | 0.7231 | 1.1008 | -13.3688 | -14.3836 | -13.3696 | 0 / 0 sur 199 |
| 100 | 3 | 101 | 102 | 0.3 | 2.5643 | 0.4157 | 2.1638 | 2.5311 | -13.3728 | -19.3292 | -13.3696 | 0 / 0 sur 199 |

Lecture : insertion (famille conservée, rangs décalés de deux, défaut Δ = d_bas + d_haut) et remplacement (membre j retiré, défaut Δ − c_j) sont deux opérations distinctes. Le défaut
d'insertion existe pour la paire miroir ET pour deux contributions ON à même hauteur, mêmes multiplicités, même canal : il lit l'ajout d'une contribution, pas l'écart à la ligne.
Seule la différence Δ_pair − Δ_ON isole la modification conjointe des phases et des amplitudes due à la position radiale (elle croît avec d). Ce contrôle ne représente pas une autre
famille de vrais zéros.

## 2. Chaînes de 3/4/10/12 avec leur complément (grille logarithmique, canal brut, S = R − c_1)

| L | chaînes | compensation interne médiane | cos(chaîne, complément) méd / min | ‖S‖/(‖chaîne‖+‖complément‖) méd | classes 0/2/4 | Σ magnitudes méd |
|---|---|---|---|---|---|---|
| 3 | 297 | 0.433 | -0.001 / -0.016 | 0.963 | 313/290/288 | 2 |
| 4 | 296 | 0.386 | -0.001 / -0.017 | 0.957 | 416/385/383 | 3 |
| 10 | 290 | 0.228 | -0.000 / -0.015 | 0.935 | 1029/936/935 | 8 |
| 12 | 288 | 0.206 | -0.000 / -0.014 | 0.930 | 1224/1116/1116 | 9 |

Lecture : la compensation interne décroît avec la longueur (0,43 → 0,21, valeurs d'E184 conservées) : compensation collective substantielle, à garder dans l'analyse ; le complément (lu
par différence, résidu compris) est en général anticorrélé à la chaîne ; magnitudes et classes mod 6 des événements sont conservées et rapportées.

## 3. Deux cosinus pondérés de ⟨Δ, c_k⟩ par fenêtres (12/24/36 premiers ; fenêtres adaptées aux battements : longueur logarithmique = 1, 2, 4 demi-tours de battement π/|T_Δ − T_k|), résidu hors fenêtres

| d | k | fenêtre | nombre | couverture | Σ cos-diff | Σ cos-somme | résidu | annulation médiane |
|---|---|---|---|---|---|---|---|---|
| 0.05 | 1 | 12 | 102 | 1.00 | +0.1284 | +0.0836 | -0.0460 | 1.000 |
| 0.05 | 1 | 24 | 51 | 1.00 | +0.1284 | +0.0836 | -0.0460 | 0.867 |
| 0.05 | 1 | 36 | 34 | 1.00 | +0.1284 | +0.0836 | -0.0460 | 0.699 |
| 0.05 | 1 | battement×1 | 60 | 0.99 | +0.1158 | +0.0625 | -0.0123 | 0.729 |
| 0.05 | 1 | battement×2 | 36 | 0.99 | +0.1211 | +0.0589 | -0.0141 | 0.081 |
| 0.05 | 1 | battement×4 | 20 | 1.00 | +0.1113 | +0.0593 | -0.0046 | 0.086 |
| 0.05 | 10 | 12 | 102 | 1.00 | +0.3481 | +0.0058 | -0.0060 | 1.000 |
| 0.05 | 10 | 24 | 51 | 1.00 | +0.3481 | +0.0058 | -0.0060 | 1.000 |
| 0.05 | 10 | 36 | 34 | 1.00 | +0.3481 | +0.0058 | -0.0060 | 1.000 |
| 0.05 | 10 | battement×1 | 13 | 1.00 | +0.3491 | -0.0012 | +0.0000 | 0.505 |
| 0.05 | 10 | battement×2 | 7 | 1.00 | +0.3491 | -0.0012 | +0.0000 | 0.049 |
| 0.05 | 10 | battement×4 | 4 | 1.00 | +0.3491 | -0.0012 | +0.0000 | 0.231 |
| 0.2 | 1 | 12 | 102 | 1.00 | +0.3427 | +0.2505 | -0.1346 | 1.000 |
| 0.2 | 1 | 24 | 51 | 1.00 | +0.3427 | +0.2505 | -0.1346 | 0.869 |
| 0.2 | 1 | 36 | 34 | 1.00 | +0.3427 | +0.2505 | -0.1346 | 0.695 |
| 0.2 | 1 | battement×1 | 60 | 0.99 | +0.2791 | +0.1924 | -0.0129 | 0.733 |
| 0.2 | 1 | battement×2 | 36 | 0.99 | +0.2859 | +0.1878 | -0.0152 | 0.081 |
| 0.2 | 1 | battement×4 | 20 | 1.00 | +0.2750 | +0.1884 | -0.0048 | 0.084 |
| 0.2 | 10 | 12 | 102 | 1.00 | +1.0063 | +0.0094 | -0.0174 | 1.000 |
| 0.2 | 10 | 24 | 51 | 1.00 | +1.0063 | +0.0094 | -0.0174 | 1.000 |
| 0.2 | 10 | 36 | 34 | 1.00 | +1.0063 | +0.0094 | -0.0174 | 1.000 |
| 0.2 | 10 | battement×1 | 13 | 1.00 | +1.0093 | -0.0110 | +0.0000 | 0.531 |
| 0.2 | 10 | battement×2 | 7 | 1.00 | +1.0093 | -0.0110 | +0.0000 | 0.053 |
| 0.2 | 10 | battement×4 | 4 | 1.00 | +1.0093 | -0.0110 | +0.0000 | 0.270 |

Lecture : sur une fenêtre de 12 événements le battement est souvent < 1/2 demi-tour (annulation ≈ 1 : peu de compensation OBSERVÉE, aucune impossibilité) ; les fenêtres adaptées aux battements
(≥ 1 demi-tour) montrent une annulation plus forte ; aucune borne uniforme n'en découle (E182 corrigée).

## 4. Complément ajusté sur un support initial, testé sans réajustement ; coefficients réels contre multiplicités admissibles

| d | p | ajusté sur | résidu rel. réel 16/100/300/1229 | essai 1 (arrondi) 16/100/300/1229 | essai 2 (descente) 16/100/300/1229 | max |δ| réel | modifiées essai 1 / essai 2 | δm max essai 2 |
|---|---|---|---|---|---|---|---|---|
| 0.05 | 3 | 16 | 0.000/1.048/1.072/1.147 | 0.770/1.015/1.040/1.024 | 0.018/1.207/1.269/1.273 | 0.97 | 3 / 68 | 2 |
| 0.05 | 3 | 100 | 0.000/0.000/1.182/1.427 | 0.729/0.755/1.120/1.264 | 0.246/0.296/1.255/1.461 | 2.62 | 79 / 133 | 5 |
| 0.05 | 11 | 16 | 0.000/1.070/1.119/1.084 | 1.000/1.000/1.000/1.000 | 0.046/1.380/1.486/1.416 | 0.39 | 0 / 38 | 1 |
| 0.05 | 11 | 100 | 0.000/0.000/1.198/1.400 | 0.654/0.668/1.196/1.349 | 0.270/0.238/1.376/1.613 | 0.99 | 29 / 94 | 3 |
| 0.05 | 51 | 16 | 0.000/1.077/1.132/1.154 | 1.000/1.000/1.000/1.000 | 0.141/1.728/1.746/1.828 | 0.15 | 0 / 24 | 1 |
| 0.05 | 51 | 100 | 0.000/0.000/1.070/1.407 | 1.000/1.000/1.000/1.000 | 0.605/0.620/1.305/1.483 | 0.42 | 0 / 40 | 2 |
| 0.1 | 3 | 16 | 0.000/1.032/1.056/1.104 | 0.741/1.002/1.029/1.014 | 0.018/1.175/1.220/1.194 | 1.02 | 4 / 63 | 2 |
| 0.1 | 3 | 100 | 0.000/0.000/1.165/1.347 | 0.759/0.736/1.081/1.193 | 0.239/0.293/1.236/1.363 | 2.89 | 85 / 138 | 5 |
| 0.1 | 11 | 16 | 0.000/1.065/1.097/1.054 | 1.000/1.000/1.000/1.000 | 0.053/1.293/1.402/1.281 | 0.40 | 0 / 40 | 1 |
| 0.1 | 11 | 100 | 0.000/0.000/1.192/1.339 | 0.724/0.680/1.195/1.315 | 0.226/0.211/1.320/1.492 | 1.12 | 36 / 101 | 3 |
| 0.1 | 51 | 16 | 0.000/1.069/1.106/1.108 | 1.000/1.000/1.000/1.000 | 0.169/1.648/1.586/1.577 | 0.16 | 0 / 19 | 1 |
| 0.1 | 51 | 100 | 0.000/0.000/1.052/1.351 | 1.000/1.000/1.000/1.000 | 0.556/0.550/1.292/1.447 | 0.46 | 0 / 45 | 2 |
| 0.2 | 3 | 16 | 0.000/0.992/1.024/1.035 | 0.744/0.992/1.010/1.001 | 0.015/1.071/1.080/1.052 | 1.21 | 5 / 65 | 2 |
| 0.2 | 3 | 100 | 0.000/0.000/1.125/1.188 | 0.723/0.742/1.063/1.097 | 0.280/0.326/1.148/1.182 | 4.09 | 97 / 157 | 7 |
| 0.2 | 11 | 16 | 0.000/1.051/1.050/1.012 | 1.000/1.000/1.000/1.000 | 0.038/1.328/1.252/1.102 | 0.46 | 0 / 45 | 1 |
| 0.2 | 11 | 100 | 0.000/0.000/1.178/1.216 | 0.788/0.558/1.210/1.236 | 0.223/0.174/1.324/1.323 | 1.66 | 54 / 132 | 4 |
| 0.2 | 51 | 16 | 0.000/1.049/1.052/1.035 | 1.000/1.000/1.000/1.000 | 0.143/1.417/1.355/1.219 | 0.17 | 0 / 27 | 1 |
| 0.2 | 51 | 100 | 0.000/0.000/1.006/1.236 | 1.321/1.033/1.049/1.094 | 0.421/0.422/1.147/1.268 | 0.67 | 6 / 72 | 3 |

Lecture (corrigée, auteur, 2026-10-08) : des coefficients réels libres représentent −Δ sur le support d'ajustement (système sous-déterminé) et échouent sur les supports suivants sans
réajustement. Les ajustements à multiplicités admissibles (entières, ≥ 1 : aucun membre retiré) MODIFIENT effectivement des multiplicités dans plusieurs cas (jusqu'à une centaine de membres
sur l'ajustement à 100 premiers) et abaissent le résidu sur le support d'ajustement ; hors de ce support, sans réajustement, le défaut de reconstruction reste de l'ordre de ‖Δ‖ (résidu relatif
proche de 1 ou supérieur). Deux ajustements essayés (arrondi, descente par coordonnées) ne constituent pas une recherche exhaustive des multiplicités admissibles. Rigidité compilée : dans
toute représentation spectrale du canal lissé, un intrus a le poids nul et chaque membre authentique garde sa multiplicité (`no_representation_carries_intruder`, `authentic_weight_rigid`) ;
cette unicité ne prouve pas que la famille authentique est ON.

## Bilan

Compilé (build principal) : exclusion d'une insertion dans une famille complète par unicité de la limite, instance lissée point par point et par coordonnée, non-annulation d'une paire
hypothétique, obligation exacte du complément (somme vers −Δ), rigidité spectrale (aucun intrus, multiplicités fixes). Mesuré : le défaut d'insertion est commun à la paire miroir et au
contrôle ON ; la déformation propre de la paire est la différence Δ_pair − Δ_ON ; la compensation collective par le complément est substantielle (0,43 → 0,21) ; les repondérations
entières essayées modifient des multiplicités et abaissent le résidu sur le support d'ajustement, mais leur défaut de reconstruction hors de ce support reste de l'ordre de ‖Δ‖ (recherche non
exhaustive). Non démontré : qu'un membre OFF de la famille AUTHENTIQUE (sans insertion) contredise la reconstruction ; borne uniforme des cosinus de
l'interaction par fenêtre adaptée aux battements.
