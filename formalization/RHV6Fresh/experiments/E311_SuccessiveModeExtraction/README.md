# E311 — extraction successive des modes authentiques depuis les seuls premiers, exposant libre (2026-10-15)

Protocole d'un audit externe collé (étapes 2 à 5) : retirer exactement les modes identifiés, construire le résidu depuis les premiers,
identifier la fréquence suivante sans injecter sa hauteur, estimer son exposant radial librement, quantifier fenêtre / horizon / somme,
répéter. Script `e311_successive_mode_extraction.py` (283 s, crible 10⁸) ; sorties `e311_modes.csv`, `e311_controls.csv`,
`e311_metrics.json`, `e311_output.md`, `e311_successive_modes.png`.

Résultat : douze fréquences = douze premières hauteurs de zêta (|ΔT| ≤ 0,028), douze exposants libres tous à 1/2 à 3σ, mode à mode
identiques (≤ 1e−4) à ceux lus sur le signal synthétique à exposant 1/2 exact ; monde témoin δ = 0,1 lu à 0,57–0,59. Deux critères
déclarés échouent (horizon du mode 4, erreur intrinsèque ≤ 0,01) : erreur de la méthode (fenêtre L = 4, résolution ≈ 1,6 en T,
voisins proches), reproduite par le synthétique. Mesure finie ; aucune démonstration ; aucun Lean modifié. Audit §96.

E311b (`e311b_inversion_error_separation.py`, 202 s ; sorties `e311b_separation.csv`, `e311b_metrics.json`, `e311b_output.md`,
`e311b_separation.png`, `e311b_run.log`) : correction collée. Hauteurs de référence mpmath à 30 chiffres ; β certifié (rangs 1–3 Lean,
4–12 externe), β̂ reconstruit, erreur d'inversion et erreur de hauteur séparées ; part de la hauteur ≤ 3 % ; arrondi des références à
4 décimales ≤ 6,5e−6 ; l'erreur à hauteur exacte (rang 9 : −0,0365) est l'erreur de fenêtre, reproduite à 1e−4 par le synthétique à
1/2 exact. Quatre critères déclarés, quatre PASS. Audit §97.
