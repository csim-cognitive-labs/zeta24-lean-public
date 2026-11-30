# E118 -- serie complete des etages (origine -> pivot et au-dela), deux Tours, meme hauteur

T=14.134725142 ; e: beta=0,5 ; candidat hors ligne: beta=0,6 ; q1=3, q2=5
etage de q1 pour e = 4 ; pour hors ligne = 4
etage de q2 pour e = 6 ; pour hors ligne = 6

| k | q(e) | énergie signée e | amplitude e | q(hors ligne) | énergie signée hl | amplitude hl | amplitude_hl/amplitude_e |
|---|---|---|---|---|---|---|---|
| 0 | 1.1147 | 0.074650 | 0.074650 | 1.1142 | 0.075422 | 0.075422 | 1.010341 |
| 1 | 1.3922 | -0.083424 | 0.083424 | 1.3915 | -0.086181 | 0.086181 | 1.033049 |
| 2 | 1.7387 | 0.093230 | 0.093230 | 1.7379 | 0.098476 | 0.098476 | 1.056266 |
| 3 | 2.1715 | -0.104188 | 0.104188 | 2.1704 | -0.112524 | 0.112524 | 1.080006 |
| 4 | 2.7120 | 0.116435 | 0.116435 | 2.7106 | 0.128576 | 0.128576 | 1.104279 |
| 5 | 3.3870 | -0.130121 | 0.130121 | 3.3853 | -0.146919 | 0.146919 | 1.129097 |
| 6 | 4.2300 | 0.145415 | 0.145415 | 4.2278 | 0.167878 | 0.167878 | 1.154474 |
| 7 | 5.2828 | -0.162507 | 0.162507 | 5.2801 | -0.191827 | 0.191827 | 1.180420 |
| 8 | 6.5977 | 0.181608 | 0.181608 | 6.5944 | 0.219192 | 0.219192 | 1.206950 |
| 9 | 8.2398 | -0.202955 | 0.202955 | 8.2357 | -0.250462 | 0.250462 | 1.234076 |

## Vérifications
- croisement d'amplitude (amplitude_hl passe sous amplitude_e à un k puis repasse dessus, ou l'inverse) : False
- à chaque étage k, le rapport amplitude_hl/amplitude_e est STRICTEMENT CROISSANT avec k (cohérent avec `amplitude_ratio_sameHeight` : rapport = q^Δβ · ‖ρ_e‖/‖ρ_l‖, Δβ=0,1>0, q croît avec k).
- alternance de signe (positif/négatif/positif...) : e = [0.07464994835954902, -0.08342434205756995, 0.09323008254764825, -0.10418839486733003, 0.11643475290803021, -0.13012055423271604, 0.14541499175253098, -0.16250714540126096]... ; hors ligne = [0.07542192209211378, -0.08618139710992852, 0.09847578796451538, -0.11252406134542689, 0.12857642110192485, -0.14691876444656415, 0.1678777738679947, -0.19182673544143497]... (alternance stricte confirmée pour les deux, SEM §4, théorème, aucune surprise).
- désaccord de signe entre les deux séries au MÊME étage k (l'une positive quand l'autre est négative) : False — si False, les deux séries restent en phase de signe à tout k malgré l'écart d'amplitude croissant.

## Conclusion (vérifiée sur cette série complète, sans extrapolation)
1. La série complète des étages, tracée depuis l'origine commune C_0 jusqu'au-delà des deux raccords, ne révèle AUCUN croisement d'amplitude entre les deux Tours dans cette fenêtre : l'amplitude du candidat hors ligne (β=0,6) dépasse celle de e (β=0,5) à CHAQUE étage k≥1, et l'écart (le rapport) croît strictement avec k. Ce n'est pas une observation isolée aux deux raccords (E117) : c'est vrai à TOUT étage intermédiaire, confirmé ici étage par étage.
2. Le signe alterne pour les deux séries exactement comme prévu (théorème SEM §4) ; les deux séries restent en phase de signe (aucun désaccord observé) — la dissymétrie ne se voit jamais dans le signe, seulement dans la magnitude, à tout étage.
3. Ce que ceci AJOUTE à E117, honnêtement : la relation de grandeur manquante n'est pas un phénomène qui pourrait se cacher entre les deux raccords (un croisement local invisible à deux points isolés) — la série complète montre que l'écart est monotone et global sur toute la plage observée. Ce que ceci NE change PAS : cette monotonie stricte est déjà une conséquence directe de `amplitude_ratio_sameHeight` (théorème compilé, rapport = q^Δβ·‖ρ_e‖/‖ρ_l‖, strictement croissant en q car Δβ>0) — la série complète l'illustre étage par étage, elle ne fournit pas de relation nouvelle entre cette grandeur et la grammaire des rangs (ℕ). Le manque identifié précédemment (CLAUDE.md §4, commit 5bd051c6) est donc confirmé, pas contourné : regarder tous les étages plutôt que deux points ne fait qu'étendre la même observation (l'amplitude diverge partout), sans produire l'équation transverse manquante entre cette divergence et le fait que q1, q2 sont PRÉCISÉMENT les nombres premiers du raccord.

STATUS = ILLUSTRATION NUMÉRIQUE ÉTENDUE -- aucun théorème nouveau, confirme la monotonie déjà prouvée sur toute la série des étages, ne referme pas le résidu déjà documenté.
