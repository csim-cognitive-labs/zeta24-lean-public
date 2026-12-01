# E091 -- correspondance ecart local (comptage direct) / ecart global (somme sur les zeros), 300 zeros publies

Enonce : methode 1 (pivot, meme cellule que E075/E089) x methode Tchebychev/Von Mangoldt PAR LA SOMME
sur l'ensemble des zeros disponibles (300, tronque), au lieu du comptage direct des premiers.

- controle interne : le rang de la reconstruction EXACTE (psi reelle) predit le nombre de premiers de la cellule a l'unite log(p_min) pres, arrondi : 295/300 (verifie que la methode de classification par unite log est correcte quand la source est exacte).
- CORRESPONDANCE DEMANDEE : le nombre de premiers predit par la somme TRONQUEE sur les 300 zeros egale le nombre de premiers reellement dans la cellule du pivot (methode 1) : 244/300

| tranche de rangs | correspondance | erreur relative mediane |ecart_tronque - ecart_exact| / unite |
|---|---|---|
| 1-50 | 46/50 | 0.06 |
| 51-100 | 48/50 | 0.17 |
| 101-150 | 41/50 | 0.23 |
| 151-200 | 37/50 | 0.39 |
| 201-250 | 40/50 | 0.27 |
| 251-300 | 32/50 | 0.40 |

## Constat
- Correspondance globale sur les 300 zeros : 244/300. Repartie par tranche de rang, elle se degrade avec le rang (voir table), exactement comme signale avant execution : la troncature a 300 zeros (hauteur max 541.8) ne resout plus finement l'ecart local a mesure que x croit (jusqu'a ~1993), l'erreur de troncature croissant avec x alors que la hauteur de troncature reste fixe.
- La ou la correspondance tient, elle relie deux methodes reellement distinctes (comptage direct des premiers, reconstruction globale par les zeros) sur le MEME pivot de la methode 1 -- c'est la bonne comparaison, contrairement a l'experience 3 rejetee (qui comparait a une construction etrangere). La ou elle ne tient pas, la cause identifiee est la troncature, pas une contradiction entre les deux methodes ni entre des theoremes.
- Aucun theoreme n'est touche : `psiRecoveredFromZeros_eq_psi` et `smoothed_riemann_explicit_formula` restent des identites exactes AVEC LA SOMME COMPLETE sur TOUS les zeros (theoreme, base rhv3_lean) ; la troncature a 300 est une limitation de CE script, jamais du theoreme lui-meme.

CORRESPONDENCE_GLOBAL = 244/300
STATUS = VERIFICATION -- correspondance partielle, degradee par la troncature a 300 zeros (attendu, signale avant execution)
