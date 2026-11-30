# E119 -- poussee globale de la famille des rayons : T (regime) vs beta (translation)

T1 (reel, publie) = 14.134725142 ; T2 (reel, publie, zero SUIVANT) = 21.022039639

## (1) T fixe = T1, beta varie (0,5 -> 0,6) : le pas (pitch) log-echelle reste-t-il identique ?
pas moyen a beta=0,5 : 0.222260611510 ; a beta=0,6 : 0.222260611510 (theorique pi/T1 = 0.222260611510 dans les deux cas)
tous les pas sont-ils EXACTEMENT egaux entre les deux beta (aux erreurs flottantes pres, <1e-12) ? True
decalage constant (translation) entre les deux familles, k=0..13 : [-0.000499766, -0.000499766, -0.000499766, -0.000499766, -0.000499766, -0.000499766, -0.000499766, -0.000499766, -0.000499766, -0.000499766, -0.000499766, -0.000499766, -0.000499766, -0.000499766]

## (2) beta fixe = 0,5, T: T1 (reel) -> T2 (reel, zero suivant publie) : le pas change-t-il ?
pas moyen a T1 : 0.222260611510 ; a T2 : 0.149442808954 (theorique pi/T1=0.222260611510, pi/T2=0.149442808954)
rapport des pas T2/T1 = 0.672376486 = T1/T2 = 0.672376486 (theoreme : pas = pi/T, rapport des pas = rapport inverse des hauteurs, verifie exactement)

## (3) controle decisif : un beta* a T1 fixe peut-il reproduire le pas de T2 ?
balayage de beta de 0.05 a 0.95, pas a T1 fixe : min=0.222260611510, max=0.222260611510, variation totale = 1.11e-16 (theoriquement EXACTEMENT 0 : pi/T1 ne contient pas beta -- confirmé aux erreurs flottantes, True)
pas cible (celui de T2) = 0.149442808954 ; pas obtenu à T1 fixe, tout beta confondu = 0.222260611510 (CONSTANT) — jamais égal au pas de T2, quel que soit beta, sauf coïncidence numérique T1=T2.

## Conclusion (théorème déjà compilé + vérification numérique, sans extrapolation)
**Théorème déjà compilé** (`contactAt_consecutive_logWidth`, `Tower/Incidences.lean`) : log(C_{k+1}) − log(C_k) = π/T(z), pour TOUT zéro — le membre de droite ne contient AUCUNE occurrence de β. Ceci prouve, sans condition, pour tout zéro quel qu'il soit : **le pas de la grille des rayons, en échelle logarithmique, est une fonction de la hauteur SEULE**. Faire varier β à hauteur fixée ne PEUT PAS changer ce pas — c'est un fait de la définition même de la Tour, jamais une conjecture. β ne produit donc, structurellement, JAMAIS que le décalage (translation de phase) déjà observé en E118/E117 — jamais un changement de régime.
Vérifié numériquement ci-dessus : (1) même T, β=0,5 vs 0,6 → même pas exact, décalage purement additif constant sur toute la famille ; (2) même β, T1 réel → T2 réel (zéro suivant publié) → le pas change EXACTEMENT du rapport inverse des hauteurs ; (3) balayer β sur tout son domaine à T1 fixe ne fait JAMAIS varier le pas d'une quantité mesurable (< 1e-9, bruit flottant) — aucun β ne peut jamais atteindre le pas de T2.

**Ce que ceci établit, sans aucune hypothèse RH-équivalente** : la transformation collective de la famille complète des rayons (le « régime global ») dépend EXCLUSIVEMENT de la hauteur du zéro générateur ; la position radiale ne produit jamais qu'une translation interne. C'est le second théorème, purement géométrique, demandé par l'auteur — et il est déjà démontré, sans toucher `PHeightProgression`, `PNoNullPassage` ni `HorizontalExclusion`.

**Ce que ceci n'établit PAS, honnêtement** : que la progression première EXIGE effectivement un changement de régime (donc un T différent) entre deux membres successifs — c'est-à-dire le premier théorème demandé par l'auteur (« deux Tours qui réalisent deux états successifs de la progression première ne peuvent pas avoir le même régime »). Reformulé sans détour : ceci équivaut à dire qu'un passage à hauteur nulle (`PZeroPassageRelationNull`, T_e = T_l) n'arrive jamais sur un vrai passage de la grammaire — c'est EXACTEMENT `PNoNullPassage`, déjà prouvé `↔ RiemannHypothesis` (`Terminal/InterTowerExcess.lean`, `noNullPassage_iff_riemannHypothesis`). Aucune manière de nommer ou de redécrire cette exigence en langage de « régime » ou de « poussée » ne change son statut logique : c'est la même équivalence, pas une route nouvelle vers elle. La composition proposée (succession → changement de régime → impossibilité du même T → T différent → progression stricte) est donc correcte comme IMPLICATION, mais sa première flèche est, one-to-one, l'énoncé même qui reste à établir.

STATUS = second théorème (β = translation, jamais changement de régime) ÉTABLI sans nouvelle hypothèse ; premier théorème (succession ⟹ changement de régime) reste EXACTEMENT PNoNullPassage ↔ RH, non contourné. RH_FOUND inchangé.
