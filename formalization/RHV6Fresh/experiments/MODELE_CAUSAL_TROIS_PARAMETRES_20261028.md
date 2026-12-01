# Modèle de causalités : amplitude, fréquence, calage (rencontres) attendus — REFAIT (2026-10-28)

**Remplace** `MODELE_CAUSAL_SERVICE_ECART_20261028.md` et le README de `E386` pour tout ce qui passait par la hauteur : ces conclusions sont
RETIRÉES sur ordre de l'auteur (la hauteur est une conséquence, pas une cause). Plan « mesurer la cohérence de phase aux premiers
jusqu'à 10⁷ » : RETIRÉ aussi. Seuls trois paramètres sont étudiés : amplitude, fréquence, calage. Les points de rencontre sont essentiels.

## 1. La cause racine commune
La demande exacte de chaque écart : la courbe des premiers a, à chaque premier, une cassure de pente de taille connue ; l'écart entre deux
cassures consécutives est la quantité à reconstituer. Elle est fixée par l'arithmétique seule. [C] (`gapDemand_eq_sum`, `primalEventAt`)
Les trois paramètres attendus du signal qui complète la demande sont ce que la demande exige, une fois les parts déjà fournies retirées.

## 2. Les trois paramètres, leurs causes racines, leur lecture
- **Fréquence attendue** — cause : la périodicité, le long de log p, de ce qui reste de la demande. Elle fixe l'espacement des
  rencontres (la cellule). Lue à l'aveugle sur les écarts réels avec une précision de 0,02 aux rangs 1 à 8. [X] (E386, E387)
- **Calage attendu = position des rencontres** — cause : où le reste de la demande, projeté sur cette fréquence, présente ses
  croisements par rapport aux cassures des premiers. Il est fixé par la fréquence et le poids exact ; la position radiale ne le déplace
  qu'à l'ordre un sur le carré de la fréquence. [C-formule] [X : décalage ≤ 0,1 cellule dans le contrefactuel]
- **Amplitude attendue** — cause : la taille que la part doit avoir à chaque écart pour que la somme tienne la demande ; elle porte la
  position radiale au premier ordre et la cumule avec log x (facteur multiplicatif par saut). [C] (`memberJoint_gap_step`) [X : pente lue
  0,057 pour un écart de 0,05 et 0,155 pour 0,15 dans le monde synthétique]
- **Relation entre les trois** : un vrai membre n'a pas trois degrés de liberté mais deux (fréquence et position radiale) ; son
  amplitude et son calage sont des fonctions de ces deux nombres. [C] (`jointTerm`, `smoothingPhase`) Le triplet attendu doit donc
  être réalisable : trois lectures, deux inconnues. C'est la compatibilité à tester, et elle ne se teste que sur l'amplitude car le calage
  est presque aveugle au radial.

## 3. Ce que E387 établit
1. Les trois paramètres lus sur les écarts réels sont ceux du monde construit par la formule (écart ≤ 0,002 sur l'amplitude, 0,003 rad sur le calage).
2. Sur le réel, la lecture d'un seul membre ne résout pas une dérive radiale inférieure à ~0,05–0,08 (mélange avec les voisins, identique dans le jumeau).
3. Dans le monde synthétique, le déplacement radial se lit par l'amplitude (au premier ordre, cumulatif) et quasiment pas par les rencontres.

## 4. Conséquence sur les rencontres (point essentiel)
Les rencontres sont placées par la fréquence et le calage, presque indépendamment de la position radiale. Un signal qui sert l'écart par
déplacement radial laisse donc ses rencontres où un signal en ligne de même fréquence les aurait mises, avec une amplitude qui dérive.
Corollaire chiffré (à partir du décalage en 1/T², [L]) : la largeur logarithmique d'un écart premier tend vers zéro comme g/p, alors que le
décalage radial des rencontres est fixe ; au-delà d'un premier de l'ordre de T²/δ (δ = écart à ½) ce décalage dépasse un écart entier :
le placement des rencontres devient exact à O(1/p) près. Cela est cohérent avec la compilation « un zéro est déterminé par ses parts sur
les écarts au-delà de tout rang » (`prime_gap_contributions_determine_point`), qui identifie sans contraindre.

## 5. Ce que ce modèle ne fait pas
Il ne produit pas de théorème. Le verrou reste l'amplitude : l'exactitude de la part qui doit tomber sur chaque rencontre. Prochaine étape
proposée (à valider) : lire, sur les écarts réels, l'amplitude imposée sur chaque rencontre en isolant le membre par ses voisins en
fréquence, et non par bloc, pour descendre sous la résolution 0,05 ; puis écrire en Lean la relation « trois lectures, deux inconnues »
(amplitude et calage fonctions de la fréquence et de la position radiale), qui est compilable.
