# Tentatives P0–P11

## P0 — producteur authentique

Audit exécuté par lecture des signatures et des modules référencés. Les occurrences et cellules existantes sont, dans plusieurs routes, calculées à partir d'un zéro ou d'une structure de passage déjà donnée. Elles ne constituent donc pas encore un producteur premier indépendant. Obligation restante : définir `R(Q,e,l)` avec `Q` construit seulement depuis les premiers, puis démontrer existence, détermination, fidélité et couverture.

## P1 — miroir

Le lemme abstrait compilé ferme exactement : point fixe de l'entrée, équivariance de la relation, unicité des sorties et admissibilité de la sortie réfléchie impliquent la sortie fixe. Le lemme `mirrored_successor_iff_on` montre que, pour la relation actuelle, cette admissibilité réfléchie équivaut déjà à `beta_l=1/2`. Elle ne peut donc pas être réutilisée comme cause indépendante de ON. Une fibre symétrique contenant deux membres est le contre-modèle symbolique de la simple invariance.

## P2 — source radiale

Le TDD nouveau compile la conséquence exacte d'une loi homogène et rend visible le terme source d'une loi affine. Aucun `b(Q)=0` n'a été dérivé. Un terme petit, sommable ou compensé sur un cycle ne suffit pas à conserver le zéro à chaque étape.

## P3 — deux échelles

La formule exacte des amplitudes donne `I(x)=K x^(betaL-betaE)`. Deux égalités indépendantes en `x` forceraient algébriquement les exposants égaux, mais l'extraction de `I` depuis les premiers reste non démontrée. Le résultat est un outil de séparation, pas une cause.

## P4 — phase

La portée `S=r/v` ne contient pas l'origine `u`. La coordonnée de cellule `eta` définie depuis une Tour ne fournit donc pas une contrainte première indépendante. Toute tentative qui remplace `u` par cette définition est tautologique.

## P5 — cycles

Le cycle abstrait `0→d→0` montre qu'un retour à zéro ne contrôle pas les étapes intermédiaires. La fermeture exige un invariant de chaque générateur enrichi, avec les magnitudes `k_n`, les maintiens et les données de consécutivité.

## P6 — unicité

L'injectivité d'une reconstruction à signal fixé exclut une modification conservant exactement le signal. Elle ne sélectionne pas la position réelle du spectre authentique. Cette séparation est conservée explicitement.

## P7 — certificats

La partition par plus petit facteur est disjointe et exacte sur les candidats composés, mais aucune estimation signée du canal commun n'a été obtenue dans cette passe. La prochaine cible est un poids simultanément logarithmique et positionnel, avant toute valeur absolue.

## P8 — projection

Z1 fini compile. Son hypothèse de borne uniforme du signal fini n'est pas un contrôle de la somme infinie arithmétique. Les multiplicités, le reste de troncature et la couverture doivent être prouvés avant un transport spectral.

## P9 — analytique

T1 et T2 sont démontrés sur papier avec les domaines ci-dessus, mais non ajoutés ici comme nouveaux théorèmes Lean : la formalisation d'holomorphie requiert les interfaces analytiques exactes du dépôt. Aucun prolongement du canal commun n'est annoncé.

## P10 — couverture

Une chaîne de successeurs ne couvre pas automatiquement toutes les fibres d'une même hauteur ni toutes les multiplicités. Cette obligation reste ouverte.

## P11 — essai libre

Si une énergie arithmétique positive et un opérateur isométrique authentique étaient construits, un mode propre `exp((beta-1/2+iT)h)` non nul imposerait `beta=1/2`. La construction de l'espace, de l'action et l'identification exhaustive des modes manquent ; cette piste reste conjecturale.
