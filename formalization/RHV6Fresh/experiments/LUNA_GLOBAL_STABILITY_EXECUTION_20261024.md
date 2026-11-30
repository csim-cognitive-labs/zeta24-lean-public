# LUNA — Exécuter la stabilité globale des masses authentiques

> **Ordre prioritaire actualisé :** exécuter d'abord [LUNA_FOUR_TRANSITION_GLOBAL_STABILITY_EXECUTION_20261024.md](LUNA_FOUR_TRANSITION_GLOBAL_STABILITY_EXECUTION_20261024.md) et son cadrage. Le présent prompt reste conservé ; ses travaux R1–R4 servent désormais les campagnes sur la composition des quatre transitions authentiques. Aucun résultat antérieur n'est supprimé.

Dépôt `/opt/NeuroSymbolicModel`, branche exclusive `main`. Aucun reset, branche, suppression ni force-push. Préserver tout travail local et récupérer `main` uniquement par avance rapide compatible avec cet état.

Lis intégralement `experiments/ASTRA_GLOBAL_STABILITY_WORKPACKETS_20261024.md` depuis `formalization/RHV6Fresh`, puis les documents directeurs qu'il complète : plan global du 23 octobre, protocole causal, matrice et audits antérieurs. Les calculs nouveaux du cadrage sont des démonstrations sur papier à vérifier et formaliser, pas des résultats Lean présumés compilés.

Exécute les preuves, pas un nouveau plan général. Aucun échantillon, campagne de fenêtres, ajustement ou extrapolation. Réutilise les expériences existantes pour leurs conventions, contre-exemples et pistes ; elles ne prouvent aucune assertion universelle.

## Travail prioritaire

1. **R1 : masse des états → séjours.** Prouve l'identité exacte du paquet A avec les sommes de poids en queue. Réutilise `weighted_coboundary`. Instancie aux vrais poids et recompose le défaut complet avec `primeMass_goal_split`. Montre explicitement pourquoi G1 appliqué à une queue de masse n'apporte pas seul de gain. Conserve masses ET moments des séjours et le séjour terminal.
2. **R2 : diviseurs → noyau intégré.** Prouve les identités de log-factorielle et de Möbius, puis `A(X)=Σ μ(k) k B(X/k)`. Vérifie le facteur k, les planchers et les bornes. Dérive le résidu H et sa majoration. La majoration absolue naïve est O(X²), pas une fermeture : cherche ensuite une décomposition de la queue par les diviseurs couplée aux masses/moments authentiques.
3. **R3 : corrélations → Mellin.** Prouve l'expansion complète de l'énergie avec K_X et H_X, puis le transport dyadique : une borne L² d'exposant `3+2θ` donne convergence et holomorphie de Mellin pour Re(s)>θ. Cette implication conditionnelle est seulement un outil. Le travail principal est une estimation indépendante de la combinaison centrée complète. Ne déduis pas une borne ponctuelle d'une moyenne sans preuve.
4. **R4 : potentiel enrichi.** Compare les canaux χ₆ avec les masses de séjour ; garde toutes les puissances premières et 2,3. Essaie les trois constructions du cadrage. Exige séparément une borne du potentiel et une borne globale du résidu. Si un état contient la position croissante, ne prétends pas que l'absence de cycles prouve une borne.
5. **Transport et bilan.** N'utilise vers les zéros que les estimations indépendamment démontrées. Pour les bornes ponctuelles, réutilise `remainder_growth_of_blocks`, `prime_blocks_zero_free_strip` et `mirror_pair_exponent_le`. Pour L², termine réellement le nouveau raccord analytique. Le non-effacement OFF est acquis dans son cadre et n'est pas à redémontrer.

Pour chaque tentative, fournis la formule exacte, les hypothèses, la composition effective de théorèmes, la preuve ou le contre-modèle des seules hypothèses testées, le degré de liberté éliminé et la première inégalité encore ouverte. Ne fabrique pas un autre système de poids prétendant satisfaire toutes les identités de diviseurs : celles-ci déterminent déjà Λ.

Corrige le registre en distinguant stabilité arithmétique orientée démontrée et cause spectrale complète. Ne retire aucun acquis, mais rectifie les attributions ou conclusions trop fortes dans un ajout explicite.

## Validation et livraison

Compile chaque module modifié puis `lake build RHV6Fresh`. Imprime les axiomes de chaque résultat utilisé dans le nouveau raccord. Aucun `sorry`, `admit`, nouvel axiome, hypothèse RH cachée ni utilisation des conclusions historiques contenant `sorryAx`. Garde le but historique non résolu visible si aucune preuve nouvelle ne le ferme.

Livre les preuves, journaux, un `GLOBAL_STABILITY_EXECUTION_RESULTS.md`, la matrice mise à jour et le bilan des exposants. Committe et pousse sur `main` les résultats vérifiés, sans force-push. Un résultat mathématique sur papier doit rester distinct d'une preuve Lean compilée.

Ne termine pas par une équivalence renommée. Si aucune borne meilleure n'est trouvée, livre les réductions effectivement prouvées et l'inégalité résiduelle exacte. Ne prétends ni que ce prompt a lancé un processus autonome, ni qu'une borne critique ouverte est acquise.
