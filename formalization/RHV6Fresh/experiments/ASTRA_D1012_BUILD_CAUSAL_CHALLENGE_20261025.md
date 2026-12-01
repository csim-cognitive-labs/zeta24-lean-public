# Audit complémentaire de d1012a71 et ordre de travail Luna

25 octobre 2026. Complète, sans les remplacer, les publications `3c6effd0`, `e5e6a760` et `LUNA_ADVANCED_CAUSAL_EXECUTION_20261024.md`. Ces commits sont ancêtres du HEAD audité `d1012a717fccaea02cac3c471c41931260192b1d`, égal au main distant lors de la vérification. Aucun inventaire exhaustif de tous les théorèmes du projet n'est revendiqué.

## 1. Vérification du build et portée de la livraison

Build réel relancé : `lake build RHV6Fresh`, EXIT=1, erreur de but à `Terminal/DemonstrationChain.lean:856:39`. Le déplacement depuis :854 est documentaire, pas une fermeture. Les sorties terminales impriment encore `sorryAx`. L'absence de mots `sorry`/`admit` dans une preuve inachevée ne rend pas ses conséquences certifiées : l'élaborateur peut utiliser un terme d'erreur contenant `sorryAx`.

Les cinq fichiers ajoutés contiennent effectivement 51 déclarations commençant par `theorem`. Ce nombre ne mesure ni 51 causes spectrales ni 51 obligations terminales éliminées. Les journaux de recompilation ciblée et du build sont conservés dans `d1012_causal_validation/`. Aucun fichier Lean n'a été modifié dans cet audit ; aucune reconstruction de cache vierge n'est revendiquée. Les six sondes E372 ont été examinées par leur rapport et leurs buts publiés, pas relancées ici.

| Résultat | Cause effectivement utilisée | Liberté éliminée / limite |
|---|---|---|
| `zeroFree_band` | `ZetaZeroFree` du port analytique puis miroir | Exclut des bandes près de 0 et 1, dépendant de T ; ne force pas β=1/2. Ce n'est pas une conséquence nouvelle des quatre transitions. |
| `engaged_on_regime_stability` | Ordre des passages, miroir, théorèmes de jonction | Arrivée β≤1/2 ; pas β=1/2. Le titre ne doit pas être lu comme conservation ON prouvée. |
| `fiber_top_member_high`, `fiber_exit_from_high` | Miroir et ordre lexicographique dans la fibre | Décrit où se trouve la sortie, ne démontre pas qu'une fibre OFF est impossible. |
| `weighted_dwell_balance` | Partition des sources selon départ et arrivée | Séjours signés = caractère − orientation ; aucune borne sur leur masse commune. |
| G4 logarithmique | Concavité du poids, unimodalité discrète, Abel | Borne X log X pour toute suite croissante admissible ; raccord exact aux `transitionSum` encore à livrer. |
| Z1 fini | Moyenne quadratique et séparation des exponentielles | Exposants non positifs SOUS borne uniforme du signal fini ; pas une borne du signal arithmétique infini. |

La phrase « première contrainte radiale » n'est pas vérifiée historiquement par cet audit. La nouveauté vérifiée est son raccord dans ces modules. La phrase « elle vaut dans ζ(s−δ)ζ(s+δ) » exige une preuve distincte : translater la région sans zéro de chaque facteur translate ses frontières. Cela ne démontre pas la même bande centrée entre 0 et 1 pour le produit, ni les certificats de comptage jusqu'à 28. Ne pas transférer tout le profil des vrais zéros à ce témoin sans vérification hypothèse par hypothèse.

La marge A/log⁹T tend vers zéro. Une région sans zéro dont l'épaisseur décroît en hauteur ne donne pas par elle-même une bande fixe Re s>θ avec θ<1. Elle peut alimenter des estimations à gain logarithmique avec les autres outils analytiques requis ; ne pas confondre cela avec un gain fixe de puissance.

## 2. Erreur concrète E373 et conséquences

Le script construisait `P` en retirant 2 et 3, puis utilisait cette même liste pour remplir `Lam` aux puissances premières. Ainsi toutes les puissances 2^k et 3^k, k≥2, étaient absentes du résidu présenté comme exact. Pour des bornes premières p,q>3, la correction manquante par événement est exactement

`Σ_{p<2^k<q,k≥2} log 2 + Σ_{p<3^k<q,k≥2} log 3`.

Le script est corrigé de manière minimale : liste `all_primes` pour les puissances ; liste P≥5 pour la grammaire. Syntaxe et provenance du support vérifiées. Aucune campagne numérique relancée. Les JSON/CSV historiques restent intacts, mais les valeurs `direct`, les résidus `collective_truncation` et leurs interprétations dans l'ancien README sont invalidés comme résultats exacts jusqu'à recalcul séparément autorisé. Les identités algébriques des canaux et les preuves Lean ne dépendent pas de cette erreur.

Le cache produit par `float(mpmath.zetazero(...).imag)` ne constitue pas, à lui seul, un certificat mathématique des 300 zéros. Conserver le statut « références numériques » sauf certificat indépendant fourni. Les expériences et ajustements E371/E373 ne satisfont pas le protocole de démonstration universelle demandé ; les conserver comme diagnostics historiques, sans les utiliser comme cause.

## 3. Pourquoi le cosh ne donne pas une proportion universelle par famille

Pour p<q et ρ≠0, le poids du script est exactement

`wρ(p,q)=−2 Re ∫_p^q t^(ρ−1)dt`.

En prenant le quartet β=1/2±δ et leurs conjugués, et en le comparant au double ON de même T :

`wquartet−2wON = −4 ∫_p^q t^(−1/2) cos(T log t)[cosh(δ log t)−1]dt`.

Preuve : sommer t^(±δ) avant intégration. Le facteur cosh est exact à l'intérieur de l'intégrale ; il n'est pas constant sur l'événement. Le cosinus change de signe. Aucun rapport de sommes sectorielles ou de normes L² n'est automatiquement la moyenne du facteur cosh. Les écarts numériques de 4–8 % ne constituent donc pas une violation d'une identité exacte ainsi formulée.

Cette formule est une déduction sur papier, non une nouvelle preuve Lean. Elle explique pourquoi le test lit les paramètres injectés ; elle ne produit pas δ depuis les premiers. « Le porteur OFF n'est pas dans la grammaire » doit être restreint à : les étiquettes de transition restent inchangées quand on change les poids sur les mêmes premiers. Aucune impossibilité OFF pour l'arithmétique complète n'en découle.

## 4. Challenge des sondes et de la prétendue prémisse la plus faible

P2 demande une fibre de multiplicité <2 : cela ajoute une exigence de simplicité, absente de RH. P3 demande une borne sur la paire isolée que son propre argument montre impossible dans le contexte OFF ; il faut une estimation indépendante du reste complet, pas déclarer cette borne. P4/P5 demandent un exposant θ<1−β_n. C'est une condition suffisante commune à plusieurs routes, pas une prémisse démontrée logiquement minimale parmi toutes les preuves possibles. P1/P6 n'ont pas produit d'incompatibilité.

Le progrès certain est une description plus précise des obligations. Aucun gain de puissance sur le canal commun n'est établi par ces six tentatives.

## 5. Prompt complémentaire et priorités pour Luna

Exécute le prompt causal antérieur avec les changements de priorité suivants, sans supprimer R1–R4 ni A–Z. Ne relance aucune fenêtre numérique. Ne modifie pas la chaîne terminale tant qu'une contrainte indépendante nouvelle n'est pas obtenue.

1. **Réutiliser G4 et Z1, ne pas les refaire.** Instancier G4 aux vrais états et à l'énumération des premiers sources p<N ; prouver l'égalité avec `transitionSum (true,false) − transitionSum (false,true)` selon les signatures réelles. Traiter le support vide et le successeur hors support. Sortie : raccord compilé, aucun gain d'exposant commun revendiqué.
2. **T2 puis T1 et Mellin.** Formaliser les preuves préparées dans `GRAMMAR_DIRICHLET_ANALYTIC_STABILITY.md` et `GRAMMAR_RADIAL_ON_CONSERVATION.md`. T1 : convergence localement uniforme de la série originale, pas normale supposée. T2 : convergence normale de la correction. Vérifier les imports existants avant duplication. Livrer la séparation des singularités et le facteur z(z+1) du Mellin, pas une exclusion OFF non démontrée.
3. **Attaquer le couplage commun en parallèle de la formalisation analytique.** Utiliser Y1–Y4 de `GRAMMAR_COMMON_CHANNEL_COUPLING.md`. Construire la bijection par plus petit facteur, avec les poids log n et n log n sur les mêmes excursions. Regrouper candidats et composites avant toute valeur absolue. Livrer le résidu explicite et une tentative d'estimation signée ; la majoration absolue connue s'arrête à Re z>1.
4. **Conserver les moments.** Pour I=[l,r), δ_I=B_I−(r−l), μ_I=P_I−(r²−l²)/2, prouver le transport `Xδ_I−μ_I`, avec bloc initial et terminal. Rechercher un budget provenant des classes de divisibilité sur cette combinaison, non une borne postulée du reste rebaptisé. Tout potentiel doit avoir sa propre borne indépendante.
5. **Utiliser la bande existante à sa juste force.** Auditer les estimations du port PNT déjà disponibles pour distinguer gains logarithmiques et gains de puissance. Ne pas redémontrer un résultat du port. Transporter uniquement une amélioration indépendante effectivement obtenue ; documenter précisément son domaine spectral.
6. **Bilan causal.** Pour chaque livraison : hypothèses exactes, cause première, liberté éliminée, liberté restante, axiomes, exposant, région exclue, effet sur le but :856. Une compilation d'un outil conditionnel n'élimine pas son hypothèse. Conserver les échecs et corriger les descriptions historiques par addenda.

Critère de sortie immédiat : raccord G4 authentique + au moins un raccord analytique terminé + tentative signée sur le résidu commun avec preuve ou obstruction exacte. La découverte majeure reste la borne indépendante du commun ; elle ne peut pas être promise par ces outils seuls. Aucun agent Luna n'est lancé par la publication de ce prompt.
