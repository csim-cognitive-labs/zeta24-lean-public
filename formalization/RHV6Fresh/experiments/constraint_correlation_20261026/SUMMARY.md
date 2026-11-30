# Résultats de l'audit — 2026-10-26

- Modules source : **518** ; modules compilés couverts : **517**.
- Exclusion explicite : `Terminal/DemonstrationChain`, dont le but terminal est ouvert.
- Constantes exportées : **52832**, dont **51156 théorèmes** (déclarations générées incluses).
- Arêtes de corps de preuve/définition : **437223** ; arêtes de type : **30758**.
- Types lisibles et axiomes dans l'export détaillé : **30331** enregistrements ; le graphe brut conserve aussi les déclarations auxiliaires.
- Noms présents dans plusieurs modules : **2**, distingués par `(module, nom)`.
- **8 compositions** contrôlées par présence effective de leurs causes dans les termes de preuve.
- **3 raccords géométriques de Luna** : borne stricte du pivot, conséquence sous marge sur le même ancrage, borne grossière de largeur (pas un seuil résiduel exact).
- **8 théorèmes nouveaux**, tous limités à `propext`, `Classical.choice`, `Quot.sound`.
- Build unique de la capture initiale : **EXIT=1**, seule erreur `DemonstrationChain.lean:856:39`, but `False`.
- Le but terminal contient l'implication géométrique `S·exp(π/T)≤P → C⁺<P` pour la première rupture ; elle n'est pas consommée vers `False`.

Complément de revue : sept nouveaux lemmes formalisent le résidu exact, les frontières plancher/plafond et les compositions avec passage authentique et magnitude/classe. Voir `REVIEW_LUNA.md` et les exports `review_*`. Les nombres du catalogue ci-dessus sont ceux de la capture initiale ; le complément n'est pas inclus dans `catalogue.tsv.gz`/`edges.tsv.gz`.

Revue exécutée : **7 contrôles supplémentaires réussis**, **18 listes d'axiomes standard vérifiées**. Dernier build : **EXIT=1**, seule erreur Lean `DemonstrationChain.lean:857:39`, but `False`, journal `review_build.log.gz`. Le terme terminal dépend toujours de `sorryAx` à cause du but ouvert.

Le catalogue ne constitue pas une preuve que l'ensemble des contraintes entraîne déjà la contradiction. Le modèle sémantique précise quelles jointures sont démontrées et lesquelles restent ouvertes.

## Fichiers

- [Modèle et graphe](MODELE.md)
- [Catalogue de toutes les constantes exportées, gzip](catalogue.tsv.gz)
- [Arêtes orientées, cause vers utilisateur, gzip](edges.tsv.gz)
- [Contrôle des huit compositions](composition_checks.json)
- [Axiomes des nouveaux théorèmes](new_theorems_axioms.json)
- [Collisions de noms](name_collisions.json)
- [Périmètre et incidents](scope.json)
- [Build complet compressé](build.log.gz)

`deps_type` n'est pas une utilisation de preuve. `body_dependencies` est extrait du terme Lean avec `allowOpaque=true`, ce qui inclut effectivement le corps des théorèmes. Les arêtes portent aussi le module de chaque extrémité pour empêcher la fusion de déclarations homonymes.
