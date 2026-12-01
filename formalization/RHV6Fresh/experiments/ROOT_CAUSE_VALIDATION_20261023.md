# Validation de l'extension causale

Base : `main` à auditer avant publication. Les nombres ci-dessous sont des comptages textuels reproductibles, pas un décompte sémantique des théorèmes compilés.

## Inventaire mécanique

Depuis `formalization/RHV6Fresh` :

* 512 fichiers Lean ;
* 29 751 lignes correspondant textuellement à `theorem` ou `lemma` ;
* 513 lignes de déclarations textuelles `def`, `abbrev`, `structure`, `class` ou `inductive` ;
* 128 occurrences textuelles de `sorryAx`, `axiom`, `admit` ou `sorry`.

Ces chiffres ne doivent pas être confondus avec un nombre de déclarations sémantiques dédupliquées. La matrice maîtresse couvre les mécanismes prioritaires, mais l'audit déclaration par déclaration reste à poursuivre.

## TDD

Commandes exécutées depuis `formalization/RHV6Fresh` :

* `lake env lean experiments/TDD_ArithmeticFrequencyNecessity.lean` — code 0 ; axiomes signalés : `propext`, `Classical.choice`, `Quot.sound` ; aucun `sorryAx` dans les deux nouveaux résultats.
* `lake env lean experiments/TDD_RootCauseMirrorTransport.lean` — code 0 ; le lemme abstrait `fixed_output_of_equivariant_unique` n'utilise aucun axiome ; les lemmes appliqués utilisent seulement les axiomes standard signalés.

Les deux avertissements de style `haveI` du TDD fréquentiel sont préexistants et n'affectent pas la preuve.

## Build global

`lake build RHV6Fresh` — code 1.

Le verrou courant est toujours :

`RHV6Fresh/Terminal/DemonstrationChain.lean:854:39`

sur le but non résolu `authentic_engaged_cascade_forbids_insertion`, dans le contexte d'un passage horizontal miroir et de `¬RiemannHypothesis`. Le build signale aussi que des conclusions terminales historiques, dont `riemannHypothesis_terminal` et `mirror_domination_premise_iff_riemannHypothesis`, dépendent de `sorryAx`. Elles ne sont donc pas utilisées comme causes certifiées.

## Verdict causal

La chaîne arithmétique démontrée ferme l'obstruction à un support spectral fini et impose des fréquences non bornées dans toute représentation admissible. Elle ne ferme pas la création locale d'une fréquence, le budget indépendant d'incidences, la phase absolue ni `J_E=0 → J_L=0`. Aucun progrès honnête ne permet encore de déclarer RH ou l'indestructibilité ON démontrée.
