# Build et axiomes — livraison transport authentique

## Environnement

```text
HEAD avant livraison : 41465585f119c2106b253fc13291255c94152195
branche              : main
remote main          : 41465585f119c2106b253fc13291255c94152195
```

## TDD ciblés

| commande | sortie |
|---|---|
| `lake env lean experiments/authentic_transport_causality/TDD_AuthenticTransportCore.lean` | EXIT 0 |
| `lake env lean experiments/TDD_GrammarWeightedG4.lean` | EXIT 0 |
| `lake env lean experiments/TDD_RootCauseMirrorTransport.lean` | EXIT 0 |
| `lake env lean RHV6Fresh/Terminal/FiniteRadialRigidity.lean` | EXIT 0 |
| `lake env lean RHV6Fresh/Terminal/GrammarWeightedG4.lean` | EXIT 0 |

Le nouveau TDD utilise seulement `propext`, `Classical.choice` et `Quot.sound` pour ses deux interfaces réelles ; le lemme de point fixe miroir est indépendant d'axiomes. Aucun `sorryAx` n'est imprimé pour ces résultats.

## Build global

Commande : `lake build RHV6Fresh`

Sortie : EXIT 1.

Le build compile les modules précédents puis s'arrête sur :

```text
RHV6Fresh/Terminal/DemonstrationChain.lean:856:39
authentic_engaged_cascade_forbids_insertion
⊢ False
```

Le contexte du but contient notamment `hHMR`, la première rupture `hLow`, l'historique ON `hHist`, un passage vertical antérieur, un passage horizontal gelé `hFreeze`, les contacts miroir, la décomposition exacte imposée du reste, `hGapSync`, la bande sans zéro et `hProfile`. Aucun théorème compilé dans la livraison ne transforme ces hypothèses en contradiction.

Le même build imprime ensuite des déclarations terminales dépendant de `sorryAx`, conséquence du but ouvert. Cela ne certifie pas la chaîne terminale. Le verrou historique est donc conservé séparément et n'est pas modifié.

## Contrôles de publication

- `git diff --check` : à exécuter avant commit ; toute sortie non vide bloque la publication.
- recherche `sorry|admit` dans les nouveaux fichiers : aucune preuve incomplète ne doit être ajoutée.
- les SVG sont des schémas de formules et de statuts, sans données de fenêtres.

## Audit complémentaire de 1081be1c

- `lake env lean experiments/authentic_transport_causality/TDD_TransportReductionAudit.lean` : EXIT=0 ; neuf déclarations, axiomes standards uniquement. Sortie intégrale dans `logs/reduction_audit_lean.log`.
- `lake build RHV6Fresh` : EXIT=1 ; erreur de preuve `DemonstrationChain.lean:856:39`, même théorème terminal. Sortie intégrale dans `logs/reduction_audit_build.log`.
- Le TDD nouveau est une compilation ciblée, pas un import ajouté au build principal. Il n'importe pas DemonstrationChain.
- Deux erreurs de la première tentative (réécriture d'une équivalence et simplification de Fin) ont été corrigées avant la compilation archivée ; aucun but incomplet n'est livré dans le nouveau TDD.
- `git diff --check` : EXIT=0 lors du contrôle de cette passe.
