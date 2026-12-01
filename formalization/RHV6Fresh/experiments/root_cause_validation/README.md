# Validation du 23 octobre 2026

Base : voir `manifest.json`. Les sources ajoutées sont identifiées par SHA-256 ; le commit de livraison est celui qui contient ce répertoire. Toolchain Lean 4.33.0-rc2.

Depuis `formalization/RHV6Fresh` :

```sh
lake env lean experiments/TDD_RootCauseMirrorTransport.lean
lake env lean experiments/TDD_ArithmeticFrequencyNecessity.lean
lake build RHV6Fresh
```

Les deux compilations locales retournent 0. Six théorèmes imprimés : cinq n'utilisent que propext, Classical.choice, Quot.sound ; le lemme abstrait n'utilise aucun axiome. Les deux avertissements de style haveI dans le TDD de fréquence ne sont pas des buts ouverts.

Le build global retourne **1** : `DemonstrationChain.lean:854:39`, `authentic_engaged_cascade_forbids_insertion`, but non résolu. Les sorties terminales historiques contiennent `sorryAx`. Aucun build vert revendiqué. Les TDD restent dans experiments et sont compilés explicitement ; ils ne sont pas ajoutés au module terminal défaillant.

La sortie complète est dans `lake_build.log.gz` (gzip), et son SHA-256 décompressé est consigné dans le manifeste. Les sorties d'axiomes et codes locaux sont séparés. Vérification textuelle des deux sources : aucun sorry, admit ou nouvel axiome. Le registre causal publié est ciblé, non exhaustif de toute la bibliothèque.
