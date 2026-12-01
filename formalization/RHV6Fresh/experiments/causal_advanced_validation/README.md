# Vérifications réelles — livraison causale Astra, 24 octobre 2026

Base des sources Lean : `11d72ca8`, branche main. Aucun fichier Lean modifié dans cette livraison ; nouveaux arguments mathématiques sur papier et prompt de formalisation pour Luna.

Toolchain : `leanprover/lean4:v4.33.0-rc2`. Commandes exécutées depuis `formalization/RHV6Fresh` :

| Commande | Code de sortie | Journal |
|---|---:|---|
| `lake env lean experiments/TDD_GrammarWeightedG4.lean` | 0 | `g4.log` |
| `lake env lean experiments/TDD_GrammarAnalyticSeparation.lean` | 0 | `TDD_GrammarAnalyticSeparation.log` |
| `lake env lean experiments/TDD_GrammarPotentialStability.lean` | 0 | `TDD_GrammarPotentialStability.log` |
| `lake env lean experiments/TDD_AstraDivisorMass.lean` | 0 | `TDD_AstraDivisorMass.log` |
| `lake env lean experiments/TDD_AstraPrimeWeights.lean` | 0 | `TDD_AstraPrimeWeights.log` |
| `lake build RHV6Fresh` | 1 | `build.log.gz` (journal intégral compressé) |

Les déclarations imprimées par les cinq TDD utilisent seulement les axiomes standard affichés dans leurs journaux. Cela ne prouve pas T1/T2 en Lean : le TDD analytique contient l'identité complexe finie, pas l'holomorphie.

Le build échoue sur `RHV6Fresh/Terminal/DemonstrationChain.lean:854:39`, but non résolu de `authentic_engaged_cascade_forbids_insertion`. Les sorties historiques `riemannHypothesis_terminal` et `mirror_domination_premise_iff_riemannHypothesis` affichent `sorryAx`. Elles ne servent pas de preuves certifiées dans le nouveau dossier.

La bibliothèque n'a pas été reconstruite depuis un cache vide. Le journal complet conserve avertissements et erreurs ; ne pas transformer la compilation ciblée en succès du build global.
