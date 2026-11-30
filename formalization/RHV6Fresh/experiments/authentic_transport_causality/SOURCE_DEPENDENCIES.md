# Dépendances et provenance

| Élément | Source vérifiée | Nature |
|---|---|---|
| G4 générique | `experiments/TDD_GrammarWeightedG4.lean` | Lean compilé, canal orienté |
| G4 terminal | `RHV6Fresh/Terminal/GrammarWeightedG4.lean` | Lean compilé, ajoute unimodalité/log poids |
| Miroir abstrait | `experiments/TDD_RootCauseMirrorTransport.lean` | Lean compilé |
| Rigidité finie | `RHV6Fresh/Terminal/FiniteRadialRigidity.lean` | Lean compilé sous borne finie |
| `transitionSum` | `RHV6Fresh/Terminal/PrimeTransitionDecomposition.lean` | définition et partition exacte |
| Producteur terminal | `RHV6Fresh/Terminal/DemonstrationChain.lean` | chaîne ouverte, chemin contaminé à auditer |
| T1 | `GRAMMAR_DIRICHLET_ANALYTIC_STABILITY.md` et plan causal | preuve papier exécutée comme audit, Lean ouvert |
| T2 | même dossier | preuve papier exécutée comme audit, Lean ouvert |
| E373 | `ASTRA_D1012_BUILD_CAUSAL_CHALLENGE_20261025.md` | résultats historiques, résidus invalidés jusqu'au recalcul |

## Règle de provenance

Une quantité calculée depuis un zéro, une Tour ou une cellule indexée par un zéro ne peut pas être réutilisée comme donnée arithmétique indépendante. Les noms de théorèmes ne modifient pas cette dépendance.
