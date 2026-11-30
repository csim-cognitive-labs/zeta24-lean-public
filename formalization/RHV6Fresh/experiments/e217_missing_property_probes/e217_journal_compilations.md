# Journal des compilations (2026-10-13)

| Commande | Résultat |
|---|---|
| `lake env lean RHV6Fresh/Terminal/RegimeTransportAudit.lean` (1re version) | 2 erreurs (`gcongr` sur `rpow`) ; corrigées par `div_le_div_of_nonneg_right` |
| idem, ajout §3 (égalités d'E116) | réécriture `zeroPoint_re` refusée (coercition) ; `nlinarith` sans l'inégalité de hauteur ; corrigées |
| `lake build RHV6Fresh.Terminal.RegimeTransportAudit` | succès, 13 théorèmes, axiomes `propext, Classical.choice, Quot.sound` |
| `lake env lean experiments/e217_missing_property_probes/MissingPropertyProbes.lean` | 5 `unsolved goals` volontaires (A `:21`, B `:34`, C′ `:52`, D `:62`, E `:71`), sonde C fermée ; `probe_raw.log` |
| `lake build RHV6Fresh` | EXIT=1, une erreur `DemonstrationChain.lean:399:81` (inchangée), signature 643740d74406 |

Aucune recompilation des modules historiques en worktree isolé n'a été faite : les statuts historiques d'E212 sont ceux des messages
de commit et de l'appartenance au graphe d'import.
