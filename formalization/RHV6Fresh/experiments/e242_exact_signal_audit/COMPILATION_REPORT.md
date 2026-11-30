# E242 — rapport de compilation et de tests (2026-10-13)

| Étape | Commande | Résultat |
|---|---|---|
| état initial | `git log -1` | HEAD 43cb111b = origin/main ; build de référence EXIT=1, une erreur `:399`, signature 643740d74406 |
| module isolé | `lake env lean RHV6Fresh/Terminal/ExactSignalArchitecture.lean` | sans erreur (41 théorèmes, 18 objets) |
| build complet | `scripts/status.sh --build` (`lake build RHV6Fresh`) | EXIT=1, UNE erreur : `DemonstrationChain.lean:399:81`, but `radialFactor ⟨p.zLaterMember, hL⟩ = 1`, signature 643740d74406 inchangée ; `ExactSignalArchitecture` construit (avertissements de style seulement) |
| axiomes | `#print axioms` sur `exactSignal_polar`, `exactCross_eq`, `exact_interference_normSq`, `exact_mirror_cross_lt_double`, `exact_current_transport_iff_radialFactor`, `exactCross_eq_rotated_unit`, `exact_contacts_determine_parameters`, `zeroTerm_ne_unitMode`, `exactCollectiveCurrent_eq_sum` | `propext, Classical.choice, Quot.sound` |
| `sorry` / `admit` | statut | 0 / 0 |
| sonde de fermeture | `lake env lean experiments/e242_exact_signal_audit/ProbeE242_ExactCurrent.lean` | une erreur `unsolved goals`, but réécrit en égalité des courants exacts aux contacts 0 et 1 (`ProbeE242_ExactCurrent.out.txt`) |
| expérience | `python3 experiments/e242_exact_signal_audit/e242_exact_signal_audit.py` | 16 PASS, 0 FAIL, 10 s |

Aucun théorème existant n'a été modifié. La seule modification hors du nouveau module est une note de portée dans le docstring
de `HarmonicCrossCurrent.lean`. Le but `radial_conservation_anchored` est inchangé.
