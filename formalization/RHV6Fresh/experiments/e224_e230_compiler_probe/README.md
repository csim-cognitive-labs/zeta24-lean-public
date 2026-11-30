# E224–E230, Partie II — reproduction et diagnostic du but `:399` (sonde HORS build)

`GoalDiagnostic.lean` n'est pas importé par `RHV6Fresh.lean` et n'est pas couvert par le glob du lakefile. Il se compile seul :
`lake env lean experiments/e224_e230_compiler_probe/GoalDiagnostic.lean`. Sortie brute : `probe_raw.log`.

| Élément | Statut | Lecture |
|---|---|---|
| `variantA_radialFactor` (`pp.all`) | but non fermé, volontaire | `radialFactor ⟨p.zLaterMember, hL⟩ = 1`, identique à `:399` |
| `variantB_position` | but non fermé, volontaire | `rZeroRadialPosition p.zLaterMember = 1 / 2` |
| `variantC_fiber` | but non fermé, volontaire | `lowFiberCount (rZeroHeight p.zLaterMember) = 0` |
| `variantA_iff_B` | FERMÉ | classement géométrique de `radialFactor` (aucune propriété de ζ) |
| `variantB_iff_original` | FERMÉ | sous `hOn` |
| `variantB_iff_C` | FERMÉ | classement des membres (consécutivité, ordre hauteur / position) et réflexion `β ↦ 1 − β` (équation fonctionnelle, port zeta23) |
| `control_hMissing_closes` | FERMÉ | le but en hypothèse ferme la conclusion : identification du but, PAS une preuve |
| `control_intermediate_energy_closes` | FERMÉ | énergie harmonique stationnaire de l'arrivée ⟹ conclusion : caractérisation, PAS une propriété de ζ |

Les axiomes affichés (`#print axioms`) des théorèmes fermés de la sonde et du module `HarmonicRestoringLaw` sont `propext`,
`Classical.choice` et `Quot.sound`. Le diagnostic complet est dans `../e224_e230_compiler_diagnostic.md`.
