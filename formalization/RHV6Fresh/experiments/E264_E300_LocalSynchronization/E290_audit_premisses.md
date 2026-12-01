# E290 — audit des prémisses utilisées pour C126

| Énoncé | Hypothèses réelles | Dépendance à RH | Source |
|---|---|---|---|
| `localSynchronization` | aucune (écart premier quelconque) | indépendant | `prime_gap_synchronization` ← `smoothedRemainder_eq_tsum_residueTerm` (rhv3_lean, formule explicite lissée) |
| `localResidual_eq_tail` | famille finie quelconque | indépendant | sommabilité absolue `nontrivial_zero_residue_series_summable` |
| `countingGapTerm_add`, `_norm_le`, `_hasDerivAt`, `marginal_contribution_re` | `0 < a`, (`0 ≤ β` pour l'enveloppe) | indépendant | Mathlib (intégrale, dérivée de l'intégrale) |
| `mirror_pair_density`, `countingGapTerm_mirror_pair` | `d` réel | indépendant | algèbre de `exp`, `cosh` |
| `local_contribution_rigidity`, `gapTerm_rigidity` | `0 < a`, égalité sur tous les `b > a` | indépendant | unicité de la dérivée |
| `rigidity_identifies_any_radial` | — | indépendant ; montre l'absence de contrainte radiale | corollaire |
| `localOnScale_iff` | — | caractérisation de `β = 1/2` | norme de `exp` |
| `localOnScale_closes` | départ ON (`hOn`), lecture ON de l'arrivée (HYPOTHÈSE = but) | conclusion = but `:399` | `radialFactor_eq_one_iff` |
| `local_on_law_iff_riemannHypothesis` | ancre `h₁` (démontrée ailleurs : N(15) = 1) | ⟺ RH | `riemannHypothesis_of_anchor_and_history_conservation`, `conservation_of_riemannHypothesis` |

Aucune prémisse `def P… : Prop` ajoutée ; aucun `sorry`, `admit`, axiome ; `#print axioms` standard sur les théorèmes porteurs.
Hypothèse circulaire repérée et NON utilisée dans la chaîne : `LocalOnScale` de l'arrivée (⟺ `β_l = 1/2`). Hypothèses numériques
hors Lean : 300 zéros certifiés ON et exhaustifs par Arb (E174), 5000 zéros publiés (Odlyzko) pour la queue ; formule explicite du
canal `J` non formalisée (référence numérique). Conclusion : C126 n'apporte aucune information indépendante de la formule explicite
compilée et de l'unicité spectrale déjà disponibles ; sa forme qui fermerait le but est RH quantifiée sur les passages d'historique ON.
