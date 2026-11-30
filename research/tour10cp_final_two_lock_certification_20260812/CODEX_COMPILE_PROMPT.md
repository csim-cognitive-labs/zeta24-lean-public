# CODEX — compilation/certification finale des deux locks

Repo : `csim-cognitive-labs/neuro-symbolic-consensus`
Branche unique : `main`

## Mission unique

Compiler et certifier les deux sources Lean déjà livrées. **Aucune recherche mathématique nouvelle.**

```text
formalization/rh_gap_criterion/RhGapCriterion/Round26CHTwoLockAlgebra.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26CIGrammarQAdapter.lean
```

Ordre obligatoire :

```bash
cd formalization/rh_gap_criterion
lake env lean RhGapCriterion/Round26CHTwoLockAlgebra.lean
lake env lean RhGapCriterion/Round26CIGrammarQAdapter.lean
lake build
```

Si une erreur apparaît, corriger uniquement : imports, élaboration, coercions, notation, syntaxe de somme, tactiques, ou reformulation **strictement équivalente**. Aucun affaiblissement mathématique.

## Théorèmes CH historiques à préserver absolument

Ces objets existaient déjà avant l'extension E067/E068 et ne doivent être ni supprimés, ni renommés, ni affaiblis :

```text
grammarSignReal
grammarWeightReal
grammarWeightReal_eq_intCast
grammarSignReal_sq
grammarSignReal_step_diff
grammarSign_product_eq_one_sub_two_weight_sq
grammarWeightReal_sq_eq_zero_or_one
commonWeightedSum
orderQWeightedSum
changeSquareWeightedSum
common_sub_orderQ_eq_two_changeSquare
totalOccupancy
totalOccupancy_mod_two
totalOccupancy_sub_line
one_reflected_pair_adds_two
one_reflected_pair_parity_invisible
```

## Extensions CH nouvelles à préserver

```text
binary_transition_product_eq_one_sub_two_sq
finite_common_sub_adjacent_eq_two_variation
total_line_lift_step_gap
total_line_same_parity
finite_total_line_lift_gap
discreteArgumentLift
discreteArgumentLift_step
discreteArgumentLift_total_sub_line
discreteArgumentLift_gap_eq_two_w
two_w_ge_two_of_one_le
```

## Adaptateur CI à préserver

```text
grammarChangeIndicator
grammarWeight_sq_eq_changeIndicator
grammarAdjacentSign
grammarAdjacentSign_eq_one_sub_two_weight_sq
grammarAdjacentSign_eq_one_of_family_zero
grammarAdjacentSign_eq_neg_one_of_family_two
grammarAdjacentSign_eq_neg_one_of_family_four
```

## Interdictions absolues

```text
0 sorry
0 admit
aucun nouvel axiom
aucun unsafe pour contourner une preuve
aucune hypothèse mathématique nouvelle
aucune suppression d'un théorème historique CH
aucun renommage masquant une suppression
aucune nouvelle route RH
```

Gate anti-circularité : ne jamais introduire comme hypothèse ou lemme de fermeture :

```text
W=0
N=N0
N-N0<2
tous gaps de hauteur >0
borne uniforme de sum(S_total-S_line)
resets cofinaux S_total=S_line
A''=0
H2=0
rang fibre=1
Re rho=1/2
```

## Contrôles obligatoires

```bash
grep -RInE '\bsorry\b|\badmit\b|^[[:space:]]*axiom\b' \
  RhGapCriterion/Round26CHTwoLockAlgebra.lean \
  RhGapCriterion/Round26CIGrammarQAdapter.lean
```

Vérifier aussi que chacun des noms ci-dessus existe encore après correction.

Rapporter :

```text
LEAN_VERSION
MATHLIB_VERSION
STARTING_MAIN_SHA
FINAL_MAIN_SHA
REMOTE_MAIN_SHA
LOCAL_REMOTE_MATCH
git status --short
```

## Mise à jour documentaire conditionnelle

Si et seulement si CH et CI compilent :

- remplacer dans `docs/RH_STRATEGIE_SEMANTIQUE.md`, `docs/RH_STRATEGIE_MATHEMATIQUE.md`, `docs/RH_EXPERIMENTS.md` les statuts correspondants `LEAN_SOURCE / build à certifier` par `COMPILED` ;
- conserver `RIEMANN_HYPOTHESIS_PROVED=false` ;
- ne déclarer aucun des deux locks mathématiques fermé.

Si le build global échoue hors CH/CI, distinguer :

```text
CH_COMPILES = true/false
CI_COMPILES = true/false
FULL_BUILD = success/failure_preexisting/failure_new
```

## Rapport final obligatoire

```text
CH_COMPILES =
CI_COMPILES =
FULL_BUILD =
SORRY_ADMIT_NEW_AXIOMS =
ALL_HISTORICAL_CH_NAMES_PRESERVED = true/false
ALL_NEW_CH_NAMES_PRESERVED = true/false
ALL_CI_NAMES_PRESERVED = true/false
THEOREM_STATEMENTS_PRESERVED = true/false
ANTI_CIRCULARITY_GATE_PRESERVED = true/false
DOCS_SYNCHRONIZED = true/false
RIEMANN_HYPOTHESIS_PROVED = false
STARTING_MAIN_SHA =
FINAL_MAIN_SHA =
REMOTE_MAIN_SHA =
LOCAL_REMOTE_MATCH =
GIT_STATUS_SHORT =
```
