# E27 — Quartet hors ligne complet dans la tour von Mangoldt brute

## Correction de l’objet

E25 et E26 n’ont sommé aucun membre. Ils ont représenté uniquement la tranche miroir à hauteur positive :

```text
rho = 3/5 + i gamma
1-conj(rho) = 2/5 + i gamma
```

E27 rétablit le quartet complet en ajoutant séparément :

```text
conj(rho) = 3/5 - i gamma
1-rho = 2/5 - i gamma
```

Les quatre branches restent distinctes dans chaque cellule `(p,m)`. Aucune addition, partie réelle, valeur absolue, norme ou énergie collective n’est construite.

## Structure exacte du quartet

À hauteur positive, `rho` et `1-conj(rho)` ont la même phase et les exposants complets `-3m/5` et `-2m/5`.

À hauteur négative, `conj(rho)` et `1-rho` ont la phase conjuguée et les mêmes exposants complets respectifs `-3m/5` et `-2m/5`.

La conjugaison conserve donc l’exposant radial et inverse le signe de la phase. La réflexion fonctionnelle conserve la hauteur et échange les deux parties réelles. Dans chacune des deux tranches, l’exposant du rapport réfléchi/direct vaut exactement `m/5 = 2md`.

## Gates exacts

Tous les contrôles passent :

```text
four_branches_retained_per_cell = true
conjugation_closure = true
functional_reflection_closure = true
same_phase_within_fixed_height_pairs = true
conjugate_phase_between_height_slices = true
conjugates_have_equal_radial_exponents = true
fixed_height_pairs_have_opposite_centered_exponents = true
relative_exponent_in_each_height_slice_is_2md = true
support_grammar_pivot_unchanged = true
branch_summation_used = false
load_bearing_aggregation_used = false
```

## Conséquence sur E25 et E26

Leur description comme « paire miroir à hauteur positive » était locale et mathématiquement distincte hors ligne ; elle ne supposait pas la ligne critique. En revanche, elle était incomplète si elle était lue comme description de toute la constellation.

Leurs résultats radiaux dans la tranche positive restent exacts. E27 montre que la tranche négative les reproduit avec la phase conjuguée. Elle ajoute la fermeture de phase et la complétude du quartet, mais pas une seconde contrainte radiale indépendante.

Sur la ligne critique et pour `gamma != 0`, `rho` coïncide avec `1-conj(rho)` à hauteur positive, tandis que `conj(rho)` coïncide avec `1-rho` à hauteur négative. Le quartet se réduit alors à deux zéros conjugués distincts, pas à un zéro global unique.

## Verdict de contradiction

La fermeture du quartet est compatible avec tout défaut `d != 0` dans le modèle brut. Elle organise quatre atomes cohérents ; elle ne force pas leur collapse.

```text
E25_E26_QUARTET_MEMBERS_SUMMED = false
E25_E26_FULL_CONSTELLATION_COMPLETE = false
E25_E26_POSITIVE_SLICE_RADIAL_CONCLUSIONS_SURVIVE = true
FULL_QUARTET_ADDS_CONJUGATION_AND_PHASE_CLOSURE = true
FULL_QUARTET_ADDS_INDEPENDENT_RADIAL_CONSTRAINT = false
QUARTET_CLOSURE_ALONE_EXCLUDES_OFF = false
ZEROHOOD_PRESERVING_PRIME_EXCLUSION_FOUND = false
CONTRADICTION_FOUND = false
RH_PROVED = false
```
