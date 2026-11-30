# Frontière M — lecteur intrinsèque de cellule

HEAD de départ : `049f0854c125b562d00d8256c3e7fa17812cec0b`.

La tentative proposée a été portée dans
`RHV5Fresh/Off/CellPrimeReadout.lean` jusqu'à sa première implication non
produite.

## Résultats compilés

Le recul au même étage est entièrement démontré :

```lean
off_mirror_tower_retreat_sameStage
off_mirror_tower_retreat_sameStage_plus
```

Pour `beta(z) < 1/2`, les logarithmes de `C-` et `C+` du miroir sont
strictement inférieurs à ceux de `z`, pour tout entier `k`. Ces théorèmes sont
des corollaires directs de `thm_mirrorPhaseDisplacement_eq_contactShift` et de
la caractérisation du signe du déplacement miroir.

Le lecteur demandé est désormais un objet Lean concret :

```lean
primeReadFromTowerCell : TUpperNonTrivialZetaZero -> Int -> Nat
```

Il est calculé après production de la cellule. Il renvoie `0` si aucun premier
n'est franchi et le dernier premier canonique lu sinon. Il ne sélectionne ni
la cellule ni son étage. Le raccord exact est :

```lean
primeReadFromTowerCell z k = memberMZOccurrence z
  <->
orientedReading z k = nEdgePrimeRank (memberMZOccurrence z : Real)
```

La géométrie miroir et `M^Z=M` donnent alors sans hypothèse supplémentaire :

```lean
off_mirror_sameStage_reads_own_occurrences_impossible
```

qui affirme qu'un vrai zéro OFF et son miroir ne peuvent pas, au même étage,
lire chacun leur occurrence propre. De même, une égalité brute des deux
lecteurs ne devient une collision d'occurrences qu'après ajout des deux
raccords à `M^Z`.

## Première implication non produite

```lean
forall z : TUpperNonTrivialZetaZero,
  PIsOffCriticalLine z.1 ->
  exists k : Int,
    primeReadFromTowerCell z k = memberMZOccurrence z /\
    primeReadFromTowerCell (zUpperMirrorZero z) k =
      memberMZOccurrence (zUpperMirrorZero z)
```

Le type est vérifié par `#check`; aucune constante de ce type n'est déclarée.
Sa conclusion contredit directement
`off_mirror_sameStage_reads_own_occurrences_impossible`. L'introduire comme
loi fermerait RH en supposant exactement la propriété terminale manquante.

La localisation de `memberMZOccurrence z` entre les contacts sélectionnés ne
suffit pas : une cellule peut contenir plusieurs premiers. Dans le sens
direct, le lecteur retourne le dernier premier franchi; dans le sens inverse,
il retourne le premier franchi depuis le contact supérieur. Aucun résultat
Von Mangoldt inspecté ne prouve que ces deux lectures sont l'occurrence propre
de chaque membre au même étage. Les objets historiques `PrimeLocatedTangentCell`
et `SinglePrimeTangentCell` portent précisément la localisation ou le comptage
singleton comme champs; ils ne les produisent pas depuis un vrai zéro.

`FIRST_UNPROVED_ARROW = M`.

`MISSING_THEOREM` est l'énoncé ci-dessus. Il ne doit pas être ajouté comme
hypothèse ou axiome.

