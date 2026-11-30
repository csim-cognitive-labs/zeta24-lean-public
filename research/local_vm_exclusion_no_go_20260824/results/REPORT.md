# E26 — No-go d’exclusion von Mangoldt locale

## Provenance

- Pré-enregistrement : commit `a65998136615bd1fe02c7acdda60ca7e690252f7`.
- 100 vrais premiers, niveaux `1,2,4,8`, défauts rationnels `1/100,1/20,1/10,1/4`.
- 1 600 cellules de contrôle écrites ; ce nombre est une métadonnée, pas un agrégat load-bearing.
- Aucun flottant, aucune approximation, aucune somme, aucun cumul, aucune énergie, aucune norme et aucun lissage.

## Contre-modèle exact

À une cellule fixée `(p,m)`, les deux branches partagent exactement :

```text
p
m
Lambda(p^m)=log(p)
phase exp(-i*m*gamma*log(p))
support premier
contexte grammatical
pivot
cohérence verticale de la tour
```

Pour `rho=1/2+d+i*gamma` et son miroir, les exposants complets restent cependant

```text
-m*(1/2+d)
-m*(1/2-d)
```

et leur différence orientée vaut exactement `2*m*d`, non nulle dès que `d != 0`.

Une seule cellule avec `d=1/100` suffit donc à réfuter chacune des implications suivantes :

```text
same von Mangoldt weight -> same full atom
same support/grammar/pivot -> same full atom
exact tower coherence -> same full atom
```

Les autres cellules vérifient uniquement que ce contre-modèle n’est pas un accident du premier support ou du premier étage.

## Portée scientifique

Le résultat ne démontre pas qu’aucune loi première locale ou globale ne pourrait exclure OFF. Il ferme seulement l’ensemble précis de prémisses testé : égalité du contexte premier actuellement attaché à une cellule brute.

Le poids de von Mangoldt et la géométrie de la tour indexent l’atome, mais ils ne fixent pas sa partie réelle. La cohérence verticale transporte la valeur choisie ; elle ne la normalise pas.

Une fermeture future doit donc ajouter une loi qui conserve la provenance de zerohood et agit réellement sur la valeur membre-sensible du même atome. Cette loi ne peut pas être remplacée par l’identité du support, du poids, de la grammaire ou du pivot.

## Verdict

```text
SAME_VM_WEIGHT_IMPLIES_SAME_FULL_ATOM = false
SAME_SUPPORT_GRAMMAR_PIVOT_IMPLIES_SAME_FULL_ATOM = false
EXACT_TOWER_COHERENCE_IMPLIES_SAME_FULL_ATOM = false
LOCAL_PRIME_CONTEXT_IS_COMPATIBLE_WITH_OFF = true
ZEROHOOD_PRESERVING_ADDITIONAL_LAW_REQUIRED = true
PRIME_SPECIFIC_EXCLUSION_FOUND = false
CONTRADICTION_FOUND = false
RH_PROVED = false
```
