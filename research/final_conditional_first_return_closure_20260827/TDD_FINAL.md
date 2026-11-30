# TDD final — remplacement par l’objet same-object déjà construit

Date : 2026-08-28

## Décision architecturale

Le TDD ne cherche plus aucune propriété terminale supplémentaire.

Le précédent objet nommé `FirstReturnMemberSensitiveFidelity` était une proposition terminale ajoutée au-dessus du contexte fully-aligned. Son audit avait montré qu’elle était exactement RH-strength. Elle ne doit donc plus représenter « l’objet manquant ».

L’objet recherché avait déjà été construit le 19 août :

```text
FiberedCanonicalZeroPrimePartnership
```

puis renforcé, toujours le 19 août, en :

```text
CanonicalLocalizedZeroPrimePartnership
```

Le `FullyAlignedSameEventContext` actuel contient directement cette seconde forme sous :

```lean
X.partnership
```

Il n’existe donc plus d’objet scientifique à rechercher dans cette couche.

```text
OBJECT_TO_FIND = 0
NEW_CONSTRAINT_TO_FIND = 0
NEW_SCIENTIFIC_QUESTION = 0
TERMINAL_HYPOTHESIS_COUNT = 0
```

## Sémantique impérative de l’objet

Pour tout contexte fully-aligned `X`, conserver impérativement le même cas réel :

```text
même vrai zéro X.zero
même miroir X.mirror
même source canonique de zéros
même capture complète
même premier retour X.block
même primeSide
même grammaire première M
même grammaire reconstruite M^Z
même fibre de hauteur
mêmes deux positions radiales
mêmes carriers direct et miroir
même transport orienté
mêmes deux bords start/finish
```

La règle centrale est :

```text
X.partnership.capture.primeSide = M
X.partnership.capture.primeSide = M^Z
```

sur le même objet et le même bloc.

Le partenariat est donc la localisation de la découverte `M^Z = M` sur l’individu, sa fibre et son vrai premier retour.

## Pourquoi l’objet du 19 août correspond exactement

Le type historique `FiberedCanonicalZeroPrimePartnership` avait été créé pour réunir dans un seul objet :

- un vrai zéro ;
- son vrai miroir ;
- la capture canonique de la source zéro ;
- `M^Z = M` ;
- les carriers du membre et du miroir ;
- leurs deux lectures de la même fibre de hauteur ;
- les holonomies et le transport cross.

`CanonicalLocalizedZeroPrimePartnership` a ensuite supprimé le défaut historique du bloc fixe `[2,4)` : il soude ces mêmes données au bloc premier réellement sélectionné par le partenariat.

Le `FullyAlignedSameEventContext` a finalement instancié ce partenariat sur le vrai premier retour et a remplacé l’ancienne capture vide par la fenêtre zéro canonique complète.

La recherche d’objet est donc terminée.

## Tests exécutables

Le fichier :

```text
formalization/rh_gap_criterion/RhGapCriterion/
SemanticTransportClosure20260821/FinalConditionalFirstReturnClosureTDD.lean
```

vérifie maintenant :

1. `X.partnership.zero = X.zero` ;
2. `X.partnership.block = X.block` ;
3. le même `primeSide` est `M` ;
4. le même `primeSide` est `M^Z` ;
5. le membre et son miroir appartiennent à la même capture complète ;
6. les deux carriers canoniques appartiennent au même partenariat ;
7. les deux lectures radiales appartiennent à la même fibre de hauteur ;
8. le même bloc est un retour grammatical exact ;
9. le non-retour OFF reste attaché au même membre et au même bloc ;
10. tout vrai zéro OFF fournit un tel contexte fully-aligned.

## Commandes de replay obligatoires

Depuis `formalization/rh_gap_criterion` :

```bash
lake env lean RhGapCriterion/SemanticTransportClosure20260821/FinalConditionalFirstReturnClosure.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/FinalConditionalFirstReturnClosureTDD.lean
lake build RhGapCriterion
```

## Audit obligatoire

```text
SORRY_COUNT = 0
ADMIT_COUNT = 0
NEW_AXIOMS = 0
ALLOWED_AXIOMS = propext, Classical.choice, Quot.sound
```

## Statut attendu après replay

```text
FINAL_OBJECT = CanonicalLocalizedZeroPrimePartnership
FINAL_OBJECT_INSTANCE = X.partnership
HISTORICAL_OBJECT = FiberedCanonicalZeroPrimePartnership
MZ_EQ_M_SAME_OBJECT = true
SAME_FIBER = true
SAME_BLOCK = true
SAME_MEMBER = true
SAME_MIRROR = true
TERMINAL_HYPOTHESIS_COUNT = 0
OBJECT_TO_FIND = 0
NEW_CONSTRAINT_TO_FIND = 0
NEW_SCIENTIFIC_QUESTION = 0
```

La compilation doit uniquement certifier cette substitution architecturale. Elle ne doit créer aucun nouveau socket, aucune nouvelle hypothèse et aucune nouvelle contrainte.
