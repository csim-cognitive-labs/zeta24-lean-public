# Expérience — support distinct vs multiplicité : un lissage OFF -> ON double

Date : 2026-08-24

## 1. Deux configurations exactes

OFF synthétique, paire miroir simple :

```text
rho  = (1/2-d) + i gamma, multiplicité 1
rho* = (1/2+d) + i gamma, multiplicité 1
d != 0
```

Contrôle ON double :

```text
z = 1/2 + i gamma, multiplicité 2.
```

La question n’est pas de prétendre qu’un zéro double ON existe à une hauteur donnée ; c’est un contrôle adversarial de représentation : quelles projections rendent ces deux configurations indiscernables ?

## 2. Résultat de l’ablation de représentation

Pour `gamma = 100`, `d = 0.1` :

| représentation | OFF | ON double | distingués ? |
|---|---|---|---|
| support complet `(Re,Im,mult)` | deux points `(0.4,100,1),(0.6,100,1)` | un point `(0.5,100,2)` | OUI |
| nombre de points distincts | 2 | 1 | OUI |
| ensemble des hauteurs distinctes | `{100}` | `{100}` | NON |
| multiplicité totale | 2 | 2 | NON |
| multiplicité agrégée par hauteur | `{100 -> 2}` | `{100 -> 2}` | NON |
| hauteurs développées selon multiplicité | `[100,100]` | `[100,100]` | NON |
| hauteurs du support, une fois par point | `[100,100]` | `[100]` | OUI |
| gaps du support distinct | `[0]` | `[]` | OUI |
| gaps après développement de multiplicité | `[0]` | `[0]` | NON |

## 3. Conclusion

Le discriminant ZERO-GAP n’est sûr que s’il signifie :

```text
deux POINTS complexes distincts du support
+ même hauteur exacte
+ arête entre deux entrées distinctes de la vue ordonnée
+ gap de hauteur exactement 0.
```

Il ne doit jamais être remplacé par :

```text
multiplicité totale 2 à une hauteur
```

ni par une liste où une multiplicité 2 est développée en deux copies artificielles du même point.

Sinon une paire OFF simple et un zéro double ON deviennent représentationnellement identiques.

## 4. Audit du dépôt

`orderedPositiveRepresentatives T` est obtenu depuis `positiveRepresentatives T`, un `Finset` de vrais zéros non triviaux, puis trié. Le dépôt prouve `Nodup` et l’injectivité de la clé `(Im,Re)`. La représentation ordonnée active porte donc chaque **point complexe distinct une seule fois** ; une multiplicité analytique n’est pas transformée en duplication de ligne.

Cette représentation est adaptée au discriminant ZERO-GAP et doit rester load-bearing.

En revanche, tout objet ne gardant que :

```text
total multiplicity
multiplicity by height
height set
expanded multiplicity list
```

est classé `SMOOTHING` pour la distinction OFF-pair / ON-double.

## 5. Règle ajoutée à la doctrine anti-lissage

```text
DISTINCT_SUPPORT_RULE:
  Never replace distinct zero support points by multiplicity mass before contradiction.

ZERO_GAP_RULE:
  A terminal zero-gap witness must carry endpoint identities and endpoint inequality.

MULTIPLICITY_RULE:
  Multiplicity is an additional coordinate, never a substitute for support cardinality.
```

## 6. Verdict

```text
OFF_PAIR_AND_ON_DOUBLE_HAVE_SAME_TOTAL_MULTIPLICITY = true
OFF_PAIR_AND_ON_DOUBLE_HAVE_SAME_HEIGHT_MASS = true
EXPANDING_MULTIPLICITY_CAN_CREATE_FALSE_ZERO_GAP_EQUIVALENCE = true
DISTINCT_SUPPORT_REPRESENTATION_SEPARATES_THEM = true
CURRENT_ORDERED_POSITIVE_REPRESENTATIVES_IS_DISTINCT_SUPPORT = true
```
