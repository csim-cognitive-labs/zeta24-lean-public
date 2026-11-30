# EQ5 — catalogue anti-lissage des flèches actives

Date : 2026-08-24

Objectif : classer les principaux objets du pipeline selon l’information OFF effectivement conservée. Les classes sont :

```text
LOSSLESS_FOR_X   : injectif/reconstructible sur le discriminant X
PARTIAL          : conserve une partie utile mais perd au moins une coordonnée active
SMOOTHING        : identifie des cas OFF et ON sur le discriminant recherché
BUNDLE_SAFE      : conserve les données brutes côte à côte ; la perte dépend seulement de la projection choisie ensuite.
```

## 1. Support ordonné des zéros

### `positiveRepresentatives` / `orderedPositiveRepresentatives`

Conserve :

```text
exact complex point
support distinct
member identity
height
real part
order (Im,Re)
Nodup
```

Classification :

```text
BUNDLE_SAFE / LOSSLESS ON ZERO SUPPORT
```

La multiplicité analytique n’est pas développée en copies de lignes.

### `constellationHeights`

Conserve :

```text
une hauteur par point distinct
répétition de gamma si deux points distincts ont même hauteur.
```

Perd :

```text
Re
identité complexe des endpoints si utilisée seule.
```

Classification : `PARTIAL`.

### `constellationGaps` / `zeroConstellationWindowGaps`

Conserve :

```text
exact difference of consecutive support heights
exact zero-gap.
```

Perd si utilisé seul :

```text
absolute heights
endpoint identities
radial distance.
```

Classification : `LOSSLESS_FOR_EXACT_ZERO_GAP`, `PARTIAL` pour la signature OFF complète.

Règle : toujours transporter avec l’index et les endpoints lorsque l’arête devient load-bearing.

---

## 2. Capture collective / grammaire reconstruite

### `sourceZeroChannel`

Conserve : contribution collective de tous les zéros.

Perd :

```text
member index
mirror pairing provenance
adjacent zero-edge identity
exact zero-gap attachment.
```

Classification : `SMOOTHING_FOR_LOCAL_INTRUDER_PROVENANCE`.

### `zerosPrimePosition`, `zerosPrimeGap`, `M^Z`

Les égalités compilées vers `p`, `gnat` rendent tout objet déterministe dérivé grammaticalement invariant sous toute hypothèse portant sur un zéro.

Classification :

```text
TOTAL_SMOOTHING_FOR_OFF_GRAMMATICAL_DEFECT
```

Ils restent des objets exacts de reconstruction première, mais pas un détecteur OFF.

---

## 3. `CanonicalTrueZeroTransformedGrammarCarrier`

Le carrier porte explicitement :

```text
basePoint
reflectedPoint
source
reflectedSource
state
signedTransition
character at every prime scale
edgeCocycle.
```

Le module EX précise que `source` n’est **jamais quotientée**.

Classification :

```text
BUNDLE_SAFE
```

C’est actuellement l’un des meilleurs objets bruts pour une chaîne anti-lissage.

### `toGrammarState`

Ne dépend pas du membre.

Classification : `TOTAL_SMOOTHING_FOR_OFF`.

### `toRawSignature = source`

Conserve la provenance source-sensitive, perd hauteur et radialité.

Classification : `PARTIAL`.

### `toTwistedTower`

Conserve le défaut radial dans le module et la hauteur dans la phase, en plus de la grammaire.

Classification : `LOSSLESS_FOR_SIGNED_RADIAL_D` sur une échelle réelle `p_n>1`; `PARTIAL` pour toute la paire si le basePoint n’est pas gardé en parallèle.

### `toBlockHolonomy`

Valeur exacte : rapport de caractères aux deux extrémités.

Conserve :

```text
signed radial d via the modulus
height phase modulo the block phase
same carrier provenance if kept with carrier.
```

Perd : détails des arêtes intérieures par télescopage.

Classification : `LOSSLESS_FOR_SIGNED_RADIAL_D`, `PARTIAL` pour le chemin complet.

### `toCrossOperator` / `BlockCrossOperator`

Après retrait de la phase de hauteur commune :

```text
[[0,R^(-d)],[R^d,0]].
```

Conserve exactement le défaut signé dans une base orientée fixée.

Classification : `LOSSLESS_FOR_SIGNED_RADIAL_D_AND_ORIENTATION`.

Projections interdites comme discriminant unique :

```text
product of off-diagonal entries
square
trace
determinant
spectrum
similarity class.
```

Toutes sont `TOTAL_SMOOTHING` sur `d`.

---

## 4. Résidus orientés et données Laurent

### `carrierOrientedResidue`

Valeur :

```text
(1/4) * (- zetaZeroMultiplicity rho).
```

Reflection preserve cette donnée exactement.

Conserve : multiplicité singulière et normalisation commune des continuations `tau15/tau51`.

Perd :

```text
height
radial d
mirror width
orientation gain.
```

Classification : `TOTAL_SMOOTHING_FOR_RADIAL_OFF`, utile seulement comme **normalisation/provenance commune**.

### `carrierBaseLaurentDatum rho M`

Valeur :

```text
accumulationConstant(M) * carrierOrientedResidue.
```

Un datum unique à une base conserve du radial mais le rapport réflexion/direct est confondu avec le facteur global `reflectedSource/source`.

Classification : `PARTIAL`.

### `reflectedLaurentBaseRatio rho M`

Formule exacte :

```text
R_M = reflectedSource/source * |towerCharacter(p_M,rho)|^2
    = GLOBAL_SOURCE_FACTOR * p_M^(-2d).
```

Un seul `M` : `PARTIAL`, car `d` est confondu avec le facteur source global.

### Deux bases `M != N`

```text
R_M/R_N = (p_M/p_N)^(-2d).
```

Le facteur source global s’annule. Une jauge globale commune s’annule également.

Classification :

```text
LOSSLESS_FOR_SIGNED_RADIAL_D
GLOBAL_GAUGE_INVARIANT
TERMINAL_DISCRIMINANT
```

C’est la meilleure conservation actuellement auditée du trouble radial OFF.

Attention : la contrainte `R_M=R_N` reste terminale et ne doit pas être supposée.

---

## 5. Multiplicité

### Support distinct

```text
OFF pair simple -> 2 points
ON double       -> 1 point with multiplicity 2.
```

Classification : `LOSSLESS` pour cette distinction.

### Multiplicity mass / multiplicity by height

Les deux configurations donnent masse `2`.

Classification : `TOTAL_SMOOTHING` pour OFF-pair vs ON-double.

---

## 6. First-return bundle

`FullyAlignedSameEventContext` + `FullyAlignedRigidityClosure` conservent sur le même événement :

```text
same zero and mirror
same actual first return
opposite endpoint orientations
row defects at both endpoints
exact prime block
M^Z=M on block
common nonzero oriented singular datum
full capture members
radial defect through linked carrier contexts.
```

Classification : `BUNDLE_SAFE`.

Le danger n’est pas le bundle ; ce sont les projections symétriques qu’on lui applique ensuite.

---

## 7. Verdict EQ5

```text
BEST_RAW_ZERO_OBJECT                 = ordered distinct-support context
BEST_RAW_TRANSPORT_OBJECT            = canonicalCarrier / oriented BlockCrossOperator
BEST_GAUGE_SAFE_RADIAL_DISCRIMINANT  = two-base reflected Laurent cross-ratio
TOTAL_GRAMMATICAL_SMOOTHING_POINT    = zerosPrimePosition/zerosPrimeGap derived grammar
TOTAL_OPERATOR_SMOOTHING             = product/square/trace/det/spectrum/similarity
TOTAL_SUPPORT_SMOOTHING              = multiplicity mass in place of distinct support
```

Le prochain producteur doit donc consommer **une donnée qui reste sur la voie LOSSLESS**. Chercher une exclusion sur un objet déjà classé `SMOOTHING` est désormais interdit par la méthodologie maître.
