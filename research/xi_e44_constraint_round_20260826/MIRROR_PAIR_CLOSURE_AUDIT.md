# Audit miroir / fermeture XI — 2026-08-26

## 1. Théorie testée

Théorie utilisateur initiale : un zéro hors ligne s'annulerait avec son miroir et ne pourrait donc plus satisfaire les autres conditions nécessaires à l'annulation.

Verdict : la formulation littérale est fausse, mais elle contient une intuition exploitable.

Les théorèmes existants montrent :

- un zéro OFF engendre un quartet de quatre vrais zéros distincts, de même multiplicité ;
- la paire de même hauteur est une symétrie exacte sous le miroir ;
- la valeur `reflectedPairPsi` de la paire est elle-même miroir-invariante ;
- le miroir ne distingue donc jamais gauche/droite : il ne voit que la distance au centre ;
- dans la différence des deux lignes Perron, la phase commune s'annule exactement ;
- hors centre, il reste une dissymétrie radiale et la norme de cette différence devient strictement croissante sur toutes les grandes échelles premières.

Sources Lean existantes :

```text
TrueZeroQuartet.lean
Round26AVReflectedDifferenceClosedForm.lean
Round26AYReflectedPairMirrorInvariance.lean
```

Conclusion : `MIRROR = SYMMETRY`, pas `SELF_CANCELLATION_OF_ZEROHOOD`.

## 2. Reformulation XI exacte

Pour une paire à même hauteur, la symétrie de xi sépare deux canaux :

```text
canal commun      = partie paire / réelle
canal différence  = partie impaire / imaginaire
```

Au centre, le point est fixe sous le miroir : le canal différence est automatiquement nul.

Hors centre, les deux points sont distincts. Si un point OFF était un zéro de xi, son miroir le serait aussi ; le canal commun et le canal différence seraient alors simultanément nuls.

C'est exactement le verrou `A=0` et `G=0`.

La symétrie ne fournit donc pas encore la contradiction ; elle explique pourquoi l'OFF doit satisfaire une condition supplémentaire.

## 3. TDD-M1 — pont fort XI -> Perron

Hypothèse testée :

```text
annulation du canal miroir XI
=> différence des lignes miroir Perron = 0.
```

Résultat : REFUTE.

À `beta=0.6`, on trouve des hauteurs où `Im xi(beta+i t)=0` alors que la différence miroir Perron est non nulle.

Premier exemple :

```text
t = 15.583808886273148...
Re xi = -0.000803810168658...
Im xi ~ 2.1e-54
```

Norme de la différence Perron (multiplicité unité) :

```text
X=2    0.000807925106694
X=3    0.00156100953753
X=5    0.00295532584598
X=11   0.00656470862096
X=101  0.0393027914718
```

Même phénomène sur les racines suivantes du canal imaginaire à beta=0.6.

Statut :

```text
XI_ODD_ZERO_IMPLIES_PERRON_MIRROR_ZERO = REFUTED
```

Aucun futur raisonnement ne doit utiliser ce pont.

## 4. TDD-M2 — loi de taille miroir

Objet déjà défini dans `Round26AYReflectedPairMirrorInvariance.lean` :

```text
ReflectedPairPsiSizeLaw C
```

Expérience locale indépendante avec gamma=14.134725141734693 et normalisation par `sqrt(N)` :

```text
beta=0.50 : 0.141643, 0.141441, 0.141411, 0.141407, 0.141407
beta=0.51 : 0.141793, 0.141779, 0.142010, 0.142345, 0.142758
beta=0.49 : identique à beta=0.51
beta=0.60 : 0.156940, 0.176522, 0.205708, 0.245885, 0.299161
beta=0.40 : identique à beta=0.60
beta=0.90 : 0.458313, 1.123961, 2.812727, 7.061215, 17.735406
beta=0.10 : identique à beta=0.90
```

pour `N=10^2,...,10^6`.

Lecture :

- miroir beta <-> 1-beta : invariance numérique exacte ;
- centre : enveloppe `sqrt(N)` compatible avec une constante ;
- OFF : la quantité normalisée croît, de plus en plus vite lorsque la distance au centre augmente.

Cela confirme la géométrie de la loi de taille. Cela ne prouve PAS que le côté premier impose cette loi à toute paire de vrais zéros.

Statut :

```text
MIRROR_SIZE_DISCRIMINANT = STRONGLY_SUPPORTED
PRIME_SIDE_SIZE_LAW = OPEN / POSSIBLY_TARGET_STRENGTH
```

## 5. TDD-M3 — mécanisme central dérivé/interlacement

Avec `h(t)=xi(1/2+i t)`, le développement centré donne sur le bord central :

```text
G(0,t) = -h'(t)
```

Expérience sur les 60 premiers zéros centraux : dans chacun des 59 intervalles consécutifs, le scan de `h'` détecte exactement un zéro.

```text
59/59 intervals : exactly one central derivative zero
```

Ceci renforce l'hypothèse d'interlacement, mais ne la prouve pas universellement.

Nouvelle route :

```text
central strict interlacing
+ absence de bifurcation/tangence lors du transport radial
=> interlacing A/G préservé
=> aucun zéro commun OFF.
```

Le maillon `absence de bifurcation/tangence` reste à dériver.

## 6. Hypothèses nouvelles

### H15 — dissymétrie radiale miroir

Statut : `LEAN_PROVED_EXISTING`.

Après annulation exacte de la phase commune, un OFF laisse une dissymétrie de taille qui devient strictement croissante aux grandes échelles premières.

Cette hypothèse est déjà un théorème dans `Round26AVReflectedDifferenceClosedForm.lean`.

### H16 — auto-annulation du zéro par miroir

Statut : `REFUTED_AS_STATED`.

Le miroir duplique le zéro et préserve la paire ; il ne consomme pas ou n'annule pas le zéro initial.

### H17 — incompatibilité miroir de taille

Hypothèse : il existe une borne de taille indépendante, provenant du canal premier ou d'une représentation de bord, que toute paire issue de vrais zéros doit respecter, et cette borne a l'échelle centrale `sqrt(x)`.

Combinée à H15, tout OFF finit par la violer.

Statut : `OPEN_HIGH_VALUE`, avec risque `TARGET_STRENGTH` très élevé. Toute preuve doit être auditée contre l'équivalence classique `|psi(x)-x| = O(sqrt(x) log^2 x)`.

### H18 — interlacement central puis transport sans bifurcation

Hypothèse : le strict interlacement `h / h'` observé au centre se prolonge radialement parce qu'aucune naissance, fusion ou tangence des composantes A/G n'est permise dans le demi-strip.

Statut : `OPEN_HIGH_VALUE_TDD`.

### H19 — kernel positif spécifique E44/XI

Hypothèse libre : construire un noyau canonique issu des contacts E44 et de xi, dont le côté premier possède une positivité démontrable indépendamment de RH, tandis qu'un quartet OFF donne une contribution de signe interdit.

Statut : `OPEN_FREE`, mais les anciens essais génériques Li/Weil/SOS du dépôt sont déjà classifiés comme tautologiques, équivalents à RH ou zero-oracle. Le noyau doit donc exploiter une structure E44 réellement nouvelle et passer un audit de force.

## 7. Routes explicitement fermées par cet audit

```text
mirror itself cancels an OFF zero                    = false
XI odd-channel zero => Perron mirror difference zero = false
mirror side asymmetry as detector                    = false
finite endpoint jets alone determine zero count      = false (existing exact no-go)
generic Weil/Li positivity assumed as terminal law   = target-strength / closed
```

## 8. Verrou après cet audit

Deux formulations restent réellement actives :

1. `A` et `G` ne peuvent avoir de zéro commun hors centre ;
2. le compteur entier concret strict-right doit être forcé à zéro par une propriété analytique indépendante.

La nouvelle théorie miroir ne ferme pas encore RH. Elle réduit toutefois le type de mécanisme admissible : il doit être une loi de **taille radiale** ou une loi d'**interlacement/transport**, pas une simple loi de symétrie.

```text
RIEMANN_HYPOTHESIS_PROVED = false
```
