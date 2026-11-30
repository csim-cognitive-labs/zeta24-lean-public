# E037 / Tour 10BJ — signal, densité et signature de passage sans perte

## Statut

```text
EXPERIMENT_ONLY = true
LEAN_PREMISE     = false
RH_CLAIM         = false
DISCOVERY        = zeros 1..1000
HOLDOUT          = zeros 1001..2000
```

Objectif : dépasser le simple relèvement `(Δq,Δr)` en conservant **le déplacement complexe complet** d'un membre à l'autre et en utilisant des échelles premières réelles.

## 1. Recroisement formel préalable

Deux acquis compilés sont load-bearing :

1. `Round26M56ZeroMetaPatternScaleRigidity.lean` : `windowed_mode_scale_intertwining` appliqué au programme donne exactement le facteur `exp((rho-1/2)*a)` sous translation d'échelle.
2. `Round26AMPrimeScaleCharacterFaithfulness.lean` : deux échelles `log p`, `log q` pour deux premiers distincts suffisent à séparer deux caractères d'échelle. La primalité est load-bearing pour le cas complexe général.

Donc le caractère d'échelle n'est pas seulement un détecteur : à deux échelles premières multiplicativement indépendantes, il constitue une coordonnée sans perte du membre.

## 2. Données

Les 2000 premières ordinées positives ont été recalculées avec `mpmath.zetazero`.

```text
gamma_1    = 14.134725141734695
gamma_1000 = 1419.4224809459956
gamma_2000 = 2515.286482924713
```

Découverte : 1..1000. Holdout non consulté pendant le choix de la règle : 1001..2000.

## 3. Densité intégrée : état de défaut plus fort que le bit de phase

Définir

```text
tau_k = theta(gamma_k)/pi = q_k + r_k
q_k   = floor(tau_k)
0 <= r_k < 1
e_k   = q_k - (k-2)
```

Sur 1..1000 : `e=-1:16`, `e=0:958`, `e=+1:26`.
Sur le holdout 1001..2000 : `e=-1:38`, `e=0:925`, `e=+1:37`.

Le même support d'arêtes apparaît dans les deux moitiés :

```text
-1 -> 0
-1 -> 1
 0 -> -1
 0 -> 0
 0 -> 1
 1 -> 0
```

Aucune arête nouvelle sur le holdout.

Règle résiduelle plus robuste :

```text
e=+1 => r < 1/2   : 0 violation / 2000
e=-1 => r > 1/2   : 0 violation / 2000
```

Le seuil plus fort `1/4,3/4`, découvert sur les 1000 premiers, échoue sur le holdout : 2 violations côté `e=+1`, 1 violation côté `e=-1`. Il est donc rejeté.

Cette grammaire à trois états reste une découverte finie, pas une loi universelle. Les réordonnancements déterministes des mêmes gaps font exploser `e` jusqu'à plusieurs centaines ; même le décalage cyclique de 1 introduit l'arête `-1 -> -1`, absente du réel.

## 4. Loi de compensation densité / phase

Définir le défaut continu

```text
D_k = k - 3/2 - theta(gamma_k)/pi = 1/2 - e_k - r_k.
```

Alors, par identité algébrique,

```text
Delta(tau_k) + Delta(D_k) = 1.
```

Résidu numérique maximum sur 1999 passages : `0`.

Sous la convention standard de demi-comptage aux ordinées de zéros, `D_k` est la forme attendue du terme d'argument de la formule de Riemann--von Mangoldt. Cette identification doit être formalisée séparément avant tout usage Lean.

## 5. Géométrie exacte du signal individuel

Pour `rho=1/2+i gamma` et multiplicité 1 :

```text
c(rho) = -1/(rho(rho+1))
S_gamma(u) = 2 Re(c(rho) exp(rho u)),   u=log x.
```

À l'axe `u=0` :

```text
S_gamma(0)
 = 2 (gamma^2-3/4) / ((gamma^2-3/4)^2 + 4 gamma^2) > 0

dS_gamma/du (0)
 = -3 / (gamma^2 + 9/4) < 0.
```

Sur les 2000 hauteurs : violations de `S(0)>0` = 0 ; violations de `S'(0)<0` = 0 ; résidu formule intercept max = `4.34e-19` ; résidu formule pente max = `1.73e-18`.

Les zéros du signal sont une progression géométrique en `x` : `x_{m+1}/x_m = exp(pi/gamma)`. Les amplitudes absolues de deux extrema successifs ont le rapport exact `exp(pi/(2 gamma))`.

Après normalisation par `exp(-u/2)`, la trajectoire complexe est un cercle si `Re rho = 1/2`; elle devient une spirale logarithmique pour `Re rho != 1/2`.

## 6. Cycle canonique à quatre phases — dérivé du signal, pas inventé

Pour le mode normalisé

```text
Z_rho(u) = exp(-u/2) c(rho) exp(rho u),
```

et `rho=1/2+i gamma` :

```text
Z(u + pi/(2 gamma)) / Z(u) =  i
Z(u + pi/gamma)     / Z(u) = -1
Z(u + 2pi/gamma)    / Z(u) =  1.
```

Test sur les 200 premières hauteurs : erreur max quarter-wave < `3.4e-14`; half-wave < `1.8e-14`; full-wave < `2.2e-14`.

Pour `beta != 1/2`, les mêmes rotations sont accompagnées d'une dilatation `exp((beta-1/2) a)`. La paire réfléchie a les mêmes rotations mais des dilatations réciproques.

C'est une origine analytique exacte d'un cycle à quatre phases. Elle ne prouve pas que les quatre transformations de la grammaire première sont ce cycle.

## 7. Relèvement exact à l'échelle 4

Définir

```text
nu4  = gamma log(4)/pi = q4 + r4
Lambda4(rho) = exp((rho-1/2) log 4).
```

Alors exactement :

```text
Lambda4
 = exp((beta-1/2) log 4) * (-1)^q4 * exp(i pi r4).
```

Le test numérique sur `beta in {0.25,0.40,0.49,0.50,0.51,0.60,0.75}` et quatre hauteurs donne une erreur de reconstruction à l'arrondi machine.

Interprétation : `q4,r4` = coordonnée angulaire complète ; `exp((beta-1/2)log4)` = coordonnée radiale ; `beta=1/2` = rayon 1 ; reflection `beta->1-beta` = rayon -> rayon^{-1}`.

## 8. Loi la plus forte trouvée : signature de PASSAGE à deux échelles premières

Pour deux membres `rho`, `sigma`, définir à un premier `p`

```text
Xi_p(rho,sigma) = exp((sigma-rho) log p).
```

Si `sigma-rho = DeltaBeta + i DeltaGamma`, alors

```text
|Xi_p|      = p^DeltaBeta
arg Xi_p    = DeltaGamma log p  mod 2pi.
```

Ainsi : passage vertical `DeltaBeta=0` -> rotation pure ; passage horizontal `DeltaGamma=0` -> dilatation réelle pure ; paire réfléchie même hauteur -> dilatations radiales réciproques.

Avec les deux premiers `2` et `3`, la paire `(Xi_2,Xi_3)` élimine l'ambiguïté de phase. C'est le pendant « passage » du théorème Lean déjà compilé `voiceScaleCharacter_two_prime_scales_injective`.

Sur les 1999 passages entre les 2000 vraies hauteurs : max erreur reconstruction `DeltaGamma = 8.88e-16`; max incohérence de phase `1.14e-15`.

Contrôle synthétique `DeltaBeta in {-0.4,-0.1,0,0.1,0.4}`, `DeltaGamma in {0,1,5,10,25,-7}` : max erreur DeltaBeta `2.78e-16`; max erreur DeltaGamma `8.88e-16`.

La signature à deux premiers est donc numériquement sans perte sur le périmètre, et l'injectivité correspondante est déjà démontrée formellement au niveau des caractères de membres par 10AM.

**C'est plus fort que `(Delta q,Delta r)`** : elle conserve les deux axes du déplacement complexe. Une collision de hauteur `DeltaGamma=0` ne devient plus un « gap zéro » sans information ; elle devient une transformation radiale.

## 9. Contrôle négatif : transition première locale -> géométrie du signal

Sur les premiers jusqu'à `299993`, 100 lignes zéro, chaque classe de transition première `00,01,10,11` rencontre les QUATRE transitions de signe possibles du signal. Les nombres de traversées de zéro entre deux premiers couvrent également des alphabets larges dans chaque classe.

```text
DIRECT_LOCAL_PRIME_TRANSITION_TO_SIGNAL_SIGN = REJECTED
```

Cela confirme E031-C5 : le raccord ne sera pas une lecture locale brute d'une transition première par une phase de signal.

## 10. Synthèse des expériences antérieures

E035 avait montré : le pont spectral `premiers <-> hauteurs` est réel, mais le premier couplage de classes est faux.

E036 avait montré : la phase des hauteurs possède un squelette deux états / quatre transformations, mais ce squelette seul est générique.

E037 ajoute trois informations : **densité** : le défaut `e` produit une grammaire finie beaucoup plus discriminante sur 2000 zéros et un holdout indépendant ; **signal** : le cycle quatre phases possède une origine analytique exacte, et le rayon encode exactement `Re rho-1/2` ; **passage** : deux échelles premières donnent une coordonnée sans perte du déplacement complexe entier.

## 11. Nouvelle rigidité active

Le meilleur porteur n'est plus `Delta gamma` ou `(Delta q,Delta r)`, mais :

```text
PASSAGE COMPLET
  member in / member out
  Delta rho = Delta beta + i Delta gamma
  density phase (q,r,e)
  Xi_2 = exp(Delta rho log 2)
  Xi_3 = exp(Delta rho log 3)
  multiplicity
  order
```

Le couple `(Xi_2,Xi_3)` est le raccord exact vers de vraies échelles premières. Il convertit axe horizontal des zéros -> rayon ; axe vertical des zéros -> angle, sans changer ni oublier l'objet.

## 12. Verrou après E037

Le verrou devient plus précis : trouver une loi issue de l'histoire première qui contraint la **composante radiale** de cette signature de passage sans supposer `Re rho=1/2`.

Il ne faut plus chercher un nouveau détecteur de `beta`. Le rayon le détecte déjà exactement.

Une propriété première, probablement multi-colonnes / ordre / densité, devrait forcer la transformation admissible à être isométrique sur le passage canonique. Une telle loi, combinée à 10AM, exercerait enfin une rigidité première réellement load-bearing.

## 13. Renforcement — loi de rang des fibres de hauteur

Le porteur bi-premier permet une formulation plus forte qui ne sélectionne plus un « intrus » individuel et ne suppose plus que les quatre transitions premières doivent se recopier côté hauteurs.

Pour une hauteur commune `gamma` et un membre `rho=beta+i gamma`, poser

```text
delta = beta - 1/2
chi_x(rho) = exp((rho-1/2) log x) = x^delta exp(i gamma log x).
```

Pour le réfléchi `sigma=1-beta+i gamma` et deux échelles distinctes `p,q>1`, la matrice des deux trajectoires est

```text
M_pq = [ chi_p(rho)   chi_p(sigma) ]
       [ chi_q(rho)   chi_q(sigma) ].
```

Son déterminant se calcule exactement :

```text
det M_pq
 = exp(i gamma (log p + log q))
   * ((p/q)^delta - (q/p)^delta).
```

Donc, pour `p != q` :

```text
beta = 1/2   <=> det M_pq = 0   <=> rang(M_pq)=1
beta != 1/2  <=> det M_pq != 0  <=> rang(M_pq)=2.
```

Le déterminant de Gram vaut `|det M_pq|^2`. Il est donc strictement positif hors ligne et exactement nul sur la ligne. Contrairement à l'ancienne tentative de matrice positive 10I, ce témoin n'a aucun problème de signe de termes croisés : sa positivité est une identité de Gram sur DEUX trajectoires individuelles, pas une hypothèse PSD sur une somme collective.

Stress adversarial : `beta=.01,.10,.25,.40,.49,.50,.51,.60,.75,.90,.99`; `gamma=gamma_1,100,1000,gamma_2000`; `(p,q)=(2,3),(2,5),(3,7),(5,11)`.

```text
max erreur formule determinant        = 1.45e-12
max |det| ou Gram-det sur beta=1/2    = 0
min |det| hors ligne                  = 8.109e-3
max erreur Gram-det - |det|^2         = 1.59e-15
min Gram-det hors ligne               = 6.576e-5
```

La petite erreur absolue de la formule du déterminant aux grandes phases est uniquement l'évaluation flottante de deux expressions algébriquement identiques ; le critère de rang n'est pas fondé sur cette tolérance.

## 14. Version bloc entier : multiplicité contre dispersion horizontale

La densité seule compte la masse d'un bloc de hauteur mais ne distingue pas un zéro de multiplicité `m` sur la ligne de plusieurs membres distincts à la même hauteur. La loi de rang les sépare.

Pour TOUS les membres de hauteur `gamma`, construire les colonnes `v_rho=(chi_p(rho),chi_q(rho))`. Les duplications dues à la multiplicité ne changent pas le rang. En revanche deux membres de même hauteur ayant des parties réelles distinctes donnent deux colonnes linéairement indépendantes. La symétrie `beta -> 1-beta` implique donc : fibre de hauteur de rang 1 + symétrie réfléchie -> toutes les parties réelles de la fibre valent 1/2 ; off-line à cette hauteur -> la fibre contient beta et 1-beta avec beta != 1/2 -> rang >= 2.

C'est une formulation plus robuste que « détecter un zéro intrus » : elle porte sur la fibre canonique entière des vrais zéros à une hauteur donnée.

## 15. Déterminant multiplicatif du signal démultiplexé

Après retrait de la rotation commune `exp(i gamma log x)` et du facteur critique `x^(1/2)`, le bloc réfléchi a la forme exacte

```text
E_gamma(x) = a x^delta + b x^(-delta)
```

avec `a,b` canoniques et non nuls. Sur le rectangle multiplicatif `(1,p,q,pq)` :

```text
E(1) E(pq) - E(p) E(q)
 = a b (p^delta-p^(-delta)) (q^delta-q^(-delta)).
```

Donc cette quantité est exactement nulle sur la ligne et non nulle hors ligne pour `p,q>1`. Le stress précédent donne une erreur maximale de reconstruction de `6.92e-20`.

Cette forme mesure directement la **dimension radiale du signal** sans phase, sans moyenne, sans classification et sans appariement positionnel zéro-premier.

## 16. Contrôle d'échelle lointaine de la coordonnée de densité

Le fichier public de 100 000 ordinées d'Odlyzko a été utilisé uniquement comme contrôle ponctuel externe, pas comme donnée d'apprentissage. Aux rangs 10 000, 50 000 et 100 000 :

```text
k=10 000   gamma= 9877.782654004   e=0   r=0.6792696705
k=50 000   gamma=40433.687385462   e=0   r=0.5932663761
k=100 000  gamma=74920.827498994   e=0   r=0.4050885797
```

Ce contrôle ponctuel ne transforme PAS la machine `e in {-1,0,1}` en loi universelle. Les règles classiques de Gram interdisent précisément une telle extrapolation sans preuve.

## 17. Nouvelle hiérarchie des objets après E037

```text
NIVEAU 1 — porteur sans perte
  source exacte des vrais zéros
  -> fibres de hauteur
  -> caractère de changement d'échelle à deux premiers.

NIVEAU 2 — géométrie exacte
  déplacement vertical   -> rotation
  déplacement horizontal -> dilatation
  même hauteur hors ligne -> deux rayons réciproques
  fibre ON -> rang 1
  fibre OFF -> rang >= 2.

NIVEAU 3 — densité / ordre
  tau=q+r
  e=q-(k-2)
  Delta tau + Delta D = 1
  machine finie observée et contrôles adversariaux.

NIVEAU 4 — projections possibles
  bit de phase / quatre transformations / scale-four.
```

Le NIVEAU 4 n'est plus supposé fondamental. Le fait que quatre transformations apparaissent est conservé comme résultat expérimental, mais la falsification du couplage local avec les transitions premières montre qu'il peut s'agir d'une projection du véritable mécanisme de changement d'échelle.

## 18. Verrou plus fort après E037

Le verrou n'est plus seulement « forcer une loi sur `(Delta q,Delta r)` ». Il devient :

> **dériver de l'histoire première une loi de RANG UN des fibres de hauteur pour la représentation bi-première du changement d'échelle, ou une propriété équivalente qui empêche une composante radiale bidimensionnelle.**

Cette formulation combine exactement : hauteur -> fréquence/fibre ; densité -> ordre et masse de la fibre ; signal -> rotation + enveloppe radiale ; premiers distincts -> représentation fidèle à deux échelles ; symétrie zêta -> beta et 1-beta dans la même fibre hors ligne ; multiplicité -> poids, sans augmentation artificielle du rang.

`Round26AMPrimeScaleCharacterFaithfulness` fournit déjà la fidélité des deux échelles premières. Ce qui manque reste une loi **prime-side indépendante** imposant le rang un. Affirmer simplement ce rang un pour toutes les fibres serait de force terminale ; ce n'est donc pas une prémisse autorisée.

Le candidat de recherche suivant doit chercher cette loi dans les structures exactes de l'histoire première (ordre, densité, fenêtres, changement d'échelle, identités B4/Mellin), et non dans une égalité artificielle de labels.
