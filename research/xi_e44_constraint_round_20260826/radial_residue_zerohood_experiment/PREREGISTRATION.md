# Pré-enregistrement — résidu radial et zerohood de zêta

Date : 2026-08-27

## Hypothèse testée

Pour un point non trivial `s = 1/2 + x + i*gamma`, le résidu radial du quartet est

```text
E_rad = 4*x^2.
```

La question expérimentale directe est :

```text
riemannZeta(s) = 0  ET  E_rad > 0
```

peut-elle être observée ?

Le test ne doit utiliser ni somme sur les zéros, ni budget agrégé, ni reconstruction prime-side, ni normalisation qui puisse effacer la coordonnée radiale individuelle.

## Données déjà consommées

Les rangs 1..120 ont déjà été utilisés dans les campagnes précédentes. Ils servent uniquement de contrôles de reproductibilité.

## Holdout nouveau

Les rangs 121..200 sont réservés à ce test. Avant exécution, aucune valeur issue de ce holdout ne doit être utilisée pour fixer un seuil ou modifier le protocole.

Le domaine de hauteur attendu est approximativement `270 < gamma < 400`; les valeurs exactes des gamma sont lues seulement pendant l'exécution.

## Expérience A — perturbation radiale individuelle à hauteur fixe

Pour chaque zéro central du holdout `rho_n = 1/2 + i*gamma_n`, évaluer zêta aux points

```text
1/2 +/- x + i*gamma_n
```

pour

```text
x in {1e-6,1e-5,1e-4,1e-3,1e-2,.05,.1,.2,.3,.4,.49}.
```

Mesures :

```text
|zeta|
E_rad = 4*x^2
|zeta|/|x|
|zeta' (rho_n)|
relative_error = ||zeta|/|x| - |zeta' (rho_n)|| / |zeta' (rho_n)|
```

Prédiction de la théorie : aucun point avec `x != 0` ne doit satisfaire `|zeta|=0`; pour les plus petits x, `|zeta|/|x|` doit tendre vers `|zeta'(rho_n)|` lorsque le zéro central est simple.

Ce test est individuel : aucune somme entre zéros n'est autorisée.

## Expérience B — recherche bidimensionnelle depuis des graines OFF

Pour chaque rang du holdout, lancer un solveur sur les deux équations réelles

```text
Re zeta(beta+i*t) = 0
Im zeta(beta+i*t) = 0
```

depuis les graines

```text
beta in {.51,.55,.60,.70,.90}
delta_t in {-.20, 0, +.20}
t0 = gamma_n + delta_t.
```

Chaque racine retournée doit être vérifiée à haute précision indépendamment du solveur.

Classification :

```text
CENTER_ROOT      si |beta-1/2| <= 1e-25
OFF_CANDIDATE    si |beta-1/2| > 1e-12 et |zeta| <= 1e-30
FAILED/AMBIGUOUS sinon
```

Tout `OFF_CANDIDATE` interdit une conclusion favorable et déclenche immédiatement un audit indépendant par argument-principe local.

## Expérience C — compteur par contour, sans apprendre du label nul

Construire des rectangles strictement droits couvrant `270 <= t <= 400` :

```text
strict-right : beta in [0.5001,0.999]
control      : beta in [0.4999,0.999]
```

Les hauteurs sont découpées en bandes afin d'éviter qu'un winding global nul masque une paire de contributions opposées. Le compteur est calculé bande par bande et totalisé seulement après affichage des comptes individuels.

Le contour control doit reproduire le nombre connu de zéros centraux dans la même fenêtre. Le contour strict-right teste directement les zéros à résidu radial positif.

Règles numériques :

```text
mpmath precision >= 80 digits
adaptive boundary refinement
max adjacent phase increment target <= pi/4
record min |zeta| on boundary
no zero may lie numerically on a boundary
```

Un winding non nul dans une bande strict-right est un signal de zéro OFF potentiel et doit être raffiné, jamais moyenné avec une autre bande.

## Expérience D — lien direct avec le résidu radial

Pour tout candidat racine obtenu par B ou détecté par C, enregistrer sans transformation :

```text
beta
gamma
x = beta-1/2
E_rad = 4*x^2
|zeta(beta+i*gamma)|
```

Le test terminal de l'expérience est donc exactement :

```text
EXISTS_ZERO_WITH_POSITIVE_RADIAL_RESIDUE = true/false/undetermined
```

## Critères de conclusion

- `REFUTED_EXPERIMENTALLY` uniquement si un véritable candidat OFF est trouvé puis confirmé indépendamment.
- `SUPPORTED_ON_HOLDOUT` si A, B et C ne trouvent aucun OFF et si les contrôles positifs passent.
- `INCONCLUSIVE` en cas d'échec de contrôle, de résolution insuffisante ou de contour non certifiable numériquement.

Même un résultat `SUPPORTED_ON_HOLDOUT` n'est pas une preuve de RH. Il autorise seulement à chercher ensuite le mécanisme analytique qui explique l'observation.

```text
RIEMANN_HYPOTHESIS_PROVED = false
```
