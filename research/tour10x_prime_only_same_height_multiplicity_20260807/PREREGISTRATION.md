# Tour 10X — PRÉENREGISTREMENT

Écrit AVANT toute exécution et avant toute lecture d'une hauteur certifiée.

## 1. Question unique

À partir de l'histoire des nombres premiers seule, le pipeline spectral du Tour
10T contient-il assez d'information pour distinguer

```text
1 membre  à une hauteur donnée
2 membres complexes distincts partageant exactement cette même hauteur ?
```

## 2. Dérivation exacte avec la normalisation RÉELLE du Tour 10T

### 2.1 Signal effectivement construit

`prime_zero_recovery.compute_O` construit

```text
O(u) = POLE(u) + ARCH(u) - D(u)
```

qui, par la formule explicite de Weil avec la fonction test paire

```text
h_u(r) = 2 cos(r u) exp(-σ² r² / 2)
```

vaut la somme sur les zéros non triviaux

```text
O(u) = Σ_ρ h_u(r_ρ),        ρ = 1/2 + i r_ρ.
```

La variable d'échantillonnage est `u`, pas de changement de variable caché :
`build_u_grid` produit `u_grid = arange(u_lo, u_hi_eff, du)`.

### 2.2 Coordonnée d'un membre général

Pour `ρ = β + i γ`, posons `δ = β − 1/2`. Alors

```text
r_ρ = −i(ρ − 1/2) = γ + i(1/2 − β) = γ − i δ.
```

`δ = 0` est exactement la ligne critique.

### 2.3 Pôle discret

`cos(r u) = (e^{i r u} + e^{−i r u}) / 2`. La branche `e^{+i r u}` échantillonnée
au pas `du` donne le pôle

```text
z = e^{i r du} = e^{i(γ − iδ) du} = e^{i γ du} · e^{δ du}.
```

D'où, avec la normalisation exacte du Tour 10T :

```text
pole_argument(ρ) = γ · du
pole_modulus(ρ)  = exp(δ · du) = exp((β − 1/2) · du)
```

Le facteur d'amortissement gaussien `exp(−σ² r²/2)` ne dépend pas de `u` : il
entre dans l'AMPLITUDE (complexe si `δ ≠ 0`), jamais dans le pôle. La dérivation
`angle = hauteur`, `module = position transverse` est donc établie, et non
supposée.

### 2.4 Membre réfléchi

Pour `1 − conj(ρ) = (1 − β) + i γ`, on a `δ ↦ −δ` et `γ ↦ γ`, donc

```text
pole_argument(1 − conj ρ) = γ · du       (IDENTIQUE)
pole_modulus (1 − conj ρ) = exp(−δ · du) (RÉCIPROQUE)
```

### 2.5 Conclusion de la dérivation

```text
δ = 0 : l'orbite {ρ, conj ρ} a DEUX membres distincts ;
        au bord positif, UN pôle, de module exactement 1.

δ ≠ 0 : l'orbite {ρ, conj ρ, 1−ρ, 1−conj ρ} a QUATRE membres distincts ;
        au bord positif, DEUX pôles de MÊME argument γ·du
        et de modules RÉCIPROQUES exp(±δ·du).
```

C'est exactement la traduction spectrale du verrou cardinal
`nombre de membres` contre `nombre de hauteurs distinctes`.

```text
GENERAL_COMPLEX_POLE_DERIVATION_VALID = true
```

### 2.6 Échelle numérique du signal recherché

Au rung R5 du Tour 10T (`sigma=0.075`, `du=0.0142`), une perturbation `δ = 0.03`
donne

```text
module = exp(0.03 × 0.0142) = 1.000426
séparation des deux modules ≈ 2 δ du ≈ 8.5e-4
```

La difficulté est donc une SÉPARATION EN MODULE de l'ordre de 1e-3 à argument
identique. C'est précisément ce que la calibration synthétique doit trancher, et
c'est pourquoi aucune conclusion ne peut être tirée du signal réel avant elle.

## 3. Ce que le Tour 10T détruit et que 10X doit conserver

`esprit_frequencies` calcule `r = abs(z)` puis l'ABANDONNE, ne garde que
`gamma = angle(z)/du`, et termine par

```python
freqs = np.array(sorted(set(np.round(freqs, 6))))
```

Cette déduplication porte sur l'ARGUMENT SEUL : elle fusionne exactement les deux
pôles que 10X cherche à distinguer. Elle est INTERDITE ici. 10X déduplique sur le
pôle complexe complet et ne modifie pas le pipeline canonique 10T.

## 4. Test central préenregistré

Le test n'est PAS « le module vaut-il 1 ? ». Il est :

```text
DEUX PÔLES DISTINCTS DE MÊME ARGUMENT
SONT-ILS RÉCUPÉRÉS COMME DEUX MEMBRES ?
```

Critère de succès d'un cas synthétique off-line, fixé a priori :

```text
- au moins 2 pôles récupérés dans une fenêtre d'argument de ±1e-3 rad autour de γ·du ;
- leurs modules de part et d'autre de 1, à mieux que 25 % de |δ·du| en erreur absolue ;
- produit des modules à 1 près de 1e-3 (réciprocité) ;
- erreur de hauteur |γ̂ − γ| ≤ 1e-3.
```

Critère de succès du cas synthétique on-line :

```text
- exactement 1 pôle dans la fenêtre d'argument ;
- module à 1 près de 25 % de la séparation off-line testée
  (sinon le récupérateur fabriquerait un dédoublement fictif).
```

## 5. Contrôles négatifs préenregistrés

```text
CONTROL_ONLINE_SINGLE        un pôle de module unité
CONTROL_OFFLINE_PAIR         deux pôles de même argument, modules réciproques
CONTROL_TWO_DISTINCT_HEIGHTS deux pôles de module unité, arguments différents
CONTROL_NEAR_COLLISION       deux hauteurs très proches mais différentes
```

Le récupérateur doit séparer « même hauteur / positions transverses différentes »
de « hauteurs différentes / même position transverse ». Sinon il ne mesure pas
l'objet cardinal recherché et le verdict est B.

## 6. Pureté prime-only

Interdits sur le signal réel : `mpmath.zeta`, `mpmath.zetazero`, tout manifeste de
zéros, toute table de hauteurs, toute constante `gamma`. Entrée réelle autorisée :
`prime_gap_census_N1000000.json` et les fonctions universelles déjà utilisées par
le Tour 10T.

## 7. Progression et scellement

```text
R5 obligatoire ; R10 si R5 stable ; R25 si R10 stable ; jamais R100.
```

Les pôles complexes bruts sont écrits et hachés AVANT toute validation. Un script
séparé compare ensuite aux hauteurs certifiées et ne modifie aucun résultat.

## 8. Ce que ce tour ne peut pas conclure

Le verdict A ne prouverait pas RH. « tous les modules valent 1 » et « un seul pôle
par argument » sont, par E1/E3 du Tour 10W-R2, des ÉNONCÉS DE SORTIE, pas des
verrous. Aucune de ces formulations ne sera proposée comme nouveau verrou.

---

# AMENDEMENT 1 — 2026-08-07, après la première calibration synthétique

## A1.1 Défaut constaté

La première exécution de la calibration a donné :

```text
SYNTHETIC_ONLINE_SINGLE_PASS  = True
SYNTHETIC_OFFLINE_PAIR_PASS   = True
SYNTHETIC_TWO_HEIGHTS_PASS    = True
SYNTHETIC_NEAR_COLLISION_PASS = False   (aux trois rungs)
```

Diagnostic : le défaut est dans le PRÉENREGISTREMENT, pas dans le récupérateur.

`ANGLE_TOL_RAD` avait été fixé à `1e-3` rad, tandis que la séparation testée par
`CONTROL_NEAR_COLLISION` (`sep = 0.05` en `γ`) vaut

```text
R5  : 0.05 × 0.0142 = 7.1e-4 rad
R10 : 0.05 × 0.0098 = 4.9e-4 rad
R25 : 0.05 × 0.0056 = 2.8e-4 rad
```

toutes INFÉRIEURES à la tolérance. Le contrôle demandait donc au groupement de
séparer deux angles plus proches que sa propre tolérance : il ne pouvait pas
réussir, quelle que soit la qualité de la récupération. Le §4 était
auto-contradictoire.

Ceci relève du verdict **C. IMPLEMENTATION_OR_DERIVATION_FAILURE** appliqué à la
CALIBRATION : la dérivation du §2 n'est pas en cause, le récupérateur non plus.

Mesure de contrôle effectuée avant correction, à `sigma=0.075, du=0.0142` :

```text
tol=1e-3 : near-collision → 1 groupe de multiplicité 2   (hauteur fusionnée 14.155)
tol=1e-5 : near-collision → 2 groupes de multiplicité 1  (14.13 et 14.18)
tol=1e-6 : idem
tol=1e-8 : idem
et dans TOUS les cas : offline pair → multiplicité 2 ; online single → multiplicité 1.
```

Le récupérateur sépare donc correctement les deux objets ; seule la tolérance
était mal posée.

## A1.2 Correction, avec sa règle

La tolérance n'est plus un nombre choisi à la main. La dérivation du §2.4 établit
que les deux pôles d'une paire hors ligne partagent l'argument EXACTEMENT. « Même
argument » doit donc se mesurer à l'échelle de la précision d'estimation des
pôles, et non à une échelle physique.

```text
ANGLE_TOL_RAD = 1e-6
```

et une assertion de cohérence est ajoutée au script, exécutée avant tout calcul :

```text
ANGLE_TOL_RAD < 0.25 × (plus petite séparation de hauteur testée) × du
```

de sorte qu'un préenregistrement auto-contradictoire soit désormais impossible.

`CONTROL_NEAR_COLLISION` est en outre exécuté à plusieurs séparations
(`0.05`, `0.02`, `0.005`) afin de mesurer la limite de résolution au lieu de la
supposer.

## A1.3 Ce qui n'est PAS modifié

Aucun autre seuil n'est touché : `MODULUS_REL_TOL = 0.25`,
`RECIPROCITY_TOL = 1e-3`, `HEIGHT_TOL = 1e-3` restent ceux du §4, et les trois
contrôles déjà PASS ne sont pas rejoués sous des critères plus faibles. La
correction ne peut que rendre `CONTROL_NEAR_COLLISION` PLUS exigeant, puisqu'elle
resserre le groupement de trois ordres de grandeur.
