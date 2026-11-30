# Tour 10DH — certification finale de l'OBJET de provenance

```text
PROMPT_2_STAGE            = OBJECT_IDENTIFICATION
OBJECT_IDENTIFIED         = true
RIEMANN_HYPOTHESIS_PROVED = false
```

Aucun fichier Lean modifié. Aucun nouveau nom Lean créé. Aucune nouvelle route ouverte.

Scripts : `object_identification_tests.py`, `e6b_edge_scaling.py`, `e6c_height_scaling.py`.
Sorties : `*.out.json`.

---

## 0. Corrections adoptées avant tout

### Correction A — portée de `twistedTowerCharacter_radialDeform`

`Round26DN.twistedTowerCharacter_radialDeform` établit que le cocycle entier se transforme
par `(p_N/p_M)^(-d)` sous un déplacement purement radial, à hauteur strictement conservée
(`radialDeform_im`). Ce qui est réfuté est donc :

```text
REFUTÉ   :  Q + grammaire SEULS  ->  contrainte sur d
NON RÉFUTÉ:  loi analytique de vrai zéro -> contrainte sur rho -> transport vers Q
```

Les identités **algébriques internes** de `Q` sont zeta-free ; elles ne peuvent seules
contraindre `d`. Une propriété analytique du vrai zéro peut contraindre `rho`, et cette
contrainte se transporte ensuite vers `Q`. C'est exactement ce que fait la chaîne compilée
`budget_delivers_the_single_lock` (Round26DY).

### Correction B — la source de Chebyshev

`ChebyshevErrorExponent (1/2)` reste classée FALSE (Tour 10DE, théorème de Littlewood :
`psi(x)-x = Omega±(sqrt(x) log log log x)`). Elle n'est réintroduite nulle part dans ce
tour. La seule forme admissible reste `ChebyshevExponentFamily : ∀ θ > 1/2, ...`
(`Round26DZ`). Corollaire de discipline : `chebyshevHalf_forces_critical_line` et
`chebyshev_delivers_the_single_lock` sont VRAIS mais VIDES — ne pas s'en servir.

### Correction C — statut du pont

`ChebyshevExponentGivesLogDerivBound θ` n'est pas la question finale. C'est un pont
technique Mellin/Chebyshev. Même prouvé pour tout `θ > 1/2`, il resterait à fournir la
source arithmétique de `ChebyshevExponentFamily`.

---

## 1. E1 — seuil local : zerohood, pas rayon

`|(w-rho)(-zeta'/zeta)(w)|`, moyenné sur 8 angles, rayons décroissants.

### Vrais zéros (5 zéros, multiplicité 1 attendue)

| gamma | r=1e-2 | r=1e-3 | r=1e-4 | r=1e-5 |
|---|---|---|---|---|
| 14.1347 | 0.99595 – 1.00406 | 0.99959 – 1.00041 | 0.99996 – 1.00004 | 1.00000 – 1.00000 |
| 21.0220 | 0.99398 – 1.00605 | 0.99940 – 1.00060 | 0.99994 – 1.00006 | 0.99999 – 1.00001 |
| 25.0109 | 0.99311 – 1.00692 | 0.99931 – 1.00069 | 0.99993 – 1.00007 | 0.99999 – 1.00001 |
| 32.9351 | 0.99175 – 1.00832 | 0.99917 – 1.00083 | 0.99992 – 1.00008 | 0.99999 – 1.00001 |
| 49.7738 | 0.98971 – 1.01041 | 0.99897 – 1.00104 | 0.99990 – 1.00010 | 0.99999 – 1.00001 |

Convergence vers `1` = la multiplicité. L'écart min/max sur l'angle décroît comme `r` :
la quantité est **asymptotiquement indépendante de la phase**.

### Contrôle négatif — points NON zéros, 12 configurations

`Re ∈ {0.4, 0.5, 0.6, 0.8}` × `t ∈ {20.0, 27.0, 35.5}` :

| Re | t | r=1e-2 | r=1e-3 | r=1e-4 | r=1e-5 |
|---|---|---|---|---|---|
| 0.4 | 20.0 | 1.14e-2 | 1.13e-3 | 1.13e-4 | 1.13e-5 |
| 0.5 | 20.0 | 1.08e-2 | 1.08e-3 | 1.08e-4 | 1.07e-5 |
| 0.6 | 20.0 | 1.03e-2 | 1.02e-3 | 1.02e-4 | 1.02e-5 |
| 0.8 | 20.0 | 8.90e-3 | 8.81e-4 | 8.80e-5 | 8.80e-6 |
| 0.4 | 27.0 | 8.33e-3 | 8.30e-4 | 8.29e-5 | 8.30e-6 |
| 0.8 | 35.5 | 7.16e-3 | 7.11e-4 | 7.11e-5 | 7.10e-6 |

Décroissance **linéaire en r vers 0**, et la valeur ne varie que de ~20 % entre `Re = 0.4`
et `Re = 0.8`. La discrimination ne vient donc **pas** de la position radiale : elle vient
de la ZEROHOOD. Sur la ligne même (`Re = 0.5`, `t = 20.0`, hors zéro) la valeur tend vers
`0` comme partout ailleurs.

```text
E1_VERDICT = CONFIRMED
```

---

## 2. E2 — contrôle radialDeform : Q est un READOUT, R est le CARRIER

Hauteur fixe `gamma = 14.134725...`, bloc `[2,4)` (`p_2 = 5`, `p_4 = 11`),
`||Q_4/Q_2|| = (11/5)^(-d)`. Résidu échelonné sondé à `r = 1e-4`.

| d signé | Re | vrai zéro | \|zeta\| | ‖Q_4/Q_2‖ | résidu échelonné |
|---|---|---|---|---|---|
| 0.00 | 0.50 | **oui** | 0.0000 | 1.000000 | **1.000e+00** |
| −0.02 | 0.48 | non | 0.0160 | 1.015894 | 5.041e-03 |
| +0.02 | 0.52 | non | 0.0157 | 0.984355 | 4.960e-03 |
| −0.05 | 0.45 | non | 0.0405 | 1.040210 | 2.041e-03 |
| +0.05 | 0.55 | non | 0.0389 | 0.961344 | 1.960e-03 |
| −0.10 | 0.40 | non | 0.0826 | 1.082037 | 1.041e-03 |
| +0.10 | 0.60 | non | 0.0762 | 0.924182 | 9.601e-04 |
| −0.20 | 0.30 | non | 0.1722 | 1.170805 | 5.418e-04 |
| +0.20 | 0.70 | non | 0.1465 | 0.854113 | 4.607e-04 |
| −0.30 | 0.20 | non | 0.2694 | 1.266855 | 3.758e-04 |
| +0.30 | 0.80 | non | 0.2113 | 0.789357 | 2.947e-04 |

Deux comportements **opposés**, mesurés simultanément sur les mêmes points :

```text
Q-ratio   : CONTINU et MONOTONE en d, traverse d=0 sans rien signaler.
            Il lit d, et SEULEMENT d — conformément à twistedTowerCharacter_radialDeform.

R (résidu): DISCONTINU en zerohood — facteur 200 entre d=0 et d=±0.02 —
            et sa LIMITE est un entier au vrai zéro, 0 partout ailleurs.
```

Nuance mesurée, à ne pas dissimuler : à rayon FIXE `r`, `R ≈ r / dist(w, zéro le plus
proche)` — d'où `1e-4/0.02 = 5e-3`, exactement observé. `R` n'est donc pas radialement
aveugle, mais il lit la DISTANCE au zéro, pas le CÔTÉ : `d = −0.02` donne 5.041e-3 et
`d = +0.02` donne 4.960e-3, quasi identiques. La rigidité entière est dans la LIMITE.
C'est précisément pourquoi la clôture compilée `riemannHypothesis_of_budget` réclame
séparément `NontrivialZeroInStrip` et l'équation fonctionnelle (amplification A1) : le
côté est fourni par la réflexion, pas par l'objet.

```text
E2_VERDICT = CONFIRMED  (Q = READOUT ; R = CARRIER)
```

---

## 3. E3 — multiplicité synthétique : le seuil 1 n'est pas un ajustement à zeta

`f_m(s) = (s - rho)^m · g(s)` avec `g(s) = exp(s/10) + 2`, `g(rho) ≠ 0`, `rho = 0.5 + 14i`.

| m | r=1e-2 (moyenne, écart max à −m) | r=1e-3 | r=1e-4 | r=1e-5 |
|---|---|---|---|---|
| 1 | −1.0, 4.36e-4 | −1.0, 4.36e-5 | −1.0, 4.36e-6 | −1.0, 4.4e-7 |
| 2 | −2.0, 4.36e-4 | −2.0, 4.36e-5 | −2.0, 4.36e-6 | −2.0, 4.4e-7 |
| 3 | −3.0, 4.36e-4 | −3.0, 4.36e-5 | −3.0, 4.36e-6 | −3.0, 4.4e-7 |
| 4 | −4.0, 4.36e-4 | −4.0, 4.36e-5 | −4.0, 4.36e-6 | −4.0, 4.4e-7 |

L'écart à `−m` décroît linéairement en `r`, et il est **identique pour tout m** — c'est le
terme `(w-rho)·g'/g`, indépendant de l'ordre. Le seuil `1` est le plancher de
l'intégralité de l'ordre d'annulation, il ne doit rien à `zeta`.

```text
E3_VERDICT = CONFIRMED
```

---

## 4. E4 — support prime-power, sur `Re(s) > 1`

`sum_{n <= 2e6} Lambda(n) n^(-s)` contre `-zeta'/zeta(s)`, décomposé en premiers simples
et puissances `p^m, m >= 2`.

| s | erreur relative | part des puissances `m>=2` dans le module |
|---|---|---|
| 1.5 | 9.40e-04 | 13.93 % |
| 2.0 | 8.77e-07 | 13.49 % |
| 3.0 | 2.44e-12 | 8.53 % |
| 1.5 + 14.1347i | 7.58e-05 | 13.98 % |
| 2.0 + 30.0i | 5.70e-08 | **16.46 %** |

Le canal est le canal **Von Mangoldt / prime-power**, pas l'axe des premiers simples : les
puissances `m >= 2` portent 8,5 % à 16,5 % du module, ce qui n'est pas un résidu
négligeable. C'est la lecture quantitative de `Round26CZ/DG` (support exact `p^m`) : le
support naturel de l'objet est bien `p^m` et non `p`.

```text
E4_VERDICT = CONFIRMED  (support = prime powers, conforme a CZ/DG)
```

---

## 5. E5 — Mellin de `psi - x` : même canal, autre représentation

`M_E(s) = ∫_1^X (psi(x)-x) x^(-s-1) dx`, intégrale **exacte par morceaux** (psi est en
escalier), contre la prédiction `M_E(s) = (-zeta'/zeta(s))/s - 1/(s-1)`.

| s | prédiction | X=1e3 | X=1e4 | X=1e5 | X=1e6 | X=2e6 |
|---|---|---|---|---|---|---|
| 1.5 | −0.9965097628 | 2.91e-05 | 1.09e-06 | 9.37e-08 | 1.07e-08 | **4.71e-09** |
| 2.0 | −0.7150195035 | 6.16e-07 | 7.36e-09 | 2.56e-10 | 1.06e-11 | **3.50e-12** |
| 3.0 | −0.4450591059 | 3.16e-10 | 3.40e-13 | 2.04e-15 | 1.04e-17 | **2.11e-18** |

L'écart décroît monotonement vers `0` à toutes les abscisses testées. `chebyshevError`
est donc une **représentation** du même canal, obtenue par changement de variable de
Mellin — pas un objet séparé. Aucune extrapolation vers `Re(s) > 1/2` n'est tirée d'ici.

```text
E5_VERDICT = CONFIRMED  (representation, pas nouvel objet)
```

---

## 6. E6 — Perron, rectangle fini : isolation PARFAITE, mais bords non maîtrisés

Intégrande `zetaPerronIntegrand x s = (-zeta'/zeta)(s) · x^s / (s(s+1))`, exactement celle
du dépôt (`ZetaPerronFiniteRectangle.lean`). Contour orienté, `x = 100`.

| rectangle | contour/2iπ | résidu attendu | écart | bas | droit | haut | gauche |
|---|---|---|---|---|---|---|---|
| vrai zéro `rho_1`, σ∈[0.2,0.8] | (−0.036748, 0.033524) | (−0.036748, 0.033524) | **1.49e-26** | 0.0109 | 0.0642 | 0.0114 | 0.0003 |
| contrôle sans zéro, σ∈[0.2,0.8] | (−0.0000, −0.0000) | (0, 0) | **4.02e-29** | 0.0020 | 0.0043 | 0.0024 | 0.0003 |
| vrai zéro `rho_1`, σ∈[0.2,2.0] | (−0.036748, 0.033524) | (−0.036748, 0.033524) | **1.95e-26** | 0.7551 | 1.5200 | 0.7202 | 0.0003 |

Résidu attendu = `-m(rho)·x^rho/(rho(rho+1))` avec `m = 1` — c'est exactement
`ZetaPerronFiniteResidues.zetaPerron_residue_at_zeta_zero`, déjà compilé.

**Acquis positif.** La décomposition isole le MÊME entier `m(rho)`, à la précision
machine, et le rectangle de contrôle donne exactement `0` alors que ses quatre bords sont
individuellement non nuls (~4e-3) : le résidu est un **défaut de compensation** des bords,
pas la petitesse d'un bord.

**Provenance des bords, séparément :**

```text
bord DROIT (σ_R > 1)  : c'est litteralement la serie de Dirichlet prime-power,
                        absolument convergente  ->  PROVENANCE PRIME-SIDE : OUI
bord GAUCHE           : equation fonctionnelle ; actif compile
                        ZetaLeftVerticalPerronVanishingP4_4e
                        (left_vertical_negLogDeriv_uniform_sqrt_bound,
                         left_vertical_negLogDeriv_rpow_bound)  ->  OUI
bords HORIZONTAUX     : aucune provenance prime-side separee  ->  NON
```

### E6b — loi d'échelle en `x`, rectangle FIXE `σ∈[0.2,2.0]`, `T∈[13.6,14.6]`

| x | \|résidu\| | \|bas\| | \|droit\| | \|haut\| | \|gauche\| | résidu/horizontaux |
|---|---|---|---|---|---|---|
| 1e1 | 0.01573 | 0.0192 | 0.0250 | 0.0183 | 1.69e-3 | 0.4198 |
| 1e2 | 0.04974 | 0.7551 | 1.5200 | 0.7202 | 3.14e-4 | 0.0337 |
| 1e3 | 0.15730 | 45.50 | 25.98 | 43.30 | 1.37e-3 | 1.77e-3 |
| 1e4 | 0.49742 | 3251.2 | 4857.0 | 3090.1 | 1.64e-3 | 7.84e-5 |
| 1e5 | 1.57298 | 253005 | 442076 | 240290 | 5.07e-4 | 3.19e-6 |

Exposants empiriques en `x` :

```text
residu      0.5000     <- exactement x^(Re rho)
bas         1.7801
droit       1.8119     -> tous deux -> sigma_R = 2 (a un log pres)
haut        1.7796
gauche     -0.1308     <- le bord gauche NE CROIT PAS
```

Le résidu croît comme `x^(1/2)`, les bords **horizontaux** comme `x^(sigma_R)`. À
rectangle fixe, ils écrasent le résidu d'un facteur `x^(sigma_R - 1/2)`. Aucune inégalité
en `x` seul ne peut inverser cela.

### E6c — le prix de la suppression des bords horizontaux

Bord horizontal à `x = 1000`, `σ∈[0.2,1.5]`, hauteur `T` croissante :

| T | \|bord horizontal\| | `x^(1/2)` | zéros sous T (Riemann–von Mangoldt) |
|---|---|---|---|
| 20.37 | 1.0682 | 31.62 | 0.6 |
| 50.37 | 0.1684 | 31.62 | 8.7 |
| 100.37 | 0.0278 | 31.62 | 28.3 |
| 200.37 | 0.0143 | 31.62 | 78.5 |
| 400.37 | 0.00094 | 31.62 | **201.0** |

Exposant empirique en `T` : `−2.36` (borne classique `x^σ_R/(T log x)` ; la valeur exacte
oscille avec la proximité des zéros à la hauteur choisie).

**L'arbitrage exact, chiffré.** Pour rendre le résidu dominant il faut
`x^(sigma_R)/(T log x) << x^(1/2 + d)`, donc `T >> x^(sigma_R - 1/2 - d)/log x`. Or le
rectangle contient alors `≍ (T/2π) log T` zéros. Le terme de résidu n'est plus
`-m(rho)·x^rho/(rho(rho+1))` pour UN zéro, mais une somme sur `≍ x^(1/2-d)` zéros.

**L'isolation à un seul zéro et la domination du résidu sont incompatibles.** C'est la
fracture d'abscisse du Tour 10CX sous forme quantitative : « une équation, jamais deux ».

```text
E6_PERRON_VERDICT = NON_INFORMATIVE_FOR_THIS_OBJECT
   isolation exacte du meme entier m       : OUI  (1e-26)
   bords a provenance prime-side separee   : 2 sur 4 (droit, gauche)
   bords horizontaux                       : aucune provenance separee, et DOMINANTS
   inegalite requise                       : conjointe en (x,T), et elle detruit
                                             l'isolation a un seul zero
```

Aucune autre route n'est ouverte en substitution.

---

## 7. Grille de certification de l'objet

```text
TRUE_ZERO_DEPENDENT             OUI   zetaZeroMultiplicity_pos consomme zeta(rho)=0 ;
                                      E1 : 1.0000 au zero, -> 0 partout ailleurs
PRIME_POWER_SUPPORTED           OUI   E4 : erreur relative 1e-3..1e-12 ;
                                      puissances m>=2 = 8,5-16,5 % du module (CZ/DG)
SAME_OBJECT_PRIME_AND_ZERO_SIDE OUI   une seule fonction -zeta'/zeta ;
                                      E4 face prime, E1 face zero, E5 pont Mellin,
                                      E6 identite de Perron a 1e-26
INTEGER_RIGIDITY                OUI   E3 : m = 1,2,3,4 exacts, ecart -> 0 lineairement
THRESHOLD_1_EXACT               OUI   E1 : 1.00000 +/- 1e-5 sur 5 zeros ;
                                      E3 : le 1 vient de l'integralite, pas de zeta
PHASE_SAFE                      OUI   E1 : ecart min/max sur l'angle -> 0 comme r ;
                                      LogDerivResidueBelowOne ne mentionne aucune hauteur
RADIAL_LOCATION_SENSITIVE       OUI, avec la nuance E2 : la LIMITE est un interrupteur
                                      entier 0/1 sur la zerohood ; a rayon fixe l'objet
                                      lit la DISTANCE au zero mais PAS le COTE.
                                      Le cote est fourni par la reflexion (A1), qui est
                                      deja une hypothese explicite et separee de
                                      riemannHypothesis_of_budget.
NON_CIRCULAR_DEFINITION         OUI   la DEFINITION ne mentionne ni 1/2, ni Re, ni
                                      l'ensemble des zeros. La PROPRIETE globale est
                                      RH-equivalente — garde-fou de circularite, pas
                                      certificat de deces (cf. §17 RH_Hypotheses).
TRANSPORTS_TO_TDD_CLOSURE       OUI   chaine entierement compilee :
                                      residueBelowOne_forces_ne_zero
                                      -> residueBelowOne_forces_re_le
                                      -> riemannHypothesis_of_budget[Family]
                                      -> RiemannHypothesis
                                      et budget_delivers_the_single_lock
                                      -> ||Q_4/Q_2|| <= 1
```

Contre-modèle compilé existant : `residueThreshold_strictly_weaker` — il réfute l'objet
PLUS FORT (`LogDerivBoundedNear`), et confirme donc que le candidat retenu est bien le
plus faible connu. Aucune expérience de ce tour n'a produit de contre-modèle à l'objet
lui-même, ni de contradiction factuelle avec les questions déjà closes A–I.

---

## 8. OBJECT_IDENTIFICATION

```text
CARRIER =
  SCALED_PRIME_CHANNEL_RESIDUE
  R_rho(w) = (w - rho) * (-logDeriv riemannZeta w)
  objet TDD deja existant : LogDerivResidueBelowOne rho        (Round26DW)

PRIME_SIDE_REPRESENTATION =
  -zeta'/zeta(s) = LSeries Lambda s = sum_n Lambda(n) n^(-s)   (Re s > 1)
  ZetaLogDerivVonMangoldt ; mesure E4

ZERO_SIDE_REPRESENTATION =
  R_rho(w) -> -m(rho),  m(rho) in N, m(rho) >= 1
  tendsto_mul_neg_logDeriv_riemannZeta_zero · zetaZeroMultiplicity_pos ; mesure E1

NATURAL_SUPPORT =
  puissances de premiers p^m avec poids Lambda ; les etages m >= 2 portent
  8,5-16,5 % du module (E4). Conforme a Round26CZ/DG.

RIGIDITY =
  integralite de l'ordre d'annulation : la limite est un ENTIER >= 1,
  independamment de zeta (E3, m = 1..4)

EXACT_THRESHOLD =
  1

TRUE_ZERO_DEPENDENCE =
  ESSENTIELLE. La limite vaut m >= 1 si et seulement si zeta(rho) = 0 ;
  elle vaut 0 en tout non-zero, a toute abscisse Re in {0.4,...,0.8} (E1).
  Discrimination par ZEROHOOD, pas par rayon.

PHASE_ROLE =
  AUCUN. Objet scalaire reel (une norme de limite), asymptotiquement
  independant de l'angle d'approche (E1) ; gamma n'apparait pas dans la
  definition. Le no-go de phase du Tour 10DF ne s'y applique pas.

RADIAL_ROLE =
  La limite est un interrupteur entier sur la zerohood, PAS une lecture de d.
  A rayon fixe, R lit la distance au zero le plus proche, et non le cote (E2).
  Le cote est fourni separement par la reflexion (A1 / equation fonctionnelle),
  hypothese explicite de riemannHypothesis_of_budget.

RELATION_TO_Q =
  Q est un READOUT, pas un carrier. Sous radialDeform, ||Q_4/Q_2|| = (11/5)^(-d)
  varie continument et monotonement a travers d = 0 sans signaler la zerohood
  (E2) — c'est twistedTowerCharacter_radialDeform, mesure. Le transport
  R -> Q est compile : budget_delivers_the_single_lock, budget_delivers_partial_isometry.

RELATION_TO_CHEBYSHEV_ERROR =
  chebyshevError est une SOURCE / REPRESENTATION du meme canal, via
  -zeta'/zeta(s) = s/(s-1) + s * M_E(s), verifiee a 4.7e-09 .. 2.1e-18 (E5).
  Ce n'est pas un objet distinct, et ce n'est pas l'objet final.

RELATION_TO_TDD_CLOSURE =
  LogDerivResidueBelowOne -> LogDerivResidueBelowOneRightOf theta
  -> PrimeChannelRegularityBudget[Family] -> RiemannHypothesis,
  entierement compile, 0 sorry, 0 admit, sans nouvel axiome.
```

```text
E1_VERDICT = CONFIRMED   seuil = multiplicite au vrai zero ; -> 0 en tout non-zero
E2_VERDICT = CONFIRMED   Q continu en d ; R discontinu en zerohood (facteur 200)
E3_VERDICT = CONFIRMED   -> -m exactement pour m = 1,2,3,4
E4_VERDICT = CONFIRMED   canal Von Mangoldt / prime-power, etages m>=2 non negligeables
E5_VERDICT = CONFIRMED   chebyshevError = representation Mellin du meme canal
E6_PERRON_VERDICT = NON_INFORMATIVE_FOR_THIS_OBJECT
                         isolation exacte OUI, mais bords horizontaux dominants et
                         sans provenance prime-side ; l'inegalite requise est conjointe
                         en (x,T) et detruit l'isolation a un seul zero
```

```text
OBJECT_IDENTIFIED                                    = true
OBJECT_COUNTERMODEL_FOUND                            = false
PRIME_CHANNEL_REGULARITY_BUDGET_IS_PROPERTY_NOT_OBJECT = true
CHEBYSHEV_ERROR_IS_SOURCE_NOT_FINAL_OBJECT           = true
Q_IS_READOUT_NOT_PROVENANCE_CARRIER                  = true
```

```text
BEST_PROVENANCE_MECHANISM = UNKNOWN
```

`P2_PERRON_FINITE_RECTANGLE` est écarté par E6/E6b/E6c pour CET objet. Aucune piste de
substitution n'est ouverte : la recherche d'un nouvel OBJET est arrêtée, la recherche d'un
MÉCANISME reste ouverte et vide.

```text
OBJECT_IDENTIFICATION_CLOSED = true
READY_TO_ATTACK_OBJECT_PROPERTY = true
RIEMANN_HYPOTHESIS_PROVED = false
```
