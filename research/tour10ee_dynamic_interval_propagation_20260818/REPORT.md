# Tour 10EE — dynamique d'intervalle, battement de deux hauteurs et propagation du défaut

Date : 2026-08-18  
Base : `main@31d36516fd279a84d53302cca879263f35e7ee6e` (Tour 10ED)  
Nature : dérivations exactes + expériences Python reproductibles. Aucun théorème RH revendiqué.

## 0. Question

10ED a identifié l'objet primaire :

```text
GRAMMAIRE INTERNE PREMIERE
-> OBJET A DEUX BORDS
-> DECOMPOSITION ZERO
```

avant `tsum`.

10EE ajoute la dynamique demandée : comment la tour passe d'un intervalle au suivant, quelle
est sa vitesse, quel est son pas, et quelle contrainte supplémentaire apparaît lorsqu'on
compare deux hauteurs successives.

Les trois niveaux sont séparés :

1. cinématique d'un zéro isolé ;
2. cinématique RELATIVE de deux hauteurs successives ;
3. grammaire/poids premiers dans deux intervalles successifs produits par cette dilation.

## 1. E10EE-1 — vitesse et pas exacts de la tour

Round26CW définit

```text
towerMode_m(u) = A exp((beta-1/2)u/m) cos(gamma u/m + phi).
```

Donc, exactement :

```text
angular velocity in u        omega_m = gamma/m
radial log-velocity          v_rad   = (beta-1/2)/m
half-turn global log-step    Delta u  = pi*m/gamma
full-turn global log-step             = 2*pi*m/gamma
```

Dans la coordonnée locale du floor `y=exp(u/m)` :

```text
half-turn scale y'/y = exp(pi/gamma)
full-turn scale y'/y = exp(2*pi/gamma)
```

Les facteurs locaux sont indépendants de `m`; c'est la même annulation de `m` que dans
`contact_slope_ratio_eq_contactRatio`.

Sur les 100 premières hauteurs :

```text
single half-turn local scale:
  min    1.01337093106
  median 1.02197275721
  max    1.24889681235

single full-turn local scale:
  min    1.02692064391
  median 1.04442836576
  max    1.55974324789
```

Interprétation : la tour tourne effectivement dans la phase ; hors ligne critique son carrier
complexe est une spirale logarithmique, avec rapport radial/angular `(beta-1/2)/gamma`,
également indépendant du floor.

## 2. E10EE-2 — la prochaine constellation donne une seconde vitesse

Pour deux hauteurs successives `gamma_j < gamma_(j+1)` :

```text
DeltaGamma_j = gamma_(j+1)-gamma_j
relative angular velocity = DeltaGamma_j / m
```

Donc :

```text
relative half-beat global log-step = pi*m/DeltaGamma_j
relative full-beat global log-step = 2*pi*m/DeltaGamma_j.
```

Dans la coordonnée locale du floor `y=exp(u/m)` :

```text
B_half(j) = exp(pi/DeltaGamma_j)
B_full(j) = exp(2*pi/DeltaGamma_j)
```

**Ces rapports sont encore indépendants de `m`.**

Sur les 99 gaps des 100 premières hauteurs :

```text
DeltaGamma:
  min    0.715786715379
  median 2.06202032036
  max    6.88731449704

half-beat local scale B_half:
  min    1.57797422808
  median 4.5884889876
  max    80.5603545713

full-beat local scale B_full:
  min    2.49000266448
  median 21.0542311893
  max    6489.97072865
```

Ceci donne une définition canonique du « prochain intervalle » associé au passage de la
constellation `j` à `j+1` :

```text
I_k(j) = (B_full(j)^k * y, B_full(j)^(k+1) * y].
```

Au floor `m`, le déplacement global est par `B_full(j)^m`, mais après projection dans la
coordonnée locale `y=x^(1/m)` le ratio est toujours `B_full(j)`.

## 3. Recoupement exact avec E035 / Tour 10BH

E035 avait isolé :

```text
Phi(j,n)   = gamma_j log p_n
Omega(j,n) = DeltaGamma_j * DeltaLogPrime_n
```

et l'identité de différence mixte exacte.

10EE donne l'interprétation dynamique manquante :

```text
Omega = pi    = relative half-turn
Omega = 2*pi  = relative full-turn / phase resynchronisation.
```

Ainsi `DeltaGamma * Delta log p` n'est pas seulement un petit noyau local : son intégration
sur une fenêtre jusqu'à `2*pi` définit exactement un cycle relatif complet.

## 4. E10EE-3 — contrôle : la grammaire brute ne se copie pas au prochain intervalle

Test : pour les échelles individuelles et de battement, transporter un premier `p` vers le
premier le plus proche de `B*p`, puis tester l'état attendu (`same` au tour complet, `flip`
au demi-tour). Contrôle : petites perturbations multiplicatives de `B`.

Résultats :

```text
single half expected flip : exact median 0.498750
                            control      0.502812
single full expected same : exact median 0.496250
                            control      0.501094
beat half expected flip   : exact median 0.498750
                            control      0.500625
beat full expected same   : exact median 0.500000
                            control      0.499375
```

Verdict : aucune loi point-à-point `same/flip` n'est soutenue.

Comparaison des profils normalisés des quatre transitions entre deux intervalles multiplicatifs
successifs :

```text
half beat median L1 exact   0.020025307
          perturbed         0.020054824

full beat median L1 exact   0.034280085
          perturbed         0.034355091
```

Le full beat donne une amélioration minuscule (~0.2 %) et de même signe dans les deux moitiés
du jeu de gaps, mais elle est trop petite pour être promue.

```text
RAW_NEXT_WORD_RECURRENCE = NOT_SUPPORTED
FULL_BEAT_PROFILE_HINT   = WEAK_NUMERIC_HINT_ONLY
```

Conséquence : la contrainte recherchée doit porter sur le **carrier pondéré/source-sensitive**,
pas sur la répétition littérale du mot grammatical.

## 5. E10EE-4 — le vrai objet dynamique premier à deux bords existe déjà

Round26CZ rappelle l'identité exacte de Chebyshev :

```text
psi(x) = sum_m theta(x^(1/m)).
```

Donc, pour toute dilation `R>1` :

```text
psi(Rx)-psi(x)
 = sum_m [theta((Rx)^(1/m)) - theta(x^(1/m))].
```

Chaque terme est exactement la masse logarithmique des premiers qui entrent entre les deux
bords du floor `m`.

Contrôle numérique sur 500 intervalles avec des `R` issus des battements :

```text
median absolute floating residual = 3.274e-11
max absolute floating residual    = 1.052e-07
```

L'identité elle-même est déjà exacte dans le dépôt ; le test n'est qu'un contrôle du harness.

**Objet dynamique recommandé :**

```text
DeltaPsi_m(x,R)
 = theta((Rx)^(1/m)) - theta(x^(1/m))
```

enrichi, avant sommation, par :

```text
ordered primes in the floor interval
sigma / tau word
gap lifts
split/inert floor-support selector
member-sensitive zero rows.
```

Pour le battement de `gamma_j,gamma_(j+1)`, choisir le déplacement global
`R_global=B_full(j)^m`; alors chaque floor voit **le même ratio local** `B_full(j)`.

## 6. E10EE-5 — rectangle dynamique à quatre membres

Écrire :

```text
rho_j     = 1/2 + d_j     + i gamma_j
rho_j*    = 1/2 - d_j     + i gamma_j
rho_(j+1) = 1/2 + d_(j+1) + i gamma_(j+1)
rho_(j+1)*= 1/2 - d_(j+1) + i gamma_(j+1).
```

Pour le carrier normalisé `q(u,rho)=exp(-(d+i gamma)u)`, prendre

```text
L_j = 2*pi/DeltaGamma_j.
```

Alors :

```text
exp(-i gamma_(j+1) L_j) = exp(-i gamma_j L_j)
```

car leur quotient vaut `exp(-i 2*pi)=1`.

Le déplacement par un cycle complet agit donc avec **une phase commune** sur les deux hauteurs.
La seule différence résiduelle est radiale.

En comparant verticalement les deux fibres réfléchies :

```text
V_plus  = exp(-(d_(j+1)-d_j) L_j)
V_minus = exp( +(d_(j+1)-d_j) L_j)
```

et donc :

```text
V_plus = V_minus  <=>  d_(j+1)=d_j.
```

C'est la nouvelle rigidité dynamique candidate.

### Contrôle anti-circularité

Profil synthétique :

```text
d_j = 0.1 pour toutes les hauteurs.
```

Résultat :

```text
dynamic adjacent-height defect = 0 exactement
static terminal offdiag gap on 11/5 = 0.157854908317
```

Donc la loi dynamique **ne force pas RH** : elle force seulement la constance de `d` entre
hauteurs voisines. C'est un maillon intermédiaire admissible.

Contrôles synthétiques :

```text
linear d : median dynamic log-defect
  0.0123115214002

alternating +/-0.1 : median dynamic log-defect
  1.21884061862
```

## 7. Nouvelle architecture de fermeture

Le couple de contraintes devient :

```text
A. DYNAMIQUE / PROPAGATION
   beat-interval covariance
   -> d_(j+1)=d_j
   -> defect constant along an oriented height branch.

B. SYMETRIE / ANCRAGE
   prime interval reversal + zero reflection
   -> branch +d identified with branch -d at an independently justified anchor.

A + B
   -> constant c = -c
   -> c=0.
```

Ceci est conceptuellement plus faible et plus causal que de demander directement
`orientedFidelitySurface` à chaque zéro.

Le point critique est maintenant A : dériver la covariance dynamique sur le **même carrier
membre-sensitive Chebyshev/tower**, avant `tsum`.

## 8. Prochain objet Lean non terminal

Ne pas créer de nouveau `Prop -> RH`.

Définitions/lemmes algébriques à compiler d'abord :

```text
beatLogStep gamma gamma' = 2*pi/(gamma'-gamma)
beatScale gamma gamma'   = exp(beatLogStep gamma gamma')

relativeBeatPhase
beat_phase_resynchronizes
floor_local_beatScale_independent_of_m

dynamicVerticalTransport R rho sigma
dynamic_reflected_vertical_reciprocal
dynamic_vertical_fidelity_iff_equal_defect

constant_offline_profile_satisfies_dynamic_fidelity
```

Puis définir l'objet premier :

```text
BeatPrimeIntervalGrammar j m k
```

comme la grammaire complète des premiers entre deux bords locaux séparés par `beatScale`,
avec les contributions Chebyshev/Perron conservées avant tout `tsum`.

## 9. Verdict

```text
TOWER_ANGULAR_SPEED_IDENTIFIED          = exact
TOWER_HALF/FULL_STEP_IDENTIFIED         = exact
NEXT_ZERO_CONSTELLATION_BEAT_SPEED      = exact
FLOOR_LOCAL_BEAT_SCALE_INDEPENDENT_OF_M = exact
RAW_NEXT_PRIME_WORD_RECURRENCE          = not_supported
FULL_BEAT_PROFILE_RECURRENCE            = weak_hint_only
CHEBYSHEV_MOVING_TWO_BORDER_OBJECT      = existing_exact_identity
DYNAMIC_FOUR_MEMBER_RIGIDITY            = primary_nonterminal_candidate
DYNAMIC_RIGIDITY_ALONE_IMPLIES_RH       = false (synthetic constant-d countermodel)
NEXT_REQUIRED_PRODUCER                  = member-sensitive beat-translation covariance before tsum
RIEMANN_HYPOTHESIS_PROVED               = false
```
