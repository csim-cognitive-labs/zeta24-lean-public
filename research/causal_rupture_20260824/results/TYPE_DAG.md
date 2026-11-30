# DAG exact des types causaux

Base auditée : `27ef26345cf8bb448cc27ac38b393e0b495ae6e5`.

## Split analytique

```text
Chebyshev.psi
  -- Chebyshev.psi_eq_theta_add_sum_theta, x>=2 -->
Chebyshev.theta + sum_{m>=2} Chebyshev.theta(x^(1/m))
  -- thetaPsiPrimePowerCorrection = psi-theta -->
thetaPsiPrimePowerCorrection
  -- primePowerCorrectionMellin -->
Mellin transform on (1,+infinity)
  -- analyticAt_primePowerCorrectionMellin, Re(s)>1/2 -->
analytic correction

LSeries Lambda = -zeta'/zeta, Re(s)>1
  -- psiMellin_eq_thetaMellin_add_primePowerCorrection -->
simple-prime theta Mellin + m>=2 correction
  -- primeGrammarChannelContinuation := -zeta'/zeta-s*correction -->
global simple-prime continuation
  -- meromorphicOrderAt_primeGrammarChannelContinuation_zero -->
order -1 at a supplied right-half zeta zero
```

Le premier bord est coefficientiel : `Chebyshev.psi_eq_theta_add_sum_theta` indexe exactement
les étages `m>=2`; chaque terme `theta(x^(1/m))` porte les coefficients `log p` aux puissances
`p^m<=x`. Le dernier bord est seulement global : aucun terme premier individuel n'est déclaré
singulier.

## Secteurs orientés et carriers

| Source | Cible | Théorème / définition | Type et domaine | Identité membre |
|---|---|---|---|---|
| `grammarSectorPrimeDirichlet tau s` | valeur de série | définition par `tsum` | sommable seulement si `1<Re(s)` | aucune branche zéro |
| canal global tail + `Corr` | `crossChannelContinuation Corr` | définition ET | `(globalTail-Corr)/2`; `Corr` arbitraire | aucune |
| cross + cobord | `orientedTau15Cont`, `orientedTau51Cont` | définitions ET | `(cross +/- coboundary)/2` | orientation grammaticale, pas membre miroir |
| raw secteurs | continuations orientées | `orientedTau15Cont_eq_raw_re_gt_one`, `_tau51_` | nécessite que `Corr` recolle la corrélation, `Re(s)>1` | aucune |
| vrai zéro droit `rho` | résidu tau15 | `residue_orientedTau15Cont_zero` | `AnalyticAt Corr rho`, `zeta(rho)=0`, `1/2<Re(rho)`; résidu `-mult(rho)/4` | `rho` |
| même `rho` | résidu tau51 | `residue_orientedTau51Cont_zero` | mêmes hypothèses; même résidu | le même `rho` |
| `rho` | `carrierOrientedResidue rho` | définition FD | `-mult(rho)/4` | `rho` |
| résidu + base `M` | `carrierBaseLaurentDatum rho M` | définition FD | `accumulationConstant(M)*carrierOrientedResidue` | `rho`, base `M` |
| tau15/tau51 au même `rho` | carrier accumulé | définitions FE | translation du pôle de `rho` vers `1/2`, même constante d'accumulation | le même `rho` |
| carrier accumulé | base datum | `residue_carrierAccumulatedTau15Cont_half`, `_tau51_` | mêmes hypothèses droites | le même `rho` |
| bases `M,N` | holonomie | `residue_carrierAccumulatedTau15_ratio_eq_blockHolonomy`, idem tau51 | rapport de bases de la même orientation au même `rho` | préservée |
| bases 2,4 tau15 | entrée `(0,1)` | `residue_carrierAccumulatedTau15_ratio_eq_crossTransport_zero_one` | même `rho`, même tau15, deux bases | pas tau15/rho vs tau51/rho* |
| `rho` | carrier réfléchi | `canonicalCarrier_toBlockHolonomy_reflect` | holonomie réfléchie = inverse du conjugué | passage explicite à `reflectConjZero rho` |

## Réflexion

`orientedTau_reflection_orientation_commutator` est l'identité algébrique

```text
tau15(1-conj(s))-conj(tau51(s))
= 1/2 * (cross reflection discrepancy + coboundary reflection sum).
```

Elle ne fournit pas un résidu complexe en la variable `s`: `s -> 1-conj(s)` est
antiholomorphe. En outre, `crossChannelContinuation` n'est certifié méromorphe que dans le
demi-plan droit quand `Corr` est analytique; le point réfléchi d'un zéro droit est à gauche.
Le théorème `orientedTau_correlation_reflection_residual` isole encore
`Corr(reflect(s))-conj(Corr(s))`, sans l'annuler.

## Incidence recherchée

Recherche `rg` sur tout le dépôt et `git log -S/-G` sur tout l'historique : aucun type
`tau15 <-> rho`, `tau51 <-> rho*`, ni `OrderedMirrorPrimeOrientationIncidence` n'existe.
`canonical_tau51_tau15_reflected_blockHolonomy_relation` décrit deux incidences successives du
même bloc premier et la covariance du carrier sous réflexion; il ne route pas les deux secteurs
vers les deux membres de la paire.

## Anti-circularité

`TwoBaseReflectedLaurentEqualityAt rho` et `FiberedPartnershipOrientedCoherence` sont prouvés
équivalents à `Re(rho)=1/2`. Ils sont des sockets de force cible, pas des producteurs.
