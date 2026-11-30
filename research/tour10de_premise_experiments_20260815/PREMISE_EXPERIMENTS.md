# Tour 10DE — Test expérimental de chaque prémisse, et correction du squelette

Script : `premise_tests.py` (`./venv/bin/python`) · sortie brute : `premise_tests.out.json`
Module : `RhGapCriterion/Round26DZChebyshevFamilyClosure.lean` — 4 théorèmes, 0 sorry,
0 admit, aucun axiome nouveau, `FULL_BUILD` exit 0.

```text
RIEMANN_HYPOTHESIS_PROVED = false
```

---

## S2 — Le seuil de résidu : CONFIRMÉ, et TENDU

Quantité mesurée : `|(w − ρ)·(−ζ'/ζ)(w)|` quand `w → ρ`.

**En un vrai zéro** (trois premiers zéros, approche radiale) :

| rayon | ρ₁ = 14.134… | ρ₂ = 21.022… | ρ₃ = 25.010… |
|---|---|---|---|
| 1e−3 | 0.9995948 | 0.9993963 | 0.9993095 |
| 1e−4 | 0.9999595 | 0.9999396 | 0.9999309 |
| 1e−5 | 0.9999959 | 0.9999940 | 0.9999931 |
| 1e−6 | 0.9999996 | 0.9999994 | 0.9999993 |

**À droite de la ligne, sans zéro** :

| rayon | 0.75+20i | 0.9+50i | 0.6+100i |
|---|---|---|---|
| 1e−3 | 9.15e−4 | 1.64e−3 | 1.22e−3 |
| 1e−6 | 9.15e−7 | 1.64e−6 | 1.22e−6 |

**Lectures.**

1. En un zéro, le résidu échelonné tend vers `1.000000` — la multiplicité. **Le seuil `1`
   est exactement ATTEINT, jamais dépassé.** Le budget est donc *tendu* : il ne peut pas
   être abaissé sous `1`, et il ne peut pas non plus être relevé sans devenir faux.
   Le choix du seuil n'est pas arbitraire, c'est le seul possible.
2. À droite sans zéro, il tend vers `0` **linéairement en le rayon**. La marge y est
   maximale : c'est précisément là que le budget est demandé, et c'est là qu'il est le
   plus plausible.

**Verdict : S2 renforcé. C'est la prémisse la plus soutenue par l'expérience.**

---

## S3 — L'exposant de Chebyshev : l'expérience aurait TROMPÉ

Quantité mesurée : `max |ψ(x) − x| / x^θ` par fenêtre dyadique, jusqu'à `x = 2·10⁶`,
évaluée aux points de saut (où l'écart est extremal).

| θ | 10³–10⁴ | 10⁴–10⁵ | 10⁵–10⁶ | 10⁶–2·10⁶ | tendance |
|---|---|---|---|---|---|
| **0.50** | 0.80323 | 0.71511 | 0.71111 | 0.63865 | décroissante |
| 0.505 | 0.77460 | 0.68067 | 0.66762 | 0.59576 | décroissante |
| 0.51 | 0.74698 | 0.64840 | 0.62679 | 0.55575 | décroissante |
| 0.55 | 0.55870 | 0.44566 | 0.37833 | 0.31869 | décroissante |

Une lecture naïve conclurait que `|ψ(x) − x| ≤ C·x^(1/2)` avec `C ≈ 0.8` est plausible.

**C'est FAUX.** Le théorème de Littlewood donne `ψ(x) − x = Ω±(√x · log log log x)` :
aucune constante ne convient. À `x = 2·10⁶`, `log log log x ≈ 1` — **l'échec est
indétectable à cette échelle.**

**Verdict : S3 NON CONCLUANTE, et la théorie tranche contre la mesure.** C'est le cas où
l'expérience seule aurait induit en erreur, et il faut le consigner comme tel.

### La correction apportée au squelette

`chebyshevHalf_forces_critical_line` (Tour 10DB) a une prémisse **fausse** : le théorème
reste vrai mais il est **vide**. Il ne faut pas s'en servir.

La forme correcte est la **famille**, classiquement équivalente à RH :

```lean
def ChebyshevExponentFamily : Prop := ∀ θ : ℝ, 1/2 < θ → ChebyshevErrorExponent θ

chebyshevExponentFamily_of_half : ChebyshevErrorExponent (1/2) → ChebyshevExponentFamily
riemannHypothesis_of_budgetFamily : PrimeChannelRegularityBudgetFamily
                                     → NontrivialZeroInStrip → RiemannHypothesis
riemannHypothesis_of_chebyshevFamily : (∀ θ > 1/2, pont θ) → ChebyshevExponentFamily
                                     → NontrivialZeroInStrip → RiemannHypothesis
```

Elle referme **par l'amplification A4** (Tour 10DA-R) : aucun exposant de la famille n'a
besoin d'être terminal. Et elle est **plus faible** que la forme `θ = 1/2`, donc tout
travail antérieur reste valable.

---

## S4 — P4 : l'avertissement du Tour 10DC est CONFIRMÉ par la mesure

Coefficients de Dirichlet du canal combiné, `n ≤ 20 000` :

```text
min Λ(n)·(1 + χ₃(n))            = 0.0        ⇒ positivité brute CONFIRMÉE
min [Λ(n)·(1 + χ₃(n)) − 1]      = −1.0       ⇒ signes PERDUS après retrait du pôle
```

**Verdict : le théorème de Landau ne s'applique pas.** P4 doit passer par l'inégalité
trigonométrique, exactement comme le Tour 10DC l'avait prévu. L'avertissement était juste.

---

## S1 — Bande : contrôle de sanité

50 premiers zéros : `min Re = max Re = 0.5`, tous dans `]0,1[`. Confirme que
`NontrivialZeroInStrip` est un fait classique sans surprise — **et rappelle qu'aucune
mesure sur des zéros calculés ne peut rien dire d'un zéro hors ligne hypothétique**
(correction de portée du Tour 10DA-R).

---

## Classement de viabilité, révisé par l'expérience

| rang | piste | soutien expérimental | risque | verdict |
|---|---|---|---|---|
| **1** | **S2 — seuil de résidu / budget** | **fort et direct** : seuil atteint exactement, marge maximale là où on en a besoin | aucun risque de forme | **cible retenue** |
| 2 | **P2 — Perron rectangle fini** | indirect (S2 fournit la cible ; PerronPort existe) | contrôle des côtés horizontaux | **route à tenter** |
| 3 | **P1 — Mellin/Abel** | indirect | théorème d'identité sur un demi-plan | filet de sécurité |
| 4 | **P4 — positivité canal combiné** | **négatif sur Landau** (S4), positif sur la positivité brute | doit passer par l'inégalité trigonométrique | à réserver aux régions θ < 1 |
| — | *forme θ = 1/2 exacte* | **réfutée par la théorie** (Littlewood), non détectable par la mesure | prémisse fausse | **abandonnée** |

---

## Ce qui a été encodé

La chaîne corrigée, compilée jusqu'à `RiemannHypothesis` de Mathlib :

```text
famille d'exposants de Chebyshev (θ > 1/2)  +  pont  +  fait de bande  ⇒  RiemannHypothesis
```

Deux ingrédients de LOCK-H consommés séparément : produit eulérien dans le pont, équation
fonctionnelle dans `riemannZeta_zetaReflect_eq_zero`.

```text
S1_BANDE                      = confirmée (sanité)
S2_SEUIL_DE_RESIDU            = CONFIRMÉE et TENDUE   ← prémisse la mieux soutenue
S3_EXPOSANT_UN_DEMI           = NON CONCLUANTE ; forme θ=1/2 FAUSSE par Littlewood
S4_LANDAU_SUR_CANAL_COMBINE   = EXCLU (mesuré)
FORME_FAMILLE_ENCODEE         = true
DZ_COMPILES                   = true
FULL_BUILD                    = true   exit 0, 0 error, 0 sorryAx
INDEPENDENT_D_CONSTRAINT_FOUND = false
RIEMANN_HYPOTHESIS_PROVED      = false
```
