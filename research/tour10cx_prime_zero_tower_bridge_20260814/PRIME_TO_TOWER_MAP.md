# Tour 10CX — Carte T_prime : grammaire première → tour

Toutes les flèches ci-dessous sont COMPILÉES sauf mention contraire.

```text
(Z/6Z)^* = {1,5}
   |  phi n = grammarPotentialV2 (p n % 6)                 Round26DF:76
   v
sigma n = 1 - 2·phi n                                      Round26DF:82
   |  chi3_natCast_p_eq_sigma  (hn : 2 ≤ n)                Round26DL:90
   v
chi_3 (caractère de Dirichlet primitif, conducteur 3)      Round26DL:47 / DO:71
   |  grammarChi3Coeff_eq_sigma                            Round26DI:134
   v
quatre secteurs grammaticaux (Transform6)
   |  grammarSectorPrimeDirichlet τ s = ∑' indicateur·log p·p^(-s)   Round26B4:265
   v
canal de Dirichlet premier                          [ CONVERGENCE ABSOLUE Re s > 1 ]
   |  primeDirichletWeight_eq_vonMangoldt_mul_towerCharacter        Round26DH:198
   v
TOUR :  primeDirichletWeight s n = log p·p^(-1/2) · towerCharacter (p n) s
   |  grammarSectorPrimeDirichlet_eq_tsum_towerCharacter            Round26DH:224
   v
q^m, cocycle tordu Q, idealNorm
```

## Fiches de transformation

### T1 : grammaire mod 6 → sigma → chi_3

```text
INPUT_INFORMATION        p n mod 6 (deux états)
OUTPUT_INFORMATION       signe ±1, puis un caractère complètement multiplicatif primitif
INJECTIVE                true sur {1,5}
LOSSY                    false
PRESERVES_GRAMMAR        true
PRESERVES_GAMMA          sans objet (aucun ρ n'entre)
INTRODUCES_D             false
USES_FUNCTIONAL_EQUATION false (la FE de L(s,χ₃) arrive plus tard, DO:84)
CLASSIFICATION           IDENTITY_LEMMA
```

### T2 : secteurs → série de Dirichlet première

```text
INPUT_INFORMATION        indicateurs des quatre familles de transition
OUTPUT_INFORMATION       fonction analytique de s sur Re s > 1
INJECTIVE                inconnu
LOSSY                    false sur Re s > 1 (unicité des séries de Dirichlet)
DOMAINE                  ***Re s > 1 seulement*** — grammarSectorPrimeDirichlet_summable_re_gt_one
INTRODUCES_D             false — les coefficients ne dépendent pas de ρ
CLASSIFICATION           IDENTITY_LEMMA
```

### T3 : série de Dirichlet → caractère de tour

```text
INPUT_INFORMATION        log p · p^(-s)
OUTPUT_INFORMATION       log p · p^(-1/2) · q(p,s)
INJECTIVE                true (renormalisation inversible)
LOSSY                    false
PRESERVES_D              true — c'est le SEUL endroit du chemin premier où d apparaît,
                         et il y apparaît uniquement parce que la VARIABLE s est mise à ρ
CLASSIFICATION           IDENTITY_LEMMA (changement de coordonnée centré en 1/2)
```

### T4 : Chebyshev comme soudure

```text
grammaire locale -> sigma/cross/cobord -> gap premier -> erreur de Chebyshev
    gap_eq_six_mul_add_cross_add_coboundary                 Round26DF:108
    primeGapMidpointError_succ_sub_grammar                  Round26DF
theta / psi -> Mellin -> Dirichlet
    thetaPsiPrimePowerCorrection = psi - theta              Round25M50:215
    thetaMellin_eq_primeDirichlet   (1 < s.re)              Round26CS:26
CLASSIFICATION           IDENTITY_LEMMA ; soudure exacte, domaine Re s > 1
```

## Fait structurel décisif de la carte premier

```text
AUCUNE flèche de T_prime ne dépend de ρ avant l'évaluation finale en s = ρ.
La donnée d'entrée (Λ, sigma, cross, cobord, indicateurs, f, N(p)) est FIXE.
Le domaine natif de toute la carte est Re s > 1, où ζ n'a AUCUN zéro.
```
