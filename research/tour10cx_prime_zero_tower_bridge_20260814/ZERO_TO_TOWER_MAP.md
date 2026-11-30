# Tour 10CX — Carte T_zero : structure des zéros → tour

```text
zeta (source analytique)
   |  zeta_functional_equation : completedRiemannZeta s = completedRiemannZeta (1-s)
   |                                          ZetaFunctionalEquation.lean:35
   |  riemannXi_one_sub : riemannXi (1-s) = riemannXi s      CompletedXi.lean:80
   v
xi entière, factorisation de Hadamard de genre 1
   |  riemannXi_hadamard_factorization                       RiemannZetaHadamard.lean:337
   |  exists_riemannXi_logDeriv_eq_polynomial_derivative_add_tsum  (:378)
   v
multiset des zéros non triviaux + multiplicités
   |  zetaZeroMultiplicity ; riemannZeta.order                ZetaDefinitions.lean:100
   v
-logDeriv zeta : pôles simples d'ordre -1 en chaque zéro
   |  meromorphicOrderAt_neg_logDeriv_riemannZeta_zero        ZetaPerronResidueInterface.lean:217
   |  residue_neg_logDeriv_riemannZeta_zero = -(multiplicité)
   v
   +--> PERRON / RÉSIDUS  --> smoothed_riemann_explicit_formula   [X1, la soudure]
   |
   +--> RECTANGLES        --> rightHalf_rectangle_argument_principle_identity
   |                          = -(N'(1/2,T) : ℂ)                Round26CN
   |
   +--> RÉFLEXION         --> reflectConjZero, zeroGapRigidity   Round26AZ / B4
   |
   +--> TOUR              --> towerCharacter P ρ                 Round26DH:59
```

## Fiches de transformation

### Z1 : zeta → zéros → -ζ'/ζ

```text
INPUT_INFORMATION        la fonction analytique zeta
OUTPUT_INFORMATION       multiset des zéros avec multiplicité, pôles de -ζ'/ζ
INJECTIVE                oui à un facteur exponentiel près (Hadamard)
LOSSY                    false
PRESERVES_GAMMA          true
PRESERVES_D              true
USES_FUNCTIONAL_EQUATION oui pour la symétrie du multiset, non pour l'existence des pôles
CLASSIFICATION           IDENTITY_LEMMA
CONTRÔLE E4a             la conclusion « pôle simple d'ordre -1 au zéro » est un FAIT DE
                         MÉROMORPHIE valable pour toute G analytique d'ordre fini s'annulant :
                         meromorphicOrderAt_neg_logDeriv_eq_neg_one_of_zero   Round26DP:77
                         => AVEUGLE à Re ρ (témoin en 3/4 + i, Round26DP:121)
```

### Z2 : zéros → formule explicite (LA flèche de rencontre)

```text
INPUT_INFORMATION        ∑'_ρ -(multiplicité)·x^ρ/(ρ(ρ+1))
OUTPUT_INFORMATION       smoothedVonMangoldtSum x   (objet purement premier)
HYPOTHÈSE                1 < x, RIEN D'AUTRE.  INCONDITIONNEL.
INJECTIVE                true dans les deux sens : les primes déterminent les zéros et
                         réciproquement
LOSSY                    false
PRESERVES_D              true — d apparaît comme |x^ρ| = x^(1/2+d), donc comme EXPOSANT DE
                         CROISSANCE du membre premier
CLASSIFICATION           IDENTITY_LEMMA
```

### Z3 : zéro → tour

```text
towerCharacter P ρ = P^(-(ρ-1/2))
phase = -γ log P     module = P^(-d)
norm_towerCharacter_eq_one_iff (1 < P) : ‖q‖ = 1 <-> ρ.re = 1/2      Round26DH:103
CLASSIFICATION           DETECTOR_EQUIVALENCE
```

## Fait structurel décisif de la carte zéro

```text
Toute la carte zéro vit dans la bande 0 < Re s < 1 (ou sur ℂ entier via xi),
c'est-à-dire EXACTEMENT là où la carte première ne converge pas.
Le seul objet qui traverse est le prolongement analytique — donc un fait d'unicité,
pas une contrainte supplémentaire.
```
