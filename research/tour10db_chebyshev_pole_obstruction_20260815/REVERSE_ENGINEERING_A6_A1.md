# Tour 10DB — A6 + A1 par ingénierie inverse : l'obstruction de pôle

Module : `RhGapCriterion/Round26DVChebyshevPoleObstruction.lean`
6 théorèmes, 0 sorry, 0 admit, aucun axiome nouveau, `FULL_BUILD` exit 0.

Méthode imposée : partir de la FIN connue de la démonstration et remonter jusqu'au pont
manquant, sans inventer d'objet — chaque maillon est déjà dans le dépôt.

---

## 1. La remontée, étape par étape

### [E5] La fin — ce qu'il reste à fournir

`reflection_oneSided_forces_critical` (DU) plus `riemannZeta_zetaReflect_eq_zero`
(ZetaHeightReflection) : une borne **unilatérale** `Re ρ ≤ 1/2` suffit. Il manque donc
seulement `Re ρ ≤ θ` avec `θ = 1/2`.

### [E4] Que faut-il pour interdire un zéro à droite de θ ?

Un zéro **est** un pôle de `−ζ'/ζ`. Il suffit d'interdire le pôle.

### [E3] Le pôle est déjà quantifié, inconditionnellement

```lean
tendsto_mul_neg_logDeriv_riemannZeta_zero (hρ : riemannZeta ρ = 0) :
    Tendsto (fun w ↦ (w - ρ) * (-logDeriv riemannZeta w)) (𝓝[≠] ρ)
      (𝓝 (-(zetaZeroMultiplicity ρ)))
zetaZeroMultiplicity_pos (hρ : riemannZeta ρ = 0) : 0 < zetaZeroMultiplicity ρ
```

### [E2] LA FORCE — jamais énoncée jusqu'ici

```text
FORCE     : un pôle ne peut pas être borné.
RÈGLE     : ‖f‖ ≤ C près de ρ  ⇒  ‖(w−ρ)f(w)‖ ≤ ‖w−ρ‖·C → 0 ;
            or la limite vaut −m(ρ) ≠ 0.  Unicité des limites ⇒ contradiction.
CONDITION : une borne LOCALE, sur un voisinage épointé.
OBJET     : −ζ'/ζ.
```

Compilé, **inconditionnel**, sans aucune mention de `Re ρ`, de `d`, ni de la ligne
critique :

```lean
logDerivBoundedNear_forces_ne_zero (h : LogDerivBoundedNear ρ) : riemannZeta ρ ≠ 0
logDerivBoundedRightOf_forces_re_le (h : LogDerivBoundedRightOf θ)
    (hρ : riemannZeta ρ = 0) (h1 : ρ ≠ 1) : ρ.re ≤ θ
```

Ce n'est ni une identité de plus, ni un détecteur : c'est une **incompatibilité entre une
limite et une borne**. C'est très exactement la flèche de type INÉGALITÉ que le Tour 10CX
avait nommée comme la seule capable de traverser la fracture d'abscisse.

### [E1] L'objet, la règle, la condition

```text
OBJET     : M_E(s) = ∫₁^∞ E(x) x^(−s−1) dx,  E = ψ − id   (erreur de Chebyshev)
RÈGLE     : −ζ'/ζ(s) = s/(s−1) + s·M_E(s)    sur Re s > 1              ← E1b, OUVERT
CONDITION : |E(x)| ≤ C·x^θ
            ⇒ |E(x)x^(−s−1)| ≤ C·x^(θ−σ−1),  intégrable pour σ > θ    ← E1a, COMPILÉ
            ⇒ M_E borné, prolongement, unicité                        ← E1c, OUVERT
```

E1a compilé :

```lean
chebyshevError_mellin_majorant (hC : ∀ x, 1 ≤ x → |chebyshevError x| ≤ C * x ^ θ) (s : ℂ) :
    ‖(chebyshevError x : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤ C * x ^ (θ - s.re - 1)
```

### [E0] La source

```lean
ChebyshevErrorExponent θ : ∃ C, ∀ x ≥ 1, |ψ(x) − x| ≤ C * x ^ θ
```

Énoncé **sur les premiers**, le long de l'axe réel. Aucune mention de zéro, de hauteur `γ`,
de `Re ρ`.

---

## 2. Le pont manquant, isolé

```lean
def ChebyshevExponentGivesLogDerivBound (θ : ℝ) : Prop :=
  ChebyshevErrorExponent θ → LogDerivBoundedRightOf θ
```

**C'est le SEUL maillon ouvert.** Il consommerait E1b (identité de Mellin — le dépôt
possède déjà `-logDeriv riemannZeta s = LSeries ↗Λ s`, c'est-à-dire le PRODUIT EULÉRIEN) et
E1c (convergence absolue, majorant ci-dessus compilé, puis prolongement et unicité).

Il n'est prouvé nulle part et n'est supposé nulle part ailleurs.

---

## 3. La clôture, conditionnelle au seul pont

```lean
chebyshev_bounds_defect (hbridge) (hsrc : ChebyshevErrorExponent θ)
    (hρ : riemannZeta ρ = 0) (hre : 0 < ρ.re) … : |ρ.re - 1/2| ≤ θ - 1/2

chebyshevHalf_forces_critical_line (hbridge) (hsrc : ChebyshevErrorExponent (1/2))
    (hρ : riemannZeta ρ = 0) (hre : 0 < ρ.re) … : ρ.re = 1/2
```

**La route est GRADUELLE, pas tout-ou-rien** : tout exposant `θ` majore déjà le défaut par
`θ − 1/2`. Un progrès sur `θ` est un progrès mesurable sur `d`.

---

## 4. Les gates

```text
G1  aucun objet matriciel, aucune grammaire. La route n'utilise pas la tour — ce qui est
    licite : le §17 a établi que l'absence de ζ dans la tour n'était pas un obstacle,
    mais ici on n'en a simplement pas besoin.
G2  E0 ne mentionne aucune hauteur : la phase γ reste entièrement libre.       PASSÉE
G5  E0 porte sur ψ sur l'axe réel. Pour θ < 1 il est strictement plus faible que RH.
    À θ = 1/2 l'équivalence est un THÉORÈME (pas une identité définitionnelle), ce que
    le §17 a établi comme non disqualifiant.                                   PASSÉE
G6  premier théorème consommant « ρ est un vrai zéro » : zetaZeroMultiplicity_pos,
    utilisé dans logDerivBoundedNear_forces_ne_zero.                           NOMMÉE
G8  0 sorry, 0 admit, axiomes standards, FULL_BUILD exit 0.                     PASSÉE
```

### Les deux ingrédients de LOCK-H, consommés séparément

C'est la conjonction irréductible nommée au Tour 10CX :

```text
produit eulérien        E1b, via  -logDeriv riemannZeta s = LSeries ↗Λ s
équation fonctionnelle  E5,  via  riemannZeta_zetaReflect_eq_zero
```

Aucune route antérieure du dépôt ne disait explicitement où elle consommait les DEUX.
Celle-ci le dit.

---

## 5. Où la tour pourrait revenir — possibilité, non revendication

`LogDerivBoundedRightOf θ` est une condition de **bornitude à droite d'une abscisse**.
C'est formellement du même type que `TowerTransportBounded` (DS) dans une autre coordonnée.
Un raccord entre les deux serait un résultat réel — il n'est ni prouvé ni supposé ici, et
rien dans ce module n'en dépend.

---

## 6. État

```text
FORCE_IDENTIFIEE                      = true   (pôle vs borne : incompatibilité)
FORCE_COMPILEE_INCONDITIONNELLE       = true   logDerivBoundedNear_forces_ne_zero
E1a_MAJORANT_COMPILE                  = true
E3_POLE_COMPILE                       = true   (préexistant)
E5_REFLEXION_COMPILEE                 = true   (préexistant + DU)
PONT_E1b_E1c                          = OUVERT — unique maillon restant
ROUTE_GRADUELLE                       = true   tout θ donne |d| ≤ θ − 1/2
DV_COMPILES                           = true
FULL_BUILD                            = true   exit 0, 0 error, 0 sorryAx
INDEPENDENT_D_CONSTRAINT_FOUND        = false
RIEMANN_HYPOTHESIS_PROVED             = false
```
