# Tour 10DM / Round 26-EG — le pont Chebyshev / Mellin : étapes 1A, 1B et 2 PROUVÉES

Module : `formalization/rh_gap_criterion/RhGapCriterion/Round26EGChebyshevMellinBridge.lean`
(`RhGapCriterion.lean:296`, `lake build RhGapCriterion` OK, aucun error/warning imputé,
axiomes standard uniquement, 0 `sorry` / 0 `admit` / 0 `axiom`).

Mission unique respectée : aucun audit, aucune autre route, aucun budget, aucune énergie,
aucune grammaire, aucune tour, aucun nouveau prédicat terminal.

---

## Verdict

```text
CHEBYSHEV_MELLIN_ABSOLUTE_CONVERGENCE        = true
CHEBYSHEV_MELLIN_ANALYTIC_RE_GT_THETA        = true
MELLIN_IDENTITY_RE_GT_ONE                    = true
REGULARIZED_ZETA_ODE_RE_GT_ONE               = false
REGULARIZED_ZETA_ODE_CONTINUED               = false
REGULARIZED_ZETA_ZERO_EXCLUDED               = false
LOG_DERIV_LOCALLY_BOUNDED_RE_GT_THETA        = false
CHEBYSHEV_EXPONENT_GIVES_LOG_DERIV_BOUND_PROVED = false
DZ_HBRIDGE_DISCHARGED                        = false
RIEMANN_HYPOTHESIS_PROVED                    = false
```

---

## Ce qui est prouvé

### ÉTAPE 1A — convergence absolue

```lean
integrableOn_mellinErrorIntegrand {θ : ℝ} (hE : ChebyshevErrorExponent θ) {s : ℂ}
    (hs : θ < s.re) :
  IntegrableOn (fun x : ℝ => ((chebyshevError x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) (Ioi 1)
```

La domination est exactement `chebyshevError_mellin_majorant` (E1a, déjà compilé au Tour
10DB) ; `x ^ (θ - Re s - 1)` est intégrable car `θ - Re s - 1 < -1`.

### ÉTAPE 1B — analyticité sur `Re s > θ`

```lean
mellinChebyshevError_eq_mellin (s : ℂ) :
  mellinChebyshevError s = mellin chebyshevErrorTail (-s)

differentiableAt_mellinChebyshevError {θ : ℝ} (hE : ChebyshevErrorExponent θ) {s : ℂ}
    (hs : θ < s.re) :
  DifferentiableAt ℂ mellinChebyshevError s
```

Obtenue en raccordant `mellinChebyshevError` à la transformée de Mellin de Mathlib, puis
en appliquant `mellin_differentiableAt_of_isBigO_rpow` avec `a = -θ` (majoration de
Chebyshev en `+∞`) et `b = -Re s - 1` (la queue est nulle près de `0`). Aucune borne
asymptotique réinventée.

### ÉTAPE 2 — l'identité de Mellin sur `Re s > 1`

```lean
negLogDeriv_eq_pole_add_mellinError {θ : ℝ} (hE : ChebyshevErrorExponent θ) {s : ℂ}
    (hs : 1 < s.re) (hθs : θ < s.re) :
  -logDeriv riemannZeta s = s / (s - 1) + s * mellinChebyshevError s

p1_mellinIdentity_of_chebyshevExponent {θ : ℝ} (hθ1 : θ < 1)
    (hE : ChebyshevErrorExponent θ) : P1_MellinIdentity
```

La chaîne est exactement celle exigée par la mission :

```text
-ζ'/ζ  = LSeries Λ                          negLogDeriv_riemannZeta_eq_LSeries_vonMangoldt
       = s ∫₁^∞ ψ(x) x^(-s-1) dx            Mathlib.LSeries_eq_mul_integral_of_nonneg
       = s ∫₁^∞ (x + E(x)) x^(-s-1) dx      découpage ψ = id + E
       = s/(s-1) + s·M_E(s)                 Mathlib.integral_Ioi_cpow_of_lt
```

Deux raccords établis pour la sommation d'Abel :
`sum_Icc_one_vonMangoldt_eq_psi` (la somme partielle EST `ψ`) et
`isBigO_sum_Icc_vonMangoldt` (les sommes partielles sont `O(n)`, via
`Chebyshev.psi_le_const_mul_self` de Mathlib).

**Conséquence : `Round26DW.P1_MellinIdentity` quitte la liste des prémisses ouvertes.**
Elle y figurait depuis le Tour 10DB comme l'un des trois sous-lemmes de la route classique.

---

## Ce qui n'est PAS fait

Les étapes 3 à 6 de la mission (EDO régularisée sur `Re s > 1`, prolongement analytique
sans division, exclusion du zéro par multiplicité, borne locale) ne sont pas faites.
`TEST_COMPOSITION_10DM.txt` le vérifie : le paramètre `hbridge` de
`riemannHypothesis_of_chebyshevFamily` n'est pas déchargé, et le but restant est
littéralement `LogDerivBoundedRightOf θ` sous `ChebyshevErrorExponent θ`.

### Le SEUL sous-lemme manquant suivant — énoncé Lean exact

C'est l'étape 3, l'EDO régularisée sur `Re s > 1` :

```lean
theorem deriv_zetaPoleFactor_eq_of_mellin
    {θ : ℝ} (hE : ChebyshevErrorExponent θ) {s : ℂ} (hs : 1 < s.re) (hθs : θ < s.re) :
    deriv zetaPoleFactor s
      = -(1 + s * mellinChebyshevError s) * zetaPoleFactor s
```

Vérification des signes, faite sur papier avant écriture :

```text
G = (s-1)·ζ
G'/G = 1/(s-1) + ζ'/ζ
     = 1/(s-1) - (s/(s-1) + s·M_E)        par l'ÉTAPE 2 déjà prouvée
     = (1-s)/(s-1) - s·M_E
     = -1 - s·M_E
donc G' = -(1 + s·M_E)·G.
```

Ingrédients disponibles pour l'écrire : l'ÉTAPE 2 ci-dessus,
`ZetaLogDerivVonMangoldt.zetaPoleFactor`, `riemannZeta_eq_zetaPoleFactor_div`,
`zetaPoleFactor_analyticAt_one`, et la non-annulation de `ζ` sur `Re s > 1` de Mathlib.

Cet énoncé ne divise ni par `ζ` ni par `G` — c'est le point qui rendra l'étape 4
(prolongement à `Re s > θ` par le théorème d'identité sur un demi-plan convexe, donc
préconnexe) valide même en un point où l'on supposerait un zéro.

Aucune route alternative n'a été cherchée.
