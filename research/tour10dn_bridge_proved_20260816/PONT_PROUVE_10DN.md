# Tour 10DN / Round 26-EG — le pont Chebyshev/Mellin est ENTIÈREMENT PROUVÉ

Module : `RhGapCriterion/Round26EGChebyshevMellinBridge.lean` (graphe d'import racine,
`lake build RhGapCriterion` OK, **0 occurrence de `sorry`/`admit`**, aucun error/warning
imputé, tous les `#print axioms` = `[propext, Classical.choice, Quot.sound]`).

---

## Verdict

```text
CHEBYSHEV_MELLIN_ABSOLUTE_CONVERGENCE           = true
CHEBYSHEV_MELLIN_ANALYTIC_RE_GT_THETA           = true
MELLIN_IDENTITY_RE_GT_ONE                       = true
REGULARIZED_ZETA_ODE_RE_GT_ONE                  = true
REGULARIZED_ZETA_ODE_CONTINUED                  = true
REGULARIZED_ZETA_ZERO_EXCLUDED                  = true
LOG_DERIV_LOCALLY_BOUNDED_RE_GT_THETA           = true
CHEBYSHEV_EXPONENT_GIVES_LOG_DERIV_BOUND_PROVED = true
DZ_HBRIDGE_DISCHARGED                           = true
RIEMANN_HYPOTHESIS_PROVED                       = false
```

---

## Le théorème terminal du tour

```lean
theorem chebyshevExponentGivesLogDerivBound_of_half_lt (θ : ℝ) (hθ : 1 / 2 < θ) :
    ChebyshevExponentGivesLogDerivBound θ
```

`hbridge` est déchargé. Combiné au fait de bande déjà prouvé
(`Round26EC.nontrivialZeroInStrip_holds`), cela donne :

```lean
theorem riemannHypothesis_of_chebyshevFamily_only
    (hsrc : ChebyshevExponentFamily) : RiemannHypothesis
```

**Une seule prémisse subsiste dans tout le programme.**

---

## Les six étapes, toutes compilées

| étape | théorème |
|---|---|
| 1A convergence absolue | `integrableOn_mellinErrorIntegrand` — domination par `chebyshevError_mellin_majorant` (E1a) |
| 1B analyticité | `mellinChebyshevError_eq_mellin` + `differentiableAt_mellinChebyshevError`, via `Mathlib.mellin_differentiableAt_of_isBigO_rpow` |
| 2 identité de Mellin | `negLogDeriv_eq_pole_add_mellinError`, `p1_mellinIdentity_of_chebyshevExponent` |
| 3 EDO régularisée | `logDeriv_zetaPoleFactor_eq`, `deriv_zetaPoleFactor_eq_of_mellin` |
| 4 prolongement | `deriv_zetaPoleFactor_eq_continued` — théorème d'identité sur le demi-plan convexe |
| 5 exclusion du zéro | `zetaPoleFactor_ne_zero_of_lt_re` — argument de multiplicité |
| 6 borne locale | `chebyshevExponentGivesLogDerivBound_of_lt_one` + cas `θ ≥ 1` |

Points de méthode respectés :

* l'ÉTAPE 4 **ne divise ni par `ζ` ni par `G`** — l'identité `G' = -(1 + s·M_E)·G` reste
  valide en un point où l'on supposerait un zéro, ce qui est exactement ce qui autorise
  l'ÉTAPE 5 ;
* l'ÉTAPE 5 conclut par unicité de la limite : `(w-ρ)·logDeriv G w` tend vers l'ordre `m`
  (`tendsto_mul_logDeriv_analyticOrder`) et vers `0` (car `logDeriv G = -(1 + w·M_E)` est
  borné), donc `m = 0`, contredisant `G ρ = 0` ;
* la finitude de l'ordre est établie séparément : `G` n'est pas identiquement nulle sur le
  demi-plan puisque `G(2) ≠ 0`.

---

## Ce qui reste, et pourquoi ce n'est pas une preuve de RH

`TEST_DECISIF_10DN.txt` :

```text
error: don't know how to synthesize placeholder for argument `hsrc`
  case source ⊢ ChebyshevExponentFamily
```

```lean
ChebyshevExponentFamily : Prop := ∀ θ : ℝ, 1/2 < θ → ChebyshevErrorExponent θ
ChebyshevErrorExponent θ : Prop := ∃ C, ∀ x ≥ 1, |ψ(x) − x| ≤ C · x^θ
```

C'est `ψ(x) − x = O(x^{1/2+ε})` : **la forme classique de l'hypothèse de Riemann**. Elle
est équivalente à RH, elle est ouverte en mathématiques, et aucune ingénierie de
formalisation ne peut la produire. Le balayage confirme qu'aucun théorème du dépôt n'a pour
énoncé `RiemannHypothesis` sans hypothèse.

Ce tour est donc un résultat de formalisation réel — la moitié analytique classique
« borne de Chebyshev ⟹ région sans zéro » est désormais entièrement vérifiée par machine —
et il n'est pas une preuve de RH.
