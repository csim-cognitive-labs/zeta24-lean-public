/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26DYRegularityBudgetSkeleton

/-!
# Tour 10DE / Round 26-DZ — correction expérimentale : la FAMILLE d'exposants

## Ce que les expériences du Tour 10DE ont établi

```text
S1  bande            0 < Re ρ < 1 sur 50 zéros                      CONFIRMÉE (sanité)
S2  seuil de résidu  en un vrai zéro, le résidu échelonné → 1.0000  CONFIRMÉE, et TENDUE
                     à droite sans zéro, il → 0 linéairement         marge maximale
S3  exposant 1/2     |E(x)|/x^(1/2) ≤ 0.64 jusqu'à 2·10⁶            NON CONCLUANTE
S4  positivité P4    coefficients ≥ 0 ; après retrait du pôle, min = −1  LANDAU EXCLU
```

## La correction, et pourquoi l'expérience seule aurait trompé

`S3` mesure un rapport `|ψ(x) − x| / x^(1/2)` **décroissant** sur toutes les fenêtres
dyadiques jusqu'à `2·10⁶`. Une lecture naïve conclurait que `ChebyshevErrorExponent (1/2)`
est plausible.

**Elle est FAUSSE.** Le théorème de Littlewood donne

```text
ψ(x) − x = Ω±( √x · log log log x ),
```

donc aucune constante `C` ne majore `|ψ(x) − x| / x^(1/2)`. À `x = 2·10⁶`, le facteur
`log log log x` vaut environ `1` : **l'expérience ne peut pas voir l'échec à cette
échelle.** C'est un cas où la mesure induirait en erreur et où la théorie doit trancher.

Conséquence : `chebyshevHalf_forces_critical_line` (Tour 10DB) a une prémisse fausse — le
théorème reste vrai, mais il est VIDE. Il ne faut pas s'en servir.

## La forme correcte : la famille

```text
ChebyshevExponentFamily :  ∀ θ > 1/2,  |ψ(x) − x| ≤ C_θ · x^θ
```

C'est la forme classiquement équivalente à RH, et elle referme **par l'amplification A4**
(Tour 10DA-R) : aucun exposant de la famille n'a besoin d'être terminal.

Elle est de plus **strictement plus faible** que la forme `θ = 1/2`
(`chebyshevExponentFamily_of_half`), donc tout travail antérieur reste valable.

## Classification

```text
chebyshevExponentFamily_of_half            TRANSPORT_LEMMA (la famille est plus faible)
riemannHypothesis_of_budgetFamily          THEOREM_CONSTRAINT conditionnel → RiemannHypothesis
riemannHypothesis_of_chebyshevFamily       THEOREM_CONSTRAINT conditionnel → RiemannHypothesis
rh_claimed = false
```

```text
RIEMANN_HYPOTHESIS_PROVED = false
```
-/

open Complex Filter Topology

noncomputable section

namespace RhGap

/-! ## §1 — La famille d'exposants -/

/-- **La forme CORRECTE de la source première.**

Un exposant de majoration pour chaque `θ` strictement supérieur à `1/2`. C'est la forme
classiquement équivalente à RH ; la forme `θ = 1/2` exactement est fausse par le théorème
de Littlewood. -/
def ChebyshevExponentFamily : Prop :=
  ∀ θ : ℝ, 1 / 2 < θ → ChebyshevErrorExponent θ

/-- **La famille est plus faible que la forme `θ = 1/2`.**

Pour `x ≥ 1` et `θ ≥ 1/2`, on a `x^(1/2) ≤ x^θ`. Tout travail mené sur la forme forte
reste donc valable. -/
theorem chebyshevExponentFamily_of_half (h : ChebyshevErrorExponent (1 / 2)) :
    ChebyshevExponentFamily := by
  obtain ⟨C, hC⟩ := h
  refine fun θ hθ => ⟨C, fun x hx => ?_⟩
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  have hC0 : 0 ≤ C := by
    have h1 := hC 1 le_rfl
    rw [Real.one_rpow, mul_one] at h1
    exact le_trans (abs_nonneg _) h1
  have hmono : x ^ (1 / 2 : ℝ) ≤ x ^ θ :=
    Real.rpow_le_rpow_of_exponent_le hx (le_of_lt hθ)
  exact le_trans (hC x hx) (mul_le_mul_of_nonneg_left hmono hC0)

/-! ## §2 — Le budget en famille, et la fermeture par l'amplification A4 -/

/-- **Le budget de régularité, en famille.** Un budget pour chaque abscisse strictement à
droite de la ligne. Aucun de ces budgets n'est terminal à lui seul. -/
def PrimeChannelRegularityBudgetFamily : Prop :=
  ∀ θ : ℝ, 1 / 2 < θ → LogDerivResidueBelowOneRightOf θ

/-- **RH depuis la famille de budgets.**

La fermeture consomme l'amplification A4 : `|d| ≤ ε` pour tout `ε > 0` donne `d = 0`. Aucun
exposant de la famille n'a besoin d'être terminal — c'est la route GRADUELLE, et c'est ce
qui rend la prémisse honnête après la correction expérimentale du Tour 10DE.

`RIEMANN_HYPOTHESIS_PROVED = false` : la prémisse n'est pas établie. -/
theorem riemannHypothesis_of_budgetFamily
    (B : PrimeChannelRegularityBudgetFamily) (hstrip : NontrivialZeroInStrip) :
    RiemannHypothesis := by
  intro s hzero htriv hne1
  have hpos : 0 < s.re := hstrip s hzero htriv hne1
  have hrefl : riemannZeta (1 - s) = 0 := riemannZeta_zetaReflect_eq_zero hzero hpos
  have hne1' : (1 : ℂ) - s ≠ 1 := by
    intro h
    have : s = 0 := by linear_combination -h
    rw [this] at hpos
    simp at hpos
  -- pour chaque ε > 0, l'exposant θ = 1/2 + ε encadre le défaut
  have hall : ∀ ε : ℝ, 0 < ε → |s.re - 1 / 2| ≤ ε := by
    intro ε hε
    have hθ : (1 : ℝ) / 2 < 1 / 2 + ε := by linarith
    have hup : s.re ≤ 1 / 2 + ε := residueBelowOne_forces_re_le (B _ hθ) hzero hne1
    have hlow : ((1 : ℂ) - s).re ≤ 1 / 2 + ε :=
      residueBelowOne_forces_re_le (B _ hθ) hrefl hne1'
    simp only [Complex.sub_re, Complex.one_re] at hlow
    rw [abs_le]
    constructor <;> linarith
  -- amplification A4
  have := defect_le_all_pos_eq_zero hall
  linarith

/-! ## §3 — La chaîne complète depuis la source première corrigée -/

/-- La famille d'exposants de Chebyshev fournit la famille de budgets, via le pont. -/
theorem budgetFamily_of_chebyshevFamily
    (hbridge : ∀ θ : ℝ, 1 / 2 < θ → ChebyshevExponentGivesLogDerivBound θ)
    (hsrc : ChebyshevExponentFamily) : PrimeChannelRegularityBudgetFamily :=
  fun θ hθ ρ hre h1 => boundedNear_imp_residueBelowOne (hbridge θ hθ (hsrc θ hθ) ρ hre h1)

/-- **La chaîne terminale, corrigée.**

```text
famille d'exposants de Chebyshev  (source PREMIÈRE, θ > 1/2 seulement)
  + le pont                       (produit eulérien)
  + le fait de bande              (classique)
  ⇒ RiemannHypothesis.
```

Les deux ingrédients de LOCK-H sont consommés séparément : produit eulérien dans le pont,
équation fonctionnelle dans `riemannZeta_zetaReflect_eq_zero`.

`RIEMANN_HYPOTHESIS_PROVED = false`. -/
theorem riemannHypothesis_of_chebyshevFamily
    (hbridge : ∀ θ : ℝ, 1 / 2 < θ → ChebyshevExponentGivesLogDerivBound θ)
    (hsrc : ChebyshevExponentFamily) (hstrip : NontrivialZeroInStrip) :
    RiemannHypothesis :=
  riemannHypothesis_of_budgetFamily (budgetFamily_of_chebyshevFamily hbridge hsrc) hstrip

end RhGap

end

section Certification

#check @RhGap.chebyshevExponentFamily_of_half
#check @RhGap.riemannHypothesis_of_budgetFamily
#check @RhGap.budgetFamily_of_chebyshevFamily
#check @RhGap.riemannHypothesis_of_chebyshevFamily

#print axioms RhGap.chebyshevExponentFamily_of_half
#print axioms RhGap.riemannHypothesis_of_budgetFamily
#print axioms RhGap.budgetFamily_of_chebyshevFamily
#print axioms RhGap.riemannHypothesis_of_chebyshevFamily

end Certification
