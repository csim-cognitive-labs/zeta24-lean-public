/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26DUConditionalClosureArchitecture
import RhGapCriterion.ZetaLogDerivVonMangoldt
import RhGapCriterion.ZetaHeightReflection
import Mathlib.NumberTheory.Chebyshev

/-!
# Tour 10DB / Round 26-DV — A6 + A1 : l'obstruction de pôle, et la chaîne de Chebyshev

Ce module est le produit d'une **ingénierie inverse** partant de la fin connue de la
démonstration et remontant jusqu'au pont manquant. Il n'invente aucun objet : chaque
maillon est un objet déjà présent dans le dépôt.

## La chaîne, écrite à l'envers

```text
[E5]  borne UNILATÉRALE Re ρ ≤ 1/2  +  équation fonctionnelle   ⇒  Re ρ = 1/2
      reflection_oneSided_forces_critical (DU) · riemannZeta_zetaReflect_eq_zero   COMPILÉ

[E4]  il suffit donc d'interdire un zéro strictement à droite de θ

[E3]  un zéro EST un pôle de −ζ'/ζ, avec résidu exact −m(ρ), m(ρ) ≥ 1
      tendsto_mul_neg_logDeriv_riemannZeta_zero · zetaZeroMultiplicity_pos      COMPILÉ

[E2]  LA FORCE : un pôle ne peut pas être borné.
      ‖f‖ ≤ C près de ρ  ⇒  ‖(w−ρ)f(w)‖ ≤ ‖w−ρ‖·C → 0,  or la limite vaut −m ≠ 0.
      logDerivBoundedNear_forces_ne_zero                                    COMPILÉ ICI

[E1]  objet   : M_E(s) = ∫₁^∞ E(x) x^(−s−1) dx,   E = ψ − id   (erreur de Chebyshev)
      règle   : −ζ'/ζ(s) = s/(s−1) + s·M_E(s)                             OUVERT (E1b)
      condition: |E(x)| ≤ C x^θ  ⇒  |E(x)x^(−s−1)| ≤ C x^(θ−σ−1)          COMPILÉ ICI
                 intégrable pour σ > θ  ⇒  M_E borné                       OUVERT (E1c)

[E0]  SOURCE : ChebyshevErrorExponent θ — un énoncé sur les PREMIERS,
      qui ne mentionne ni zéro, ni γ, ni Re ρ.
```

## Ce qui est nouveau ici

`logDerivBoundedNear_forces_ne_zero` est **la force** que le programme cherchait depuis le
Tour 10CX. Ce n'est ni une identité de plus, ni un détecteur : c'est une **incompatibilité
entre une limite et une borne**. C'est exactement le type de flèche — une INÉGALITÉ — que
la fracture d'abscisse autorisait à traverser la bande.

Elle est **inconditionnelle** et ne mentionne ni `Re ρ`, ni `d`, ni la ligne critique.

## Les deux ingrédients de LOCK-H, consommés séparément

```text
produit eulérien        E1b, via  -logDeriv riemannZeta s = LSeries ↗Λ s   (ZetaLogDerivVonMangoldt)
équation fonctionnelle  E5,  via  riemannZeta_zetaReflect_eq_zero          (ZetaHeightReflection)
```

## Gates

```text
G1  aucun objet matriciel, aucune grammaire : la route n'utilise pas la tour.
G2  E0 ne mentionne aucune hauteur : la phase γ reste entièrement libre.
G5  E0 porte sur ψ sur l'axe réel ; pour θ < 1 il est strictement plus faible que RH,
    et la route est GRADUELLE : tout θ donne |Re ρ − 1/2| ≤ θ − 1/2.
G6  premier théorème consommant « ρ est un vrai zéro » : zetaZeroMultiplicity_pos.
G8  0 sorry, 0 admit, aucun axiome nouveau.
```

## Classification

```text
logDerivBoundedNear_forces_ne_zero          THEOREM_CONSTRAINT   inconditionnel   ← LA FORCE
logDerivBoundedRightOf_forces_re_le         THEOREM_CONSTRAINT   inconditionnel
chebyshevError_mellin_majorant              IDENTITY_LEMMA       inconditionnel
chebyshevHalf_forces_critical_line          THEOREM_CONSTRAINT   conditionnel à E1b/E1c
chebyshev_bounds_defect                     THEOREM_CONSTRAINT   route graduelle
ChebyshevExponentGivesLogDerivBound         PONT OUVERT, nommé, prouvé nulle part
rh_claimed = false
```
-/

open Complex Filter Topology

noncomputable section

namespace RhGap

/-! ## §1 — LA FORCE : un pôle ne peut pas être borné -/

/-- **`−ζ'/ζ` est bornée sur un voisinage épointé de `ρ`.**

Aucune valeur n'est imposée, aucune mention de `Re ρ` : c'est une borne locale. -/
def LogDerivBoundedNear (ρ : ℂ) : Prop :=
  ∃ C r : ℝ, 0 < r ∧ ∀ w : ℂ, w ≠ ρ → ‖w - ρ‖ < r → ‖-logDeriv riemannZeta w‖ ≤ C

/-- Si `−ζ'/ζ` est bornée près de `ρ`, alors `(w−ρ)·(−ζ'/ζ)(w) → 0`. -/
theorem tendsto_mul_of_boundedNear {ρ : ℂ} (h : LogDerivBoundedNear ρ) :
    Tendsto (fun w => (w - ρ) * (-logDeriv riemannZeta w)) (𝓝[≠] ρ) (𝓝 0) := by
  obtain ⟨C, r, hr, hb⟩ := h
  refine squeeze_zero_norm' (a := fun w : ℂ => ‖w - ρ‖ * |C|) ?_ ?_
  · -- majoration ‖(w−ρ)f(w)‖ ≤ ‖w−ρ‖ · |C|, valable sur la boule épointée
    have hball : ∀ᶠ w in 𝓝[≠] ρ, ‖w - ρ‖ < r := by
      have hb0 : ∀ᶠ w in 𝓝 ρ, ‖w - ρ‖ < r := by
        filter_upwards [Metric.ball_mem_nhds ρ hr] with w hw
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      exact hb0.filter_mono nhdsWithin_le_nhds
    filter_upwards [hball, self_mem_nhdsWithin] with w hw hwne
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (le_trans (hb w hwne hw) (le_abs_self C)) (norm_nonneg _)
  · -- et ‖w−ρ‖ · |C| → 0
    have h0 : Tendsto (fun w : ℂ => ‖w - ρ‖) (𝓝[≠] ρ) (𝓝 0) := by
      have hc : Tendsto (fun w : ℂ => ‖w - ρ‖) (𝓝 ρ) (𝓝 0) :=
        (continuous_norm.comp (continuous_id.sub continuous_const)).tendsto' ρ 0 (by simp)
      exact hc.mono_left nhdsWithin_le_nhds
    simpa using h0.mul_const |C|

/-- **LA FORCE — une borne locale interdit le zéro.**

Si `−ζ'/ζ` est bornée sur un voisinage épointé de `ρ`, alors `ρ` n'est pas un zéro de `ζ`.

La preuve confronte deux limites de la MÊME fonction sur `𝓝[≠] ρ` :

```text
borne locale                  ⇒  (w−ρ)·(−ζ'/ζ)(w) → 0
ρ zéro, multiplicité m ≥ 1    ⇒  (w−ρ)·(−ζ'/ζ)(w) → −m ≠ 0
```

C'est une **incompatibilité entre une limite et une borne** — ni une identité, ni un
détecteur. L'énoncé est inconditionnel et ne mentionne ni `Re ρ`, ni `d`, ni la ligne
critique. C'est la flèche de type INÉGALITÉ que le Tour 10CX avait nommée comme manquante. -/
theorem logDerivBoundedNear_forces_ne_zero {ρ : ℂ} (h : LogDerivBoundedNear ρ) :
    riemannZeta ρ ≠ 0 := by
  intro hρ
  have hpole := tendsto_mul_neg_logDeriv_riemannZeta_zero hρ
  have hzero := tendsto_mul_of_boundedNear h
  have heq : (-(zetaZeroMultiplicity ρ : ℂ)) = 0 := tendsto_nhds_unique hpole hzero
  rw [neg_eq_zero] at heq
  have hm : zetaZeroMultiplicity ρ = 0 := by exact_mod_cast heq
  have hpos := zetaZeroMultiplicity_pos hρ
  omega

/-! ## §2 — De la borne à droite de `θ` à la majoration des parties réelles -/

/-- **`−ζ'/ζ` est bornée localement en tout point strictement à droite de `θ`**, hors du
pôle `s = 1`. C'est ce que fournit une majoration de l'erreur de Chebyshev d'exposant `θ`
via l'identité de Mellin. -/
def LogDerivBoundedRightOf (θ : ℝ) : Prop :=
  ∀ ρ : ℂ, θ < ρ.re → ρ ≠ 1 → LogDerivBoundedNear ρ

/-- **Pas de zéro à droite de `θ`.** Assemblage direct de la force. -/
theorem logDerivBoundedRightOf_forces_re_le {θ : ℝ} (h : LogDerivBoundedRightOf θ)
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) (h1 : ρ ≠ 1) : ρ.re ≤ θ := by
  by_contra hc
  push_neg at hc
  exact logDerivBoundedNear_forces_ne_zero (h ρ hc h1) hρ

/-! ## §3 — L'objet de Mellin et la condition de Chebyshev -/

/-- **L'erreur de Chebyshev.** Objet purement premier : aucune mention de zéro. -/
def chebyshevError (x : ℝ) : ℝ := Chebyshev.psi x - x

/-- **La SOURCE, E0.** Un exposant de majoration pour l'erreur de Chebyshev.

L'énoncé porte sur `ψ` le long de l'axe réel. Il ne mentionne ni zéro, ni hauteur `γ`, ni
`Re ρ` : la gate G2 est passée par construction. -/
def ChebyshevErrorExponent (θ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |chebyshevError x| ≤ C * x ^ θ

/-- **E1a — le majorant intégrable, compilé.**

L'intégrande de Mellin de l'erreur est dominée par `C x^(θ−σ−1)`, dont l'intégrale sur
`[1,∞)` converge dès que `σ > θ`. C'est la raison analytique exacte pour laquelle un
exposant de Chebyshev produit une fonction bornée à droite de `θ`. -/
theorem chebyshevError_mellin_majorant {θ C : ℝ}
    (hC : ∀ x : ℝ, 1 ≤ x → |chebyshevError x| ≤ C * x ^ θ)
    (s : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖((chebyshevError x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤ C * x ^ (θ - s.re - 1) := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  have hnorm : ‖(x : ℂ) ^ (-s - 1)‖ = x ^ (-s.re - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    congr 1
  rw [norm_mul, hnorm, Complex.norm_real, Real.norm_eq_abs]
  have h1 := hC x hx
  have h2 : (0 : ℝ) < x ^ (-s.re - 1) := Real.rpow_pos_of_pos hx0 _
  have hcomb : x ^ θ * x ^ (-s.re - 1) = x ^ (θ - s.re - 1) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  calc |chebyshevError x| * x ^ (-s.re - 1)
      ≤ (C * x ^ θ) * x ^ (-s.re - 1) := mul_le_mul_of_nonneg_right h1 h2.le
    _ = C * x ^ (θ - s.re - 1) := by rw [mul_assoc, hcomb]

/-! ## §4 — LE PONT MANQUANT, nommé et isolé -/

/-- **LE SEUL MAILLON OUVERT (E1b + E1c).**

Un exposant de majoration de l'erreur de Chebyshev produit une borne locale de `−ζ'/ζ` à
droite de `θ`. Sa preuve consommerait :

```text
E1b  l'identité de Mellin      −ζ'/ζ(s) = s/(s−1) + s·M_E(s)   sur Re s > 1
     (le dépôt possède déjà  -logDeriv riemannZeta s = LSeries ↗Λ s  — le PRODUIT EULÉRIEN)
E1c  la convergence absolue de M_E pour Re s > θ  (majorant compilé ci-dessus)
     puis le prolongement analytique et l'unicité.
```

Cette proposition n'est prouvée NULLE PART dans le dépôt, et n'est supposée nulle part
ailleurs. Elle est isolée ici pour que la charge scientifique restante soit exactement
visible. -/
def ChebyshevExponentGivesLogDerivBound (θ : ℝ) : Prop :=
  ChebyshevErrorExponent θ → LogDerivBoundedRightOf θ

/-! ## §5 — A6 + A1 : la clôture, conditionnelle au seul pont -/

/-- **La route GRADUELLE.** Tout exposant `θ` majore le défaut, sans être terminal.

Un progrès sur `θ` est donc un progrès mesurable sur `d` : la route n'est pas
tout-ou-rien. -/
theorem chebyshev_bounds_defect {θ : ℝ} (hbridge : ChebyshevExponentGivesLogDerivBound θ)
    (hsrc : ChebyshevErrorExponent θ) {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hre : 0 < ρ.re)
    (h1 : ρ ≠ 1) (h1' : (1 : ℂ) - ρ ≠ 1) : |ρ.re - 1 / 2| ≤ θ - 1 / 2 := by
  have hb := hbridge hsrc
  have hup : ρ.re ≤ θ := logDerivBoundedRightOf_forces_re_le hb hρ h1
  have hrefl : riemannZeta (1 - ρ) = 0 := riemannZeta_zetaReflect_eq_zero hρ hre
  have hlow : (1 - ρ).re ≤ θ := logDerivBoundedRightOf_forces_re_le hb hrefl h1'
  simp only [Complex.sub_re, Complex.one_re] at hlow
  rw [abs_le]
  constructor <;> linarith

/-- **A6 + A1 — LA CLÔTURE.**

Un exposant de Chebyshev `θ = 1/2`, plus le pont, plus l'équation fonctionnelle, donne la
ligne critique. La borne consommée est **unilatérale** : l'équation fonctionnelle fournit
l'autre côté. -/
theorem chebyshevHalf_forces_critical_line
    (hbridge : ChebyshevExponentGivesLogDerivBound (1 / 2))
    (hsrc : ChebyshevErrorExponent (1 / 2)) {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hre : 0 < ρ.re)
    (h1 : ρ ≠ 1) (h1' : (1 : ℂ) - ρ ≠ 1) : ρ.re = 1 / 2 := by
  have := chebyshev_bounds_defect hbridge hsrc hρ hre h1 h1'
  have h0 : |ρ.re - 1 / 2| ≤ 0 := by simpa using this
  have := abs_nonneg (ρ.re - 1 / 2)
  have : |ρ.re - 1 / 2| = 0 := le_antisymm h0 this
  have := abs_eq_zero.mp this
  linarith

end RhGap

end

section Certification

#check @RhGap.logDerivBoundedNear_forces_ne_zero
#check @RhGap.logDerivBoundedRightOf_forces_re_le
#check @RhGap.chebyshevError_mellin_majorant
#check @RhGap.chebyshev_bounds_defect
#check @RhGap.chebyshevHalf_forces_critical_line

#print axioms RhGap.tendsto_mul_of_boundedNear
#print axioms RhGap.logDerivBoundedNear_forces_ne_zero
#print axioms RhGap.logDerivBoundedRightOf_forces_re_le
#print axioms RhGap.chebyshevError_mellin_majorant
#print axioms RhGap.chebyshev_bounds_defect
#print axioms RhGap.chebyshevHalf_forces_critical_line

end Certification
