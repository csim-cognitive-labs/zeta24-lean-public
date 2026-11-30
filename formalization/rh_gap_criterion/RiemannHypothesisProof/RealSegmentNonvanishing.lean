/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
# Petit lemme réel orthogonal — réduction EXACTE à une borne finie et élémentaire

Autorité : `docs/RH_STRATEGIE_MATHEMATIQUE.md` §18. Ce fait est **orthogonal** au cœur
sémantique : il ne concerne pas la position radiale des vrais zéros non triviaux mais la
seule exclusion du segment réel ouvert `(0,1)`, nécessaire au pont vers l'énoncé de Mathlib.

Mathlib v4.31.0 ne contient ni la fonction eta de Dirichlet, ni un énoncé de signe de zêta sur
`(0,1)` (vérifié par recherche exhaustive sur `riemannZeta` dans `Mathlib/`). Ce fichier fait
donc la seule chose scientifiquement honnête : il **réduit** le lemme à une inégalité
numérique finie et complètement élémentaire portant sur `completedRiemannZeta₀`, sans axiome
et sans `sorry`.

Contenu de la réduction :

```text
si   ||Lambda_0(x)|| < 4  pour tout x reel dans (0,1)
alors zeta n'a aucun zero reel dans (0,1).
```

La constante `4` est exactement `min_{0<x<1} (1/x + 1/(1-x))`, atteint en `x = 1/2`. La borne
réelle du membre de gauche est de l'ordre de `0.3`, donc la marge est très large : la
réduction ne perd rien.
-/
import RiemannHypothesisProof.CriticalStripConfinement
import RiemannHypothesisProof.CompletedZetaZeroBound

namespace RiemannHypothesisProof

open Complex

/-- Le minimum de `1/x + 1/(1-x)` sur l'intervalle ouvert `(0,1)` vaut `4`. -/
theorem four_le_one_div_add_one_div_one_sub {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    4 ≤ 1 / x + 1 / (1 - x) := by
  have h1x : 0 < 1 - x := by linarith
  rw [div_add_div _ _ (ne_of_gt h0) (ne_of_gt h1x), le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * x - 1)]

/-- **Réduction du lemme réel orthogonal à une borne finie.**

Si la fonction entière `completedRiemannZeta₀` reste de module `< 4` sur le segment réel
ouvert `(0,1)`, alors zêta ne s'annule en aucun point de ce segment.

Preuve : en un tel zéro, `Gammaℝ` ne s'annule pas (partie réelle positive), donc la fonction
complétée s'annule ; l'équation `Λ = Λ₀ - 1/s - 1/(1-s)` force alors
`Λ₀(x) = 1/x + 1/(1-x) ≥ 4`, en contradiction avec la borne. -/
theorem noRealZetaZeroInOpenUnitSegment_of_completedZeta₀_norm_lt_four
    (hbound : ∀ x : ℝ, 0 < x → x < 1 → ‖completedRiemannZeta₀ (x : ℂ)‖ < 4) :
    NoRealZetaZeroInOpenUnitSegment := by
  intro s hzero h0 h1 him
  have hsr : s = ((s.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  set x : ℝ := s.re with hx
  have hx0 : 0 < x := h0
  have hx1 : x < 1 := h1
  have hsne : s ≠ 0 := by
    intro hc
    have hxz : x = 0 := by rw [hx, hc]; simp
    linarith
  have hGamma : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos h0
  have hdiv : completedRiemannZeta s / Gammaℝ s = 0 := by
    rw [← riemannZeta_def_of_ne_zero hsne]; exact hzero
  have hLambda : completedRiemannZeta s = 0 := by
    rcases div_eq_zero_iff.mp hdiv with h | h
    · exact h
    · exact absurd h hGamma
  have hkey : completedRiemannZeta₀ s = 1 / s + 1 / (1 - s) := by
    have h := completedRiemannZeta_eq s
    rw [hLambda] at h
    linear_combination -h
  have hRHS : (1 : ℂ) / s + 1 / (1 - s) = (((1 / x + 1 / (1 - x) : ℝ)) : ℂ) := by
    rw [hsr]; push_cast; ring
  rw [hRHS] at hkey
  have hnorm : ‖completedRiemannZeta₀ s‖ = |1 / x + 1 / (1 - x)| := by
    rw [hkey, Complex.norm_real, Real.norm_eq_abs]
  have hge : (4 : ℝ) ≤ |1 / x + 1 / (1 - x)| :=
    le_trans (four_le_one_div_add_one_div_one_sub hx0 hx1) (le_abs_self _)
  have hlt : ‖completedRiemannZeta₀ s‖ < 4 := by
    rw [hsr]; exact hbound x hx0 hx1
  rw [hnorm] at hlt
  linarith

/-- **THÉORÈME — zêta n'a aucun zéro réel dans le segment ouvert `(0,1)`.**

Le petit lemme classique orthogonal de `RH_STRATEGIE_MATHEMATIQUE.md` §18 n'est donc plus une
proposition libre : il est démontré ici, sans axiome, en composant la réduction ci-dessus avec
la borne finie `norm_completedRiemannZeta₀_lt_four`.

Ce fait est absent de Mathlib v4.31.0. Il est orthogonal au cœur sémantique de la
démonstration : il ne dit rien sur la position radiale des vrais zéros non triviaux. -/
theorem noRealZetaZeroInOpenUnitSegment : NoRealZetaZeroInOpenUnitSegment :=
  noRealZetaZeroInOpenUnitSegment_of_completedZeta₀_norm_lt_four
    fun _ hx0 hx1 => norm_completedRiemannZeta₀_lt_four hx0 hx1

end RiemannHypothesisProof
