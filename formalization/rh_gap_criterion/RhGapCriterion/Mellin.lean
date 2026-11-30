/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.Basic

open Finset BigOperators

namespace RhGap

/-!
# Round 12 — voie de Mellin directe

La rigidité locale du canal de Chebyshev peut être transportée de `θ` vers `ψ`, puis utilisée
pour établir la convergence du transformé de Mellin dans `Re s > 1/2`. La partie analytique
complexe complète (convergence uniforme sur compacts et identité avec `ζ'/ζ`) reste documentée
au niveau papier ; ce fichier formalise les maillons réels et logiques réutilisables sans
introduire d'axiome analytique ad hoc.
-/

/-- Croissance polynomiale sur l'échelle logarithmique. -/
def PolynomialGrowth (R : ℝ → ℝ) (k : ℕ) : Prop :=
  ∃ C > 0, ∀ U ≥ 0, R U ≤ C * (1 + U) ^ k

/-- **Stabilité de la sous-exponentialité sous une correction polynomiale.**
Si `E` est sous-exponentielle, `R` est polynomialement bornée, et
`H ≤ 2E + 2R`, alors `H` est sous-exponentielle.

Application arithmétique : avec `Qθ = x-θ(x)`, `Qψ = x-ψ(x)` et
`D = ψ-θ`, l'inégalité `(Qψ)^2 ≤ 2(Qθ)^2 + 2D^2` transporte la rigidité
locale de `θ` vers `ψ` dès que l'énergie de `D` est poly-logarithmique. -/
theorem subexponential_of_le_two_add_polynomial
    (E R H : ℝ → ℝ) (k : ℕ)
    (hE : Subexponential E)
    (hR : PolynomialGrowth R k)
    (hH : ∀ U ≥ 0, H U ≤ 2 * E U + 2 * R U) :
    Subexponential H := by
  intro ε hε
  obtain ⟨CE, hCE, hEb⟩ := hE ε hε
  obtain ⟨CR, hCR, hRb⟩ := hR
  obtain ⟨CP, hCP, hPb⟩ := polynomial_le_exponential k hε
  refine ⟨2 * CE + 2 * CR * CP, by positivity, ?_⟩
  intro U hU
  have hE2 : 2 * E U ≤ 2 * (CE * Real.exp (ε * U)) :=
    mul_le_mul_of_nonneg_left (hEb U hU) (by norm_num)
  have hRpoly : R U ≤ CR * (1 + U) ^ k := hRb U hU
  have hRexp : CR * (1 + U) ^ k ≤ CR * (CP * Real.exp (ε * U)) :=
    mul_le_mul_of_nonneg_left (hPb U hU) hCR.le
  have hR2 : 2 * R U ≤ 2 * (CR * (CP * Real.exp (ε * U))) :=
    mul_le_mul_of_nonneg_left (le_trans hRpoly hRexp) (by norm_num)
  calc
    H U ≤ 2 * E U + 2 * R U := hH U hU
    _ ≤ 2 * (CE * Real.exp (ε * U)) +
        2 * (CR * (CP * Real.exp (ε * U))) := add_le_add hE2 hR2
    _ = (2 * CE + 2 * CR * CP) * Real.exp (ε * U) := by ring

/-- **Pont critique ponctuel `Q → énergie locale` (`β=1/2`).**
Sur un intervalle positif `[a,b]`, si `|Q(t)| ≤ M·√t·L`, alors

`∫_a^b Q(t)^2/t^2 dt ≤ M^2 L^2 log(b/a)`.

C'est le cas logarithmique manquant du dictionnaire d'exposants. En prenant
`a=X/r`, `b=X` et `L=(log X)^k`, on obtient directement l'énergie locale
poly-logarithmique requise avant `critical_polylog_implies_subexponential`. -/
theorem critical_pointwise_bound_to_local_energy
    (Q : ℝ → ℝ) (M L a b : ℝ)
    (hab : a ≤ b) (ha : 0 < a)
    (hbound : ∀ t ∈ Set.Icc a b, |Q t| ≤ M * Real.sqrt t * L)
    (hQint : IntervalIntegrable (fun t => (Q t) ^ 2 / t ^ 2)
      MeasureTheory.volume a b) :
    (∫ t in a..b, (Q t) ^ 2 / t ^ 2)
      ≤ M ^ 2 * L ^ 2 * Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hinv : IntervalIntegrable (fun t : ℝ => 1 / t)
      MeasureTheory.volume a b := by
    apply intervalIntegral.intervalIntegrable_one_div
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      exact ne_of_gt (lt_of_lt_of_le ha ht.1)
    · exact continuousOn_id
  have hgint : IntervalIntegrable (fun t : ℝ => M ^ 2 * L ^ 2 * (1 / t))
      MeasureTheory.volume a b := hinv.const_mul _
  have hpt : ∀ t ∈ Set.Icc a b,
      (Q t) ^ 2 / t ^ 2 ≤ M ^ 2 * L ^ 2 * (1 / t) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have htne : t ≠ 0 := ne_of_gt htpos
    have hbt := hbound t ht
    have hsqrt : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt htpos.le
    have hnum0 : (Q t) ^ 2 ≤ (M * Real.sqrt t * L) ^ 2 := by
      have hmm := mul_self_le_mul_self (abs_nonneg (Q t)) hbt
      rw [← pow_two, ← pow_two, sq_abs] at hmm
      exact hmm
    have hnum : (Q t) ^ 2 ≤ M ^ 2 * L ^ 2 * t := by
      have hexp : (M * Real.sqrt t * L) ^ 2 = M ^ 2 * L ^ 2 * t := by
        rw [mul_pow, mul_pow, hsqrt]
        ring
      rwa [hexp] at hnum0
    calc
      (Q t) ^ 2 / t ^ 2 ≤ (M ^ 2 * L ^ 2 * t) / t ^ 2 :=
        div_le_div_of_nonneg_right hnum (sq_nonneg t)
      _ = M ^ 2 * L ^ 2 * (1 / t) := by
        field_simp [htne]
  calc
    (∫ t in a..b, (Q t) ^ 2 / t ^ 2)
        ≤ ∫ t in a..b, M ^ 2 * L ^ 2 * (1 / t) :=
      intervalIntegral.integral_mono_on hab hQint hgint hpt
    _ = M ^ 2 * L ^ 2 * ∫ t in a..b, (1 / t) :=
      intervalIntegral.integral_const_mul _ _
    _ = M ^ 2 * L ^ 2 * Real.log (b / a) := by
      rw [integral_one_div_of_pos ha hb]

/-- Pour toute abscisse `σ > 1/2`, il existe un exposant local admissible
`0 < ε < 2σ-1`. C'est le choix qui rend sommable le majorant géométrique
des blocs de Mellin obtenu par Cauchy–Schwarz. -/
theorem exists_admissible_mellin_epsilon (σ : ℝ) (hσ : 1 / 2 < σ) :
    ∃ ε > 0, ε < 2 * σ - 1 := by
  refine ⟨σ - 1 / 2, by linarith, by linarith⟩

/-- **Exposant de décroissance des blocs de Mellin.**
Sous `ε < 2σ-1`, le produit des deux facteurs de Cauchy–Schwarz a le taux
`(ε + 1 - 2σ)/2 < 0`. -/
theorem mellin_block_exponent_negative (σ ε : ℝ)
    (hε : ε < 2 * σ - 1) :
    (ε + 1 - 2 * σ) / 2 < 0 := by
  linarith

/-- **Seuil quantitatif énergie → demi-plan sans zéro.**
Un taux d'énergie `a` donne un majorant de blocs de Mellin décroissant exactement
lorsque `σ > (a+1)/2`. Ce théorème formalise l'équivalence algébrique entre
le signe de l'exposant de blocs et le seuil d'abscisse. -/
theorem mellin_block_decay_iff_zero_free_threshold (a σ : ℝ) :
    (a + 1 - 2 * σ) / 2 < 0 ↔ (a + 1) / 2 < σ := by
  constructor <;> intro h <;> linarith

/-- Un gain strict `δ>0` sur le seuil `σ=(a+1)/2` produit une marge de
décroissance exactement égale à `-δ` pour les blocs de Mellin. -/
theorem mellin_threshold_margin (a δ : ℝ) (hδ : 0 < δ) :
    (a + 1 - 2 * ((a + 1) / 2 + δ)) / 2 = -δ := by
  ring

/-- Propriété abstraite fournie par le théorème analytique de Mellin : la
rigidité locale exclut tout zéro à droite de la ligne critique. -/
def MellinRightZeroExclusion (Z : Set ℂ) (E : ℝ → ℝ) : Prop :=
  Subexponential E → ∀ ρ ∈ Z, ρ.re ≤ 1 / 2

/-- **Assemblage terminal de la voie de Mellin.**
La continuation de Mellin issue de la rigidité donne l'exclusion unilatérale ;
la symétrie fonctionnelle force ensuite exactement `Re ρ = 1/2`.

Contrairement à `theoremF_RH_from_T_spectral_rigidity`, cette chaîne ne requiert
pas le paramètre séparé `hforce`. -/
theorem theoremG_RH_from_mellin_rigidity (Z : Set ℂ) (E : ℝ → ℝ)
    (hmellin : MellinRightZeroExclusion Z E)
    (hrigid : Subexponential E)
    (hsym : ∀ ρ ∈ Z, (1 - ρ) ∈ Z) :
    ∀ ρ ∈ Z, ρ.re = 1 / 2 :=
  functional_symmetry_forces_half Z hsym (hmellin hrigid)

end RhGap

#print axioms RhGap.subexponential_of_le_two_add_polynomial
#print axioms RhGap.critical_pointwise_bound_to_local_energy
#print axioms RhGap.exists_admissible_mellin_epsilon
#print axioms RhGap.mellin_block_exponent_negative
#print axioms RhGap.mellin_block_decay_iff_zero_free_threshold
#print axioms RhGap.mellin_threshold_margin
#print axioms RhGap.theoremG_RH_from_mellin_rigidity
