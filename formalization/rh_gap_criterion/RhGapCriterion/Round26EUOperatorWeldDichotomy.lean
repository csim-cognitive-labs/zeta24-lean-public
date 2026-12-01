/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26ESOrientedPrincipalPartGeneric
import RhGapCriterion.Round26ELPrimeHeightCrossOperatorFiber
import RhGapCriterion.Round26ENGrammarTowerZeroFidelityObject

/-!
# Tour 26-EU — le weld à FACTEUR COMMUN entre le principal-part orienté et l'opérateur

`Round26ES` a prouvé (`orientedPair_meromorphicTrailingCoeffAt_eq`) que, SI `F15`, `F51` forment
une paire orientée (`IsOrientedContinuationPair`) et SI `F51` a un pôle en un point `z` du demi-
plan droit ouvert, ALORS `F15` et `F51` partagent le MÊME coefficient dominant méromorphe en `z`
— un fait purement analytique, sans aucune hypothèse sur `z` au-delà de `0 < Re z`.

Ce module pose la question suivante, comme PRÉDICAT jamais affirmé habité : ET SI, en outre, ces
deux coefficients dominants étaient chacun un MULTIPLE SCALAIRE COMMUN (même `A ≠ 0`) des deux
entrées hors-diagonale de `TrueZeroReflectedCrossOperator z` ? C'est `CommonFactorWeldAt`. Le
théorème central (U2) montre qu'un tel weld, combiné à `orientedPair_meromorphicTrailingCoeffAt_eq`
et à `orientedFidelity_at_rho_iff_critical` (Round26EN), force IMMÉDIATEMENT `z.re = 1/2` — sans
jamais supposer `RiemannHypothesis`, `orientedFidelitySurface`, ni la normalité de l'opérateur.

U3 en tire la contraposée : un tel weld ne peut PAS exister en un zéro hypothétique strictement
à droite de la ligne critique. U4 assemble U2 en une fermeture globale de RH, CONDITIONNELLE à
l'existence du weld en chaque zéro non trivial (jamais affirmée ici).

U5 délimite exactement ce que le facteur COMMUN apporte : avec deux facteurs `A15`, `A51`
INDÉPENDANTS, la même forme de weld est toujours satisfaisable (dès que les deux entrées de
l'opérateur sont non nulles, ce qui est prouvé inconditionnellement à partir de la forme radiale
concrète de `Round26EL`) — donc sans aucun contenu discriminant. C'est la COMMUNAUTÉ du facteur,
et elle seule, qui porte toute la force de U2/U3/U4.

## Scope discipline

`CommonFactorWeldAt` est une DÉFINITION ; aucune habitation n'est affirmée ni prouvée nulle part
dans ce module. `RIEMANN_HYPOTHESIS_PROVED` reste `false`. `Re z = 1/2` n'est jamais assumé comme
hypothèse d'entrée : c'est exactement la conclusion de U2/U4, sous l'hypothèse du weld.
-/

noncomputable section

namespace RhGap

/-! ## U1 — la soudure à facteur commun, comme PRÉDICAT -/

/-- Une soudure A FACTEUR COMMUN entre les deux data de Laurent orientées et les deux
entrées de l'opérateur, au point `z`.  Ceci est une DÉFINITION : aucune habitation
n'est affirmée nulle part dans ce module. -/
def CommonFactorWeldAt (F15 F51 : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ A : ℂ, A ≠ 0
    ∧ meromorphicTrailingCoeffAt F15 z = A * TrueZeroReflectedCrossOperator z 0 1
    ∧ meromorphicTrailingCoeffAt F51 z = A * TrueZeroReflectedCrossOperator z 1 0

/-! ## U2 — théorème central : la soudure à facteur commun donne la conclusion en une étape -/

/-- **Un weld à facteur commun force `Re z = 1/2`, en une seule étape.** Combine
`orientedPair_meromorphicTrailingCoeffAt_eq` (Round26ES) avec `mul_left_cancel₀` et
`orientedFidelity_at_rho_iff_critical` (Round26EN). -/
theorem commonFactorWeld_forces_critical
    {F15 F51 : ℂ → ℂ} (hpair : IsOrientedContinuationPair F15 F51)
    {z : ℂ} (hz : 0 < z.re)
    (hF51 : MeromorphicAt F51 z) (hpole : meromorphicOrderAt F51 z < 0)
    (hweld : CommonFactorWeldAt F15 F51 z) :
    z.re = 1 / 2 := by
  obtain ⟨A, hA, h15, h51⟩ := hweld
  have hcoeff := orientedPair_meromorphicTrailingCoeffAt_eq hpair hz hF51 hpole
  rw [h15, h51] at hcoeff
  have hop : TrueZeroReflectedCrossOperator z 0 1 = TrueZeroReflectedCrossOperator z 1 0 :=
    mul_left_cancel₀ hA hcoeff
  exact (orientedFidelity_at_rho_iff_critical z).mp hop

/-! ## U3 — corollaire : la soudure ne peut pas exister en un zéro hypothétique à droite -/

/-- **Une soudure à facteur commun ne peut pas exister strictement à droite de la ligne
critique.** Contraposée immédiate de U2. -/
theorem not_commonFactorWeld_of_re_gt_half
    {F15 F51 : ℂ → ℂ} (hpair : IsOrientedContinuationPair F15 F51)
    {z : ℂ} (hre : 1 / 2 < z.re)
    (hF51 : MeromorphicAt F51 z) (hpole : meromorphicOrderAt F51 z < 0) :
    ¬ CommonFactorWeldAt F15 F51 z := by
  intro hweld
  have hz : 0 < z.re := by linarith
  have := commonFactorWeld_forces_critical hpair hz hF51 hpole hweld
  linarith

/-! ## U4 — la soudure globale est une reformulation exacte de RH -/

/-- **Si le weld à facteur commun existe à CHAQUE zéro non trivial, RH suit.** Hypothèse
d'existence globale, jamais affirmée inhabitée ou habitée ici : purement conditionnelle. -/
theorem rh_of_commonFactorWeld_everywhere
    {F15 F51 : ℂ → ℂ} (hpair : IsOrientedContinuationPair F15 F51)
    (hmero : ∀ ρ : ℂ, IsNontrivialZetaZero ρ → MeromorphicAt F51 ρ)
    (hpole : ∀ ρ : ℂ, IsNontrivialZetaZero ρ → meromorphicOrderAt F51 ρ < 0)
    (hweld : ∀ ρ : ℂ, IsNontrivialZetaZero ρ → CommonFactorWeldAt F15 F51 ρ) :
    RiemannHypothesis := by
  intro ρ hzero htriv hne1
  have hnz : IsNontrivialZetaZero ρ := ⟨hzero, htriv, hne1⟩
  have hz : 0 < ρ.re := (isNontrivialZetaZero_re_mem_Ioo hnz).1
  exact commonFactorWeld_forces_critical hpair hz (hmero ρ hnz) (hpole ρ hnz) (hweld ρ hnz)

/-! ## U5 — contraste : une soudure à deux facteurs distincts est toujours satisfaisable -/

/-- **Les deux entrées hors-diagonale de l'opérateur ne s'annulent jamais.** Conséquence
inconditionnelle de la forme radiale concrète
`trueZeroReflectedCrossOperator_eq_radial_matrix_concrete` (Round26EL) : chaque entrée est le
cast d'une puissance réelle stricte de `11/5 > 0`, donc strictement positive, donc non nulle. -/
theorem trueZeroReflectedCrossOperator_offdiag_ne_zero (z : ℂ) :
    TrueZeroReflectedCrossOperator z 0 1 ≠ 0
      ∧ TrueZeroReflectedCrossOperator z 1 0 ≠ 0 := by
  rw [trueZeroReflectedCrossOperator_eq_radial_matrix_concrete]
  constructor
  · simp only [one_div, neg_sub, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero, ne_eq,
      Complex.ofReal_eq_zero]
    exact (Real.rpow_pos_of_pos (by norm_num) _).ne'
  · simp only [one_div, neg_sub, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, ne_eq,
      Complex.ofReal_eq_zero]
    exact (Real.rpow_pos_of_pos (by norm_num) _).ne'

/-- **Avec DEUX facteurs indépendants, la soudure est toujours satisfaisable**, dès que les
deux entrées de l'opérateur sont non nulles : cela délimite exactement ce que le facteur
COMMUN de `CommonFactorWeldAt` apporte au-delà de la simple non-nullité. -/
theorem twoFactorWeld_always_satisfiable (F15 F51 : ℂ → ℂ) (z : ℂ)
    (h01 : TrueZeroReflectedCrossOperator z 0 1 ≠ 0)
    (h10 : TrueZeroReflectedCrossOperator z 1 0 ≠ 0) :
    ∃ A15 A51 : ℂ,
      meromorphicTrailingCoeffAt F15 z = A15 * TrueZeroReflectedCrossOperator z 0 1
      ∧ meromorphicTrailingCoeffAt F51 z = A51 * TrueZeroReflectedCrossOperator z 1 0 := by
  refine ⟨meromorphicTrailingCoeffAt F15 z / TrueZeroReflectedCrossOperator z 0 1,
    meromorphicTrailingCoeffAt F51 z / TrueZeroReflectedCrossOperator z 1 0, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ h01]
  · rw [div_mul_cancel₀ _ h10]

end RhGap

#check RhGap.CommonFactorWeldAt
#check RhGap.commonFactorWeld_forces_critical
#check RhGap.not_commonFactorWeld_of_re_gt_half
#check RhGap.rh_of_commonFactorWeld_everywhere
#check RhGap.trueZeroReflectedCrossOperator_offdiag_ne_zero
#check RhGap.twoFactorWeld_always_satisfiable

#print axioms RhGap.commonFactorWeld_forces_critical
#print axioms RhGap.not_commonFactorWeld_of_re_gt_half
#print axioms RhGap.rh_of_commonFactorWeld_everywhere
#print axioms RhGap.trueZeroReflectedCrossOperator_offdiag_ne_zero
#print axioms RhGap.twoFactorWeld_always_satisfiable
