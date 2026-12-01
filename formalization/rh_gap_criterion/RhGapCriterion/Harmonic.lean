/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.Basic

open Finset BigOperators

namespace RhGap

/-!
# Round 12 — correcteur harmonique et critère de Cayley

Ce fichier formalise les identités algébriques exactes du correcteur
`H = Q/x + B/2`, où le saut `Q ↦ Q-l` à un premier de logarithme `l`
est compensé par `B ↦ B + 2l/x`.
-/

/-- **Compensation exacte d'un saut premier.**
Le correcteur `H = q/p + B/2` est invariant lorsque
`q ↦ q-l` et `B ↦ B+2l/p`. -/
theorem harmonic_prime_jump_cancellation
    (q B l p : ℝ) (hp : p ≠ 0) :
    (q - l) / p + (B + 2 * l / p) / 2 = q / p + B / 2 := by
  field_simp [hp]
  ring

/-- **Identité algébrique du flux d'énergie.**
Si le canal transformé vaut `h-f`, alors la différence de ses carrés
avec le canal initial est `h²-2hf`, dérivée exacte du stockage de bord. -/
theorem harmonic_flux_square_identity (h f : ℝ) :
    (h - f) ^ 2 - f ^ 2 = h ^ 2 - 2 * h * f := by
  ring

/-- **Cascade exacte des énergies de blocs.**
Si chaque bloc satisfait
`Eout n + boundary n = Ein n + boundary (n+1)`, alors la somme sur les
`N` premiers blocs télescope : toute l'énergie de frontière interne disparaît.
L'unique obstruction globale est portée par les deux frontières extrêmes. -/
theorem harmonic_block_energy_cascade
    (Ein Eout boundary : ℕ → ℝ)
    (hblock : ∀ n, Eout n + boundary n = Ein n + boundary (n + 1)) :
    ∀ N : ℕ,
      (∑ n ∈ range N, Eout n) + boundary 0 =
        (∑ n ∈ range N, Ein n) + boundary N := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
      rw [sum_range_succ, sum_range_succ]
      have hN := hblock N
      linarith

/-- **Fermeture abstraite de la rigidité par sortie + stockage de bord.**
Si l'énergie transformée et le stockage de bord sont sous-exponentiels,
et si l'identité de flux donne `Ein ≤ Eout + boundary`, alors l'énergie
d'entrée est elle aussi sous-exponentielle.

Application : `Ein` est l'énergie locale de `Q`, `Eout` celle du canal
harmonique, et `boundary` le terme positif `W(A)` restant après le flux. -/
theorem subexponential_of_harmonic_output_and_boundary
    (Ein Eout boundary : ℝ → ℝ)
    (hOut : Subexponential Eout)
    (hBoundary : Subexponential boundary)
    (hFlux : ∀ U ≥ 0, Ein U ≤ Eout U + boundary U) :
    Subexponential Ein := by
  intro ε hε
  obtain ⟨Cout, hCout, hOutBound⟩ := hOut ε hε
  obtain ⟨Cb, hCb, hBoundaryBound⟩ := hBoundary ε hε
  refine ⟨Cout + Cb, add_pos hCout hCb, ?_⟩
  intro U hU
  calc
    Ein U ≤ Eout U + boundary U := hFlux U hU
    _ ≤ Cout * Real.exp (ε * U) + Cb * Real.exp (ε * U) :=
      add_le_add (hOutBound U hU) (hBoundaryBound U hU)
    _ = (Cout + Cb) * Real.exp (ε * U) := by ring

/-- **Différence exacte des modules carrés de Cayley.**
Pour `ρ=σ+iγ`, le numérateur et le dénominateur du multiplicateur
`-ρ/(ρ-1)` satisfont
`|ρ|²-|ρ-1|² = 2σ-1`. -/
theorem cayley_norm_sq_difference (σ γ : ℝ) :
    (σ ^ 2 + γ ^ 2) - ((σ - 1) ^ 2 + γ ^ 2) = 2 * σ - 1 := by
  ring

/-- Le multiplicateur de Cayley est expansif exactement à droite de la
ligne critique, exprimé sans division par comparaison des modules carrés. -/
theorem cayley_expansive_iff_right_of_half (σ γ : ℝ) :
    (σ - 1) ^ 2 + γ ^ 2 < σ ^ 2 + γ ^ 2 ↔ 1 / 2 < σ := by
  constructor <;> intro h <;> nlinarith

/-- Le multiplicateur de Cayley est isométrique exactement sur la ligne
critique. -/
theorem cayley_unit_iff_on_half (σ γ : ℝ) :
    σ ^ 2 + γ ^ 2 = (σ - 1) ^ 2 + γ ^ 2 ↔ σ = 1 / 2 := by
  constructor <;> intro h <;> nlinarith

/-- Le multiplicateur de Cayley est contractif exactement à gauche de la
ligne critique. -/
theorem cayley_contracting_iff_left_of_half (σ γ : ℝ) :
    σ ^ 2 + γ ^ 2 < (σ - 1) ^ 2 + γ ^ 2 ↔ σ < 1 / 2 := by
  constructor <;> intro h <;> nlinarith

end RhGap

#print axioms RhGap.harmonic_prime_jump_cancellation
#print axioms RhGap.harmonic_flux_square_identity
#print axioms RhGap.harmonic_block_energy_cascade
#print axioms RhGap.subexponential_of_harmonic_output_and_boundary
#print axioms RhGap.cayley_norm_sq_difference
#print axioms RhGap.cayley_expansive_iff_right_of_half
#print axioms RhGap.cayley_unit_iff_on_half
#print axioms RhGap.cayley_contracting_iff_left_of_half
