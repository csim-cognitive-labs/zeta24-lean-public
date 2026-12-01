/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26DNTwistedTowerCocycle

/-!
# Tour 10CV / Round 26-DO — E1 et E2 du programme causal : caractère primitif et pas de tour

Ce module exécute les deux premières collectes de support du programme causal
(`research/tour10cv_causal_program_20260814/CAUSAL_PROGRAM.md`).

## E1 — l'ingrédient que le contrôle de Beurling ne peut pas fabriquer

Le contrôle externe (Diamond–Montgomery–Vorhauer, *Beurling primes with large oscillation*,
Math. Ann. 334 (2006)) réalise un univers avec produit eulérien et bon comptage dont les
zéros sont HORS ligne critique.  Ce que cette construction ne peut pas fabriquer, c'est un
coloriage des premiers qui soit la restriction d'un caractère complètement multiplicatif
PRIMITIF, dont la L-fonction est entière et vérifie une équation fonctionnelle de même
involution que `ζ`.

`chi3_isPrimitive` compile que le signe grammatical `σ = χ₃` est exactement un tel objet, et
`chi3_completedLFunction_one_sub` en tire l'équation fonctionnelle de Mathlib.

Portée honnête : cette pièce est de la classe R5 (symétrie).  L'audit de root cause prédit
qu'elle est NÉCESSAIRE et NON SUFFISANTE ; elle n'est ici ni présentée ni utilisée comme
terminale.

## E2 — la prédiction discriminante P1 : la grammaire choisit le PAS de la tour

`Round26DN` a compilé qu'à étage `m` FIXÉ le cocycle se factorise en
(scalaire grammatical sans `β`) × (facteur radial sans grammaire), d'où le no-go de classe.
E2 teste la prédiction P1 : la factorisation tombe quand on regarde le SUPPORT en `m`.

Compilé ici :

* `combined_floor_weight_ne_zero_iff` — l'étage `m` du canal combiné survit ssi
  `χ₃(p) = 1` ou `m` est pair ;
* `towerCharacter_mul_base` / `towerCharacter_sq_base` — le caractère de tour est
  multiplicatif en la base ;
* `inert_surviving_floor_eq_tower_over_p_sq` — sur un premier INERTE, les étages survivants
  sont exactement les puissances du caractère de tour de base `p²` : le pas de la tour
  DOUBLE ;
* `norm_inert_surviving_floor` / `inert_radial_grid_ne_split_radial_grid` — la grille
  radiale disponible est donc `p^(-2k·d)` sur un inerte contre `p^(-m·d)` sur un scindé, et
  ces deux grilles diffèrent effectivement dès que `d ≠ 0`.

C'est le premier endroit compilé du corpus où la grammaire et le rayon ne sont PAS
factorisés : la grammaire ne choisit pas seulement un signe, elle choisit l'ensemble des
rayons disponibles.  Cela ne démontre pas RH et n'est pas une clôture : c'est le résultat
de l'expérience E2, qui confirme P1 et localise le couplage hors du régime « `m` fixé » où
le no-go de DN s'applique.

Aucune hypothèse `W = 0`, `N = N₀`, absence de zéro à droite, borne du défaut ou annulation
de bord n'est utilisée.
-/

open Complex
open scoped BigOperators

noncomputable section

namespace RhGap

/-! ### E1 — `χ₃` est primitif, donc porte l'équation fonctionnelle -/

/-- Le caractère grammatical `χ₃` est PRIMITIF de conducteur `3`.  C'est l'ingrédient que le
contre-modèle de Beurling ne peut pas réaliser : un coloriage des premiers qui soit la
restriction d'un caractère complètement multiplicatif primitif. -/
theorem chi3_isPrimitive : chi3.IsPrimitive := by
  have hdvd : chi3.conductor ∣ 3 := DirichletCharacter.conductor_dvd_level chi3
  have hne : chi3.conductor ≠ 1 := by
    intro h
    exact chi3_ne_one (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
  have h3 : Nat.Prime 3 := by norm_num
  rcases (Nat.Prime.eq_one_or_self_of_dvd h3 _ hdvd) with h | h
  · exact absurd h hne
  · exact h

/-- **Équation fonctionnelle du membre différentiel.**  Instanciation directe de Mathlib sur
`χ₃` : la L-fonction complétée du signe grammatical vérifie l'équation fonctionnelle de même
involution `s ↦ 1 - s` que `ζ`. -/
theorem chi3_completedLFunction_one_sub (s : ℂ) :
    DirichletCharacter.completedLFunction chi3 (1 - s)
      = (3 : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber chi3
          * DirichletCharacter.completedLFunction chi3⁻¹ s :=
  DirichletCharacter.IsPrimitive.completedLFunction_one_sub chi3_isPrimitive s

/-- Le membre différentiel est ENTIER : aucun pôle n'est disponible pour compenser celui du
canal combiné. -/
theorem chi3_differentiable_LFunction :
    Differentiable ℂ (DirichletCharacter.LFunction chi3) :=
  DirichletCharacter.differentiable_LFunction chi3_ne_one

/-! ### E2 — la grammaire choisit le pas de la tour -/

/-- Le caractère de tour est multiplicatif en la base. -/
theorem towerCharacter_mul_base {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (ρ : ℂ) :
    towerCharacter (A * B) ρ = towerCharacter A ρ * towerCharacter B ρ := by
  unfold towerCharacter
  rw [cpow_ofReal_pos_eq_exp hA, cpow_ofReal_pos_eq_exp hB,
    cpow_ofReal_pos_eq_exp (mul_pos hA hB), ← Complex.exp_add, Real.log_mul hA.ne' hB.ne']
  congr 1
  push_cast
  ring

/-- Passer à la base `A²` revient à doubler le pas de la tour. -/
theorem towerCharacter_sq_base {A : ℝ} (hA : 0 < A) (ρ : ℂ) :
    towerCharacter (A ^ 2) ρ = (towerCharacter A ρ) ^ 2 := by
  rw [sq, sq, towerCharacter_mul_base hA hA]

/-- **Le poids d'étage du canal combiné.**  L'étage `m` survit si et seulement si le premier
est scindé (`σ = 1`) ou l'étage est pair.  C'est la sélection de parité de `Round26DL`, lue
comme une condition de SUPPORT et non comme un facteur. -/
theorem combined_floor_weight_ne_zero_iff {n : ℕ} (m : ℕ) :
    (1 + (sigma n : ℂ) ^ m) ≠ 0 ↔ (sigma n = 1 ∨ Even m) := by
  rcases sigma_eq_one_or_neg_one n with h | h
  · simp [h]
  · have hcast : ((sigma n : ℝ) : ℂ) = -1 := by rw [h]; norm_num
    rw [hcast]
    rcases Nat.even_or_odd m with hm | hm
    · rw [hm.neg_one_pow]
      constructor
      · intro _
        exact Or.inr hm
      · intro _
        norm_num
    · rw [hm.neg_one_pow]
      constructor
      · intro hne
        exact absurd (by norm_num : (1 : ℂ) + -1 = 0) hne
      · rintro (h1 | h2)
        · rw [h] at h1
          norm_num at h1
        · exact absurd h2 (Nat.not_even_iff_odd.mpr hm)

/-- **P1 confirmée.**  Sur un premier INERTE, les étages survivants du canal combiné sont
exactement les étages pairs, et ils sont exactement les puissances du caractère de tour de
base `p²`.  Le pas de la tour est donc doublé par la grammaire. -/
theorem inert_surviving_floor_eq_tower_over_p_sq (n : ℕ) (ρ : ℂ) (k : ℕ) :
    (towerCharacter (p n : ℝ) ρ) ^ (2 * k)
      = (towerCharacter ((p n : ℝ) ^ 2) ρ) ^ k := by
  rw [towerCharacter_sq_base (p_pos_real n), ← pow_mul]

/-- La grille radiale disponible au-dessus d'un premier inerte. -/
theorem norm_inert_surviving_floor (n : ℕ) (ρ : ℂ) (k : ℕ) :
    ‖(towerCharacter ((p n : ℝ) ^ 2) ρ) ^ k‖
      = (p n : ℝ) ^ (-(2 * (k : ℝ) * (ρ.re - 1 / 2))) := by
  rw [← inert_surviving_floor_eq_tower_over_p_sq, norm_towerCharacter_pow (p_pos_real n)]
  congr 1
  push_cast
  ring

/-- **La grammaire n'est pas radialement neutre au niveau du SUPPORT.**  Hors ligne
critique, le rayon de l'étage `1` (disponible sur un premier scindé) diffère strictement du
rayon du premier étage disponible sur un premier inerte.  Les deux grilles radiales sont
donc effectivement différentes — c'est exactement ce que la factorisation à `m` fixé de
`Round26DN` ne pouvait pas voir. -/
theorem inert_radial_grid_ne_split_radial_grid {n : ℕ} (hn : 1 < p n) {ρ : ℂ}
    (hρ : ρ.re ≠ 1 / 2) :
    ‖(towerCharacter (p n : ℝ) ρ) ^ 1‖ ≠ ‖(towerCharacter ((p n : ℝ) ^ 2) ρ) ^ 1‖ := by
  have hp1 : (1 : ℝ) < (p n : ℝ) := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < (p n : ℝ) := lt_trans zero_lt_one hp1
  rw [norm_towerCharacter_pow hp0, norm_inert_surviving_floor]
  intro hcontra
  have hlog : Real.log (p n : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hp1)
  rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hp0, Real.exp_eq_exp] at hcontra
  have : (ρ.re - 1 / 2) * Real.log (p n : ℝ) = 0 := by push_cast at hcontra; linarith
  rcases mul_eq_zero.mp this with h | h
  · exact hρ (by linarith)
  · exact hlog h

/-! ### Ce que E1 et E2 décident, et ce qu'ils ne décident pas -/

/-- Le canal combiné vu comme condition de support : la grammaire sélectionne, pour chaque
premier, l'ensemble des étages disponibles.  Énoncé de synthèse, sans aucune conséquence
terminale : il localise le couplage grammaire/rayon dans le SUPPORT, pas dans un facteur. -/
theorem grammar_selects_tower_support {n : ℕ} (m : ℕ) :
    ((1 + (sigma n : ℂ) ^ m) ≠ 0 ↔ (sigma n = 1 ∨ Even m))
      ∧ ∀ k : ℕ, (towerCharacter (p n : ℝ) ρ₀) ^ (2 * k)
          = (towerCharacter ((p n : ℝ) ^ 2) ρ₀) ^ k :=
  ⟨combined_floor_weight_ne_zero_iff m, fun k =>
    inert_surviving_floor_eq_tower_over_p_sq n ρ₀ k⟩

end RhGap

section Certification

#check @RhGap.chi3_isPrimitive
#check @RhGap.chi3_completedLFunction_one_sub
#check @RhGap.chi3_differentiable_LFunction
#check @RhGap.towerCharacter_sq_base
#check @RhGap.combined_floor_weight_ne_zero_iff
#check @RhGap.inert_surviving_floor_eq_tower_over_p_sq
#check @RhGap.inert_radial_grid_ne_split_radial_grid

#print axioms RhGap.chi3_isPrimitive
#print axioms RhGap.chi3_completedLFunction_one_sub
#print axioms RhGap.chi3_differentiable_LFunction
#print axioms RhGap.combined_floor_weight_ne_zero_iff
#print axioms RhGap.inert_surviving_floor_eq_tower_over_p_sq
#print axioms RhGap.inert_radial_grid_ne_split_radial_grid

end Certification
