/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26B4ConstellationReflectionInvolution
import RhGapCriterion.Round26B4ConstellationRefinementTable
import RhGapCriterion.Round26B4ConstellationGapPattern

/-!
# Séparation en membres sur la droite critique et paires réfléchies hors droite

Ce module isole, dans toute somme collective sur une constellation réelle
`heightConstellation T`, la contribution exacte des membres hors de la droite critique — en
montrant qu'elle est précisément une somme sur des PAIRES RÉFLÉCHIES. C'est l'étape de
propagation de la stratégie active : une constellation réelle unique, ses membres hors droite
regroupés avec leur réfléchi.

Rien n'est reprouvé ici : `reflectConjZero`, son involutivité, son point fixe exact
`Re ρ = 1/2`, et la stabilité de `heightConstellation T` par cette involution viennent tels
quels de `Round26B4ConstellationReflectionInvolution.lean`.

## Ce qui EST prouvé

* `onLineMembers T` / `offLineMembers T` : partition de `heightConstellation T` par
  `Re ρ = 1/2` contre `Re ρ ≠ 1/2`.
* `onLineMembers_eq_fixedPoints` : les membres sur la droite critique sont exactement les points
  fixes de l'involution à l'intérieur de la constellation.
* `offLineMembers_reflect_mem` : l'involution stabilise `offLineMembers T` (elle envoie un membre
  hors droite critique sur un membre hors droite critique).
* `offLineMembers_reflect_ne` : sur `offLineMembers T`, l'involution n'a AUCUN point fixe.
* `heightConstellation_sum_split` : toute somme collective sur `heightConstellation T` se
  décompose EXACTEMENT en somme sur `onLineMembers T` plus somme sur `offLineMembers T`.
* `offLineMembers_image_reflectConjZero` : l'image de `offLineMembers T` par l'involution est
  `offLineMembers T` elle-même.
* `sum_offLineMembers_reflectConjZero` : la somme sur `offLineMembers T` est invariante par
  précomposition avec l'involution.
* **`two_nsmul_sum_offLineMembers_eq_sum_reflected_pairs`** : l'identité des paires — deux fois
  la somme sur `offLineMembers T` est EXACTEMENT la somme, sur les mêmes membres, de la valeur en
  `ρ` plus la valeur en son réfléchi `reflectConjZero ρ`.
* **`two_nsmul_heightConstellation_sum_eq_onLine_and_reflected_pairs`** : la somme collective sur
  la constellation réelle entière `heightConstellation T`, réécrite EXACTEMENT comme la partie
  sur la droite critique plus la partie hors droite critique exposée comme somme de paires
  réfléchies.
* `offLineMembers_eq_empty_iff_critical_line` : `offLineMembers T` est vide si et seulement si
  toute la constellation est sur la droite critique.

## Ce qui N'EST PAS prouvé ici

Toutes les identités de ce fichier sont EXACTES et valent sur UNE seule constellation réelle
`heightConstellation T`, pour un `f` totalement arbitraire (à valeurs dans un monoïde ou un
groupe commutatif additif abstrait). Aucun théorème n'introduit une borne, une inégalité, une
hypothèse de sous-exponentialité, B4, l'hypothèse de Riemann, ou une hypothèse de
non-compensation. Rien ici ne décide si `offLineMembers T` est vide : `Prop 10` caractérise
seulement le cas vide, elle ne l'établit ni ne le réfute.
-/

open Finset

noncomputable section

namespace RhGap

open Classical in
/-- Les membres de `heightConstellation T` situés sur la droite critique. -/
noncomputable def onLineMembers (T : ℝ) : Finset {ρ : ℂ // IsNontrivialZetaZero ρ} :=
  (heightConstellation T).filter (fun ρ => (ρ : ℂ).re = 1 / 2)

open Classical in
/-- Les membres de `heightConstellation T` situés hors de la droite critique. -/
noncomputable def offLineMembers (T : ℝ) : Finset {ρ : ℂ // IsNontrivialZetaZero ρ} :=
  (heightConstellation T).filter (fun ρ => (ρ : ℂ).re ≠ 1 / 2)

/-- Caractérisation de l'appartenance à `onLineMembers T`. -/
theorem mem_onLineMembers {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} :
    ρ ∈ onLineMembers T ↔ ρ ∈ heightConstellation T ∧ (ρ : ℂ).re = 1 / 2 := by
  classical
  unfold onLineMembers
  rw [Finset.mem_filter]

/-- Caractérisation de l'appartenance à `offLineMembers T`. -/
theorem mem_offLineMembers {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} :
    ρ ∈ offLineMembers T ↔ ρ ∈ heightConstellation T ∧ (ρ : ℂ).re ≠ 1 / 2 := by
  classical
  unfold offLineMembers
  rw [Finset.mem_filter]

/-- Les membres sur la droite critique sont exactement les points fixes de l'involution de
réflexion-conjugaison à l'intérieur de la constellation. -/
theorem onLineMembers_eq_fixedPoints {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} :
    ρ ∈ onLineMembers T ↔ ρ ∈ heightConstellation T ∧ reflectConjZero ρ = ρ := by
  rw [mem_onLineMembers, reflectConjZero_eq_self_iff]

/-- **L'involution stabilise `offLineMembers T`** : le réfléchi d'un membre hors droite critique
est encore un membre hors droite critique. -/
theorem offLineMembers_reflect_mem {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (h : ρ ∈ offLineMembers T) : reflectConjZero ρ ∈ offLineMembers T := by
  rw [mem_offLineMembers] at h ⊢
  refine ⟨reflectConjZero_mem_heightConstellation.mpr h.1, ?_⟩
  rw [reflectConjZero_re]
  intro hEq
  exact h.2 (by linarith)

/-- **L'involution n'a aucun point fixe sur `offLineMembers T`.** -/
theorem offLineMembers_reflect_ne {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (h : ρ ∈ offLineMembers T) : reflectConjZero ρ ≠ ρ :=
  reflectConjZero_ne_self_iff.mpr (mem_offLineMembers.mp h).2

/-- **Décomposition exacte de toute somme collective sur la constellation réelle** en somme sur
la droite critique plus somme hors droite critique. -/
theorem heightConstellation_sum_split {M : Type*} [AddCommMonoid M] (T : ℝ)
    (f : {ρ : ℂ // IsNontrivialZetaZero ρ} → M) :
    (∑ ρ ∈ heightConstellation T, f ρ)
      = (∑ ρ ∈ onLineMembers T, f ρ) + (∑ ρ ∈ offLineMembers T, f ρ) := by
  classical
  unfold onLineMembers offLineMembers
  exact (Finset.sum_filter_add_sum_filter_not (heightConstellation T)
    (fun ρ => (ρ : ℂ).re = 1 / 2) f).symm

/-- **L'image de `offLineMembers T` par l'involution est `offLineMembers T` elle-même.** -/
theorem offLineMembers_image_reflectConjZero (T : ℝ) :
    (offLineMembers T).image reflectConjZero = offLineMembers T := by
  ext ρ
  rw [Finset.mem_image]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact offLineMembers_reflect_mem hσ
  · intro hρ
    exact ⟨reflectConjZero ρ, offLineMembers_reflect_mem hρ, reflectConjZero_involutive ρ⟩

/-- **La somme sur `offLineMembers T` est invariante par précomposition avec l'involution.** -/
theorem sum_offLineMembers_reflectConjZero {M : Type*} [AddCommMonoid M] (T : ℝ)
    (f : {ρ : ℂ // IsNontrivialZetaZero ρ} → M) :
    (∑ ρ ∈ offLineMembers T, f (reflectConjZero ρ)) = ∑ ρ ∈ offLineMembers T, f ρ := by
  have hinj : Set.InjOn reflectConjZero (offLineMembers T : Set _) :=
    fun x _ y _ hxy => reflectConjZero_injective hxy
  conv_rhs => rw [← offLineMembers_image_reflectConjZero T]
  rw [Finset.sum_image (fun x hx y hy => hinj hx hy)]

/-- **L'identité des paires réfléchies.** Deux fois la somme hors droite critique est exactement
la somme, sur les mêmes membres, de la valeur en `ρ` plus la valeur en son réfléchi. -/
theorem two_nsmul_sum_offLineMembers_eq_sum_reflected_pairs
    {M : Type*} [AddCommMonoid M] (T : ℝ) (f : {ρ : ℂ // IsNontrivialZetaZero ρ} → M) :
    (2 : ℕ) • (∑ ρ ∈ offLineMembers T, f ρ)
      = ∑ ρ ∈ offLineMembers T, (f ρ + f (reflectConjZero ρ)) := by
  rw [Finset.sum_add_distrib, sum_offLineMembers_reflectConjZero T f, two_nsmul]

/-- **La somme collective sur la constellation réelle entière, réécrite exactement comme la
partie sur la droite critique plus la partie hors droite critique exposée comme somme de paires
réfléchies.** -/
theorem two_nsmul_heightConstellation_sum_eq_onLine_and_reflected_pairs
    {M : Type*} [AddCommGroup M] (T : ℝ) (f : {ρ : ℂ // IsNontrivialZetaZero ρ} → M) :
    (2 : ℕ) • (∑ ρ ∈ heightConstellation T, f ρ)
      = (2 : ℕ) • (∑ ρ ∈ onLineMembers T, f ρ)
        + ∑ ρ ∈ offLineMembers T, (f ρ + f (reflectConjZero ρ)) := by
  rw [heightConstellation_sum_split T f, smul_add,
    two_nsmul_sum_offLineMembers_eq_sum_reflected_pairs T f]

/-- `offLineMembers T` est vide si et seulement si toute la constellation est sur la droite
critique. Ceci caractérise seulement le cas vide : cela ne prouve ni ne réfute qu'il l'est. -/
theorem offLineMembers_eq_empty_iff_critical_line (T : ℝ) :
    offLineMembers T = ∅ ↔ ∀ ρ ∈ heightConstellation T, (ρ : ℂ).re = 1 / 2 := by
  classical
  unfold offLineMembers
  rw [Finset.filter_eq_empty_iff]
  simp only [ne_eq, not_not]

end RhGap

/-!
## Audit d'axiomes
-/

#print axioms RhGap.mem_onLineMembers
#print axioms RhGap.mem_offLineMembers
#print axioms RhGap.onLineMembers_eq_fixedPoints
#print axioms RhGap.offLineMembers_reflect_mem
#print axioms RhGap.offLineMembers_reflect_ne
#print axioms RhGap.heightConstellation_sum_split
#print axioms RhGap.offLineMembers_image_reflectConjZero
#print axioms RhGap.sum_offLineMembers_reflectConjZero
#print axioms RhGap.two_nsmul_sum_offLineMembers_eq_sum_reflected_pairs
#print axioms RhGap.two_nsmul_heightConstellation_sum_eq_onLine_and_reflected_pairs
#print axioms RhGap.offLineMembers_eq_empty_iff_critical_line
