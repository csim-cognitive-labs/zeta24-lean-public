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
# L'orbite canonique de réflexion-conjugaison

Ce module construit, à partir de l'involution déjà compilée `reflectConjZero`
(`Round26B4ConstellationReflectionInvolution.lean`), l'objet **orbite** canonique d'un zéro non
trivial : l'ensemble fini `{ρ, reflectConjZero ρ}`. Aucun représentant arbitraire n'est choisi
nulle part — l'orbite est le sous-ensemble à deux éléments lui-même, et chaque notion définie au
niveau de l'orbite (contribution, hauteur, multiplicité) est prouvée invariante par échange du
représentant `ρ` contre `reflectConjZero ρ`.

## Ce qui EST prouvé

* Partie A : `reflectionOrbit ρ` est l'orbite canonique de `ρ`, son cardinal vaut exactement `1`
  sur la droite critique et `2` hors de la droite critique, la hauteur et la multiplicité
  analytique y sont constantes, et l'orbite d'un membre d'une orbite est cette orbite elle-même
  (unicité de l'orbite d'un point, `reflectionOrbit_eq_of_mem`). L'orbite d'un membre de
  `heightConstellation T` reste entièrement dans `heightConstellation T`.
* Partie B : la **contribution d'orbite** `orbitStepContribution ρ n k`, somme de
  `zeroPrimeStepContribution` sur les deux (ou un) membres de l'orbite, est une fonction de
  l'ORBITE et non du représentant choisi. Toute somme collective sur un ensemble fini stable par
  l'involution — en particulier `heightConstellation T` — se décompose EXACTEMENT comme une
  somme sur les orbites de sommes sur chaque orbite (`sum_eq_sum_over_orbits`,
  `heightConstellation_sum_eq_sum_over_orbits`), via la partition en orbites deux-à-deux
  disjointes ou confondues.

## Ce qui N'EST PAS prouvé ici

L'invariance de la contribution d'orbite par réflexion-conjugaison est ici une propriété
**INTERNE À CHAQUE ORBITE** — un fait de comptage exact sur un ensemble fini à un ou deux
éléments — et non une disparition d'information : la contribution d'orbite reste une somme
EXACTE des contributions individuelles des membres de l'orbite, jamais une moyenne, une norme ou
une approximation. Ce module ne prouve aucune borne, aucune énergie, aucune sous-exponentialité,
et ne décide rien quant à la droite critique : il ne fait que réorganiser exactement toute somme
collective déjà existante en somme sur les orbites de l'involution. Aucune hypothèse de Riemann,
B4, ou non-compensation n'intervient.
-/

open Finset

noncomputable section

namespace RhGap

/-! ## Partie A — l'orbite canonique -/

open Classical in
/-- **L'orbite canonique de réflexion-conjugaison** d'un zéro non trivial `ρ` : l'ensemble fini
`{ρ, reflectConjZero ρ}`, sans choix d'aucun représentant privilégié. -/
noncomputable def reflectionOrbit (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    Finset {ρ : ℂ // IsNontrivialZetaZero ρ} :=
  {ρ, reflectConjZero ρ}

/-- `ρ` appartient toujours à sa propre orbite. -/
theorem mem_reflectionOrbit_self (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    ρ ∈ reflectionOrbit ρ := by
  classical
  unfold reflectionOrbit
  exact Finset.mem_insert_self ρ _

/-- Le réfléchi-conjugué de `ρ` appartient toujours à l'orbite de `ρ`. -/
theorem reflectConjZero_mem_reflectionOrbit (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    reflectConjZero ρ ∈ reflectionOrbit ρ := by
  classical
  unfold reflectionOrbit
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- Caractérisation exacte de l'appartenance à l'orbite : `σ` appartient à l'orbite de `ρ` si et
seulement si `σ = ρ` ou `σ` est le réfléchi-conjugué de `ρ`. -/
theorem mem_reflectionOrbit_iff {ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}} :
    σ ∈ reflectionOrbit ρ ↔ σ = ρ ∨ σ = reflectConjZero ρ := by
  classical
  unfold reflectionOrbit
  rw [Finset.mem_insert, Finset.mem_singleton]

/-- **L'orbite est invariante par échange du représentant** : l'orbite du réfléchi-conjugué de
`ρ` est exactement l'orbite de `ρ`, par involutivité de `reflectConjZero` et commutativité de la
paire. -/
theorem reflectionOrbit_reflectConjZero (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    reflectionOrbit (reflectConjZero ρ) = reflectionOrbit ρ := by
  classical
  unfold reflectionOrbit
  rw [reflectConjZero_involutive ρ]
  exact Finset.pair_comm _ _

/-- **Unicité de l'orbite d'un membre.** Si `σ` appartient à l'orbite de `ρ`, alors l'orbite de
`σ` est exactement l'orbite de `ρ` : l'orbite ne dépend pas du membre choisi pour la décrire. -/
theorem reflectionOrbit_eq_of_mem {ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (h : σ ∈ reflectionOrbit ρ) : reflectionOrbit σ = reflectionOrbit ρ := by
  rcases mem_reflectionOrbit_iff.mp h with h1 | h1
  · rw [h1]
  · rw [h1]; exact reflectionOrbit_reflectConjZero ρ

/-- **Cardinal `1` exactement sur la droite critique.** -/
theorem reflectionOrbit_card_eq_one_iff (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    (reflectionOrbit ρ).card = 1 ↔ (ρ : ℂ).re = 1 / 2 := by
  classical
  constructor
  · intro h1
    by_contra hne
    have h2 : (reflectionOrbit ρ).card = 2 := by
      unfold reflectionOrbit
      rw [Finset.card_pair_eq_two_iff, ne_comm]
      exact reflectConjZero_ne_self_iff.mpr hne
    omega
  · intro heq
    have hfix : reflectConjZero ρ = ρ := reflectConjZero_eq_self_iff.mpr heq
    unfold reflectionOrbit
    rw [hfix, Finset.pair_eq_singleton, Finset.card_singleton]

/-- **Cardinal `2` exactement hors de la droite critique.** -/
theorem reflectionOrbit_card_eq_two_iff (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    (reflectionOrbit ρ).card = 2 ↔ (ρ : ℂ).re ≠ 1 / 2 := by
  classical
  unfold reflectionOrbit
  rw [Finset.card_pair_eq_two_iff, ne_comm]
  exact reflectConjZero_ne_self_iff

/-- Le cardinal de l'orbite ne peut valoir que `1` ou `2` — jamais autre chose. -/
theorem reflectionOrbit_card_eq_one_or_two (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    (reflectionOrbit ρ).card = 1 ∨ (reflectionOrbit ρ).card = 2 := by
  classical
  unfold reflectionOrbit
  exact Finset.card_pair_eq_one_or_two

/-- **La hauteur est constante sur une orbite.** -/
theorem zeroHeight_constant_on_reflectionOrbit {ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (h : σ ∈ reflectionOrbit ρ) : zeroHeight σ = zeroHeight ρ := by
  rcases mem_reflectionOrbit_iff.mp h with h1 | h1
  · rw [h1]
  · rw [h1]; exact reflectConjZero_zeroHeight ρ

/-- **La multiplicité analytique est constante sur une orbite.** -/
theorem multiplicity_constant_on_reflectionOrbit {ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (h : σ ∈ reflectionOrbit ρ) :
    zetaZeroMultiplicity (σ : ℂ) = zetaZeroMultiplicity (ρ : ℂ) := by
  rcases mem_reflectionOrbit_iff.mp h with h1 | h1
  · rw [h1]
  · rw [h1]; exact reflectConjZero_multiplicity ρ

/-- **L'orbite d'un membre d'une constellation de hauteur reste dans cette constellation** :
transport direct de la stabilité de `heightConstellation T` par l'involution. -/
theorem reflectionOrbit_subset_heightConstellation {T : ℝ}
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (h : ρ ∈ heightConstellation T) :
    reflectionOrbit ρ ⊆ heightConstellation T := by
  intro σ hσ
  rcases mem_reflectionOrbit_iff.mp hσ with h1 | h1
  · rw [h1]; exact h
  · rw [h1]; exact reflectConjZero_mem_heightConstellation.mpr h

/-! ## Partie B — la contribution d'orbite et la décomposition exacte -/

/-- **La contribution d'orbite** : somme de `zeroPrimeStepContribution` sur les un ou deux
membres de l'orbite de `ρ`, EXACTE, jamais une moyenne. -/
noncomputable def orbitStepContribution
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n k : ℕ) : ℂ :=
  ∑ τ ∈ reflectionOrbit ρ, zeroPrimeStepContribution τ n k

/-- **La contribution d'orbite est une fonction de l'orbite, pas du représentant** : elle est
inchangée si l'on part du réfléchi-conjugué de `ρ` plutôt que de `ρ`. -/
theorem orbitStepContribution_reflectConjZero
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n k : ℕ) :
    orbitStepContribution (reflectConjZero ρ) n k = orbitStepContribution ρ n k := by
  unfold orbitStepContribution
  rw [reflectionOrbit_reflectConjZero]

/-- **Sur la droite critique**, l'orbite est réduite à `ρ` seul : la contribution d'orbite
coïncide exactement avec la contribution individuelle. -/
theorem orbitStepContribution_of_critical_line {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (h : (ρ : ℂ).re = 1 / 2) (n k : ℕ) :
    orbitStepContribution ρ n k = zeroPrimeStepContribution ρ n k := by
  classical
  unfold orbitStepContribution reflectionOrbit
  rw [reflectConjZero_eq_self_iff.mpr h, Finset.pair_eq_singleton, Finset.sum_singleton]

/-- **Hors de la droite critique**, l'orbite a exactement deux membres distincts : la
contribution d'orbite est exactement la somme des deux contributions individuelles. -/
theorem orbitStepContribution_of_off_critical_line {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (h : (ρ : ℂ).re ≠ 1 / 2) (n k : ℕ) :
    orbitStepContribution ρ n k
      = zeroPrimeStepContribution ρ n k + zeroPrimeStepContribution (reflectConjZero ρ) n k := by
  classical
  have hne : reflectConjZero ρ ≠ ρ := reflectConjZero_ne_self_iff.mpr h
  unfold orbitStepContribution reflectionOrbit
  rw [Finset.sum_insert (fun hmem => hne.symm (Finset.mem_singleton.mp hmem)),
    Finset.sum_singleton]

open Classical in
/-- **L'ensemble des orbites** rencontrées par un ensemble fini `S` de zéros non triviaux. -/
noncomputable def orbitsOf (S : Finset {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    Finset (Finset {ρ : ℂ // IsNontrivialZetaZero ρ}) :=
  S.image reflectionOrbit

/-- **Reconstitution exacte de `S` par réunion de ses orbites**, lorsque `S` est stable par
l'involution de réflexion-conjugaison. -/
theorem orbitsOf_biUnion_eq {S : Finset {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hclosed : ∀ ρ ∈ S, reflectConjZero ρ ∈ S) :
    (orbitsOf S).biUnion id = S := by
  classical
  ext σ
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨O, hO, hσ⟩
    rw [orbitsOf, Finset.mem_image] at hO
    obtain ⟨ρ, hρS, rfl⟩ := hO
    rcases mem_reflectionOrbit_iff.mp hσ with h1 | h1
    · rw [h1]; exact hρS
    · rw [h1]; exact hclosed ρ hρS
  · intro hσS
    refine ⟨reflectionOrbit σ, ?_, ?_⟩
    · rw [orbitsOf, Finset.mem_image]
      exact ⟨σ, hσS, rfl⟩
    · exact mem_reflectionOrbit_self σ

/-- **Deux orbites distinctes rencontrées par un même ensemble `S` sont disjointes** : une
orbite est entièrement déterminée par n'importe lequel de ses membres
(`reflectionOrbit_eq_of_mem`), donc un membre commun forcerait l'égalité des deux orbites. -/
theorem orbitsOf_pairwiseDisjoint (S : Finset {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    (orbitsOf S : Set (Finset {ρ : ℂ // IsNontrivialZetaZero ρ})).PairwiseDisjoint id := by
  classical
  intro O1 hO1 O2 hO2 hne
  rw [Finset.mem_coe, orbitsOf, Finset.mem_image] at hO1 hO2
  obtain ⟨ρ1, hρ1S, rfl⟩ := hO1
  obtain ⟨ρ2, hρ2S, rfl⟩ := hO2
  change Disjoint (reflectionOrbit ρ1) (reflectionOrbit ρ2)
  rw [Finset.disjoint_left]
  intro σ hσ1 hσ2
  apply hne
  rw [← reflectionOrbit_eq_of_mem hσ1, ← reflectionOrbit_eq_of_mem hσ2]

/-- **L'IDENTITÉ DE SOMME PAR ORBITES.** Toute somme collective sur un ensemble fini stable par
`reflectConjZero` se décompose EXACTEMENT comme la somme, sur les orbites rencontrées, de la
somme sur chaque orbite. Aucune information n'est perdue : c'est un réarrangement exact d'une
somme finie, via la partition en orbites deux-à-deux disjointes ou confondues. -/
theorem sum_eq_sum_over_orbits {M : Type*} [AddCommMonoid M]
    (S : Finset {ρ : ℂ // IsNontrivialZetaZero ρ})
    (hclosed : ∀ ρ ∈ S, reflectConjZero ρ ∈ S)
    (f : {ρ : ℂ // IsNontrivialZetaZero ρ} → M) :
    (∑ τ ∈ S, f τ) = ∑ O ∈ orbitsOf S, ∑ τ ∈ O, f τ := by
  classical
  calc (∑ τ ∈ S, f τ) = ∑ τ ∈ (orbitsOf S).biUnion id, f τ := by
        rw [orbitsOf_biUnion_eq hclosed]
    _ = ∑ O ∈ orbitsOf S, ∑ τ ∈ id O, f τ := Finset.sum_biUnion (orbitsOf_pairwiseDisjoint S)
    _ = ∑ O ∈ orbitsOf S, ∑ τ ∈ O, f τ := rfl

/-- **Instanciation sur la vraie constellation de hauteur.** `heightConstellation T` EST stable
par `reflectConjZero` (`reflectConjZero_mem_heightConstellation`), donc toute somme collective
sur elle se décompose exactement en somme sur ses orbites. -/
theorem heightConstellation_sum_eq_sum_over_orbits {M : Type*} [AddCommMonoid M]
    (T : ℝ) (f : {ρ : ℂ // IsNontrivialZetaZero ρ} → M) :
    (∑ τ ∈ heightConstellation T, f τ)
      = ∑ O ∈ orbitsOf (heightConstellation T), ∑ τ ∈ O, f τ :=
  sum_eq_sum_over_orbits (heightConstellation T)
    (fun _ hρ => reflectConjZero_mem_heightConstellation.mpr hρ) f

end RhGap

/-!
## Audit d'axiomes
-/

#print axioms RhGap.mem_reflectionOrbit_self
#print axioms RhGap.reflectConjZero_mem_reflectionOrbit
#print axioms RhGap.mem_reflectionOrbit_iff
#print axioms RhGap.reflectionOrbit_reflectConjZero
#print axioms RhGap.reflectionOrbit_eq_of_mem
#print axioms RhGap.reflectionOrbit_card_eq_one_iff
#print axioms RhGap.reflectionOrbit_card_eq_two_iff
#print axioms RhGap.reflectionOrbit_card_eq_one_or_two
#print axioms RhGap.zeroHeight_constant_on_reflectionOrbit
#print axioms RhGap.multiplicity_constant_on_reflectionOrbit
#print axioms RhGap.reflectionOrbit_subset_heightConstellation
#print axioms RhGap.orbitStepContribution_reflectConjZero
#print axioms RhGap.orbitStepContribution_of_critical_line
#print axioms RhGap.orbitStepContribution_of_off_critical_line
#print axioms RhGap.orbitsOf_biUnion_eq
#print axioms RhGap.orbitsOf_pairwiseDisjoint
#print axioms RhGap.sum_eq_sum_over_orbits
#print axioms RhGap.heightConstellation_sum_eq_sum_over_orbits
