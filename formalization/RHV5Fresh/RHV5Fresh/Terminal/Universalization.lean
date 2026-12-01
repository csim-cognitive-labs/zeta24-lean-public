/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Zeta.NontrivialReduction

/-!
# RHV4 — O79/O80 : centralité supérieure vers RiemannHypothesis

Cette couche est purement analytique : aucune Tour, aucun contact, aucun premier,
aucun rang et aucune propriété grammaticale ne sont des arguments scientifiques.
Elle porte uniquement la centralité déjà obtenue sur tous les vrais zéros
non triviaux de hauteur positive vers tous les zéros non triviaux, puis vers la
définition Mathlib de `RiemannHypothesis`.

Aucun import direct RHV2/RHV3 n'est ajouté à cette couche terminale : les objets
zêta utilisés sont ceux déjà exposés par la surface RHV4.
-/

namespace RHV5Fresh

open RHV3Lean

/-- Tout zéro non trivial de la bande a une hauteur non nulle. -/
theorem thm_rhv4_nontrivial_height_ne_zero
    (z : TNonTrivialZetaZero) : rZeroHeight z ≠ 0 := by
  exact thm_zeroHeight_ne_zero z

/-- Si toute la branche supérieure est centrale, tout zéro non trivial l'est :
les membres de hauteur négative sont ramenés à la branche supérieure par
conjugaison, qui conserve la partie réelle. -/
theorem thm_rhv4_allNontrivial_central_of_allUpper
    (hUpper :
      ∀ z : TUpperNonTrivialZetaZero,
        rZeroRadialPosition z.1 = (1 : ℝ) / 2) :
    ∀ z : TNonTrivialZetaZero,
      rZeroRadialPosition z = (1 : ℝ) / 2 := by
  intro z
  have hne : rZeroHeight z ≠ 0 := thm_rhv4_nontrivial_height_ne_zero z
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · let zc : TNonTrivialZetaZero := rhv4ConjugateZero z
    have hzcPos : 0 < rZeroHeight zc := by
      dsimp [zc]
      rw [thm_rhv4ConjugateZero_height]
      linarith
    have hzc := hUpper ⟨zc, hzcPos⟩
    dsimp [zc] at hzc
    simpa using hzc
  · exact hUpper ⟨z, hpos⟩

/-- Bridge RHV4 exact vers Mathlib. La seule entrée est la conclusion O79 sur
la branche supérieure ; aucune donnée scientifique intermédiaire n'est reçue. -/
theorem riemannHypothesis_of_rhv4_allUpperCentral
    (hUpper :
      ∀ z : TUpperNonTrivialZetaZero,
        rZeroRadialPosition z.1 = (1 : ℝ) / 2) :
    RiemannHypothesis := by
  intro s hs htriv _hneOne
  let z : TNonTrivialZetaZero :=
    zNonTrivialZeroOfMathlib s hs htriv
  have hc : rZeroRadialPosition z = (1 : ℝ) / 2 :=
    thm_rhv4_allNontrivial_central_of_allUpper hUpper z
  change (cZeroSupport z).re = (1 : ℝ) / 2 at hc
  rw [show cZeroSupport z = s by rfl] at hc
  exact hc

end RHV5Fresh
