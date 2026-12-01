/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.Round26B4OrderedGapPositionInterface

/-!
# Round 27-H — contiguïté de la fibre de hauteur dans l'ordre réel

Ce module formalise, sur `orderedPositiveRepresentatives T` (l'ordre lexicographique réel
`(im, re)` déjà compilé dans `Round26B4OrderedConstellationView.lean`), la propriété que les
membres partageant la même hauteur (`zeroHeight`) forment nécessairement un BLOC CONTIGU de
positions, et que le nombre d'écarts internes nuls entre positions consécutives d'un tel bloc
de cardinal `h` est exactement `h - 1`.

Ceci est la route de recherche « fibre de hauteur ordonnée » (§H7 du registre de recherche) :
le renforcement nonterminal validé numériquement (25 000/25 000 pour `h = 2..6`) est ici
prouvé sans hypothèse numérique, directement sur l'ordre réel du dépôt (`ZeroLe`,
`zeroOrderKey`, `orderedPositiveRepresentatives`), sans construire de liste déjà triée
artificiellement.

Le contenu mathématique porteur est le lemme de SANDWICH : dans une liste triée par ordre
lexicographique `(im, re)`, si deux positions `i ≤ j ≤ k` ont `im_i = im_k`, alors
nécessairement `im_j = im_i` — parce que `im` est croissante (au sens large) le long de la
liste, et une valeur encadrée par deux occurrences égales de la même valeur lui est forcément
égale. Ce fait ne suppose ni ne prouve `Re ρ = 1/2` : c'est un fait d'ordre pur.

Rien ici n'ajoute d'hypothèse extra, ne suppose aucune conjecture, et ne relie deux histoires
distinctes par un matching de rang.
-/

noncomputable section

namespace RhGap

/-! ## 1. Monotonie de la hauteur le long de l'ordre réel -/

/-- **La hauteur (`zeroHeight`) est croissante au sens large le long de
`orderedPositiveRepresentatives T`.** Conséquence directe de
`orderedPositiveRepresentatives_pairwise_lt_human` convertie en forme indexée via
`List.pairwise_iff_get`, puis affaiblie de `<` à `≤`. -/
theorem orderedPositiveRepresentatives_height_mono (T : ℝ) {i j : ℕ}
    (hi : i < (orderedPositiveRepresentatives T).length)
    (hj : j < (orderedPositiveRepresentatives T).length) (hij : i ≤ j) :
    zeroHeight ((orderedPositiveRepresentatives T).get ⟨i, hi⟩)
      ≤ zeroHeight ((orderedPositiveRepresentatives T).get ⟨j, hj⟩) := by
  rcases eq_or_lt_of_le hij with heq | hlt
  · exact le_of_eq (congrArg zeroHeight (congrArg (orderedPositiveRepresentatives T).get
      (Fin.ext heq)))
  · have hpw := orderedPositiveRepresentatives_pairwise_lt_human T
    have hget := (List.pairwise_iff_get.1 hpw) ⟨i, hi⟩ ⟨j, hj⟩ hlt
    rcases hget with hh | ⟨hh, _⟩
    · exact le_of_lt hh
    · exact le_of_eq hh

/-! ## 2. Le lemme de sandwich : contiguïté réelle de la fibre de hauteur -/

/-- **Lemme de sandwich.** Si `i ≤ j ≤ k` sont trois positions de la vue ordonnée réelle et que
les positions extrêmes `i` et `k` partagent la même hauteur, alors la position intermédiaire
`j` partage nécessairement cette même hauteur. C'est le contenu mathématique exact de
« la fibre de hauteur est contiguë dans l'ordre `(height, re)` » : aucune position étrangère à
la fibre ne peut se glisser entre deux membres de la fibre. -/
theorem orderedHeightFiber_sandwich (T : ℝ) {i j k : ℕ}
    (hi : i < (orderedPositiveRepresentatives T).length)
    (hj : j < (orderedPositiveRepresentatives T).length)
    (hk : k < (orderedPositiveRepresentatives T).length)
    (hij : i ≤ j) (hjk : j ≤ k)
    (hik_height : zeroHeight ((orderedPositiveRepresentatives T).get ⟨i, hi⟩)
      = zeroHeight ((orderedPositiveRepresentatives T).get ⟨k, hk⟩)) :
    zeroHeight ((orderedPositiveRepresentatives T).get ⟨j, hj⟩)
      = zeroHeight ((orderedPositiveRepresentatives T).get ⟨i, hi⟩) := by
  have h1 := orderedPositiveRepresentatives_height_mono T hi hj hij
  have h2 := orderedPositiveRepresentatives_height_mono T hj hk hjk
  have h1' : zeroHeight ((orderedPositiveRepresentatives T).get ⟨k, hk⟩)
      ≤ zeroHeight ((orderedPositiveRepresentatives T).get ⟨j, hj⟩) := by
    rw [hik_height] at h1; exact h1
  exact (le_antisymm h2 h1').trans hik_height.symm

/-! ## 3. Tous les écarts internes d'un bloc partagé sont nuls -/

/-- **Tout écart interne strictement à l'intérieur d'un bloc de hauteur partagée est nul.**
Pour `i ≤ j`, `j+1 ≤ k`, si les extrémités `i` et `k` du bloc partagent la même hauteur, alors
les positions consécutives `j` et `j+1` (toutes deux internes au bloc, par le lemme de
sandwich) partagent elles aussi la même hauteur : l'écart vertical entre elles est nul. -/
theorem orderedHeightFiber_internal_gap_zero (T : ℝ) {i j k : ℕ}
    (hi : i < (orderedPositiveRepresentatives T).length)
    (hj1 : j + 1 < (orderedPositiveRepresentatives T).length)
    (hk : k < (orderedPositiveRepresentatives T).length)
    (hij : i ≤ j) (hjk : j + 1 ≤ k)
    (hik_height : zeroHeight ((orderedPositiveRepresentatives T).get ⟨i, hi⟩)
      = zeroHeight ((orderedPositiveRepresentatives T).get ⟨k, hk⟩)) :
    zeroHeight ((orderedPositiveRepresentatives T).get ⟨j + 1, hj1⟩)
      = zeroHeight ((orderedPositiveRepresentatives T).get ⟨j, by omega⟩) := by
  have hjlt : j < (orderedPositiveRepresentatives T).length := by omega
  have hjeq := orderedHeightFiber_sandwich T hi hjlt hk hij (by omega) hik_height
  have hj1eq := orderedHeightFiber_sandwich T hi hj1 hk (by omega) hjk hik_height
  rw [hj1eq, hjeq]

/-! ## 4. Traduction en écart de `constellationGaps` -/

/-- **Traduction positionnelle.** Un écart interne nul entre les positions consécutives `j` et
`j+1` (au sens du §3) est exactement une entrée nulle de `constellationGaps T`, via
l'identification positionnelle déjà compilée
`constellationGaps_getElem_eq_orderedInternalGapWithNext`. -/
theorem orderedHeightFiber_internal_gap_zero_constellationGaps (T : ℝ) {i j k : ℕ}
    (hi : i < (orderedPositiveRepresentatives T).length)
    (hj1 : j + 1 < (orderedPositiveRepresentatives T).length)
    (hk : k < (orderedPositiveRepresentatives T).length)
    (hij : i ≤ j) (hjk : j + 1 ≤ k)
    (hik_height : zeroHeight ((orderedPositiveRepresentatives T).get ⟨i, hi⟩)
      = zeroHeight ((orderedPositiveRepresentatives T).get ⟨k, hk⟩))
    (hjC : j < (constellationGaps T).length) :
    (constellationGaps T)[j]'hjC = 0 := by
  have hjlt : j < (orderedPositiveRepresentatives T).length := by omega
  have heqgap := orderedHeightFiber_internal_gap_zero T hi hj1 hk hij hjk hik_height
  have hgap := constellationGaps_getElem_eq_orderedInternalGapWithNext T j hjC
  unfold orderedInternalGapWithNext at hgap
  rw [dif_pos hjlt, dif_pos hj1] at hgap
  have hdiff : zeroHeight ((orderedPositiveRepresentatives T).get ⟨j + 1, hj1⟩)
      - zeroHeight ((orderedPositiveRepresentatives T).get ⟨j, hjlt⟩) = 0 := by
    rw [heqgap]; ring
  rw [hdiff] at hgap
  exact (Option.some.inj hgap).symm

/-! ## 5. Comptage : exactement `h - 1` écarts internes nuls dans un bloc de cardinal `h` -/

/-- **Comptage exact.** Pour un bloc réel `[i, k]` de la vue ordonnée dont les extrémités
partagent la même hauteur (donc, par le lemme de sandwich, dont TOUS les `k - i + 1` membres
partagent cette hauteur), chaque position interne `j ∈ [i, k)` porte un écart nul de
`constellationGaps T`. -/
theorem orderedHeightFiber_internal_zero_gap_forall (T : ℝ) {i k : ℕ}
    (hi : i < (orderedPositiveRepresentatives T).length)
    (hk : k < (orderedPositiveRepresentatives T).length)
    (hik_height : zeroHeight ((orderedPositiveRepresentatives T).get ⟨i, hi⟩)
      = zeroHeight ((orderedPositiveRepresentatives T).get ⟨k, hk⟩)) :
    ∀ j ∈ Finset.Ico i k, ∃ hjC : j < (constellationGaps T).length,
      (constellationGaps T)[j]'hjC = 0 := by
  intro j hj
  rw [Finset.mem_Ico] at hj
  obtain ⟨hij, hjk⟩ := hj
  have hj1 : j + 1 < (orderedPositiveRepresentatives T).length := by omega
  have hlen := constellationGaps_length_eq T
  have hjC : j < (constellationGaps T).length := by omega
  exact ⟨hjC, orderedHeightFiber_internal_gap_zero_constellationGaps T hi hj1 hk hij hjk
    hik_height hjC⟩

/-- **Corollaire de cardinal.** `Finset.Ico i k` a exactement `k - i` éléments : ce sont
exactement `h - 1` positions internes nulles pour un bloc de cardinal `h = k - i + 1`.
Formulation directe de « une fibre de hauteur de cardinal `h` porte exactement `h - 1` écarts
internes nuls ». -/
theorem orderedHeightFiber_internal_zero_gap_card (i k : ℕ) :
    (Finset.Ico i k).card = k - i :=
  Nat.card_Ico i k

end RhGap
