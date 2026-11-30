/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.CoupledRigidGrammar
import RhGapCriterion.Round26B4OrderedGapPositionInterface

/-!
# Tour 10BA — raccord sémantique fenêtré, rigidités R1–R10

Ce module traduit la nouvelle histoire sémantique AVANT toute rigidité terminale.
Il ne prouve pas RH.

Correction de portée essentielle : on ne confronte pas « toute la constellation » à
un bloc premier de longueur arbitraire. Un raccord porte explicitement :

* une fenêtre de `K+1` vrais membres zéro ;
* exactement `K` passages successifs de cette fenêtre ;
* un bloc premier de exactement `K` places ;
* une bijection ordonnée passage ↔ place.

Ainsi R1–R10 ne peuvent plus être satisfaites en oubliant la couverture des passages.
Aucune propriété de progression n'est transférée par cette bijection : ce transfert est
le verrou séparé audité dans `Round26BASemanticIntruderChain`.
-/

noncomputable section

open Complex Finset BigOperators

namespace RhGap

/-- Fenêtre de `K+1` vrais membres : elle porte `K` passages successifs. -/
def zeroPassageWindow (T : ℝ) (z K : ℕ) :
    List {ρ : ℂ // IsNontrivialZetaZero ρ} :=
  constellationWindow T z (K + 1)

/-- Les `K` passages de la fenêtre, lus comme vrais écarts successifs de hauteur. -/
def zeroPassageGaps (T : ℝ) (z K : ℕ) : List ℝ :=
  constellationWindowGaps T z (K + 1)

/-- Une fenêtre pleine contient exactement `K+1` membres. -/
theorem zeroPassageWindow_length (T : ℝ) (z K : ℕ)
    (hfull : z + (K + 1) ≤ (positiveRepresentatives T).card) :
    (zeroPassageWindow T z K).length = K + 1 := by
  unfold zeroPassageWindow
  exact constellationWindow_length T z (K + 1) hfull

/-- Une fenêtre pleine de `K+1` membres porte exactement `K` passages. -/
theorem zeroPassageGaps_length (T : ℝ) (z K : ℕ)
    (hfull : z + (K + 1) ≤ (positiveRepresentatives T).card) :
    (zeroPassageGaps T z K).length = K := by
  unfold zeroPassageGaps
  rw [constellationWindowGaps_length T z (K + 1) hfull]
  omega

/-- La fenêtre réelle n'introduit aucun doublon de membre. -/
theorem zeroPassageWindow_nodup (T : ℝ) (z K : ℕ) :
    (zeroPassageWindow T z K).Nodup := by
  unfold zeroPassageWindow constellationWindow
  exact ((orderedPositiveRepresentatives_nodup T).drop (i := z)).take (i := K + 1)

/-- L'ordre hauteur puis partie réelle reste celui de la constellation dans toute fenêtre. -/
theorem zeroPassageWindow_ordered (T : ℝ) (z K : ℕ) :
    (zeroPassageWindow T z K).Pairwise
      (fun ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ} => (ρ : ℂ).im < (σ : ℂ).im ∨
        ((ρ : ℂ).im = (σ : ℂ).im ∧ (ρ : ℂ).re < (σ : ℂ).re)) := by
  unfold zeroPassageWindow constellationWindow
  exact ((orderedPositiveRepresentatives_pairwise_lt_human T).drop (i := z)).take (i := K + 1)

/-- Les passages sont définitionnellement les différences successives des hauteurs de la
même fenêtre ; aucune différence entre paires non successives n'est introduite. -/
theorem zeroPassageGaps_are_successive (T : ℝ) (z K : ℕ) :
    zeroPassageGaps T z K
      = List.zipWith (fun a b => b - a)
          (constellationWindowHeights T z (K + 1))
          (constellationWindowHeights T z (K + 1)).tail := rfl

/-- Rang premier absolu d'une place interne d'un bloc commençant au rang `n`. -/
def rankedPrimePlace (n i : ℕ) : ℕ := n + i

/-- L'addition d'un rang de départ ne fusionne aucun rang interne. -/
theorem rankedPrimePlace_injective (n : ℕ) : Function.Injective (rankedPrimePlace n) := by
  intro i j hij
  unfold rankedPrimePlace at hij
  omega

/--
Raccord structurel R1–R10.

`z` est le rang de départ de la fenêtre dans la constellation réelle.
`n` est le rang de départ du bloc dans l'histoire première.
`K` est le nombre commun de PASSAGES/PLACES.

Le type ne prétend pas que `z = n`, ni qu'une hauteur détermine `n`. Il demande seulement
une couverture explicite des `K` passages par `K` places via `placeOfPassage`.
-/
structure SemanticStructuralRaccord (T : ℝ) (z n K : ℕ) where
  /-- La fenêtre zéro est réellement pleine : `K+1` membres sont disponibles. -/
  zero_window_full : z + (K + 1) ≤ (positiveRepresentatives T).card

  coupled : CoupledRigidGrammar T n K

  zeroWindow : List {ρ : ℂ // IsNontrivialZetaZero ρ}
  zeroPassages : List ℝ

  /-- R1 — exactement les `K+1` vrais membres successifs de la fenêtre sont conservés. -/
  r1_members_preserved : zeroWindow = zeroPassageWindow T z K
  r1_member_count : zeroWindow.length = K + 1

  /-- R2 — aucun membre de la fenêtre n'est dupliqué. -/
  r2_member_uniqueness : zeroWindow.Nodup

  /-- R3 — l'ordre canonique hauteur puis partie réelle est conservé dans la fenêtre. -/
  r3_member_order :
    zeroWindow.Pairwise
      (fun ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ} => (ρ : ℂ).im < (σ : ℂ).im ∨
        ((ρ : ℂ).im = (σ : ℂ).im ∧ (ρ : ℂ).re < (σ : ℂ).re))

  /-- R4 — exactement les vrais écarts successifs de CETTE fenêtre sont les passages. -/
  r4_successive_passages_exact : zeroPassages = zeroPassageGaps T z K
  r4_passage_count : zeroPassages.length = K

  /-- Chaque passage de la fenêtre reçoit une place du bloc premier. -/
  placeOfPassage : Fin K → Fin K

  /-- R5 — couverture sans perte ni fusion : passage↔place est bijective. -/
  r5_passage_place_bijective : Function.Bijective placeOfPassage

  /-- R5 (ordre) — l'ordre des passages devient l'ordre des places. -/
  r5_passage_place_order : ∀ i j : Fin K, i.1 < j.1 →
    (placeOfPassage i).1 < (placeOfPassage j).1

  /-- R6 — toute place ciblée porte la transition exacte du bloc premier. -/
  r6_transition_exact : ∀ i : Fin K,
    coupled.full.core.primeTransition (placeOfPassage i)
      = coupled.full.core.prime.block.transitions (placeOfPassage i)

  /-- R7 — pattern et famille des places sont ceux du bloc canonique, pas des choix ad hoc. -/
  r7_pattern_and_family_exact :
    coupled.full.core.primePattern = coupled.full.core.prime.block.pattern ∧
    coupled.full.core.primeFamily = coupled.full.core.prime.block.family

  /-- R8 — le bord de sortie de ce bloc rejoint exactement l'entrée du bloc suivant. -/
  r8_boundary_exact : blockExitState n K = blockEntryState (n + K)

  /-- R9 — occurrences de patterns/familles/transitions conservées globalement. -/
  r9_occurrences_exact :
    (∀ (w : ℕ) (S : PatternShape w),
      patternOccurrenceSet zerosPrimePosition zerosPrimeGap w S
        = patternOccurrenceSet p gnat w S) ∧
    (∀ (w : ℕ) (f : Fin w → ℕ),
      familyOccurrenceSet zerosPrimeGap w f = familyOccurrenceSet gnat w f) ∧
    (∀ (w : ℕ) (L : List Transform6),
      transitionOccurrenceSet zerosPrimePosition w L = transitionOccurrenceSet p w L)

  /-- R10 — ordre, densités et toute construction count/position/gap sont transportés. -/
  r10_global_transport :
    (zerosPrimePosition = p ∧ StrictMono zerosPrimePosition ∧
        (∀ m : ℕ, zerosPrimeGap m = gnat m)) ∧
    ((∀ m : ℕ, zerosPrimeCount m = piCount m) ∧
        (∀ x : ℝ, zeroReconstructedPiReal x = piReal x) ∧
        (∀ m : ℕ, zeroReconstructedTheta m = θm m) ∧
        (∀ x : ℝ, 2 ≤ x → zeroReconstructedPsi x = Chebyshev.psi x)) ∧
    (∀ {α : Type} (F : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → α),
      F zerosPrimeCount zerosPrimePosition zerosPrimeGap = F piCount p gnat)

/-- Instance structurelle canonique pour N'IMPORTE QUELLE fenêtre zéro pleine et N'IMPORTE
QUEL bloc premier. La bijection de passages aux places est l'identité interne `Fin K`.
Ce choix fournit une interface de rang ; il ne transfère aucune propriété de valeur. -/
def canonicalSemanticStructuralRaccord
    (T : ℝ) (z n K : ℕ)
    (hfull : z + (K + 1) ≤ (positiveRepresentatives T).card)
    (hn : 2 ≤ n) : SemanticStructuralRaccord T z n K := by
  let G := canonicalCoupledRigidGrammar T n K hn
  exact {
    zero_window_full := hfull
    coupled := G
    zeroWindow := zeroPassageWindow T z K
    zeroPassages := zeroPassageGaps T z K
    r1_members_preserved := rfl
    r1_member_count := zeroPassageWindow_length T z K hfull
    r2_member_uniqueness := zeroPassageWindow_nodup T z K
    r3_member_order := zeroPassageWindow_ordered T z K
    r4_successive_passages_exact := rfl
    r4_passage_count := zeroPassageGaps_length T z K hfull
    placeOfPassage := fun i => i
    r5_passage_place_bijective := by
      constructor
      · intro a b h; exact h
      · intro y; exact ⟨y, rfl⟩
    r5_passage_place_order := by
      intro i j hij
      exact hij
    r6_transition_exact := by
      intro i
      exact congrFun G.full.core.primeTransition_exact i
    r7_pattern_and_family_exact :=
      ⟨G.full.core.primePattern_exact, G.full.core.primeFamily_exact⟩
    r8_boundary_exact := G.full.adjacent_boundary
    r9_occurrences_exact :=
      ⟨G.full.pattern_occurrence_transport,
        G.full.family_occurrence_transport,
        G.full.transition_occurrence_transport⟩
    r10_global_transport :=
      ⟨G.full.reconstructed_order,
        G.full.reconstructed_density,
        G.full.universal_count_position_gap_transport⟩
  }

/-- Rang premier absolu réellement attribué au passage `i`. -/
def SemanticStructuralRaccord.primeRankOfPassage
    {T : ℝ} {z n K : ℕ} (R : SemanticStructuralRaccord T z n K) (i : Fin K) : ℕ :=
  rankedPrimePlace n (R.placeOfPassage i).1

/-- A — toute place première attribuée à un passage porte un véritable gap strictement positif. -/
theorem SemanticStructuralRaccord.prime_place_progresses
    {T : ℝ} {z n K : ℕ} (R : SemanticStructuralRaccord T z n K) (i : Fin K) :
    0 < R.coupled.full.core.primeGap (R.placeOfPassage i) := by
  exact Nat.pos_of_ne_zero (R.coupled.full.core.primeGap_ne_zero (R.placeOfPassage i))

/-- Contrôle critique E030 : même une place de famille `0` reste strictement progressive. -/
theorem SemanticStructuralRaccord.family_zero_still_progresses
    {T : ℝ} {z n K : ℕ} (R : SemanticStructuralRaccord T z n K) (i : Fin K)
    (_h0 : R.coupled.full.core.primeFamily (R.placeOfPassage i) = 0) :
    0 < R.coupled.full.core.primeGap (R.placeOfPassage i) :=
  R.prime_place_progresses i

/-- Les quatre transitions sont les seules transitions admises à toute place attribuée. -/
theorem SemanticStructuralRaccord.only_four_transitions
    {T : ℝ} {z n K : ℕ} (R : SemanticStructuralRaccord T z n K) (i : Fin K) :
    R.coupled.full.core.primeTransition (R.placeOfPassage i) = Transform6.tau11 ∨
    R.coupled.full.core.primeTransition (R.placeOfPassage i) = Transform6.tau15 ∨
    R.coupled.full.core.primeTransition (R.placeOfPassage i) = Transform6.tau51 ∨
    R.coupled.full.core.primeTransition (R.placeOfPassage i) = Transform6.tau55 :=
  (R.coupled.full.transition_partition (R.placeOfPassage i)).1

/-- La classe du gap et les états de la transition se déterminent mutuellement à la place. -/
theorem SemanticStructuralRaccord.class_projection
    {T : ℝ} {z n K : ℕ} (R : SemanticStructuralRaccord T z n K) (i : Fin K) :
    (R.coupled.full.core.primeGap (R.placeOfPassage i) % 6 = 0 ↔
      blockState R.coupled.full.core.prime.block ((R.placeOfPassage i).1 + 1)
        = blockState R.coupled.full.core.prime.block (R.placeOfPassage i).1) ∧
    (R.coupled.full.core.primeGap (R.placeOfPassage i) % 6 = 2 ↔
      (blockState R.coupled.full.core.prime.block (R.placeOfPassage i).1 = 5 ∧
        blockState R.coupled.full.core.prime.block ((R.placeOfPassage i).1 + 1) = 1)) ∧
    (R.coupled.full.core.primeGap (R.placeOfPassage i) % 6 = 4 ↔
      (blockState R.coupled.full.core.prime.block (R.placeOfPassage i).1 = 1 ∧
        blockState R.coupled.full.core.prime.block ((R.placeOfPassage i).1 + 1) = 5)) :=
  R.coupled.full.core.prime_class_projection (R.placeOfPassage i)

#print axioms RhGap.zeroPassageWindow_length
#print axioms RhGap.zeroPassageGaps_length
#print axioms RhGap.zeroPassageWindow_nodup
#print axioms RhGap.zeroPassageWindow_ordered
#print axioms RhGap.rankedPrimePlace_injective
#print axioms RhGap.canonicalSemanticStructuralRaccord
#print axioms RhGap.SemanticStructuralRaccord.prime_place_progresses
#print axioms RhGap.SemanticStructuralRaccord.family_zero_still_progresses
#print axioms RhGap.SemanticStructuralRaccord.only_four_transitions
#print axioms RhGap.SemanticStructuralRaccord.class_projection

end RhGap
