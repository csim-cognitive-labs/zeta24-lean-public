/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round27FField33ProducerAudit
import RhGapCriterion.Round26BASemanticIntruderChain

/-!
# Round 27-G — réparation d'alignement sémantique après audit de Round27A–F

Ce module NE cherche PAS un nouveau producteur de `field33`.
Il corrige quatre surinterprétations détectées après la réimplémentation Round27 :

1. le trouble collectif sémantique est une propriété de la constellation ORDONNÉE ;
   `card ≥ 2` dans une fibre de hauteur n'en est qu'une projection ;
2. le partenariat global doit exposer explicitement les DEUX directions de détermination ;
3. la fenêtre zéro de `DecoupledZeroPrimeCapture` n'est pas la localisation individuelle
   du couple : le contexte individuel reste inchangé quand `zeroStart/zeroLength` changent ;
4. la différence propre est d'abord une séparation intrinsèque du couple, dont la coordonnée
   radiale `Re rho - 1/2` est une lecture dérivée.

Aucune propriété terminale n'est ajoutée. Aucune conjecture. Aucune égalité orientée.
-/

open Complex Finset

noncomputable section

namespace RhGap

/-! ## 1 — le trouble collectif ORDONNÉ, déjà contenu dans les théorèmes historiques -/

/-- Un trouble collectif minimal dans la constellation ordonnée : un passage successif réel
possède un écart vertical nul et la fenêtre locale de deux membres qui porte ce passage existe.

Ce type ne dit RIEN sur un rang premier et ne crée aucun appariement zéro↔premier. -/
structure OrderedConstellationTrouble (T : ℝ) where
  gapIndex : ℕ
  gapIndex_lt : gapIndex < (constellationGaps T).length
  twoMemberWindow : gapIndex + (1 + 1) ≤ (positiveRepresentatives T).card
  gap_eq_zero : (constellationGaps T)[gapIndex]'gapIndex_lt = 0
  orderedGap_eq_zero : orderedInternalGapWithNext T gapIndex = some 0

/-- Tout représentant positif hors ligne produit un trouble collectif ordonné réel.
C'est uniquement un repackaging des théorèmes déjà compilés de Round26BA. -/
theorem orderedConstellationTrouble_of_offline
    (T : ℝ)
    (hoff : ∃ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re ≠ 1 / 2) :
    Nonempty (OrderedConstellationTrouble T) := by
  obtain ⟨z, hz, hzero⟩ := offline_produces_indexed_zero_gap T hoff
  have hfull := zero_gap_index_has_two_member_window T hz
  have hpos := constellationGaps_getElem_eq_orderedInternalGapWithNext T z hz
  have hord : orderedInternalGapWithNext T z = some 0 := by
    rw [hpos, hzero]
  exact ⟨⟨z, hz, hfull, hzero, hord⟩⟩

/-! ## 2 — bidirectionnalité explicite du partenariat global -/

/-- La direction premiers→zéros appartient explicitement au nouvel objet global : toute
continuation déterminée par l'histoire première redonne exactement SA source zéro.

Round27C portait déjà zéro→premiers ; ce théorème remet la seconde direction du §40 dans la
même API sans ajouter de donnée ni d'hypothèse. -/
theorem GlobalZeroPrimePartnership.prime_history_determines_zero_source
    (G : GlobalZeroPrimePartnership)
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) :
    primeDeterminedZeroSource F = G.source := by
  rw [G.source_eq]
  exact primeDeterminedZeroSource_eq_canonical F hF

/-! ## 3 — séparation intrinsèque du couple avant lecture radiale -/

namespace MirrorPairDefect

/-- Différence propre intrinsèque du couple : séparation latérale signée entre ses DEUX
membres. Elle ne mentionne pas la tour, le bloc ni l'opérateur. -/
def signedSeparation (D : MirrorPairDefect) : ℝ :=
  (D.zero : ℂ).re - (D.mirror : ℂ).re

/-- La coordonnée radiale utilisée par la tour est exactement la moitié de la séparation
intrinsèque. La relation est DÉRIVÉE de la réflexion, pas choisie comme identification de deux
manifestations différentes. -/
theorem signedSeparation_eq_two_mul_radial (D : MirrorPairDefect) :
    D.signedSeparation = 2 * D.radial := by
  rw [signedSeparation, D.mirror_eq, reflectConjZero_re, D.radial_eq]
  ring

end MirrorPairDefect

/-! ## 4 — constructeur à borne de constellation explicite -/

/-- Variante du constructeur Round27D où la borne `T` est fournie par le même contexte de
constellation que le trouble collectif. Elle évite de changer silencieusement de constellation
via `localizedCutoff rho` lorsqu'on compose un témoin sémantique complet. -/
def canonicalLocalizedPartnershipAtCutoff
    (T : ℝ) (ρ : {z : ℂ // IsNontrivialZetaZero z})
    (hT : |(ρ : ℂ).im| < T)
    (B : SelectedPrimeBlock) (zs zl : ℕ) :
    CanonicalLocalizedZeroPrimePartnership T where
  global := canonicalGlobalPartnership
  context := canonicalLocalZeroContext ρ hT
  capture := canonicalDecoupledCapture T zs zl B.pStart B.pLen
  block := B
  defect := canonicalMirrorPairDefect ρ
  directCarrier := canonicalCarrier ρ
  reflectedCarrier := canonicalCarrier (reflectConjZero ρ)
  directFiber := PrimeHeightCrossPairFiber (ρ : ℂ).im (ρ : ℂ).re
  reflectedFiber := PrimeHeightCrossPairFiber (ρ : ℂ).im (1 - (ρ : ℂ).re)
  capture_source := rfl
  capture_height := rfl
  defect_zero := rfl
  block_start := rfl
  block_len := rfl
  directCarrier_eq := rfl
  reflectedCarrier_eq := rfl
  directFiber_eq := rfl
  reflectedFiber_eq := rfl

/-- Un représentant positif est réellement dans la borne de hauteur de sa constellation. -/
theorem positiveRepresentative_height_lt
    {T : ℝ} {ρ : {z : ℂ // IsNontrivialZetaZero z}}
    (hρ : ρ ∈ positiveRepresentatives T) : |(ρ : ℂ).im| < T := by
  unfold positiveRepresentatives at hρ
  rw [Finset.mem_filter, mem_heightConstellation] at hρ
  exact hρ.1

/-! ## 5 — diagnostic : `capture.zeroSide` n'est pas la localisation du couple -/

/-- Changer arbitrairement la fenêtre zéro de la capture ne change PAS le contexte local du
couple. Ce théorème est volontairement un diagnostic : il interdit d'affirmer que
`capture.zeroSide` est la fibre/localisation individuelle du membre. -/
theorem canonicalLocalizedPartnership_context_independent_of_zero_window
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (B : SelectedPrimeBlock)
    (zs₁ zl₁ zs₂ zl₂ : ℕ) :
    (canonicalLocalizedPartnership ρ B zs₁ zl₁).context.members
      = (canonicalLocalizedPartnership ρ B zs₂ zl₂).context.members := by
  rfl

/-- Même diagnostic au niveau terminal du transport : la fenêtre zéro de la capture n'entre
pas dans l'opérateur du partenariat. Le partenariat local dépend du vrai membre et du bloc,
pas de `zeroStart/zeroLength`. -/
theorem canonicalLocalizedPartnership_operator_independent_of_zero_window
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (B : SelectedPrimeBlock)
    (zs₁ zl₁ zs₂ zl₂ : ℕ) :
    (canonicalLocalizedPartnership ρ B zs₁ zl₁).operator
      = (canonicalLocalizedPartnership ρ B zs₂ zl₂).operator := by
  rfl

/-! ## 6 — même cas hors ligne : différence propre + trouble ordonné + partenariat localisé -/

/-- Un MÊME représentant positif hors ligne produit simultanément :

* un partenariat localisé sur la même borne de constellation `T` ;
* son défaut miroir non nul ;
* un trouble collectif successif dans l'histoire ordonnée de cette même constellation.

Le théorème ne prétend PAS que `trouble.gapIndex` est un rang premier, ni même que le passage
nul est littéralement le couple miroir choisi. Il formalise seulement la causalité sémantique
correcte : la présence de CE membre hors ligne force une manifestation collective dans la
MÊME constellation, tandis que son propre défaut est transporté dans son partenariat local. -/
theorem offLine_positive_member_yields_partnership_and_ordered_trouble
    (T : ℝ) (ρ : {z : ℂ // IsNontrivialZetaZero z})
    (hρmem : ρ ∈ positiveRepresentatives T)
    (hoff : (ρ : ℂ).re ≠ 1 / 2)
    (B : SelectedPrimeBlock) (zs zl : ℕ) :
    ∃ (P : CanonicalLocalizedZeroPrimePartnership T)
      (C : OrderedConstellationTrouble T),
      P.zero = ρ ∧ P.block = B ∧ P.defect.radial ≠ 0 := by
  have hT : |(ρ : ℂ).im| < T := positiveRepresentative_height_lt hρmem
  let P := canonicalLocalizedPartnershipAtCutoff T ρ hT B zs zl
  obtain ⟨C⟩ := orderedConstellationTrouble_of_offline T ⟨ρ, hρmem, hoff⟩
  refine ⟨P, C, rfl, rfl, ?_⟩
  dsimp [P, canonicalLocalizedPartnershipAtCutoff, canonicalMirrorPairDefect]
  intro hzero
  apply hoff
  linarith

end RhGap

#check RhGap.OrderedConstellationTrouble
#check RhGap.orderedConstellationTrouble_of_offline
#check RhGap.GlobalZeroPrimePartnership.prime_history_determines_zero_source
#check RhGap.MirrorPairDefect.signedSeparation
#check RhGap.MirrorPairDefect.signedSeparation_eq_two_mul_radial
#check RhGap.canonicalLocalizedPartnershipAtCutoff
#check RhGap.canonicalLocalizedPartnership_context_independent_of_zero_window
#check RhGap.canonicalLocalizedPartnership_operator_independent_of_zero_window
#check RhGap.offLine_positive_member_yields_partnership_and_ordered_trouble
