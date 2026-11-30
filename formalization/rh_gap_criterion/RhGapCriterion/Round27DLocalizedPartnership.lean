/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round27BSelectedPrimeBlock
import RhGapCriterion.Round27CDecoupledPartnership
import RhGapCriterion.Round26EEGrammarFinitenessSubstitution

/-!
# Round 27-D — le partenariat fibré individuel localisé, porteur unique

Ce module implémente les §§43–54 de la stratégie sémantique. Il assemble les quatre niveaux
séparés des modules 27-A/B/C en UN SEUL porteur et referme les défauts **A, D, E, G** avec
des théorèmes de projection, jamais avec des coïncidences séparées.

## Ce que le type impose

`CanonicalLocalizedZeroPrimePartnership` soude par CHAMPS ce que 10EM laissait implicite :

* `PARTNERSHIP_LOCALIZATION` — le contexte local est la fibre de hauteur du vrai membre, donc
  l'appartenance du couple y est prouvée (défaut A) ;
* `PARTNER_PRIME_BLOCK_SELECTION` — les deux ancrages `block.pStart/pEnd` sont SOUDÉS à la
  fenêtre première de la capture (défaut D) : plus aucun `2,4` silencieux ;
* `GRAMMAR_IDENTITY` — les états, transitions, orientations, entrée, sortie, retour et support
  utilisés par les carriers sont prouvés être les projections du `primeSide` de CE
  partenariat (défaut E) ;
* `DEFECT_PERSISTENCE` — le même `MirrorPairDefect` possède une manifestation de constellation
  et une manifestation radiale, reliées par une chaîne typée et par un théorème d'injectivité
  (défaut G).

Aucun champ terminal. Le type est habité pour tout vrai zéro, donc son existence ne porte
aucune force.
-/

open Complex Matrix Finset

noncomputable section

namespace RhGap

/-! ## §1 — le porteur unique (§43, §44) -/

/-- **Le partenariat canonique zéro↔premier LOCALISÉ sur un vrai couple miroir.**

Tous les champs sont des DONNÉES accompagnées d'identités de provenance. Ce type contient les
quatre niveaux sémantiques séparés et les soude explicitement. Il ne contient aucune
conclusion de criticité, aucune égalité orientée, aucune normalité, aucune unitarité. -/
structure CanonicalLocalizedZeroPrimePartnership (T : ℝ) where
  /-- GLOBAL_ZERO_PRIME_PARTNERSHIP (§37–§40). -/
  global : GlobalZeroPrimePartnership
  /-- LOCAL_ZERO_CONTEXT (§24, §25) : la fibre de hauteur contenant réellement le couple. -/
  context : LocalZeroContext T
  /-- Le support commun des deux histoires, à indices découplés (§38, §42). -/
  capture : DecoupledZeroPrimeCapture
  /-- PARTNER_PRIME_BLOCK : les deux ancrages réels de la tour (§47, §48). -/
  block : SelectedPrimeBlock
  /-- Le défaut canonique du couple miroir (§30, §35). -/
  defect : MirrorPairDefect
  /-- La branche directe (§51). -/
  directCarrier : CanonicalTrueZeroTransformedGrammarCarrier
  /-- La branche miroir (§51). -/
  reflectedCarrier : CanonicalTrueZeroTransformedGrammarCarrier
  /-- Lecture orientée de la fibre de hauteur au membre. -/
  directFiber : ℂ × ℂ
  /-- Lecture orientée de LA MÊME fibre de hauteur au miroir. -/
  reflectedFiber : ℂ × ℂ
  /-- La capture porte la source du partenariat global. -/
  capture_source : capture.source = global.source
  /-- La capture porte la même borne de constellation que le contexte local. -/
  capture_height : capture.height = T
  /-- Le défaut porte exactement le membre du contexte local. -/
  defect_zero : defect.zero = context.zero
  /-- **SOUDURE DE BLOC (1/2)** : le premier ancrage EST le début de la fenêtre première. -/
  block_start : block.pStart = capture.primeStart
  /-- **SOUDURE DE BLOC (2/2)** : la longueur du bloc EST celle de la fenêtre première. -/
  block_len : block.pLen = capture.primeLength
  /-- La branche directe est le carrier du membre. -/
  directCarrier_eq : directCarrier = canonicalCarrier context.zero
  /-- La branche miroir est le carrier du miroir DU MÊME défaut. -/
  reflectedCarrier_eq : reflectedCarrier = canonicalCarrier defect.mirror
  /-- La lecture directe est prise dans la fibre de hauteur du membre. -/
  directFiber_eq :
    directFiber = PrimeHeightCrossPairFiber (context.zero : ℂ).im (context.zero : ℂ).re
  /-- La lecture miroir est prise dans LA MÊME fibre, à la position réfléchie. -/
  reflectedFiber_eq :
    reflectedFiber = PrimeHeightCrossPairFiber (context.zero : ℂ).im (1 - (context.zero : ℂ).re)

namespace CanonicalLocalizedZeroPrimePartnership

variable {T : ℝ} (P : CanonicalLocalizedZeroPrimePartnership T)

/-- Le vrai membre du partenariat. -/
def zero : {z : ℂ // IsNontrivialZetaZero z} := P.context.zero

/-- Le partenaire miroir du partenariat. -/
def mirror : {z : ℂ // IsNontrivialZetaZero z} := P.defect.mirror

/-- La source du partenariat est canonique. -/
theorem source_canonical : P.capture.source = canonicalZetaZeroSource := by
  rw [P.capture_source]; exact P.global.source_eq

/-- Les deux ancrages du bloc, exprimés depuis la fenêtre première de la capture. -/
theorem block_pEnd : P.block.pEnd = P.capture.primeStart + P.capture.primeLength := by
  rw [SelectedPrimeBlock.pEnd, P.block_start, P.block_len]

/-- **TEST BLOCK-IDENTITY.** Le bloc utilisé par la tour et les carriers est EXACTEMENT celui
de la fenêtre première portée par la capture de ce partenariat. Plus aucun indice câblé. -/
theorem block_identity :
    P.block.pStart = P.capture.primeStart
      ∧ P.block.pEnd = P.capture.primeStart + P.capture.primeLength :=
  ⟨P.block_start, P.block_pEnd⟩

/-! ## §2 — TEST WINDOW-MEMBERSHIP : le vrai couple est DANS le contexte local utilisé -/

theorem zero_mem_context : (P.zero : ℂ) ∈ P.context.members :=
  P.context.zero_mem_members

theorem mirror_mem_context : (P.mirror : ℂ) ∈ P.context.members := by
  rw [mirror, P.defect.mirror_eq, P.defect_zero]
  exact P.context.mirror_mem_members

/-- **La localisation du partenariat sur le vrai couple, entièrement prouvée.**
Contrairement à `Round26FR.carrier_pair_localizes_captured_true_pair`, l'appartenance porte
sur le contexte local RÉELLEMENT utilisé, pas sur la tranche globale de hauteur. -/
theorem localizes_true_pair :
    P.directCarrier.basePoint = P.zero
      ∧ P.reflectedCarrier.basePoint = P.mirror
      ∧ (P.zero : ℂ) ∈ P.context.members
      ∧ (P.mirror : ℂ) ∈ P.context.members := by
  refine ⟨?_, ?_, P.zero_mem_context, P.mirror_mem_context⟩
  · rw [P.directCarrier_eq]; rfl
  · rw [P.reflectedCarrier_eq]; rfl

/-- Les deux branches partagent la même hauteur (§52). -/
theorem same_height : (P.mirror : ℂ).im = (P.zero : ℂ).im := by
  rw [mirror, zero, ← P.defect_zero]; exact P.defect.same_height

/-- Les deux branches portent des déviations opposées (§52). -/
theorem opposite_radial : (P.mirror : ℂ).re - 1 / 2 = -P.defect.radial := P.defect.mirror_radial

/-- La différence propre du partenariat est celle de son membre. -/
theorem radial_eq : P.defect.radial = (P.zero : ℂ).re - 1 / 2 := by
  rw [P.defect.radial_eq, zero, ← P.defect_zero]

/-! ## §3 — TEST GRAMMAR-IDENTITY : les carriers projettent le `primeSide` de CE partenariat

C'est la réparation du défaut E. Chaque projection est prouvée depuis
`P.capture.primeSide`, pas depuis un objet canonique global coïncidant séparément. -/

/-- **États.** L'état grammatical utilisé par la branche directe au rang `i` du bloc est
calculé depuis la position du `primeSide` de CE partenariat. -/
theorem directCarrier_state_from_primeSide (i : Fin P.capture.primeLength) :
    P.directCarrier.state (P.block.pStart + i.1)
      = 1 - 2 * (grammarPotentialV2 (P.capture.primeSide.positions i % 6) : ℝ) := by
  rw [P.directCarrier_eq, P.capture.primeSide_positions P.source_canonical i, P.block_start]
  rfl

/-- La branche miroir utilise LA MÊME grammaire, projetée du MÊME `primeSide`. -/
theorem reflectedCarrier_state_from_primeSide (i : Fin P.capture.primeLength) :
    P.reflectedCarrier.state (P.block.pStart + i.1)
      = 1 - 2 * (grammarPotentialV2 (P.capture.primeSide.positions i % 6) : ℝ) := by
  rw [P.reflectedCarrier_eq, P.capture.primeSide_positions P.source_canonical i, P.block_start]
  rfl

/-- **Orientations.** L'indicateur orienté au rang `i` du bloc est décidé par la transition du
`primeSide` de CE partenariat. -/
theorem orientedIndicator_from_primeSide (τ : Transform6) (i : Fin P.capture.primeLength) :
    grammarTransformIndicator τ (P.block.pStart + i.1)
      = if P.capture.primeSide.transitions i = τ then 1 else 0 := by
  rw [P.capture.primeSide_transitions P.source_canonical i, P.block_start]
  rfl

/-- **Transition signée.** La transition orientée signée de la branche directe est déterminée
par la seule transition du `primeSide` de CE partenariat. -/
theorem directCarrier_signedTransition_from_primeSide (i : Fin P.capture.primeLength) :
    P.directCarrier.signedTransition (P.block.pStart + i.1)
      = (if P.capture.primeSide.transitions i = Transform6.tau15 then 1 else 0)
        - (if P.capture.primeSide.transitions i = Transform6.tau51 then 1 else 0) := by
  rw [P.directCarrier_eq]
  simp only [canonicalCarrier_signedTransition]
  rw [P.orientedIndicator_from_primeSide Transform6.tau15 i,
    P.orientedIndicator_from_primeSide Transform6.tau51 i]

/-- La branche miroir porte la MÊME transition signée : les deux orientations viennent du même
bloc partenaire (§51). -/
theorem reflectedCarrier_signedTransition_eq_direct (n : ℕ) :
    P.reflectedCarrier.signedTransition n = P.directCarrier.signedTransition n := by
  rw [P.directCarrier_eq, P.reflectedCarrier_eq]; rfl

/-- **Entrée du bloc (§17).** L'état d'entrée grammatical du premier ancrage EST l'entrée du
`primeSide` de CE partenariat. -/
theorem block_entry_from_primeSide :
    p P.block.pStart % 6 = P.capture.primeSide.entry := by
  rw [P.capture.primeSide_entry P.source_canonical, P.block_start]

/-- **Sortie du bloc (§17).** L'état de sortie du second ancrage EST la sortie du `primeSide`
de CE partenariat. -/
theorem block_exit_from_primeSide :
    p P.block.pEnd % 6 = P.capture.primeSide.exitState := by
  rw [P.capture.primeSide_exit P.source_canonical, P.block_pEnd]

/-- **Retour grammatical du bloc (§50).** Lorsque l'entrée et la sortie du `primeSide` de CE
partenariat coïncident, l'holonomie grammaticale du bloc vaut exactement `1`. C'est le retour
sémantique, lu sur les ancrages réels du partenariat. -/
theorem block_grammatical_return
    (h : P.capture.primeSide.entry = P.capture.primeSide.exitState) :
    (∏ n ∈ Finset.Ico P.block.pStart P.block.pEnd, (1 - 2 * cross n)) = 1 := by
  refine prod_one_sub_two_cross_of_return P.block.start_ge_two P.block.start_lt_end.le ?_
  have hs : sigma P.block.pStart = 1 - 2 * (grammarPotentialV2 (p P.block.pStart % 6) : ℝ) :=
    rfl
  have he : sigma P.block.pEnd = 1 - 2 * (grammarPotentialV2 (p P.block.pEnd % 6) : ℝ) := rfl
  rw [hs, he, P.block_entry_from_primeSide, P.block_exit_from_primeSide, h]

/-! ## §4 — la tour du bloc sélectionné et les deux branches (§45–§51) -/

/-- Le transport orienté du partenariat, sur SES deux ancrages. -/
def transport : Matrix (Fin 2) (Fin 2) ℂ := BlockCrossTransport P.block (P.zero : ℂ)

/-- L'opérateur orienté du partenariat, phase de hauteur commune retirée. -/
def operator : Matrix (Fin 2) (Fin 2) ℂ := BlockCrossOperator P.block (P.zero : ℂ)

/-- **Branche directe.** L'holonomie de la branche directe sur les ancrages du partenariat EST
l'entrée `(0,1)` de son transport. -/
theorem direct_holonomy :
    P.directCarrier.toBlockHolonomy P.block.pStart P.block.pEnd = P.transport 0 1 := by
  rw [P.directCarrier_eq, transport]
  exact canonicalCarrier_blockHolonomy_eq_transport_zero_one P.block P.zero

/-- **Branche miroir.** L'holonomie de la branche miroir sur LES MÊMES ancrages EST l'entrée
`(1,0)` du MÊME transport. -/
theorem reflected_holonomy :
    P.reflectedCarrier.toBlockHolonomy P.block.pStart P.block.pEnd = P.transport 1 0 := by
  have hm : P.defect.mirror = reflectConjZero P.zero := by
    rw [P.defect.mirror_eq, P.defect_zero]; rfl
  change P.reflectedCarrier.toBlockHolonomy P.block.pStart P.block.pEnd
      = BlockCrossTransport P.block (P.zero : ℂ) 1 0
  rw [P.reflectedCarrier_eq, hm]
  exact canonicalCarrier_reflected_blockHolonomy_eq_transport_one_zero P.block P.zero

/-- **Le transport du partenariat est entièrement reconstruit depuis ses deux branches.**
Aucune donnée externe n'intervient (§53). -/
theorem transport_eq_branch_holonomies :
    P.transport
      = !![0, P.directCarrier.toBlockHolonomy P.block.pStart P.block.pEnd;
           P.reflectedCarrier.toBlockHolonomy P.block.pStart P.block.pEnd, 0] := by
  rw [P.direct_holonomy, P.reflected_holonomy]
  change BlockCrossTransport P.block (P.zero : ℂ)
      = !![0, BlockCrossTransport P.block (P.zero : ℂ) 0 1;
           BlockCrossTransport P.block (P.zero : ℂ) 1 0, 0]
  rw [BlockCrossTransport]
  norm_num [Matrix.etaExpand_eq]

/-! ## §5 — TEST DEFECT-PERSISTENCE (défaut G)

La chaîne complète : `MirrorPairDefect` → constellation → partenariat localisé →
bloc/ancrages → tour → carriers → transport orienté → manifestation radiale. -/

/-- **Manifestation radiale du défaut, branche directe.** -/
theorem operator_zero_one_eq_defect :
    P.operator 0 1 = ((P.block.ratio ^ (-P.defect.radial) : ℝ) : ℂ) := by
  change BlockCrossOperator P.block (P.zero : ℂ) 0 1 = _
  rw [blockCrossOperator_zero_one, P.radial_eq]

/-- **Manifestation radiale du défaut, branche miroir.** Les deux branches portent le défaut
avec des signes opposés : la différence propre survit intégralement au transport. -/
theorem operator_one_zero_eq_defect :
    P.operator 1 0 = ((P.block.ratio ^ P.defect.radial : ℝ) : ℂ) := by
  change BlockCrossOperator P.block (P.zero : ℂ) 1 0 = _
  rw [blockCrossOperator_one_zero, P.radial_eq]

/-- **INJECTIVITÉ DE LA PERSISTANCE.** La différence propre est intégralement RECOUVRABLE
depuis la manifestation radiale : la tour ne perd rien du défaut. C'est l'exigence de
persistance du §36, énoncée comme théorème et non comme vœu. -/
theorem radial_defect_recovered_from_operator
    (Q : CanonicalLocalizedZeroPrimePartnership T)
    (hblock : Q.block = P.block) (h : Q.operator 0 1 = P.operator 0 1) :
    Q.defect.radial = P.defect.radial := by
  rw [Q.operator_zero_one_eq_defect, P.operator_zero_one_eq_defect, hblock] at h
  have hr : P.block.ratio ^ (-Q.defect.radial) = P.block.ratio ^ (-P.defect.radial) := by
    exact_mod_cast h
  have := P.block.rpow_injective hr
  linarith

/-- **LES DEUX MANIFESTATIONS DU MÊME DÉFAUT, jamais identifiées.**

Un seul objet `P.defect` produit :

* une manifestation de CONSTELLATION — au moins deux membres distincts à la même hauteur dans
  le contexte local (§§31–33) ;
* une manifestation RADIALE — les deux lectures orientées du transport diffèrent (§35, §52) ;

et l'écart vertical interne reste NUL, donc les deux manifestations ne sont jamais la même
valeur numérique. C'est exactement l'implémentation demandée par l'audit F. -/
theorem defect_two_manifestations (h : P.defect.radial ≠ 0) :
    2 ≤ P.context.members.card
      ∧ P.operator 0 1 ≠ P.operator 1 0
      ∧ P.defect.verticalGap = 0
      ∧ P.defect.radial ≠ P.defect.verticalGap := by
  refine ⟨P.defect.two_le_localContext_card P.context P.defect_zero.symm h, ?_, ?_, ?_⟩
  · rw [P.operator_zero_one_eq_defect, P.operator_one_zero_eq_defect]
    intro hEq
    have hr : P.block.ratio ^ (-P.defect.radial) = P.block.ratio ^ P.defect.radial := by
      exact_mod_cast hEq
    have hd : -P.defect.radial = P.defect.radial := P.block.rpow_injective hr
    exact h (by linarith)
  · exact P.defect.verticalGap_eq_zero
  · rw [P.defect.verticalGap_eq_zero]; exact h

end CanonicalLocalizedZeroPrimePartnership

/-! ## §6 — l'instance canonique : le partenariat existe pour tout vrai couple -/

/-- Le cutoff canonique déterminé par le membre lui-même. Aucun paramètre arbitraire. -/
def localizedCutoff (ρ : {z : ℂ // IsNontrivialZetaZero z}) : ℝ := |(ρ : ℂ).im| + 1

theorem zero_height_lt_localizedCutoff (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    |(ρ : ℂ).im| < localizedCutoff ρ := by
  unfold localizedCutoff; linarith

/-- **Le partenariat localisé canonique d'un vrai zéro**, sur un bloc premier sélectionné
quelconque et une fenêtre zéro quelconque. Les indices zéro et premier restent découplés. -/
def canonicalLocalizedPartnership
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (B : SelectedPrimeBlock) (zs zl : ℕ) :
    CanonicalLocalizedZeroPrimePartnership (localizedCutoff ρ) where
  global := canonicalGlobalPartnership
  context := canonicalLocalZeroContext ρ (zero_height_lt_localizedCutoff ρ)
  capture := canonicalDecoupledCapture (localizedCutoff ρ) zs zl B.pStart B.pLen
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

/-- **Le partenariat localisé existe pour tout vrai zéro, tout bloc et toute fenêtre zéro.**
Son existence ne porte donc aucune force terminale, et les indices restent libres. -/
theorem canonicalLocalizedPartnership_exists
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (B : SelectedPrimeBlock) (zs zl : ℕ) :
    ∃ P : CanonicalLocalizedZeroPrimePartnership (localizedCutoff ρ),
      P.zero = ρ ∧ P.block = B ∧ P.capture.zeroStart = zs ∧ P.capture.zeroLength = zl :=
  ⟨canonicalLocalizedPartnership ρ B zs zl, rfl, rfl, rfl, rfl⟩

end RhGap

#check @RhGap.CanonicalLocalizedZeroPrimePartnership
#check @RhGap.CanonicalLocalizedZeroPrimePartnership.localizes_true_pair
#check @RhGap.CanonicalLocalizedZeroPrimePartnership.block_identity
#check @RhGap.CanonicalLocalizedZeroPrimePartnership.directCarrier_state_from_primeSide
#check @RhGap.CanonicalLocalizedZeroPrimePartnership.orientedIndicator_from_primeSide
#check @RhGap.CanonicalLocalizedZeroPrimePartnership.block_grammatical_return
#check @RhGap.CanonicalLocalizedZeroPrimePartnership.radial_defect_recovered_from_operator
#check @RhGap.CanonicalLocalizedZeroPrimePartnership.defect_two_manifestations
#check @RhGap.canonicalLocalizedPartnership_exists
