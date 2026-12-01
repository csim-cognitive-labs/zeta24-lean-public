/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round27DLocalizedPartnership
import RhGapCriterion.Round26ENGrammarTowerZeroFidelityObject

/-!
# Round 27-E — le TDD des 33 propriétés DU MÊME partenariat localisé

Ce module implémente les §§58–62 et répare le **défaut H** de l'audit.

## Défaut réparé (audit H)

`GrammarTowerZeroFidelityObject` possède 33 champs, mais ce sont 33 propositions AMBIANTES
universelles ; ajouter `CanonicalFiberedPartnershipProvenance` au champ 24 ne transforme pas
les 32 autres en propriétés d'un paramètre commun.

`FiberedPartnershipTDD P` est un `Prop` PARAMÉTRÉ par le partenariat localisé `P`. Chacun de
ses 33 champs mentionne `P` : son membre, son miroir, son défaut, son bloc, sa capture, ses
deux carriers, ses deux fibres, son transport, son opérateur.

```text
TDD_FIELD_COUNT = 33          (exactement, aucun champ 34)
fields 1..32   = nonterminaux, PROUVÉS pour tout P
field 33       = fidélité orientée de P (ouvert)
SUBJECT        = le paramètre P, pas un champ
```

L'identité du sujet n'est PAS une 34e propriété : c'est le paramètre du type.

## Note d'honnêteté sur trois champs

Trois rôles historiques (13 `inverseTransition`, 14 `crossNonCoboundary`, 20
`grammarTowerSupport`) reposent sur des faits de grammaire universels. Ils sont ici énoncés
en DEUX temps : d'abord la projection qui identifie l'objet de `P` concerné, puis le fait
grammatical sur cet objet. Ils sont donc bien des propriétés de `P` et non des propositions
flottantes, sans exagérer leur force.
-/

open Complex Matrix Finset

noncomputable section

namespace RhGap

namespace CanonicalLocalizedZeroPrimePartnership

variable {T : ℝ} (P : CanonicalLocalizedZeroPrimePartnership T)

/-! ## §1 — les 32 propriétés nonterminales, prouvées pour TOUT `P` -/

theorem tdd_zeroCarrier (n : ℕ) :
    P.directCarrier.toTwistedTower n = trueZeroCarrier P.zero n := by
  rw [P.directCarrier_eq]
  exact canonicalCarrier_toTwistedTower_eq_trueZeroCarrier _ n

theorem tdd_individualMember :
    primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re = (P.zero : ℂ) :=
  primeHeightFiberPoint_self _

theorem tdd_reflectedZero : IsNontrivialZetaZero (P.mirror : ℂ) := P.mirror.property

theorem tdd_sameHeight : (P.mirror : ℂ).im = (P.zero : ℂ).im := P.same_height

theorem tdd_reflectedRadial : (P.mirror : ℂ).re = 1 - (P.zero : ℂ).re := by
  have hm : P.mirror = reflectConjZero P.zero := by
    show P.defect.mirror = _
    rw [P.defect.mirror_eq, P.defect_zero]; rfl
  rw [hm, reflectConjZero_re]

theorem tdd_grammarRigid :
    GrammarRigid (completeGrammarBlockOf piCount p gnat P.block.pStart P.block.pLen) :=
  prime_completeGrammarBlock_rigid _ _ P.block.start_ge_two

theorem tdd_grammarProjection (i : ℕ) :
    (gnat (P.block.pStart + i) % 6 = 0 ↔ p (P.block.pStart + i + 1) % 6
        = p (P.block.pStart + i) % 6)
      ∧ (gnat (P.block.pStart + i) % 6 = 2
        ↔ (p (P.block.pStart + i) % 6 = 5 ∧ p (P.block.pStart + i + 1) % 6 = 1))
      ∧ (gnat (P.block.pStart + i) % 6 = 4
        ↔ (p (P.block.pStart + i) % 6 = 1 ∧ p (P.block.pStart + i + 1) % 6 = 5)) :=
  class_projection_complete (le_trans P.block.start_ge_two (Nat.le_add_right _ _))

theorem tdd_grammarComposition :
    (∏ n ∈ Finset.Ico P.block.pStart P.block.pEnd, (1 - 2 * cross n))
      = sigma P.block.pStart * sigma P.block.pEnd :=
  prod_one_sub_two_cross P.block.start_ge_two P.block.start_lt_end.le

theorem tdd_chi3 :
    chi3 ((p P.block.pStart : ℕ) : ZMod 3) = (sigma P.block.pStart : ℂ) :=
  chi3_natCast_p_eq_sigma P.block.start_ge_two

theorem tdd_inverseTransition :
    (∀ i : Fin P.capture.primeLength, P.capture.primeSide.transitions i
        = transformOf (p (P.block.pStart + i.1) % 6) (p (P.block.pStart + i.1 + 1) % 6))
      ∧ (∀ {s t : ℕ}, (s = 1 ∨ s = 5) → (t = 1 ∨ t = 5) →
        (transformOf s t = Transform6.tau11 ↔ s = 1 ∧ t = 1) ∧
        (transformOf s t = Transform6.tau15 ↔ s = 1 ∧ t = 5) ∧
        (transformOf s t = Transform6.tau51 ↔ s = 5 ∧ t = 1) ∧
        (transformOf s t = Transform6.tau55 ↔ s = 5 ∧ t = 5)) := by
  refine ⟨fun i => ?_, fun hs ht => transformOf_edge_correspondence hs ht⟩
  rw [P.capture.primeSide_transitions P.source_canonical i, P.block_start]

theorem tdd_crossNonCoboundary :
    (P.directCarrier.signedTransition = fun n =>
        grammarTransformIndicator Transform6.tau15 n
          - grammarTransformIndicator Transform6.tau51 n)
      ∧ (∀ psi : ℕ → ℝ,
        ¬ ((grammarCrossV2 1 5 : ℝ) = psi 5 - psi 1
          ∧ (grammarCrossV2 5 1 : ℝ) = psi 1 - psi 5)) := by
  refine ⟨?_, cross_not_coboundary⟩
  funext n
  rw [P.directCarrier_eq]
  rfl

theorem tdd_fiberPair :
    IsNontrivialZetaZero (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re)
      ∧ IsNontrivialZetaZero (primeHeightFiberPoint (P.zero : ℂ).im (1 - (P.zero : ℂ).re))
      ∧ (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re).im
          = (primeHeightFiberPoint (P.zero : ℂ).im (1 - (P.zero : ℂ).re)).im :=
  trueZero_gives_reflected_pair_in_same_primeHeightCrossFiber P.zero.property

theorem tdd_tau15Fiber :
    P.directFiber.1
        = primeGrammarSectorVector
            (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re) Transform6.tau15
      ∧ P.reflectedFiber.1
        = primeGrammarSectorVector
            (primeHeightFiberPoint (P.zero : ℂ).im (1 - (P.zero : ℂ).re)) Transform6.tau15 := by
  rw [P.directFiber_eq, P.reflectedFiber_eq]
  exact ⟨rfl, rfl⟩

theorem tdd_tau51Fiber :
    P.directFiber.2
        = primeGrammarSectorVector
            (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re) Transform6.tau51
      ∧ P.reflectedFiber.2
        = primeGrammarSectorVector
            (primeHeightFiberPoint (P.zero : ℂ).im (1 - (P.zero : ℂ).re)) Transform6.tau51 := by
  rw [P.directFiber_eq, P.reflectedFiber_eq]
  exact ⟨rfl, rfl⟩

theorem tdd_harmonicTower :
    RealizesHarmonicTowerModulus (trueZeroTransportCore P.zero) (P.zero : ℂ) :=
  trueZeroCarrier_realizes_harmonic_tower_modulus P.zero

theorem tdd_towerMultiplier :
    P.directFiber.1
        = ∑' n : ℕ, (grammarTransformIndicator Transform6.tau15 n : ℂ)
            * (((Real.log (p n : ℝ) * ((p n : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ)
                * towerCharacter (p n : ℝ)
                    (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re))
      ∧ P.directFiber.2
        = ∑' n : ℕ, (grammarTransformIndicator Transform6.tau51 n : ℂ)
            * (((Real.log (p n : ℝ) * ((p n : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ)
                * towerCharacter (p n : ℝ)
                    (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re)) := by
  rw [P.directFiber_eq]
  exact primeHeightCrossPairFiber_common_tower_multiplier _ _

theorem tdd_grammarTowerSupport (m : ℕ) :
    ((1 + (sigma P.block.pStart : ℂ) ^ m) ≠ 0 ↔ (sigma P.block.pStart = 1 ∨ Even m))
      ∧ ∀ k : ℕ, (towerCharacter (p P.block.pStart : ℝ) (P.zero : ℂ)) ^ (2 * k)
          = (towerCharacter ((p P.block.pStart : ℝ) ^ 2) (P.zero : ℂ)) ^ k :=
  grammar_selects_tower_support m

theorem tdd_commonTransport :
    P.transport 0 1
        = towerCharacter (p P.block.pEnd : ℝ) (P.zero : ℂ)
            / towerCharacter (p P.block.pStart : ℝ) (P.zero : ℂ)
      ∧ P.transport 1 0
        = towerCharacter (p P.block.pEnd : ℝ) (P.mirror : ℂ)
            / towerCharacter (p P.block.pStart : ℝ) (P.mirror : ℂ) := by
  constructor
  · rw [← P.direct_holonomy, P.directCarrier_eq]
    exact canonicalCarrier_toBlockHolonomy_eq_towerCharacter_ratio _ P.block.start_lt_end.le
  · rw [← P.reflected_holonomy, P.reflectedCarrier_eq]
    exact canonicalCarrier_toBlockHolonomy_eq_towerCharacter_ratio P.defect.mirror
      P.block.start_lt_end.le

theorem tdd_commonHeightPhase :
    blockHeightPhase P.block (P.mirror : ℂ).im = blockHeightPhase P.block (P.zero : ℂ).im
      ∧ blockHeightPhase P.block (P.zero : ℂ).im ≠ 0
      ∧ P.operator = (blockHeightPhase P.block (P.zero : ℂ).im)⁻¹ • P.transport := by
  refine ⟨by rw [P.same_height], blockHeightPhase_ne_zero _ _, rfl⟩

theorem tdd_primeChannel :
    (∀ {γ σ : ℝ}, 1 < σ →
        primeGrammarChannelContinuation (primeHeightFiberPoint γ σ)
          = (grammarSectorPrimeDirichlet Transform6.tau11 (primeHeightFiberPoint γ σ)
              + grammarSectorPrimeDirichlet Transform6.tau55 (primeHeightFiberPoint γ σ))
            + PrimeHeightCrossFiber γ σ)
      ∧ P.capture.primeSide
          = completeGrammarBlockOf piCount p gnat P.capture.primeStart P.capture.primeLength
      ∧ P.capture.primeSide
          = completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap
              P.capture.primeStart P.capture.primeLength
      ∧ P.block.pStart = P.capture.primeStart
      ∧ P.block.pEnd = P.capture.primeStart + P.capture.primeLength :=
  ⟨fun hs => primeGrammarChannelContinuation_eq_diagonal_add_crossFiber hs,
    P.capture.primeSide_eq_M P.source_canonical,
    P.capture.primeSide_eq_MZ P.source_canonical,
    P.block_start, P.block_pEnd⟩

theorem tdd_meromorphic :
    (P.zero : ℂ).re = 1 / 2
      ∨ meromorphicOrderAt primeGrammarChannelContinuation
          (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re) = ((-1 : ℤ) : WithTop ℤ)
      ∨ meromorphicOrderAt primeGrammarChannelContinuation
          (primeHeightFiberPoint (P.zero : ℂ).im (1 - (P.zero : ℂ).re))
            = ((-1 : ℤ) : WithTop ℤ) :=
  primeHeightCrossFiber_reflected_pair_pole_alternative P.zero.property

theorem tdd_radialDefect :
    P.operator = !![0, ((P.block.ratio ^ (-P.defect.radial) : ℝ) : ℂ);
                    ((P.block.ratio ^ P.defect.radial : ℝ) : ℂ), 0] := by
  change BlockCrossOperator P.block (P.zero : ℂ) = _
  rw [blockCrossOperator_eq_radial, blockRadialCrossOperator, P.radial_eq]

theorem tdd_radialOperator : P.operator = blockRadialCrossOperator P.block P.defect.radial := by
  change BlockCrossOperator P.block (P.zero : ℂ) = _
  rw [blockCrossOperator_eq_radial, P.radial_eq]

theorem tdd_reflectionReciprocity : P.operator 0 1 * P.operator 1 0 = 1 :=
  blockCrossOperator_offdiag_product_eq_one _ _

theorem tdd_involution : P.operator * P.operator = 1 := by
  have h := blockCrossOperator_sq_eq_one P.block (P.zero : ℂ)
  rwa [pow_two] at h

theorem tdd_adjoint :
    (P.operator)ᴴ = !![0, ((P.block.ratio ^ P.defect.radial : ℝ) : ℂ);
                       ((P.block.ratio ^ (-P.defect.radial) : ℝ) : ℂ), 0] := by
  change (BlockCrossOperator P.block (P.zero : ℂ))ᴴ = _
  rw [blockCrossOperator_conjTranspose, P.radial_eq]

theorem tdd_ttStar :
    P.operator * (P.operator)ᴴ
      = !![((P.block.ratio ^ (-(2 * P.defect.radial)) : ℝ) : ℂ), 0;
           0, ((P.block.ratio ^ (2 * P.defect.radial) : ℝ) : ℂ)] := by
  change BlockCrossOperator P.block (P.zero : ℂ)
      * (BlockCrossOperator P.block (P.zero : ℂ))ᴴ = _
  rw [blockCrossOperator_mul_conjTranspose, P.radial_eq]

theorem tdd_tStarT :
    (P.operator)ᴴ * P.operator
      = !![((P.block.ratio ^ (2 * P.defect.radial) : ℝ) : ℂ), 0;
           0, ((P.block.ratio ^ (-(2 * P.defect.radial)) : ℝ) : ℂ)] := by
  change (BlockCrossOperator P.block (P.zero : ℂ))ᴴ
      * BlockCrossOperator P.block (P.zero : ℂ) = _
  rw [blockCrossOperator_conjTranspose_mul, P.radial_eq]

end CanonicalLocalizedZeroPrimePartnership

/-! ## §2 — LE TDD : exactement 33 propriétés du MÊME `P` -/

/-- **`FiberedPartnershipTDD P` — la spécification TDD réimplémentée.**

33 champs primitifs = 32 nonterminaux + `orientedFidelitySurface`. Le SUJET est le paramètre
`P` : chaque champ est une propriété de ce partenariat localisé précis.

Anti-triche : aucun champ `rh`, `critical`, `normal`, `selfAdjoint`, `unitary`. -/
structure FiberedPartnershipTDD {T : ℝ}
    (P : CanonicalLocalizedZeroPrimePartnership T) : Prop where
  -- A. VRAI MEMBRE ZÉRO DE `P`
  /-- 1. La branche directe de `P` réalise la tour tordue de SON membre. -/
  zeroCarrierSurface : ∀ n : ℕ, P.directCarrier.toTwistedTower n = trueZeroCarrier P.zero n
  /-- 2. Le membre de `P` est le point de base de SA propre fibre de hauteur. -/
  individualMemberSurface :
    primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re = (P.zero : ℂ)
  -- B. HAUTEUR / RÉFLEXION DE `P`
  /-- 3. Le miroir de `P` est un vrai zéro non trivial. -/
  reflectedZeroSurface : IsNontrivialZetaZero (P.mirror : ℂ)
  /-- 4. Les deux branches de `P` partagent la hauteur. -/
  sameHeightSurface : (P.mirror : ℂ).im = (P.zero : ℂ).im
  /-- 5. Le miroir de `P` porte la position radiale complémentaire. -/
  reflectedRadialSurface : (P.mirror : ℂ).re = 1 - (P.zero : ℂ).re
  -- C. GRAMMAIRE PREMIÈRE DU BLOC DE `P`
  /-- 6. Le bloc premier de `P` porte la rigidité grammaticale. -/
  grammarRigidSurface :
    GrammarRigid (completeGrammarBlockOf piCount p gnat P.block.pStart P.block.pLen)
  /-- 7. Écart et transition se déterminent mutuellement sur le bloc de `P`. -/
  grammarProjectionSurface : ∀ i : ℕ,
    (gnat (P.block.pStart + i) % 6 = 0
        ↔ p (P.block.pStart + i + 1) % 6 = p (P.block.pStart + i) % 6)
      ∧ (gnat (P.block.pStart + i) % 6 = 2
        ↔ (p (P.block.pStart + i) % 6 = 5 ∧ p (P.block.pStart + i + 1) % 6 = 1))
      ∧ (gnat (P.block.pStart + i) % 6 = 4
        ↔ (p (P.block.pStart + i) % 6 = 1 ∧ p (P.block.pStart + i + 1) % 6 = 5))
  /-- 8. Assemblage : le canal de changement d'état télescope sur les ancrages de `P`. -/
  grammarCompositionSurface :
    (∏ n ∈ Finset.Ico P.block.pStart P.block.pEnd, (1 - 2 * cross n))
      = sigma P.block.pStart * sigma P.block.pEnd
  /-- 9. Retour grammatical du bloc de `P`, lu sur l'entrée et la sortie de SON `primeSide`. -/
  grammarReturnSurface :
    P.capture.primeSide.entry = P.capture.primeSide.exitState →
      (∏ n ∈ Finset.Ico P.block.pStart P.block.pEnd, (1 - 2 * cross n)) = 1
  /-- 10. Le signe grammatical du premier ancrage de `P` EST `χ₃`. -/
  chi3GrammarSurface : chi3 ((p P.block.pStart : ℕ) : ZMod 3) = (sigma P.block.pStart : ℂ)
  -- D. ORIENTATIONS DU BLOC DE `P`
  /-- 11. L'indicateur `τ15` sur le bloc de `P` est décidé par SON `primeSide`. -/
  tau15Surface : ∀ i : Fin P.capture.primeLength,
    grammarTransformIndicator Transform6.tau15 (P.block.pStart + i.1)
      = if P.capture.primeSide.transitions i = Transform6.tau15 then 1 else 0
  /-- 12. L'indicateur `τ51` sur le bloc de `P` est décidé par SON `primeSide`. -/
  tau51Surface : ∀ i : Fin P.capture.primeLength,
    grammarTransformIndicator Transform6.tau51 (P.block.pStart + i.1)
      = if P.capture.primeSide.transitions i = Transform6.tau51 then 1 else 0
  /-- 13. Les transitions de `P` SONT les arêtes du graphe fini, et arête ↔ transformation
  est une bijection. -/
  inverseTransitionSurface :
    (∀ i : Fin P.capture.primeLength, P.capture.primeSide.transitions i
        = transformOf (p (P.block.pStart + i.1) % 6) (p (P.block.pStart + i.1 + 1) % 6))
      ∧ (∀ {s t : ℕ}, (s = 1 ∨ s = 5) → (t = 1 ∨ t = 5) →
        (transformOf s t = Transform6.tau11 ↔ s = 1 ∧ t = 1) ∧
        (transformOf s t = Transform6.tau15 ↔ s = 1 ∧ t = 5) ∧
        (transformOf s t = Transform6.tau51 ↔ s = 5 ∧ t = 1) ∧
        (transformOf s t = Transform6.tau55 ↔ s = 5 ∧ t = 5))
  /-- 14. Le canal orienté que la branche directe de `P` utilise n'est le cobord d'aucun
  potentiel : l'obstruction orientée de `P` est réelle. -/
  crossNonCoboundarySurface :
    (P.directCarrier.signedTransition = fun n =>
        grammarTransformIndicator Transform6.tau15 n
          - grammarTransformIndicator Transform6.tau51 n)
      ∧ (∀ psi : ℕ → ℝ,
        ¬ ((grammarCrossV2 1 5 : ℝ) = psi 5 - psi 1
          ∧ (grammarCrossV2 5 1 : ℝ) = psi 1 - psi 5))
  -- E. FIBRE DE HAUTEUR DE `P`
  /-- 15. Le couple de `P` occupe deux positions radiales de LA MÊME fibre de hauteur. -/
  fiberPairSurface :
    IsNontrivialZetaZero (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re)
      ∧ IsNontrivialZetaZero (primeHeightFiberPoint (P.zero : ℂ).im (1 - (P.zero : ℂ).re))
      ∧ (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re).im
          = (primeHeightFiberPoint (P.zero : ℂ).im (1 - (P.zero : ℂ).re)).im
  /-- 16. Lecture `τ15` des deux fibres de `P`, non sommée. -/
  tau15FiberSurface :
    P.directFiber.1
        = primeGrammarSectorVector
            (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re) Transform6.tau15
      ∧ P.reflectedFiber.1
        = primeGrammarSectorVector
            (primeHeightFiberPoint (P.zero : ℂ).im (1 - (P.zero : ℂ).re)) Transform6.tau15
  /-- 17. Lecture `τ51` des deux fibres de `P`, non sommée. -/
  tau51FiberSurface :
    P.directFiber.2
        = primeGrammarSectorVector
            (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re) Transform6.tau51
      ∧ P.reflectedFiber.2
        = primeGrammarSectorVector
            (primeHeightFiberPoint (P.zero : ℂ).im (1 - (P.zero : ℂ).re)) Transform6.tau51
  -- F. TOUR HARMONIQUE DE `P`
  /-- 18. Le transport de `P` réalise le module de la tour harmonique de SON membre. -/
  harmonicTowerSurface :
    RealizesHarmonicTowerModulus (trueZeroTransportCore P.zero) (P.zero : ℂ)
  /-- 19. Les deux orientations de `P` portent LITTÉRALEMENT le même multiplicateur de tour. -/
  towerMultiplierSurface :
    P.directFiber.1
        = ∑' n : ℕ, (grammarTransformIndicator Transform6.tau15 n : ℂ)
            * (((Real.log (p n : ℝ) * ((p n : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ)
                * towerCharacter (p n : ℝ)
                    (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re))
      ∧ P.directFiber.2
        = ∑' n : ℕ, (grammarTransformIndicator Transform6.tau51 n : ℂ)
            * (((Real.log (p n : ℝ) * ((p n : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ)
                * towerCharacter (p n : ℝ)
                    (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re))
  /-- 20. La grammaire du premier ancrage de `P` sélectionne le support des étages. -/
  grammarTowerSupportSurface : ∀ m : ℕ,
    ((1 + (sigma P.block.pStart : ℂ) ^ m) ≠ 0 ↔ (sigma P.block.pStart = 1 ∨ Even m))
      ∧ ∀ k : ℕ, (towerCharacter (p P.block.pStart : ℝ) (P.zero : ℂ)) ^ (2 * k)
          = (towerCharacter ((p P.block.pStart : ℝ) ^ 2) (P.zero : ℂ)) ^ k
  -- G. TRANSPORT DU MÊME COUPLE SUR LE MÊME BLOC
  /-- 21. Les deux entrées du transport de `P` SONT les holonomies de ses deux branches sur
  SES deux ancrages. -/
  trueZeroTransportSurface :
    P.directCarrier.toBlockHolonomy P.block.pStart P.block.pEnd = P.transport 0 1
      ∧ P.reflectedCarrier.toBlockHolonomy P.block.pStart P.block.pEnd = P.transport 1 0
  /-- 22. Le transport de `P` est COMMUN : le même quotient de tour lu aux deux positions. -/
  commonTransportSurface :
    P.transport 0 1
        = towerCharacter (p P.block.pEnd : ℝ) (P.zero : ℂ)
            / towerCharacter (p P.block.pStart : ℝ) (P.zero : ℂ)
      ∧ P.transport 1 0
        = towerCharacter (p P.block.pEnd : ℝ) (P.mirror : ℂ)
            / towerCharacter (p P.block.pStart : ℝ) (P.mirror : ℂ)
  /-- 23. La phase de hauteur du bloc de `P` est COMMUNE aux deux branches et inversible. -/
  commonHeightPhaseSurface :
    blockHeightPhase P.block (P.mirror : ℂ).im = blockHeightPhase P.block (P.zero : ℂ).im
      ∧ blockHeightPhase P.block (P.zero : ℂ).im ≠ 0
      ∧ P.operator = (blockHeightPhase P.block (P.zero : ℂ).im)⁻¹ • P.transport
  -- H. PROVENANCE PREMIÈRE DE `P`
  /-- 24. Le canal grammatical premier se décompose, ET le `primeSide` de CE partenariat EST
  `M = M^Z` sur les ancrages de SON bloc. -/
  primeChannelSurface :
    (∀ {γ σ : ℝ}, 1 < σ →
        primeGrammarChannelContinuation (primeHeightFiberPoint γ σ)
          = (grammarSectorPrimeDirichlet Transform6.tau11 (primeHeightFiberPoint γ σ)
              + grammarSectorPrimeDirichlet Transform6.tau55 (primeHeightFiberPoint γ σ))
            + PrimeHeightCrossFiber γ σ)
      ∧ P.capture.primeSide
          = completeGrammarBlockOf piCount p gnat P.capture.primeStart P.capture.primeLength
      ∧ P.capture.primeSide
          = completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap
              P.capture.primeStart P.capture.primeLength
      ∧ P.block.pStart = P.capture.primeStart
      ∧ P.block.pEnd = P.capture.primeStart + P.capture.primeLength
  /-- 25. La donnée méromorphe du membre de `P`, sous sa forme INCONDITIONNELLE. -/
  meromorphicSurface :
    (P.zero : ℂ).re = 1 / 2
      ∨ meromorphicOrderAt primeGrammarChannelContinuation
          (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re) = ((-1 : ℤ) : WithTop ℤ)
      ∨ meromorphicOrderAt primeGrammarChannelContinuation
          (primeHeightFiberPoint (P.zero : ℂ).im (1 - (P.zero : ℂ).re))
            = ((-1 : ℤ) : WithTop ℤ)
  -- I. DÉFAUT RADIAL ORIENTÉ DE `P`
  /-- 26. La différence propre de `P` apparaît SIGNÉE dans les deux directions séparément. -/
  radialDefectSurface :
    P.operator = !![0, ((P.block.ratio ^ (-P.defect.radial) : ℝ) : ℂ);
                    ((P.block.ratio ^ P.defect.radial : ℝ) : ℂ), 0]
  /-- 27. Forme opératorielle du même défaut de `P`. -/
  radialOperatorSurface : P.operator = blockRadialCrossOperator P.block P.defect.radial
  -- J. RÉCIPROCITÉ RÉFLÉCHIE DE `P`
  /-- 28. Ce que la réflexion livre inconditionnellement : le PRODUIT. -/
  reflectionReciprocitySurface : P.operator 0 1 * P.operator 1 0 = 1
  /-- 29. L'involution du transport réfléchi de `P`. -/
  involutionSurface : P.operator * P.operator = 1
  -- K. STRUCTURE ÉTOILE BRUTE DE `P`
  /-- 30. L'adjoint exact de l'opérateur de `P`. -/
  adjointSurface :
    (P.operator)ᴴ = !![0, ((P.block.ratio ^ P.defect.radial : ℝ) : ℂ);
                       ((P.block.ratio ^ (-P.defect.radial) : ℝ) : ℂ), 0]
  /-- 31. Le produit `T T†` exact de `P`. -/
  ttStarSurface :
    P.operator * (P.operator)ᴴ
      = !![((P.block.ratio ^ (-(2 * P.defect.radial)) : ℝ) : ℂ), 0;
           0, ((P.block.ratio ^ (2 * P.defect.radial) : ℝ) : ℂ)]
  /-- 32. Le produit `T† T` exact de `P`. -/
  tStarTSurface :
    (P.operator)ᴴ * P.operator
      = !![((P.block.ratio ^ (2 * P.defect.radial) : ℝ) : ℂ), 0;
           0, ((P.block.ratio ^ (-(2 * P.defect.radial)) : ℝ) : ℂ)]
  -- L. FIDÉLITÉ ORIENTÉE DE `P` — la donnée primitive terminale
  /-- 33. **LA DONNÉE PRIMITIVE TERMINALE.** Les deux lectures orientées du MÊME partenariat
  localisé coïncident. La réflexion n'en donne que le PRODUIT (champ 28) ; c'est ici le
  RAPPORT qui est demandé. -/
  orientedFidelitySurface : P.operator 0 1 = P.operator 1 0

/-! ## §3 — le TDD amputé de son champ terminal, et son habitation -/

/-- Le TDD PRIVÉ de sa 33e propriété. -/
structure FiberedPartnershipTDDMinusFidelity {T : ℝ}
    (P : CanonicalLocalizedZeroPrimePartnership T) : Prop where
  zeroCarrierSurface : ∀ n : ℕ, P.directCarrier.toTwistedTower n = trueZeroCarrier P.zero n
  individualMemberSurface :
    primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re = (P.zero : ℂ)
  reflectedZeroSurface : IsNontrivialZetaZero (P.mirror : ℂ)
  sameHeightSurface : (P.mirror : ℂ).im = (P.zero : ℂ).im
  reflectedRadialSurface : (P.mirror : ℂ).re = 1 - (P.zero : ℂ).re
  grammarRigidSurface :
    GrammarRigid (completeGrammarBlockOf piCount p gnat P.block.pStart P.block.pLen)
  grammarProjectionSurface : ∀ i : ℕ,
    (gnat (P.block.pStart + i) % 6 = 0
        ↔ p (P.block.pStart + i + 1) % 6 = p (P.block.pStart + i) % 6)
      ∧ (gnat (P.block.pStart + i) % 6 = 2
        ↔ (p (P.block.pStart + i) % 6 = 5 ∧ p (P.block.pStart + i + 1) % 6 = 1))
      ∧ (gnat (P.block.pStart + i) % 6 = 4
        ↔ (p (P.block.pStart + i) % 6 = 1 ∧ p (P.block.pStart + i + 1) % 6 = 5))
  grammarCompositionSurface :
    (∏ n ∈ Finset.Ico P.block.pStart P.block.pEnd, (1 - 2 * cross n))
      = sigma P.block.pStart * sigma P.block.pEnd
  grammarReturnSurface :
    P.capture.primeSide.entry = P.capture.primeSide.exitState →
      (∏ n ∈ Finset.Ico P.block.pStart P.block.pEnd, (1 - 2 * cross n)) = 1
  chi3GrammarSurface : chi3 ((p P.block.pStart : ℕ) : ZMod 3) = (sigma P.block.pStart : ℂ)
  tau15Surface : ∀ i : Fin P.capture.primeLength,
    grammarTransformIndicator Transform6.tau15 (P.block.pStart + i.1)
      = if P.capture.primeSide.transitions i = Transform6.tau15 then 1 else 0
  tau51Surface : ∀ i : Fin P.capture.primeLength,
    grammarTransformIndicator Transform6.tau51 (P.block.pStart + i.1)
      = if P.capture.primeSide.transitions i = Transform6.tau51 then 1 else 0
  inverseTransitionSurface :
    (∀ i : Fin P.capture.primeLength, P.capture.primeSide.transitions i
        = transformOf (p (P.block.pStart + i.1) % 6) (p (P.block.pStart + i.1 + 1) % 6))
      ∧ (∀ {s t : ℕ}, (s = 1 ∨ s = 5) → (t = 1 ∨ t = 5) →
        (transformOf s t = Transform6.tau11 ↔ s = 1 ∧ t = 1) ∧
        (transformOf s t = Transform6.tau15 ↔ s = 1 ∧ t = 5) ∧
        (transformOf s t = Transform6.tau51 ↔ s = 5 ∧ t = 1) ∧
        (transformOf s t = Transform6.tau55 ↔ s = 5 ∧ t = 5))
  crossNonCoboundarySurface :
    (P.directCarrier.signedTransition = fun n =>
        grammarTransformIndicator Transform6.tau15 n
          - grammarTransformIndicator Transform6.tau51 n)
      ∧ (∀ psi : ℕ → ℝ,
        ¬ ((grammarCrossV2 1 5 : ℝ) = psi 5 - psi 1
          ∧ (grammarCrossV2 5 1 : ℝ) = psi 1 - psi 5))
  fiberPairSurface :
    IsNontrivialZetaZero (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re)
      ∧ IsNontrivialZetaZero (primeHeightFiberPoint (P.zero : ℂ).im (1 - (P.zero : ℂ).re))
      ∧ (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re).im
          = (primeHeightFiberPoint (P.zero : ℂ).im (1 - (P.zero : ℂ).re)).im
  tau15FiberSurface :
    P.directFiber.1
        = primeGrammarSectorVector
            (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re) Transform6.tau15
      ∧ P.reflectedFiber.1
        = primeGrammarSectorVector
            (primeHeightFiberPoint (P.zero : ℂ).im (1 - (P.zero : ℂ).re)) Transform6.tau15
  tau51FiberSurface :
    P.directFiber.2
        = primeGrammarSectorVector
            (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re) Transform6.tau51
      ∧ P.reflectedFiber.2
        = primeGrammarSectorVector
            (primeHeightFiberPoint (P.zero : ℂ).im (1 - (P.zero : ℂ).re)) Transform6.tau51
  harmonicTowerSurface :
    RealizesHarmonicTowerModulus (trueZeroTransportCore P.zero) (P.zero : ℂ)
  towerMultiplierSurface :
    P.directFiber.1
        = ∑' n : ℕ, (grammarTransformIndicator Transform6.tau15 n : ℂ)
            * (((Real.log (p n : ℝ) * ((p n : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ)
                * towerCharacter (p n : ℝ)
                    (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re))
      ∧ P.directFiber.2
        = ∑' n : ℕ, (grammarTransformIndicator Transform6.tau51 n : ℂ)
            * (((Real.log (p n : ℝ) * ((p n : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ)
                * towerCharacter (p n : ℝ)
                    (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re))
  grammarTowerSupportSurface : ∀ m : ℕ,
    ((1 + (sigma P.block.pStart : ℂ) ^ m) ≠ 0 ↔ (sigma P.block.pStart = 1 ∨ Even m))
      ∧ ∀ k : ℕ, (towerCharacter (p P.block.pStart : ℝ) (P.zero : ℂ)) ^ (2 * k)
          = (towerCharacter ((p P.block.pStart : ℝ) ^ 2) (P.zero : ℂ)) ^ k
  trueZeroTransportSurface :
    P.directCarrier.toBlockHolonomy P.block.pStart P.block.pEnd = P.transport 0 1
      ∧ P.reflectedCarrier.toBlockHolonomy P.block.pStart P.block.pEnd = P.transport 1 0
  commonTransportSurface :
    P.transport 0 1
        = towerCharacter (p P.block.pEnd : ℝ) (P.zero : ℂ)
            / towerCharacter (p P.block.pStart : ℝ) (P.zero : ℂ)
      ∧ P.transport 1 0
        = towerCharacter (p P.block.pEnd : ℝ) (P.mirror : ℂ)
            / towerCharacter (p P.block.pStart : ℝ) (P.mirror : ℂ)
  commonHeightPhaseSurface :
    blockHeightPhase P.block (P.mirror : ℂ).im = blockHeightPhase P.block (P.zero : ℂ).im
      ∧ blockHeightPhase P.block (P.zero : ℂ).im ≠ 0
      ∧ P.operator = (blockHeightPhase P.block (P.zero : ℂ).im)⁻¹ • P.transport
  primeChannelSurface :
    (∀ {γ σ : ℝ}, 1 < σ →
        primeGrammarChannelContinuation (primeHeightFiberPoint γ σ)
          = (grammarSectorPrimeDirichlet Transform6.tau11 (primeHeightFiberPoint γ σ)
              + grammarSectorPrimeDirichlet Transform6.tau55 (primeHeightFiberPoint γ σ))
            + PrimeHeightCrossFiber γ σ)
      ∧ P.capture.primeSide
          = completeGrammarBlockOf piCount p gnat P.capture.primeStart P.capture.primeLength
      ∧ P.capture.primeSide
          = completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap
              P.capture.primeStart P.capture.primeLength
      ∧ P.block.pStart = P.capture.primeStart
      ∧ P.block.pEnd = P.capture.primeStart + P.capture.primeLength
  meromorphicSurface :
    (P.zero : ℂ).re = 1 / 2
      ∨ meromorphicOrderAt primeGrammarChannelContinuation
          (primeHeightFiberPoint (P.zero : ℂ).im (P.zero : ℂ).re) = ((-1 : ℤ) : WithTop ℤ)
      ∨ meromorphicOrderAt primeGrammarChannelContinuation
          (primeHeightFiberPoint (P.zero : ℂ).im (1 - (P.zero : ℂ).re))
            = ((-1 : ℤ) : WithTop ℤ)
  radialDefectSurface :
    P.operator = !![0, ((P.block.ratio ^ (-P.defect.radial) : ℝ) : ℂ);
                    ((P.block.ratio ^ P.defect.radial : ℝ) : ℂ), 0]
  radialOperatorSurface : P.operator = blockRadialCrossOperator P.block P.defect.radial
  reflectionReciprocitySurface : P.operator 0 1 * P.operator 1 0 = 1
  involutionSurface : P.operator * P.operator = 1
  adjointSurface :
    (P.operator)ᴴ = !![0, ((P.block.ratio ^ P.defect.radial : ℝ) : ℂ);
                       ((P.block.ratio ^ (-P.defect.radial) : ℝ) : ℂ), 0]
  ttStarSurface :
    P.operator * (P.operator)ᴴ
      = !![((P.block.ratio ^ (-(2 * P.defect.radial)) : ℝ) : ℂ), 0;
           0, ((P.block.ratio ^ (2 * P.defect.radial) : ℝ) : ℂ)]
  tStarTSurface :
    (P.operator)ᴴ * P.operator
      = !![((P.block.ratio ^ (2 * P.defect.radial) : ℝ) : ℂ), 0;
           0, ((P.block.ratio ^ (-(2 * P.defect.radial)) : ℝ) : ℂ)]

/-- **TEST SAME-P-DEPENDENCY.** Les 32 surfaces nonterminales sont des théorèmes du MÊME `P`,
prouvés sans aucune hypothèse. C'est le remplacement honnête de `32/32 ambiant` par
`32/32 du même porteur`. -/
theorem fiberedPartnershipTDDMinusFidelity_holds {T : ℝ}
    (P : CanonicalLocalizedZeroPrimePartnership T) :
    FiberedPartnershipTDDMinusFidelity P where
  zeroCarrierSurface := P.tdd_zeroCarrier
  individualMemberSurface := P.tdd_individualMember
  reflectedZeroSurface := P.tdd_reflectedZero
  sameHeightSurface := P.tdd_sameHeight
  reflectedRadialSurface := P.tdd_reflectedRadial
  grammarRigidSurface := P.tdd_grammarRigid
  grammarProjectionSurface := P.tdd_grammarProjection
  grammarCompositionSurface := P.tdd_grammarComposition
  grammarReturnSurface := P.block_grammatical_return
  chi3GrammarSurface := P.tdd_chi3
  tau15Surface := fun i => P.orientedIndicator_from_primeSide Transform6.tau15 i
  tau51Surface := fun i => P.orientedIndicator_from_primeSide Transform6.tau51 i
  inverseTransitionSurface := P.tdd_inverseTransition
  crossNonCoboundarySurface := P.tdd_crossNonCoboundary
  fiberPairSurface := P.tdd_fiberPair
  tau15FiberSurface := P.tdd_tau15Fiber
  tau51FiberSurface := P.tdd_tau51Fiber
  harmonicTowerSurface := P.tdd_harmonicTower
  towerMultiplierSurface := P.tdd_towerMultiplier
  grammarTowerSupportSurface := P.tdd_grammarTowerSupport
  trueZeroTransportSurface := ⟨P.direct_holonomy, P.reflected_holonomy⟩
  commonTransportSurface := P.tdd_commonTransport
  commonHeightPhaseSurface := P.tdd_commonHeightPhase
  primeChannelSurface := P.tdd_primeChannel
  meromorphicSurface := P.tdd_meromorphic
  radialDefectSurface := P.tdd_radialDefect
  radialOperatorSurface := P.tdd_radialOperator
  reflectionReciprocitySurface := P.tdd_reflectionReciprocity
  involutionSurface := P.tdd_involution
  adjointSurface := P.tdd_adjoint
  ttStarSurface := P.tdd_ttStar
  tStarTSurface := P.tdd_tStarT

/-- Le TDD complet fournit le TDD amputé : rien n'a été perdu. -/
theorem FiberedPartnershipTDD.toMinusFidelity {T : ℝ}
    {P : CanonicalLocalizedZeroPrimePartnership T} (O : FiberedPartnershipTDD P) :
    FiberedPartnershipTDDMinusFidelity P :=
  ⟨O.zeroCarrierSurface, O.individualMemberSurface, O.reflectedZeroSurface,
   O.sameHeightSurface, O.reflectedRadialSurface, O.grammarRigidSurface,
   O.grammarProjectionSurface, O.grammarCompositionSurface, O.grammarReturnSurface,
   O.chi3GrammarSurface, O.tau15Surface, O.tau51Surface, O.inverseTransitionSurface,
   O.crossNonCoboundarySurface, O.fiberPairSurface, O.tau15FiberSurface,
   O.tau51FiberSurface, O.harmonicTowerSurface, O.towerMultiplierSurface,
   O.grammarTowerSupportSurface, O.trueZeroTransportSurface, O.commonTransportSurface,
   O.commonHeightPhaseSurface, O.primeChannelSurface, O.meromorphicSurface,
   O.radialDefectSurface, O.radialOperatorSurface, O.reflectionReciprocitySurface,
   O.involutionSurface, O.adjointSurface, O.ttStarSurface, O.tStarTSurface⟩

/-! ## §4 — la fermeture terminale depuis le nouveau TDD -/

/-- **Ligne critique — DÉRIVÉE.** Le champ 33 du TDD de `P` force la criticité de SON
membre, sur SON bloc, quel que soit ce bloc. -/
theorem FiberedPartnershipTDD.zero_re_eq_half {T : ℝ}
    {P : CanonicalLocalizedZeroPrimePartnership T} (O : FiberedPartnershipTDD P) :
    (P.zero : ℂ).re = 1 / 2 :=
  (blockCrossOperator_orientedFidelity_iff_critical P.block (P.zero : ℂ)).mp
    O.orientedFidelitySurface

/-- **FERMETURE TDD — un seul argument, aucune prémisse externe.**

Si le TDD des 33 propriétés vaut pour le partenariat localisé canonique de chaque vrai zéro
(sur un bloc quelconque), alors l'hypothèse de Riemann est démontrée. -/
theorem riemannHypothesis_of_fiberedPartnershipTDD
    (H : ∀ (ρ : {z : ℂ // IsNontrivialZetaZero z}) (B : SelectedPrimeBlock) (zs zl : ℕ),
      FiberedPartnershipTDD (canonicalLocalizedPartnership ρ B zs zl)) :
    RiemannHypothesis := by
  intro ρ hzero htriv hne1
  exact (H ⟨ρ, ⟨hzero, htriv, hne1⟩⟩ terminalPrimeBlock 0 0).zero_re_eq_half

/-! ## §5 — sonde de charge : le champ 33 porte SEUL la fermeture -/

/-- **TEST OFFLINE-MODEL.** Le TDD amputé est habité INCONDITIONNELLEMENT pour tout `P`.
Aucun des 32 champs nonterminaux ne cache donc de force terminale : ils sont tous vrais que le
membre soit ou non sur la ligne critique. -/
theorem minusFidelity_carries_no_terminal_force :
    ∀ (ρ : {z : ℂ // IsNontrivialZetaZero z}) (B : SelectedPrimeBlock) (zs zl : ℕ),
      FiberedPartnershipTDDMinusFidelity (canonicalLocalizedPartnership ρ B zs zl) :=
  fun _ _ _ _ => fiberedPartnershipTDDMinusFidelity_holds _

/-- **LA SONDE DE RETRAIT, décisive.** Fermer RH depuis le TDD AMPUTÉ est exactement
équivalent à prouver RH sans hypothèse : le champ 33 est strictement nécessaire. -/
theorem fidelity_is_strictly_necessary_for_partnership :
    ((∀ (ρ : {z : ℂ // IsNontrivialZetaZero z}) (B : SelectedPrimeBlock) (zs zl : ℕ),
        FiberedPartnershipTDDMinusFidelity (canonicalLocalizedPartnership ρ B zs zl))
      → RiemannHypothesis) ↔ RiemannHypothesis := by
  constructor
  · intro h
    exact h minusFidelity_carries_no_terminal_force
  · intro h _
    exact h

/-- **Le champ 33 est discriminant.** Contrairement aux 32 autres, il n'est PAS vrai pour tout
membre : il équivaut exactement à la criticité, sur tout bloc. -/
theorem field33_iff_critical {T : ℝ} (P : CanonicalLocalizedZeroPrimePartnership T) :
    (P.operator 0 1 = P.operator 1 0) ↔ (P.zero : ℂ).re = 1 / 2 :=
  blockCrossOperator_orientedFidelity_iff_critical P.block (P.zero : ℂ)

end RhGap

#check @RhGap.FiberedPartnershipTDD
#check @RhGap.FiberedPartnershipTDDMinusFidelity
#check @RhGap.fiberedPartnershipTDDMinusFidelity_holds
#check @RhGap.riemannHypothesis_of_fiberedPartnershipTDD
#check @RhGap.fidelity_is_strictly_necessary_for_partnership
#check @RhGap.field33_iff_critical
