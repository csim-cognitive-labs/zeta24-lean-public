/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.ZeroPrimeGrammarCapture
import RhGapCriterion.Round26EXCanonicalTrueZeroCarrier

/-!
# Round 26-FR — le partenariat canonique zéro-premier fibré sur un vrai couple

Ce module corrige un défaut de représentation identifié par l'audit croisé
sémantique → mathématique → Lean après 10EL.

Le partenariat global `G^Z → M^Z = M` était formalisé par `ZeroPrimeGrammarCapture`, tandis
que le vrai membre individuel, son réfléchi, la fibre de hauteur, la tour et les holonomies
étaient formalisés séparément par `canonicalCarrier`, `PrimeHeightCrossPairFiber` et le
transport cross réfléchi. Le TDD terminal réunissait leurs propriétés comme propositions,
mais ne possédait pas encore un OBJET DE DONNÉES disant que ces constructions sont les
projections d'un même cas canonique.

`FiberedCanonicalZeroPrimePartnership` est cette localisation. Il ne contient AUCUNE propriété
terminale : pas de `Re rho = 1/2`, pas d'égalité des orientations, pas de normalité, pas
d'unitarité. Il réunit seulement, dans un même type :

* un vrai zéro `rho` situé dans la tranche de hauteur utilisée par la capture ;
* la capture zéro→premier de la même source canonique ;
* le carrier canonique de `rho` et celui du réfléchi ;
* les deux lectures de la même fibre première de hauteur ;
* la même grammaire première obtenue par la capture (`M^Z = M`) ;
* le transport cross reconstruit depuis les deux holonomies de ces carriers.

Le but scientifique de ce module n'est PAS de fermer RH. Il établit seulement le porteur
commun que la stratégie sémantique appelait implicitement « même partenariat réel ».
La question terminale devient alors une propriété d'ADMISSIBILITÉ / COHÉRENCE de CET objet,
et non la recherche d'un objet analytique extérieur.
-/

open Complex

noncomputable section

namespace RhGap

/-- **Le partenariat canonique zéro-premier localisé sur un vrai couple miroir.**

Tous les champs sont des DONNÉES accompagnées d'identités de provenance. Le type ne contient
aucune conclusion de criticité ou de fidélité. -/
structure FiberedCanonicalZeroPrimePartnership (T : ℝ) (n k : ℕ) where
  /-- Le vrai zéro individuel sur lequel le partenariat global est localisé. -/
  zero : {z : ℂ // IsNontrivialZetaZero z}
  /-- Le membre appartient à la tranche de hauteur utilisée par la capture. -/
  zero_height_lt : |(zero : ℂ).im| < T
  /-- La capture collective zéro→premier de la même source canonique. -/
  capture : ZeroPrimeGrammarCapture n k
  /-- Le carrier individuel du vrai zéro. -/
  directCarrier : CanonicalTrueZeroTransformedGrammarCarrier
  /-- Le carrier individuel de son vrai réfléchi. -/
  reflectedCarrier : CanonicalTrueZeroTransformedGrammarCarrier
  /-- Lecture orientée de la fibre au point du vrai zéro. -/
  directFiber : ℂ × ℂ
  /-- Lecture orientée de la même fibre au point réfléchi. -/
  reflectedFiber : ℂ × ℂ
  /-- La capture est bien la capture canonique de la source réelle à cette même hauteur. -/
  capture_eq_canonical : capture = canonicalCapture T n k
  /-- Le premier carrier est celui du membre localisé. -/
  directCarrier_eq_canonical : directCarrier = canonicalCarrier zero
  /-- Le second carrier est celui du partenaire miroir du même membre. -/
  reflectedCarrier_eq_canonical : reflectedCarrier = canonicalCarrier (reflectConjZero zero)
  /-- La première lecture est prise dans la fibre de la hauteur du membre. -/
  directFiber_eq_canonical :
    directFiber = PrimeHeightCrossPairFiber (zero : ℂ).im (zero : ℂ).re
  /-- La seconde lecture est prise dans LA MÊME fibre de hauteur, à la position réfléchie. -/
  reflectedFiber_eq_canonical :
    reflectedFiber = PrimeHeightCrossPairFiber (zero : ℂ).im (1 - (zero : ℂ).re)

/-- L'instance canonique du partenariat fibré. Aucun choix libre. -/
noncomputable def canonicalFiberedZeroPrimePartnership
    (T : ℝ) (n k : ℕ) (ρ : {z : ℂ // IsNontrivialZetaZero z})
    (hT : |(ρ : ℂ).im| < T) :
    FiberedCanonicalZeroPrimePartnership T n k where
  zero := ρ
  zero_height_lt := hT
  capture := canonicalCapture T n k
  directCarrier := canonicalCarrier ρ
  reflectedCarrier := canonicalCarrier (reflectConjZero ρ)
  directFiber := PrimeHeightCrossPairFiber (ρ : ℂ).im (ρ : ℂ).re
  reflectedFiber := PrimeHeightCrossPairFiber (ρ : ℂ).im (1 - (ρ : ℂ).re)
  capture_eq_canonical := rfl
  directCarrier_eq_canonical := rfl
  reflectedCarrier_eq_canonical := rfl
  directFiber_eq_canonical := rfl
  reflectedFiber_eq_canonical := rfl

/-- La capture utilisée par le partenariat fibré a bien la source zéro canonique. -/
theorem FiberedCanonicalZeroPrimePartnership.capture_source_eq_canonical
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    P.capture.source = canonicalZetaZeroSource := by
  rw [P.capture_eq_canonical]
  rfl

/-- La base collective du partenariat fibré encode exactement la grammaire première `M`. -/
theorem FiberedCanonicalZeroPrimePartnership.capture_primeSide_eq_M
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    P.capture.primeSide = completeGrammarBlockOf piCount p gnat n k := by
  rw [P.capture_eq_canonical]
  exact capture_encodes_canonical_prime_grammar T n k

/-- La même base collective est exactement compatible avec la reconstruction `M^Z = M`. -/
theorem FiberedCanonicalZeroPrimePartnership.capture_primeSide_eq_MZ
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    P.capture.primeSide
      = completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k := by
  rw [P.capture_eq_canonical]
  change encodeZeroGrammar canonicalZetaZeroSource n k
      = completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k
  exact capture_compatible_with_MZ_eq_M n k

/-- Le côté zéro du partenariat fibré est la grammaire de constellation de la source canonique. -/
theorem FiberedCanonicalZeroPrimePartnership.capture_zeroSide_eq_canonical
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    P.capture.zeroSide = zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k := by
  rw [P.capture_eq_canonical]
  rfl

/-- Le carrier direct porte exactement le vrai membre sur lequel la capture est localisée. -/
theorem FiberedCanonicalZeroPrimePartnership.directCarrier_basePoint
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    P.directCarrier.basePoint = P.zero := by
  rw [P.directCarrier_eq_canonical]
  rfl

/-- Le carrier réfléchi porte exactement le partenaire miroir du même vrai membre. -/
theorem FiberedCanonicalZeroPrimePartnership.reflectedCarrier_basePoint
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    P.reflectedCarrier.basePoint = reflectConjZero P.zero := by
  rw [P.reflectedCarrier_eq_canonical]
  rfl

/-- Les deux localisations individuelles ont exactement la même hauteur. -/
theorem FiberedCanonicalZeroPrimePartnership.same_height
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    ((P.reflectedCarrier.basePoint : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).im
      = ((P.directCarrier.basePoint : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).im := by
  rw [P.directCarrier_basePoint, P.reflectedCarrier_basePoint]
  exact reflectConjZero_im P.zero

/-- Le partenaire réfléchi appartient à la même tranche de hauteur que le membre direct. -/
theorem FiberedCanonicalZeroPrimePartnership.reflected_height_lt
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    |((reflectConjZero P.zero : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).im| < T := by
  rw [reflectConjZero_im]
  exact P.zero_height_lt

/-- Le membre direct appartient réellement à la tranche de la source portée par SA capture. -/
theorem FiberedCanonicalZeroPrimePartnership.zero_mem_captured_height_slice
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    (P.zero : ℂ) ∈ zeroHeightFinset P.capture.source T := by
  rw [P.capture_source_eq_canonical, mem_zeroHeightFinset_canonical]
  exact ⟨P.zero.property, P.zero_height_lt⟩

/-- Le miroir appartient à la même tranche de la même source capturée. -/
theorem FiberedCanonicalZeroPrimePartnership.reflected_mem_captured_height_slice
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    ((reflectConjZero P.zero : {z : ℂ // IsNontrivialZetaZero z}) : ℂ)
      ∈ zeroHeightFinset P.capture.source T := by
  rw [P.capture_source_eq_canonical, mem_zeroHeightFinset_canonical]
  exact ⟨(reflectConjZero P.zero).property, P.reflected_height_lt⟩

/-- Les deux carriers sont les deux localisations du vrai couple contenu dans la même
tranche de la même capture. -/
theorem FiberedCanonicalZeroPrimePartnership.carrier_pair_localizes_captured_true_pair
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    P.directCarrier.basePoint = P.zero
      ∧ P.reflectedCarrier.basePoint = reflectConjZero P.zero
      ∧ (P.zero : ℂ) ∈ zeroHeightFinset P.capture.source T
      ∧ ((reflectConjZero P.zero : {z : ℂ // IsNontrivialZetaZero z}) : ℂ)
          ∈ zeroHeightFinset P.capture.source T :=
  ⟨P.directCarrier_basePoint, P.reflectedCarrier_basePoint,
    P.zero_mem_captured_height_slice, P.reflected_mem_captured_height_slice⟩

/-- La lecture directe de fibre est celle du point de base du carrier direct. -/
theorem FiberedCanonicalZeroPrimePartnership.directFiber_eq_carrierFiber
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    P.directFiber = PrimeHeightCrossPairFiber
      (((P.directCarrier.basePoint : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).im)
      (((P.directCarrier.basePoint : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).re) := by
  rw [P.directFiber_eq_canonical, P.directCarrier_basePoint]

/-- La lecture réfléchie est celle du point de base du carrier réfléchi, dans la même fibre
de hauteur. -/
theorem FiberedCanonicalZeroPrimePartnership.reflectedFiber_eq_carrierFiber
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    P.reflectedFiber = PrimeHeightCrossPairFiber
      (((P.reflectedCarrier.basePoint : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).im)
      (((P.reflectedCarrier.basePoint : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).re) := by
  rw [P.reflectedFiber_eq_canonical, P.reflectedCarrier_basePoint,
    reflectConjZero_im, reflectConjZero_re]

/-- Le premier carrier localisé utilise bien l'état grammatical canonique du partenariat. -/
theorem FiberedCanonicalZeroPrimePartnership.directCarrier_grammarState
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) (m : ℕ) :
    P.directCarrier.toGrammarState m = grammarPrimeStateChi3 m := by
  rw [P.directCarrier_eq_canonical]
  rfl

/-- Le carrier réfléchi utilise LA MÊME grammaire première canonique. -/
theorem FiberedCanonicalZeroPrimePartnership.reflectedCarrier_grammarState
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) (m : ℕ) :
    P.reflectedCarrier.toGrammarState m = P.directCarrier.toGrammarState m := by
  rw [P.directCarrier_eq_canonical, P.reflectedCarrier_eq_canonical]
  rfl

/-! ### Projections croisées de la capture vers le bloc réellement utilisé -/

theorem FiberedCanonicalZeroPrimePartnership.capture_transition
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) (i : Fin k) :
    P.capture.primeSide.transitions i
      = (completeGrammarBlockOf piCount p gnat n k).transitions i := by
  rw [P.capture_eq_canonical]
  exact capture_preserves_transitions T n k i

theorem FiberedCanonicalZeroPrimePartnership.capture_pattern
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    P.capture.primeSide.pattern = (completeGrammarBlockOf piCount p gnat n k).pattern := by
  rw [P.capture_eq_canonical]
  exact capture_preserves_patterns T n k

theorem FiberedCanonicalZeroPrimePartnership.capture_family
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) (i : Fin k) :
    P.capture.primeSide.family i = (completeGrammarBlockOf piCount p gnat n k).family i := by
  rw [P.capture_eq_canonical]
  exact capture_preserves_families T n k i

theorem FiberedCanonicalZeroPrimePartnership.capture_entry
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    P.capture.primeSide.entry = (completeGrammarBlockOf piCount p gnat n k).entry := by
  rw [P.capture_eq_canonical]
  exact capture_preserves_entry T n k

theorem FiberedCanonicalZeroPrimePartnership.capture_exit
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    P.capture.primeSide.exitState = (completeGrammarBlockOf piCount p gnat n k).exitState := by
  rw [P.capture_eq_canonical]
  exact capture_preserves_exit T n k

/-- La branche directe du même partenariat redonne l'entrée `(0,1)` du transport cross. -/
theorem FiberedCanonicalZeroPrimePartnership.direct_holonomy_eq_crossTransport
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    P.directCarrier.toBlockHolonomy 2 4
      = TrueZeroReflectedCrossTransport (P.zero : ℂ) 0 1 := by
  rw [P.directCarrier_eq_canonical]
  exact canonicalCarrier_toBlockHolonomy_eq_crossTransport_zero_one P.zero

/-- La branche miroir du même partenariat redonne l'entrée `(1,0)` du transport cross. -/
theorem FiberedCanonicalZeroPrimePartnership.reflected_holonomy_eq_crossTransport
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    P.reflectedCarrier.toBlockHolonomy 2 4
      = TrueZeroReflectedCrossTransport (P.zero : ℂ) 1 0 := by
  rw [P.reflectedCarrier_eq_canonical]
  exact canonicalCarrier_reflected_toBlockHolonomy_eq_crossTransport_one_zero P.zero

/-- **Soudure de provenance complète sans fidélité terminale.**
Le transport réfléchi est reconstruit depuis les DEUX carriers du même partenariat fibré. -/
theorem FiberedCanonicalZeroPrimePartnership.crossTransport_eq_carrier_holonomies
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    TrueZeroReflectedCrossTransport (P.zero : ℂ)
      = !![0, P.directCarrier.toBlockHolonomy 2 4;
           P.reflectedCarrier.toBlockHolonomy 2 4, 0] := by
  rw [P.direct_holonomy_eq_crossTransport, P.reflected_holonomy_eq_crossTransport]
  rw [TrueZeroReflectedCrossTransport]
  norm_num [Matrix.etaExpand_eq]

/-- Le partenariat fibré canonique existe pour tout vrai zéro dès que la tranche de hauteur
contient ce membre. Son existence ne contient donc aucune force terminale. -/
theorem fiberedCanonicalZeroPrimePartnership_exists
    (T : ℝ) (n k : ℕ) (ρ : {z : ℂ // IsNontrivialZetaZero z})
    (hT : |(ρ : ℂ).im| < T) :
    ∃ P : FiberedCanonicalZeroPrimePartnership T n k,
      P.zero = ρ := by
  exact ⟨canonicalFiberedZeroPrimePartnership T n k ρ hT, rfl⟩

/-! ## Spécialisation canonique du bloc terminal `[2,4)`

Le cutoff `|Im ρ| + 1` est déterminé par le membre. Aucun paramètre arbitraire ne subsiste. -/

noncomputable def canonicalFiberedPartnershipCutoff
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) : ℝ := |(ρ : ℂ).im| + 1

theorem zero_height_lt_canonicalFiberedPartnershipCutoff
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    |(ρ : ℂ).im| < canonicalFiberedPartnershipCutoff ρ := by
  unfold canonicalFiberedPartnershipCutoff
  linarith

/-- Partenariat canonique de chaque vrai zéro sur les deux arêtes du bloc `[2,4)`. -/
noncomputable def canonicalFiberedPartnershipAtZero
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    FiberedCanonicalZeroPrimePartnership (canonicalFiberedPartnershipCutoff ρ) 2 2 :=
  canonicalFiberedZeroPrimePartnership _ 2 2 ρ
    (zero_height_lt_canonicalFiberedPartnershipCutoff ρ)

/-- Certificat nonterminal complet : toutes les identités demandées portent sur UN SEUL
partenariat fibré. Il ne contient aucune égalité entre les deux holonomies. -/
structure FiberedCanonicalPartnershipCertificate {T : ℝ} {n k : ℕ}
    (P : FiberedCanonicalZeroPrimePartnership T n k) : Prop where
  truePairInCapturedSlice :
    (P.zero : ℂ) ∈ zeroHeightFinset P.capture.source T
      ∧ ((reflectConjZero P.zero : {z : ℂ // IsNontrivialZetaZero z}) : ℂ)
          ∈ zeroHeightFinset P.capture.source T
  captureSourceCanonical : P.capture.source = canonicalZetaZeroSource
  capturePrimeSideEqM :
    P.capture.primeSide = completeGrammarBlockOf piCount p gnat n k
  capturePrimeSideEqMZ :
    P.capture.primeSide
      = completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k
  directCarrierCanonical : P.directCarrier = canonicalCarrier P.zero
  reflectedCarrierCanonical : P.reflectedCarrier = canonicalCarrier (reflectConjZero P.zero)
  sameHeight :
    ((P.reflectedCarrier.basePoint : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).im
      = ((P.directCarrier.basePoint : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).im
  directFiberCanonical :
    P.directFiber = PrimeHeightCrossPairFiber (P.zero : ℂ).im (P.zero : ℂ).re
  reflectedFiberCanonical :
    P.reflectedFiber = PrimeHeightCrossPairFiber (P.zero : ℂ).im (1 - (P.zero : ℂ).re)
  sameGrammar : ∀ m : ℕ,
    P.reflectedCarrier.toGrammarState m = P.directCarrier.toGrammarState m
  directHolonomy :
    P.directCarrier.toBlockHolonomy 2 4 = TrueZeroReflectedCrossTransport (P.zero : ℂ) 0 1
  reflectedHolonomy :
    P.reflectedCarrier.toBlockHolonomy 2 4 = TrueZeroReflectedCrossTransport (P.zero : ℂ) 1 0
  crossTransportReconstructed :
    TrueZeroReflectedCrossTransport (P.zero : ℂ)
      = !![0, P.directCarrier.toBlockHolonomy 2 4;
           P.reflectedCarrier.toBlockHolonomy 2 4, 0]

theorem FiberedCanonicalZeroPrimePartnership.certificate
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    FiberedCanonicalPartnershipCertificate P where
  truePairInCapturedSlice :=
    ⟨P.zero_mem_captured_height_slice, P.reflected_mem_captured_height_slice⟩
  captureSourceCanonical := P.capture_source_eq_canonical
  capturePrimeSideEqM := P.capture_primeSide_eq_M
  capturePrimeSideEqMZ := P.capture_primeSide_eq_MZ
  directCarrierCanonical := P.directCarrier_eq_canonical
  reflectedCarrierCanonical := P.reflectedCarrier_eq_canonical
  sameHeight := P.same_height
  directFiberCanonical := P.directFiber_eq_canonical
  reflectedFiberCanonical := P.reflectedFiber_eq_canonical
  sameGrammar := P.reflectedCarrier_grammarState
  directHolonomy := P.direct_holonomy_eq_crossTransport
  reflectedHolonomy := P.reflected_holonomy_eq_crossTransport
  crossTransportReconstructed := P.crossTransport_eq_carrier_holonomies

/-- Provenance canonique inconditionnelle, destinée à raffiner un champ TDD existant. -/
def CanonicalFiberedPartnershipProvenance : Prop :=
  ∀ ρ : {z : ℂ // IsNontrivialZetaZero z},
    FiberedCanonicalPartnershipCertificate (canonicalFiberedPartnershipAtZero ρ)

theorem canonicalFiberedPartnershipProvenance_holds :
    CanonicalFiberedPartnershipProvenance :=
  fun ρ => (canonicalFiberedPartnershipAtZero ρ).certificate

end RhGap

#check RhGap.FiberedCanonicalZeroPrimePartnership
#check RhGap.canonicalFiberedZeroPrimePartnership
#check RhGap.FiberedCanonicalZeroPrimePartnership.capture_source_eq_canonical
#check RhGap.FiberedCanonicalZeroPrimePartnership.capture_primeSide_eq_M
#check RhGap.FiberedCanonicalZeroPrimePartnership.capture_primeSide_eq_MZ
#check RhGap.FiberedCanonicalZeroPrimePartnership.reflected_height_lt
#check RhGap.FiberedCanonicalZeroPrimePartnership.direct_holonomy_eq_crossTransport
#check RhGap.FiberedCanonicalZeroPrimePartnership.reflected_holonomy_eq_crossTransport
#check RhGap.FiberedCanonicalZeroPrimePartnership.crossTransport_eq_carrier_holonomies
#check RhGap.fiberedCanonicalZeroPrimePartnership_exists
#check RhGap.canonicalFiberedPartnershipAtZero
#check RhGap.FiberedCanonicalZeroPrimePartnership.carrier_pair_localizes_captured_true_pair
#check RhGap.FiberedCanonicalZeroPrimePartnership.capture_transition
#check RhGap.FiberedCanonicalPartnershipCertificate
#check RhGap.canonicalFiberedPartnershipProvenance_holds
