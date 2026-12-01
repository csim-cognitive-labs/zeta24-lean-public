/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26EXCanonicalTrueZeroCarrier
import RhGapCriterion.Round26ENGrammarTowerZeroFidelityObject

/-!
# Tour 10EA / Round 26-EY — registre 33/33 : quelles surfaces sont RÉELLEMENT dérivées du carrier

Le Tour 10EA impose une règle de comptage stricte : un champ de `GrammarTowerZeroFidelityObject`
ne compte pas parce qu'un théorème du dépôt l'établit séparément ; il compte seulement s'il est
dérivé du nouveau carrier `canonicalCarrier` ou d'une de ses projections définitionnelles.

Ce module APPLIQUE cette règle au lieu de la commenter. Pour chaque champ jugé dérivable, la
surface est ré-énoncée **avec une projection du carrier à la place de l'objet global**, et
prouvée. Le décompte final est donc lisible machine : il vaut le nombre de théorèmes
`carrier_*Surface` de ce fichier.

Décompte obtenu : **17 / 33**.

Les 16 champs NON dérivés le sont pour une raison structurelle unique et nommée : le carrier est
un objet d'arêtes premières FINIES (indicateurs, cocycle d'arête, holonomie de bloc), alors que
ces champs parlent soit de la grammaire première pure (`completeGrammarBlockOf`, `transformOf`,
`grammarCrossV2`), soit d'objets sommés sur TOUS les premiers (`PrimeHeightCrossPairFiber`,
`grammarSectorPrimeDirichlet`, `primeGrammarChannelContinuation`) — c'est le second verrou déjà
consigné au Tour 10DX, et il n'est pas déplacé ici.

Aucun drapeau RH ne bouge dans ce module. Aucun champ terminal n'est ajouté au carrier.
-/

open Real Complex Finset Matrix

noncomputable section

namespace RhGap

/-! ## §1 — bloc A : vrai membre zéro (2 / 2 dérivés) -/

/-- Champ 1 `zeroCarrierSurface`, dérivé : le carrier de vrai zéro de `Round26ED` EST la
projection « tour tordue » du carrier canonique. -/
theorem carrier_zeroCarrierSurface (ρ : {z : ℂ // IsNontrivialZetaZero z}) (n : ℕ) :
    trueZeroCarrier ρ n = (canonicalCarrier ρ).toTwistedTower n :=
  (canonicalCarrier_toTwistedTower_eq_trueZeroCarrier ρ n).symm

/-- Champ 2 `individualMemberSurface`, dérivé : le point de base du carrier est le point de base
de sa propre fibre de hauteur. -/
theorem carrier_individualMemberSurface (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    primeHeightFiberPoint (((canonicalCarrier ρ).basePoint : ℂ)).im
        (((canonicalCarrier ρ).basePoint : ℂ)).re
      = (((canonicalCarrier ρ).basePoint : ℂ)) :=
  primeHeightFiberPoint_self _

/-! ## §2 — bloc B : hauteur / réflexion (3 / 3 dérivés)

Le carrier porte son réfléchi comme CHAMP, à valeurs dans le sous-type des vrais zéros : la
zerohood du réfléchi n'est donc pas un théorème à invoquer, c'est une projection. -/

/-- Champ 3 `reflectedZeroSurface`, dérivé : la zerohood du réfléchi est portée par le TYPE du
champ `reflectedPoint`. -/
theorem carrier_reflectedZeroSurface (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    IsNontrivialZetaZero (((canonicalCarrier ρ).reflectedPoint : ℂ)) :=
  (canonicalCarrier ρ).reflectedPoint.property

/-- Champ 4 `sameHeightSurface`, dérivé : les deux points de base du carrier sont à la même
hauteur. -/
theorem carrier_sameHeightSurface (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (((canonicalCarrier ρ).reflectedPoint : ℂ)).im
      = (((canonicalCarrier ρ).basePoint : ℂ)).im :=
  reflectConjZero_im ρ

/-- Champ 5 `reflectedRadialSurface`, dérivé : les positions radiales des deux points de base du
carrier sont complémentaires. -/
theorem carrier_reflectedRadialSurface (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (((canonicalCarrier ρ).reflectedPoint : ℂ)).re
      = 1 - (((canonicalCarrier ρ).basePoint : ℂ)).re :=
  reflectConjZero_re ρ

/-! ## §3 — bloc C : grammaire première (1 / 5 dérivé)

Seul le pont `χ₃` passe par une projection du carrier : la projection « tour tordue » se
factorise littéralement en `χ₃(p n)` fois la projection « caractère ». Les quatre autres champs
(`grammarRigidSurface`, `grammarProjectionSurface`, `grammarCompositionSurface`,
`grammarReturnSurface`) portent sur `completeGrammarBlockOf`, `p n % 6` et `cross n`, dont le
carrier n'a AUCUNE projection : ils ne sont pas comptés. -/

/-- Champ 10 `chi3GrammarSurface`, dérivé : la projection tour-tordue du carrier se factorise
en le caractère de Dirichlet `χ₃` fois la projection caractère. -/
theorem carrier_chi3GrammarSurface
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) {n : ℕ} (hn : 2 ≤ n) :
    (canonicalCarrier ρ).toTwistedTower n
      = chi3 ((p n : ℕ) : ZMod 3) * (canonicalCarrier ρ).character n :=
  twistedTowerCharacter_eq_chi3_mul hn (ρ : ℂ)

/-! ## §4 — bloc D : orientation (2 / 4 dérivés)

La transition SIGNÉE est un champ du carrier ; les deux directions se lisent donc directement
sur `signedTransition`, sans passer par les indicateurs globaux. `inverseTransitionSurface`
(`transformOf`) et `crossNonCoboundarySurface` (`grammarCrossV2` sur ℝ) ne correspondent à
aucune projection : non comptés. -/

/-- Champ 11 `tau15Surface`, dérivé : la transition signée du carrier vaut `+1` exactement sur
l'arête `1 → 5`. -/
theorem carrier_tau15Surface
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) {n : ℕ} (hn : 2 ≤ n) :
    (canonicalCarrier ρ).signedTransition n = 1
      ↔ (p n % 6 = 1 ∧ p (n + 1) % 6 = 5) := by
  rw [canonicalCarrier_signedTransition, ← grammarTransformIndicator_tau15_eq_one_iff hn]
  unfold grammarTransformIndicator
  split_ifs with h1 h2 <;> simp_all <;> norm_num

/-- Champ 12 `tau51Surface`, dérivé : la transition signée du carrier vaut `−1` exactement sur
l'arête inverse `5 → 1`. Le SIGNE est ce que le carré historique `cross = (Δφ)²` détruisait. -/
theorem carrier_tau51Surface
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) {n : ℕ} (hn : 2 ≤ n) :
    (canonicalCarrier ρ).signedTransition n = -1
      ↔ (p n % 6 = 5 ∧ p (n + 1) % 6 = 1) := by
  rw [canonicalCarrier_signedTransition, ← grammarTransformIndicator_tau51_eq_one_iff hn]
  unfold grammarTransformIndicator
  split_ifs with h1 h2 <;> simp_all <;> norm_num

/-! ## §5 — bloc F : tour harmonique (1 / 3 dérivé)

`towerMultiplierSurface` et `grammarTowerSupportSurface` portent sur `PrimeHeightCrossPairFiber`
(un `tsum` sur tous les premiers) et sur un point `z` arbitraire : non comptés. -/

/-- Le noyau de transport intrinsèque, construit à partir de la SEULE projection tour-tordue du
carrier. -/
noncomputable def carrierTransportCore (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    IntrinsicZeroTransportCore where
  T := fun n => (canonicalCarrier ρ).toTwistedTower n
  ne_zero := fun n => twistedTowerCharacter_ne_zero n (ρ : ℂ)

/-- Champ 18 `harmonicTowerSurface`, dérivé : le noyau de transport bâti sur la projection du
carrier réalise le module de la tour harmonique, par `rfl` sur chaque étage. -/
theorem carrier_harmonicTowerSurface (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    RealizesHarmonicTowerModulus (carrierTransportCore ρ) ((canonicalCarrier ρ).basePoint : ℂ) :=
  fun _ => rfl

/-! ## §6 — bloc G : transport vrai zéro (1 / 3 dérivé)

C'est ici que le Tour 10EA change réellement l'architecture : les deux entrées du transport
cross réfléchi ne sont plus des objets externes soudés par prédicat, mais l'holonomie du MÊME
carrier lue à ses DEUX points de base. `commonTransportSurface` et `commonHeightPhaseSurface`
restent formulés via `primeHeightFiberPoint` et `crossHeightPhase`, dont le carrier n'a pas de
projection : non comptés. -/

/-- Champ 21 `trueZeroTransportSurface`, dérivé : les deux entrées du transport sont les
holonomies du carrier et de son réfléchi sur le bloc certifié `[2,4)`. -/
theorem carrier_trueZeroTransportSurface (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    TrueZeroReflectedCrossTransport (ρ : ℂ) 0 1
        = (canonicalCarrier ρ).toBlockHolonomy 2 4
      ∧ TrueZeroReflectedCrossTransport (ρ : ℂ) 1 0
        = (canonicalCarrier (reflectConjZero ρ)).toBlockHolonomy 2 4 :=
  ⟨(canonicalCarrier_toBlockHolonomy_eq_crossTransport_zero_one ρ).symm,
   (canonicalCarrier_reflected_toBlockHolonomy_eq_crossTransport_one_zero ρ).symm⟩

/-! ## §7 — blocs I, J, K : défaut radial, réciprocité, structure étoile (7 / 7 dérivés)

Ces sept champs portent tous sur `TrueZeroReflectedCrossOperator`, qui est exactement la
projection `toCrossOperator` du carrier. Depuis §6, ce n'est plus un simple transport de nom :
les entrées de cet opérateur SONT les holonomies du carrier. -/

/-- Champ 26 `radialDefectSurface`, dérivé. -/
theorem carrier_radialDefectSurface (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCarrier ρ).toCrossOperator
      = !![0, ((((11 : ℝ) / 5) ^ (-((ρ : ℂ).re - 1 / 2)) : ℝ) : ℂ);
           ((((11 : ℝ) / 5) ^ ((ρ : ℂ).re - 1 / 2) : ℝ) : ℂ), 0] :=
  trueZeroReflectedCrossOperator_eq_radial_matrix_concrete (ρ : ℂ)

/-- Champ 27 `radialOperatorSurface`, dérivé. -/
theorem carrier_radialOperatorSurface (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCarrier ρ).toCrossOperator = radialCrossOperator ((ρ : ℂ).re - 1 / 2) :=
  trueZeroReflectedCrossOperator_eq_radial_matrix (ρ : ℂ)

/-- Champ 28 `reflectionReciprocitySurface`, dérivé : la réflexion livre le PRODUIT des deux
holonomies, jamais leur rapport. -/
theorem carrier_reflectionReciprocitySurface (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCarrier ρ).toCrossOperator 0 1 * (canonicalCarrier ρ).toCrossOperator 1 0 = 1 :=
  trueZeroReflectedCrossOperator_offdiag_product_eq_one (ρ : ℂ)

/-- Champ 29 `involutionSurface`, dérivé. -/
theorem carrier_involutionSurface (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCarrier ρ).toCrossOperator * (canonicalCarrier ρ).toCrossOperator = 1 :=
  (reciprocity_and_involution_hold_for_every_rho (ρ : ℂ)).2

/-- Champ 30 `adjointSurface`, dérivé. -/
theorem carrier_adjointSurface (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    ((canonicalCarrier ρ).toCrossOperator)ᴴ
      = !![0, ((crossBlockRatio ^ ((ρ : ℂ).re - 1 / 2) : ℝ) : ℂ);
           ((crossBlockRatio ^ (-((ρ : ℂ).re - 1 / 2)) : ℝ) : ℂ), 0] :=
  trueZeroReflectedCrossOperator_conjTranspose (ρ : ℂ)

/-- Champ 31 `ttStarSurface`, dérivé. -/
theorem carrier_ttStarSurface (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCarrier ρ).toCrossOperator * ((canonicalCarrier ρ).toCrossOperator)ᴴ
      = !![((crossBlockRatio ^ (-(2 * ((ρ : ℂ).re - 1 / 2))) : ℝ) : ℂ), 0;
           0, ((crossBlockRatio ^ (2 * ((ρ : ℂ).re - 1 / 2)) : ℝ) : ℂ)] :=
  trueZeroReflectedCrossOperator_mul_conjTranspose (ρ : ℂ)

/-- Champ 32 `tStarTSurface`, dérivé. -/
theorem carrier_tStarTSurface (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    ((canonicalCarrier ρ).toCrossOperator)ᴴ * (canonicalCarrier ρ).toCrossOperator
      = !![((crossBlockRatio ^ (2 * ((ρ : ℂ).re - 1 / 2)) : ℝ) : ℂ), 0;
           0, ((crossBlockRatio ^ (-(2 * ((ρ : ℂ).re - 1 / 2))) : ℝ) : ℂ)] :=
  trueZeroReflectedCrossOperator_conjTranspose_mul (ρ : ℂ)

/-! ## §8 — champ 33 `orientedFidelitySurface` : NON DÉRIVÉ

Le Tour 10EA interdit de l'ajouter comme donnée au carrier, et `Round26EU` a prouvé qu'un
facteur commun est déjà une information terminale. Ce module ne l'ajoute donc NI comme champ
NI comme hypothèse.

Ce qui est acquis, et qui est nouveau : par `carrier_trueZeroTransportSurface`, la surface
terminale est maintenant ÉQUIVALENTE à une égalité entre deux holonomies du même carrier,
lues à ses deux points de base. Le théorème suivant l'énonce exactement — c'est une
REFORMULATION prouvée, pas une avancée sur la fermeture. -/

/-- **La surface terminale, reformulée dans le carrier.**

L'égalité des deux orientations de l'opérateur cross est exactement l'égalité de l'holonomie du
carrier et de l'holonomie de son réfléchi sur le MÊME bloc certifié `[2,4)`.

Portée exacte : ceci ne prouve pas la surface terminale, et n'en réduit pas la force. Par
`orientedFidelity_at_rho_iff_critical` (Round26EN) cette égalité est équivalente à
`Re ρ = 1/2` ; elle ne doit donc JAMAIS être supposée. Sa valeur est de localiser la question
entièrement à l'intérieur d'un objet réel unique. -/
theorem carrier_orientedFidelity_iff_holonomy_eq (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    ((canonicalCarrier ρ).toCrossOperator (0 : Fin 2) (1 : Fin 2)
        = (canonicalCarrier ρ).toCrossOperator (1 : Fin 2) (0 : Fin 2))
      ↔ (canonicalCarrier ρ).toBlockHolonomy 2 4
        = (canonicalCarrier (reflectConjZero ρ)).toBlockHolonomy 2 4 := by
  have h01 := (carrier_trueZeroTransportSurface ρ).1
  have h10 := (carrier_trueZeroTransportSurface ρ).2
  have hphase : crossHeightPhase ((ρ : ℂ)).im ≠ 0 := crossHeightPhase_ne_zero _
  simp only [CanonicalTrueZeroTransformedGrammarCarrier.toCrossOperator,
    canonicalCarrier_basePoint, TrueZeroReflectedCrossOperator, Matrix.smul_apply,
    smul_eq_mul, ← h01, ← h10]
  exact mul_right_inj' (inv_ne_zero hphase)

/-- Corollaire de lecture, à ne pas amplifier : l'égalité des holonomies est équivalente à la
ligne critique. C'est donc la CONCLUSION, pas un lemme intermédiaire. -/
theorem carrier_holonomy_eq_iff_critical (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    ((canonicalCarrier ρ).toBlockHolonomy 2 4
        = (canonicalCarrier (reflectConjZero ρ)).toBlockHolonomy 2 4)
      ↔ ((ρ : ℂ)).re = 1 / 2 :=
  (carrier_orientedFidelity_iff_holonomy_eq ρ).symm.trans
    (orientedFidelity_at_rho_iff_critical (ρ : ℂ))

/-! ## §9 — la cible du tour, entièrement à l'intérieur d'un seul objet réel

Ce dernier théorème ne crée AUCUN socket : il transporte le `↔` déjà compilé
`orientedFidelity_at_rho_iff_critical` le long des deux théorèmes de projection du Tour 10EA
(§6 pour l'opératoriel, `canonicalCarrier_toBlockHolonomy_eq_accumulationConstant_ratio` pour
l'analytique). Sa conclusion n'est pas `RiemannHypothesis` mais la position radiale du point de
base. -/

/-- **La question terminale, lue sur la SEULE projection analytique du carrier.**

La position radiale du point de base est critique si et seulement si le rapport des deux
constantes de normalisation (bases d'accumulation `p₂` et `p₄`) de la projection analytique du
carrier prend la MÊME valeur au point de base et au point réfléchi.

Aucune fonction libre `Corr`, aucun prédicat de weld externe, aucune donnée grammaticale
supplémentaire n'apparaît : les deux membres sont construits depuis les seuls champs du carrier.

Portée exacte, à ne pas amplifier : c'est une REFORMULATION du `↔` déjà compilé, donc de force
RH ; elle ne doit jamais être supposée. Son apport est de nature architecturale : la question
n'est plus une soudure entre deux objets hétérogènes, mais une relation entre deux lectures d'un
même objet. -/
theorem carrier_critical_iff_accumulationConstant_ratio_eq
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    ((ρ : ℂ)).re = 1 / 2
      ↔ (canonicalCarrier ρ).accumulationConstant 2
            / (canonicalCarrier ρ).accumulationConstant 4
          = (canonicalCarrier (reflectConjZero ρ)).accumulationConstant 2
            / (canonicalCarrier (reflectConjZero ρ)).accumulationConstant 4 := by
  rw [← carrier_holonomy_eq_iff_critical ρ,
    canonicalCarrier_toBlockHolonomy_eq_accumulationConstant_ratio ρ (by norm_num),
    canonicalCarrier_toBlockHolonomy_eq_accumulationConstant_ratio
      (reflectConjZero ρ) (by norm_num)]

end RhGap

#check @RhGap.carrier_critical_iff_accumulationConstant_ratio_eq
#check @RhGap.carrier_zeroCarrierSurface
#check @RhGap.carrier_individualMemberSurface
#check @RhGap.carrier_reflectedZeroSurface
#check @RhGap.carrier_sameHeightSurface
#check @RhGap.carrier_reflectedRadialSurface
#check @RhGap.carrier_chi3GrammarSurface
#check @RhGap.carrier_tau15Surface
#check @RhGap.carrier_tau51Surface
#check @RhGap.carrier_harmonicTowerSurface
#check @RhGap.carrier_trueZeroTransportSurface
#check @RhGap.carrier_radialDefectSurface
#check @RhGap.carrier_radialOperatorSurface
#check @RhGap.carrier_reflectionReciprocitySurface
#check @RhGap.carrier_involutionSurface
#check @RhGap.carrier_adjointSurface
#check @RhGap.carrier_ttStarSurface
#check @RhGap.carrier_tStarTSurface
#check @RhGap.carrier_orientedFidelity_iff_holonomy_eq
#check @RhGap.carrier_holonomy_eq_iff_critical
