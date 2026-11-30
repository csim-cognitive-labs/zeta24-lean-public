/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs
-/
import RhGapCriterion.Round26FDPerronCarrierHolonomy
import RhGapCriterion.Round26FDOrientedResidueCarrierWeld
import RhGapCriterion.Round26ENGrammarTowerZeroFidelityObject
import RhGapCriterion.Round26AVReflectedDifferenceClosedForm
import RhGapCriterion.Round26AORigidCoupledGrammar
import RhGapCriterion.Round26DNTwistedTowerCocycle
import RhGapCriterion.Round26FBReflectedSourceAudit

/-!
# Tour 10EC / Round 26-FG — matrice six voies du producteur terminal

Une seule propriété du TDD reste non dérivée : `orientedFidelitySurface`.  Ce module teste
EN PARALLÈLE six mécanismes candidats `H1 … H6`, chacun sous deux portes :

* GATE 1 — SOCKET  : `Hi → orientedFidelitySurface → GrammarTowerZeroFidelityObject → RH` ;
* GATE 2 — PRODUCER: `Hi` se déduit-elle inconditionnellement du dépôt ?

Aucune `Hi` n'est un axiome : chacune est un argument explicite du théorème socket.

Résultat machine du tour : les SIX sockets compilent, et les SIX hypothèses sont prouvées
ÉQUIVALENTES à `RiemannHypothesis`.  Par la règle d'anti-circularité (une hypothèse déjà
auditée `↔ RH` ne peut jamais servir de producteur), AUCUNE des six ne peut être promue
productrice sans prouver RH.  La matrice six voies est donc une FAMILLE DE
REFORMULATIONS, pas six routes indépendantes.
-/

open Complex Filter

noncomputable section

namespace RhGap

/-- Abréviation locale : le vrai zéro comme sous-type. -/
local notation "Z" => {z : ℂ // IsNontrivialZetaZero z}

/-! ## §0 — la cible terminale et le socle commun -/

/-- La 33e surface, sous forme de `Prop` autonome. -/
def OrientedFidelitySurface : Prop :=
  ∀ ρ : ℂ, IsNontrivialZetaZero ρ →
    TrueZeroReflectedCrossOperator ρ (0 : Fin 2) (1 : Fin 2)
      = TrueZeroReflectedCrossOperator ρ (1 : Fin 2) (0 : Fin 2)

/-- **La surface terminale construit l'objet TDD complet, 33/33.**  Les 32 surfaces non
terminales sont reprises telles quelles de `grammarTowerZeroFidelityObjectMinusFidelity_holds`. -/
theorem grammarTowerZeroFidelityObject_of_orientedFidelitySurface
    (h : OrientedFidelitySurface) : GrammarTowerZeroFidelityObject :=
  { grammarTowerZeroFidelityObjectMinusFidelity_holds with orientedFidelitySurface := h }

/-- **Le socle commun des six sockets.** -/
theorem rh_of_orientedFidelitySurface (h : OrientedFidelitySurface) : RiemannHypothesis :=
  riemannHypothesis_of_grammarTowerZeroFidelityObject
    (grammarTowerZeroFidelityObject_of_orientedFidelitySurface h)

/-- Réciproque : `RH` redonne la surface terminale (elle est donc exactement de force RH). -/
theorem orientedFidelitySurface_of_rh (h : RiemannHypothesis) : OrientedFidelitySurface := by
  intro ρ hρ
  exact (orientedFidelity_at_rho_iff_critical ρ).mpr (h ρ hρ.1 hρ.2.1 hρ.2.2)

/-- Toute hypothèse dont le socket compile est AU MOINS de force RH. -/
theorem orientedFidelitySurface_iff_rh : OrientedFidelitySurface ↔ RiemannHypothesis :=
  ⟨rh_of_orientedFidelitySurface, orientedFidelitySurface_of_rh⟩

/-- Passage `RH → ligne critique` sur un vrai zéro du sous-type. -/
theorem re_eq_half_of_rh (h : RiemannHypothesis) (ρ : Z) : (ρ : ℂ).re = 1 / 2 :=
  h (ρ : ℂ) ρ.property.1 ρ.property.2.1 ρ.property.2.2

/-- Les deux échelles premières du bloc certifié `[2,4)` sont distinctes. -/
theorem p_two_ne_p_four : ((p 2 : ℕ) : ℝ) ≠ ((p 4 : ℕ) : ℝ) := by
  have h : (p 2 : ℕ) < (p 4 : ℕ) := p_strictMono (by norm_num)
  exact_mod_cast h.ne

/-- La signature de Perron centrée ne s'annule jamais à une échelle positive. -/
theorem centeredPerronResidueSignature_ne_zero (ρ : Z) {P : ℝ} (hP : 0 < P) :
    centeredPerronResidueSignature ρ P ≠ 0 := by
  rw [centeredPerronResidueSignature_eq_rawZeroPrimeSignature ρ hP]
  exact rawZeroPrimeSignature_ne_zero ρ hP


/-! ## §1 — H1 : DÉTERMINANT PERRON RÉFLÉCHI À DEUX ÉCHELLES

`S ρ P := centeredPerronResidueSignature ρ P` est le résidu de Perron du vrai zéro, centré
sur la ligne de l'étage 1 (Round26FD).  Aucune division n'est posée dans `H1Determinant` :
l'amplitude `reflectedRowCoeff` est éliminée par produit croisé. -/

/-- **H1a — forme déterminant (sans division).** -/
def H1Determinant : Prop :=
  ∀ ρ : Z,
    centeredPerronResidueSignature ρ ((p 2 : ℕ) : ℝ)
        * centeredPerronResidueSignature (reflectConjZero ρ) ((p 4 : ℕ) : ℝ)
      = centeredPerronResidueSignature ρ ((p 4 : ℕ) : ℝ)
        * centeredPerronResidueSignature (reflectConjZero ρ) ((p 2 : ℕ) : ℝ)

/-- **H1b — même quotient sur les deux bases.** -/
def H1Ratio : Prop :=
  ∀ ρ : Z,
    centeredPerronResidueSignature ρ ((p 2 : ℕ) : ℝ)
        / centeredPerronResidueSignature ρ ((p 4 : ℕ) : ℝ)
      = centeredPerronResidueSignature (reflectConjZero ρ) ((p 2 : ℕ) : ℝ)
        / centeredPerronResidueSignature (reflectConjZero ρ) ((p 4 : ℕ) : ℝ)

/-- **H1c — facteur de réflexion indépendant de la base.** -/
def H1Lambda : Prop :=
  ∀ ρ : Z, ∃ l : ℂ, l ≠ 0 ∧
    centeredPerronResidueSignature ρ ((p 2 : ℕ) : ℝ)
        = l * centeredPerronResidueSignature (reflectConjZero ρ) ((p 2 : ℕ) : ℝ) ∧
    centeredPerronResidueSignature ρ ((p 4 : ℕ) : ℝ)
        = l * centeredPerronResidueSignature (reflectConjZero ρ) ((p 4 : ℕ) : ℝ)

theorem h1Determinant_iff_h1Ratio : H1Determinant ↔ H1Ratio := by
  constructor <;> intro h ρ <;>
    [ (have h2 := centeredPerronResidueSignature_ne_zero ρ (p_pos_real 4);
       have h4 := centeredPerronResidueSignature_ne_zero (reflectConjZero ρ) (p_pos_real 4));
      (have h2 := centeredPerronResidueSignature_ne_zero ρ (p_pos_real 4);
       have h4 := centeredPerronResidueSignature_ne_zero (reflectConjZero ρ) (p_pos_real 4)) ]
  · field_simp
    linear_combination h ρ
  · have := h ρ
    field_simp at this
    linear_combination this

theorem h1Lambda_of_h1Ratio (h : H1Ratio) : H1Lambda := by
  intro ρ
  have hr2 := centeredPerronResidueSignature_ne_zero (reflectConjZero ρ) (p_pos_real 2)
  have hr4 := centeredPerronResidueSignature_ne_zero (reflectConjZero ρ) (p_pos_real 4)
  have hρ4 := centeredPerronResidueSignature_ne_zero ρ (p_pos_real 4)
  refine ⟨centeredPerronResidueSignature ρ ((p 2 : ℕ) : ℝ)
      / centeredPerronResidueSignature (reflectConjZero ρ) ((p 2 : ℕ) : ℝ), ?_, ?_, ?_⟩
  · exact div_ne_zero (centeredPerronResidueSignature_ne_zero ρ (p_pos_real 2)) hr2
  · rw [div_mul_cancel₀ _ hr2]
  · have hcross := h ρ
    field_simp at hcross
    field_simp
    linear_combination (-1 : ℂ) * hcross

theorem h1Ratio_of_h1Lambda (h : H1Lambda) : H1Ratio := by
  intro ρ
  obtain ⟨l, hl, h2, h4⟩ := h ρ
  have hr2 := centeredPerronResidueSignature_ne_zero (reflectConjZero ρ) (p_pos_real 2)
  have hr4 := centeredPerronResidueSignature_ne_zero (reflectConjZero ρ) (p_pos_real 4)
  rw [h2, h4, mul_div_mul_left _ _ hl]

/-- **GATE 1 — H1 SOCKET.**  `H1 → orientedFidelitySurface`. -/
theorem orientedFidelitySurface_of_h1 (h : H1Determinant) : OrientedFidelitySurface := by
  intro ρ hρ
  exact (orientedFidelity_at_rho_iff_centeredPerronResidue_ratio_eq ⟨ρ, hρ⟩).mpr
    ((h1Determinant_iff_h1Ratio.mp h) ⟨ρ, hρ⟩)

/-- **GATE 1 — H1 socket terminal, jusqu'à `RiemannHypothesis`.** -/
theorem rh_of_h1 (h : H1Determinant) : RiemannHypothesis :=
  rh_of_orientedFidelitySurface (orientedFidelitySurface_of_h1 h)

/-- **GATE 2 — H1 est EXACTEMENT de force RH** : la réciproque compile aussi, donc `H1` est
une reformulation et jamais un producteur admissible. -/
theorem h1Determinant_iff_rh : H1Determinant ↔ RiemannHypothesis := by
  refine ⟨rh_of_h1, fun h ρ => ?_⟩
  have hcrit : (ρ : ℂ).re = 1 / 2 := re_eq_half_of_rh h ρ
  rw [reflectConjZero_eq_self_iff.mpr hcrit]
  ring

/-! ## §2 — H2 : RÉFLEXION LAURENT / SCALAIRE COMMUN DE CHANGEMENT DE BASE

`carrierBaseLaurentDatum ρ M` est la donnée de Laurent du vrai zéro lue au point de base `M`
du carrier (Round26FD).  H2 ne demande PAS `λ = 1` : elle demande seulement que le facteur de
réflexion soit INDÉPENDANT DE LA BASE. -/

theorem carrierBaseLaurentDatum_ne_zero (ρ : Z) (M : ℕ) :
    carrierBaseLaurentDatum ρ M ≠ 0 :=
  mul_ne_zero (canonicalCarrier_accumulationConstant_ne_zero_at ρ M)
    (carrierOrientedResidue_ne_zero ρ)

/-- **H2 — le facteur de réflexion Laurent est indépendant de la base.** -/
def H2BaseIndependentReflectionFactor : Prop :=
  ∀ ρ : Z, ∃ l : ℂ, l ≠ 0 ∧
    carrierBaseLaurentDatum ρ 2 = l * carrierBaseLaurentDatum (reflectConjZero ρ) 2 ∧
    carrierBaseLaurentDatum ρ 4 = l * carrierBaseLaurentDatum (reflectConjZero ρ) 4

/-- Étape intermédiaire : l'égalité des deux transports réfléchis. -/
theorem crossTransport_offdiag_eq_of_h2
    (h : H2BaseIndependentReflectionFactor) (ρ : Z) :
    TrueZeroReflectedCrossTransport (ρ : ℂ) 0 1
      = TrueZeroReflectedCrossTransport (ρ : ℂ) 1 0 := by
  obtain ⟨l, hl, h2, h4⟩ := h ρ
  rw [← carrierBaseLaurentDatum_ratio_eq_crossTransport_zero_one,
    ← carrierBaseLaurentDatum_reflected_ratio_eq_crossTransport_one_zero, h2, h4,
    mul_div_mul_left _ _ hl]

/-- **GATE 1 — H2 SOCKET.** -/
theorem orientedFidelitySurface_of_h2
    (h : H2BaseIndependentReflectionFactor) : OrientedFidelitySurface := by
  intro ρ hρ
  have hT := crossTransport_offdiag_eq_of_h2 h ⟨ρ, hρ⟩
  rw [TrueZeroReflectedCrossOperator, Matrix.smul_apply, Matrix.smul_apply, hT]

theorem rh_of_h2 (h : H2BaseIndependentReflectionFactor) : RiemannHypothesis :=
  rh_of_orientedFidelitySurface (orientedFidelitySurface_of_h2 h)

/-- **GATE 2 — H2 est EXACTEMENT de force RH.**  L'affaiblissement « λ libre au lieu de
λ = 1 » ne coûte rien : le produit croisé le supprime. -/
theorem h2_iff_rh : H2BaseIndependentReflectionFactor ↔ RiemannHypothesis := by
  refine ⟨rh_of_h2, fun h ρ => ?_⟩
  refine ⟨1, one_ne_zero, ?_, ?_⟩ <;>
    rw [reflectConjZero_eq_self_iff.mpr (re_eq_half_of_rh h ρ), one_mul]

/-! ## §5 — H5 : GRAM DEUX BASES / RANG UN

La matrice `2 × 2` des quatre signatures de Perron, lignes `ρ` / `ρ⋆`, colonnes `p 2` / `p 4`. -/

/-- La matrice deux-bases du couple réfléchi. -/
def reflectedTwoBaseGram (ρ : Z) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![centeredPerronResidueSignature ρ ((p 2 : ℕ) : ℝ),
     centeredPerronResidueSignature ρ ((p 4 : ℕ) : ℝ);
     centeredPerronResidueSignature (reflectConjZero ρ) ((p 2 : ℕ) : ℝ),
     centeredPerronResidueSignature (reflectConjZero ρ) ((p 4 : ℕ) : ℝ)]

/-- **H5 — déterminant nul (équivalent : rang ≤ 1).** -/
def H5RankOne : Prop := ∀ ρ : Z, (reflectedTwoBaseGram ρ).det = 0

theorem h5_iff_h1 : H5RankOne ↔ H1Determinant := by
  constructor <;> intro h ρ <;> have := h ρ <;>
    simp only [reflectedTwoBaseGram, Matrix.det_fin_two_of] at this ⊢ <;>
    linear_combination this

/-- **GATE 1 — H5 SOCKET.** -/
theorem orientedFidelitySurface_of_h5 (h : H5RankOne) : OrientedFidelitySurface :=
  orientedFidelitySurface_of_h1 (h5_iff_h1.mp h)

theorem rh_of_h5 (h : H5RankOne) : RiemannHypothesis :=
  rh_of_orientedFidelitySurface (orientedFidelitySurface_of_h5 h)

/-- **GATE 2 — H5 est EXACTEMENT de force RH.** -/
theorem h5_iff_rh : H5RankOne ↔ RiemannHypothesis :=
  h5_iff_h1.trans h1Determinant_iff_rh

/-! ## §3 — H3 : RÉAUDIT HAUTEUR ↔ GRAMMAIRE AVEC LES OBJETS AO/AP/AR

Le maillon INDIVIDUEL manquant au Tour 10U existe désormais : l'entrée de table `tableEntry`
de `RigidCoupledZeroPrimeGrammar` porte l'amplitude propre du membre ET les deux échelles
premières de la colonne.  H3 est la compatibilité prime-side de cette entrée individuelle sur
une colonne de changement `2/4`. -/

/-- **MEMBER_IDENTITY_PRESENT_IN_TABLEENTRY — compilé.**  L'entrée individuelle de la table
couplée AO est `C(ρ) · (P_{k+1}^ρ − P_k^ρ)` : elle contient l'amplitude `reflectedRowCoeff`
(provenance vrai-zéro, invisible pour un point générique) ET DEUX échelles premières. -/
theorem tableEntry_carries_member_amplitude_and_two_scales
    (ρ : Z) (n k : ℕ) :
    zeroPrimeStepContribution ρ n k
      = reflectedRowCoeff ρ * (((p (n + k + 1) : ℕ) : ℝ) : ℂ) ^ (ρ : ℂ)
        - reflectedRowCoeff ρ * (((p (n + k) : ℕ) : ℝ) : ℂ) ^ (ρ : ℂ) := by
  unfold zeroPrimeStepContribution
  rw [nontrivialZeroResidueTerm_eq_coeff_mul_cpow, nontrivialZeroResidueTerm_eq_coeff_mul_cpow]

/-- **MEMBER_IDENTITY_LOST_AT_EXACT_STEP — compilé.**  Le pont total de colonne de AO
(`totalColumnBridge`) évalue la SOMME sur tous les membres à une quantité purement première :
la valeur ne dépend plus d'aucune ligne individuelle.  C'est l'étape exacte de la perte. -/
theorem totalColumnBridge_value_is_member_free (n k : ℕ) :
    (∑' ρ : Z, zeroPrimeStepContribution ρ n k)
      = (smoothedVonMangoldtSum ((p (n + k + 1) : ℕ) : ℝ)
          - smoothedZeroBackground ((p (n + k + 1) : ℕ) : ℝ))
        - (smoothedVonMangoldtSum ((p (n + k) : ℕ) : ℝ)
          - smoothedZeroBackground ((p (n + k) : ℕ) : ℝ)) :=
  tsum_zeroPrimeStepContribution_eq_prime_history_increment n k

/-- **H3 — compatibilité grammaticale du couple réfléchi sur une colonne de changement.** -/
def H3GrammarChangeCompatibility : Prop :=
  ∀ ρ : Z, (ρ : ℂ).re ≠ 1 / 2 →
    ∀ n : ℕ, 2 ≤ n → grammarWeight n 0 ≠ 0 →
      grammarVoiceStep ρ n 0 = grammarVoiceStep (reflectConjZero ρ) n 0

/-- **GATE 1 — H3 SOCKET.**  Le producteur du DÉFAUT, lui, est inconditionnel
(`strong_change_family_defect_proved`, Round26AV) : H3 le contredit donc directement. -/
theorem orientedFidelitySurface_of_h3 (h : H3GrammarChangeCompatibility) :
    OrientedFidelitySurface := by
  intro ρ hρ
  refine (orientedFidelity_at_rho_iff_critical ρ).mpr ?_
  by_contra hoff
  obtain ⟨n, hn2, hw, hne⟩ := strong_change_family_defect_proved (ρ := ⟨ρ, hρ⟩) hoff
  exact hne (h ⟨ρ, hρ⟩ hoff n hn2 hw)

theorem rh_of_h3 (h : H3GrammarChangeCompatibility) : RiemannHypothesis :=
  rh_of_orientedFidelitySurface (orientedFidelitySurface_of_h3 h)

/-- **GATE 2 — H3 est EXACTEMENT de force RH** (elle devient vacue sous RH). -/
theorem h3_iff_rh : H3GrammarChangeCompatibility ↔ RiemannHypothesis := by
  refine ⟨rh_of_h3, fun h ρ hoff => absurd (re_eq_half_of_rh h ρ) hoff⟩

/-! ## §4 — H4 : PHASE DE HAUTEUR + COCYCLE GRAMMATICAL TORDU -/

/-- La réalisation « grammaire + hauteur » : signe grammatical `σ_n`, phase `−γ log p_n`.
Elle est de module `1` par construction — on ne SUPPOSE jamais que le vrai `Q` l'est. -/
def grammarHeightQ (n : ℕ) (ρ : ℂ) : ℂ :=
  (sigma n : ℂ) * Complex.exp (((-(ρ.im * Real.log ((p n : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)

theorem norm_grammarHeightQ (n : ℕ) (ρ : ℂ) : ‖grammarHeightQ n ρ‖ = 1 := by
  rw [grammarHeightQ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sigma, one_mul,
    Complex.norm_exp]
  rw [show (((-(ρ.im * Real.log ((p n : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I).re = 0 from by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]; ring]
  exact Real.exp_zero

/-- **H4 — le vrai `Q` du carrier coïncide avec la réalisation phasique à une base. -/
def H4PhaseRealization : Prop :=
  ∀ ρ : Z, twistedTowerCharacter 2 (ρ : ℂ) = grammarHeightQ 2 (ρ : ℂ)

/-- **GATE 1 — H4 SOCKET.**  L'égalité force `‖Q‖ = 1`, donc `d = 0`. -/
theorem orientedFidelitySurface_of_h4 (h : H4PhaseRealization) : OrientedFidelitySurface := by
  intro ρ hρ
  refine (orientedFidelity_at_rho_iff_critical ρ).mpr ?_
  have hnorm : ‖twistedTowerCharacter 2 ρ‖ = 1 := by
    rw [h ⟨ρ, hρ⟩, norm_grammarHeightQ]
  exact (norm_twistedTowerCharacter_eq_one_iff
    (lt_of_lt_of_le (by norm_num) (two_le_p 2)) ρ).mp hnorm

theorem rh_of_h4 (h : H4PhaseRealization) : RiemannHypothesis :=
  rh_of_orientedFidelitySurface (orientedFidelitySurface_of_h4 h)

/-- **GATE 2 — H4 est EXACTEMENT de force RH.** -/
theorem h4_iff_rh : H4PhaseRealization ↔ RiemannHypothesis := by
  refine ⟨rh_of_h4, fun h ρ => ?_⟩
  have hcrit : (ρ : ℂ).re = 1 / 2 := re_eq_half_of_rh h ρ
  have hsplit : (ρ : ℂ) - 1 / 2 = ((ρ : ℂ).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hcrit]
  rw [twistedTowerCharacter, grammarHeightQ, towerCharacter, hsplit,
    cpow_ofReal_pos_eq_exp (p_pos_real 2)]
  congr 2
  push_cast
  ring

/-! ## §6 — H6 : POSITIVITÉ DE FIBRE DE HAUTEUR / SECOND MOMENT

Sur la fibre de hauteur du couple réfléchi `{ρ, ρ⋆}` — deux membres de MÊME multiplicité
(`reflectConjZero_multiplicity`) et de parties réelles complémentaires — le second moment
`H2` de 10BK admet une forme fermée exacte, un carré parfait.  Aucune compensation. -/

/-- La somme exponentielle de la fibre réfléchie : `m e^{d a} + m e^{−d a}`. -/
def reflectedFiberExpSum (ρ : Z) (a : ℝ) : ℝ :=
  (zetaZeroMultiplicity (ρ : ℂ) : ℝ) * Real.exp (((ρ : ℂ).re - 1 / 2) * a)
    + (zetaZeroMultiplicity (ρ : ℂ) : ℝ) * Real.exp ((1 / 2 - (ρ : ℂ).re) * a)

/-- La masse totale de la fibre réfléchie. -/
def reflectedFiberMass (ρ : Z) : ℝ := 2 * (zetaZeroMultiplicity (ρ : ℂ) : ℝ)

/-- Le second moment `H2_γ` de la fibre réfléchie. -/
def reflectedFiberSecondMoment (ρ : Z) (a : ℝ) : ℝ :=
  reflectedFiberMass ρ * reflectedFiberExpSum ρ (2 * a) - (reflectedFiberExpSum ρ a) ^ 2

/-- **Forme fermée exacte : un CARRÉ PARFAIT.**  Aucune annulation possible. -/
theorem reflectedFiberSecondMoment_eq_square (ρ : Z) (a : ℝ) :
    reflectedFiberSecondMoment ρ a
      = (zetaZeroMultiplicity (ρ : ℂ) : ℝ) ^ 2
        * (Real.exp (((ρ : ℂ).re - 1 / 2) * a) - Real.exp ((1 / 2 - (ρ : ℂ).re) * a)) ^ 2 := by
  have e1 : Real.exp (((ρ : ℂ).re - 1 / 2) * (2 * a))
      = Real.exp (((ρ : ℂ).re - 1 / 2) * a) * Real.exp (((ρ : ℂ).re - 1 / 2) * a) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp ((1 / 2 - (ρ : ℂ).re) * (2 * a))
      = Real.exp ((1 / 2 - (ρ : ℂ).re) * a) * Real.exp ((1 / 2 - (ρ : ℂ).re) * a) := by
    rw [← Real.exp_add]; ring_nf
  unfold reflectedFiberSecondMoment reflectedFiberMass reflectedFiberExpSum
  rw [e1, e2]
  ring

/-- **POSITIVITÉ INCONDITIONNELLE** — `H2 ≥ 0`, sans aucune hypothèse. -/
theorem reflectedFiberSecondMoment_nonneg (ρ : Z) (a : ℝ) :
    0 ≤ reflectedFiberSecondMoment ρ a := by
  rw [reflectedFiberSecondMoment_eq_square]
  positivity

/-- **RÉDUCTEUR EXACT** — à une échelle non triviale, `H2 = 0` équivaut à la ligne critique. -/
theorem reflectedFiberSecondMoment_eq_zero_iff_critical (ρ : Z) {a : ℝ} (ha : a ≠ 0) :
    reflectedFiberSecondMoment ρ a = 0 ↔ (ρ : ℂ).re = 1 / 2 := by
  have hm : (zetaZeroMultiplicity (ρ : ℂ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (zetaZeroMultiplicity_pos ρ.property.1).ne'
  rw [reflectedFiberSecondMoment_eq_square, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h) hm
    · have hz := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      have := Real.exp_injective (sub_eq_zero.mp hz)
      have h2 : ((ρ : ℂ).re - 1 / 2) * a = (1 / 2 - (ρ : ℂ).re) * a := this
      have : ((ρ : ℂ).re - 1 / 2) * (2 * a) = 0 := by linarith
      rcases mul_eq_zero.mp this with h3 | h3
      · linarith
      · exact absurd (by linarith : a = 0) ha
  · intro h
    right
    rw [h]
    norm_num

/-- **H6 — annulation du second moment de la fibre réfléchie à une échelle non triviale.** -/
def H6FiberSecondMomentVanishes : Prop :=
  ∀ ρ : Z, ∃ a : ℝ, a ≠ 0 ∧ reflectedFiberSecondMoment ρ a = 0

/-- **GATE 1 — H6 SOCKET.** -/
theorem orientedFidelitySurface_of_h6 (h : H6FiberSecondMomentVanishes) :
    OrientedFidelitySurface := by
  intro ρ hρ
  obtain ⟨a, ha, hzero⟩ := h ⟨ρ, hρ⟩
  exact (orientedFidelity_at_rho_iff_critical ρ).mpr
    ((reflectedFiberSecondMoment_eq_zero_iff_critical ⟨ρ, hρ⟩ ha).mp hzero)

theorem rh_of_h6 (h : H6FiberSecondMomentVanishes) : RiemannHypothesis :=
  rh_of_orientedFidelitySurface (orientedFidelitySurface_of_h6 h)

/-- **GATE 2 — H6 est EXACTEMENT de force RH.** -/
theorem h6_iff_rh : H6FiberSecondMomentVanishes ↔ RiemannHypothesis := by
  refine ⟨rh_of_h6, fun h ρ => ⟨1, one_ne_zero, ?_⟩⟩
  exact (reflectedFiberSecondMoment_eq_zero_iff_critical ρ one_ne_zero).mpr
    (re_eq_half_of_rh h ρ)

/-! ## §A — AUDIT D'AVEUGLEMENT (correction scientifique préalable)

Les deux résultats NÉGATIFS historiques restent valides et sont recompilés ici sous forme
générique ; les affirmations POSITIVES (« la grammaire porte les hauteurs », « l'identité du
membre survit ») sont désormais des théorèmes, et non des espoirs. -/

/-- **HEIGHT_ONLY_BLIND_TO_REFLECTION = true.**  Toute fonction déterminée UNIQUEMENT par
`zeroHeight` est invariante sous `reflectConjZero` : elle ne peut pas distinguer une paire
hors ligne. -/
theorem height_only_is_blind_to_reflection {α : Type*} (f : ℝ → α) (ρ : Z) :
    f (zeroHeight (reflectConjZero ρ)) = f (zeroHeight ρ) := by
  unfold zeroHeight
  rw [reflectConjZero_im]

/-- **OLD_TRIPLET_GRAMMAR_BLIND = true.**  Toute fonction de la seule LISTE DES HAUTEURS d'une
constellation est invariante quand chaque membre est remplacé par son réfléchi : la vue
positionnelle/gap oublie l'identité individuelle. -/
theorem height_list_is_blind_to_memberwise_reflection {α : Type*} (f : List ℝ → α)
    (l : List Z) :
    f ((l.map reflectConjZero).map zeroHeight) = f (l.map zeroHeight) := by
  congr 1
  rw [List.map_map]
  refine List.map_congr_left (fun ρ _ => ?_)
  simp only [Function.comp_apply]
  exact reflectConjZero_im ρ

/-- **HEIGHTS_PRESENT_IN_COUPLED_GRAMMAR = true.**  Dans l'objet AO, les hauteurs et leurs gaps
sont des champs du MÊME organisme que la grammaire première rigide. -/
theorem coupledGrammar_carries_heights_and_prime_block
    (T : ℝ) (n K : ℕ) (hn : 2 ≤ n) :
    let G := canonicalRigidCoupledZeroPrimeGrammar T n K hn
    G.zeroHeights = G.zeroRows.map zeroHeight
      ∧ G.zeroGaps = List.zipWith (fun a b => b - a) G.zeroHeights G.zeroHeights.tail
      ∧ (∀ i : Fin K, G.primeGap i ≠ 0) := by
  intro G
  exact ⟨G.zeroHeights_from_rows, G.zeroGaps_from_heights, G.primeGap_ne_zero⟩

/-- **ZERO_GAP_AND_PRIME_COLUMN_IN_SAME_BUNDLE = true.**  Le gap de hauteur à l'indice `r` et
la colonne première de rang `c` sont lus dans le même objet, sur la même case pondérée. -/
theorem coupledGrammar_zeroGap_and_primeColumn_same_bundle
    (T : ℝ) (n K : ℕ) (hn : 2 ≤ n) :
    let G := canonicalRigidCoupledZeroPrimeGrammar T n K hn
    (∀ r (hr : r.1 < G.zeroGaps.length),
        G.internalGapWithNext r = some (G.zeroGaps[r.1]'hr))
      ∧ (∀ (r : Fin G.zeroRows.length) (c : Fin K),
          G.weightedEntry r c = grammarVoiceStep (G.zeroRows.get r) n c.1) := by
  intro G
  exact ⟨G.internalGap_matches_zeroGaps, G.weightedEntry_eq_grammarVoiceStep⟩

/-- **GRAMMAR_AND_HEIGHT_SHARE_TWISTED_COCYCLE = true.**  Un SEUL nombre complexe porte la
grammaire (`σ_n = χ₃(p_n)`), la hauteur (phase) et le rayon (module `p_n^{-d}`). -/
theorem twistedCocycle_carries_grammar_height_and_radius {n : ℕ} (hn : 2 ≤ n) (ρ : ℂ) :
    twistedTowerCharacter n ρ = chi3 ((p n : ℕ) : ZMod 3) * towerCharacter ((p n : ℕ) : ℝ) ρ
      ∧ ‖twistedTowerCharacter n ρ‖ = ((p n : ℕ) : ℝ) ^ (-(ρ.re - 1 / 2)) :=
  ⟨twistedTowerCharacter_eq_chi3_mul hn ρ, norm_twistedTowerCharacter n ρ⟩

/-! ## §C — SOUS-TEST TRANSVERSAL : `ReflectedDifferenceEventuallyStrictOnPrimes`

Ce candidat n'est PLUS ouvert : il est prouvé INCONDITIONNELLEMENT au dépôt depuis
Round26AV (`reflectedDifferenceEventuallyStrictOnPrimes_proved`).  On le re-expose, ainsi que
le certificat d'anti-circularité qui interdit d'aller plus loin par cette voie. -/

/-- **EVENTUAL_STRICT_PROVED = true** (acquis du dépôt, Round26AV). -/
theorem eventualStrict_is_already_unconditional :
    ReflectedDifferenceEventuallyStrictOnPrimes :=
  reflectedDifferenceEventuallyStrictOnPrimes_proved

/-- **Et la suite de cette voie est bloquée par un `↔ RH`** : la compatibilité prime-side de
la famille de changement est exactement de force RH (Round26AV). -/
theorem changeFamilyCompatibility_is_target_strength :
    ReflectedChangeFamilyCompatibility ↔ RH :=
  reflectedChangeFamilyCompatibility_iff_RH

/-! ## §7 — MATRICE DE COMPILATION : LE VERDICT DU TOUR

Les six hypothèses sont deux à deux équivalentes, et toutes équivalentes à `RiemannHypothesis`.
La matrice six voies est donc UNE SEULE reformulation lue de six manières. -/

/-- **VERDICT MACHINE DU TOUR 10EC.**  Les six sockets compilent (`→ RH`) et les six
réciproques compilent (`RH →`).  Par la règle d'anti-circularité, aucune des six ne peut
être promue PRODUCTEUR : le faire reviendrait à prouver RH. -/
theorem sixWay_matrix_is_one_reformulation :
    (H1Determinant ↔ RiemannHypothesis)
      ∧ (H2BaseIndependentReflectionFactor ↔ RiemannHypothesis)
      ∧ (H3GrammarChangeCompatibility ↔ RiemannHypothesis)
      ∧ (H4PhaseRealization ↔ RiemannHypothesis)
      ∧ (H5RankOne ↔ RiemannHypothesis)
      ∧ (H6FiberSecondMomentVanishes ↔ RiemannHypothesis)
      ∧ (OrientedFidelitySurface ↔ RiemannHypothesis) :=
  ⟨h1Determinant_iff_rh, h2_iff_rh, h3_iff_rh, h4_iff_rh, h5_iff_rh, h6_iff_rh,
   orientedFidelitySurface_iff_rh⟩

/-- **Et les six construisent bien l'objet TDD 33/33** : le socket est complet, pas seulement
la conclusion `RH`. -/
theorem sixWay_all_build_the_full_tdd_object
    (h : H1Determinant ∨ H2BaseIndependentReflectionFactor ∨ H3GrammarChangeCompatibility
      ∨ H4PhaseRealization ∨ H5RankOne ∨ H6FiberSecondMomentVanishes) :
    GrammarTowerZeroFidelityObject := by
  refine grammarTowerZeroFidelityObject_of_orientedFidelitySurface ?_
  rcases h with h | h | h | h | h | h
  · exact orientedFidelitySurface_of_h1 h
  · exact orientedFidelitySurface_of_h2 h
  · exact orientedFidelitySurface_of_h3 h
  · exact orientedFidelitySurface_of_h4 h
  · exact orientedFidelitySurface_of_h5 h
  · exact orientedFidelitySurface_of_h6 h

end RhGap

#check @RhGap.grammarTowerZeroFidelityObject_of_orientedFidelitySurface
#check @RhGap.rh_of_h1
#check @RhGap.rh_of_h2
#check @RhGap.rh_of_h3
#check @RhGap.rh_of_h4
#check @RhGap.rh_of_h5
#check @RhGap.rh_of_h6
#check @RhGap.sixWay_matrix_is_one_reformulation
#check @RhGap.sixWay_all_build_the_full_tdd_object

#print axioms RhGap.grammarTowerZeroFidelityObject_of_orientedFidelitySurface
#print axioms RhGap.orientedFidelitySurface_iff_rh
#print axioms RhGap.rh_of_h1
#print axioms RhGap.h1Determinant_iff_rh
#print axioms RhGap.rh_of_h2
#print axioms RhGap.h2_iff_rh
#print axioms RhGap.rh_of_h3
#print axioms RhGap.h3_iff_rh
#print axioms RhGap.rh_of_h4
#print axioms RhGap.h4_iff_rh
#print axioms RhGap.rh_of_h5
#print axioms RhGap.h5_iff_rh
#print axioms RhGap.rh_of_h6
#print axioms RhGap.h6_iff_rh
#print axioms RhGap.reflectedFiberSecondMoment_nonneg
#print axioms RhGap.tableEntry_carries_member_amplitude_and_two_scales
#print axioms RhGap.totalColumnBridge_value_is_member_free
#print axioms RhGap.height_only_is_blind_to_reflection
#print axioms RhGap.height_list_is_blind_to_memberwise_reflection
#print axioms RhGap.coupledGrammar_carries_heights_and_prime_block
#print axioms RhGap.coupledGrammar_zeroGap_and_primeColumn_same_bundle
#print axioms RhGap.twistedCocycle_carries_grammar_height_and_radius
#print axioms RhGap.eventualStrict_is_already_unconditional
#print axioms RhGap.changeFamilyCompatibility_is_target_strength
#print axioms RhGap.sixWay_matrix_is_one_reformulation
#print axioms RhGap.sixWay_all_build_the_full_tdd_object
