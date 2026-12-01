/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26ENGrammarTowerZeroFidelityObject
import RhGapCriterion.Round26FIPivotReflectionCovarianceAudit

/-!
# Round 26-FS — réparation TDD et audit d'admissibilité du partenariat fibré

Le champ TDD `primeChannelSurface` porte désormais, sans changer le décompte de 33 champs,
la provenance `CanonicalFiberedPartnershipProvenance`. Ce module certifie deux points :

* cette provenance est inconditionnelle et n'ajoute aucune force terminale ;
* la première cohérence orientée formulable avec les projections actuelles du partenariat est
  exactement équivalente à la fidélité orientée, donc n'est pas une loi nonterminale
  admissible.
-/

open Complex Matrix

noncomputable section

namespace RhGap

/-- L'objet TDD amputé expose désormais explicitement la provenance du même partenariat
fibré individuel, via son champ 24 raffiné. -/
theorem GrammarTowerZeroFidelityObjectMinusFidelity.fiberedPartnershipProvenance
    (O : GrammarTowerZeroFidelityObjectMinusFidelity) :
    CanonicalFiberedPartnershipProvenance :=
  O.primeChannelSurface.2

/-- Même projection depuis l'objet TDD complet. -/
theorem GrammarTowerZeroFidelityObject.fiberedPartnershipProvenance
    (O : GrammarTowerZeroFidelityObject) :
    CanonicalFiberedPartnershipProvenance :=
  O.primeChannelSurface.2

/-- La provenance fibrée est inconditionnelle : l'utiliser comme unique prémisse de RH est
donc exactement aussi fort que RH elle-même. Elle n'est pas un nouveau verrou. -/
theorem canonicalFiberedPartnershipProvenance_no_terminal_strength :
    (CanonicalFiberedPartnershipProvenance → RiemannHypothesis) ↔ RiemannHypothesis := by
  constructor
  · intro h
    exact h canonicalFiberedPartnershipProvenance_holds
  · intro h _
    exact h

/-- La cohérence orientée intrinsèque que les projections actuelles permettraient de demander.
Ce type est AUDITÉ ci-dessous, pas supposé ni habité. -/
def FiberedPartnershipOrientedCoherence {T : ℝ} {n k : ℕ}
    (P : FiberedCanonicalZeroPrimePartnership T n k) : Prop :=
  P.directCarrier.toBlockHolonomy 2 4 = P.reflectedCarrier.toBlockHolonomy 2 4

/-- Le retrait de la phase commune de hauteur conserve et reflète l'égalité des deux entrées. -/
theorem crossTransport_offdiag_eq_iff_operator_offdiag_eq (ρ : ℂ) :
    TrueZeroReflectedCrossTransport ρ 0 1 = TrueZeroReflectedCrossTransport ρ 1 0
      ↔ TrueZeroReflectedCrossOperator ρ 0 1 = TrueZeroReflectedCrossOperator ρ 1 0 := by
  rw [TrueZeroReflectedCrossOperator]
  simp only [Matrix.smul_apply, smul_eq_mul]
  constructor
  · exact congrArg (fun z => (crossHeightPhase ρ.im)⁻¹ * z)
  · intro h
    exact mul_left_cancel₀ (inv_ne_zero (crossHeightPhase_ne_zero ρ.im)) h

/-- Au niveau d'un partenariat quelconque, la cohérence formulable avec les deux holonomies
est déjà exactement la propriété terminale ponctuelle de son vrai zéro. -/
theorem fiberedPartnershipOrientedCoherence_iff_orientedFidelity
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    FiberedPartnershipOrientedCoherence P
      ↔ TrueZeroReflectedCrossOperator (P.zero : ℂ) 0 1
          = TrueZeroReflectedCrossOperator (P.zero : ℂ) 1 0 := by
  rw [FiberedPartnershipOrientedCoherence, P.direct_holonomy_eq_crossTransport,
    P.reflected_holonomy_eq_crossTransport]
  exact crossTransport_offdiag_eq_iff_operator_offdiag_eq (P.zero : ℂ)

/-- Donc la cohérence orientée brute du partenariat est terminale au point considéré. -/
theorem fiberedPartnershipOrientedCoherence_iff_critical
    {T : ℝ} {n k : ℕ} (P : FiberedCanonicalZeroPrimePartnership T n k) :
    FiberedPartnershipOrientedCoherence P ↔ (P.zero : ℂ).re = 1 / 2 :=
  (fiberedPartnershipOrientedCoherence_iff_orientedFidelity P).trans
    (orientedFidelity_at_rho_iff_critical (P.zero : ℂ))

/-- Forme globale du premier type manquant après réparation du porteur. -/
def CanonicalFiberedPartnershipOrientedCoherence : Prop :=
  ∀ ρ : {z : ℂ // IsNontrivialZetaZero z},
    FiberedPartnershipOrientedCoherence (canonicalFiberedPartnershipAtZero ρ)

/-- **Audit anti-circularité décisif.** Le premier type orienté formulable sur le partenariat
fibré canonique est exactement équivalent à RH. Il doit donc être rejeté comme loi
nonterminale d'admissibilité. -/
theorem canonicalFiberedPartnershipOrientedCoherence_iff_rh :
    CanonicalFiberedPartnershipOrientedCoherence ↔ RiemannHypothesis := by
  constructor
  · intro h ρ hzero htriv hne1
    exact (fiberedPartnershipOrientedCoherence_iff_critical
      (canonicalFiberedPartnershipAtZero ⟨ρ, hzero, htriv, hne1⟩)).mp
        (h ⟨ρ, hzero, htriv, hne1⟩)
  · intro hrh ρ
    exact (fiberedPartnershipOrientedCoherence_iff_critical
      (canonicalFiberedPartnershipAtZero ρ)).mpr
        (hrh (ρ : ℂ) ρ.property.1 ρ.property.2.1 ρ.property.2.2)

/-- La réparation d'identité ne modifie pas la sonde : les 32 surfaces, désormais soudées au
partenariat fibré via le champ 24, restent habitées inconditionnellement. -/
theorem repaired_minusFidelity_is_inhabited :
    GrammarTowerZeroFidelityObjectMinusFidelity :=
  grammarTowerZeroFidelityObjectMinusFidelity_holds

end RhGap

#check RhGap.GrammarTowerZeroFidelityObjectMinusFidelity.fiberedPartnershipProvenance
#check RhGap.canonicalFiberedPartnershipProvenance_no_terminal_strength
#check RhGap.FiberedPartnershipOrientedCoherence
#check RhGap.fiberedPartnershipOrientedCoherence_iff_orientedFidelity
#check RhGap.canonicalFiberedPartnershipOrientedCoherence_iff_rh
#check RhGap.repaired_minusFidelity_is_inhabited

#print axioms RhGap.canonicalFiberedPartnershipProvenance_holds
#print axioms RhGap.canonicalFiberedPartnershipProvenance_no_terminal_strength
#print axioms RhGap.fiberedPartnershipOrientedCoherence_iff_orientedFidelity
#print axioms RhGap.canonicalFiberedPartnershipOrientedCoherence_iff_rh
#print axioms RhGap.repaired_minusFidelity_is_inhabited
