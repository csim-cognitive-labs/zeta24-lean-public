/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26FGSixWayTerminalSocketMatrix

/-!
# Round 27-G — two-base reflected Laurent TDD

This file formalizes the exact local terminal constraint isolated by the two-base experiment.
It does NOT assert the missing prime-side equality.  Instead it:

1. defines the reflected Laurent base ratio

       R_M(rho) = D_M(rho*) / D_M(rho),

   where `D_M = carrierBaseLaurentDatum` is the already-constructed true-zero Laurent datum;

2. defines the candidate producer at ONE true zero as the concrete two-base equality

       R_2(rho) = R_4(rho),

   i.e. at the certified prime bases `p 2 = 5` and `p 4 = 11`;

3. proves that this equality forces equality of the two reflected cross transports;

4. proves that the candidate is EXACTLY equivalent, pointwise, to `Re rho = 1/2`;

5. packages the global version and proves it equivalent to `RiemannHypothesis`.

Consequently this module is a TDD/socket module, not a proof of RH.  Any future arithmetic
producer must prove `TwoBaseReflectedLaurentEqualityAt rho` from an independent prime-side law;
it must not assume it, nor replace it by an equivalent unit-radius/fidelity statement.
-/

open Complex

noncomputable section

namespace RhGap

local notation "Z" => {z : ℂ // IsNontrivialZetaZero z}

/-- The reflected Laurent factor at carrier base `M`.

The numerator and denominator are both nonzero for every true nontrivial zero, by the
already-compiled carrier construction. -/
noncomputable def reflectedLaurentBaseRatio (rho : Z) (M : ℕ) : ℂ :=
  carrierBaseLaurentDatum (reflectConjZero rho) M / carrierBaseLaurentDatum rho M

/-- The exact two-base candidate isolated by the TDD campaign.

This is deliberately POINTWISE: no global RH-strength hypothesis is hidden in the type.
The two fixed bases are the certified canonical bases `p 2 = 5` and `p 4 = 11`. -/
def TwoBaseReflectedLaurentEqualityAt (rho : Z) : Prop :=
  reflectedLaurentBaseRatio rho 2 = reflectedLaurentBaseRatio rho 4

/-- The candidate equality is equivalent to equality of the direct and reflected
base-change ratios.  This is just cancellation of the four nonzero Laurent data. -/
theorem twoBaseReflectedLaurentEqualityAt_iff_baseChangeRatioEq (rho : Z) :
    TwoBaseReflectedLaurentEqualityAt rho ↔
      carrierBaseLaurentDatum rho 2 / carrierBaseLaurentDatum rho 4
        = carrierBaseLaurentDatum (reflectConjZero rho) 2 /
            carrierBaseLaurentDatum (reflectConjZero rho) 4 := by
  have h2 := carrierBaseLaurentDatum_ne_zero rho 2
  have h4 := carrierBaseLaurentDatum_ne_zero rho 4
  have hr2 := carrierBaseLaurentDatum_ne_zero (reflectConjZero rho) 2
  have hr4 := carrierBaseLaurentDatum_ne_zero (reflectConjZero rho) 4
  unfold TwoBaseReflectedLaurentEqualityAt reflectedLaurentBaseRatio
  constructor <;> intro h
  · field_simp [h2, h4, hr2, hr4] at h ⊢
    rw [h]
  · field_simp [h2, h4, hr2, hr4] at h ⊢
    rw [h]

/-- The two-base reflected Laurent equality forces the two off-diagonal entries of the
canonical reflected cross TRANSPORT to coincide.

No norm, unitary hypothesis, critical-line premise, or free scalar is introduced: both sides
are rewritten directly as the already-compiled ratios of the same Laurent datum at bases
`2` and `4`. -/
theorem crossTransport_offdiag_eq_of_twoBaseReflectedLaurentEqualityAt
    (rho : Z) (h : TwoBaseReflectedLaurentEqualityAt rho) :
    TrueZeroReflectedCrossTransport (rho : ℂ) 0 1
      = TrueZeroReflectedCrossTransport (rho : ℂ) 1 0 := by
  have hratio := (twoBaseReflectedLaurentEqualityAt_iff_baseChangeRatioEq rho).mp h
  rw [← carrierBaseLaurentDatum_ratio_eq_crossTransport_zero_one,
    ← carrierBaseLaurentDatum_reflected_ratio_eq_crossTransport_one_zero]
  exact hratio

/-- **TDD terminal socket, pointwise.**

If the independent prime side can prove equality of the reflected Laurent factor at the two
certified bases, the true zero is forced onto the critical line. -/
theorem twoBaseReflectedLaurentEqualityAt_forces_critical
    (rho : Z) (h : TwoBaseReflectedLaurentEqualityAt rho) :
    (rho : ℂ).re = 1 / 2 := by
  have hT := crossTransport_offdiag_eq_of_twoBaseReflectedLaurentEqualityAt rho h
  apply (orientedFidelity_at_rho_iff_critical (rho : ℂ)).mp
  rw [TrueZeroReflectedCrossOperator, Matrix.smul_apply, Matrix.smul_apply, hT]

/-- On the critical line the reflected point is the point itself, so the reflected Laurent
factor is independent of the base.  This proves the converse and audits the exact strength of
the candidate. -/
theorem twoBaseReflectedLaurentEqualityAt_of_critical
    (rho : Z) (hcrit : (rho : ℂ).re = 1 / 2) :
    TwoBaseReflectedLaurentEqualityAt rho := by
  unfold TwoBaseReflectedLaurentEqualityAt reflectedLaurentBaseRatio
  rw [reflectConjZero_eq_self_iff.mpr hcrit]
  simp [carrierBaseLaurentDatum_ne_zero]

/-- **Exact pointwise classification.**

The proposed equality is a terminal socket, not yet an independent producer: for a true zero
it is equivalent to membership on the critical line. -/
theorem twoBaseReflectedLaurentEqualityAt_iff_critical (rho : Z) :
    TwoBaseReflectedLaurentEqualityAt rho ↔ (rho : ℂ).re = 1 / 2 :=
  ⟨twoBaseReflectedLaurentEqualityAt_forces_critical rho,
    twoBaseReflectedLaurentEqualityAt_of_critical rho⟩

/-- Global packaging of the candidate equality.  This proposition is intentionally kept
separate from the pointwise TDD target: an independent producer should first be sought at one
arbitrary true zero. -/
def TwoBaseReflectedLaurentEquality : Prop :=
  ∀ rho : Z, TwoBaseReflectedLaurentEqualityAt rho

/-- The global packaging is exactly RH-strength.  This theorem is an anti-circularity audit:
it must NOT be used as the missing arithmetic producer. -/
theorem twoBaseReflectedLaurentEquality_iff_rh :
    TwoBaseReflectedLaurentEquality ↔ RiemannHypothesis := by
  constructor
  · intro h rho hzero htriv hne1
    exact (twoBaseReflectedLaurentEqualityAt_iff_critical
      ⟨rho, ⟨hzero, htriv, hne1⟩⟩).mp (h ⟨rho, ⟨hzero, htriv, hne1⟩⟩)
  · intro h rho
    exact (twoBaseReflectedLaurentEqualityAt_iff_critical rho).mpr
      (h (rho : ℂ) rho.property.1 rho.property.2.1 rho.property.2.2)

end RhGap

#check RhGap.reflectedLaurentBaseRatio
#check RhGap.TwoBaseReflectedLaurentEqualityAt
#check RhGap.twoBaseReflectedLaurentEqualityAt_iff_baseChangeRatioEq
#check RhGap.crossTransport_offdiag_eq_of_twoBaseReflectedLaurentEqualityAt
#check RhGap.twoBaseReflectedLaurentEqualityAt_forces_critical
#check RhGap.twoBaseReflectedLaurentEqualityAt_of_critical
#check RhGap.twoBaseReflectedLaurentEqualityAt_iff_critical
#check RhGap.TwoBaseReflectedLaurentEquality
#check RhGap.twoBaseReflectedLaurentEquality_iff_rh

#print axioms RhGap.twoBaseReflectedLaurentEqualityAt_iff_baseChangeRatioEq
#print axioms RhGap.crossTransport_offdiag_eq_of_twoBaseReflectedLaurentEqualityAt
#print axioms RhGap.twoBaseReflectedLaurentEqualityAt_forces_critical
#print axioms RhGap.twoBaseReflectedLaurentEqualityAt_iff_critical
#print axioms RhGap.twoBaseReflectedLaurentEquality_iff_rh
