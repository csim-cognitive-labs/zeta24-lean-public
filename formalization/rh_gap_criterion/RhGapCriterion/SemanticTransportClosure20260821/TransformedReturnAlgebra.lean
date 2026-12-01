/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import Mathlib

/-!
# Transformed return algebra — semantic rebuild 2026-08-21

Independent algebraic core for the active semantic strategy.

This file deliberately imports only Mathlib.  It does not import any historical RH terminal
socket.  The transformed Harmonic-Tower lift is represented by the two radial entries carried
by the two mirror directions.

The key anti-circularity fact is proved explicitly: reciprocal return is compatible with every
radial defect.  The discriminating property is invariance under grammatical reversal (swap).
-/

noncomputable section

namespace RhGap.SemanticTransportClosure20260821

/-- Two radial entries of a transformed grammatical transport. -/
structure TwoBranchTransport where
  direct : ℝ
  reflected : ℝ
  deriving DecidableEq

/-- Grammatical reversal exchanges the two oriented branches. -/
def reverse (T : TwoBranchTransport) : TwoBranchTransport :=
  ⟨T.reflected, T.direct⟩

@[simp] theorem reverse_direct (T : TwoBranchTransport) : (reverse T).direct = T.reflected := rfl
@[simp] theorem reverse_reflected (T : TwoBranchTransport) : (reverse T).reflected = T.direct := rfl

/-- Reversal is an involution, independently of any radial data. -/
@[simp] theorem reverse_reverse (T : TwoBranchTransport) : reverse (reverse T) = T := by
  cases T
  rfl

/-- Radial lift on a positive scale ratio `R`: direct and reflected branches carry reciprocal
exponents `-d` and `d`. -/
noncomputable def radialTransport (R d : ℝ) : TwoBranchTransport :=
  ⟨R ^ (-d), R ^ d⟩

@[simp] theorem radialTransport_direct (R d : ℝ) :
    (radialTransport R d).direct = R ^ (-d) := rfl

@[simp] theorem radialTransport_reflected (R d : ℝ) :
    (radialTransport R d).reflected = R ^ d := rfl

/-- Reflection `d -> -d` is exactly grammatical branch reversal on the radial lift. -/
theorem reverse_radialTransport (R d : ℝ) :
    reverse (radialTransport R d) = radialTransport R (-d) := by
  simp [reverse, radialTransport]

/-- The product readout of a two-branch return. -/
def returnProduct (T : TwoBranchTransport) : ℝ := T.direct * T.reflected

/-- Reciprocal return closes for every `d`; this is the formal counter-control showing that
return/involution alone cannot prove criticality. -/
theorem radial_returnProduct_eq_one {R d : ℝ} (hR : 0 < R) :
    returnProduct (radialTransport R d) = 1 := by
  unfold returnProduct radialTransport
  rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]

/-- Naturality under grammatical reversal: the transformed radial transport is invariant under
swapping the two grammatical directions. -/
def NaturalUnderReversal (T : TwoBranchTransport) : Prop := reverse T = T

/-- Naturality is exactly equality of the two radial branch entries. -/
theorem naturalUnderReversal_iff_entries_eq (T : TwoBranchTransport) :
    NaturalUnderReversal T ↔ T.direct = T.reflected := by
  constructor
  · intro h
    change reverse T = T at h
    have h' := congrArg TwoBranchTransport.direct h
    simpa using h'.symm
  · intro h
    cases T with
    | mk direct reflected =>
      dsimp at h ⊢
      cases h
      rfl

/-- Real powers of a fixed base `R>1` are injective in the exponent. -/
theorem rpow_inj_of_one_lt {R x y : ℝ} (hR : 1 < R) (h : R ^ x = R ^ y) : x = y := by
  exact le_antisymm
    ((Real.rpow_le_rpow_left_iff hR).mp h.le)
    ((Real.rpow_le_rpow_left_iff hR).mp h.ge)

/-- The two mirror radial entries coincide exactly when the radial defect vanishes. -/
theorem radial_entries_eq_iff_defect_zero {R d : ℝ} (hR : 1 < R) :
    (radialTransport R d).direct = (radialTransport R d).reflected ↔ d = 0 := by
  constructor
  · intro h
    have hexp : -d = d := rpow_inj_of_one_lt hR (by simpa [radialTransport] using h)
    linarith
  · intro hd
    subst hd
    simp [radialTransport]

/-- **DISCRIMINATING THEOREM.**  For a genuine scale ratio `R>1`, naturality of the transformed
radial lift under grammatical reversal is equivalent to zero radial defect. -/
theorem radial_naturality_iff_defect_zero {R d : ℝ} (hR : 1 < R) :
    NaturalUnderReversal (radialTransport R d) ↔ d = 0 := by
  rw [naturalUnderReversal_iff_entries_eq, radial_entries_eq_iff_defect_zero hR]

/-- Return is strictly weaker than naturality: there is an explicit nonzero defect with exact
reciprocal return but failed reversal naturality. -/
theorem return_does_not_force_naturality {R : ℝ} (hR : 1 < R) :
    ∃ d : ℝ, d ≠ 0 ∧
      returnProduct (radialTransport R d) = 1 ∧
      ¬ NaturalUnderReversal (radialTransport R d) := by
  refine ⟨1, one_ne_zero, ?_, ?_⟩
  · exact radial_returnProduct_eq_one (lt_trans zero_lt_one hR)
  · intro hnat
    have hd := (radial_naturality_iff_defect_zero hR).mp hnat
    norm_num at hd

/-- Harmonic stage `m`: the same defect is multiplied by the stage index. -/
noncomputable def stageRadialTransport (R : ℝ) (m : ℕ) (d : ℝ) : TwoBranchTransport :=
  radialTransport R ((m : ℝ) * d)

/-- Every stage still has exact reciprocal return. -/
theorem stage_returnProduct_eq_one {R : ℝ} (hR : 0 < R) (m : ℕ) (d : ℝ) :
    returnProduct (stageRadialTransport R m d) = 1 := by
  exact radial_returnProduct_eq_one hR

/-- At every positive harmonic stage, reversal naturality is still exactly criticality. -/
theorem stage_naturality_iff_defect_zero {R : ℝ} (hR : 1 < R)
    {m : ℕ} (hm : 0 < m) (d : ℝ) :
    NaturalUnderReversal (stageRadialTransport R m d) ↔ d = 0 := by
  rw [stageRadialTransport, radial_naturality_iff_defect_zero hR]
  constructor
  · intro hmd
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact (mul_eq_zero.mp hmd).resolve_left (ne_of_gt hmR)
  · intro hd
    subst hd
    simp

#print axioms RhGap.SemanticTransportClosure20260821.reverse_reverse
#print axioms RhGap.SemanticTransportClosure20260821.radial_returnProduct_eq_one
#print axioms RhGap.SemanticTransportClosure20260821.radial_naturality_iff_defect_zero
#print axioms RhGap.SemanticTransportClosure20260821.return_does_not_force_naturality
#print axioms RhGap.SemanticTransportClosure20260821.stage_naturality_iff_defect_zero

end RhGap.SemanticTransportClosure20260821
