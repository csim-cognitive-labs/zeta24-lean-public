/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZetaConjugationOrbit
import RhGapCriterion.Round26B4ConstellationReflectionInvolution
import RhGapCriterion.Round26AXPsiConjugationRigidity

/-!
# True zero quartet — quartet-first semantic wrapper

A nontrivial zeta zero off the critical line must not be represented terminally by only the
same-height reflected pair.  The canonical object is the full four-member orbit under
conjugation and functional reflection:

  rho, conj rho, 1-rho, 1-conj rho.

The two same-height reflected members form only one half of this quartet.  The conjugate two
members live at the opposite height and remain part of the same zero identity.

This module introduces no new analytic assumption and no RH-strength premise.  It only packages
facts already proved in `ZetaConjugationOrbit` and
`Round26B4ConstellationReflectionInvolution` so later semantic objects cannot silently discard
half of an off-line orbit.
-/

open Complex
open scoped ComplexConjugate

noncomputable section

namespace RhGap

/-- A true off-critical zero together with the fact making its complete symmetry orbit a genuine
quartet rather than an on-line fixed point. -/
structure TrueZeroQuartet where
  seed : {z : ℂ // IsNontrivialZetaZero z}
  offLine : (seed : ℂ).re ≠ 1 / 2

namespace TrueZeroQuartet

/-- The member at the opposite height and the same radial coordinate. -/
noncomputable def conjugateMember (Q : TrueZeroQuartet) :
    {z : ℂ // IsNontrivialZetaZero z} :=
  ⟨conj (Q.seed : ℂ), (isNontrivialZetaZero_conj_iff (Q.seed : ℂ)).mpr Q.seed.property⟩

/-- The member at the same height and complementary radial coordinate. -/
noncomputable def sameHeightMirror (Q : TrueZeroQuartet) :
    {z : ℂ // IsNontrivialZetaZero z} :=
  reflectConjZero Q.seed

/-- The fourth member: opposite height and complementary radial coordinate. -/
noncomputable def oppositeHeightMirror (Q : TrueZeroQuartet) :
    {z : ℂ // IsNontrivialZetaZero z} :=
  reflectConjZero Q.conjugateMember

/-- The full four-point complex orbit, reusing the already proved canonical orbit. -/
noncomputable def members (Q : TrueZeroQuartet) : Finset ℂ :=
  zetaConjugationReflectionOrbit (Q.seed : ℂ)

@[simp] theorem conjugateMember_coe (Q : TrueZeroQuartet) :
    (Q.conjugateMember : ℂ) = conj (Q.seed : ℂ) := rfl

@[simp] theorem sameHeightMirror_coe (Q : TrueZeroQuartet) :
    (Q.sameHeightMirror : ℂ) = 1 - conj (Q.seed : ℂ) := by
  exact reflectConjZero_coe Q.seed

@[simp] theorem oppositeHeightMirror_coe (Q : TrueZeroQuartet) :
    (Q.oppositeHeightMirror : ℂ) = 1 - (Q.seed : ℂ) := by
  rw [oppositeHeightMirror, reflectConjZero_coe, conjugateMember_coe]
  simp

/-- The upper half-quartet occupies one height. -/
theorem sameHeightMirror_im (Q : TrueZeroQuartet) :
    (Q.sameHeightMirror : ℂ).im = (Q.seed : ℂ).im :=
  reflectConjZero_im Q.seed

/-- The conjugate half-quartet occupies the opposite height. -/
theorem conjugateMember_im (Q : TrueZeroQuartet) :
    (Q.conjugateMember : ℂ).im = -(Q.seed : ℂ).im := by
  simp [conjugateMember]

/-- The fourth member shares the opposite height with the conjugate seed. -/
theorem oppositeHeightMirror_im (Q : TrueZeroQuartet) :
    (Q.oppositeHeightMirror : ℂ).im = -(Q.seed : ℂ).im := by
  rw [oppositeHeightMirror_coe]
  simp

/-- The two radial coordinates of the quartet are complementary. -/
theorem sameHeightMirror_re (Q : TrueZeroQuartet) :
    (Q.sameHeightMirror : ℂ).re = 1 - (Q.seed : ℂ).re :=
  reflectConjZero_re Q.seed

/-- Conjugation preserves the radial coordinate. -/
theorem conjugateMember_re (Q : TrueZeroQuartet) :
    (Q.conjugateMember : ℂ).re = (Q.seed : ℂ).re := by
  simp [conjugateMember]

/-- The fourth member has the complementary radial coordinate. -/
theorem oppositeHeightMirror_re (Q : TrueZeroQuartet) :
    (Q.oppositeHeightMirror : ℂ).re = 1 - (Q.seed : ℂ).re := by
  rw [oppositeHeightMirror_coe]
  simp

/-- Every nontrivial member has nonzero height, so the two quartet height fibers are distinct. -/
theorem seed_im_ne_zero (Q : TrueZeroQuartet) : (Q.seed : ℂ).im ≠ 0 :=
  nontrivial_zeta_zero_im_ne_zero Q.seed.property

/-- The two members in the seed's height fiber are distinct exactly because the seed is off-line. -/
theorem seed_ne_sameHeightMirror (Q : TrueZeroQuartet) :
    Q.seed ≠ Q.sameHeightMirror := by
  intro h
  apply Q.offLine
  exact reflectConjZero_eq_self_iff.mp h.symm

/-- The two height fibers are genuinely different. -/
theorem seed_ne_conjugateMember (Q : TrueZeroQuartet) :
    Q.seed ≠ Q.conjugateMember := by
  intro h
  apply Q.seed_im_ne_zero
  have him := congrArg (fun z : {z : ℂ // IsNontrivialZetaZero z} => (z : ℂ).im) h
  simp [conjugateMember] at him
  linarith

/-- The seed cannot equal the complementary member at the opposite height. -/
theorem seed_ne_oppositeHeightMirror (Q : TrueZeroQuartet) :
    Q.seed ≠ Q.oppositeHeightMirror := by
  intro h
  apply Q.seed_im_ne_zero
  have him := congrArg (fun z : {z : ℂ // IsNontrivialZetaZero z} => (z : ℂ).im) h
  rw [oppositeHeightMirror_im] at him
  linarith

/-- The conjugate seed and its same-height reflected mate are distinct off-line. -/
theorem conjugateMember_ne_oppositeHeightMirror (Q : TrueZeroQuartet) :
    Q.conjugateMember ≠ Q.oppositeHeightMirror := by
  have hoff : (Q.conjugateMember : ℂ).re ≠ 1 / 2 := by
    rw [Q.conjugateMember_re]
    exact Q.offLine
  exact fun h => hoff (reflectConjZero_eq_self_iff.mp h.symm)

/-- Cross-height members cannot coincide. -/
theorem sameHeightMirror_ne_oppositeHeightMirror (Q : TrueZeroQuartet) :
    Q.sameHeightMirror ≠ Q.oppositeHeightMirror := by
  intro h
  apply Q.seed_im_ne_zero
  have him := congrArg (fun z : {z : ℂ // IsNontrivialZetaZero z} => (z : ℂ).im) h
  rw [sameHeightMirror_im, oppositeHeightMirror_im] at him
  linarith

/-- The remaining cross member inequality uses the off-line radial separation. -/
theorem conjugateMember_ne_sameHeightMirror (Q : TrueZeroQuartet) :
    Q.conjugateMember ≠ Q.sameHeightMirror := by
  intro h
  apply Q.offLine
  have hre := congrArg (fun z : {z : ℂ // IsNontrivialZetaZero z} => (z : ℂ).re) h
  rw [conjugateMember_re, sameHeightMirror_re] at hre
  linarith

/-- The four named quartet members are pairwise distinct. -/
theorem four_members_pairwise_distinct (Q : TrueZeroQuartet) :
    Q.seed ≠ Q.conjugateMember
      ∧ Q.seed ≠ Q.sameHeightMirror
      ∧ Q.seed ≠ Q.oppositeHeightMirror
      ∧ Q.conjugateMember ≠ Q.sameHeightMirror
      ∧ Q.conjugateMember ≠ Q.oppositeHeightMirror
      ∧ Q.sameHeightMirror ≠ Q.oppositeHeightMirror := by
  exact ⟨Q.seed_ne_conjugateMember,
    Q.seed_ne_sameHeightMirror,
    Q.seed_ne_oppositeHeightMirror,
    Q.conjugateMember_ne_sameHeightMirror,
    Q.conjugateMember_ne_oppositeHeightMirror,
    Q.sameHeightMirror_ne_oppositeHeightMirror⟩

/-- The canonical finite orbit really has cardinal four off the critical line. -/
theorem members_card_eq_four (Q : TrueZeroQuartet) : Q.members.card = 4 := by
  classical
  have h01 : (Q.seed : ℂ) ≠ (Q.conjugateMember : ℂ) := by
    intro h
    exact Q.seed_ne_conjugateMember (Subtype.ext h)
  have h02 : (Q.seed : ℂ) ≠ (Q.sameHeightMirror : ℂ) := by
    intro h
    exact Q.seed_ne_sameHeightMirror (Subtype.ext h)
  have h03 : (Q.seed : ℂ) ≠ (Q.oppositeHeightMirror : ℂ) := by
    intro h
    exact Q.seed_ne_oppositeHeightMirror (Subtype.ext h)
  have h12 : (Q.conjugateMember : ℂ) ≠ (Q.sameHeightMirror : ℂ) := by
    intro h
    exact Q.conjugateMember_ne_sameHeightMirror (Subtype.ext h)
  have h13 : (Q.conjugateMember : ℂ) ≠ (Q.oppositeHeightMirror : ℂ) := by
    intro h
    exact Q.conjugateMember_ne_oppositeHeightMirror (Subtype.ext h)
  have h23 : (Q.sameHeightMirror : ℂ) ≠ (Q.oppositeHeightMirror : ℂ) := by
    intro h
    exact Q.sameHeightMirror_ne_oppositeHeightMirror (Subtype.ext h)
  unfold members zetaConjugationReflectionOrbit
  rw [← Q.conjugateMember_coe]
  unfold zetaReflect
  rw [← Q.oppositeHeightMirror_coe]
  have hsame : 1 - (Q.conjugateMember : ℂ) = (Q.sameHeightMirror : ℂ) := by
    rw [Q.conjugateMember_coe, Q.sameHeightMirror_coe]
  rw [hsame]
  have hseed : (Q.seed : ℂ) ∉
      ({(Q.conjugateMember : ℂ), (Q.oppositeHeightMirror : ℂ),
        (Q.sameHeightMirror : ℂ)} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h01, h03, h02⟩
  have hconjugate : (Q.conjugateMember : ℂ) ∉
      ({(Q.oppositeHeightMirror : ℂ), (Q.sameHeightMirror : ℂ)} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h13, h12⟩
  have hopposite : (Q.oppositeHeightMirror : ℂ) ∉
      ({(Q.sameHeightMirror : ℂ)} : Finset ℂ) := by
    simpa only [Finset.mem_singleton] using h23.symm
  rw [Finset.card_insert_of_notMem hseed,
    Finset.card_insert_of_notMem hconjugate,
    Finset.card_insert_of_notMem hopposite]
  simp

/-- Conjugation preserves the analytic multiplicity. -/
theorem conjugate_multiplicity (Q : TrueZeroQuartet) :
    zetaZeroMultiplicity (Q.conjugateMember : ℂ)
      = zetaZeroMultiplicity (Q.seed : ℂ) := by
  rw [conjugateMember_coe]
  exact zetaZeroMultiplicity_conj Q.seed.property.1

/-- Same-height reflection-conjugation preserves multiplicity. -/
theorem sameHeightMirror_multiplicity (Q : TrueZeroQuartet) :
    zetaZeroMultiplicity (Q.sameHeightMirror : ℂ)
      = zetaZeroMultiplicity (Q.seed : ℂ) :=
  reflectConjZero_multiplicity Q.seed

/-- The fourth member has the same multiplicity as the seed. -/
theorem oppositeHeightMirror_multiplicity (Q : TrueZeroQuartet) :
    zetaZeroMultiplicity (Q.oppositeHeightMirror : ℂ)
      = zetaZeroMultiplicity (Q.seed : ℂ) := by
  calc
    zetaZeroMultiplicity (Q.oppositeHeightMirror : ℂ)
        = zetaZeroMultiplicity (Q.conjugateMember : ℂ) :=
          reflectConjZero_multiplicity Q.conjugateMember
    _ = zetaZeroMultiplicity (Q.seed : ℂ) := Q.conjugate_multiplicity

/-- Complete multiplicity package for the quartet. -/
theorem all_four_multiplicities_equal (Q : TrueZeroQuartet) :
    zetaZeroMultiplicity (Q.conjugateMember : ℂ) = zetaZeroMultiplicity (Q.seed : ℂ)
      ∧ zetaZeroMultiplicity (Q.sameHeightMirror : ℂ) = zetaZeroMultiplicity (Q.seed : ℂ)
      ∧ zetaZeroMultiplicity (Q.oppositeHeightMirror : ℂ) = zetaZeroMultiplicity (Q.seed : ℂ) := by
  exact ⟨Q.conjugate_multiplicity, Q.sameHeightMirror_multiplicity,
    Q.oppositeHeightMirror_multiplicity⟩

/-- The positive/same-height pair is not conjugation-closed off-line: its missing conjugate is a
named member of the same quartet, not arbitrary REST. -/
theorem sameHeight_half_not_conjugation_closed (Q : TrueZeroQuartet) :
    (Q.conjugateMember : ℂ) ≠ (Q.seed : ℂ)
      ∧ (Q.conjugateMember : ℂ) ≠ (Q.sameHeightMirror : ℂ) := by
  exact ⟨Subtype.coe_ne_coe.mpr Q.seed_ne_conjugateMember.symm,
    Subtype.coe_ne_coe.mpr Q.conjugateMember_ne_sameHeightMirror⟩

end TrueZeroQuartet

end RhGap

#print axioms RhGap.TrueZeroQuartet.seed_ne_sameHeightMirror
#print axioms RhGap.TrueZeroQuartet.four_members_pairwise_distinct
#print axioms RhGap.TrueZeroQuartet.members_card_eq_four
#print axioms RhGap.TrueZeroQuartet.all_four_multiplicities_equal
#print axioms RhGap.TrueZeroQuartet.sameHeight_half_not_conjugation_closed
