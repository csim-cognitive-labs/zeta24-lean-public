/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260828.ZeroRegimeTransitionSemantics
import RhGapCriterion.TrueZeroTangentContactGeometry

/-!
# Height / contact / beta determinacy — direct composition layer

This module contains only exact relations already present in the project.

There is no `HeightPrimeContactDeterminacyLaw`, no artificial `primeIndexOfHeight`, no
`contactIndexOfHeightPrime`, and no `leftPlacementOfHeightPrime` constructor.

For one genuine nontrivial zeta zero `rho`:

* the height fixes the logarithmic width of any true positive-stage contact cell;
* the same height together with the actual left contact fixes beta exactly;
* two genuine members with the same height and the same actual left contact have the same beta;
* for the functional mirror, equality of the contact selected by the SAME arithmetic event
  therefore gives beta' = beta, while zeta symmetry gives beta' = 1-beta;
* hence beta = 1/2.

The separate same-event composition module is responsible only for keeping the already existing
pivot / von-Mangoldt / contact provenance on the same event.  It must not invent a new scientific
selector or a hidden beta field.
-/

open Complex Real
open scoped ComplexConjugate

noncomputable section

namespace RhGap.ScientificRebuild20260828

/-- Height fixes the logarithmic width of the true contact cell. -/
theorem trueZero_contactWidth_from_height
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) (m : ℕ) :
    RhGap.e44Delta
        (RhGap.trueZeroTangentContact rho k)
        (RhGap.trueZeroTangentStageRight rho k m)
      = (m : ℝ) * Real.pi / (rho : ℂ).im := by
  unfold RhGap.trueZeroTangentContact RhGap.trueZeroTangentStageRight
  exact RhGap.e44Delta_tangentStage
    (RhGap.nontrivial_zeta_zero_im_ne_zero rho.property) k m

/-- Once height and the actual left contact are known, beta is fixed exactly. -/
theorem trueZero_beta_from_height_and_leftContact
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) :
    (rho : ℂ).re =
      (rho : ℂ).im /
        Real.tan
          ((rho : ℂ).im * Real.log (RhGap.trueZeroTangentContact rho k)) := by
  unfold RhGap.trueZeroTangentContact
  have hstrip := RhGap.isNontrivialZetaZero_re_mem_Ioo rho.property
  exact RhGap.beta_eq_gamma_div_tan_tangentContact
    (ne_of_gt hstrip.1)
    (RhGap.nontrivial_zeta_zero_im_ne_zero rho.property) k

/-- The height-width and height-placement-beta equations are one joint relation on one member. -/
theorem trueZero_height_beta_contact_coupling
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) (m : ℕ) :
    RhGap.e44Delta
        (RhGap.trueZeroTangentContact rho k)
        (RhGap.trueZeroTangentStageRight rho k m)
      = (m : ℝ) * Real.pi / (rho : ℂ).im
      ∧
    (rho : ℂ).re =
      (rho : ℂ).im /
        Real.tan
          ((rho : ℂ).im * Real.log (RhGap.trueZeroTangentContact rho k)) :=
  ⟨trueZero_contactWidth_from_height rho k m,
    trueZero_beta_from_height_and_leftContact rho k⟩

/-- Same height plus the same actual left-contact scale forces the same beta. -/
theorem beta_eq_of_same_height_and_same_leftContact
    (rho sigma : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (krho ksigma : ℤ)
    (hheight : (rho : ℂ).im = (sigma : ℂ).im)
    (hleft : RhGap.trueZeroTangentContact rho krho
      = RhGap.trueZeroTangentContact sigma ksigma) :
    (rho : ℂ).re = (sigma : ℂ).re := by
  calc
    (rho : ℂ).re
        = (rho : ℂ).im /
            Real.tan
              ((rho : ℂ).im * Real.log (RhGap.trueZeroTangentContact rho krho)) :=
          trueZero_beta_from_height_and_leftContact rho krho
    _ = (sigma : ℂ).im /
            Real.tan
              ((sigma : ℂ).im * Real.log (RhGap.trueZeroTangentContact sigma ksigma)) := by
          rw [hheight, hleft]
    _ = (sigma : ℂ).re :=
          (trueZero_beta_from_height_and_leftContact sigma ksigma).symm

/-- Final uniqueness algebra, with no OFF argument and no terminal property.

If the contact carried by the same arithmetic event is literally the same for a member and its
functional same-height mirror (branch names may differ), tangent recovery gives equal beta while
functional reflection gives complementary beta.  Therefore beta is one half. -/
theorem beta_eq_half_of_reflection_sameEvent_leftContact
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (krho kmirror : ℤ)
    (hleft :
      RhGap.trueZeroTangentContact (RhGap.reflectConjZero rho) kmirror
        = RhGap.trueZeroTangentContact rho krho) :
    (rho : ℂ).re = 1 / 2 := by
  let sigma : {z : ℂ // RhGap.IsNontrivialZetaZero z} := RhGap.reflectConjZero rho
  have hheight : (sigma : ℂ).im = (rho : ℂ).im := by
    simpa [sigma] using RhGap.reflectConjZero_im rho
  have hre : (sigma : ℂ).re = (rho : ℂ).re := by
    exact beta_eq_of_same_height_and_same_leftContact
      sigma rho kmirror krho hheight hleft
  have hreflect : (sigma : ℂ).re = 1 - (rho : ℂ).re := by
    simpa [sigma] using RhGap.reflectConjZero_re rho
  linarith

end RhGap.ScientificRebuild20260828

#print axioms RhGap.ScientificRebuild20260828.trueZero_contactWidth_from_height
#print axioms RhGap.ScientificRebuild20260828.trueZero_beta_from_height_and_leftContact
#print axioms RhGap.ScientificRebuild20260828.trueZero_height_beta_contact_coupling
#print axioms RhGap.ScientificRebuild20260828.beta_eq_of_same_height_and_same_leftContact
#print axioms RhGap.ScientificRebuild20260828.beta_eq_half_of_reflection_sameEvent_leftContact
