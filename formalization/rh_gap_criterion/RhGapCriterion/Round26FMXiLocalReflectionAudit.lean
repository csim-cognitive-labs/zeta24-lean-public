/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26FLGenericPrimeCell
import RhGapCriterion.ZetaQuantitativeGoodHeightsP4_4b

/-!
# Tour 10EJ / Round 26-FM — audit local de la réflexion de xi

The genuine functional equation is differentiated and transported to the logarithmic
derivative.  Both identities hold for every complex point: they use the xi functional equation
essentially but do not use zerohood.  The final paired-zero statement does use zerohood, but is
only packaging of already known reflected zerohood; it supplies no regular Laurent coefficient
and no value of the free correlation parameter from Round 26-ET/FK.
-/

open Complex

noncomputable section

namespace RhGap

/-- Differentiated form of the genuine xi functional equation. -/
theorem deriv_riemannXi_one_sub (s : ℂ) :
    deriv Complex.riemannXi (1 - s) = -deriv Complex.riemannXi s := by
  have hcomp : HasDerivAt (fun z : ℂ => Complex.riemannXi (1 - z))
      (-deriv Complex.riemannXi (1 - s)) s :=
    Complex.differentiable_riemannXi.differentiableAt.hasDerivAt.comp_const_sub 1 s
  have hfun : (fun z : ℂ => Complex.riemannXi (1 - z)) = Complex.riemannXi := by
    funext z
    exact Complex.riemannXi_one_sub z
  have hd := congrArg (fun f : ℂ → ℂ => deriv f s) hfun
  rw [hcomp.deriv] at hd
  linear_combination -hd

/-- Logarithmic-derivative reflection.  Since `logDeriv` is totalized, the equality also holds
at zeros, where it should not be misread as a Laurent-value statement. -/
theorem logDeriv_riemannXi_one_sub (s : ℂ) :
    logDeriv Complex.riemannXi (1 - s) = -logDeriv Complex.riemannXi s := by
  rw [logDeriv_apply, logDeriv_apply, deriv_riemannXi_one_sub,
    Complex.riemannXi_one_sub]
  ring

/-- A true nontrivial zeta zero and its repository-defined reflected mate are xi zeros. -/
theorem riemannXi_trueZero_reflected_pair
    (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    Complex.riemannXi (rho : ℂ) = 0
      ∧ Complex.riemannXi (reflectConjZero rho : ℂ) = 0 :=
  ⟨P4_4b.riemannXi_eq_zero_of_isNontrivialZetaZero rho.property,
    P4_4b.riemannXi_eq_zero_of_isNontrivialZetaZero (reflectConjZero rho).property⟩

/-- The differentiated/logarithmic identities remain generic even when displayed at a true
zero; this theorem records the exact types and prevents upgrading them to a finite-part law. -/
theorem riemannXi_trueZero_local_inventory
    (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    Complex.riemannXi (rho : ℂ) = 0
      ∧ Complex.riemannXi (reflectConjZero rho : ℂ) = 0
      ∧ deriv Complex.riemannXi (1 - (rho : ℂ))
          = -deriv Complex.riemannXi (rho : ℂ)
      ∧ logDeriv Complex.riemannXi (1 - (rho : ℂ))
          = -logDeriv Complex.riemannXi (rho : ℂ) :=
  ⟨(riemannXi_trueZero_reflected_pair rho).1,
    (riemannXi_trueZero_reflected_pair rho).2,
    deriv_riemannXi_one_sub rho,
    logDeriv_riemannXi_one_sub rho⟩

#print axioms RhGap.deriv_riemannXi_one_sub
#print axioms RhGap.logDeriv_riemannXi_one_sub
#print axioms RhGap.riemannXi_trueZero_reflected_pair
#print axioms RhGap.riemannXi_trueZero_local_inventory

end RhGap
