/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib

/-!
# Minimal authenticated transport lemmas

These are deliberately source-free algebraic interfaces.  They prove what a
homogeneous transport law would imply, and isolate the source term that must
be obtained from the prime data.  No zero, RH premise, or spectral conclusion
is introduced here.
-/
namespace RHV6Fresh.AuthenticTransport

theorem homogeneous_transport_preserves_zero
    {ι : Type*} (J : ι → ℝ) (A : ι → ℝ) (e l : ι)
    (h : J l = A e * J e) (hzero : J e = 0) :
    J l = 0 := by
  rw [h, hzero, mul_zero]

theorem affine_transport_source_is_visible
    {ι : Type*} (J A b : ι → ℝ) (e l : ι)
    (h : J l = A e * J e + b e) (hzero : J e = 0) :
    J l = b e := by
  rw [h, hzero, mul_zero, zero_add]

theorem mirror_fixed_point_requires_reflected_admissibility
    {α : Type*} (M : α → α) (P : α → α → Prop) {e l : α}
    (hfixed : M e = e) (h : P e l)
    (hequiv : P e l → P (M e) (M l))
    (hunique : ∀ b c, P e b → P e c → b = c)
    (hreflected : P (M e) (M l)) :
    M l = l := by
  have hm : P e (M l) := by simpa [hfixed] using hreflected
  exact hunique _ _ hm h

end RHV6Fresh.AuthenticTransport

#print axioms RHV6Fresh.AuthenticTransport.homogeneous_transport_preserves_zero
#print axioms RHV6Fresh.AuthenticTransport.affine_transport_source_is_visible
#print axioms RHV6Fresh.AuthenticTransport.mirror_fixed_point_requires_reflected_admissibility
