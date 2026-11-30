/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CanonicalTower
import RHV2Fresh.Prime.VonMangoldt

/-!
# RHV2 Fresh: exact Tower / algebraic-axis / von Mangoldt weld

This module implements the additive weld restored in the semantic and
mathematical masters.  The Tower incidence and the arithmetic weight use the
same positive real algebraic-axis coordinate `x`.

No prime chooses a Tower state or a contact in this module.
-/

namespace RHV2Fresh

open Complex

/-- Spectral character carried by a zero on the positive algebraic axis. -/
noncomputable def towerCharacter (x : ℝ) (rho : ℂ) : ℂ :=
  (x : ℂ) ^ (-(rho - 1 / 2))

/-- Positive-real complex powers are ordinary exponentials of the real log. -/
theorem thm_cpow_ofReal_pos_eq_exp
    {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = Complex.exp ((Real.log x : ℂ) * z) := by
  have hne : (x : ℂ) ≠ 0 := by
    simpa using (Complex.ofReal_ne_zero.mpr hx.ne')
  rw [Complex.cpow_def_of_ne_zero hne, Complex.ofReal_log hx.le]

/-- Exact separation of radial defect and height phase. -/
theorem thm_towerCharacter_eq_modulus_mul_phase
    {x : ℝ} (hx : 0 < x) (rho : ℂ) :
    towerCharacter x rho =
      ((x ^ (-(rho.re - 1 / 2)) : ℝ) : ℂ) *
        Complex.exp (-(rho.im * Real.log x) * Complex.I) := by
  unfold towerCharacter
  rw [thm_cpow_ofReal_pos_eq_exp hx, Real.rpow_def_of_pos hx,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;>
    simp [Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- At every geometric incidence of a zero's own Tower, the character is
evaluated at that exact algebraic-axis contact. -/
theorem thm_towerCharacter_at_transport_incidence
    (tower : THarmonicTowerTransport) (k : ℤ) :
    towerCharacter (tower.incidenceAt k)
        (cNonTrivialZetaZero tower.sourceZero.1) =
      (((tower.incidenceAt k) ^
          (-(rZeroRadialPosition tower.sourceZero.1 - 1 / 2)) : ℝ) : ℂ) *
        Complex.exp
          (-(rZeroHeight tower.sourceZero.1 *
              Real.log (tower.incidenceAt k)) * Complex.I) := by
  simpa [rZeroRadialPosition, rZeroHeight, cNonTrivialZetaZero] using
    thm_towerCharacter_eq_modulus_mul_phase
      (tower.incidenceAt_positive k)
      (cNonTrivialZetaZero tower.sourceZero.1)

/-- The same contact phase is exactly the phase fixed by the source zero and
its integer winding. -/
theorem thm_transport_incidence_character_phase_lock
    (tower : THarmonicTowerTransport) (k : ℤ) :
    rZeroHeight tower.sourceZero.1 *
        Real.log (tower.incidenceAt k) =
      rTowerPhase tower.sourceZero + (k : ℝ) * Real.pi :=
  tower.incidenceAt_phaseEquation k

/-- Dirichlet prime weight for a complex spectral member. -/
noncomputable def primeDirichletWeight
    (rho : ℂ) (p : ℕ) : ℂ :=
  ((Real.log (p : ℝ) : ℝ) : ℂ) * ((p : ℂ) ^ (-rho))

/-- Exact von-Mangoldt/Tower factorization at every genuine prime.

This is the direct zero/Tower/algebraic-axis/arithmetic weld. -/
theorem thm_primeDirichletWeight_eq_vonMangoldt_mul_towerCharacter
    (rho : ℂ) {p : ℕ} (hp : Nat.Prime p) :
    primeDirichletWeight rho p =
      (((ArithmeticFunction.vonMangoldt p) *
          ((p : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ) *
        towerCharacter (p : ℝ) rho := by
  rw [thm_vonMangoldt_at_prime_eq_log hp]
  have hp0 : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast hp.pos
  have hne : (p : ℂ) ≠ 0 := by
    simpa using (Complex.ofReal_ne_zero.mpr hp0.ne')
  have hsplit :
      (p : ℂ) ^ (-rho) =
        (p : ℂ) ^ (-(1 / 2) : ℂ) *
          (p : ℂ) ^ (-(rho - 1 / 2)) := by
    rw [← Complex.cpow_add _ _ hne]
    congr 1
    ring
  have hcast :
      ((((p : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ) =
        (p : ℂ) ^ (-(1 / 2) : ℂ) := by
    rw [Complex.ofReal_cpow hp0.le]
    push_cast
    norm_num
  unfold primeDirichletWeight towerCharacter
  rw [hsplit, ← hcast]
  norm_num [Complex.ofReal_mul]
  ring

/-- Fresh local arithmetic readout on an explicit transport cell remains
exactly the Chebyshev/von-Mangoldt increment of the same two contacts. -/
theorem thm_transportReadout_psiIncrement_eq_vonMangoldtMass
    {tower : THarmonicTowerTransport}
    (readout : TTransportReadout tower) :
    readout.cell.psiIncrement = readout.cell.vonMangoldtMass :=
  thm_psiIncrement_eq_vonMangoldtMass readout.cell

end RHV2Fresh
