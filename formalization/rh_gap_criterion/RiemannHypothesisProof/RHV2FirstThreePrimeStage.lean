/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RiemannHypothesisProof.RHV2ContactPrimeReadout

/-!
# RHV2 first exact-three Tower stage

E45 uses a FIXED left tangent contact and increases only the right stage until `(L,R_m]` contains
exactly three primes.  This file formalizes that stage rule independently of the experimental
pivot input used to choose the branch in E45.

Important separation:
* this module CAN canonically select the first exact-three stage once a left contact address `k`
  is given and existence is proved;
* this module does NOT select `k` from a pivot and does NOT prove that every genuine zero has such
  a stage.

The endpoint convention is E45's `(L,R]`.
-/

noncomputable section

namespace RiemannHypothesisProof
namespace RHV2FirstThreePrimeStage

/-- Genuine left and stage-right tangent contacts for an internal tangent address. -/
noncomputable def leftAt (rho : TrueNontrivialZero) (k : ℤ) : ℝ :=
  let z : {z : ℂ // RhGap.IsNontrivialZetaZero z} := ⟨rho, rho.isTrue⟩
  RhGap.trueZeroTangentContact z k

noncomputable def rightAt (rho : TrueNontrivialZero) (k : ℤ) (m : ℕ) : ℝ :=
  let z : {z : ℂ // RhGap.IsNontrivialZetaZero z} := ⟨rho, rho.isTrue⟩
  RhGap.trueZeroTangentStageRight z k m

/-- Natural prime count in `(L,R]`, matching the experiment's endpoint convention. -/
noncomputable def primeCountAtStage (rho : TrueNontrivialZero) (k : ℤ) (m : ℕ) : ℕ :=
  RhGap.piCount ⌊rightAt rho k m⌋₊ - RhGap.piCount ⌊leftAt rho k⌋₊

def IsExactThreePrimeStage (rho : TrueNontrivialZero) (k : ℤ) (m : ℕ) : Prop :=
  1 ≤ m ∧ primeCountAtStage rho k m = 3

/-- Existence is a scientific statement, not built into the stage selector. -/
def HasExactThreePrimeStage (rho : TrueNontrivialZero) (k : ℤ) : Prop :=
  ∃ m : ℕ, IsExactThreePrimeStage rho k m

/-- Least exact-three stage.  It becomes meaningful under `HasExactThreePrimeStage`. -/
noncomputable def firstThreePrimeStage (rho : TrueNontrivialZero) (k : ℤ) : ℕ :=
  sInf {m : ℕ | IsExactThreePrimeStage rho k m}

/-- If an exact-three stage exists, the canonical least stage itself is exact-three. -/
theorem firstThreePrimeStage_spec {rho : TrueNontrivialZero} {k : ℤ}
    (h : HasExactThreePrimeStage rho k) :
    IsExactThreePrimeStage rho k (firstThreePrimeStage rho k) := by
  exact Nat.sInf_mem h

/-- No earlier positive stage has exact count three. -/
theorem firstThreePrimeStage_minimal {rho : TrueNontrivialZero} {k : ℤ}
    (h : HasExactThreePrimeStage rho k) {j : ℕ}
    (hj : j < firstThreePrimeStage rho k) :
    ¬ IsExactThreePrimeStage rho k j := by
  intro hthree
  exact (not_le_of_gt hj) (Nat.sInf_le hthree)

/-- The first stage is positive. -/
theorem firstThreePrimeStage_pos {rho : TrueNontrivialZero} {k : ℤ}
    (h : HasExactThreePrimeStage rho k) :
    1 ≤ firstThreePrimeStage rho k :=
  (firstThreePrimeStage_spec h).1

/-- Its local arithmetic count is exactly three. -/
theorem firstThreePrimeStage_count_eq_three {rho : TrueNontrivialZero} {k : ℤ}
    (h : HasExactThreePrimeStage rho k) :
    primeCountAtStage rho k (firstThreePrimeStage rho k) = 3 :=
  (firstThreePrimeStage_spec h).2

/-- The corrected tangent geometry still recovers the member's height at that canonical stage. -/
theorem firstThreePrimeStage_recovers_gamma {rho : TrueNontrivialZero} {k : ℤ}
    (h : HasExactThreePrimeStage rho k) :
    RhGap.e44RecoveredGamma
      (leftAt rho k)
      (rightAt rho k (firstThreePrimeStage rho k))
      (firstThreePrimeStage rho k) = Gamma rho := by
  let z : {z : ℂ // RhGap.IsNontrivialZetaZero z} := ⟨rho, rho.isTrue⟩
  simpa [leftAt, rightAt, Gamma, z] using
    (RhGap.e44RecoveredGamma_tangentStage
      (beta := (rho : ℂ).re) (gamma := (rho : ℂ).im)
      (ne_of_gt rho.gamma_pos) (firstThreePrimeStage_spec h).1 k)

/-- The corrected tangent law also recovers beta at the canonical exact-three stage. -/
theorem firstThreePrimeStage_recovers_beta {rho : TrueNontrivialZero} {k : ℤ}
    (h : HasExactThreePrimeStage rho k) :
    RhGap.e44TangentRecoveredBeta
      (leftAt rho k)
      (rightAt rho k (firstThreePrimeStage rho k))
      (firstThreePrimeStage rho k) = Beta rho := by
  let z : {z : ℂ // RhGap.IsNontrivialZetaZero z} := ⟨rho, rho.isTrue⟩
  have hstrip := RhGap.isNontrivialZetaZero_re_mem_Ioo z.property
  have hLaw := RhGap.trueZero_tangentStage_satisfies_corrected_E44
    z rho.gamma_pos (firstThreePrimeStage_spec h).1 k
  simpa [leftAt, rightAt, Beta, z] using
    (RhGap.e44TangentRecoveredBeta_eq
      (firstThreePrimeStage_spec h).1 (ne_of_gt hstrip.1) hLaw)

end RHV2FirstThreePrimeStage
end RiemannHypothesisProof

#print axioms RiemannHypothesisProof.RHV2FirstThreePrimeStage.firstThreePrimeStage_spec
#print axioms RiemannHypothesisProof.RHV2FirstThreePrimeStage.firstThreePrimeStage_count_eq_three
#print axioms RiemannHypothesisProof.RHV2FirstThreePrimeStage.firstThreePrimeStage_recovers_beta
