/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Tower.Geometry
import RHV2Fresh.Zero.ThreeZeros

/-!
# RHV2 Fresh — derived Tower dynamics (M14–M18)

Direct transcription of the closed mathematical master.  No prime selector,
T1/T2 premise, midpoint or exact-three rule occurs here.
-/

namespace RHV2Fresh

/-- Repackage a genuine non-trivial zero with a proved positive height as an
upper-branch member. -/
def tUpperZeroOfPositive
    (zZero : TNonTrivialZetaZero)
    (hPositive : 0 < rZeroHeight zZero) :
    TUpperNonTrivialZetaZero :=
  ⟨zZero, hPositive⟩

/-- Angular velocity is exactly the zero height. -/
def rTowerAngularVelocity
    (zZero : TUpperNonTrivialZetaZero) : ℝ :=
  rZeroHeight zZero.1

/-- Master normalized diameter `W-hat = 1/nu = pi/T`. -/
noncomputable def rTowerNormalizedDiameter
    (zZero : TUpperNonTrivialZetaZero) : ℝ :=
  1 / rTowerDensity zZero

/-- Master raw logarithmic diameter for an explicit positive half-turn span. -/
noncomputable def rTowerRawDiameter
    (zZero : TUpperNonTrivialZetaZero) (m : ℕ) : ℝ :=
  (m : ℝ) * Real.pi / rZeroHeight zZero.1

/-- M14: the zero gap is exactly pi times the density variation. -/
theorem thm_zeroHeightGap_eq_pi_mul_densityDelta
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    rZeroHeightGap E =
      Real.pi *
        (rTowerDensity
            (tUpperZeroOfPositive E.zZeroPassageLaterMember hLater) -
          rTowerDensity
            (tUpperZeroOfPositive E.zZeroPassageEarlierMember hEarlier)) := by
  unfold rZeroHeightGap rTowerDensity tUpperZeroOfPositive
  field_simp [Real.pi_ne_zero]

/-- M14: the same gap is the angular-velocity difference. -/
theorem thm_zeroHeightGap_eq_angularVelocityDelta
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    rZeroHeightGap E =
      rTowerAngularVelocity
          (tUpperZeroOfPositive E.zZeroPassageLaterMember hLater) -
        rTowerAngularVelocity
          (tUpperZeroOfPositive E.zZeroPassageEarlierMember hEarlier) :=
  rfl

/-- Strict gap positivity is exactly strict growth of density. -/
theorem thm_density_strictGrowth_of_zeroHeightGap_positive
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
    (hGap : 0 < rZeroHeightGap E) :
    rTowerDensity
        (tUpperZeroOfPositive E.zZeroPassageEarlierMember hEarlier) <
      rTowerDensity
        (tUpperZeroOfPositive E.zZeroPassageLaterMember hLater) := by
  have hHeight :
      rZeroHeight E.zZeroPassageEarlierMember <
        rZeroHeight E.zZeroPassageLaterMember := by
    unfold rZeroHeightGap at hGap
    linarith
  unfold rTowerDensity tUpperZeroOfPositive
  exact (div_lt_div_iff_of_pos_right Real.pi_pos).2 hHeight

/-- Strict gap positivity is exactly strict growth of angular velocity. -/
theorem thm_angularVelocity_strictGrowth_of_zeroHeightGap_positive
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
    (hGap : 0 < rZeroHeightGap E) :
    rTowerAngularVelocity
        (tUpperZeroOfPositive E.zZeroPassageEarlierMember hEarlier) <
      rTowerAngularVelocity
        (tUpperZeroOfPositive E.zZeroPassageLaterMember hLater) := by
  unfold rZeroHeightGap at hGap
  unfold rTowerAngularVelocity tUpperZeroOfPositive
  linarith

/-- M15: normalized diameter strictly decreases along a positive zero passage. -/
theorem thm_normalizedDiameter_strictDecrease_of_zeroHeightGap_positive
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
    (hGap : 0 < rZeroHeightGap E) :
    rTowerNormalizedDiameter
        (tUpperZeroOfPositive E.zZeroPassageLaterMember hLater) <
      rTowerNormalizedDiameter
        (tUpperZeroOfPositive E.zZeroPassageEarlierMember hEarlier) := by
  have hDensity :=
    thm_density_strictGrowth_of_zeroHeightGap_positive
      E hEarlier hLater hGap
  have hDensityPos :=
    thm_rTowerDensity_positive
      (tUpperZeroOfPositive E.zZeroPassageEarlierMember hEarlier)
  unfold rTowerNormalizedDiameter
  exact one_div_lt_one_div_of_lt hDensityPos hDensity

/-- At a common positive span, the raw diameter also strictly decreases. -/
theorem thm_rawDiameter_strictDecrease_of_equalSpan
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
    (hGap : 0 < rZeroHeightGap E)
    (m : ℕ) (hm : 0 < m) :
    rTowerRawDiameter
        (tUpperZeroOfPositive E.zZeroPassageLaterMember hLater) m <
      rTowerRawDiameter
        (tUpperZeroOfPositive E.zZeroPassageEarlierMember hEarlier) m := by
  have hHeight :
      rZeroHeight E.zZeroPassageEarlierMember <
        rZeroHeight E.zZeroPassageLaterMember := by
    unfold rZeroHeightGap at hGap
    linarith
  have hNumerator : 0 < (m : ℝ) * Real.pi :=
    mul_pos (by exact_mod_cast hm) Real.pi_pos
  unfold rTowerRawDiameter tUpperZeroOfPositive
  exact (div_lt_div_iff₀ hLater hEarlier).2
    (by nlinarith)

/-- Internal C3 incidence coordinate ell = nu log P - alpha - kappa. -/
noncomputable def rTowerPrimeInternalIncidence
    (zZero : TUpperNonTrivialZetaZero)
    (kappa : ℤ) (P : ℕ) : ℝ :=
  rTowerDensity zZero * Real.log P -
    rTowerReducedPhase zZero - (kappa : ℝ)

/-- Complete RHV2 Tower/C3 state S=(nu,alpha,kappa,m,ell). -/
structure TCanonicalTowerPrimeState where
  sourceZero : TUpperNonTrivialZetaZero
  kappa : ℤ
  m : ℕ
  m_pos : 0 < m
  primeValue : ℕ
  prime_isPrime : Nat.Prime primeValue
  ell_pos : 0 < rTowerPrimeInternalIncidence sourceZero kappa primeValue
  ell_le_span : rTowerPrimeInternalIncidence sourceZero kappa primeValue ≤ m

/-- Density is determined by the transported member. -/
noncomputable def TCanonicalTowerPrimeState.nu
    (S : TCanonicalTowerPrimeState) : ℝ :=
  rTowerDensity S.sourceZero

/-- Reduced phase is determined by the transported member. -/
noncomputable def TCanonicalTowerPrimeState.alpha
    (S : TCanonicalTowerPrimeState) : ℝ :=
  rTowerReducedPhase S.sourceZero

/-- Internal incidence is determined by the member, address, and actual C3. -/
noncomputable def TCanonicalTowerPrimeState.ell
    (S : TCanonicalTowerPrimeState) : ℝ :=
  rTowerPrimeInternalIncidence S.sourceZero S.kappa S.primeValue

/-- Central logarithmic state c = kappa + alpha + ell. -/
noncomputable def TCanonicalTowerPrimeState.c
    (S : TCanonicalTowerPrimeState) : ℝ :=
  (S.kappa : ℝ) + S.alpha + S.ell

/-- The complete state satisfies c = nu log P. -/
theorem thm_completeState_c_eq_density_mul_logPrime
    (S : TCanonicalTowerPrimeState) :
    S.c = S.nu * Real.log S.primeValue := by
  unfold TCanonicalTowerPrimeState.c TCanonicalTowerPrimeState.ell
    rTowerPrimeInternalIncidence TCanonicalTowerPrimeState.nu
    TCanonicalTowerPrimeState.alpha
  ring

/-- Exact logarithmic C3 displacement between two complete states. -/
noncomputable def rC3LogDisplacement
    (S0 S1 : TCanonicalTowerPrimeState) : ℝ :=
  S1.c / S1.nu - S0.c / S0.nu

/-- Exact prime gap corresponding to the logarithmic displacement. -/
noncomputable def rPrimeGapFromC3Displacement
    (S0 S1 : TCanonicalTowerPrimeState) : ℝ :=
  (S0.primeValue : ℝ) *
    (Real.exp (rC3LogDisplacement S0 S1) - 1)

/-- Algebraic identity Delta c = Delta kappa + Delta alpha + Delta ell. -/
theorem thm_completeState_delta_c
    (S0 S1 : TCanonicalTowerPrimeState) :
    S1.c - S0.c =
      ((S1.kappa : ℝ) - (S0.kappa : ℝ)) +
      (S1.alpha - S0.alpha) +
      (S1.ell - S0.ell) := by
  unfold TCanonicalTowerPrimeState.c
  ring

/-- M17: the exponential C3 displacement formula reproduces exactly the
algebraic prime gap and remains distinct from the zero-height gap. -/
theorem thm_primeGapFromC3Displacement_eq_algebraicGap
    (S0 S1 : TCanonicalTowerPrimeState) :
    rPrimeGapFromC3Displacement S0 S1 =
      (S1.primeValue : ℝ) - (S0.primeValue : ℝ) := by
  have hNu0 : S0.nu ≠ 0 := by
    exact (thm_rTowerDensity_positive S0.sourceZero).ne'
  have hNu1 : S1.nu ≠ 0 := by
    exact (thm_rTowerDensity_positive S1.sourceZero).ne'
  have hP0 : (0 : ℝ) < (S0.primeValue : ℝ) := by
    exact_mod_cast S0.prime_isPrime.pos
  have hP1 : (0 : ℝ) < (S1.primeValue : ℝ) := by
    exact_mod_cast S1.prime_isPrime.pos
  have hC0 : S0.c / S0.nu = Real.log S0.primeValue := by
    rw [thm_completeState_c_eq_density_mul_logPrime]
    field_simp [hNu0]
  have hC1 : S1.c / S1.nu = Real.log S1.primeValue := by
    rw [thm_completeState_c_eq_density_mul_logPrime]
    field_simp [hNu1]
  unfold rPrimeGapFromC3Displacement rC3LogDisplacement
  rw [hC1, hC0, Real.exp_sub, Real.exp_log hP1, Real.exp_log hP0]
  field_simp [hP0.ne']

/-- Span coordinate on a prime edge: D_Z(p,q)=T/pi*log(q/p). -/
noncomputable def rTowerEdgeSpan
    (zZero : TUpperNonTrivialZetaZero) (p q : ℝ) : ℝ :=
  rTowerDensity zZero * Real.log (q / p)

/-- Difference of edge spans is exactly gap/pi times log(q/p). -/
theorem thm_towerEdgeSpan_difference
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
    (p q : ℝ) :
    rTowerEdgeSpan
        (tUpperZeroOfPositive E.zZeroPassageLaterMember hLater) p q -
      rTowerEdgeSpan
        (tUpperZeroOfPositive E.zZeroPassageEarlierMember hEarlier) p q =
      (rZeroHeightGap E / Real.pi) * Real.log (q / p) := by
  unfold rTowerEdgeSpan rTowerDensity tUpperZeroOfPositive rZeroHeightGap
  field_simp [Real.pi_ne_zero]

end RHV2Fresh
