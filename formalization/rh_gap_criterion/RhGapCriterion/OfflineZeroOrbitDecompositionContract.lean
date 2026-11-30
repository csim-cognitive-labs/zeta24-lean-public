/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.OfflineZeroOrbitDecomposition

/-!
# Contract checks for Round 25 M.37 items 2–5 (orbit/rest decomposition, zero-channel)

Per the M.12 matrix ("Test Lean de contrat"): every declaration claimed unconditional
below compiles as an `example` with NO hypothesis beyond what the statement itself
requires, and the two still-open, RH-strength hypotheses (`hWT`, `hnoncancel`) remain
explicit parameters of `offline_zero_channel_incompatible_conditional` — no
unconditional `: False` example is written for it.
-/

noncomputable section

namespace RhGap

open scoped ComplexConjugate

-- M.37 item 2, core identity: orbit/rest tsum split.
example {x : ℝ} (hx : 1 < x) {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    (∑' ρ' : {ρ' : ℂ // IsNontrivialZetaZero ρ'}, nontrivialZeroResidueTerm x ρ')
      =
    (∑ ρ' ∈ offlineZeroOrbitFinset hzero, nontrivialZeroResidueTerm x ρ')
      +
    (∑' ρ' : { ρ' : {ρ'' : ℂ // IsNontrivialZetaZero ρ''} //
        ρ' ∉ offlineZeroOrbitFinset hzero },
        nontrivialZeroResidueTerm x (ρ' : {ρ'' : ℂ // IsNontrivialZetaZero ρ''})) :=
  offline_zero_orbit_rest_tsum_decomposition hx hzero

-- M.37 item 2, first half: Π_𝒵 = Π_{ρ-orbit} + Π_{rest}.
example {x : ℝ} (hx : 1 < x) {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    smoothedVonMangoldtSum x
      =
    ((x : ℂ) / 2
        + (-logDeriv riemannZeta 0)
        + logDeriv riemannZeta (-1) * (x : ℂ)⁻¹
        + (∑' n : ℕ, trivialZeroResidueTerm x n))
      + (∑ ρ' ∈ offlineZeroOrbitFinset hzero, nontrivialZeroResidueTerm x ρ')
      + (∑' ρ' : { ρ' : {ρ'' : ℂ // IsNontrivialZetaZero ρ''} //
            ρ' ∉ offlineZeroOrbitFinset hzero },
            nontrivialZeroResidueTerm x (ρ' : {ρ'' : ℂ // IsNontrivialZetaZero ρ''})) :=
  offline_zero_Pi_orbit_rest_decomposition hx hzero

-- M.37 item 2, second half: finite Möbius propagation, conditional on the per-scale split.
example {x : ℝ} (orbitPart restPart : ℝ → ℝ)
    (hsplit : ∀ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
      zerosWeightedCount (x ^ (1 / (m : ℝ) : ℝ))
        = orbitPart (x ^ (1 / (m : ℝ) : ℝ)) + restPart (x ^ (1 / (m : ℝ) : ℝ))) :
    zerosPrimeCountReal x
      =
    (∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
        ((ArithmeticFunction.moebius m : ℝ) / m) * orbitPart (x ^ (1 / (m : ℝ) : ℝ)))
      +
    (∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
        ((ArithmeticFunction.moebius m : ℝ) / m) * restPart (x ^ (1 / (m : ℝ) : ℝ))) :=
  zerosPrimeCountReal_orbit_rest_of_weighted_split orbitPart restPart hsplit

-- M.37 item 3 (option B) / item 4: real 25-E, hdecomp PROVED for a concrete witness.
example (ρ : ℂ) (U : ℝ) :
    zeroChannel U
      = zeroMode ρ (offlineZeroAmplitude ρ) U + zeroChannelRemainder ρ U :=
  offline_zero_channel_decomposition ρ U

-- The concrete conditional 25-G instantiation: hdecomp discharged, hWT/hnoncancel open.
example {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (hoff : 1 / 2 < ρ.re)
    (hWT : Subexponential (fun U => ‖zeroChannel U‖))
    (hnoncancel : WindowRemainderNonCancellation (zeroChannelRemainder ρ) ρ.re) :
    False :=
  offline_zero_channel_incompatible_conditional hzero hoff hWT hnoncancel

-- M.37 item 2 ↔ item 4 bridge, generic case ρ.im ≠ 0.
example {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (him : ρ.im ≠ 0) (U : ℝ) (hU : 0 < U) :
    zeroChannelRemainder ρ U
      =
    zeroMode (conj ρ) (offlineZeroAmplitude (conj ρ)) U
      +
    (Real.exp (-U / 2) : ℂ) *
      (∑' ρ' : { ρ' : {ρ'' : ℂ // IsNontrivialZetaZero ρ''} //
            ρ' ∉ offlineZeroOrbitFinset hzero },
          nontrivialZeroResidueTerm (Real.exp U) (ρ' : {ρ'' : ℂ // IsNontrivialZetaZero ρ''})) :=
  offline_zero_channel_orbit_rest_expansion_of_im_ne_zero hzero him U hU

-- M.39 Obligation A: the underlying integrability lemma and the primitive/psi
-- orbit-rest identities feeding the terminal decomposition below.
example {a b : ℝ} (hab : a ≤ b) (F : ℕ → ℝ) (K : ℝ → ℝ)
    (hK : ContinuousOn K (Set.Icc a b)) :
    IntervalIntegrable (fun t => K t * F ⌊t⌋₊) MeasureTheory.volume a b :=
  intervalIntegrable_kernel_mul_floor_comp hab F K hK

example {x : ℝ} (hx : 1 < x) {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    smoothedZeroPrimitive x
      = offlineOrbitPrimitivePart hzero x + offlineRestPrimitivePart hzero x :=
  offline_zero_primitive_orbit_rest_decomposition hx hzero

example {t : ℝ} (ht : 2 ≤ t) {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    psiRecoveredFromZeros t
      = offlineOrbitPsiRecovered hzero t + offlineRestPsiRecovered hzero t :=
  offline_zero_psi_recovered_orbit_rest_decomposition ht hzero

-- M.39 Obligation A: real orbit/rest split of zerosWeightedCount, then Möbius.
example {x : ℝ} (hx : 2 ≤ x) {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    zerosWeightedCount x
      = offlineOrbitWeightedPart hzero x + offlineRestWeightedPart hzero x :=
  offline_zero_weighted_count_orbit_rest_decomposition hx hzero

example {x : ℝ} (hx : 2 ≤ x) {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    zerosPrimeCountReal x
      =
    (∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
        ((ArithmeticFunction.moebius m : ℝ) / m) *
          offlineOrbitWeightedPart hzero (x ^ (1 / (m : ℝ) : ℝ)))
      +
    (∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
        ((ArithmeticFunction.moebius m : ℝ) / m) *
          offlineRestWeightedPart hzero (x ^ (1 / (m : ℝ) : ℝ))) :=
  offline_zero_prime_count_orbit_rest_decomposition hx hzero

-- M.39 Obligation B: orbit quadratic-energy exact growth law, positive under hoff.
example {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    offlineZeroAmplitude (conj ρ) = conj (offlineZeroAmplitude ρ) :=
  offlineZeroAmplitude_conj hzero

example {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    ‖offlineZeroAmplitude (conj ρ)‖ = ‖offlineZeroAmplitude ρ‖ :=
  offlineZeroAmplitude_conj_norm hzero

example {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (U : ℝ) :
    offlineOrbitEnergy ρ U
      = 2 * ‖offlineZeroAmplitude ρ‖ ^ 2 * Real.exp (2 * (ρ.re - 1 / 2) * U) :=
  offline_zero_orbit_energy_eq hzero U

example {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (hoff : 1 / 2 < ρ.re) (U : ℝ) :
    0 < offlineOrbitEnergy ρ U :=
  offline_zero_orbit_energy_pos hzero hoff U

example {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (him : ρ.im ≠ 0) (U : ℝ) :
    offlineOrbitMode ρ U
      = (Real.exp (-U / 2) : ℂ) *
          ∑ ρ' ∈ offlineZeroOrbitFinset hzero, nontrivialZeroResidueTerm (Real.exp U) ρ' :=
  offline_zero_orbit_mode_eq_orbit_finset_sum_of_im_ne_zero hzero him U

-- M.40 Part II: zeroChannel as the rescaled non-trivial-zero part of the classical
-- smoothed sum (rho-independent, unconditional).
example (U : ℝ) (hU : 0 < U) :
    zeroChannel U
      = (Real.exp (-U / 2) : ℂ) *
          (smoothedVonMangoldtSum (Real.exp U)
            - ((Real.exp U : ℂ) / 2
                + (-logDeriv riemannZeta 0)
                + logDeriv riemannZeta (-1) * (Real.exp U : ℂ)⁻¹
                + (∑' n : ℕ, trivialZeroResidueTerm (Real.exp U) n))) :=
  zeroChannel_eq_rescaled_nontrivial_zero_part_of_smoothedVonMangoldtSum U hU

-- M.40 Part IV: exact quadratic-energy decomposition of zeroChannel (coercive
-- separation test), generic case rho.im ≠ 0.
example {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (him : ρ.im ≠ 0) (U : ℝ) (hU : 0 < U) :
    zeroChannel U = offlineOrbitMode ρ U + offlineRestMode hzero U :=
  offline_zero_channel_eq_orbit_mode_add_rest_mode_of_im_ne_zero hzero him U hU

example {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (him : ρ.im ≠ 0) (U : ℝ) (hU : 0 < U) :
    ‖zeroChannel U‖ ^ 2
      = ‖offlineOrbitMode ρ U‖ ^ 2 + ‖offlineRestMode hzero U‖ ^ 2
          + offlineZeroChannelCrossTerm hzero U :=
  offline_zero_channel_norm_sq_decomposition_of_im_ne_zero hzero him U hU

example {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (U : ℝ) :
    |offlineZeroChannelCrossTerm hzero U|
      ≤ 2 * (‖offlineOrbitMode ρ U‖ * ‖offlineRestMode hzero U‖) :=
  offlineZeroChannelCrossTerm_abs_le hzero U

end RhGap
