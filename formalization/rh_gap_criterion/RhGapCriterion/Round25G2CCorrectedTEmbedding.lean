/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.Round25G2CGrammarBridge
import RhGapCriterion.OfflineOrbitModeTraceability

/-!
# Round 25-G2C (M.47) — Étape 4 : immersion exacte de l'orbite P5 dans le `T` corrigé

Mission Tour 25-G2C, Étape 4. `docs/Strategie_Fondatrice_Recherche_RH.md` and
`docs/RH_TERMINAL_CLOSURE_GRAPH.md` (§4.3) are the mathematical authority for the
scope of this file.

## What this file proves (unconditional, no `sorry`/`admit`/new axiom)

1. **`correctedTAtPrime`**: a transparent renaming of the LHS of `Tmode_chebyshev_exact`
   (`correctedTAtPrime_eq_p_sub_chebyshev`, reusing `Tmode_chebyshev_exact` verbatim).

2. **Orbit/rest decomposition at primes** (`corrected_T_at_prime_orbit_rest_decomposition`),
   composing `correctedTAtPrime_eq_p_sub_chebyshev` with the already-proved
   `chebyshev_theta_orbit_rest_decomposition` (`ChebyshevThetaAbelBridge.lean`), instantiated
   at `x = (p m : ℝ)` via `p_ge_add_two` and `Nat.floor_natCast`. No new Abel summation, no
   new integrability fact.

3. **P5-projector form of the orbit contribution**
   (`orbitTContribution_eq_fromP5`, `corrected_T_at_prime_P5_orbit_rest_decomposition`),
   reusing `offlineOrbitThetaPart_traceable_to_P5_projectors` (M.44,
   `OfflineOrbitModeTraceability.lean`) verbatim.

4. **Zero-reconstructed version** (`zeroReconstructedCorrectedTAtPrime`,
   `zeroReconstructedCorrectedTAtPrime_eq_correctedTAtPrime`,
   `zero_reconstructed_corrected_T_orbit_rest_decomposition`), reusing
   `zero_reconstructed_modes_eq`, `zero_reconstructed_signed_contribution_eq_aT`, and
   `zeros_prime_positions_eq_prime_positions` (Round 24) verbatim. This is the effective
   consumption of the M.46 grammar-conditioned canonical `T` energy by the P5-orbit
   embedding: the signal containing the orbit is proved equal to the `T` signal
   reconstructed from the zeros.

5. **Exact isolation of the Chebyshev boundary correction**
   (`TChebyshevBoundaryCorrection`, `correctedTAtPrime_eq_Tmode_add_boundaryCorrection`,
   `TChebyshevBoundaryCorrection_increment`, `correctedTAtPrime_increment`), making explicit
   that the increments of `correctedTAtPrime` are `aT m - Δ log p`, NOT the `aT` weights of
   `canonicalTEnergy` alone. The zero-reconstructed transport of the same correction is
   `zeroReconstructedTChebyshevBoundaryCorrection` /
   `zeroReconstructedTChebyshevBoundaryCorrection_eq` /
   `zeroReconstructedCorrectedTAtPrime_eq_mode_add_correction`.

6. **Quantitative (not exact-vanishing) bound on the correction**
   (`TChebyshevBoundaryCorrection_abs_le_log`), with an explicit constant `|3 - log 2|`. No
   `boundaryCorrectionProjectedChannel := 0` definitional stub is introduced anywhere: the
   exact-vanishing route was audited and is NOT derivable from currently-formalized
   Perron/Mellin assets, so only the positive quantitative bound is claimed.

## What this file explicitly does NOT prove

`P5_ORBIT_EMBEDDED_IN_GRAMMAR_CONDITIONED_T_ENERGY`, any Gram representation of
`energyKernelG`/`VTkernel aT`, any coercivity bound
`weighted_P5_orbit_projection_energy_le_canonical_T_local_energy`, and
`offline_zero_forces_canonical_T_energy_exponential_growth` are NOT attempted here.
`ROUND25_CLOSED`, `COERCIVITY_PROVED`, and all downstream Tour 26/27 flags remain false.
-/

noncomputable section

namespace RhGap

/-! ## 1. The corrected `T` signal at primes (transparent renaming) -/

/-- **Corrected `T` signal at prime index `m`.** Transparent renaming of the LHS of
`Tmode_chebyshev_exact`: the canonical mode `Tmode`, shifted by the fixed boundary term
`(g 0 - log p 0) + p 0`, and further shifted by `- log (p m)` to land exactly on the
Chebyshev error `p m - θ(p m)`. -/
def correctedTAtPrime (m : ℕ) : ℝ :=
  Tmode m
    + ((g 0 : ℝ) - Real.log (p 0))
    + (p 0 : ℝ)
    - Real.log (p m)

/-- **Terminal identity (zero new content).** `correctedTAtPrime` is exactly the
Chebyshev error at the `m`-th prime, by `Tmode_chebyshev_exact` verbatim. -/
theorem correctedTAtPrime_eq_p_sub_chebyshev (m : ℕ) (hm : 1 ≤ m) :
    correctedTAtPrime m = (p m : ℝ) - chebyshevθ (p m) := by
  unfold correctedTAtPrime
  exact Tmode_chebyshev_exact m hm

/-! ## 2. Orbit and rest contributions at primes -/

/-- **Orbit contribution to the corrected `T` signal at prime index `m`.** The negative
of `offlineOrbitThetaPart`, evaluated at the real height `p m`. -/
def orbitTContribution {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (m : ℕ) : ℝ :=
  -offlineOrbitThetaPart hzero (p m : ℝ)

/-- **Rest contribution to the corrected `T` signal at prime index `m`.** -/
def restTContribution {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (m : ℕ) : ℝ :=
  (p m : ℝ) - offlineRestThetaPart hzero (p m : ℝ)

/-- The real height `(p m : ℝ)` always dominates `2`, from `p_ge_add_two`
(`Round25G2CEnergyBridge.lean`). -/
theorem two_le_p_real (m : ℕ) : (2 : ℝ) ≤ (p m : ℝ) := by
  have h : (2 : ℕ) ≤ p m := by
    have := p_ge_add_two m
    omega
  exact_mod_cast h

/-- **Orbit/rest decomposition of the corrected `T` signal at primes (Étape 4 target,
`corrected_T_at_prime_orbit_rest_decomposition`).** Composes
`correctedTAtPrime_eq_p_sub_chebyshev` with `chebyshev_theta_orbit_rest_decomposition`
(`ChebyshevThetaAbelBridge.lean`) at `x = (p m : ℝ)`, using `p_ge_add_two` and
`Nat.floor_natCast` to identify `⌊(p m : ℝ)⌋₊` with `p m`. No new Abel summation, no new
integrability fact, no new inversion of Möbius. -/
theorem corrected_T_at_prime_orbit_rest_decomposition
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (m : ℕ) (hm : 1 ≤ m) :
    correctedTAtPrime m
      = orbitTContribution hzero m + restTContribution hzero m := by
  have hx : (2 : ℝ) ≤ (p m : ℝ) := two_le_p_real m
  have hdecomp := chebyshev_theta_orbit_rest_decomposition hzero hx
  rw [Nat.floor_natCast] at hdecomp
  rw [correctedTAtPrime_eq_p_sub_chebyshev m hm, hdecomp]
  unfold orbitTContribution restTContribution
  ring

/-! ## 3. Expressing the orbit contribution through the acquired P5 projectors -/

/-- **P5-projector form of the orbit contribution at primes.** -/
def orbitTContributionFromP5
    (ρ : ℂ) (hzero : IsNontrivialZetaZero ρ) (m : ℕ) : ℝ :=
  -offlineOrbitThetaFromP5 ρ hzero (p m : ℝ)

/-- **Traceability of the prime-height orbit contribution to the P5 projectors**, reusing
`offlineOrbitThetaPart_traceable_to_P5_projectors` (M.44,
`OfflineOrbitModeTraceability.lean`) verbatim at `x = (p m : ℝ)`. -/
theorem orbitTContribution_eq_fromP5
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (m : ℕ) (hm : 1 ≤ m) :
    orbitTContribution hzero m = orbitTContributionFromP5 ρ hzero m := by
  have hx : (2 : ℝ) ≤ (p m : ℝ) := two_le_p_real m
  unfold orbitTContribution orbitTContributionFromP5
  rw [offlineOrbitThetaPart_traceable_to_P5_projectors hzero hx]

/-- **`P5_ORBIT_EMBEDDED_IN_CORRECTED_T` terminal.** The corrected `T` signal at prime
index `m` decomposes exactly as the P5-orbit projector contribution plus the rest
contribution. -/
theorem corrected_T_at_prime_P5_orbit_rest_decomposition
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (m : ℕ) (hm : 1 ≤ m) :
    correctedTAtPrime m
      = orbitTContributionFromP5 ρ hzero m + restTContribution hzero m := by
  rw [corrected_T_at_prime_orbit_rest_decomposition hzero m hm,
      orbitTContribution_eq_fromP5 hzero m hm]

/-! ## 4. Version reconstructed entirely from the zeros -/

/-- **Zero-reconstructed corrected `T` signal at prime index `m`.** -/
def zeroReconstructedCorrectedTAtPrime (m : ℕ) : ℝ :=
  zeroReconstructedTmode m
    + zeroReconstructedSignedContribution 0
    + (zerosPrimePosition 0 : ℝ)
    - Real.log (zerosPrimePosition m)

/-- **The zero-reconstructed corrected `T` signal is exactly `correctedTAtPrime`**,
reusing `zero_reconstructed_modes_eq`, `zero_reconstructed_signed_contribution_eq_aT`
(at index `0`, giving `aT 0 = (g 0 : ℝ) - Real.log (p 0)` by definitional unfolding of
`aT`), and `zeros_prime_positions_eq_prime_positions` (Round 24) verbatim. -/
theorem zeroReconstructedCorrectedTAtPrime_eq_correctedTAtPrime (m : ℕ) :
    zeroReconstructedCorrectedTAtPrime m = correctedTAtPrime m := by
  unfold zeroReconstructedCorrectedTAtPrime correctedTAtPrime
  rw [(zero_reconstructed_modes_eq m).1, zero_reconstructed_signed_contribution_eq_aT 0,
      zeros_prime_positions_eq_prime_positions 0, zeros_prime_positions_eq_prime_positions m]
  unfold aT
  ring

/-- **`ZERO_RECONSTRUCTED_CORRECTED_T_ORBIT_SPLIT_PROVED` terminal.** The signal
containing the P5 orbit is proved equal to the `T` signal reconstructed from the zeros,
whose energy and grammatical increments are already acquired by M.46. -/
theorem zero_reconstructed_corrected_T_orbit_rest_decomposition
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (m : ℕ) (hm : 1 ≤ m) :
    zeroReconstructedCorrectedTAtPrime m
      = orbitTContributionFromP5 ρ hzero m + restTContribution hzero m := by
  rw [zeroReconstructedCorrectedTAtPrime_eq_correctedTAtPrime,
      corrected_T_at_prime_P5_orbit_rest_decomposition hzero m hm]

/-! ## 5. Isolating the correction between `Tmode` and `p - θ` -/

/-- **The Chebyshev boundary correction**: the fixed boundary term plus the `- log (p m)`
rescaling, i.e. exactly `correctedTAtPrime m - Tmode m`. -/
def TChebyshevBoundaryCorrection (m : ℕ) : ℝ :=
  ((g 0 : ℝ) - Real.log (p 0))
    + (p 0 : ℝ)
    - Real.log (p m)

theorem correctedTAtPrime_eq_Tmode_add_boundaryCorrection (m : ℕ) :
    correctedTAtPrime m = Tmode m + TChebyshevBoundaryCorrection m := by
  unfold correctedTAtPrime TChebyshevBoundaryCorrection
  ring

/-- **Exact increment of the boundary correction.** -/
theorem TChebyshevBoundaryCorrection_increment (m : ℕ) :
    TChebyshevBoundaryCorrection (m + 1) - TChebyshevBoundaryCorrection m
      = -(Real.log (p (m + 1)) - Real.log (p m)) := by
  unfold TChebyshevBoundaryCorrection
  ring

/-- **Exact increment of the corrected `T` signal at primes.** The weights of
`canonicalTEnergy` are `aT`; the jumps of `correctedTAtPrime` are `aT - Δ log p`. These
two sequences of weights are NOT to be confused. -/
theorem correctedTAtPrime_increment
    {m : ℕ} (hm : 1 ≤ m) :
    correctedTAtPrime (m + 1) - correctedTAtPrime m
      = aT m
        - (Real.log (p (m + 1)) - Real.log (p m)) := by
  have hT : Tmode (m + 1) - Tmode m = aT m := by
    unfold aT
    exact T_increment_eq_gap_residual hm
  have hB := TChebyshevBoundaryCorrection_increment m
  rw [correctedTAtPrime_eq_Tmode_add_boundaryCorrection (m + 1),
      correctedTAtPrime_eq_Tmode_add_boundaryCorrection m]
  linarith [hT, hB]

/-! ## 6. Transport of the correction to the zero-reconstructed side -/

/-- **Zero-reconstructed Chebyshev boundary correction.** -/
def zeroReconstructedTChebyshevBoundaryCorrection (m : ℕ) : ℝ :=
  zeroReconstructedSignedContribution 0
    + (zerosPrimePosition 0 : ℝ)
    - Real.log (zerosPrimePosition m)

theorem zeroReconstructedTChebyshevBoundaryCorrection_eq (m : ℕ) :
    zeroReconstructedTChebyshevBoundaryCorrection m = TChebyshevBoundaryCorrection m := by
  unfold zeroReconstructedTChebyshevBoundaryCorrection TChebyshevBoundaryCorrection
  rw [zero_reconstructed_signed_contribution_eq_aT 0,
      zeros_prime_positions_eq_prime_positions 0, zeros_prime_positions_eq_prime_positions m]
  unfold aT
  ring

theorem zeroReconstructedCorrectedTAtPrime_eq_mode_add_correction (m : ℕ) :
    zeroReconstructedCorrectedTAtPrime m
      = zeroReconstructedTmode m + zeroReconstructedTChebyshevBoundaryCorrection m := by
  unfold zeroReconstructedCorrectedTAtPrime zeroReconstructedTChebyshevBoundaryCorrection
  ring

/-! ## 7. Analytic audit: quantitative bound on the correction

The exact-vanishing route (a projected channel of the correction identically zero at
every nontrivial zeta zero) was audited against the currently-formalized Perron/Mellin
assets and is NOT derivable from them: no theorem in this repository identifies a
residue/projection of the constant-plus-logarithmic correction term at a nontrivial zeta
zero. No `boundaryCorrectionProjectedChannel := 0` stub is introduced. Instead, a positive
quantitative bound is proved, with an explicit constant. -/

/-- **Quantitative bound on the Chebyshev boundary correction, with an explicit
constant.** No exact-vanishing claim, no simulated definitional zero. -/
theorem TChebyshevBoundaryCorrection_abs_le_log (m : ℕ) :
    |TChebyshevBoundaryCorrection m| ≤ |3 - Real.log 2| + Real.log (p m) := by
  have hg0 : (g 0 : ℝ) = 1 := by
    have h := g_eq_gnat_cast 0
    rw [gnat_zero] at h
    exact_mod_cast h
  have hp0 : (p 0 : ℝ) = 2 := by exact_mod_cast p_zero
  have hlog_nonneg : 0 ≤ Real.log (p m) := by
    apply Real.log_nonneg
    have h2 : (2 : ℝ) ≤ (p m : ℝ) := two_le_p_real m
    linarith
  unfold TChebyshevBoundaryCorrection
  rw [hg0, hp0]
  have h1 := le_abs_self (3 - Real.log 2)
  have h2 := neg_abs_le (3 - Real.log 2)
  rw [abs_le]
  constructor <;> linarith [h1, h2, hlog_nonneg]

end RhGap
