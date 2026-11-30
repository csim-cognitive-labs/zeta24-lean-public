/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.OfflineZeroIncompatibility

/-!
# Contract checks for Round 25 offline-zero incompatibility chain (M.12)

Per the M.12 matrix ("Test Lean de contrat") and the M.37 correction: only 25-A, 25-B
(amplitude), and 25-F are genuinely `ρ`-dependent unconditional results — 25-C, 25-D,
25-E are OPEN (M.37 demoted the former `offline_zero_propagates_to_*` declarations to
`ρ`-independent global corollaries, shown below for reference, which do NOT discharge
those steps). The conditional 25-G closing theorem takes
`LEMMA-ROUND25-SINGLE-ZERO-NONCANCELLATION` (`WindowRemainderNonCancellation`) as an
explicit hypothesis. `offline_zero_incompatible_with_exact_prime_gap_metapattern`
(unconditional, `: False` with no hypothesis parameter beyond `hzero`/`hoff`) is
DELIBERATELY ABSENT from this file: it is not proved, and no `example` claiming it
exists.
-/

noncomputable section

namespace RhGap

-- 25-A
example {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    IsNontrivialZetaZero (starRingEnd ℂ ρ) ∧
    zetaZeroMultiplicity (starRingEnd ℂ ρ) = zetaZeroMultiplicity ρ ∧
    1 ≤ zetaZeroMultiplicity (starRingEnd ℂ ρ) :=
  offline_zero_orbit_contribution hzero

-- 25-B
example (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (U : ℝ) :
    (Real.exp (-U / 2) : ℂ) * nontrivialZeroResidueTerm (Real.exp U) ρ
      = zeroMode (ρ : ℂ) (offlineZeroAmplitude (ρ : ℂ)) U :=
  offline_zero_channel_eq_zeroMode ρ U

-- 25-C (amplitude)
example {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (hoff : 1 / 2 < ρ.re) :
    offlineZeroAmplitude ρ ≠ 0 :=
  offline_zero_mode_amplitude_ne_zero hzero hoff

-- M.37: global Tour 22/23 corollaries — NOT ρ-dependent, do NOT discharge 25-C/D/E.
-- (25-C, 25-D, 25-E remain OPEN Round 25 obligations; see OfflineZeroIncompatibility.lean.)
example : ∀ n : ℕ, zerosPrimePosition n = p n :=
  round23_global_prime_positions_corollary

example : ∀ n : ℕ, zerosPrimeGap n = gnat n :=
  round23_global_prime_gaps_corollary

example {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ c ∈ ({0, 2, 4} : Finset ℕ),
        ∑ n ∈ (Finset.Ico a b).filter (fun n => gnat n % 6 = c),
          ((g n : ℝ) - Real.log (p n))
      = Tmode b - Tmode a :=
  round22_global_total_mode_partition_corollary ha hab

-- 25-F
example {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (hoff : 1 / 2 < ρ.re) :
    ExponentialGrowthAlong
      (fun U => ‖zeroMode ρ (offlineZeroAmplitude ρ) U‖)
      (ρ.re - 1 / 2) :=
  offline_zero_forces_exponential_scale_growth hzero hoff

-- 25-G, CONDITIONAL: compiles only with the two open hypotheses as explicit parameters
example {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (hoff : 1 / 2 < ρ.re)
    (WT R : ℝ → ℂ)
    (hdecomp : ∀ U, WT U = zeroMode ρ (offlineZeroAmplitude ρ) U + R U)
    (hWT : Subexponential (fun U => ‖WT U‖))
    (hnoncancel : WindowRemainderNonCancellation R ρ.re) :
    False :=
  exact_metapattern_excludes_exponential_scale_growth hzero hoff WT R hdecomp hWT hnoncancel

end RhGap
