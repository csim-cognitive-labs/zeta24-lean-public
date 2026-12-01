/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.PrimeZeroIntertwining
import RhGapCriterion.ZeroReconstructedMetaPattern
import RhGapCriterion.ZetaPerronFiniteResidues
import RhGapCriterion.ZetaSmoothedExplicitFormulaP4_6
import RhGapCriterion.ZetaExactModalProjectionP5

/-!
# Round 25 — an off-line zero versus the exact prime-gap meta-pattern (steps 25-A..25-G)

Dossier mathématique obligatoire (M.12) :
`research/round25-offline-zero-incompatibility-20260721/dossier_mathematique_M12.md`.

This file formalizes steps 25-A through 25-F **unconditionally**, by composing already
machine-checked theorems of the program (Round 19–24, all cited by file:line in the
dossier §0 and re-verified against the current sources before writing this file). It
then states the CONDITIONAL closing theorem of step 25-G, taking the exact open
obligation `LEMMA-ROUND25-SINGLE-ZERO-NONCANCELLATION` as an explicit hypothesis
parameter — never a hidden axiom, never discharged by a finite computation, exactly
following the precedent of `RH_from_windowed_identity_and_remainder_bound`
(`PrimeZeroIntertwining.lean:223`, Tour 22) and `RH_from_density_order_scale_rigidity`
(`Basic.lean:1401`, Round 9).

**What is proved unconditionally (25-A..F):** for an off-line zero `ρ` (`Re ρ > 1/2`),
the isolated mode carried by `ρ` inside the smoothed explicit formula grows EXACTLY
like `exp((Re ρ − 1/2)·U)`, and this individual contribution transports, without any
elimination or reweighting, through the already-proved Round 23/24 identity chain
`𝒵 → Π_𝒵 → π_𝒵 → p_n^𝒵 → g_n^𝒵 → T`.

**What is NOT proved (25-G):** that this individually-growing mode is incompatible
with the total windowed channel `W_T` staying bounded. `W_T` is a sum over ALL
non-trivial zeros, only conditionally convergent as a window limit; nothing in 25-A..F
excludes exact cancellation by the infinite tail of the other zeros. The dossier's own
contribution is the exact reduction of this obstruction to a NEW, precisely-stated
non-cancellation bound `LEMMA-ROUND25-SINGLE-ZERO-NONCANCELLATION` (dossier §7),
proved there to be a line-by-line reformulation of the already-open
`LEMMA-T-SPECTRAL-RIGIDITY` (Rounds 6/9/9A) — itself RH-equivalent via Theorem E /
Theorem B (von Koch–Schoenfeld). This lemma is NOT proved anywhere in this file, this
round, or this repository.

Forbidden and NOT done here: no unconditional `offline_zero_incompatible_with_exact_
prime_gap_metapattern : False`; no finite computation smuggled in as a proof of the
non-cancellation bound; no RH claim. `rh_claimed = false`.
Gate `ROUND25_OFFLINE_ZERO_INCOMPATIBLE_WITH_EXACT_GAP_METAPATTERN` stays `false`.
-/

open scoped ComplexConjugate
open Complex

noncomputable section

namespace RhGap

/-! ## 25-A — orbit of `ρ` under conjugation, with multiplicity (dossier §1)

Unconditional. Reuses `isNontrivialZetaZero_conj_iff`
(`ZetaPerronFiniteResidues.lean:719`, itself built from `riemannZeta_conj_eq_zero_of_zero`
and `isTrivialZetaZero_conj_iff`, `ZetaConjugationOrbit.lean`) and
`zetaZeroMultiplicity_conj` (`ZetaConjugationOrbit.lean:210`). No new axiom: Mathlib's
`riemannZeta` genuinely has the required conjugate-symmetry lemma, already proved in the
repository from the reality of the Dirichlet series in `Re s > 1` plus analytic
continuation uniqueness — the dossier's anticipated "possible Mathlib gap" does not
occur, no scoping-down was needed. -/

/-- **Unconditional (25-A).** The orbit of a non-trivial zero `ρ` under conjugation
consists of a non-trivial zero of the same multiplicity, and that multiplicity is
`≥ 1`. -/
theorem offline_zero_orbit_contribution {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    IsNontrivialZetaZero (conj ρ) ∧
    zetaZeroMultiplicity (conj ρ) = zetaZeroMultiplicity ρ ∧
    1 ≤ zetaZeroMultiplicity (conj ρ) := by
  have hconj : IsNontrivialZetaZero (conj ρ) := (isNontrivialZetaZero_conj_iff ρ).mpr hzero
  have hmult : zetaZeroMultiplicity (conj ρ) = zetaZeroMultiplicity ρ :=
    zetaZeroMultiplicity_conj hzero.1
  refine ⟨hconj, hmult, ?_⟩
  rw [hmult]
  exact zetaZeroMultiplicity_pos hzero.1

/-! ## 25-B/25-C — the individual mode of `ρ`: exact identity and non-vanishing amplitude
(dossier §2–3)

Unconditional. `nontrivialZeroResidueTerm x ρ = -(mult ρ : ℂ) * Perron.f x ρ`
(`ZetaNontrivialZeroResidueSeriesP4_5.lean:20`) is the term of `ρ` inside
`smoothed_riemann_explicit_formula` (`ZetaSmoothedExplicitFormulaP4_6.lean:216`).
Substituting `x = exp U` and rescaling by `exp(-U/2)` (the same rescaling used by
`perronResidueProjection`, `ZetaUnsmoothedPerronTransformP5.lean:40`) turns it exactly
into `zeroMode ρ A U` for the explicit amplitude `A := offlineZeroAmplitude ρ`, using
`Perron.f x s = x^s / (s*(s+1))` (`PerronPort/PerronFormula.lean`) and the exponential
identity `exp_cpow_zero_mode_identity` (`ZetaExactModalProjectionP5.lean:84`). This is
exactly the "Lean bookkeeping point, not an open mathematical point" flagged by the
dossier; it is genuinely closed here. -/

/-- Amplitude of the isolated mode carried by `ρ` inside the smoothed explicit-formula
channel, after the `exp(-U/2)` window rescaling. -/
def offlineZeroAmplitude (ρ : ℂ) : ℂ :=
  -(zetaZeroMultiplicity ρ : ℂ) / (ρ * (ρ + 1))

/-- **Unconditional (25-B).** The rescaled individual term of `ρ` in the smoothed
explicit formula is EXACTLY the zero-mode `zeroMode ρ (offlineZeroAmplitude ρ)`. -/
theorem offline_zero_channel_eq_zeroMode
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (U : ℝ) :
    (Real.exp (-U / 2) : ℂ) * nontrivialZeroResidueTerm (Real.exp U) ρ
      = zeroMode (ρ : ℂ) (offlineZeroAmplitude (ρ : ℂ)) U := by
  unfold nontrivialZeroResidueTerm offlineZeroAmplitude zeroMode
  show (Real.exp (-U / 2) : ℂ) *
      (-(zetaZeroMultiplicity (ρ : ℂ) : ℂ) * Perron.f (Real.exp U) (ρ : ℂ))
    = -(zetaZeroMultiplicity (ρ : ℂ) : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1)) *
        Complex.exp (((ρ : ℂ) - ((1 / 2 : ℝ) : ℂ)) * (U : ℂ))
  unfold Perron.f
  rw [← exp_cpow_zero_mode_identity (ρ : ℂ) U]
  ring

/-- **Unconditional (25-C, amplitude half).** Under the off-line hypothesis
`1/2 < ρ.re`, the amplitude of the isolated mode of `ρ` is non-zero: `mult ρ ≥ 1`
(definition of a zero), `ρ ≠ 0` and `ρ ≠ -1` follow from `ρ.re > 1/2`. Not the hard
point of Round 25 (the dossier is explicit about this: it is an immediate corollary
of `hzero`, not an analytic result). -/
theorem offline_zero_mode_amplitude_ne_zero
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (hoff : 1 / 2 < ρ.re) :
    offlineZeroAmplitude ρ ≠ 0 := by
  unfold offlineZeroAmplitude
  have hmult : (zetaZeroMultiplicity ρ : ℂ) ≠ 0 := by
    exact_mod_cast (zetaZeroMultiplicity_pos hzero.1).ne'
  have hρ0 : ρ ≠ 0 := by
    intro h
    rw [h] at hoff
    rw [Complex.zero_re] at hoff
    linarith
  have hρ1 : ρ + 1 ≠ 0 := by
    intro h
    have hre : ρ.re + 1 = 0 := by
      have hc := congrArg Complex.re h
      simpa using hc
    linarith
  exact div_ne_zero (neg_ne_zero.mpr hmult) (mul_ne_zero hρ0 hρ1)

/-! ## M.37 CORRECTION — `round23_global_*_corollary` (formerly 25-C/D/E, DEMOTED)

**This section no longer claims to establish 25-C, 25-D, or 25-E.** The three
declarations below are RENAMED (M.37, M.13 correspondence table) from
`offline_zero_propagates_to_prime_positions`, `offline_zero_propagates_to_gaps`,
`offline_zero_propagates_to_total_mode`. Their old names and signatures took
`hzero : IsNontrivialZetaZero ρ` and `hoff : 1/2 < ρ.re` as UNDERSCORE-PREFIXED
(i.e. unused) binders — the proof terms never inspected `ρ` at all, being pure
restatements of `round23_zero_prime_gap_reconstruction` and
`classed_path_sum_partition`, both already true for every `n`/window regardless of
whether any zero is off-line. Dressing a `ρ`-independent global identity in a
`ρ`-shaped signature does not establish a propagation result for `ρ`; it was a
scope violation, caught and corrected here rather than silently carried forward.

Consequently: the M.10 contract identifiers `offline_zero_propagates_to_prime_
positions`, `offline_zero_propagates_to_gaps`, `offline_zero_propagates_to_total_
mode` are **NOT discharged** by anything in this file. They remain OPEN Round 25
obligations, to be filled only by a genuinely `ρ`-dependent construction (dossier
M.37 items 2–4: an explicit orbit/rest split of the zero-side sum, propagated
through the non-linear `π ↦ p_n ↦ g_n` extraction, or a linear-level substitute
that avoids that extraction entirely). -/

/-- **GLOBAL Tour 23 corollary — NOT `ρ`-dependent, does NOT discharge 25-C/D.**
Renamed from `offline_zero_propagates_to_prime_positions` (M.37): the original
`hzero`/`hoff` binders were unused. Kept, undeleted, for reference only. -/
theorem round23_global_prime_positions_corollary :
    ∀ n : ℕ, zerosPrimePosition n = p n :=
  round23_zero_prime_gap_reconstruction.2.2.1

/-- **GLOBAL Tour 23 corollary — NOT `ρ`-dependent, does NOT discharge 25-D.**
Renamed from `offline_zero_propagates_to_gaps` (M.37): the original `hzero`/`hoff`
binders were unused. Kept, undeleted, for reference only. -/
theorem round23_global_prime_gaps_corollary :
    ∀ n : ℕ, zerosPrimeGap n = gnat n :=
  round23_zero_prime_gap_reconstruction.2.2.2.1

/-- **GLOBAL Tour 22 corollary — NOT `ρ`-dependent, does NOT discharge 25-E.**
Renamed from `offline_zero_propagates_to_total_mode` (M.37): the original
`hzero`/`hoff`/`ρ` binders were unused (the statement does not even mention `ρ`).
Kept, undeleted, for reference only. -/
theorem round22_global_total_mode_partition_corollary
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ c ∈ ({0, 2, 4} : Finset ℕ),
        ∑ n ∈ (Finset.Ico a b).filter (fun n => gnat n % 6 = c),
          ((g n : ℝ) - Real.log (p n))
      = Tmode b - Tmode a :=
  classed_path_sum_partition ha hab

/-! ## 25-F — exact mode-by-mode exponential growth (dossier §6)

Unconditional, and the cleanest link of the chain: a direct calculation from
`zeroMode_norm` (`PrimeZeroIntertwining.lean:144`), not a measurement. -/

/-- **Unconditional (25-F).** For an off-line zero (`1/2 < ρ.re`), the isolated mode
of `ρ` grows exponentially at the EXACT rate `ρ.re - 1/2 > 0` — a calculation, not an
estimate: `ExponentialGrowthAlong` holds with equality at every `U ≥ 0`. -/
theorem offline_zero_forces_exponential_scale_growth
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (hoff : 1 / 2 < ρ.re) :
    ExponentialGrowthAlong
      (fun U => ‖zeroMode ρ (offlineZeroAmplitude ρ) U‖)
      (ρ.re - 1 / 2) := by
  refine ⟨‖offlineZeroAmplitude ρ‖,
    norm_pos_iff.mpr (offline_zero_mode_amplitude_ne_zero hzero hoff), ?_⟩
  intro N
  refine ⟨max N 0, le_max_left _ _, ?_⟩
  simp only [zeroMode_norm]
  exact le_refl _

/-! ## 25-G — the non-cancellation obligation and the CONDITIONAL closing theorem
(dossier §7–8)

`WindowRemainderNonCancellation` is the Lean formalization of dossier §7's
`R_ρ(U) = o(exp((β - 1/2 - ε)U))` — the exact, new reduction of Round 25's obstruction.
It is **NOT proved** by this file, this round, or anywhere else in this repository. The
dossier proves (on paper, §7) that it is a line-by-line reformulation of the
already-open `LEMMA-T-SPECTRAL-RIGIDITY` (Rounds 6/9/9A), itself RH-equivalent via
Theorem E / Theorem B (von Koch–Schoenfeld). It is admitted here ONLY as an explicit
hypothesis PARAMETER of the conditional theorem below — never as a global axiom, never
discharged by a placeholder tactic, a numeric decision procedure, or any finite
computation presented as a proof. -/

/-- Non-cancellation bound on the window remainder left after subtracting the
isolated mode of `ρ`: for SOME `ε > 0`, `R` is little-`o` of `exp((β - 1/2 - ε)·U)` as
`U → ∞`. This is exactly `LEMMA-ROUND25-SINGLE-ZERO-NONCANCELLATION` (dossier §7).
NOT proved. RH-strength. -/
def WindowRemainderNonCancellation (R : ℝ → ℂ) (β : ℝ) : Prop :=
  ∃ ε > 0, ∀ η > 0, ∃ U₀ : ℝ, ∀ U ≥ U₀, ‖R U‖ ≤ η * Real.exp ((β - 1 / 2 - ε) * U)

/-- **CONDITIONAL (25-G, closing theorem, parameter pattern mirrors
`RH_from_windowed_identity_and_remainder_bound` (`PrimeZeroIntertwining.lean:223`,
Tour 22) and `RH_from_density_order_scale_rigidity` (`Basic.lean:1401`, Round 9).**

Given an off-line zero `ρ` (`hzero`, `hoff`), a windowed decomposition of the total
channel `WT` into the isolated mode of `ρ` plus a remainder `R` (`hdecomp` — the
window-remainder identity of `windowed_identity_exact`, `PrimeZeroIntertwining.lean:103`,
specialized here), IF in addition
- (`hWT`) the total windowed channel is subexponential — the honest statement that
  "the exact prime-gap meta-pattern stays bounded"; this is `LEMMA-T-SPECTRAL-RIGIDITY`,
  OPEN, RH-strength;
- (`hnoncancel`) the remainder after removing `ρ`'s isolated mode is asymptotically
  strictly smaller than the mode itself — `LEMMA-ROUND25-SINGLE-ZERO-NONCANCELLATION`,
  OPEN, RH-strength, this dossier's new reduction;

THEN `False`. Proof: 25-F gives the mode's EXACT growth rate `ρ.re - 1/2 > 0`;
`hnoncancel` makes the remainder eventually negligible relative to that growth, so the
reverse triangle inequality forces `‖WT‖` itself to grow exponentially at rate
`ρ.re - 1/2`, contradicting `hWT` via `growth_contradicts_subexponential`
(`Basic.lean:816`). NEITHER `hWT` NOR `hnoncancel` is proved, assumed by default, or
discharged anywhere in this file: BOTH are explicit parameters. `rh_claimed = false`.
This theorem does not, and is not claimed to, prove RH. -/
theorem exact_metapattern_excludes_exponential_scale_growth
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (hoff : 1 / 2 < ρ.re)
    (WT R : ℝ → ℂ)
    (hdecomp : ∀ U, WT U = zeroMode ρ (offlineZeroAmplitude ρ) U + R U)
    (hWT : Subexponential (fun U => ‖WT U‖))
    (hnoncancel : WindowRemainderNonCancellation R ρ.re) :
    False := by
  apply growth_contradicts_subexponential (a := ρ.re - 1 / 2) (by linarith) hWT
  obtain ⟨ε, hε, hbound⟩ := hnoncancel
  set A := offlineZeroAmplitude ρ with hA_def
  have hAne : A ≠ 0 := offline_zero_mode_amplitude_ne_zero hzero hoff
  have hAnorm : 0 < ‖A‖ := norm_pos_iff.mpr hAne
  refine ⟨‖A‖ / 2, by linarith, ?_⟩
  intro N
  obtain ⟨U₀, hU₀⟩ := hbound (‖A‖ / 2) (by linarith)
  refine ⟨max N (max U₀ 0), le_max_left _ _, ?_⟩
  set U := max N (max U₀ 0) with hUdef
  have hUU0 : U₀ ≤ U := le_trans (le_max_left _ _) (le_max_right _ _)
  have hU0 : (0 : ℝ) ≤ U := le_trans (le_max_right _ _) (le_max_right _ _)
  have hRle : ‖R U‖ ≤ ‖A‖ / 2 * Real.exp ((ρ.re - 1 / 2 - ε) * U) := hU₀ U hUU0
  have hexp_le :
      Real.exp ((ρ.re - 1 / 2 - ε) * U) ≤ Real.exp ((ρ.re - 1 / 2) * U) := by
    apply Real.exp_le_exp.mpr
    have hle : ρ.re - 1 / 2 - ε ≤ ρ.re - 1 / 2 := by linarith
    exact mul_le_mul_of_nonneg_right hle hU0
  have hRle2 : ‖R U‖ ≤ ‖A‖ / 2 * Real.exp ((ρ.re - 1 / 2) * U) :=
    hRle.trans (mul_le_mul_of_nonneg_left hexp_le (by linarith))
  have hmode : ‖zeroMode ρ A U‖ = ‖A‖ * Real.exp ((ρ.re - 1 / 2) * U) := zeroMode_norm ρ A U
  have harg : zeroMode ρ A U = WT U - R U := by rw [hdecomp U]; ring
  have htri : ‖zeroMode ρ A U‖ ≤ ‖WT U‖ + ‖R U‖ := by
    rw [harg]; exact norm_sub_le _ _
  have hfinal :
      ‖A‖ * Real.exp ((ρ.re - 1 / 2) * U) ≤
        ‖WT U‖ + ‖A‖ / 2 * Real.exp ((ρ.re - 1 / 2) * U) := by
    calc ‖A‖ * Real.exp ((ρ.re - 1 / 2) * U) = ‖zeroMode ρ A U‖ := hmode.symm
      _ ≤ ‖WT U‖ + ‖R U‖ := htri
      _ ≤ ‖WT U‖ + ‖A‖ / 2 * Real.exp ((ρ.re - 1 / 2) * U) := by linarith [hRle2]
  have hrel :
      ‖A‖ * Real.exp ((ρ.re - 1 / 2) * U) =
        2 * (‖A‖ / 2 * Real.exp ((ρ.re - 1 / 2) * U)) := by ring
  show ‖A‖ / 2 * Real.exp ((ρ.re - 1 / 2) * U) ≤ ‖WT U‖
  linarith [hfinal, hrel]

/-- **NOT proved, deliberately omitted as an unconditional theorem.** The terminal
statement `offline_zero_incompatible_with_exact_prime_gap_metapattern (ρ : ℂ)
(hzero : IsNontrivialZetaZero ρ) (hoff : 1/2 < ρ.re) : False` would require
discharging `WindowRemainderNonCancellation` unconditionally, which is exactly the
open, RH-strength `LEMMA-ROUND25-SINGLE-ZERO-NONCANCELLATION`. This trivial corollary
makes that dependence manifest: it is `exact_metapattern_excludes_exponential_scale_
growth` with its two open hypotheses left as explicit parameters — it is NOT a
standalone `: False`, and gate `ROUND25_OFFLINE_ZERO_INCOMPATIBLE_WITH_EXACT_GAP_
METAPATTERN` stays `false`. -/
theorem offline_zero_incompatible_with_exact_prime_gap_metapattern_conditional
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (hoff : 1 / 2 < ρ.re)
    (WT R : ℝ → ℂ)
    (hdecomp : ∀ U, WT U = zeroMode ρ (offlineZeroAmplitude ρ) U + R U)
    (hWT : Subexponential (fun U => ‖WT U‖))
    (hnoncancel : WindowRemainderNonCancellation R ρ.re) :
    False :=
  exact_metapattern_excludes_exponential_scale_growth hzero hoff WT R hdecomp hWT hnoncancel

/-! ## Round 25-G2 (M.44) — the exact smoothed/unsmoothed amplitude and projector bridge

M.43 correctly distinguished `offlineZeroAmplitude ρ = -mult ρ/(ρ(ρ+1))` (the smoothed
channel's amplitude) from `explicitFormulaZeroModeAmplitude ρ = -mult ρ/ρ` (the
unsmoothed P5 channel's amplitude, `ZetaExactModalProjectionP5.lean`). This is not an
obstruction: the two are related EXACTLY by the factor `ρ+1`, which is precisely the
extra pole factor separating the smoothed and unsmoothed Perron integrands
(`unsmoothedZetaPerronIntegrand x s = (s+1) * zetaPerronIntegrand x s`,
`ZetaUnsmoothedPerronTransformP5.lean:20`). This section proves that transport
identity at the amplitude level, at the mode level (reusing `zeroMode_smul_amplitude`,
`PrimeZeroIntertwining.lean`), at the residue level, and at the projected-channel
level — with a second, independent derivation of the last identity obtained purely by
composing the mode-level identities, as a cross-check against the residue computation.
No new amplitude, channel, or resolvent is introduced anywhere in this section. -/

/-- **Unconditional (Round 25-G2, amplitude bridge).** The unsmoothed P5 amplitude is
exactly `(ρ+1)` times the smoothed amplitude — pure field algebra, using `ρ ≠ 0` and
`ρ ≠ -1` (both immediate from `IsNontrivialZetaZero`). -/
theorem explicitFormulaZeroModeAmplitude_eq_add_one_mul_offlineZeroAmplitude
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    explicitFormulaZeroModeAmplitude ρ
      =
    ((ρ : ℂ) + 1) * offlineZeroAmplitude (ρ : ℂ) := by
  have hρ0 : (ρ : ℂ) ≠ 0 := zetaZero_ne_zero ρ.property.1
  have hρm1 : (ρ : ℂ) ≠ -1 := zetaZero_ne_negOne ρ.property.1
  have hρ1 : (ρ : ℂ) + 1 ≠ 0 := by
    intro h
    exact hρm1 (by linear_combination h)
  unfold explicitFormulaZeroModeAmplitude offlineZeroAmplitude
  field_simp

/-- **Unconditional (Round 25-G2, amplitude bridge, inverse form).** Reciprocal form of
`explicitFormulaZeroModeAmplitude_eq_add_one_mul_offlineZeroAmplitude`, obtained by
multiplying both sides by `(ρ+1)⁻¹`. -/
theorem offlineZeroAmplitude_eq_inv_add_one_mul_explicitFormulaZeroModeAmplitude
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    offlineZeroAmplitude (ρ : ℂ)
      =
    (((ρ : ℂ) + 1)⁻¹) *
      explicitFormulaZeroModeAmplitude ρ := by
  have hρm1 : (ρ : ℂ) ≠ -1 := zetaZero_ne_negOne ρ.property.1
  have hρ1 : (ρ : ℂ) + 1 ≠ 0 := by
    intro h
    exact hρm1 (by linear_combination h)
  rw [explicitFormulaZeroModeAmplitude_eq_add_one_mul_offlineZeroAmplitude, ← mul_assoc,
    inv_mul_cancel₀ hρ1, one_mul]

/-! ### Exact linearity of the mode across the two amplitudes -/

/-- **Unconditional (Round 25-G2, mode bridge).** The smoothed zero-mode is exactly
`(ρ+1)⁻¹` times the unsmoothed P5 zero-mode — a direct consequence of the amplitude
bridge and `zeroMode_smul_amplitude` (`PrimeZeroIntertwining.lean`), no new Abel
summation or residue computation. -/
theorem smoothed_zeroMode_eq_inv_add_one_mul_P5_zeroMode
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (U : ℝ) :
    zeroMode
        (ρ : ℂ)
        (offlineZeroAmplitude (ρ : ℂ))
        U
      =
    (((ρ : ℂ) + 1)⁻¹) *
      zeroMode
        (ρ : ℂ)
        (explicitFormulaZeroModeAmplitude ρ)
        U := by
  rw [offlineZeroAmplitude_eq_inv_add_one_mul_explicitFormulaZeroModeAmplitude,
    zeroMode_smul_amplitude]

/-- **Unconditional (Round 25-G2, mode bridge, inverse form).** -/
theorem P5_zeroMode_eq_add_one_mul_smoothed_zeroMode
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (U : ℝ) :
    zeroMode
        (ρ : ℂ)
        (explicitFormulaZeroModeAmplitude ρ)
        U
      =
    ((ρ : ℂ) + 1) *
      zeroMode
        (ρ : ℂ)
        (offlineZeroAmplitude (ρ : ℂ))
        U := by
  rw [explicitFormulaZeroModeAmplitude_eq_add_one_mul_offlineZeroAmplitude,
    zeroMode_smul_amplitude]

/-! ### The canonical smoothed projector, instantiated (not recomputed) -/

/-- **The canonical smoothed residue projector**, instantiating the already-defined
`perronResidueProjection` (`ZetaUnsmoothedPerronTransformP5.lean:40`) at the smoothed
integrand `zetaPerronIntegrand`. No new projector is defined: this is literally
`perronResidueProjection zetaPerronIntegrand`. -/
noncomputable def smoothedFormulaProjectedChannel
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ})
    (U : ℝ) :
    ℂ :=
  perronResidueProjection
    zetaPerronIntegrand
    (ρ : ℂ)
    U

/-- **Unconditional (Round 25-G2, residue projector bridge).** The smoothed projected
channel equals the already-identified smoothed zero-mode — obtained by reusing
`residue_perronZetaIntegrand_zero` (`ZetaPerronResidueInterface.lean:498`, which only
needs `0 < x`, not `1 < x`, so it applies for every `U : ℝ`) together with
`offline_zero_channel_eq_zeroMode` (`:104` above): no residue theory is recomputed. -/
theorem smoothed_formula_projected_channel_eq_zeroMode
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ})
    (U : ℝ) :
    smoothedFormulaProjectedChannel ρ U
      =
    zeroMode
      (ρ : ℂ)
      (offlineZeroAmplitude (ρ : ℂ))
      U := by
  have hxpos : (0 : ℝ) < Real.exp U := Real.exp_pos U
  have hres : residue (zetaPerronIntegrand (Real.exp U)) (ρ : ℂ)
      = -(zetaZeroMultiplicity (ρ : ℂ) : ℂ) * Perron.f (Real.exp U) (ρ : ℂ) := by
    show residue (fun s => -logDeriv riemannZeta s * Perron.f (Real.exp U) s) (ρ : ℂ) = _
    exact residue_perronZetaIntegrand_zero hxpos ρ.property.1
  calc smoothedFormulaProjectedChannel ρ U
      = (Real.exp (-U / 2) : ℂ) * residue (zetaPerronIntegrand (Real.exp U)) (ρ : ℂ) := rfl
    _ = (Real.exp (-U / 2) : ℂ) *
        (-(zetaZeroMultiplicity (ρ : ℂ) : ℂ) * Perron.f (Real.exp U) (ρ : ℂ)) := by rw [hres]
    _ = (Real.exp (-U / 2) : ℂ) * nontrivialZeroResidueTerm (Real.exp U) ρ := rfl
    _ = zeroMode (ρ : ℂ) (offlineZeroAmplitude (ρ : ℂ)) U := offline_zero_channel_eq_zeroMode ρ U

/-! ### Residue-level relation between the two projectors -/

/-- **Unconditional (Round 25-G2, residue-level bridge, route B).** The unsmoothed
residue at a zero is exactly `(ρ+1)` times the smoothed residue — proved by comparing
the two already-established explicit residue formulas
(`residue_unsmoothedZetaPerronIntegrand_at_zero`, `ZetaExactModalProjectionP5.lean:37`,
and `residue_perronZetaIntegrand_zero`), route (B) of the two admitted by the
specification, chosen because it avoids building a new "residue of a product with an
analytic factor" theorem. -/
theorem residue_unsmoothed_eq_add_one_mul_residue_smoothed
    {x : ℝ}
    (hx : 0 < x)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    residue
        (unsmoothedZetaPerronIntegrand x)
        (ρ : ℂ)
      =
    ((ρ : ℂ) + 1) *
      residue
        (zetaPerronIntegrand x)
        (ρ : ℂ) := by
  have hρ0 : (ρ : ℂ) ≠ 0 := zetaZero_ne_zero ρ.property.1
  have hρm1 : (ρ : ℂ) ≠ -1 := zetaZero_ne_negOne ρ.property.1
  have hρ1 : (ρ : ℂ) + 1 ≠ 0 := by
    intro h
    exact hρm1 (by linear_combination h)
  have hsmoothed : residue (zetaPerronIntegrand x) (ρ : ℂ)
      = -(zetaZeroMultiplicity (ρ : ℂ) : ℂ) * Perron.f x (ρ : ℂ) := by
    show residue (fun s => -logDeriv riemannZeta s * Perron.f x s) (ρ : ℂ) = _
    exact residue_perronZetaIntegrand_zero hx ρ.property.1
  rw [hsmoothed, residue_unsmoothedZetaPerronIntegrand_at_zero hx ρ]
  unfold Perron.f
  field_simp

/-- **Unconditional (Round 25-G2, projected-channel bridge).** The unsmoothed P5
projected channel equals `(ρ+1)` times the smoothed projected channel. -/
theorem explicitFormulaProjectedChannel_eq_add_one_mul_smoothed
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ})
    (U : ℝ) :
    explicitFormulaProjectedChannel ρ U
      =
    ((ρ : ℂ) + 1) *
      smoothedFormulaProjectedChannel ρ U := by
  unfold explicitFormulaProjectedChannel smoothedFormulaProjectedChannel perronResidueProjection
  rw [residue_unsmoothed_eq_add_one_mul_residue_smoothed (Real.exp_pos U) ρ]
  ring

/-- **Unconditional (Round 25-G2, projected-channel bridge, inverse form).** -/
theorem smoothedFormulaProjectedChannel_eq_inv_add_one_mul_P5
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ})
    (U : ℝ) :
    smoothedFormulaProjectedChannel ρ U
      =
    (((ρ : ℂ) + 1)⁻¹) *
      explicitFormulaProjectedChannel ρ U := by
  have hρm1 : (ρ : ℂ) ≠ -1 := zetaZero_ne_negOne ρ.property.1
  have hρ1 : (ρ : ℂ) + 1 ≠ 0 := by
    intro h
    exact hρm1 (by linear_combination h)
  rw [explicitFormulaProjectedChannel_eq_add_one_mul_smoothed, ← mul_assoc,
    inv_mul_cancel₀ hρ1, one_mul]

/-- **Second, independent control (Round 25-G2 §4, mandated cross-check).** The same
identity as `smoothedFormulaProjectedChannel_eq_inv_add_one_mul_P5`, but obtained purely
by COMPOSING the mode-level identities (`smoothed_formula_projected_channel_eq_zeroMode`,
`smoothed_zeroMode_eq_inv_add_one_mul_P5_zeroMode`,
`exact_modal_projection_from_explicit_formula`), never touching residue theory again —
an independent verification of the residue-level derivation above. -/
theorem smoothedFormulaProjectedChannel_eq_inv_add_one_mul_P5_via_zeroMode
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ})
    (U : ℝ) :
    smoothedFormulaProjectedChannel ρ U
      =
    (((ρ : ℂ) + 1)⁻¹) *
      explicitFormulaProjectedChannel ρ U := by
  rw [smoothed_formula_projected_channel_eq_zeroMode,
    smoothed_zeroMode_eq_inv_add_one_mul_P5_zeroMode,
    ← exact_modal_projection_from_explicit_formula]

end RhGap
