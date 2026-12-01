/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.OfflineZeroIncompatibility

/-!
# Axiom audit for Round 25 offline-zero incompatibility chain (steps 25-A..G)

The four genuinely `ρ`-dependent unconditional declarations (25-A, 25-B/C-amplitude,
25-F) and the three `ρ`-independent M.37 global corollaries must all depend only on
the standard axiom set `[propext, Classical.choice, Quot.sound]`. The two conditional
declarations (25-G closing theorem and its trivial corollary) additionally depend on
their own explicit hypothesis parameters (`hWT`, `hnoncancel`) — these are function
arguments, not global axioms, and therefore do NOT appear in `#print axioms` output;
this file verifies that no OTHER, unlisted axiom sneaks in either.
-/

-- Unconditional and ρ-dependent (25-A, 25-B/C-amplitude, 25-F)
#print axioms RhGap.offline_zero_orbit_contribution
#print axioms RhGap.offline_zero_channel_eq_zeroMode
#print axioms RhGap.offline_zero_mode_amplitude_ne_zero
#print axioms RhGap.offline_zero_forces_exponential_scale_growth

-- M.37: global corollaries, NOT ρ-dependent, do NOT discharge 25-C/D/E
#print axioms RhGap.round23_global_prime_positions_corollary
#print axioms RhGap.round23_global_prime_gaps_corollary
#print axioms RhGap.round22_global_total_mode_partition_corollary

-- Conditional (25-G) — depends on explicit hypothesis parameters only
#print axioms RhGap.exact_metapattern_excludes_exponential_scale_growth
#print axioms RhGap.offline_zero_incompatible_with_exact_prime_gap_metapattern_conditional

-- Round 25-G2 (M.44): exact smoothed/unsmoothed amplitude, mode, residue, and
-- projected-channel bridge. All unconditional.
#print axioms RhGap.explicitFormulaZeroModeAmplitude_eq_add_one_mul_offlineZeroAmplitude
#print axioms RhGap.offlineZeroAmplitude_eq_inv_add_one_mul_explicitFormulaZeroModeAmplitude
#print axioms RhGap.smoothed_zeroMode_eq_inv_add_one_mul_P5_zeroMode
#print axioms RhGap.P5_zeroMode_eq_add_one_mul_smoothed_zeroMode
#print axioms RhGap.smoothed_formula_projected_channel_eq_zeroMode
#print axioms RhGap.residue_unsmoothed_eq_add_one_mul_residue_smoothed
#print axioms RhGap.explicitFormulaProjectedChannel_eq_add_one_mul_smoothed
#print axioms RhGap.smoothedFormulaProjectedChannel_eq_inv_add_one_mul_P5
#print axioms RhGap.smoothedFormulaProjectedChannel_eq_inv_add_one_mul_P5_via_zeroMode
