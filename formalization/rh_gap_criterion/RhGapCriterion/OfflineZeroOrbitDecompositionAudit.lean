/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.OfflineZeroOrbitDecomposition

/-!
# Axiom audit for Round 25 M.37 items 2–5 (orbit/rest decomposition, zero-channel)

All unconditional declarations below must depend only on the standard axiom set
`[propext, Classical.choice, Quot.sound]`. `offline_zero_channel_incompatible_
conditional` additionally depends on its own explicit hypothesis parameters (`hWT`,
`hnoncancel`) — function arguments, not global axioms, so they do NOT appear in
`#print axioms` output; this file verifies no OTHER, unlisted axiom sneaks in either.
-/

-- M.37 item 2: orbit/rest decomposition (core tsum split, Π_𝒵 propagation, Möbius reduction).
#print axioms RhGap.offline_zero_orbit_rest_tsum_decomposition
#print axioms RhGap.offline_zero_Pi_orbit_rest_decomposition
#print axioms RhGap.offlineZeroOrbitFinset_sum_of_im_ne_zero
#print axioms RhGap.zerosPrimeCountReal_orbit_rest_of_weighted_split

-- M.37 item 3 (option B) / item 4: zero-channel, real 25-E, hdecomp proved.
#print axioms RhGap.offline_zero_channel_decomposition
#print axioms RhGap.offline_zero_channel_decomposition_instantiates_hdecomp
#print axioms RhGap.offline_zero_channel_orbit_rest_expansion_of_im_ne_zero

-- Conditional (concrete 25-G instantiation) — depends on explicit hypothesis parameters only.
#print axioms RhGap.offline_zero_channel_incompatible_conditional

-- M.39 Obligation A: Abel/Möbius propagation of the orbit/rest split (unconditional).
#print axioms RhGap.intervalIntegrable_kernel_mul_floor_comp
#print axioms RhGap.offline_zero_primitive_orbit_rest_decomposition
#print axioms RhGap.offline_zero_psi_recovered_orbit_rest_decomposition
#print axioms RhGap.offline_zero_weighted_count_orbit_rest_decomposition
#print axioms RhGap.offline_zero_prime_count_orbit_rest_decomposition

-- M.39 Obligation B: orbit quadratic-energy exact growth law (unconditional).
#print axioms RhGap.offlineZeroAmplitude_conj
#print axioms RhGap.offlineZeroAmplitude_conj_norm
#print axioms RhGap.offline_zero_orbit_energy_eq
#print axioms RhGap.offline_zero_orbit_energy_pos
#print axioms RhGap.offline_zero_orbit_mode_eq_orbit_finset_sum_of_im_ne_zero

-- Round 25-G2 (M.44): energy bridge between the smoothed and unsmoothed P5
-- normalizations. Both unconditional.
#print axioms RhGap.smoothed_zeroMode_norm_sq_eq_P5_norm_sq_div
#print axioms RhGap.offlineOrbitEnergy_eq_weighted_P5_projection_energy

-- M.40 Part II: zeroChannel = rescaled non-trivial-zero part of smoothedVonMangoldtSum.
#print axioms RhGap.zeroChannel_eq_rescaled_nontrivial_zero_part_of_smoothedVonMangoldtSum

-- M.40 Part IV: exact quadratic-energy decomposition of zeroChannel (coercive
-- separation test), generic case rho.im ≠ 0.
#print axioms RhGap.offline_zero_channel_eq_orbit_mode_add_rest_mode_of_im_ne_zero
#print axioms RhGap.offline_zero_channel_norm_sq_decomposition_of_im_ne_zero
#print axioms RhGap.offlineZeroChannelCrossTerm_abs_le
