/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26CHTwoLockAlgebra

/-!
# Round 26-CL — monotone defect gate for the Hardy-Z lift lock

This file introduces no new semantic observable.  It uses only the already isolated defect
coordinate `W` abstractly as a nonnegative integer-valued monotone sequence and the existing
identity that the total/line lift discrepancy is `2*W`.

The purpose is twofold:

1. formalize the no-cancellation consequence: once a monotone integer defect is positive, the
   cumulative `2*W` discrepancy has at least linear growth;
2. install an anti-circularity gate: a cumulative bound strictly below that minimal linear slope,
   if merely assumed everywhere, is equivalent to saying that the defect vanishes everywhere.

Therefore a sublinear cumulative-defect estimate is NOT admitted as a new hypothesis.  It could
close the lock only if it is independently derived from an existing zeta/Hardy-Z identity.

No theorem below assumes or proves a zeta-specific bound, `N=N0`, or any critical-line statement.
-/

open Finset

namespace RhGap

/-- Once a monotone nonnegative integer defect is positive at `n0`, every later term is at least
one, hence the cumulative doubled defect over the next `L` cells is at least `2*L`. -/
theorem monotone_positive_defect_forces_linear_cumulative_lower_bound
    (W : ℕ → ℕ) (hmono : Monotone W)
    (n0 L : ℕ) (hpos : 1 ≤ W n0) :
    2 * L ≤ ∑ j ∈ Finset.range L, 2 * W (n0 + j) := by
  calc
    2 * L = ∑ _j ∈ Finset.range L, 2 := by
      simp [Nat.mul_comm]
    _ ≤ ∑ j ∈ Finset.range L, 2 * W (n0 + j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hn : n0 ≤ n0 + j := by omega
      have hw : W n0 ≤ W (n0 + j) := hmono hn
      omega

/-- A strict cumulative upper bound below the unavoidable slope `2` forces the defect at the
starting cell to be zero.  This is a logical gate, not an independently supplied estimate. -/
theorem strict_cumulative_upper_forces_zero_at_start
    (W : ℕ → ℕ) (hmono : Monotone W)
    (n0 L : ℕ)
    (hupper : (∑ j ∈ Finset.range L, 2 * W (n0 + j)) < 2 * L) :
    W n0 = 0 := by
  by_contra hne
  have hpos : 1 ≤ W n0 := by omega
  have hlo :=
    monotone_positive_defect_forces_linear_cumulative_lower_bound
      W hmono n0 L hpos
  omega

/-- **Target-strength gate.**  Under monotonicity, having at every starting point some finite
window whose cumulative doubled defect lies strictly below the minimal positive-defect slope is
equivalent to vanishing of the defect everywhere.

Consequently the right-hand condition may be used only after an independent derivation; assuming
it would merely repackage the desired zero-defect conclusion. -/
theorem strict_cumulative_certificate_iff_zero_defect
    (W : ℕ → ℕ) (hmono : Monotone W) :
    (∀ n, W n = 0) ↔
      (∀ n, ∃ L,
        (∑ j ∈ Finset.range L, 2 * W (n + j)) < 2 * L) := by
  constructor
  · intro hz n
    refine ⟨1, ?_⟩
    simp [hz]
  · intro hcert n
    obtain ⟨L, hL⟩ := hcert n
    exact strict_cumulative_upper_forces_zero_at_start W hmono n L hL

end RhGap

#check RhGap.monotone_positive_defect_forces_linear_cumulative_lower_bound
#check RhGap.strict_cumulative_upper_forces_zero_at_start
#check RhGap.strict_cumulative_certificate_iff_zero_defect

#print axioms RhGap.monotone_positive_defect_forces_linear_cumulative_lower_bound
#print axioms RhGap.strict_cumulative_upper_forces_zero_at_start
#print axioms RhGap.strict_cumulative_certificate_iff_zero_defect
