/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.StateAddress
import RHV5Fresh.Prime.ContactPrimeBlock

/-!
# RHV5 Cell Exit — the single hypothesis of the V2 route

This module encodes the principal hypothesis of the V2 semantic route: for any two
consecutive zeros with equal height, their authentic tower states exhibit a cell exit.

**Critical distinction**: contact ≠ prime. The `memberPlace` counts primes at the right
edge of the cell; the cell exit itself is a constraint on the real analytic positions
of the tower's contactPlus and contactMinus, not on prime indices.

The law `PCellExitLaw` is **a hypothesis**, not a theorem. It cannot be derived from
the tower geometry or the counting rigidity. It is posited to connect the tower's
internal address coordinate (`stateAddress`) with the branching structure of the
terminal cell.

**π/T is never an inter-member bound here.** The quantity π/T measures the consecutive
width of contacts within a single member's tower. Any statement comparing two members'
towers at different heights must account for the height difference.

This module contains no references to the Riemann Hypothesis.
-/

namespace RHV5Fresh

open RHV3Lean

/-- Place counted at the upper contact of an authentic state (Identificateur). -/
noncomputable def memberPlace {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) : ℕ :=
  contactBlockRightRank S

/-- Cell exit: the lower contact of the later state lies beyond the upper contact
    of the earlier one. -/
def PCellExit {z w : TUpperNonTrivialZetaZero}
    (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w) : Prop :=
  Sz.contactPlus < Sw.contactMinus

/-- Same rung: both authentic states are read at the same internal address. -/
def PSameRung {z w : TUpperNonTrivialZetaZero}
    (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w) : Prop :=
  stateAddress Sz = stateAddress Sw

/-- The cell-exit law (the single named hypothesis of the V2 route). -/
def PCellExitLaw : Prop :=
  ∀ z w : TUpperNonTrivialZetaZero, PZeroMembersConsecutive z.1 w.1 →
    ∃ (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w),
      PCellExit Sz Sw ∧ (rZeroHeight w.1 = rZeroHeight z.1 → PSameRung Sz Sw)

/-- Log-gap property of cell exit. -/
theorem thm_cellExit_logGap_pos {z w} (Sz : TTrueHarmonicTowerState z)
    (Sw : TTrueHarmonicTowerState w) (h : PCellExit Sz Sw) :
    0 < Real.log Sw.contactMinus - Real.log Sz.contactPlus := by
  have h_lt : Sz.contactPlus < Sw.contactMinus := h
  have h_log := Real.log_lt_log Sz.contactPlus_pos h_lt
  linarith

end RHV5Fresh
