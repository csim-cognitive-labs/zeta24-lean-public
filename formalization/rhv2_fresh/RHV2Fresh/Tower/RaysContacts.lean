/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Tower.Core

/-!
# RHV2 Fresh: tower contacts and elementary cells

This module derives the two contacts and the half-open elementary cell at an
explicit integer address from the indexed tower orbit.  It adds no arithmetic
data and makes no choice of an occurrence.
-/

namespace RHV2Fresh

/-- Left contact of the elementary cell at the explicit address `kAddress`. -/
noncomputable def rTowerLeftContact
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) : ℝ :=
  rTowerIncidence zZero kAddress

/-- Right contact, derived from the immediately succeeding incidence. -/
noncomputable def rTowerRightContact
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) : ℝ :=
  rTowerIncidence zZero (kAddress + 1)

/-- The elementary tower cell uses the fixed half-open convention `(left, right]`. -/
noncomputable def rTowerElementaryCell
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) : Set ℝ :=
  Set.Ioc (rTowerLeftContact zZero kAddress)
    (rTowerRightContact zZero kAddress)

/-- Initial state of the elementary cell at an explicit address. -/
def tTowerElementaryInitialState
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) : TTowerState :=
  tTowerState zZero kAddress

/-- Terminal state is the state at the immediately succeeding address. -/
def tTowerElementaryTerminalState
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) : TTowerState :=
  tTowerState zZero (kAddress + 1)

/-- The left contact is exactly the F07 incidence at `kAddress`. -/
theorem thm_rTowerLeftContact_eq_incidence
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    rTowerLeftContact zZero kAddress = rTowerIncidence zZero kAddress :=
  rfl

/-- The right contact is exactly the F07 incidence at `kAddress + 1`. -/
theorem thm_rTowerRightContact_eq_incidence_successor
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    rTowerRightContact zZero kAddress =
      rTowerIncidence zZero (kAddress + 1) :=
  rfl

/-- Every left contact is strictly positive. -/
theorem thm_rTowerLeftContact_positive
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    0 < rTowerLeftContact zZero kAddress := by
  exact thm_rTowerIncidence_positive zZero kAddress

/-- Every right contact is strictly positive. -/
theorem thm_rTowerRightContact_positive
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    0 < rTowerRightContact zZero kAddress := by
  exact thm_rTowerIncidence_positive zZero (kAddress + 1)

/-- The two contacts are strictly ordered. -/
theorem thm_rTowerContacts_strictOrder
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    rTowerLeftContact zZero kAddress <
      rTowerRightContact zZero kAddress := by
  apply thm_rTowerIncidence_strictOrder zZero
  omega

/-- An elementary cell has distinct contacts. -/
theorem thm_rTowerContacts_ne
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    rTowerLeftContact zZero kAddress ≠
      rTowerRightContact zZero kAddress :=
  ne_of_lt (thm_rTowerContacts_strictOrder zZero kAddress)

/-- Exact membership characterization for the half-open elementary cell. -/
theorem thm_mem_rTowerElementaryCell_iff
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) (x : ℝ) :
    x ∈ rTowerElementaryCell zZero kAddress ↔
      rTowerLeftContact zZero kAddress < x ∧
        x ≤ rTowerRightContact zZero kAddress :=
  Iff.rfl

/-- The right contact belongs to its elementary cell. -/
theorem thm_rTowerRightContact_mem_elementaryCell
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    rTowerRightContact zZero kAddress ∈
      rTowerElementaryCell zZero kAddress := by
  exact ⟨thm_rTowerContacts_strictOrder zZero kAddress, le_rfl⟩

/-- Every elementary cell is nonempty. -/
theorem thm_rTowerElementaryCell_nonempty
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    (rTowerElementaryCell zZero kAddress).Nonempty :=
  ⟨rTowerRightContact zZero kAddress,
    thm_rTowerRightContact_mem_elementaryCell zZero kAddress⟩

/-- Adjacent elementary cells share exactly their derived boundary incidence. -/
theorem thm_rTowerAdjacentBoundary
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    rTowerRightContact zZero kAddress =
      rTowerLeftContact zZero (kAddress + 1) :=
  rfl

/-- There is no integer address strictly between `kAddress` and its successor. -/
theorem thm_no_int_address_between_successor
    (kAddress jAddress : ℤ) :
    ¬ (kAddress < jAddress ∧ jAddress < kAddress + 1) := by
  omega

/-- A cell's terminal state is the next cell's initial state. -/
theorem thm_tTowerElementaryTerminalState_eq_nextInitialState
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    tTowerElementaryTerminalState zZero kAddress =
      tTowerElementaryInitialState zZero (kAddress + 1) :=
  rfl

/-- Initial-state construction preserves the exact source zero. -/
theorem thm_tTowerElementaryInitialState_sourceZero
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    (tTowerElementaryInitialState zZero kAddress).sourceZero = zZero :=
  rfl

/-- Initial-state construction preserves the exact address. -/
theorem thm_tTowerElementaryInitialState_address
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    (tTowerElementaryInitialState zZero kAddress).address = kAddress :=
  rfl

/-- Terminal-state construction preserves the exact source zero. -/
theorem thm_tTowerElementaryTerminalState_sourceZero
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    (tTowerElementaryTerminalState zZero kAddress).sourceZero = zZero :=
  rfl

/-- Terminal-state construction preserves the succeeding address. -/
theorem thm_tTowerElementaryTerminalState_address
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    (tTowerElementaryTerminalState zZero kAddress).address = kAddress + 1 :=
  rfl

end RHV2Fresh
