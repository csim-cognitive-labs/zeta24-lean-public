/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CanonicalTower

/-!
# RHV2 Fresh — principal-branch event candidate for SEM-1

This file tests one candidate only.  It first identifies a physical Tower
state, then its unique incoming elementary transition, and only afterwards
derives the current integer coordinates and the canonical cell.

No prime, rank, C3, T1, psi or arithmetic history occurs in the construction.
-/

namespace RHV2Fresh

noncomputable section

/-- Physical unwrapped phase read from a Tower state's own incidence. -/
noncomputable def rTowerStatePhysicalPhase (state : TTowerState) : ℝ :=
  rZeroHeight state.sourceZero.1 *
    Real.log (rTowerIncidence state.sourceZero state.address)

theorem thm_towerStatePhysicalPhase_eq_unwrapped (state : TTowerState) :
    rTowerStatePhysicalPhase state =
      rTowerPhase state.sourceZero + (state.address : ℝ) * Real.pi := by
  exact (tHarmonicTowerTransport state.sourceZero).incidenceAt_phaseEquation
    state.address

/-- The member's event is characterized physically: it is the state of its
own Tower whose unwrapped phase lies in the principal tangential branch. -/
def PPrincipalBranchEventState
    (z : TUpperNonTrivialZetaZero) (state : TTowerState) : Prop :=
  state.sourceZero = z ∧
    0 < rTowerStatePhysicalPhase state ∧
    rTowerStatePhysicalPhase state < Real.pi / 2

private theorem address_eq_zero_of_principalBranch
    {state : TTowerState}
    (hEvent : PPrincipalBranchEventState state.sourceZero state) :
    state.address = 0 := by
  have hRange := hEvent.2
  rw [thm_towerStatePhysicalPhase_eq_unwrapped] at hRange
  rcases lt_trichotomy state.address 0 with hNeg | hZero | hPos
  · have hk : state.address ≤ -1 := by omega
    have hkReal : (state.address : ℝ) ≤ -1 := by exact_mod_cast hk
    have hMul : (state.address : ℝ) * Real.pi ≤ -Real.pi := by
      nlinarith [Real.pi_pos]
    have hPhaseLt := thm_rTowerPhase_lt_pi state.sourceZero
    linarith
  · exact hZero
  · have hk : 1 ≤ state.address := by omega
    have hkReal : (1 : ℝ) ≤ (state.address : ℝ) := by exact_mod_cast hk
    have hMul : Real.pi ≤ (state.address : ℝ) * Real.pi := by
      nlinarith [Real.pi_pos]
    have hPhasePos := thm_rTowerPhase_positive state.sourceZero
    linarith [Real.pi_pos]

/-- 1. Every member has exactly one principal-branch representative. -/
theorem thm_existsUnique_principalBranchEventState
    (z : TUpperNonTrivialZetaZero) :
    ∃! state : TTowerState, PPrincipalBranchEventState z state := by
  let state : TTowerState := tTowerState z 0
  have hState : PPrincipalBranchEventState z state := by
    refine ⟨rfl, ?_⟩
    rw [thm_towerStatePhysicalPhase_eq_unwrapped]
    simpa [state] using
      ⟨thm_rTowerPhase_positive z, thm_rTowerPhase_lt_piDivTwo z⟩
  refine ⟨state, hState, ?_⟩
  intro other hOther
  apply TTowerState.ext
  · exact hOther.1.trans hState.1.symm
  · have hOtherSelf :
        PPrincipalBranchEventState other.sourceZero other := by
      simpa [hOther.1] using hOther
    have hOtherAddress := address_eq_zero_of_principalBranch hOtherSelf
    simpa [state] using hOtherAddress

/-- An elementary dynamic transition advances one state on the same member's
Tower. -/
def PElementaryTowerTransition
    (z : TUpperNonTrivialZetaZero) (states : TTowerState × TTowerState) : Prop :=
  states.1.sourceZero = z ∧
    states.2.sourceZero = z ∧
    states.2.address = states.1.address + 1

/-- The transition enters the physical principal-branch event. -/
def PEntersPrincipalBranchEvent
    (z : TUpperNonTrivialZetaZero) (states : TTowerState × TTowerState) : Prop :=
  PElementaryTowerTransition z states ∧
    PPrincipalBranchEventState z states.2

/-- 2. The dynamics enters the principal representative through exactly one
elementary transition. -/
theorem thm_existsUnique_transitionEnteringPrincipalBranch
    (z : TUpperNonTrivialZetaZero) :
    ∃! states : TTowerState × TTowerState,
      PEntersPrincipalBranchEvent z states := by
  let states : TTowerState × TTowerState :=
    (tTowerState z (-1), tTowerState z 0)
  have hStates : PEntersPrincipalBranchEvent z states := by
    refine ⟨⟨rfl, rfl, by norm_num [states, tTowerState]⟩, ?_⟩
    refine ⟨rfl, ?_⟩
    rw [thm_towerStatePhysicalPhase_eq_unwrapped]
    simpa [states] using
      ⟨thm_rTowerPhase_positive z, thm_rTowerPhase_lt_piDivTwo z⟩
  refine ⟨states, hStates, ?_⟩
  intro other hOther
  have hTerminalUnique :=
    (thm_existsUnique_principalBranchEventState z).unique
      hOther.2 hStates.2
  have hEntryAddress : other.1.address = states.1.address := by
    have hOtherStep := hOther.1.2.2
    have hStatesStep := hStates.1.2.2
    rw [hTerminalUnique] at hOtherStep
    omega
  apply Prod.ext
  · apply TTowerState.ext
    · exact hOther.1.1.trans hStates.1.1.symm
    · exact hEntryAddress
  · exact hTerminalUnique

/-- The unique event transition, selected from its proved physical property. -/
noncomputable def principalBranchEventTransition
    (z : TUpperNonTrivialZetaZero) : TTowerState × TTowerState :=
  Classical.choose (thm_existsUnique_transitionEnteringPrincipalBranch z)

theorem thm_principalBranchEventTransition_spec
    (z : TUpperNonTrivialZetaZero) :
    PEntersPrincipalBranchEvent z (principalBranchEventTransition z) :=
  (Classical.choose_spec
    (thm_existsUnique_transitionEnteringPrincipalBranch z)).1

/-- 3. The event is invariant under any presentation preserving the member
and the physical incidence.  Its definition does not mention address zero. -/
theorem thm_principalBranchEvent_invariant_of_samePhysicalState
    (z : TUpperNonTrivialZetaZero) {a b : TTowerState}
    (hSource : a.sourceZero = b.sourceZero)
    (hIncidence :
      rTowerIncidence a.sourceZero a.address =
        rTowerIncidence b.sourceZero b.address) :
    PPrincipalBranchEventState z a ↔ PPrincipalBranchEventState z b := by
  have hPhysical :
      rTowerStatePhysicalPhase a = rTowerStatePhysicalPhase b := by
    unfold rTowerStatePhysicalPhase
    rw [hSource, hIncidence]
  unfold PPrincipalBranchEventState
  rw [hSource, hPhysical]

/-- 4. `(-1 -> 0)` is a consequence of the unique event transition. -/
theorem thm_principalBranchEventTransition_coordinates
    (z : TUpperNonTrivialZetaZero) :
    (principalBranchEventTransition z).1.address = -1 ∧
      (principalBranchEventTransition z).2.address = 0 := by
  have hSpec := thm_principalBranchEventTransition_spec z
  have hTerminalSelf :
      PPrincipalBranchEventState
        (principalBranchEventTransition z).2.sourceZero
        (principalBranchEventTransition z).2 := by
    simpa [hSpec.2.1] using hSpec.2
  have hTerminal := address_eq_zero_of_principalBranch hTerminalSelf
  have hStep := hSpec.1.2.2
  exact ⟨by omega, hTerminal⟩

/-- The positive span is measured from the selected transition, not supplied
to it. -/
def nPrincipalBranchEventSpan (z : TUpperNonTrivialZetaZero) : ℕ :=
  Int.toNat
    ((principalBranchEventTransition z).2.address -
      (principalBranchEventTransition z).1.address)

theorem thm_principalBranchEventSpan_eq_one
    (z : TUpperNonTrivialZetaZero) :
    nPrincipalBranchEventSpan z = 1 := by
  rw [nPrincipalBranchEventSpan,
    (thm_principalBranchEventTransition_coordinates z).1,
    (thm_principalBranchEventTransition_coordinates z).2]
  norm_num

/-- Canonical state derived only after the physical event and its incoming
transition have been selected. -/
noncomputable def principalBranchEventState
    (z : TUpperNonTrivialZetaZero) : TCanonicalTowerState z where
  kappa := (principalBranchEventTransition z).1.address
  span := nPrincipalBranchEventSpan z
  span_pos := by rw [thm_principalBranchEventSpan_eq_one]; exact Nat.one_pos

theorem thm_principalBranchEventState_coordinates
    (z : TUpperNonTrivialZetaZero) :
    (principalBranchEventState z).kappa = -1 ∧
      (principalBranchEventState z).span = 1 := by
  exact ⟨(thm_principalBranchEventTransition_coordinates z).1,
    thm_principalBranchEventSpan_eq_one z⟩

/-- 5. The cell contacts are exactly the two physical boundaries of the
selected event transition. -/
theorem thm_principalBranchEventState_contacts_are_eventBoundaries
    (z : TUpperNonTrivialZetaZero) :
    (principalBranchEventState z).contactMinus =
        rTowerIncidence z (principalBranchEventTransition z).1.address ∧
      (principalBranchEventState z).contactPlus =
        rTowerIncidence z (principalBranchEventTransition z).2.address := by
  constructor
  · rfl
  · change rTowerIncidence z
        ((principalBranchEventTransition z).1.address +
          (nPrincipalBranchEventSpan z : ℤ)) = _
    rw [thm_principalBranchEventSpan_eq_one]
    congr 1
    exact (thm_principalBranchEventTransition_spec z).1.2.2.symm

/-- The cell carries and recovers the same member as the event. -/
theorem thm_principalBranchEventState_sameMember
    (z : TUpperNonTrivialZetaZero) :
    (principalBranchEventState z).terminalCell.sourceZero = z ∧
      (principalBranchEventState z).terminalCell.recoveredHeight =
        rZeroHeight z.1 ∧
      (principalBranchEventState z).terminalCell.recoveredRadialPosition =
        rZeroRadialPosition z.1 := by
  exact ⟨rfl,
    TCanonicalTowerState.contacts_recover_member
      (principalBranchEventState z)⟩

#check thm_existsUnique_principalBranchEventState
#check thm_existsUnique_transitionEnteringPrincipalBranch
#check thm_principalBranchEvent_invariant_of_samePhysicalState
#check thm_principalBranchEventTransition_coordinates
#check thm_principalBranchEventSpan_eq_one
#check thm_principalBranchEventState_contacts_are_eventBoundaries
#check thm_principalBranchEventState_sameMember

end

end RHV2Fresh
