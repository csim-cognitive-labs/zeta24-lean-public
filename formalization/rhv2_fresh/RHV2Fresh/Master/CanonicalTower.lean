/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Tower.Inversion

/-!
# RHV2 master transcription — harmonic Tower transport

The semantic and mathematical masters start from one genuine upper zeta zero.
That member determines one harmonic Tower transport.  Integer addresses are
coordinates of states of that transport; they are not a choice of the Tower.

This module separates two notions that must not be confused.

* `TTransportReadout` is a generic finite readout `(k,m)` of the already-existing
  member-determined transport.  It must never be called the master's terminal
  occurrence merely because it is a readout.
* QF-S03 and mathematical M2/§12 make the transport's own entry incidence
  `κ(ρ)`, positive span `m(ρ)`, and terminal incidence `κ(ρ)+m(ρ)`
  intrinsic constituents of the canonical Tower state. They are not a later
  theorem to discover and not an arithmetic selector.

The source-only representation below is therefore a legacy Fresh abstraction
that must not be mistaken for the complete master Tower state. The corrective
target is to internalize `κ,m` in the canonical Tower object while preserving
the existing orbit/readout geometry. No prime-driven selector, hard-coded
`k=0`, hard-coded `m=1`, or arbitrary occurrence may be used to simulate
that intrinsic state.
-/

namespace RHV2Fresh

/-- The harmonic Tower is the transport carried by one genuine upper zero.
There is no independent Tower identifier and no free occurrence selector. -/
structure THarmonicTowerTransport where
  sourceZero : TUpperNonTrivialZetaZero

/-- Every genuine upper zero deterministically carries its own Tower. -/
def tHarmonicTowerTransport
    (zZero : TUpperNonTrivialZetaZero) : THarmonicTowerTransport :=
  ⟨zZero⟩

namespace THarmonicTowerTransport

/-- Exact state of the same transport at integer incidence address `k`. -/
def stateAt (tower : THarmonicTowerTransport) (k : ℤ) : TTowerState :=
  tTowerState tower.sourceZero k

/-- Logarithmic incidence of the same transport at address `k`. -/
noncomputable def logIncidenceAt
    (tower : THarmonicTowerTransport) (k : ℤ) : ℝ :=
  rTowerLogIncidence tower.sourceZero k

/-- Algebraic-axis incidence of the same transport at address `k`. -/
noncomputable def incidenceAt
    (tower : THarmonicTowerTransport) (k : ℤ) : ℝ :=
  rTowerIncidence tower.sourceZero k

@[simp]
theorem source_tHarmonicTowerTransport
    (zZero : TUpperNonTrivialZetaZero) :
    (tHarmonicTowerTransport zZero).sourceZero = zZero :=
  rfl

@[simp]
theorem stateAt_source
    (tower : THarmonicTowerTransport) (k : ℤ) :
    (tower.stateAt k).sourceZero = tower.sourceZero :=
  rfl

@[simp]
theorem stateAt_address
    (tower : THarmonicTowerTransport) (k : ℤ) :
    (tower.stateAt k).address = k :=
  rfl

/-- Every transport incidence lies on the positive algebraic axis. -/
theorem incidenceAt_positive
    (tower : THarmonicTowerTransport) (k : ℤ) :
    0 < tower.incidenceAt k :=
  thm_rTowerIncidence_positive tower.sourceZero k

/-- The same zero fixes the exact phase equation of every incidence. -/
theorem incidenceAt_phaseEquation
    (tower : THarmonicTowerTransport) (k : ℤ) :
    rZeroHeight tower.sourceZero.1 * Real.log (tower.incidenceAt k) =
      rTowerPhase tower.sourceZero + (k : ℝ) * Real.pi := by
  simp only [incidenceAt, rTowerIncidence, Real.log_exp, rTowerLogIncidence]
  field_simp [(thm_towerHeight_positive tower.sourceZero).ne']

/-- Successive addresses are successive geometric states of the same transport. -/
theorem incidenceAt_strictOrder
    (tower : THarmonicTowerTransport) {k j : ℤ} (hkj : k < j) :
    tower.incidenceAt k < tower.incidenceAt j :=
  thm_rTowerIncidence_strictOrder tower.sourceZero hkj

/-- The next state is exactly one half-turn later. -/
theorem next_logShift
    (tower : THarmonicTowerTransport) (k : ℤ) :
    tower.logIncidenceAt (k + 1) - tower.logIncidenceAt k =
      Real.pi / rZeroHeight tower.sourceZero.1 :=
  thm_rTowerLogIncidence_successor tower.sourceZero k

end THarmonicTowerTransport

/-- A finite readout of an already-existing harmonic transport.

The address and positive span are observation coordinates.  This structure
never claims that an arbitrary readout is a master terminal occurrence. -/
structure TTransportReadout (tower : THarmonicTowerTransport) where
  startAddress : ℤ
  span : ℕ
  span_pos : 0 < span

namespace TTransportReadout

/-- The geometric cell read by `(startAddress, span)`. -/
def cell {tower : THarmonicTowerTransport}
    (readout : TTransportReadout tower) : TCompositeTowerCell :=
  tCompositeTowerCell tower.sourceZero
    readout.startAddress readout.span readout.span_pos

/-- Initial state of this explicit readout. -/
def initialState {tower : THarmonicTowerTransport}
    (readout : TTransportReadout tower) : TTowerState :=
  tower.stateAt readout.startAddress

/-- Terminal state of this explicit readout. -/
def terminalState {tower : THarmonicTowerTransport}
    (readout : TTransportReadout tower) : TTowerState :=
  tower.stateAt (readout.startAddress + (readout.span : ℤ))

/-- Entry contact of this readout. -/
noncomputable def contactMinus {tower : THarmonicTowerTransport}
    (readout : TTransportReadout tower) : ℝ :=
  readout.cell.left

/-- Terminal contact of this readout. -/
noncomputable def contactPlus {tower : THarmonicTowerTransport}
    (readout : TTransportReadout tower) : ℝ :=
  readout.cell.right

@[simp]
theorem cell_sourceZero {tower : THarmonicTowerTransport}
    (readout : TTransportReadout tower) :
    readout.cell.sourceZero = tower.sourceZero :=
  rfl

@[simp]
theorem contactMinus_eq_incidence {tower : THarmonicTowerTransport}
    (readout : TTransportReadout tower) :
    readout.contactMinus =
      tower.incidenceAt readout.startAddress :=
  rfl

@[simp]
theorem contactPlus_eq_incidence {tower : THarmonicTowerTransport}
    (readout : TTransportReadout tower) :
    readout.contactPlus =
      tower.incidenceAt (readout.startAddress + (readout.span : ℤ)) :=
  rfl

/-- Every positive-span readout is intrinsically oriented. -/
theorem contactMinus_lt_contactPlus {tower : THarmonicTowerTransport}
    (readout : TTransportReadout tower) :
    readout.contactMinus < readout.contactPlus :=
  thm_compositeTowerCell_strictOrder readout.cell

/-- Exact logarithmic diameter of the readout. -/
theorem logDiameter_eq_span_pi_over_height
    {tower : THarmonicTowerTransport}
    (readout : TTransportReadout tower) :
    readout.cell.logDiameter =
      (readout.span : ℝ) * Real.pi /
        rZeroHeight tower.sourceZero.1 :=
  thm_compositeTowerCell_logDiameter_eq_span_pi_over_height readout.cell

/-- Contacts plus span recover the exact source height and radial position. -/
theorem contacts_recover_source
    {tower : THarmonicTowerTransport}
    (readout : TTransportReadout tower) :
    readout.cell.recoveredHeight =
        rZeroHeight tower.sourceZero.1 ∧
      readout.cell.recoveredRadialPosition =
        rZeroRadialPosition tower.sourceZero.1 :=
  thm_compositeTowerCell_contactData_recovers_sourceCoordinates readout.cell

end TTransportReadout

/-- Semantic identity: the Tower attached to a member is unique because it is
constructed from that member, not selected from a family of Towers. -/
theorem thm_harmonicTowerTransport_member_unique
    {zLeft zRight : TUpperNonTrivialZetaZero}
    (h :
      tHarmonicTowerTransport zLeft =
        tHarmonicTowerTransport zRight) :
    zLeft = zRight := by
  exact congrArg THarmonicTowerTransport.sourceZero h


/-! ## RHV2 intrinsic terminal state

The master Tower possesses an intrinsic entry address `κ(ρ)` and positive
span `m(ρ)`.  This structure records exactly that state shape without
storing any prime, count, T1 or T2 conclusion.
-/

/-- Intrinsic terminal-state coordinates of the canonical Tower of one member. -/
structure TCanonicalTowerState (zZero : TUpperNonTrivialZetaZero) where
  kappa : ℤ
  span : ℕ
  span_pos : 0 < span

namespace TCanonicalTowerState

/-- The current carrier does not itself select a canonical occurrence.
For every source zero there are at least two distinct admissible state-shapes,
already with span 1, obtained by changing only the integer entry address.

This theorem does not rule out a future prime-free canonical predicate; it
shows that canonicity is extra mathematical structure and is not contained in
`TCanonicalTowerState z` itself. -/
theorem thm_canonicalTowerState_carrier_not_subsingleton
    (zZero : TUpperNonTrivialZetaZero) :
    ∃ s₀ s₁ : TCanonicalTowerState zZero, s₀ ≠ s₁ := by
  let s₀ : TCanonicalTowerState zZero :=
    ⟨0, 1, Nat.zero_lt_succ 0⟩
  let s₁ : TCanonicalTowerState zZero :=
    ⟨1, 1, Nat.zero_lt_succ 0⟩
  refine ⟨s₀, s₁, ?_⟩
  intro h
  have hk : (0 : ℤ) = 1 := by
    simpa [s₀, s₁] using congrArg TCanonicalTowerState.kappa h
  exact Int.zero_ne_one hk

/-- The terminal address is exactly κ+m. -/
def terminalAddress {zZero : TUpperNonTrivialZetaZero}
    (state : TCanonicalTowerState zZero) : ℤ :=
  state.kappa + (state.span : ℤ)

/-- The intrinsic terminal readout is derived from κ,m and the member's Tower. -/
def terminalReadout {zZero : TUpperNonTrivialZetaZero}
    (state : TCanonicalTowerState zZero) :
    TTransportReadout (tHarmonicTowerTransport zZero) where
  startAddress := state.kappa
  span := state.span
  span_pos := state.span_pos

/-- The RHV2 terminal cell determined by the intrinsic Tower state. -/
def terminalCell {zZero : TUpperNonTrivialZetaZero}
    (state : TCanonicalTowerState zZero) : TCompositeTowerCell :=
  state.terminalReadout.cell

/-- Entry contact C₁=x_κ. -/
noncomputable def contactMinus {zZero : TUpperNonTrivialZetaZero}
    (state : TCanonicalTowerState zZero) : ℝ :=
  state.terminalReadout.contactMinus

/-- Terminal contact C₂=x_{κ+m}. -/
noncomputable def contactPlus {zZero : TUpperNonTrivialZetaZero}
    (state : TCanonicalTowerState zZero) : ℝ :=
  state.terminalReadout.contactPlus

@[simp]
theorem terminalReadout_startAddress
    {zZero : TUpperNonTrivialZetaZero}
    (state : TCanonicalTowerState zZero) :
    state.terminalReadout.startAddress = state.kappa :=
  rfl

@[simp]
theorem terminalReadout_span
    {zZero : TUpperNonTrivialZetaZero}
    (state : TCanonicalTowerState zZero) :
    state.terminalReadout.span = state.span :=
  rfl

theorem contactMinus_lt_contactPlus
    {zZero : TUpperNonTrivialZetaZero}
    (state : TCanonicalTowerState zZero) :
    state.contactMinus < state.contactPlus :=
  TTransportReadout.contactMinus_lt_contactPlus state.terminalReadout

theorem logDiameter_eq_span_pi_over_height
    {zZero : TUpperNonTrivialZetaZero}
    (state : TCanonicalTowerState zZero) :
    state.terminalCell.logDiameter =
      (state.span : ℝ) * Real.pi / rZeroHeight zZero.1 := by
  simpa [terminalCell] using
    TTransportReadout.logDiameter_eq_span_pi_over_height
      state.terminalReadout

theorem contacts_recover_member
    {zZero : TUpperNonTrivialZetaZero}
    (state : TCanonicalTowerState zZero) :
    state.terminalCell.recoveredHeight = rZeroHeight zZero.1 ∧
      state.terminalCell.recoveredRadialPosition =
        rZeroRadialPosition zZero.1 := by
  simpa [terminalCell] using
    TTransportReadout.contacts_recover_source state.terminalReadout

end TCanonicalTowerState

end RHV2Fresh
