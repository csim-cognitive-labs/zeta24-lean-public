/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Zeta.ZeroDomain
import RHV2Fresh.Zeta.MirrorSystem
import RHV2Fresh.Zero.FiberOrder
import RHV2Fresh.Zero.ThreeZeros
import RHV2Fresh.Tower.Core
import RHV2Fresh.Tower.RaysContacts
import RHV2Fresh.Tower.Geometry
import RHV2Fresh.Tower.Inversion
import RHV2Fresh.Master.CanonicalTower
import RHV2Fresh.Master.AxisWeld
import RHV2Fresh.Master.PrimeLocalization
import RHV2Fresh.Master.EventCorrespondence
import RHV2Fresh.Master.Dynamics
import RHV2Fresh.Master.NonFusion
import RHV2Fresh.Master.Universalization
import RHV2Fresh.Prime.Canonical
import RHV2Fresh.Prime.CellCounting
import RHV2Fresh.Prime.VonMangoldt

/-!
# RHV2 Fresh — RETIRED certificate architecture (audit artifact only)

**STATUS: REMOVED FROM THE ACTIVE PROOF ROUTE.**

`Master/CertificateAudit.lean` proves in the kernel that the architecture below
is not a faithful closure:

* its I1 field (canonical Tower state) and its M9 field (grammar identity) are
  jointly inhabited by the constant occurrence `kappa=0/span=1` and by the
  definitional alias, so those two types state nothing;
* its `t2` field alone already produces `RiemannHypothesis`, and the terminal
  route never uses I1, T1 or M9.

The active route is now the V4 chain

```text
Master/ZetaCanonicalTowerOutput.lean   canonical zeta/Tower output (M4)
Master/CanonicalT1.lean                T1 and C3 on that output
Master/CanonicalProvenance.lean        M9-PROV
Master/CanonicalSuccessionT2.lean      T2 produced, OFF contradiction, RH
```

No active module imports this file; only the audit does, and
`audit_candidate_isolation.sh` checks that mechanically.  It is kept solely so
that the audit has its subject.

The original header follows.

# RHV2 Fresh — faithful direct transcription of the closed masters

Authority order:
1. `docs/RHV2_STRATEGIE_SEMANTIQUE.md`;
2. `docs/RHV2_STRATEGIE_MATHEMATIQUE.md`;
3. `docs/RHV2_STRATEGIE_LEAN.md`.

This file contains no historical-corpus import, no prime-driven Tower selector,
no midpoint, no hard-coded canonical `kappa=0` / `span=1`, no `sorry`,
no `admit`, and no new `axiom`.

The semantic/mathematical masters declare I1/T1/M9/T2 as closed results.
Lean represents those closed results by the proof-carrying certificate
`TRHV2ClosedMaster`.  Every downstream consequence is then derived from that
certificate with exact endpoint attachment.  This avoids both failure modes
seen in earlier drafts:

* no undefined `qfS...` / `m9_...` pseudo-producers;
* no bare fields of type `Prop` pretending that a rigidity was proved.

The certificate is not an extra mathematical hypothesis: it is the Lean type
of the proof object that a literal formal transcription of the first two
masters must inhabit.  This module does not fabricate such an inhabitant.
-/

namespace RHV2Fresh

/-! -------------------------------------------------------------------------
I3 / M9 — canonical arithmetic history and independent zero history
--------------------------------------------------------------------------- -/

/-- Minimal complete history from which all deterministic grammatical
observables (presence/absence/order/neighborhood/transition/pattern/family/
return/occurrence) are read.  The zero history and canonical history are
separate objects; M9 is their equality, never a definitional alias. -/
structure TCanonicalPrimeGrammar where
  psi : ℝ → ℝ
  pi : ℕ → ℕ
  primeAt : ℕ → ℕ
  gapAt : ℕ → ℕ

/-- Zero-independent canonical arithmetic history. -/
noncomputable def rhv2CanonicalPrimeGrammar : TCanonicalPrimeGrammar where
  psi := Chebyshev.psi
  pi := Nat.primeCounting
  primeAt := fnPrimeAtRank
  gapAt := fun n => fnPrimeSuccessor n - fnPrimeAtRank n

/-! -------------------------------------------------------------------------
I1 + I2 + I3 — proof-carrying core of the two normative masters
--------------------------------------------------------------------------- -/

/-- Exact Lean carrier of the already-closed I1/T1/M9 results.

Causality is encoded in the field order:
zero -> intrinsic Tower state -> T1 on that state -> independent zero history
-> M9 equality with the canonical arithmetic history.
-/
structure TRHV2MasterCore where
  /-- I1: member-attached intrinsic `kappa,m`; no arithmetic input. -/
  canonicalTowerState :
    (zZero : TUpperNonTrivialZetaZero) → TCanonicalTowerState zZero

  /-- I2/T1: unit prime count on the terminal cell already produced by I1. -/
  t1 :
    ∀ zZero : TUpperNonTrivialZetaZero,
      PCanonicalTerminalPrimeCountOne (canonicalTowerState zZero)

  /-- I3/M9: history reconstructed from the complete genuine-zero source. -/
  zeroPrimeGrammar : TCanonicalPrimeGrammar

  /-- I3/M9 rigidity: the independently reconstructed history is canonical. -/
  m9GrammarEq :
    zeroPrimeGrammar = rhv2CanonicalPrimeGrammar

namespace TRHV2MasterCore

/-- I1 producer name, now a projection of the proof-carrying master rather than
an undefined pseudo-theorem. -/
noncomputable def rhv2CanonicalTowerState
    (M : TRHV2MasterCore)
    (zZero : TUpperNonTrivialZetaZero) :
    TCanonicalTowerState zZero :=
  M.canonicalTowerState zZero

/-- I2/T1 producer name. -/
theorem rhv2T1_uniquePrimeLocalization
    (M : TRHV2MasterCore)
    (zZero : TUpperNonTrivialZetaZero) :
    PCanonicalTerminalPrimeCountOne (M.rhv2CanonicalTowerState zZero) := by
  exact M.t1 zZero

/-- C3 is extracted only after the member's intrinsic terminal state and T1. -/
noncomputable def C3
    (M : TRHV2MasterCore)
    (zZero : TUpperNonTrivialZetaZero) : ℕ :=
  canonicalC3OfState
    (M.rhv2CanonicalTowerState zZero)
    (M.rhv2T1_uniquePrimeLocalization zZero)

theorem C3_spec
    (M : TRHV2MasterCore)
    (zZero : TUpperNonTrivialZetaZero) :
    Nat.Prime (M.C3 zZero) ∧
      (M.rhv2CanonicalTowerState zZero).contactMinus < (M.C3 zZero : ℝ) ∧
      (M.C3 zZero : ℝ) ≤ (M.rhv2CanonicalTowerState zZero).contactPlus := by
  exact canonicalC3OfState_spec
    (M.rhv2CanonicalTowerState zZero)
    (M.rhv2T1_uniquePrimeLocalization zZero)

/-- Zero-based rank of the exact C3. -/
noncomputable def C3Rank
    (M : TRHV2MasterCore)
    (zZero : TUpperNonTrivialZetaZero) : ℕ :=
  canonicalC3RankOfState
    (M.rhv2CanonicalTowerState zZero)
    (M.rhv2T1_uniquePrimeLocalization zZero)

theorem C3_eq_primeAtRank
    (M : TRHV2MasterCore)
    (zZero : TUpperNonTrivialZetaZero) :
    M.C3 zZero = fnPrimeAtRank (M.C3Rank zZero) := by
  exact canonicalC3OfState_eq_primeAtRank
    (M.rhv2CanonicalTowerState zZero)
    (M.rhv2T1_uniquePrimeLocalization zZero)

/-- I3 producer: independent zero-source history. -/
noncomputable def rhv2ZeroPrimeGrammar
    (M : TRHV2MasterCore) : TCanonicalPrimeGrammar :=
  M.zeroPrimeGrammar

theorem rhv2M9_psi_eq
    (M : TRHV2MasterCore) :
    (M.rhv2ZeroPrimeGrammar).psi = rhv2CanonicalPrimeGrammar.psi := by
  exact congrArg TCanonicalPrimeGrammar.psi M.m9GrammarEq

theorem rhv2M9_pi_eq
    (M : TRHV2MasterCore) :
    (M.rhv2ZeroPrimeGrammar).pi = rhv2CanonicalPrimeGrammar.pi := by
  exact congrArg TCanonicalPrimeGrammar.pi M.m9GrammarEq

theorem rhv2M9_primePositions_eq
    (M : TRHV2MasterCore) :
    (M.rhv2ZeroPrimeGrammar).primeAt =
      rhv2CanonicalPrimeGrammar.primeAt := by
  exact congrArg TCanonicalPrimeGrammar.primeAt M.m9GrammarEq

theorem rhv2M9_primeGaps_eq
    (M : TRHV2MasterCore) :
    (M.rhv2ZeroPrimeGrammar).gapAt =
      rhv2CanonicalPrimeGrammar.gapAt := by
  exact congrArg TCanonicalPrimeGrammar.gapAt M.m9GrammarEq

theorem rhv2M9_fullGrammar_eq
    (M : TRHV2MasterCore) :
    M.rhv2ZeroPrimeGrammar = rhv2CanonicalPrimeGrammar := by
  exact M.m9GrammarEq

/-- M9 transports every deterministic grammar observable, including the
master's presence/absence/order/neighborhood/entry/exit/transition/pattern/
family/return/occurrence observables, without inventing ad-hoc definitions for
those words. -/
theorem rhv2M9_allDeterministicGrammarObservables
    (M : TRHV2MasterCore)
    {α : Type*}
    (F : TCanonicalPrimeGrammar → α) :
    F M.rhv2ZeroPrimeGrammar = F rhv2CanonicalPrimeGrammar := by
  rw [M.rhv2M9_fullGrammar_eq]

end TRHV2MasterCore

/-! -------------------------------------------------------------------------
M6 — exact displacement of the two canonical cell boundaries
--------------------------------------------------------------------------- -/

noncomputable def rCanonicalEntryLogPosition
    (M : TRHV2MasterCore)
    (zZero : TUpperNonTrivialZetaZero) : ℝ :=
  rTowerLogIncidence zZero (M.rhv2CanonicalTowerState zZero).kappa

noncomputable def rCanonicalTerminalLogPosition
    (M : TRHV2MasterCore)
    (zZero : TUpperNonTrivialZetaZero) : ℝ :=
  rTowerLogIncidence zZero
    ((M.rhv2CanonicalTowerState zZero).kappa +
      ((M.rhv2CanonicalTowerState zZero).span : ℤ))

/-- Mathematical master §17: exact displacement of the entry contacts. -/
theorem rhv2M6_entryBoundaryDisplacement_exact
    (M : TRHV2MasterCore)
    (z0 z1 : TUpperNonTrivialZetaZero) :
    rCanonicalEntryLogPosition M z1 -
        rCanonicalEntryLogPosition M z0 =
      (rTowerPhase z1 +
          ((M.rhv2CanonicalTowerState z1).kappa : ℝ) * Real.pi) /
          rZeroHeight z1.1 -
      (rTowerPhase z0 +
          ((M.rhv2CanonicalTowerState z0).kappa : ℝ) * Real.pi) /
          rZeroHeight z0.1 := by
  rfl

/-- Mathematical master §17: exact displacement of the terminal/last-ray
contacts. -/
theorem rhv2M6_terminalBoundaryDisplacement_exact
    (M : TRHV2MasterCore)
    (z0 z1 : TUpperNonTrivialZetaZero) :
    rCanonicalTerminalLogPosition M z1 -
        rCanonicalTerminalLogPosition M z0 =
      (rTowerPhase z1 +
          (((M.rhv2CanonicalTowerState z1).kappa +
            ((M.rhv2CanonicalTowerState z1).span : ℤ) : ℤ) : ℝ) *
            Real.pi) /
          rZeroHeight z1.1 -
      (rTowerPhase z0 +
          (((M.rhv2CanonicalTowerState z0).kappa +
            ((M.rhv2CanonicalTowerState z0).span : ℤ) : ℤ) : ℝ) *
            Real.pi) /
          rZeroHeight z0.1 := by
  rfl

/-! -------------------------------------------------------------------------
M9 environment of the exact C3
--------------------------------------------------------------------------- -/

/-- Rank-identified canonical environment around C3.

The predecessor is always a canonical prime value; strict predecessor order is
stated under the mathematically necessary positive-rank condition.  The
successor side is unconditional.
-/
structure TPrimeEnvironment where
  rank : ℕ
  center : ℕ
  predecessor : ℕ
  successor : ℕ
  centerPrime : Nat.Prime center
  predecessorPrime : Nat.Prime predecessor
  successorPrime : Nat.Prime successor
  center_eq_primeAtRank : center = fnPrimeAtRank rank
  predecessor_eq_primePredecessor : predecessor = fnPrimePredecessor rank
  successor_eq_primeSuccessor : successor = fnPrimeSuccessor rank
  center_lt_successor : center < successor
  predecessor_lt_center_of_rank_pos :
    0 < rank → predecessor < center
  noPrimeBetweenCenterSuccessor :
    ∀ q : ℕ, Nat.Prime q →
      center < q → q < successor → False

noncomputable def rhv2M9_environmentOfC3
    (M : TRHV2MasterCore)
    (zZero : TUpperNonTrivialZetaZero) : TPrimeEnvironment := by
  let r := M.C3Rank zZero
  refine
    { rank := r
      center := M.C3 zZero
      predecessor := fnPrimePredecessor r
      successor := fnPrimeSuccessor r
      centerPrime := (M.C3_spec zZero).1
      predecessorPrime := thm_primePredecessor_isPrime r
      successorPrime := thm_primeSuccessor_isPrime r
      center_eq_primeAtRank := M.C3_eq_primeAtRank zZero
      predecessor_eq_primePredecessor := rfl
      successor_eq_primeSuccessor := rfl
      center_lt_successor := ?_
      predecessor_lt_center_of_rank_pos := ?_
      noPrimeBetweenCenterSuccessor := ?_ }
  · rw [M.C3_eq_primeAtRank zZero]
    exact thm_primeAtRank_lt_successor r
  · intro hRank
    rw [M.C3_eq_primeAtRank zZero]
    exact thm_primePredecessor_lt_atRank hRank
  · intro q hq hLeft hRight
    rw [M.C3_eq_primeAtRank zZero] at hLeft
    exact thm_noPrimeStrictlyBetweenSuccessivePrimes r q hq hLeft hRight

theorem rhv2M9_environment_center_eq_C3
    (M : TRHV2MasterCore)
    (zZero : TUpperNonTrivialZetaZero) :
    (rhv2M9_environmentOfC3 M zZero).center = M.C3 zZero :=
  rfl

/-- The predecessor corridor is also canonical whenever C3 has positive rank. -/
theorem rhv2M9_noPrimeBetweenPredecessorCenter
    (M : TRHV2MasterCore)
    (zZero : TUpperNonTrivialZetaZero)
    (hRank : 0 < M.C3Rank zZero)
    (q : ℕ)
    (hq : Nat.Prime q)
    (hLeft : fnPrimePredecessor (M.C3Rank zZero) < q)
    (hRight : q < M.C3 zZero) :
    False := by
  let r := M.C3Rank zZero
  have hLeft' : fnPrimeAtRank (r - 1) < q := by
    simpa [r, fnPrimePredecessor] using hLeft
  have hRightRank : q < fnPrimeAtRank r := by
    simpa [r, M.C3_eq_primeAtRank zZero] using hRight
  have hSucc :
      fnPrimeSuccessor (r - 1) = fnPrimeAtRank r := by
    unfold fnPrimeSuccessor
    congr 1
    omega
  have hRight' : q < fnPrimeSuccessor (r - 1) := by
    rw [hSucc]
    exact hRightRank
  exact thm_noPrimeStrictlyBetweenSuccessivePrimes
    (r - 1) q hq hLeft' hRight'

/-! -------------------------------------------------------------------------
I4 / T2 — exact endpoint-attached member-sensitive event
--------------------------------------------------------------------------- -/

/-- T2 proposition with endpoints fixed to the C3 values already produced by
I1+T1.  No free prime pair can be substituted. -/
def PMemberSensitivePrimeEvent
    (M : TRHV2MasterCore)
    (E : TZeroPassage)
    (hEarlier :
      0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater :
      0 < rZeroHeight E.zZeroPassageLaterMember) : Prop :=
  PPassagePrimeEventCorrespondence E
    (M.C3 (tUpperPassageEarlier E hEarlier))
    (M.C3 (tUpperPassageLater E hLater))

/-- Exact Lean representation of the four closed semantic/mathematical blocks
needed before the already-implemented dynamics/non-fusion layers. -/
structure TRHV2ClosedMaster where
  core : TRHV2MasterCore

  /-- I4/T2: same passage, exact endpoint C3 values, strict order, empty
  corridor, and preservation of nullity/non-nullity. -/
  t2 :
    ∀ (E : TZeroPassage)
      (hEarlier :
        0 < rZeroHeight E.zZeroPassageEarlierMember)
      (hLater :
        0 < rZeroHeight E.zZeroPassageLaterMember),
      PMemberSensitivePrimeEvent core E hEarlier hLater

/-- Proof-carrying T2 event.  Every field is a proof of a concrete proposition;
there are no bare `Prop` placeholders. -/
structure TMemberSensitivePrimeEvent
    (M : TRHV2MasterCore)
    (E : TZeroPassage)
    (hEarlier :
      0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater :
      0 < rZeroHeight E.zZeroPassageLaterMember) where
  earlierPrime : ℕ
  laterPrime : ℕ
  earlierPrime_eq_C3 :
    earlierPrime = M.C3 (tUpperPassageEarlier E hEarlier)
  laterPrime_eq_C3 :
    laterPrime = M.C3 (tUpperPassageLater E hLater)
  correspondence :
    PPassagePrimeEventCorrespondence E earlierPrime laterPrime
  grammarRigid :
    ∀ (α : Type)
      (F :
        TCanonicalPrimeGrammar →
        TZeroPassage → ℕ → ℕ → α),
      F M.rhv2ZeroPrimeGrammar E earlierPrime laterPrime =
        F rhv2CanonicalPrimeGrammar E earlierPrime laterPrime

noncomputable def rhv2T2_memberSensitiveEvent
    (M : TRHV2ClosedMaster)
    (E : TZeroPassage)
    (hEarlier :
      0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater :
      0 < rZeroHeight E.zZeroPassageLaterMember) :
    TMemberSensitivePrimeEvent M.core E hEarlier hLater := by
  refine
    { earlierPrime := M.core.C3 (tUpperPassageEarlier E hEarlier)
      laterPrime := M.core.C3 (tUpperPassageLater E hLater)
      earlierPrime_eq_C3 := rfl
      laterPrime_eq_C3 := rfl
      correspondence := M.t2 E hEarlier hLater
      grammarRigid := ?_ }
  intro α F
  rw [M.core.rhv2M9_fullGrammar_eq]

theorem rhv2T2_order_to_prime_lt
    {M : TRHV2MasterCore}
    {E : TZeroPassage}
    {hEarlier :
      0 < rZeroHeight E.zZeroPassageEarlierMember}
    {hLater :
      0 < rZeroHeight E.zZeroPassageLaterMember}
    (ev : TMemberSensitivePrimeEvent M E hEarlier hLater) :
    ev.earlierPrime < ev.laterPrime :=
  ev.correspondence.2.2.1

theorem rhv2T2_noPrimeBetween
    {M : TRHV2MasterCore}
    {E : TZeroPassage}
    {hEarlier :
      0 < rZeroHeight E.zZeroPassageEarlierMember}
    {hLater :
      0 < rZeroHeight E.zZeroPassageLaterMember}
    (ev : TMemberSensitivePrimeEvent M E hEarlier hLater) :
    ∀ q : ℕ, Nat.Prime q →
      ev.earlierPrime < q → q < ev.laterPrime → False := by
  intro q hq hLeft hRight
  exact ev.correspondence.2.2.2.1 ⟨q, hq, hLeft, hRight⟩

theorem rhv2T2_nullityPreserved
    {M : TRHV2MasterCore}
    {E : TZeroPassage}
    {hEarlier :
      0 < rZeroHeight E.zZeroPassageEarlierMember}
    {hLater :
      0 < rZeroHeight E.zZeroPassageLaterMember}
    (ev : TMemberSensitivePrimeEvent M E hEarlier hLater) :
    PZeroPassageRelationNull E ↔
      ev.earlierPrime = ev.laterPrime :=
  ev.correspondence.2.2.2.2

/-- Every named semantic rigidity that is a deterministic observable of the
same passage, its exact endpoints and the complete prime grammar is transported
by M9.  This is the typed replacement for the former fake bare-Prop fields. -/
theorem rhv2T2_allDeterministicEventRigidities
    {M : TRHV2MasterCore}
    {E : TZeroPassage}
    {hEarlier :
      0 < rZeroHeight E.zZeroPassageEarlierMember}
    {hLater :
      0 < rZeroHeight E.zZeroPassageLaterMember}
    (ev : TMemberSensitivePrimeEvent M E hEarlier hLater)
    (α : Type)
    (F :
      TCanonicalPrimeGrammar →
      TZeroPassage → ℕ → ℕ → α) :
    F M.rhv2ZeroPrimeGrammar E ev.earlierPrime ev.laterPrime =
      F rhv2CanonicalPrimeGrammar E ev.earlierPrime ev.laterPrime :=
  ev.grammarRigid α F

/-! -------------------------------------------------------------------------
T2 consequences: corridor -> succession -> non-nullity -> positive zero gap
--------------------------------------------------------------------------- -/

theorem passage_C3_successive
    (M : TRHV2ClosedMaster)
    (E : TZeroPassage)
    (hEarlier :
      0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater :
      0 < rZeroHeight E.zZeroPassageLaterMember) :
    ∃ r : ℕ,
      M.core.C3 (tUpperPassageEarlier E hEarlier) =
          fnPrimeAtRank r ∧
        M.core.C3 (tUpperPassageLater E hLater) =
          fnPrimeSuccessor r := by
  exact primeEvents_successive_of_correspondence
    (M.t2 E hEarlier hLater)

theorem passage_zeroRelation_nonnull
    (M : TRHV2ClosedMaster)
    (E : TZeroPassage)
    (hEarlier :
      0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater :
      0 < rZeroHeight E.zZeroPassageLaterMember) :
    ¬ PZeroPassageRelationNull E :=
  zeroPassage_relation_nonnull_of_correspondence
    (M.t2 E hEarlier hLater)

theorem passage_zeroGap_positive
    (M : TRHV2ClosedMaster)
    (E : TZeroPassage)
    (hEarlier :
      0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater :
      0 < rZeroHeight E.zZeroPassageLaterMember) :
    0 < rZeroHeightGap E :=
  zeroPassage_heightGap_positive_of_correspondence
    (M.t2 E hEarlier hLater)

/-- QF-S25: the same stored middle zero yields the same C3 in both adjacent
passages.  Proof arguments for positivity cannot duplicate the member because
subtype proof fields are propositionally irrelevant. -/
theorem threeZeros_middleC3_shared
    (M : TRHV2ClosedMaster)
    (tThree : TThreeConsecutiveZeros)
    (hMiddle : 0 < rZeroHeight tThree.zMiddleZero) :
    let hLeft :
        0 <
          rZeroHeight
            (tZeroEarlierPassage tThree).zZeroPassageLaterMember := by
      simpa [tZeroEarlierPassage] using hMiddle
    let hRight :
        0 <
          rZeroHeight
            (tZeroLaterPassage tThree).zZeroPassageEarlierMember := by
      simpa [tZeroLaterPassage] using hMiddle
    M.core.C3
        (tUpperPassageLater (tZeroEarlierPassage tThree) hLeft) =
      M.core.C3
        (tUpperPassageEarlier (tZeroLaterPassage tThree) hRight) := by
  dsimp
  congr 1

/-- Mathematical master M12: three consecutive positive-height members map
to three consecutive canonical prime positions, with the same middle C3 in the
two adjacent edges. -/
theorem threeZeros_C3_consecutive
    (M : TRHV2ClosedMaster)
    (tThree : TThreeConsecutiveZeros)
    (hEarlier : 0 < rZeroHeight tThree.zEarlierZero)
    (hMiddle : 0 < rZeroHeight tThree.zMiddleZero)
    (hLater : 0 < rZeroHeight tThree.zLaterZero) :
    ∃ r : ℕ,
      M.core.C3 ⟨tThree.zEarlierZero, hEarlier⟩ =
          fnPrimeAtRank r ∧
      M.core.C3 ⟨tThree.zMiddleZero, hMiddle⟩ =
          fnPrimeAtRank (r + 1) ∧
      M.core.C3 ⟨tThree.zLaterZero, hLater⟩ =
          fnPrimeAtRank (r + 2) := by
  have hEarlierPassagePositive :
      0 <
        rZeroHeight
          (tZeroEarlierPassage tThree).zZeroPassageEarlierMember := by
    simpa [tZeroEarlierPassage] using hEarlier
  have hMiddleFromEarlierPositive :
      0 <
        rZeroHeight
          (tZeroEarlierPassage tThree).zZeroPassageLaterMember := by
    simpa [tZeroEarlierPassage] using hMiddle
  have hMiddleFromLaterPositive :
      0 <
        rZeroHeight
          (tZeroLaterPassage tThree).zZeroPassageEarlierMember := by
    simpa [tZeroLaterPassage] using hMiddle
  have hLaterPassagePositive :
      0 <
        rZeroHeight
          (tZeroLaterPassage tThree).zZeroPassageLaterMember := by
    simpa [tZeroLaterPassage] using hLater

  rcases passage_C3_successive M (tZeroEarlierPassage tThree)
      hEarlierPassagePositive hMiddleFromEarlierPositive with
    ⟨r0, hEarlierC3, hMiddleC3Left⟩
  rcases passage_C3_successive M (tZeroLaterPassage tThree)
      hMiddleFromLaterPositive hLaterPassagePositive with
    ⟨r1, hMiddleC3Right, hLaterC3⟩

  have hEarlierC3' :
      M.core.C3 ⟨tThree.zEarlierZero, hEarlier⟩ =
        fnPrimeAtRank r0 := by
    simpa [tZeroEarlierPassage, tUpperPassageEarlier] using hEarlierC3
  have hMiddleC3Left' :
      M.core.C3 ⟨tThree.zMiddleZero, hMiddle⟩ =
        fnPrimeSuccessor r0 := by
    simpa [tZeroEarlierPassage, tUpperPassageLater] using hMiddleC3Left
  have hMiddleC3Right' :
      M.core.C3 ⟨tThree.zMiddleZero, hMiddle⟩ =
        fnPrimeAtRank r1 := by
    simpa [tZeroLaterPassage, tUpperPassageEarlier] using hMiddleC3Right
  have hLaterC3' :
      M.core.C3 ⟨tThree.zLaterZero, hLater⟩ =
        fnPrimeSuccessor r1 := by
    simpa [tZeroLaterPassage, tUpperPassageLater] using hLaterC3

  have hRank :
      r1 = r0 + 1 := by
    apply thm_canonicalPrimeSequence_injective
    have hPrimeEq :
        fnPrimeAtRank r1 = fnPrimeSuccessor r0 :=
      hMiddleC3Right'.symm.trans hMiddleC3Left'
    simpa [fnPrimeSuccessor] using hPrimeEq

  refine ⟨r0, hEarlierC3', ?_, ?_⟩
  · simpa [fnPrimeSuccessor] using hMiddleC3Left'
  · rw [hLaterC3', hRank]
    simp [fnPrimeSuccessor, Nat.add_assoc]

/-! -------------------------------------------------------------------------
I5 — M14–M18 already implemented in Dynamics
--------------------------------------------------------------------------- -/

#check thm_zeroHeightGap_eq_pi_mul_densityDelta
#check thm_zeroHeightGap_eq_angularVelocityDelta
#check thm_density_strictGrowth_of_zeroHeightGap_positive
#check thm_angularVelocity_strictGrowth_of_zeroHeightGap_positive
#check thm_normalizedDiameter_strictDecrease_of_zeroHeightGap_positive
#check TCanonicalTowerPrimeState
#check thm_completeState_c_eq_density_mul_logPrime
#check thm_completeState_delta_c
#check rC3LogDisplacement
#check rPrimeGapFromC3Displacement
#check rTowerEdgeSpan

/-! -------------------------------------------------------------------------
I6 — M19 already implemented in NonFusion
--------------------------------------------------------------------------- -/

#check thm_completeContactData_injective
#check thm_distinctMembers_cannotFuse_completeContactData
#check thm_radialDefect_eq_zero_iff_half
#check thm_offMirror_radialDefect_product_negative
#check thm_towerState_distinctSources_ne
#check thm_compositeCells_distinctSources_ne

/-! -------------------------------------------------------------------------
Terminal composition: OFF contradiction and RH from the closed-master proof
object.  No positivity premise is introduced here.
--------------------------------------------------------------------------- -/

theorem offUpperZero_impossible
    (M : TRHV2ClosedMaster)
    (zOff : TOffCriticalLineUpperZero) : False := by
  rcases
    thm_offCriticalLineUpperZero_existsConsecutiveSameHeightPassage zOff with
    ⟨E, hEarlierFiber, hLaterFiber, _hDistinct,
      _hSameHeight, hGapZero, _hNull⟩

  have hSourcePositive :
      0 < rZeroHeight (zOffUpperOriginal zOff) :=
    zOff.zUpperZero.2

  have hEarlierPositive :
      0 < rZeroHeight E.zZeroPassageEarlierMember := by
    change rZeroHeight E.zZeroPassageEarlierMember =
      rZeroHeight (zOffUpperOriginal zOff) at hEarlierFiber
    simpa [hEarlierFiber] using hSourcePositive

  have hLaterPositive :
      0 < rZeroHeight E.zZeroPassageLaterMember := by
    change rZeroHeight E.zZeroPassageLaterMember =
      rZeroHeight (zOffUpperOriginal zOff) at hLaterFiber
    simpa [hLaterFiber] using hSourcePositive

  have hGapPositive :=
    passage_zeroGap_positive
      M E hEarlierPositive hLaterPositive

  linarith

theorem allUpperNontrivialZetaZerosOnCriticalLine
    (M : TRHV2ClosedMaster)
    (zZero : TUpperNonTrivialZetaZero) :
    rZeroRadialPosition zZero.1 = 1 / 2 := by
  by_contra hOff
  exact offUpperZero_impossible M ⟨zZero, hOff⟩

theorem RiemannHypothesis_of_closedMaster
    (M : TRHV2ClosedMaster) :
    RiemannHypothesis := by
  exact
    riemannHypothesis_of_allUpperNontrivialZetaZerosOnCriticalLine
      (fun z => allUpperNontrivialZetaZerosOnCriticalLine M z)

/-! -------------------------------------------------------------------------
Materialization gate
--------------------------------------------------------------------------- -/

/-- Exact proposition saying that the two closed normative masters have been
materialized as one closed Lean proof object. -/
def PClosedMasterMaterialized : Prop :=
  Nonempty TRHV2ClosedMaster

/-- Once the closed-master object is actually materialized, the final theorem
has no remaining scientific premise. -/
theorem RiemannHypothesis_of_closedMasterMaterialized
    (hMaster : PClosedMasterMaterialized) :
    RiemannHypothesis := by
  rcases hMaster with ⟨M⟩
  exact RiemannHypothesis_of_closedMaster M

/-! Surface audit. -/

#check TRHV2MasterCore
#check TRHV2ClosedMaster
#check TRHV2MasterCore.rhv2CanonicalTowerState
#check TRHV2MasterCore.rhv2T1_uniquePrimeLocalization
#check TRHV2MasterCore.rhv2ZeroPrimeGrammar
#check rhv2CanonicalPrimeGrammar
#check TRHV2MasterCore.rhv2M9_fullGrammar_eq
#check rhv2M9_environmentOfC3
#check rhv2T2_memberSensitiveEvent
#check rhv2T2_order_to_prime_lt
#check passage_C3_successive
#check threeZeros_middleC3_shared
#check passage_zeroGap_positive
#check offUpperZero_impossible
#check RiemannHypothesis_of_closedMaster

end RHV2Fresh
