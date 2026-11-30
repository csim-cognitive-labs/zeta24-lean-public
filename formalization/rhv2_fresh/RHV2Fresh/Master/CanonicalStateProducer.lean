/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CanonicalOccurrenceConstraints
import RHV2Fresh.Master.PassageRigidities
import RHV2Fresh.Zero.FiberOrder

/-!
# RHV2 master — Bloc A, the canonical chain that starts at the zero

ACTIVE_ROUTE — replacement interface for master joint #1.

The V3 masters fix one causal order and forbid its reverse:

~~~text
genuine zero
  → its own canonical Tower state (kappa, m)
  → the contacts of that same state
  → the terminal cell of those same contacts
  → T1 on that exact cell
  → the unique canonical prime C3
  → the member's place in the prime history
~~~

`Master/DirectMasterTranscription.lean` currently inverts this: its
`PCanonicalAnchorProduction` requires `(fnPrimeAtAnchor z : ℝ) = fnAnchor z`, so the anchor IS a
prime and `kappa` is prime-selected.  That interface must be REPLACED, not proved.

This module is the replacement, and it is prime-free BY TYPE rather than by inspection: a
`TCanonicalStateProducer` is a function whose only input is the zero, so no prime, rank, count,
`C3`, `T1` or `psi` can enter the construction of `kappa`, `m`, the contacts or the cell.  T1 is
then a PROPERTY of a producer, never a field of the state, and `C3` is extracted from a proof of
that property — exactly the order the masters demand.

Nothing here is hard-coded: `span` is whatever the producer says, and `span_pos` travels with
the state rather than being fixed to `1` by `rfl`.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

noncomputable section

/-- **Bloc A input.**  A canonical state producer assigns to every genuine upper zero its own
intrinsic Tower state.  The type is the guarantee: the only argument is the member itself. -/
structure TCanonicalStateProducer where
  state : ∀ z : TUpperNonTrivialZetaZero, TCanonicalTowerState z

namespace TCanonicalStateProducer

variable (P : TCanonicalStateProducer)

/-! ## Step 1 — the zero owns its state, and `kappa, m` are its projections -/

/-- Intrinsic entry incidence of the member's own state. -/
def kappa (z : TUpperNonTrivialZetaZero) : ℤ := (P.state z).kappa

/-- Intrinsic positive span of the member's own state. -/
def span (z : TUpperNonTrivialZetaZero) : ℕ := (P.state z).span

/-- `m > 0` is carried by the state, never hard-coded. -/
theorem span_pos (z : TUpperNonTrivialZetaZero) : 0 < P.span z := (P.state z).span_pos

/-- The terminal address is exactly `kappa + m` of the same state. -/
theorem terminalAddress_eq (z : TUpperNonTrivialZetaZero) :
    (P.state z).terminalAddress = P.kappa z + (P.span z : ℤ) := rfl

/-! ## Step 2 — the same state determines the two contacts -/

/-- Entry contact `C₋ = x_kappa` of the member's own state. -/
def contactMinus (z : TUpperNonTrivialZetaZero) : ℝ := (P.state z).contactMinus

/-- Terminal contact `C₊ = x_{kappa+m}` of the same state. -/
def contactPlus (z : TUpperNonTrivialZetaZero) : ℝ := (P.state z).contactPlus

theorem contactMinus_lt_contactPlus (z : TUpperNonTrivialZetaZero) :
    P.contactMinus z < P.contactPlus z :=
  TCanonicalTowerState.contactMinus_lt_contactPlus (P.state z)

/-! ## Step 3 — the same contacts determine the terminal cell -/

/-- The terminal cell of the member, read off the same state. -/
def terminalCell (z : TUpperNonTrivialZetaZero) : TCompositeTowerCell :=
  (P.state z).terminalCell

/-- The cell is the member's own: it is built on `z` as source zero. -/
theorem terminalCell_sourceZero (z : TUpperNonTrivialZetaZero) :
    (P.terminalCell z).sourceZero = z := rfl

/-- The cell's log-diameter is exactly `m * pi / T`, so the cell's RATIO is
`exp (m * pi / T)`.  This is the quantity every arithmetic requirement below is about. -/
theorem logDiameter_eq (z : TUpperNonTrivialZetaZero) :
    (P.terminalCell z).logDiameter =
      (P.span z : ℝ) * Real.pi / rZeroHeight z.1 :=
  TCanonicalTowerState.logDiameter_eq_span_pi_over_height (P.state z)

/-- **No information is lost going from the member to its cell.**  The two contacts recover the
member's height and radial position, so the cell really is a faithful coordinate of the same
zero and not a separate object glued on afterwards. -/
theorem terminalCell_recovers_member (z : TUpperNonTrivialZetaZero) :
    (P.terminalCell z).recoveredHeight = rZeroHeight z.1 ∧
      (P.terminalCell z).recoveredRadialPosition = rZeroRadialPosition z.1 :=
  TCanonicalTowerState.contacts_recover_member (P.state z)

/-! ## Step 4 — T1 as a PROPERTY of the producer -/

/-- **T1 for a producer.**  Every member's terminal cell carries exactly one prime.

This is a proposition ABOUT a producer, never a field of the state: §2.2 of the Lean master
forbids a structure from storing a conclusion it is supposed to produce. -/
def PT1 : Prop := ∀ z : TUpperNonTrivialZetaZero, PCanonicalTerminalPrimeCountOne (P.state z)

/-- The two independent arithmetic halves of T1.  Separating them is what makes the remaining
obstruction visible: they pull the cell ratio in opposite directions. -/
def PCellsInhabited : Prop :=
  ∀ z : TUpperNonTrivialZetaZero, ∃ p : ℕ,
    Nat.Prime p ∧ P.contactMinus z < (p : ℝ) ∧ (p : ℝ) ≤ P.contactPlus z

/-- No terminal cell carries two distinct primes. -/
def PCellsUnique : Prop :=
  ∀ (z : TUpperNonTrivialZetaZero) (p q : ℕ),
    Nat.Prime p → P.contactMinus z < (p : ℝ) → (p : ℝ) ≤ P.contactPlus z →
    Nat.Prime q → P.contactMinus z < (q : ℝ) → (q : ℝ) ≤ P.contactPlus z →
    p = q

/-- **T1 splits exactly into existence and uniqueness.** -/
theorem PT1_iff_inhabited_and_unique :
    P.PT1 ↔ P.PCellsInhabited ∧ P.PCellsUnique := by
  constructor
  · intro hT1
    refine ⟨fun z => ?_, fun z p q hp hp1 hp2 hq hq1 hq2 => ?_⟩
    · obtain ⟨p, hp, _⟩ :=
        (thm_canonicalTerminalPrimeCountOne_iff_existsUnique (P.state z)).mp (hT1 z)
      exact ⟨p, hp⟩
    · obtain ⟨r, _, hr⟩ :=
        (thm_canonicalTerminalPrimeCountOne_iff_existsUnique (P.state z)).mp (hT1 z)
      rw [hr p ⟨hp, hp1, hp2⟩, hr q ⟨hq, hq1, hq2⟩]
  · rintro ⟨hEx, hUn⟩ z
    rw [thm_canonicalTerminalPrimeCountOne_iff_existsUnique]
    obtain ⟨p, hp, hp1, hp2⟩ := hEx z
    exact ⟨p, ⟨hp, hp1, hp2⟩, fun q ⟨hq, hq1, hq2⟩ => hUn z q p hq hq1 hq2 hp hp1 hp2⟩

/-! ## Step 5 — `C3` extracted from a PROOF of T1, never assumed -/

/-- The canonical prime of each member, read off the member's own terminal cell. -/
noncomputable def c3 (h : P.PT1) : TMemberPrimeImage :=
  fun z => canonicalC3OfState (P.state z) (h z)

theorem c3_prime (h : P.PT1) (z : TUpperNonTrivialZetaZero) : Nat.Prime (P.c3 h z) :=
  (canonicalC3OfState_spec (P.state z) (h z)).1

theorem c3_mem_cell (h : P.PT1) (z : TUpperNonTrivialZetaZero) :
    P.contactMinus z < (P.c3 h z : ℝ) ∧ (P.c3 h z : ℝ) ≤ P.contactPlus z :=
  (canonicalC3OfState_spec (P.state z) (h z)).2

/-- `C3` is the ONLY prime of the cell: any prime of the same cell is it. -/
theorem c3_unique (h : P.PT1) (z : TUpperNonTrivialZetaZero) {p : ℕ}
    (hp : Nat.Prime p) (h1 : P.contactMinus z < (p : ℝ)) (h2 : (p : ℝ) ≤ P.contactPlus z) :
    p = P.c3 h z := by
  obtain ⟨hEx, hUn⟩ := (P.PT1_iff_inhabited_and_unique).mp h
  exact hUn z p (P.c3 h z) hp h1 h2 (P.c3_prime h z) (P.c3_mem_cell h z).1 (P.c3_mem_cell h z).2

/-! ## Step 6 — the member's place in the unique prime history -/

/-- The zero-based rank of the member's canonical prime: its PLACE in the prime history. -/
noncomputable def c3Rank (h : P.PT1) (z : TUpperNonTrivialZetaZero) : ℕ :=
  canonicalC3RankOfState (P.state z) (h z)

/-- The place really addresses the same prime in the canonical history. -/
theorem c3_eq_primeAtRank (h : P.PT1) (z : TUpperNonTrivialZetaZero) :
    P.c3 h z = fnPrimeAtRank (P.c3Rank h z) :=
  canonicalC3OfState_eq_primeAtRank (P.state z) (h z)

/-- Distinct places give distinct primes and conversely: the place determines the prime. -/
theorem c3_eq_iff_c3Rank_eq (h : P.PT1) (z w : TUpperNonTrivialZetaZero) :
    P.c3 h z = P.c3 h w ↔ P.c3Rank h z = P.c3Rank h w := by
  constructor
  · intro hEq
    unfold c3Rank canonicalC3RankOfState
    rw [show canonicalC3OfState (P.state z) (h z) = canonicalC3OfState (P.state w) (h w) from hEq]
  · intro hEq
    rw [P.c3_eq_primeAtRank h z, P.c3_eq_primeAtRank h w, hEq]

/-! ## Step 7 — what the ORDER still demands of a producer

Everything above is unconditional.  The order rigidity of §23 is a further requirement on the
producer, and it is the one that is NOT free: it forces `C3` to move. -/

/-- Order rigidity as a requirement on the producer itself. -/
def PC3Increasing (h : P.PT1) : Prop :=
  ∀ z w : TUpperNonTrivialZetaZero,
    PZeroMemberPrecedes z.1 w.1 → P.c3 h z < P.c3 h w

/-- Under order rigidity, two ordered members have DISTINCT canonical primes, hence distinct
places.  This is the "successifs / distincts" step of the terminal chain, and it is a theorem
about the producer rather than an assumption. -/
theorem c3_ne_of_precedes (h : P.PT1) (hOrd : P.PC3Increasing h)
    {z w : TUpperNonTrivialZetaZero} (hzw : PZeroMemberPrecedes z.1 w.1) :
    P.c3 h z ≠ P.c3 h w :=
  Nat.ne_of_lt (hOrd z w hzw)

theorem c3Rank_ne_of_precedes (h : P.PT1) (hOrd : P.PC3Increasing h)
    {z w : TUpperNonTrivialZetaZero} (hzw : PZeroMemberPrecedes z.1 w.1) :
    P.c3Rank h z ≠ P.c3Rank h w := by
  intro hEq
  exact P.c3_ne_of_precedes h hOrd hzw ((P.c3_eq_iff_c3Rank_eq h z w).mpr hEq)

end TCanonicalStateProducer

end

end RHV2Fresh
