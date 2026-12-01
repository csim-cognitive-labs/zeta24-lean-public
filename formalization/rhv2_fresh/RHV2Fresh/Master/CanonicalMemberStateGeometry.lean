/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CanonicalStateProducer

/-!
# RHV2 V3 — TOUR S2, geometry of the canonical member state

SEM_STEP = S2 of `docs/RHV2_STRATEGIE_LEAN.md`, section 3bis.2.

This module realises the exit contract `I2` of the semantic step S2 on an
ABSTRACT canonical member-state producer `P`.  Nothing here chooses `kappa` or
`m`; the step only states what the member's own state determines once those
projections are given, which is exactly what S2 is allowed to do:

~~~text
memberState  ->  leftContact / rightContact  ->  terminalCell  ->  inversion
~~~

The step delivers the rigidities `R2.1 .. R2.6` of the register 3ter on the
producer's own objects, in particular the transport of

~~~text
R2.5  same (m, C_-, C_+)  =>  same member
~~~

from the generic carrier `RHV2Fresh/Tower/Inversion.lean` to the producer, so
that the cell handed to S3 provably identifies its own member.

Causality is untouched: no prime, rank, count, `C3`, `psi` or prime history
appears anywhere in this file, and no `Classical.choose` is used.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

noncomputable section

namespace TCanonicalStateProducer

variable (P : TCanonicalStateProducer)

/-! ## R2.1 — contacts and cell are functions of the state alone

These four identities are definitional: the producer's contacts and cell are
literally read off `P.state z`, so no adapter can substitute another object. -/

@[simp]
theorem contactMinus_eq_state (z : TUpperNonTrivialZetaZero) :
    P.contactMinus z = (P.state z).contactMinus := rfl

@[simp]
theorem contactPlus_eq_state (z : TUpperNonTrivialZetaZero) :
    P.contactPlus z = (P.state z).contactPlus := rfl

@[simp]
theorem terminalCell_eq_state (z : TUpperNonTrivialZetaZero) :
    P.terminalCell z = (P.state z).terminalCell := rfl

@[simp]
theorem terminalCell_span (z : TUpperNonTrivialZetaZero) :
    (P.terminalCell z).span = P.span z := rfl

@[simp]
theorem terminalCell_startAddress (z : TUpperNonTrivialZetaZero) :
    (P.terminalCell z).startAddress = P.kappa z := rfl

/-! ## The two contacts are the cell's own boundaries -/

@[simp]
theorem terminalCell_left (z : TUpperNonTrivialZetaZero) :
    (P.terminalCell z).left = P.contactMinus z := rfl

@[simp]
theorem terminalCell_right (z : TUpperNonTrivialZetaZero) :
    (P.terminalCell z).right = P.contactPlus z := rfl

/-! ## Direct formulas of S2

`C_- = x_kappa` and `C_+ = x_{kappa+m}`, where `x_k = exp((phi + k*pi)/T)` is
the member's own algebraic axis. -/

/-- **`C_- = x_kappa`**, the entry incidence of the member's own Tower. -/
theorem leftContact_formula (z : TUpperNonTrivialZetaZero) :
    P.contactMinus z = rTowerIncidence z (P.kappa z) := rfl

/-- **`C_+ = x_{kappa+m}`**, the terminal incidence of the same Tower. -/
theorem rightContact_formula (z : TUpperNonTrivialZetaZero) :
    P.contactPlus z = rTowerIncidence z (P.kappa z + (P.span z : ℤ)) := rfl

/-- **`C_- = exp((phi + kappa*pi)/T)`**, fully expanded. -/
theorem leftContact_exp_formula (z : TUpperNonTrivialZetaZero) :
    P.contactMinus z =
      Real.exp ((rTowerPhase z + (P.kappa z : ℝ) * Real.pi) /
        rZeroHeight z.1) := rfl

/-- **`C_+ = exp((phi + (kappa+m)*pi)/T)`**, fully expanded. -/
theorem rightContact_exp_formula (z : TUpperNonTrivialZetaZero) :
    P.contactPlus z =
      Real.exp ((rTowerPhase z + ((P.kappa z + (P.span z : ℤ) : ℤ) : ℝ) * Real.pi) /
        rZeroHeight z.1) := rfl

/-! ## R2.2 and R2.3 — positivity and strict order -/

/-- **R2.2.**  `0 < C_-`: a contact is an exponential. -/
theorem leftContact_positive (z : TUpperNonTrivialZetaZero) :
    0 < P.contactMinus z :=
  thm_compositeTowerCell_left_positive (P.terminalCell z)

/-- `0 < C_+` likewise. -/
theorem rightContact_positive (z : TUpperNonTrivialZetaZero) :
    0 < P.contactPlus z :=
  thm_compositeTowerCell_right_positive (P.terminalCell z)

/-- **R2.3.**  `C_- < C_+`, from `T > 0` and `m > 0`. -/
theorem contacts_strictOrder (z : TUpperNonTrivialZetaZero) :
    P.contactMinus z < P.contactPlus z :=
  P.contactMinus_lt_contactPlus z

/-! ## R2.4 — the logarithmic diameter and the cell ratio -/

/-- **R2.4.**  `W = log (C_+/C_-) = m*pi/T`. -/
theorem logDiameter_formula (z : TUpperNonTrivialZetaZero) :
    Real.log (P.contactPlus z / P.contactMinus z) =
      (P.span z : ℝ) * Real.pi / rZeroHeight z.1 :=
  P.logDiameter_eq z

/-- **Cell ratio.**  `C_+/C_- = exp(m*pi/T)`.

This is the only handle S3 has on the cell: T1 is an assertion about the
number of primes in a multiplicative interval of exactly this ratio. -/
theorem cellRatio_formula (z : TUpperNonTrivialZetaZero) :
    P.contactPlus z / P.contactMinus z =
      Real.exp ((P.span z : ℝ) * Real.pi / rZeroHeight z.1) := by
  rw [← P.logDiameter_formula z, Real.exp_log]
  exact div_pos (P.rightContact_positive z) (P.leftContact_positive z)

/-- Multiplicative form of the same statement, free of division. -/
theorem rightContact_eq_ratio_mul_leftContact (z : TUpperNonTrivialZetaZero) :
    P.contactPlus z =
      Real.exp ((P.span z : ℝ) * Real.pi / rZeroHeight z.1) *
        P.contactMinus z := by
  rw [← P.cellRatio_formula z]
  exact (div_mul_cancel₀ _ (P.leftContact_positive z).ne').symm

/-- **Normalized diameter.**  `W/m = pi/T`, independent of the span.

This is why two members' cells are comparable without sharing a span. -/
theorem normalizedLogDiameter_formula (z : TUpperNonTrivialZetaZero) :
    (P.terminalCell z).normalizedLogDiameter =
      Real.pi / rZeroHeight z.1 := by
  have hSpan : (0 : ℝ) < (P.span z : ℝ) := by
    exact_mod_cast P.span_pos z
  rw [TCompositeTowerCell.normalizedLogDiameter,
    show (P.terminalCell z).logDiameter
        = (P.span z : ℝ) * Real.pi / rZeroHeight z.1 from P.logDiameter_eq z,
    P.terminalCell_span z]
  field_simp

/-! ## R2.5 — the contacts determine the member

The inversion is already kernel-proved on the generic carrier in
`RHV2Fresh/Tower/Inversion.lean`:

~~~text
T    = m*pi / (log C_+ - log C_-)
beta = T / tan (T * log C_-)
~~~

with `log C_+ - log C_-` positive by R2.4 and `m > 0`, and with the `pi`
periodicity of `tan` eliminating the integer `kappa`.  What S2 owes is the
TRANSPORT of that result onto the producer's own cells, which is what the two
theorems below do. -/

/-- **R2.5, recovery form.**  The member's height and radial position are
recovered from its own cell — no information is lost from member to cell. -/
theorem contacts_recover_coordinates (z : TUpperNonTrivialZetaZero) :
    (P.terminalCell z).recoveredHeight = rZeroHeight z.1 ∧
      (P.terminalCell z).recoveredRadialPosition = rZeroRadialPosition z.1 :=
  P.terminalCell_recovers_member z

/-- **R2.5, uniqueness form — the rigidity S3 consumes.**

Two members whose states have the same span and the same two contacts are the
same member: only one zero can occupy a given cell of the algebraic axis. -/
theorem contacts_determine_member
    {z w : TUpperNonTrivialZetaZero}
    (hSpan : P.span z = P.span w)
    (hLeft : P.contactMinus z = P.contactMinus w)
    (hRight : P.contactPlus z = P.contactPlus w) :
    z = w :=
  thm_sameCertifiedContactData_sameSourceZero
    (P.terminalCell z) (P.terminalCell w) hSpan hLeft hRight

/-- The cell is the member's own: its source zero is `z` itself. -/
@[simp]
theorem terminalCell_sourceZero' (z : TUpperNonTrivialZetaZero) :
    (P.terminalCell z).sourceZero = z := rfl

/-- **Injectivity of the cell map.**  Equal cells force equal members, so the
assignment `member -> terminal cell` never merges two members. -/
theorem terminalCell_injective
    {z w : TUpperNonTrivialZetaZero}
    (hCell : P.terminalCell z = P.terminalCell w) :
    z = w := by
  have h : (P.terminalCell z).sourceZero = (P.terminalCell w).sourceZero := by
    rw [hCell]
  rwa [P.terminalCell_sourceZero z, P.terminalCell_sourceZero w] at h

/-! ## R2.6 — the half-open convention

The cell carrier is `(C_-, C_+]`.  Both the prime count of S3 and the von
Mangoldt mass of its rigidification phase change if this becomes `[C_-, C_+]`,
so the convention is stated here and consumed unchanged downstream. -/

@[simp]
theorem terminalCell_carrier (z : TUpperNonTrivialZetaZero) :
    (P.terminalCell z).carrier =
      Set.Ioc (P.contactMinus z) (P.contactPlus z) := rfl

/-- Membership in the member's own cell, in contact form. -/
theorem mem_terminalCell_iff (z : TUpperNonTrivialZetaZero) (x : ℝ) :
    x ∈ (P.terminalCell z).carrier ↔
      P.contactMinus z < x ∧ x ≤ P.contactPlus z :=
  Iff.rfl

end TCanonicalStateProducer

/-! ## Exit contract I2 — surface audit

Everything S3 is entitled to consume from S2, and nothing more. -/

section ExitContractI2

#check @TCanonicalStateProducer.leftContact_formula
#check @TCanonicalStateProducer.rightContact_formula
#check @TCanonicalStateProducer.leftContact_positive
#check @TCanonicalStateProducer.contacts_strictOrder
#check @TCanonicalStateProducer.logDiameter_formula
#check @TCanonicalStateProducer.cellRatio_formula
#check @TCanonicalStateProducer.normalizedLogDiameter_formula
#check @TCanonicalStateProducer.contacts_recover_coordinates
#check @TCanonicalStateProducer.contacts_determine_member
#check @TCanonicalStateProducer.terminalCell_injective
#check @TCanonicalStateProducer.mem_terminalCell_iff

end ExitContractI2

end

end RHV2Fresh
