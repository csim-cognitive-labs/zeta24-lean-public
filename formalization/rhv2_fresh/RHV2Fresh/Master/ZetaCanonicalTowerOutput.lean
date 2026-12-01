/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CanonicalTower

/-!
# RHV2 Fresh — M4 (V4): the canonical zeta/Tower output of a genuine member

Authority order: `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md` (section XXIII, §§57–66), then
`docs/RHV2_STRATEGIE_LEAN.md` (STRATÉGIE ACTIVE V4, §§A–S).

```text
M4_MASTER_STATUS = CLOSED / ACQUIRED
M4_LEAN_STATUS   = REPRESENTATION / TRANSCRIPTION
```

The V4 reading is ontological, not a search.  A member is a genuine zeta
event; `kappa` and `m` are the *discrete coordinates* of the already-closed
canonical Tower state of that same event, exactly as `beta` and `T` are its
continuous coordinates.  They are never rediscovered after the zero, never
chosen by a prime, a count, `psi` or `C3`.

This module therefore transcribes the canonical output as an **operator**

    O : (z : TUpperNonTrivialZetaZero) -> (kappa z, m z, m z > 0)

and derives *everything else* from `z` together with `O`, as projections:

```text
continuous   beta, T, phi, alpha, omega, nu          (from z alone)
discrete     kappa, m, terminal address              (from O)
contacts     C-, C+                                  (projections)
cell         I_C = (C-, C+]                          (projection)
```

The old `TCanonicalTowerState` remains available as the per-member record, but
the active route now speaks about the **operator**: a single `O` is threaded
through the whole chain, so no downstream module can re-choose a window, and no
two blocks can silently refer to two different Towers.  That is the concrete
meaning of "the Tower is member-unique".

## Direct and inverse, both carried (master §62, Lean V4 §E)

Every master identity is a theorem here:

```text
W          = log(C+/C-)  = m*pi/T = m/nu
W_hat      = W/m         = pi/T   = 1/nu
T          = m*pi / (log C+ - log C-)
T log C-   = phi + kappa*pi
kappa      = (T log C- - phi)/pi          and it IS the integer kappa
m          = (T/pi)(log C+ - log C-)      and it IS the natural m > 0
beta       = T / tan(T log C-)            branch certified by the integer kappa
```

The inversion does not select contacts.  It certifies that the continuous,
discrete and contact readings are three readings of **one** member, and it
yields the provenance rigidity used later by M9-PROV:

    same canonical span and contacts  ->  same source zero.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

/-! ## 1. The canonical output operator -/

/-- **The canonical zeta/Tower output operator of master §60.**

Its two fields are the discrete coordinates that the closed M4 attaches to each
genuine member.  They are functions of the member: a member does not receive a
window, it *has* one.  Nothing in this structure mentions a prime, a count,
`psi`, `C3`, or a reference to search from. -/
structure TZetaCanonicalTowerOperator where
  /-- Entry address `kappa(rho)` of the member's own Tower. -/
  kappa : TUpperNonTrivialZetaZero → ℤ
  /-- Canonical number of stages `m(rho)`. -/
  span : TUpperNonTrivialZetaZero → ℕ
  /-- The canonical stage count is strictly positive. -/
  span_pos : ∀ z : TUpperNonTrivialZetaZero, 0 < span z

namespace TZetaCanonicalTowerOperator

variable (O : TZetaCanonicalTowerOperator) (z : TUpperNonTrivialZetaZero)

/-! ### Continuous projections (master §59) — functions of the member alone

Each carries the operator argument so that the API always names *which*
canonical output is being read, even though these six readings depend on the
member only.  The operator binder is therefore deliberately unused. -/

section ContinuousProjections
set_option linter.unusedVariables false

/-- `beta = Re rho`.  The operator argument is carried on every projection so
that the API always names *which* canonical output is being read. -/
noncomputable def radialPosition
    (O : TZetaCanonicalTowerOperator) (z : TUpperNonTrivialZetaZero) : ℝ :=
  rZeroRadialPosition z.1

/-- `T = Im rho`, simultaneously the height and the angular speed `omega`. -/
noncomputable def height
    (O : TZetaCanonicalTowerOperator) (z : TUpperNonTrivialZetaZero) : ℝ :=
  rZeroHeight z.1

/-- `phi = arctan(T/beta)`. -/
noncomputable def phase
    (O : TZetaCanonicalTowerOperator) (z : TUpperNonTrivialZetaZero) : ℝ :=
  rTowerPhase z

/-- `alpha = phi/pi`. -/
noncomputable def reducedPhase
    (O : TZetaCanonicalTowerOperator) (z : TUpperNonTrivialZetaZero) : ℝ :=
  rTowerReducedPhase z

/-- `omega = T`. -/
noncomputable def angularSpeed
    (O : TZetaCanonicalTowerOperator) (z : TUpperNonTrivialZetaZero) : ℝ :=
  rZeroHeight z.1

/-- `nu = T/pi`. -/
noncomputable def density
    (O : TZetaCanonicalTowerOperator) (z : TUpperNonTrivialZetaZero) : ℝ :=
  rTowerDensity z

end ContinuousProjections

/-! ### Discrete projections (master §60) -/

/-- Terminal address `kappa + m`. -/
def terminalAddress : ℤ := O.kappa z + (O.span z : ℤ)

/-! ### Contact and cell projections (master §61) -/

/-- The canonical terminal cell of the member, as a composite Tower cell. -/
def cell : TCompositeTowerCell :=
  tCompositeTowerCell z (O.kappa z) (O.span z) (O.span_pos z)

/-- `C_- = x_kappa`. -/
noncomputable def contactMinus : ℝ := (O.cell z).left

/-- `C_+ = x_{kappa+m}`. -/
noncomputable def contactPlus : ℝ := (O.cell z).right

/-- The half-open canonical cell `I_C = (C_-, C_+]`. -/
noncomputable def cellCarrier : Set ℝ := (O.cell z).carrier

/-! ## 2. Forward identities (master §§59–61) -/

@[simp]
theorem cell_sourceZero : (O.cell z).sourceZero = z := rfl

@[simp]
theorem cell_startAddress : (O.cell z).startAddress = O.kappa z := rfl

@[simp]
theorem cell_span : (O.cell z).span = O.span z := rfl

/-- `omega` is the member's height. -/
theorem angularSpeed_eq_height : O.angularSpeed z = O.height z := rfl

/-- `nu = T/pi`. -/
theorem density_eq_height_div_pi :
    O.density z = O.height z / Real.pi := rfl

/-- `alpha = phi/pi`. -/
theorem reducedPhase_eq_phase_div_pi :
    O.reducedPhase z = O.phase z / Real.pi := rfl

/-- The member's height is strictly positive. -/
theorem height_positive : 0 < O.height z := thm_towerHeight_positive z

/-- The half-turn density is strictly positive. -/
theorem density_positive : 0 < O.density z :=
  div_pos (thm_towerHeight_positive z) Real.pi_pos

/-- **Incidence law**: `T log x_k = phi + k pi`. -/
theorem incidence_phaseEquation (kAddress : ℤ) :
    O.height z * Real.log (rTowerIncidence z kAddress) =
      O.phase z + (kAddress : ℝ) * Real.pi := by
  exact (tHarmonicTowerTransport z).incidenceAt_phaseEquation kAddress

/-- **`C_-` is the incidence at the entry address.** -/
theorem contactMinus_eq_incidence :
    O.contactMinus z = rTowerIncidence z (O.kappa z) := rfl

/-- **`C_+` is the incidence at the terminal address.** -/
theorem contactPlus_eq_incidence :
    O.contactPlus z = rTowerIncidence z (O.terminalAddress z) := rfl


/-- **The Tower inclination is the tangential phase fixed by the same member.**
This is the direct master identity `phi = arctan(T / beta)`: the radial
coordinate and height of the genuine zero determine the inclination before any
prime-side readout. -/
theorem phase_eq_arctan_height_div_radialPosition :
    O.phase z = Real.arctan (O.height z / O.radialPosition z) :=
  rfl

/-- **Explicit tangential formula for the entry contact.**
The entry contact is not an independent datum: once the member and its intrinsic
entry address are fixed, the ray law determines it exactly. -/
theorem contactMinus_exp_formula :
    O.contactMinus z =
      Real.exp
        ((O.phase z + (O.kappa z : ℝ) * Real.pi) / O.height z) := by
  simp [contactMinus, cell, TCompositeTowerCell.left, rTowerIncidence,
    rTowerLogIncidence, phase, height, thm_compositeTowerCell_sourceZero,
    thm_compositeTowerCell_startAddress, thm_compositeTowerCell_span]

/-- **Explicit tangential formula for the terminal contact.**
The last ray is the incidence at `kappa + m`; therefore `C_+` is determined
by the same member, inclination, entry address and positive stage count. -/
theorem contactPlus_exp_formula :
    O.contactPlus z =
      Real.exp
        ((O.phase z +
            ((O.kappa z : ℝ) + (O.span z : ℝ)) * Real.pi) /
          O.height z) := by
  simp [contactPlus, cell, TCompositeTowerCell.right, rTowerIncidence,
    rTowerLogIncidence, phase, height, terminalAddress,
    thm_compositeTowerCell_sourceZero,
    thm_compositeTowerCell_startAddress, thm_compositeTowerCell_span]

/-- **The two terminal contacts are projections of one tangential Tower state.**
This packages §§60–61 without adding any selector or arithmetic input. -/
theorem contacts_tangential_formula :
    O.contactMinus z =
        Real.exp
          ((O.phase z + (O.kappa z : ℝ) * Real.pi) / O.height z) ∧
      O.contactPlus z =
        Real.exp
          ((O.phase z +
              ((O.kappa z : ℝ) + (O.span z : ℝ)) * Real.pi) /
            O.height z) :=
  ⟨O.contactMinus_exp_formula z, O.contactPlus_exp_formula z⟩

/-- Both contacts lie on the positive algebraic axis. -/
theorem contactMinus_positive : 0 < O.contactMinus z :=
  thm_compositeTowerCell_left_positive (O.cell z)

theorem contactPlus_positive : 0 < O.contactPlus z :=
  thm_compositeTowerCell_right_positive (O.cell z)

/-- **`C_- < C_+`**, because `m > 0` and `T > 0`. -/
theorem contacts_strictOrder : O.contactMinus z < O.contactPlus z :=
  thm_compositeTowerCell_strictOrder (O.cell z)

/-- The canonical cell is exactly `(C_-, C_+]`. -/
theorem cellCarrier_eq_Ioc :
    O.cellCarrier z = Set.Ioc (O.contactMinus z) (O.contactPlus z) := rfl

/-- The entry contact satisfies the master's phase equation. -/
theorem contactMinus_phaseEquation :
    O.height z * Real.log (O.contactMinus z) =
      O.phase z + (O.kappa z : ℝ) * Real.pi :=
  thm_compositeTowerCell_leftContact_phaseEquation (O.cell z)

/-- The terminal contact satisfies the master's phase equation at `kappa + m`. -/
theorem contactPlus_phaseEquation :
    O.height z * Real.log (O.contactPlus z) =
      O.phase z + ((O.kappa z : ℝ) + (O.span z : ℝ)) * Real.pi := by
  have hEq :
      O.contactPlus z = rTowerIncidence z (O.kappa z + (O.span z : ℤ)) := rfl
  rw [hEq, O.incidence_phaseEquation z]
  push_cast
  ring

/-! ## 3. Inverse identities (master §62, Lean V4 §E) -/

/-- **Logarithmic diameter** `W = m pi / T`. -/
theorem logDiameter_eq :
    Real.log (O.contactPlus z) - Real.log (O.contactMinus z) =
      (O.span z : ℝ) * Real.pi / O.height z := by
  have hHeight : O.height z ≠ 0 := (O.height_positive z).ne'
  have hMinus := O.contactMinus_phaseEquation z
  have hPlus := O.contactPlus_phaseEquation z
  field_simp
  nlinarith [hMinus, hPlus]

/-- **Normalized diameter** `W_hat = pi / T = 1/nu`, independent of `m`. -/
theorem normalizedLogDiameter_eq :
    (Real.log (O.contactPlus z) - Real.log (O.contactMinus z)) /
        (O.span z : ℝ) = Real.pi / O.height z := by
  have hSpan : ((O.span z : ℝ)) ≠ 0 := by
    exact_mod_cast (O.span_pos z).ne'
  rw [O.logDiameter_eq z]
  field_simp

/-- The logarithmic diameter is strictly positive. -/
theorem logDiameter_positive :
    0 < Real.log (O.contactPlus z) - Real.log (O.contactMinus z) := by
  rw [O.logDiameter_eq z]
  have hSpan : (0 : ℝ) < (O.span z : ℝ) := by
    exact_mod_cast O.span_pos z
  exact div_pos (mul_pos hSpan Real.pi_pos) (O.height_positive z)

/-- **Height inversion** `T = m pi / (log C_+ - log C_-)`. -/
theorem height_eq_span_pi_div_logDiameter :
    O.height z =
      (O.span z : ℝ) * Real.pi /
        (Real.log (O.contactPlus z) - Real.log (O.contactMinus z)) := by
  have hSpan : ((O.span z : ℝ)) ≠ 0 := by
    exact_mod_cast (O.span_pos z).ne'
  rw [O.logDiameter_eq z]
  field_simp

/-- **Span inversion** `m = (T/pi)(log C_+ - log C_-)`: the real number computed
from the contacts is exactly the canonical natural stage count. -/
theorem span_eq_density_mul_logDiameter :
    (O.height z / Real.pi) *
        (Real.log (O.contactPlus z) - Real.log (O.contactMinus z)) =
      (O.span z : ℝ) := by
  rw [O.logDiameter_eq z]
  have hHeight : O.height z ≠ 0 := (O.height_positive z).ne'
  have hSpan : ((O.span z : ℝ)) ≠ 0 := by
    exact_mod_cast (O.span_pos z).ne'
  field_simp

/-- The inverted span is a strictly positive natural number. -/
theorem span_inverted_pos : 0 < O.span z := O.span_pos z

/-- **Address inversion** `kappa = (T log C_- - phi)/pi`: the real number
computed from the entry contact is exactly the canonical integer address. -/
theorem kappa_eq_entry_quotient :
    (O.height z * Real.log (O.contactMinus z) - O.phase z) / Real.pi =
      (O.kappa z : ℝ) := by
  rw [O.contactMinus_phaseEquation z]
  field_simp
  ring

/-- The inverted address is certified integral: it is the image of `kappa z`. -/
theorem kappa_inverted_isInteger :
    ∃ k : ℤ,
      (O.height z * Real.log (O.contactMinus z) - O.phase z) / Real.pi =
        (k : ℝ) :=
  ⟨O.kappa z, O.kappa_eq_entry_quotient z⟩

/-- **Radial inversion** `beta = T / tan(T log C_-)`, with the tangential branch
certified by the integer address. -/
theorem radialPosition_eq_height_div_tan :
    O.height z / Real.tan (O.height z * Real.log (O.contactMinus z)) =
      O.radialPosition z := by
  have hTan :
      Real.tan (rZeroHeight (O.cell z).sourceZero.1 *
          Real.log (O.cell z).left) =
        rZeroHeight (O.cell z).sourceZero.1 /
          rZeroRadialPosition (O.cell z).sourceZero.1 :=
    thm_compositeTowerCell_tan_leftContact_eq_height_over_radialPosition
      (O.cell z)
  show rZeroHeight z.1 /
      Real.tan (rZeroHeight z.1 * Real.log (O.cell z).left) = _
  rw [show rZeroHeight z.1 = rZeroHeight (O.cell z).sourceZero.1 from rfl, hTan]
  have hBeta : 0 < rZeroRadialPosition z.1 :=
    thm_towerRadialPosition_positive z
  show rZeroHeight z.1 / (rZeroHeight z.1 / rZeroRadialPosition z.1) =
    rZeroRadialPosition z.1
  rw [div_div_eq_mul_div, div_eq_iff (thm_towerHeight_positive z).ne']
  ring

/-- **Complete inversion.**  The contacts plus the certified span recover the
member's own continuous coordinates. -/
theorem inversion_recovers_member :
    (O.span z : ℝ) * Real.pi /
        (Real.log (O.contactPlus z) - Real.log (O.contactMinus z)) =
      O.height z ∧
    O.height z / Real.tan (O.height z * Real.log (O.contactMinus z)) =
      O.radialPosition z :=
  ⟨(O.height_eq_span_pi_div_logDiameter z).symm,
    O.radialPosition_eq_height_div_tan z⟩

/-! ## 4. Provenance rigidity (Lean V4 §K, mission §13)

The inversion is what forbids member-to-member substitution downstream: the
complete canonical Tower/contact data of a member determine that member. -/

/-- **Same complete canonical Tower/contact data implies the same source
zero.**  Contrapositive: two distinct members can never present the same
canonical span together with the same two contacts. -/
theorem sameCanonicalData_sameMember
    {zLeft zRight : TUpperNonTrivialZetaZero}
    (hSpan : O.span zLeft = O.span zRight)
    (hMinus : O.contactMinus zLeft = O.contactMinus zRight)
    (hPlus : O.contactPlus zLeft = O.contactPlus zRight) :
    zLeft = zRight :=
  thm_sameCertifiedContactData_sameSourceZero
    (O.cell zLeft) (O.cell zRight) hSpan hMinus hPlus

/-- Contrapositive form, the one M9-PROV consumes: distinct members are
separated by their own canonical data. -/
theorem distinctMembers_distinctCanonicalData
    {zLeft zRight : TUpperNonTrivialZetaZero}
    (hNe : zLeft ≠ zRight) :
    O.span zLeft ≠ O.span zRight ∨
      O.contactMinus zLeft ≠ O.contactMinus zRight ∨
      O.contactPlus zLeft ≠ O.contactPlus zRight := by
  by_contra hAll
  push Not at hAll
  exact hNe (O.sameCanonicalData_sameMember hAll.1 hAll.2.1 hAll.2.2)

/-! ## 5. Bridge to the per-member record

`TCanonicalTowerState` stays available so that the already-proved T1 layer
applies verbatim to the canonical output.  The bridge is definitional: the
record of the operator at `z` has exactly the operator's coordinates. -/

/-- The per-member canonical record produced by the operator. -/
def state : TCanonicalTowerState z where
  kappa := O.kappa z
  span := O.span z
  span_pos := O.span_pos z

@[simp]
theorem state_kappa : (O.state z).kappa = O.kappa z := rfl

@[simp]
theorem state_span : (O.state z).span = O.span z := rfl

@[simp]
theorem state_terminalCell : (O.state z).terminalCell = O.cell z := rfl

@[simp]
theorem state_contactMinus : (O.state z).contactMinus = O.contactMinus z := rfl

@[simp]
theorem state_contactPlus : (O.state z).contactPlus = O.contactPlus z := rfl

end TZetaCanonicalTowerOperator

/-! Surface audit. -/

#check TZetaCanonicalTowerOperator
#check TZetaCanonicalTowerOperator.contacts_strictOrder
#check TZetaCanonicalTowerOperator.logDiameter_eq
#check TZetaCanonicalTowerOperator.height_eq_span_pi_div_logDiameter
#check TZetaCanonicalTowerOperator.kappa_eq_entry_quotient
#check TZetaCanonicalTowerOperator.span_eq_density_mul_logDiameter
#check TZetaCanonicalTowerOperator.radialPosition_eq_height_div_tan
#check TZetaCanonicalTowerOperator.sameCanonicalData_sameMember

end RHV2Fresh
