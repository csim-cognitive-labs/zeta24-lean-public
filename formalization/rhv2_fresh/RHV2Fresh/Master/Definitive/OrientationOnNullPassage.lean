/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.Definitive.NullPassageEquivalence
import RHV2Fresh.Master.NonFusion

/-!
# RHV2 Tour 8 — what the prime order forces on the discrete terminal address

Authority: RHV2 V3 masters — `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, `docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, `docs/RHV2_STRATEGIE_LEAN.md`.

On a genuine **null** passage the two endpoints share one height and are
ordered by radial position alone, so master §16's
`dphi/dbeta = -T/(beta^2+T^2) < 0` makes the *earlier* member carry the
*larger* tangential phase — already proved as
`thm_nullZeroPassage_earlierPhase_gt` (`Master/SemanticProofChain.lean`).
Meanwhile the prime order forces the *terminal contact* forward, already
proved as `thm_centralPrimeStrictOrder_forces_contactPlus_strictOrder`.

The two constraints pull in opposite directions on the continuous part, so the
discrete part must absorb the difference. This file measures exactly how much,
with no new hypothesis and no new definition: `O.terminalAddress` is the
existing `kappa z + span z` of `Master/ZetaCanonicalTowerOutput.lean`.

## What is proved

* `thm_nullPassage_primeOrder_forces_terminalAddress_gap` — the master's
  boxed real inequality: `pi * (b - a) > phi_A - phi_B > 0`, where
  `a = terminalAddress A` and `b = terminalAddress B`.
* `thm_nullPassage_primeOrder_forces_terminalAddress_jump` — hence, the
  address being an integer, `a + 1 <= b`.

Both take the passage's own strict prime order as an explicit hypothesis on
that same passage, exactly as `thm_centralPrimeStrictOrder_forces_contactPlus_strictOrder`
does. Neither introduces a `Prop` asserting that terminal addresses increase:
the inequality is derived.

## Scope, stated without euphemism

This is a **necessary condition on the canonical operator**, not a
contradiction and not progress on RH. It says the discrete coordinates
`kappa, m` must compensate the phase decrease imposed by the radial order.
Whether that requirement is incompatible with master §35's mirror defect
orientation is a separate question, recorded as open in
`docs/RHV2_STRATEGIE_LEAN.md`; nothing here
claims it.

`RIEMANN_HYPOTHESIS_PROVED = false`. No `sorry`, no `admit`, no new `axiom`,
no new `def ... : Prop`, no new structure, no new field.
-/

namespace RHV2Fresh

namespace RHV2Definitive

variable (O : TZetaCanonicalTowerOperator) (hT1 : O.PCanonicalT1)

/-- **The boxed real inequality of the master's orientation analysis.**

On a genuine null passage, the strict prime order forces the terminal contact
forward (`thm_centralPrimeStrictOrder_forces_contactPlus_strictOrder`) while
the radial order forces the phase backward
(`thm_nullZeroPassage_earlierPhase_gt`). Since both endpoints share one
height, `contactPlus = exp((phase + terminalAddress * pi) / T)` gives

```text
pi * (terminalAddress B - terminalAddress A) > phase A - phase B > 0
```

with no new hypothesis: the prime order on this same passage is the only input
beyond T1. -/
theorem thm_nullPassage_primeOrder_forces_terminalAddress_gap
    (E : TZeroPassage) (hNull : PZeroPassageRelationNull E)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
    (hLt :
      fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier) <
        fnCentralPrime O hT1 (tUpperPassageLater E hLater)) :
    Real.pi *
        ((O.terminalAddress (tUpperPassageLater E hLater) : ℝ) -
          (O.terminalAddress (tUpperPassageEarlier E hEarlier) : ℝ)) >
      rTowerPhase (tUpperPassageEarlier E hEarlier) -
        rTowerPhase (tUpperPassageLater E hLater) ∧
      rTowerPhase (tUpperPassageEarlier E hEarlier) -
        rTowerPhase (tUpperPassageLater E hLater) > 0 := by
  set zA := tUpperPassageEarlier E hEarlier with hzA
  set zB := tUpperPassageLater E hLater with hzB
  have hHeight : rZeroHeight zA.1 = rZeroHeight zB.1 := by
    have hGap : rZeroHeightGap E = 0 := hNull
    have hGapDef :
        rZeroHeightGap E =
          rZeroHeight E.zZeroPassageLaterMember -
            rZeroHeight E.zZeroPassageEarlierMember := rfl
    rw [hGapDef] at hGap
    show rZeroHeight E.zZeroPassageEarlierMember =
      rZeroHeight E.zZeroPassageLaterMember
    linarith
  have hPhase : rTowerPhase zB < rTowerPhase zA :=
    thm_nullZeroPassage_earlierPhase_gt E hNull hEarlier hLater
  have hContact : O.contactPlus zA < O.contactPlus zB :=
    thm_centralPrimeStrictOrder_forces_contactPlus_strictOrder O hT1 E
      hEarlier hLater hLt
  rw [TZetaCanonicalTowerOperator.contactPlus_eq_incidence,
    TZetaCanonicalTowerOperator.contactPlus_eq_incidence] at hContact
  have hLog :
      rTowerLogIncidence zA (O.terminalAddress zA) <
        rTowerLogIncidence zB (O.terminalAddress zB) :=
    Real.exp_lt_exp.mp hContact
  unfold rTowerLogIncidence at hLog
  rw [← hHeight] at hLog
  have hHeightPos : 0 < rZeroHeight zA.1 := hEarlier
  have hNum :
      rTowerPhase zA + (O.terminalAddress zA : ℝ) * Real.pi <
        rTowerPhase zB + (O.terminalAddress zB : ℝ) * Real.pi :=
    (div_lt_div_iff_of_pos_right hHeightPos).mp hLog
  refine ⟨?_, by linarith⟩
  have : Real.pi *
      ((O.terminalAddress zB : ℝ) - (O.terminalAddress zA : ℝ)) =
        (O.terminalAddress zB : ℝ) * Real.pi -
          (O.terminalAddress zA : ℝ) * Real.pi := by ring
  rw [this]
  linarith

/-- **The discrete jump: the terminal address must strictly advance.**

The address is an integer, so the strict real inequality of
`thm_nullPassage_primeOrder_forces_terminalAddress_gap` upgrades to
`terminalAddress A + 1 <= terminalAddress B` — the boxed master statement
`kappa_B + m_B >= kappa_A + m_A + 1`. `terminalAddress` is the existing
`kappa z + span z` (`Master/ZetaCanonicalTowerOutput.lean`); nothing new is
defined, and no `Prop` asserting the jump is introduced.

This is a **necessary condition on the canonical operator**, derived. It is
not a contradiction and not progress on RH. -/
theorem thm_nullPassage_primeOrder_forces_terminalAddress_jump
    (E : TZeroPassage) (hNull : PZeroPassageRelationNull E)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
    (hLt :
      fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier) <
        fnCentralPrime O hT1 (tUpperPassageLater E hLater)) :
    O.terminalAddress (tUpperPassageEarlier E hEarlier) + 1 ≤
      O.terminalAddress (tUpperPassageLater E hLater) := by
  obtain ⟨hGapPi, hGapPos⟩ :=
    thm_nullPassage_primeOrder_forces_terminalAddress_gap O hT1 E hNull
      hEarlier hLater hLt
  have hPiPos : 0 < Real.pi := Real.pi_pos
  have hDiffPos :
      0 < (O.terminalAddress (tUpperPassageLater E hLater) : ℝ) -
        (O.terminalAddress (tUpperPassageEarlier E hEarlier) : ℝ) := by
    nlinarith
  have hCast :
      (O.terminalAddress (tUpperPassageEarlier E hEarlier) : ℝ) <
        (O.terminalAddress (tUpperPassageLater E hLater) : ℝ) := by
    linarith
  have hInt :
      O.terminalAddress (tUpperPassageEarlier E hEarlier) <
        O.terminalAddress (tUpperPassageLater E hLater) := by
    exact_mod_cast hCast
  omega

/-! ## 2. The exact contact displacements of master §16, on the same passage -/

/-- **Terminal-contact displacement (master §16, different-incidence form).**

On a null passage both endpoints share one height `T`, so

```text
T * (log C+(B) - log C+(A)) = (phi_B - phi_A) + pi * (b - a)
```

with `a`, `b` the two terminal addresses. Derived from
`contactPlus_eq_incidence` alone; no hypothesis beyond the passage's
nullity. -/
theorem thm_nullPassage_terminalContact_displacement
    (E : TZeroPassage) (hNull : PZeroPassageRelationNull E)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    rZeroHeight E.zZeroPassageEarlierMember *
        (Real.log (O.contactPlus (tUpperPassageLater E hLater)) -
          Real.log (O.contactPlus (tUpperPassageEarlier E hEarlier))) =
      (rTowerPhase (tUpperPassageLater E hLater) -
          rTowerPhase (tUpperPassageEarlier E hEarlier)) +
        Real.pi *
          ((O.terminalAddress (tUpperPassageLater E hLater) : ℝ) -
            (O.terminalAddress (tUpperPassageEarlier E hEarlier) : ℝ)) := by
  set zA := tUpperPassageEarlier E hEarlier with hzA
  set zB := tUpperPassageLater E hLater with hzB
  have hHeight : rZeroHeight zA.1 = rZeroHeight zB.1 := by
    have hGap : rZeroHeightGap E = 0 := hNull
    have hGapDef :
        rZeroHeightGap E =
          rZeroHeight E.zZeroPassageLaterMember -
            rZeroHeight E.zZeroPassageEarlierMember := rfl
    rw [hGapDef] at hGap
    show rZeroHeight E.zZeroPassageEarlierMember =
      rZeroHeight E.zZeroPassageLaterMember
    linarith
  have hHeightNe : rZeroHeight zA.1 ≠ 0 := ne_of_gt hEarlier
  rw [TZetaCanonicalTowerOperator.contactPlus_eq_incidence,
    TZetaCanonicalTowerOperator.contactPlus_eq_incidence]
  unfold rTowerIncidence rTowerLogIncidence
  rw [Real.log_exp, Real.log_exp, ← hHeight]
  show rZeroHeight zA.1 * _ = _
  field_simp
  ring

/-- **Entry-contact displacement (master §16, different-incidence form).**

The same computation on `contactMinus`, whose address is `kappa`:

```text
T * (log C-(B) - log C-(A)) = (phi_B - phi_A) + pi * (kappa_B - kappa_A)
```

Note what this does **not** say: nothing here orders `C-(A)` and `C-(B)`.
`PCanonicalEntryContactMonotone` (`Master/SemanticProofChain.lean`) is an
auxiliary `Prop`, not a produced law, and
`thm_monotoneContactMinus_forces_centralPrime_monotone` consumes it rather
than producing it. Entry-contact order therefore remains **to be audited, not
assumed**. -/
theorem thm_nullPassage_entryContact_displacement
    (E : TZeroPassage) (hNull : PZeroPassageRelationNull E)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    rZeroHeight E.zZeroPassageEarlierMember *
        (Real.log (O.contactMinus (tUpperPassageLater E hLater)) -
          Real.log (O.contactMinus (tUpperPassageEarlier E hEarlier))) =
      (rTowerPhase (tUpperPassageLater E hLater) -
          rTowerPhase (tUpperPassageEarlier E hEarlier)) +
        Real.pi *
          ((O.kappa (tUpperPassageLater E hLater) : ℝ) -
            (O.kappa (tUpperPassageEarlier E hEarlier) : ℝ)) := by
  set zA := tUpperPassageEarlier E hEarlier with hzA
  set zB := tUpperPassageLater E hLater with hzB
  have hHeight : rZeroHeight zA.1 = rZeroHeight zB.1 := by
    have hGap : rZeroHeightGap E = 0 := hNull
    have hGapDef :
        rZeroHeightGap E =
          rZeroHeight E.zZeroPassageLaterMember -
            rZeroHeight E.zZeroPassageEarlierMember := rfl
    rw [hGapDef] at hGap
    show rZeroHeight E.zZeroPassageEarlierMember =
      rZeroHeight E.zZeroPassageLaterMember
    linarith
  have hHeightNe : rZeroHeight zA.1 ≠ 0 := ne_of_gt hEarlier
  rw [TZetaCanonicalTowerOperator.contactMinus_eq_incidence,
    TZetaCanonicalTowerOperator.contactMinus_eq_incidence]
  unfold rTowerIncidence rTowerLogIncidence
  rw [Real.log_exp, Real.log_exp, ← hHeight]
  show rZeroHeight zA.1 * _ = _
  field_simp
  ring

/-! ## 3. Radial defect and the entry-contact inversion

Tour 8 originally over-interpreted the algebraic rewrite below as a "diameter
law evaluated at height beta".  That interpretation is invalid: `beta` is the
radial coordinate, while the cell diameter law uses the height `T`.

The algebraic identity is retained, but only as an algebraic identity.  The
actual geometric bridge is the already-proved inversion
`radialPosition_eq_height_div_tan`: the canonical entry contact recovers
`beta` exactly.  Consequently the radial defect *is* expressible through the
member's own canonical entry contact and canonical span. -/

/-- Pure algebraic rewrite of master §35's radial defect.

This theorem does **not** identify `beta` with the Tower height and does not
turn `D_m(beta)` into a cell-diameter statement.  It is kept only because the
rewrite is mathematically correct and occasionally convenient. -/
theorem thm_radialDefect_eq_diameterLaw_shift
    (m : ℕ) {beta : ℝ} (hBeta : beta ≠ 0) :
    rRadialDefect m beta =
      (m : ℝ) * Real.pi / beta - (m : ℝ) * Real.pi / (1 / 2 : ℝ) := by
  unfold rRadialDefect
  field_simp

/-- **Canonical radial defect read from the canonical entry contact.**

This is the missing exact bridge between master §35 and the already-certified
Tower inversion.  No prime, rank or selector occurs: `span`, `height` and
`contactMinus` are projections of the same member's canonical Tower state.

```text
D_span(beta)
  = span*pi*(1/beta - 2)
  = span*pi*(tan(T*log C_-)/T - 2).
```
-/
theorem thm_canonicalRadialDefect_eq_entryContactExpression
    (z : TUpperNonTrivialZetaZero) :
    rRadialDefect (O.span z) (O.radialPosition z) =
      (O.span z : ℝ) * Real.pi *
        (Real.tan (O.height z * Real.log (O.contactMinus z)) /
            O.height z - 2) := by
  have hHeight : O.height z ≠ 0 := (O.height_positive z).ne'
  have hBetaPos : 0 < O.radialPosition z := by
    simpa [TZetaCanonicalTowerOperator.radialPosition] using
      thm_towerRadialPosition_positive z
  have hBeta : O.radialPosition z ≠ 0 := hBetaPos.ne'
  have hRecover := O.radialPosition_eq_height_div_tan z
  have hTan :
      Real.tan (O.height z * Real.log (O.contactMinus z)) ≠ 0 := by
    intro hZero
    rw [hZero] at hRecover
    simp at hRecover
    exact hBeta hRecover.symm
  have hReciprocal :
      1 / O.radialPosition z =
        Real.tan (O.height z * Real.log (O.contactMinus z)) /
          O.height z := by
    rw [← hRecover]
    field_simp [hHeight, hTan]
  unfold rRadialDefect
  rw [hReciprocal]

/-- **The cell diameter is blind to the radial position at fixed height and
fixed span.** Immediate from `logDiameter_eq`.

This fact concerns the diameter channel only.  It must not be read as saying
that the complete contact data are radial-blind: the entry contact recovers
`beta` exactly by `radialPosition_eq_height_div_tan`, and the theorem
`thm_canonicalRadialDefect_eq_entryContactExpression` above transports
master §35's defect through that contact. -/
theorem thm_nullPassage_equalSpan_equalLogDiameter
    (E : TZeroPassage) (hNull : PZeroPassageRelationNull E)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
    (hSpan :
      O.span (tUpperPassageEarlier E hEarlier) =
        O.span (tUpperPassageLater E hLater)) :
    Real.log (O.contactPlus (tUpperPassageEarlier E hEarlier)) -
        Real.log (O.contactMinus (tUpperPassageEarlier E hEarlier)) =
      Real.log (O.contactPlus (tUpperPassageLater E hLater)) -
        Real.log (O.contactMinus (tUpperPassageLater E hLater)) := by
  have hHeight :
      rZeroHeight (tUpperPassageEarlier E hEarlier).1 =
        rZeroHeight (tUpperPassageLater E hLater).1 := by
    have hGap : rZeroHeightGap E = 0 := hNull
    have hGapDef :
        rZeroHeightGap E =
          rZeroHeight E.zZeroPassageLaterMember -
            rZeroHeight E.zZeroPassageEarlierMember := rfl
    rw [hGapDef] at hGap
    show rZeroHeight E.zZeroPassageEarlierMember =
      rZeroHeight E.zZeroPassageLaterMember
    linarith
  rw [O.logDiameter_eq, O.logDiameter_eq, hSpan]
  show (O.span (tUpperPassageLater E hLater) : ℝ) * Real.pi /
      O.height (tUpperPassageEarlier E hEarlier) = _
  unfold TZetaCanonicalTowerOperator.height
  rw [hHeight]

end RHV2Definitive

end RHV2Fresh
