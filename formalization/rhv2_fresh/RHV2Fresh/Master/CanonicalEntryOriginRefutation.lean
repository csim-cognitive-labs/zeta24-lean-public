/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CanonicalEntryEvent

/-!
# RHV2 — negative audit of the multiplicative origin as entry event

Authority: the three V3 masters.

This module was SPLIT OUT of `Master/CanonicalEntryEvent.lean` on 2026-09-09,
as an isolation repair.

`Master/CanonicalEntryEvent.lean` produces the general zero-only entry
operator, unconditional geometry of the member's own Tower, and it belongs to
the final route.  Section 4 of that file was something else entirely: the
negative audit of ONE candidate normalization, the multiplicative origin
`A = 1`, refuted against the RETIRED reading `PCanonicalTerminalPrimeCountOne`.

A candidate study, refuted or not, must never sit inside a module of the final
route, and a refutation stated on the retired law must never be reachable from
the certification surface.  Both facts are what `audit_candidate_isolation.sh`
is there to enforce; keeping this material inside the producer made that guard
permanently red and therefore blind.

The content below is UNCHANGED, only relocated.  It is a negative audit: it
refutes the origin candidate, it produces nothing for the route.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

variable (zZero : TUpperNonTrivialZetaZero)

/-! ## Audit of the origin normalization against T1

The general operator lets the `A = 1` candidate be tested rather than adopted.
The test is decisive and negative. -/

/-- With the origin entry `kappa = 0`, the terminal contact of a window of span
`m` is `exp((phi + m*pi)/T)`, which stays strictly below `2` for every member
tall enough.  Concretely `T * log 2 > phi + m*pi` suffices. -/
theorem thm_originAnchoredWindow_contactPlus_lt_two
    (nSpan : ℕ) (hSpanPos : 0 < nSpan)
    (hTall :
      rTowerPhase zZero + (nSpan : ℝ) * Real.pi <
        rZeroHeight zZero.1 * Real.log 2) :
    (({ kappa := 0, span := nSpan, span_pos := hSpanPos } :
        TCanonicalTowerState zZero)).contactPlus < 2 := by
  have hHeight : 0 < rZeroHeight zZero.1 := thm_towerHeight_positive zZero
  have hEq :
      (({ kappa := 0, span := nSpan, span_pos := hSpanPos } :
          TCanonicalTowerState zZero)).contactPlus =
        rTowerIncidence zZero ((nSpan : ℤ)) := by
    show rTowerIncidence zZero (0 + (nSpan : ℤ)) = _
    rw [zero_add]
  rw [hEq, rTowerIncidence, ← Real.exp_log (by norm_num : (0:ℝ) < 2),
    Real.exp_lt_exp, rTowerLogIncidence, div_lt_iff₀ hHeight]
  push_cast
  linarith

/-- **The multiplicative origin `x = 1` is refuted as the master's entry
event.**

For every member whose height passes `(phi + m*pi)/log 2`, the origin-anchored
window of span `m` has its whole cell strictly below the first prime, so it
carries no prime at all and violates T1.  Since the master's window must satisfy
T1 on *every* genuine member, `A = 1` cannot be the master normalization.

The result of §9 of the active mission is therefore recorded as a negative
audit, exactly as instructed: the geometry of the origin is correct — address
`0` really is the first incidence to the right of `1`, by
`thm_firstAddressAfter_one_eq_zero` — but the resulting window is arithmetically
empty.  The master's entry reference must be a multiplicative reference that
grows with the member, not the fixed origin. -/
theorem thm_originNormalization_refuted_by_T1
    (nSpan : ℕ) (hSpanPos : 0 < nSpan)
    (hTall :
      rTowerPhase zZero + (nSpan : ℝ) * Real.pi <
        rZeroHeight zZero.1 * Real.log 2) :
    ¬ PCanonicalTerminalPrimeCountOne
        ({ kappa := 0, span := nSpan, span_pos := hSpanPos } :
          TCanonicalTowerState zZero) :=
  thm_cellBelowTwo_contradicts_T1 _
    (thm_originAnchoredWindow_contactPlus_lt_two zZero nSpan hSpanPos hTall)

/-- Explicit height threshold form of the refutation: any member of height at
least `pi * (m + 1) / log 2` kills the origin-anchored window of span `m`. -/
theorem thm_originNormalization_refuted_by_T1_heightThreshold
    (nSpan : ℕ) (hSpanPos : 0 < nSpan)
    (hTall :
      Real.pi * ((nSpan : ℝ) + 1) / Real.log 2 < rZeroHeight zZero.1) :
    ¬ PCanonicalTerminalPrimeCountOne
        ({ kappa := 0, span := nSpan, span_pos := hSpanPos } :
          TCanonicalTowerState zZero) := by
  refine thm_originNormalization_refuted_by_T1 zZero nSpan hSpanPos ?_
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hPi : 0 < Real.pi := Real.pi_pos
  have hPhase : rTowerPhase zZero < Real.pi / 2 :=
    thm_rTowerPhase_lt_piDivTwo zZero
  rw [div_lt_iff₀ hLog2] at hTall
  nlinarith [hTall, hPi, hLog2, hPhase]


/-! Surface audit. -/

#check @thm_originAnchoredWindow_contactPlus_lt_two
#check @thm_originNormalization_refuted_by_T1
#check @thm_originNormalization_refuted_by_T1_heightThreshold

end RHV2Fresh
