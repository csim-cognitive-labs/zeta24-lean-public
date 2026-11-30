/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CanonicalT1
import RHV2Fresh.Master.CanonicalEntryOriginRefutation

/-!
# RHV2 Fresh — audit: inhabiting the operator type is not M4

STATUS = AUDIT / NOT_ACTIVE_ROUTE
SCIENTIFIC_PURPOSE = enforce Lean master V4 §C
MASTER_EQUALITY_PROVED = false

Lean master V4 §C revokes the reading in which a structure carrying only
`kappa`, `span` and `span_pos` — one that could be inhabited independently of
the member's canonical output — would count as M4:

> Une structure de données seule n'est pas une preuve de M4.

`TZetaCanonicalTowerOperator` is deliberately a *thin* carrier of the two
discrete coordinates, so this warning applies to it too, and the discipline has
to be enforced somewhere other than the type.  It is enforced by the downstream
obligations: an operator only takes part in the RHV2 chain once `PCanonicalT1`
holds of it, and `PCanonicalT1` is a genuine constraint.

This module proves that.  The arbitrary operator `kappa := 0`, `m := 1` inhabits
the type and **fails** T1 at every member tall enough, because its cell then lies
entirely below the first prime.  Consequently:

```text
Nonempty TZetaCanonicalTowerOperator      -- true, and worth nothing
PCanonicalT1 O                            -- not automatic: a real obligation
```

so no filling of the fields can masquerade as the canonical output.

The refutation is re-used verbatim from `Master/CanonicalEntryOriginCandidate`
and `Master/CanonicalEntryEvent`, which is why this module is itself an audit
module and stays out of the terminal import closure.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

/-- An arbitrary filling of the operator fields: entry address `0`, one stage.
It is a legal term of the type and it is *not* the canonical output. -/
def arbitraryTowerOperator : TZetaCanonicalTowerOperator where
  kappa := fun _ => 0
  span := fun _ => 1
  span_pos := fun _ => Nat.one_pos

/-- The operator type is inhabited.  This proves nothing about M4. -/
theorem thm_operatorType_inhabited : Nonempty TZetaCanonicalTowerOperator :=
  ⟨arbitraryTowerOperator⟩

/-- The arbitrary operator's record at a member is the origin-anchored window of
span one. -/
theorem thm_arbitraryOperator_state (z : TUpperNonTrivialZetaZero) :
    arbitraryTowerOperator.state z =
      ({ kappa := 0, span := 1, span_pos := Nat.one_pos } :
        TCanonicalTowerState z) := rfl

/-- **T1 is a real obligation.**  At every member whose height passes
`2 pi / log 2`, the arbitrary operator's cell lies strictly below `2`, carries no
prime at all, and therefore violates T1.

Hence `PCanonicalT1` cannot be obtained by filling the operator's fields, and an
operator that has not been checked against T1 is not the canonical output. -/
theorem thm_arbitraryOperator_violates_canonicalT1
    (z : TUpperNonTrivialZetaZero)
    (hTall : Real.pi * 2 / Real.log 2 < rZeroHeight z.1) :
    ¬ arbitraryTowerOperator.PCanonicalT1 := by
  intro hT1
  have hRefuted :
      ¬ PCanonicalTerminalPrimeCountOne
          ({ kappa := 0, span := 1, span_pos := Nat.one_pos } :
            TCanonicalTowerState z) := by
    refine thm_originNormalization_refuted_by_T1_heightThreshold z 1
      Nat.one_pos ?_
    have hCast : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
    rwa [hCast]
  exact hRefuted (by simpa [thm_arbitraryOperator_state z] using hT1 z)

/-- Summary of the audit, in the form Lean master V4 §C asks for. -/
theorem thm_inhabitation_is_not_M4
    (z : TUpperNonTrivialZetaZero)
    (hTall : Real.pi * 2 / Real.log 2 < rZeroHeight z.1) :
    Nonempty TZetaCanonicalTowerOperator ∧
      ∃ O : TZetaCanonicalTowerOperator, ¬ O.PCanonicalT1 :=
  ⟨thm_operatorType_inhabited,
    ⟨arbitraryTowerOperator,
      thm_arbitraryOperator_violates_canonicalT1 z hTall⟩⟩

/-! Surface audit. -/

#check arbitraryTowerOperator
#check thm_arbitraryOperator_violates_canonicalT1
#check thm_inhabitation_is_not_M4

end RHV2Fresh
