/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.EventCorrespondence
import RHV2Fresh.Master.Universalization

/-!
# RHV2 Fresh: terminal OFF contradiction stripped of artificial upstream parameters

The OFF contradiction itself needs only one genuinely mathematical input:
strict positivity of the height gap for every positive-height genuine passage.

No Tower assignment, T1 hypothesis, or T2 hypothesis is threaded through this
file.  Those were artifacts of the previous Fresh interface.
-/

namespace RHV2Fresh

/-- Endpoints of the genuine OFF passage stay at the positive height of the
original upper member. -/
private theorem offPassage_endpoints_positive
    (zOffUpper : TOffCriticalLineUpperZero)
    (E : TZeroPassage)
    (hEarlierFiber :
      E.zZeroPassageEarlierMember ∈
        sZeroHeightFiber (rZeroHeight (zOffUpperOriginal zOffUpper)))
    (hLaterFiber :
      E.zZeroPassageLaterMember ∈
        sZeroHeightFiber (rZeroHeight (zOffUpperOriginal zOffUpper))) :
    0 < rZeroHeight E.zZeroPassageEarlierMember ∧
      0 < rZeroHeight E.zZeroPassageLaterMember := by
  have hSourcePositive :
      0 < rZeroHeight (zOffUpperOriginal zOffUpper) :=
    zOffUpper.zUpperZero.2
  change rZeroHeight E.zZeroPassageEarlierMember =
      rZeroHeight (zOffUpperOriginal zOffUpper) at hEarlierFiber
  change rZeroHeight E.zZeroPassageLaterMember =
      rZeroHeight (zOffUpperOriginal zOffUpper) at hLaterFiber
  constructor
  · rw [hEarlierFiber]
    exact hSourcePositive
  · rw [hLaterFiber]
    exact hSourcePositive

/-- Once strict positivity has been independently established for every
positive-height genuine passage, a genuine upper OFF zero is impossible. -/
theorem offUpperZero_impossible_of_allPositivePassages
    (hAllPositive :
      ∀ (E : TZeroPassage),
        0 < rZeroHeight E.zZeroPassageEarlierMember →
        0 < rZeroHeight E.zZeroPassageLaterMember →
        0 < rZeroHeightGap E)
    (zOffUpper : TOffCriticalLineUpperZero) : False := by
  rcases
      thm_offCriticalLineUpperZero_existsConsecutiveSameHeightPassage
        zOffUpper with
    ⟨E, hEarlierFiber, hLaterFiber, _hDistinct, _hSameHeight,
      hGapZero, _hNull⟩
  have hPositive :=
    offPassage_endpoints_positive
      zOffUpper E hEarlierFiber hLaterFiber
  have hGapPositive :=
    hAllPositive E hPositive.1 hPositive.2
  linarith

/-- Upper-branch centrality follows from the same independently proved passage
positivity theorem. -/
theorem allUpperNontrivialZetaZerosOnCriticalLine_of_allPositivePassages
    (hAllPositive :
      ∀ (E : TZeroPassage),
        0 < rZeroHeight E.zZeroPassageEarlierMember →
        0 < rZeroHeight E.zZeroPassageLaterMember →
        0 < rZeroHeightGap E)
    (zZero : TUpperNonTrivialZetaZero) :
    rZeroRadialPosition zZero.1 = 1 / 2 := by
  by_contra hOff
  exact offUpperZero_impossible_of_allPositivePassages hAllPositive
    ⟨zZero, hOff⟩


/-- Conversely, upper-branch centrality forces strict positivity of every
positive-height genuine passage: equal endpoint heights plus equal central
radial positions would identify the two endpoint members, contradicting the
stored consecutivity.  This is an audit theorem: it shows that taking universal
passage positivity as an external terminal premise already has upper-RH
strength and therefore cannot be the final producer. -/
theorem allPositivePassages_of_allUpperNontrivialZetaZerosOnCriticalLine
    (hCentral :
      ∀ zZero : TUpperNonTrivialZetaZero,
        rZeroRadialPosition zZero.1 = 1 / 2) :
    ∀ (E : TZeroPassage),
      0 < rZeroHeight E.zZeroPassageEarlierMember →
      0 < rZeroHeight E.zZeroPassageLaterMember →
      0 < rZeroHeightGap E := by
  intro E hEarlierPositive hLaterPositive
  have hGapNonnegative := thm_zeroPassage_heightGap_nonnegative E
  have hGapNe : rZeroHeightGap E ≠ 0 := by
    intro hGapZero
    have hSameHeight :
        rZeroHeight E.zZeroPassageEarlierMember =
          rZeroHeight E.zZeroPassageLaterMember :=
      (thm_zeroPassage_heightGap_zero_iff_sameHeight E).mp hGapZero
    have hEarlierCentral :=
      hCentral ⟨E.zZeroPassageEarlierMember, hEarlierPositive⟩
    have hLaterCentral :=
      hCentral ⟨E.zZeroPassageLaterMember, hLaterPositive⟩
    have hSameRadial :
        rZeroRadialPosition E.zZeroPassageEarlierMember =
          rZeroRadialPosition E.zZeroPassageLaterMember :=
      hEarlierCentral.trans hLaterCentral.symm
    have hSameMember :
        E.zZeroPassageEarlierMember = E.zZeroPassageLaterMember :=
      thm_zeroMember_eq_of_height_eq_and_radialPosition_eq
        hSameHeight hSameRadial
    exact thm_zeroPassage_members_distinct E hSameMember
  exact lt_of_le_of_ne hGapNonnegative (Ne.symm hGapNe)

/-- Exact audit equivalence for the current Fresh terminal interface.
Universal strict positivity of all positive-height genuine passages is not a
weaker terminal assumption: it is equivalent to upper-branch centrality. -/
theorem allPositivePassages_iff_allUpperNontrivialZetaZerosOnCriticalLine :
    (∀ (E : TZeroPassage),
      0 < rZeroHeight E.zZeroPassageEarlierMember →
      0 < rZeroHeight E.zZeroPassageLaterMember →
      0 < rZeroHeightGap E) ↔
    (∀ zZero : TUpperNonTrivialZetaZero,
      rZeroRadialPosition zZero.1 = 1 / 2) := by
  constructor
  · intro hPositive zZero
    exact allUpperNontrivialZetaZerosOnCriticalLine_of_allPositivePassages
      hPositive zZero
  · exact allPositivePassages_of_allUpperNontrivialZetaZerosOnCriticalLine

/-- If every positive-height passage has a pointwise member-sensitive prime
correspondence, the required strict positivity theorem follows directly. -/
theorem allPositivePassages_of_pointwisePrimeCorrespondence
    (hEvent :
      ∀ (E : TZeroPassage)
        (_hEarlierPositive :
          0 < rZeroHeight E.zZeroPassageEarlierMember)
        (_hLaterPositive :
          0 < rZeroHeight E.zZeroPassageLaterMember),
        ∃ pEarlier pLater : ℕ,
          PPassagePrimeEventCorrespondence E pEarlier pLater) :
    ∀ (E : TZeroPassage),
      0 < rZeroHeight E.zZeroPassageEarlierMember →
      0 < rZeroHeight E.zZeroPassageLaterMember →
      0 < rZeroHeightGap E := by
  intro E hEarlierPositive hLaterPositive
  obtain ⟨pEarlier, pLater, hCorrespondence⟩ :=
    hEvent E hEarlierPositive hLaterPositive
  exact
    zeroPassage_heightGap_positive_of_correspondence hCorrespondence


/-- Current Fresh pointwise-correspondence premise, named for audit. -/
def PAllPositivePassagesHavePrimeCorrespondence : Prop :=
  ∀ (E : TZeroPassage)
    (_hEarlierPositive : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (_hLaterPositive : 0 < rZeroHeight E.zZeroPassageLaterMember),
    ∃ pEarlier pLater : ℕ,
      PPassagePrimeEventCorrespondence E pEarlier pLater

/-- Under upper-branch centrality, the CURRENT generic correspondence interface
can be inhabited uniformly by the fixed successive primes 2 and 3.  This proves
that the current relation does not yet encode endpoint attachment to each
member's own C3: it only encodes prime succession plus nullity. -/
theorem allPrimeCorrespondences_of_allUpperNontrivialZetaZerosOnCriticalLine
    (hCentral :
      ∀ zZero : TUpperNonTrivialZetaZero,
        rZeroRadialPosition zZero.1 = 1 / 2) :
    PAllPositivePassagesHavePrimeCorrespondence := by
  intro E hEarlierPositive hLaterPositive
  have hPositive :=
    allPositivePassages_of_allUpperNontrivialZetaZerosOnCriticalLine
      hCentral E hEarlierPositive hLaterPositive
  refine ⟨2, 3, Nat.prime_two, Nat.prime_three, by norm_num, ?_, ?_⟩
  · rintro ⟨q, _hqPrime, h2q, hq3⟩
    omega
  · constructor
    · intro hNull
      exact False.elim ((ne_of_gt hPositive) hNull)
    · intro hEq
      norm_num at hEq

/-- Exact audit of the CURRENT Fresh universal pointwise interface: because it
does not mention the endpoint C3 values, its mere universal existence is
equivalent to upper-branch centrality.  This theorem is not T2; it proves why
the current generic interface must be replaced by the member-attached T2
producer before final certification. -/
theorem allPrimeCorrespondences_iff_allUpperNontrivialZetaZerosOnCriticalLine :
    PAllPositivePassagesHavePrimeCorrespondence ↔
      (∀ zZero : TUpperNonTrivialZetaZero,
        rZeroRadialPosition zZero.1 = 1 / 2) := by
  constructor
  · intro hEvent zZero
    exact allUpperNontrivialZetaZerosOnCriticalLine_of_allPositivePassages
      (allPositivePassages_of_pointwisePrimeCorrespondence hEvent) zZero
  · exact allPrimeCorrespondences_of_allUpperNontrivialZetaZerosOnCriticalLine


/-- Mathlib RH immediately specializes to centrality of every Fresh upper zero. -/
theorem allUpperNontrivialZetaZerosOnCriticalLine_of_riemannHypothesis
    (hRH : RiemannHypothesis) :
    ∀ zZero : TUpperNonTrivialZetaZero,
      rZeroRadialPosition zZero.1 = 1 / 2 := by
  intro zZero
  let s : ℂ := cNonTrivialZetaZero zZero.1
  have hs : riemannZeta s = 0 :=
    lem_nonTrivialZetaZero_hasZeroValue zZero.1
  have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have hRe := congrArg Complex.re hn
    have hPositive := lem_nonTrivialZetaZero_realPartPositive zZero.1
    change 0 < (cNonTrivialZetaZero zZero.1).re at hPositive
    dsimp [s] at hRe
    simp at hRe
    have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hneOne : s ≠ 1 := by
    intro hOne
    have hRe := congrArg Complex.re hOne
    have hLt := lem_nonTrivialZetaZero_realPartLessThanOne zZero.1
    change (cNonTrivialZetaZero zZero.1).re < 1 at hLt
    dsimp [s] at hRe
    linarith
  have hHalf : s.re = 1 / 2 := hRH s hs htriv hneOne
  simpa [s, rZeroRadialPosition, cNonTrivialZetaZero] using hHalf

/-- Universal positive-passage premise is exactly RH-strength once the
orthogonal analytic universalization is included. -/
theorem allPositivePassages_iff_riemannHypothesis :
    (∀ (E : TZeroPassage),
      0 < rZeroHeight E.zZeroPassageEarlierMember →
      0 < rZeroHeight E.zZeroPassageLaterMember →
      0 < rZeroHeightGap E) ↔
      RiemannHypothesis := by
  constructor
  · intro hPositive
    exact riemannHypothesis_of_allUpperNontrivialZetaZerosOnCriticalLine
      (fun zZero =>
        allUpperNontrivialZetaZerosOnCriticalLine_of_allPositivePassages
          hPositive zZero)
  · intro hRH
    exact allPositivePassages_of_allUpperNontrivialZetaZerosOnCriticalLine
      (allUpperNontrivialZetaZerosOnCriticalLine_of_riemannHypothesis hRH)

/-- The CURRENT generic pointwise correspondence premise is also exactly
RH-strength.  The reverse direction uses the audit fact that under centrality
the current interface can be populated by the fixed prime edge 2 -> 3; this is
why it cannot serve as the final T2 implementation. -/
theorem allPrimeCorrespondences_iff_riemannHypothesis :
    PAllPositivePassagesHavePrimeCorrespondence ↔ RiemannHypothesis := by
  constructor
  · intro hEvent
    exact riemannHypothesis_of_allUpperNontrivialZetaZerosOnCriticalLine
      ((allPrimeCorrespondences_iff_allUpperNontrivialZetaZerosOnCriticalLine).mp
        hEvent)
  · intro hRH
    exact allPrimeCorrespondences_of_allUpperNontrivialZetaZerosOnCriticalLine
      (allUpperNontrivialZetaZerosOnCriticalLine_of_riemannHypothesis hRH)

/-- Existing conditional closure, now explicitly bridged to Mathlib RH for
audit.  This theorem is not the final target because its premise is RH-strength. -/
theorem riemannHypothesis_of_pointwisePrimeCorrespondence
    (hEvent : PAllPositivePassagesHavePrimeCorrespondence) :
    RiemannHypothesis :=
  (allPrimeCorrespondences_iff_riemannHypothesis).mp hEvent

/-- Direct terminal composition from the one honest pointwise correspondence
statement; no fake Tower/T1/T2 parameters remain. -/
theorem offUpperZero_impossible_of_pointwisePrimeCorrespondence
    (hEvent :
      ∀ (E : TZeroPassage)
        (_hEarlierPositive :
          0 < rZeroHeight E.zZeroPassageEarlierMember)
        (_hLaterPositive :
          0 < rZeroHeight E.zZeroPassageLaterMember),
        ∃ pEarlier pLater : ℕ,
          PPassagePrimeEventCorrespondence E pEarlier pLater)
    (zOffUpper : TOffCriticalLineUpperZero) : False :=
  offUpperZero_impossible_of_allPositivePassages
    (allPositivePassages_of_pointwisePrimeCorrespondence hEvent)
    zOffUpper

end RHV2Fresh
