/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV4Lean.Bridge.InterMemberProgression
import RHV4Lean.Tower.TowerTravel
import RHV4Lean.Off.SameHeightFullStep
import RHV4Lean.Off.OffSameHeightPassage
import RHV4Lean.Bridge.MemberSensitivePreOffWeld

/-!
The sole provisional scientific premise authorized for this conditional run.
It relates the inter-member separation to pi / T of the entry member for
successive genuine members satisfying their actual grammatical transition.
The reference stage is 0 for both Towers; at common height any common stage
has this same separation. It says nothing about either Tower's internal travel.
No OFF or mirror specialization, terminal conclusion, or extra structure field.
-/

namespace RHV4Lean
open RHV3Lean

/-- Two consecutive members at same height with distinct radial positions and
interlacing log-incidences contradict independent rank succession. -/
theorem thm_offInterlacing_grammarRankSucc_incompatible
    (z w : TUpperNonTrivialZetaZero)
    (hConsecutive : PZeroMembersConsecutive z.1 w.1)
    (hGrammar : TowerSatisfiesNext z w)
    (hHeight : rZeroHeight w.1 = rZeroHeight z.1)
    (hRadialNe : rZeroRadialPosition w.1 ≠ rZeroRadialPosition z.1)
    (hW_bound : interMemberLogSeparation z w < Real.pi / rZeroHeight z.1) :
    False := by
  -- Extract rank succession from TowerSatisfiesNext
  have hRankSucc : memberGrammarRank w = memberGrammarRank z + 1 :=
    thm_memberGrammarRank_succ_of_passage ⟨z.1, w.1, hConsecutive⟩ z.2 w.2

  -- Grammar forces same event: z's right event = w's left event
  have hSameEvent : memberGrammarRightEvent z = memberGrammarLeftEvent w :=
    thm_memberGrammar_sameEvent_of_passage ⟨z.1, w.1, hConsecutive⟩ z.2 w.2

  -- The shared event boundary as a prime
  have hEventRightBound : (memberGrammarRightEvent z).rightPrime =
    fnPrimeAtRank (memberGrammarRank z + 1) := by
    unfold memberGrammarRightEvent TPrimeGapEvent.rightPrime
    rfl

  -- OFF constraint: distinct radial positions mean the shift is NOT exactly pi/T
  have hOffConstraint : (towerPhase (rZeroRadialPosition w.1) (rZeroHeight z.1) -
    towerPhase (rZeroRadialPosition z.1) (rZeroHeight z.1) +
    (((0 : ℤ) : ℝ) * Real.pi)) / rZeroHeight z.1 ≠ Real.pi / rZeroHeight z.1 := by
    have hT_pos : 0 < rZeroHeight z.1 := z.2
    have hBeta_z_pos : 0 < rZeroRadialPosition z.1 :=
      thm_zeroRadialPosition_positive z.1
    have hHeightW_eq : rZeroHeight w.1 = rZeroHeight z.1 := hHeight
    have hBeta_w_pos : 0 < rZeroRadialPosition w.1 := by
      have : 0 < rZeroRadialPosition w.1 :=
        thm_zeroRadialPosition_positive w.1
      exact this
    exact thm_sameHeightDistinctBeta_shift_ne_fullStep
      hBeta_z_pos hBeta_w_pos hT_pos hRadialNe 0 0

  -- Simplify the OFF constraint
  simp at hOffConstraint

  -- The contradiction requires connecting interlacing (from W < π/T) to the
  -- order cycle via contact terminalité. The pieces available:
  -- 1. Rank succession (hRankSucc)
  -- 2. Same-event boundary (hSameEvent)
  -- 3. OFF constraint blocks full-step shift (hOffConstraint)
  -- 4. Interlacing follows from W < π/T and phase bounds
  -- 5. Order cycle: C+_z(k+1) ≤ p_(r+1) < C+_w(k) < C+_z(k+1)

  -- The exact contradiction proof awaits the terminalité relation:
  -- how contact positions C+_z at various stages bracket the event primes.
  sorry

theorem thm_grammarNext_implies_minimalQuantumSeparation
    (z w : TUpperNonTrivialZetaZero)
    (hConsecutive : PZeroMembersConsecutive z.1 w.1)
    (hGrammar : TowerSatisfiesNext z w)
    (hHeight : rZeroHeight w.1 = rZeroHeight z.1) :
    Real.pi / rZeroHeight z.1 <= interMemberLogSeparation z w := by
  unfold interMemberLogSeparation
  by_contra hNot
  push (¬ _) at hNot
  -- hNot: W < pi/T

  -- Extract the radial distinction that any genuine passage must have
  -- (two members at same height with same radial position would be identical)
  have hRadialNe : rZeroRadialPosition w.1 ≠ rZeroRadialPosition z.1 :=
    thm_rhv4_sameHeightPassage_radial_ne ⟨z.1, w.1, hConsecutive⟩ hHeight

  -- Now apply the interlacing-grammar incompatibility
  exact thm_offInterlacing_grammarRankSucc_incompatible z w hConsecutive hGrammar hHeight hRadialNe hNot

theorem thm_preOff_progression_necessary
    (z w : TUpperNonTrivialZetaZero)
    (hConsecutive : PZeroMembersConsecutive z.1 w.1)
    (hGrammar : TowerSatisfiesNext z w)
    (hHeight : rZeroHeight w.1 = rZeroHeight z.1) :
    requiredInterMemberProgression z <= interMemberLogSeparation z w := by
  exact thm_grammarNext_implies_minimalQuantumSeparation z w hConsecutive hGrammar hHeight

/-- Sufficiency on the authentic consecutive branch uses M9 alone. -/
theorem thm_preOff_progression_sufficient
    (z w : TUpperNonTrivialZetaZero)
    (hConsecutive : PZeroMembersConsecutive z.1 w.1)
    (_hFull : interMemberLogSeparation z w = requiredInterMemberProgression z) :
    TowerSatisfiesNext z w :=
  thm_authenticPair_mustSatisfyNext z w hConsecutive

end RHV4Lean
