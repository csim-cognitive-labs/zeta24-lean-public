/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260829.PreOffTowerPrimeGapCoupling
import RhGapCriterion.TrueZeroQuartet

/-!
# Full OFF quartet transport on one canonical prime edge

Terminal OFF work must NEVER transport only the same-height reflected pair.  The canonical OFF
object is the complete `TrueZeroQuartet`:

```text
seed                    = beta       + i gamma
sameHeightMirror        = 1-beta     + i gamma
conjugateMember         = beta       - i gamma
oppositeHeightMirror    = 1-beta     - i gamma
```

This module transports all four members simultaneously through the already compiled lossless
prime-edge/Tower carrier.  No member is discarded and no pair is promoted to the whole OFF
object.

For each canonical consecutive-prime edge `p n -> p(n+1)` we retain:

* the complete two-endpoint complex transformed signature of EACH of the four members;
* the scalar Tower height span of EACH member;
* all six pairwise signature separations;
* the two same-height equalities at `+gamma` and `-gamma`;
* the sign reversal between the two height fibers;
* the immutable positive canonical prime gap fixed by von Mangoldt.

Thus an OFF quartet contains two zero ordinate gaps inside its two same-height fibers, but the
complete transformed member-sensitive gaps on the same canonical prime edge remain nonzero.
This distinction is structural and is established before any terminal contradiction claim.
-/

open Real Complex

noncomputable section

namespace RhGap.ScientificRebuild20260829

/-- Full four-member transport data on one canonical prime edge. -/
structure TrueZeroQuartetPrimeEdgeSnapshot where
  seedVoice : ℂ × ℂ
  sameHeightMirrorVoice : ℂ × ℂ
  conjugateVoice : ℂ × ℂ
  oppositeHeightMirrorVoice : ℂ × ℂ
  seedHeightSpan : ℝ
  sameHeightMirrorHeightSpan : ℝ
  conjugateHeightSpan : ℝ
  oppositeHeightMirrorHeightSpan : ℝ

/-- Canonical quartet transport at edge `n`.  Every field is computed from the four genuine
members of the same `TrueZeroQuartet`; there is no extra zero selector. -/
noncomputable def trueZeroQuartetPrimeEdgeSnapshot
    (Q : RhGap.TrueZeroQuartet) (n : ℕ) : TrueZeroQuartetPrimeEdgeSnapshot where
  seedVoice := canonicalPrimeEdgeVoiceSignature (Q.seed : ℂ) n
  sameHeightMirrorVoice := canonicalPrimeEdgeVoiceSignature (Q.sameHeightMirror : ℂ) n
  conjugateVoice := canonicalPrimeEdgeVoiceSignature (Q.conjugateMember : ℂ) n
  oppositeHeightMirrorVoice := canonicalPrimeEdgeVoiceSignature (Q.oppositeHeightMirror : ℂ) n
  seedHeightSpan := towerHeightSpanOnPrimeEdge (Q.seed : ℂ).im n
  sameHeightMirrorHeightSpan :=
    towerHeightSpanOnPrimeEdge (Q.sameHeightMirror : ℂ).im n
  conjugateHeightSpan := towerHeightSpanOnPrimeEdge (Q.conjugateMember : ℂ).im n
  oppositeHeightMirrorHeightSpan :=
    towerHeightSpanOnPrimeEdge (Q.oppositeHeightMirror : ℂ).im n

/-- The proposition that all six unordered pairs of quartet voices are separated. -/
def QuartetAllSixVoiceSeparations (Q : RhGap.TrueZeroQuartet) (n : ℕ) : Prop :=
  let S := trueZeroQuartetPrimeEdgeSnapshot Q n
  S.seedVoice ≠ S.conjugateVoice
    ∧ S.seedVoice ≠ S.sameHeightMirrorVoice
    ∧ S.seedVoice ≠ S.oppositeHeightMirrorVoice
    ∧ S.conjugateVoice ≠ S.sameHeightMirrorVoice
    ∧ S.conjugateVoice ≠ S.oppositeHeightMirrorVoice
    ∧ S.sameHeightMirrorVoice ≠ S.oppositeHeightMirrorVoice

/-- The same-height upper pair remains distinct in the COMPLETE transformed edge carrier. -/
theorem quartet_seedVoice_ne_sameHeightMirrorVoice
    (Q : RhGap.TrueZeroQuartet) (n : ℕ) :
    (trueZeroQuartetPrimeEdgeSnapshot Q n).seedVoice ≠
      (trueZeroQuartetPrimeEdgeSnapshot Q n).sameHeightMirrorVoice := by
  exact distinct_trueZeros_separated_on_every_canonicalPrimeEdge
    Q.seed Q.sameHeightMirror Q.seed_ne_sameHeightMirror n

/-- Seed and conjugate remain distinct after transport. -/
theorem quartet_seedVoice_ne_conjugateVoice
    (Q : RhGap.TrueZeroQuartet) (n : ℕ) :
    (trueZeroQuartetPrimeEdgeSnapshot Q n).seedVoice ≠
      (trueZeroQuartetPrimeEdgeSnapshot Q n).conjugateVoice := by
  exact distinct_trueZeros_separated_on_every_canonicalPrimeEdge
    Q.seed Q.conjugateMember Q.seed_ne_conjugateMember n

/-- Seed and opposite-height mirror remain distinct after transport. -/
theorem quartet_seedVoice_ne_oppositeHeightMirrorVoice
    (Q : RhGap.TrueZeroQuartet) (n : ℕ) :
    (trueZeroQuartetPrimeEdgeSnapshot Q n).seedVoice ≠
      (trueZeroQuartetPrimeEdgeSnapshot Q n).oppositeHeightMirrorVoice := by
  exact distinct_trueZeros_separated_on_every_canonicalPrimeEdge
    Q.seed Q.oppositeHeightMirror Q.seed_ne_oppositeHeightMirror n

/-- Conjugate and same-height mirror remain distinct after transport. -/
theorem quartet_conjugateVoice_ne_sameHeightMirrorVoice
    (Q : RhGap.TrueZeroQuartet) (n : ℕ) :
    (trueZeroQuartetPrimeEdgeSnapshot Q n).conjugateVoice ≠
      (trueZeroQuartetPrimeEdgeSnapshot Q n).sameHeightMirrorVoice := by
  exact distinct_trueZeros_separated_on_every_canonicalPrimeEdge
    Q.conjugateMember Q.sameHeightMirror Q.conjugateMember_ne_sameHeightMirror n

/-- The lower same-height reflected pair remains distinct after transport. -/
theorem quartet_conjugateVoice_ne_oppositeHeightMirrorVoice
    (Q : RhGap.TrueZeroQuartet) (n : ℕ) :
    (trueZeroQuartetPrimeEdgeSnapshot Q n).conjugateVoice ≠
      (trueZeroQuartetPrimeEdgeSnapshot Q n).oppositeHeightMirrorVoice := by
  exact distinct_trueZeros_separated_on_every_canonicalPrimeEdge
    Q.conjugateMember Q.oppositeHeightMirror Q.conjugateMember_ne_oppositeHeightMirror n

/-- The two complementary mirrors at opposite heights remain distinct after transport. -/
theorem quartet_sameHeightMirrorVoice_ne_oppositeHeightMirrorVoice
    (Q : RhGap.TrueZeroQuartet) (n : ℕ) :
    (trueZeroQuartetPrimeEdgeSnapshot Q n).sameHeightMirrorVoice ≠
      (trueZeroQuartetPrimeEdgeSnapshot Q n).oppositeHeightMirrorVoice := by
  exact distinct_trueZeros_separated_on_every_canonicalPrimeEdge
    Q.sameHeightMirror Q.oppositeHeightMirror Q.sameHeightMirror_ne_oppositeHeightMirror n

/-- All six pairwise complex separations survive simultaneously on every canonical prime edge. -/
theorem quartet_all_six_voice_separations
    (Q : RhGap.TrueZeroQuartet) (n : ℕ) :
    QuartetAllSixVoiceSeparations Q n := by
  unfold QuartetAllSixVoiceSeparations
  exact ⟨quartet_seedVoice_ne_conjugateVoice Q n,
    quartet_seedVoice_ne_sameHeightMirrorVoice Q n,
    quartet_seedVoice_ne_oppositeHeightMirrorVoice Q n,
    quartet_conjugateVoice_ne_sameHeightMirrorVoice Q n,
    quartet_conjugateVoice_ne_oppositeHeightMirrorVoice Q n,
    quartet_sameHeightMirrorVoice_ne_oppositeHeightMirrorVoice Q n⟩

/-- The upper half of the quartet has one and the same scalar height span. -/
theorem quartet_upper_sameHeightSpan
    (Q : RhGap.TrueZeroQuartet) (n : ℕ) :
    (trueZeroQuartetPrimeEdgeSnapshot Q n).seedHeightSpan =
      (trueZeroQuartetPrimeEdgeSnapshot Q n).sameHeightMirrorHeightSpan := by
  simp [trueZeroQuartetPrimeEdgeSnapshot, Q.sameHeightMirror_im]

/-- The lower half of the quartet has one and the same scalar height span. -/
theorem quartet_lower_sameHeightSpan
    (Q : RhGap.TrueZeroQuartet) (n : ℕ) :
    (trueZeroQuartetPrimeEdgeSnapshot Q n).conjugateHeightSpan =
      (trueZeroQuartetPrimeEdgeSnapshot Q n).oppositeHeightMirrorHeightSpan := by
  simp [trueZeroQuartetPrimeEdgeSnapshot, Q.conjugateMember_im,
    Q.oppositeHeightMirror_im]

/-- Conjugation reverses the scalar height channel exactly. -/
theorem quartet_conjugateHeightSpan_eq_neg_seed
    (Q : RhGap.TrueZeroQuartet) (n : ℕ) :
    (trueZeroQuartetPrimeEdgeSnapshot Q n).conjugateHeightSpan =
      -(trueZeroQuartetPrimeEdgeSnapshot Q n).seedHeightSpan := by
  simp [trueZeroQuartetPrimeEdgeSnapshot, Q.conjugateMember_im,
    towerHeightSpanOnPrimeEdge]
  ring

/-- The complementary opposite-height mirror is likewise the negative of the upper mirror. -/
theorem quartet_oppositeHeightMirrorSpan_eq_neg_upperMirror
    (Q : RhGap.TrueZeroQuartet) (n : ℕ) :
    (trueZeroQuartetPrimeEdgeSnapshot Q n).oppositeHeightMirrorHeightSpan =
      -(trueZeroQuartetPrimeEdgeSnapshot Q n).sameHeightMirrorHeightSpan := by
  simp [trueZeroQuartetPrimeEdgeSnapshot, Q.sameHeightMirror_im,
    Q.oppositeHeightMirror_im, towerHeightSpanOnPrimeEdge]
  ring

/-- Upper height collision: raw ordinate gap is zero, while the complete transformed edge gap
is nonzero because the two genuine members are distinct. -/
theorem quartet_upper_rawHeightGap_zero_but_transformedGap_nonzero
    (Q : RhGap.TrueZeroQuartet) (n : ℕ) :
    (Q.sameHeightMirror : ℂ).im - (Q.seed : ℂ).im = 0
      ∧ transformedZeroGapOnPrimeEdge
          (Q.seed : ℂ) (Q.sameHeightMirror : ℂ) n ≠ (0, 0) := by
  constructor
  · rw [Q.sameHeightMirror_im]
    ring
  · exact transformedZeroGapOnPrimeEdge_ne_zero_of_distinct_trueZeros
      Q.seed Q.sameHeightMirror Q.seed_ne_sameHeightMirror n

/-- Lower height collision: the conjugate half of the quartet has its own raw ordinate gap zero,
while its complete transformed edge gap is also nonzero. -/
theorem quartet_lower_rawHeightGap_zero_but_transformedGap_nonzero
    (Q : RhGap.TrueZeroQuartet) (n : ℕ) :
    (Q.oppositeHeightMirror : ℂ).im - (Q.conjugateMember : ℂ).im = 0
      ∧ transformedZeroGapOnPrimeEdge
          (Q.conjugateMember : ℂ) (Q.oppositeHeightMirror : ℂ) n ≠ (0, 0) := by
  constructor
  · rw [Q.oppositeHeightMirror_im, Q.conjugateMember_im]
    ring
  · exact transformedZeroGapOnPrimeEdge_ne_zero_of_distinct_trueZeros
      Q.conjugateMember Q.oppositeHeightMirror Q.conjugateMember_ne_oppositeHeightMirror n

/-- The complete quartet transport is welded to one immutable positive von-Mangoldt prime edge. -/
theorem quartet_transport_vonMangoldt_edge_lock
    (Q : RhGap.TrueZeroQuartet) (n : ℕ) :
    RhGap.zerosPrimeGap n = RhGap.gnat n
      ∧ 0 < RhGap.gnat n
      ∧ QuartetAllSixVoiceSeparations Q n := by
  exact ⟨RhGap.ScientificRebuild20260828.vonMangoldt_prime_gap_lock n,
    RhGap.gnat_pos n,
    quartet_all_six_voice_separations Q n⟩

end RhGap.ScientificRebuild20260829

#print axioms RhGap.ScientificRebuild20260829.quartet_all_six_voice_separations
#print axioms RhGap.ScientificRebuild20260829.quartet_upper_sameHeightSpan
#print axioms RhGap.ScientificRebuild20260829.quartet_lower_sameHeightSpan
#print axioms RhGap.ScientificRebuild20260829.quartet_conjugateHeightSpan_eq_neg_seed
#print axioms RhGap.ScientificRebuild20260829.quartet_upper_rawHeightGap_zero_but_transformedGap_nonzero
#print axioms RhGap.ScientificRebuild20260829.quartet_lower_rawHeightGap_zero_but_transformedGap_nonzero
#print axioms RhGap.ScientificRebuild20260829.quartet_transport_vonMangoldt_edge_lock
