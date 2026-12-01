/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.XiAGConcreteRightHalfDegree
import RhGapCriterion.Round26ECTerminalSocketClassification
import RhGapCriterion.ZetaConjugationOrbit
import RhGapCriterion.ZetaRealAxisNonvanishing

/-!
# Xi/A-G terminal closure equivalences

This module finishes the FORMAL classification of the current terminal route.
It does not invent a new zero counter and it does not add an axiom.

The concrete object is the already certified natural-valued count
`concreteRightHalfDegree T = rightHalfMultiplicityNat T`.

We package and compare four formulations:

1. the concrete right-half count is zero at every height;
2. the concrete count is eventually strictly below one;
3. the concrete count is bounded by a nonnegative remainder tending to zero;
4. the exact right-half argument-principle contour is bounded by such a remainder.

All four are proved equivalent to `RiemannHypothesis`.

This has an important audit consequence: the remaining raw-decay statement is not an
innocent auxiliary lemma. In the present formulation it has exactly RH strength. Therefore
it may be used as a TARGET, but never be inserted as an unproved premise and then advertised
as an unconditional proof.
-/

open Complex
open scoped ComplexConjugate

noncomputable section

namespace RhGap

/-- Every concrete strict-right positive-height multiplicity count vanishes. -/
def AllConcreteRightHalfCountsZero : Prop :=
  ∀ T : ℝ, concreteRightHalfDegree T = 0

/-- Integer quantization without choosing a particular decaying scale. -/
def EventuallyConcreteRightHalfCountSubunit : Prop :=
  ∃ X : ℝ, ∀ T : ℝ, X ≤ T → (concreteRightHalfDegree T : ℝ) < 1

/-- The exact raw-count decay certificate studied by the current XI/E44 route.
The nonnegativity requirement prevents an irrelevant pathology at small/negative heights. -/
def StrictRightDecayCertificate : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∃ remainder : ℝ → ℝ,
      (∀ T : ℝ, 0 ≤ remainder T) ∧
      DecaysToZeroAtInfinity remainder ∧
      ∀ T : ℝ, (concreteRightHalfDegree T : ℝ) ≤ C * remainder T

/-- The same certificate written directly on the exact argument-principle rectangle integral. -/
def RawRightHalfContourDecayCertificate : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∃ remainder : ℝ → ℝ,
      (∀ T : ℝ, 0 ≤ remainder T) ∧
      DecaysToZeroAtInfinity remainder ∧
      ∀ {T : ℝ} (R : RightHalfPaddedRectangle T),
        -((RectangleIntegral' negLogDerivRiemannZeta R.lowerLeft R.upperRight).re)
          ≤ C * remainder T

/-- The zero function is a valid nonnegative decaying remainder. -/
theorem zeroFunction_decaysToZeroAtInfinity :
    DecaysToZeroAtInfinity (fun _ : ℝ => 0) := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro x hx
  simpa using hε

/-- RH makes every concrete positive-height right-half count zero. -/
theorem allConcreteRightHalfCountsZero_of_riemannHypothesis
    (hRH : RiemannHypothesis) : AllConcreteRightHalfCountsZero := by
  intro T
  rw [concreteRightHalfDegree_eq_zero_iff_bounded_critical_line]
  intro ρ hρ hIm hBelow
  exact hRH ρ hρ.1 hρ.2.1 hρ.2.2

/-- Vanishing of all positive-height right-half counts implies RH.
Negative-height zeros are handled by conjugation; real nontrivial zeros are already excluded
by `nontrivial_zeta_zero_im_ne_zero`. -/
theorem riemannHypothesis_of_allConcreteRightHalfCountsZero
    (hall : AllConcreteRightHalfCountsZero) : RiemannHypothesis := by
  intro ρ hzero htriv hne1
  have hnon : IsNontrivialZetaZero ρ := ⟨hzero, htriv, hne1⟩
  have him_ne : ρ.im ≠ 0 := nontrivial_zeta_zero_im_ne_zero hnon
  by_cases hpos : 0 < ρ.im
  · let T : ℝ := ρ.im + 1
    have hTzero : concreteRightHalfDegree T = 0 := hall T
    have hbounded :=
      (concreteRightHalfDegree_eq_zero_iff_bounded_critical_line T).mp hTzero
    exact hbounded ρ hnon hpos (by dsimp [T]; linarith)
  · have hle : ρ.im ≤ 0 := le_of_not_gt hpos
    have hneg : ρ.im < 0 := lt_of_le_of_ne hle him_ne
    have hzeroC : riemannZeta (conj ρ) = 0 :=
      riemannZeta_conj_eq_zero_of_zero hzero
    have hrePos : 0 < ρ.re := re_pos_of_nontrivial_zeta_zero hzero htriv
    have htrivC : ¬ IsTrivialZetaZero (conj ρ) := by
      intro ht
      have hleC := re_le_neg_two_of_isTrivialZetaZero ht
      simp only [Complex.conj_re] at hleC
      linarith
    have hne1C : conj ρ ≠ 1 := conj_ne_one_iff.mpr hne1
    have hnonC : IsNontrivialZetaZero (conj ρ) := ⟨hzeroC, htrivC, hne1C⟩
    have hposC : 0 < (conj ρ).im := by
      simp only [Complex.conj_im]
      linarith
    let T : ℝ := (conj ρ).im + 1
    have hTzero : concreteRightHalfDegree T = 0 := hall T
    have hbounded :=
      (concreteRightHalfDegree_eq_zero_iff_bounded_critical_line T).mp hTzero
    have hcriticalC : (conj ρ).re = 1 / 2 :=
      hbounded (conj ρ) hnonC hposC (by dsimp [T]; linarith)
    simpa only [Complex.conj_re] using hcriticalC

/-- Exact classification of the raw zero-count formulation. -/
theorem allConcreteRightHalfCountsZero_iff_riemannHypothesis :
    AllConcreteRightHalfCountsZero ↔ RiemannHypothesis :=
  ⟨riemannHypothesis_of_allConcreteRightHalfCountsZero,
    allConcreteRightHalfCountsZero_of_riemannHypothesis⟩

/-- Eventual subunit count already forces global zero count by monotonicity and integrality. -/
theorem allConcreteRightHalfCountsZero_of_eventually_subunit
    (h : EventuallyConcreteRightHalfCountSubunit) :
    AllConcreteRightHalfCountsZero := by
  rcases h with ⟨X, hX⟩
  apply concreteRightHalfDegree_all_zero_of_eventually_zero
  refine ⟨X, ?_⟩
  intro T hXT
  exact nat_degree_zero_of_real_upper_lt_one
    (concreteRightHalfDegree T) (concreteRightHalfDegree T : ℝ)
    le_rfl (hX T hXT)

/-- RH trivially supplies the eventual subunit property. -/
theorem eventually_subunit_of_riemannHypothesis
    (hRH : RiemannHypothesis) : EventuallyConcreteRightHalfCountSubunit := by
  have hall := allConcreteRightHalfCountsZero_of_riemannHypothesis hRH
  refine ⟨0, ?_⟩
  intro T hT
  rw [hall T]
  norm_num

/-- Exact classification of the integer-quantization formulation. -/
theorem eventuallyConcreteRightHalfCountSubunit_iff_riemannHypothesis :
    EventuallyConcreteRightHalfCountSubunit ↔ RiemannHypothesis := by
  constructor
  · intro h
    exact riemannHypothesis_of_allConcreteRightHalfCountsZero
      (allConcreteRightHalfCountsZero_of_eventually_subunit h)
  · exact eventually_subunit_of_riemannHypothesis

/-- A raw decaying count bound forces all concrete counts to vanish. -/
theorem allConcreteRightHalfCountsZero_of_decayCertificate
    (h : StrictRightDecayCertificate) : AllConcreteRightHalfCountsZero := by
  rcases h with ⟨C, hC, remainder, hnonneg, hdecay, hbound⟩
  exact concreteRightHalfDegree_all_zero_of_decay_bound
    remainder C hC hdecay hbound

/-- RH supplies the decay certificate with the identically zero remainder. -/
theorem strictRightDecayCertificate_of_riemannHypothesis
    (hRH : RiemannHypothesis) : StrictRightDecayCertificate := by
  have hall := allConcreteRightHalfCountsZero_of_riemannHypothesis hRH
  refine ⟨1, by norm_num, (fun _ : ℝ => 0), ?_, zeroFunction_decaysToZeroAtInfinity, ?_⟩
  · intro T
    norm_num
  · intro T
    rw [hall T]
    norm_num

/-- The current raw-decay socket has exactly RH strength. -/
theorem strictRightDecayCertificate_iff_riemannHypothesis :
    StrictRightDecayCertificate ↔ RiemannHypothesis := by
  constructor
  · intro h
    exact riemannHypothesis_of_allConcreteRightHalfCountsZero
      (allConcreteRightHalfCountsZero_of_decayCertificate h)
  · exact strictRightDecayCertificate_of_riemannHypothesis

/-- The exact contour certificate implies the raw-count certificate.
For positive T choose the already-proved padded rectangle; for nonpositive T the positive-height
support is empty, hence the count is zero. -/
theorem strictRightDecayCertificate_of_rawContour
    (h : RawRightHalfContourDecayCertificate) : StrictRightDecayCertificate := by
  rcases h with ⟨C, hC, remainder, hnonneg, hdecay, hcontour⟩
  refine ⟨C, hC, remainder, hnonneg, hdecay, ?_⟩
  intro T
  by_cases hT : 0 < T
  · rcases exists_rightHalfPaddedRectangle hT with ⟨R⟩
    rw [concreteRightHalfDegree_eq_neg_rectangle_re R]
    exact hcontour R
  · have hTle : T ≤ 0 := le_of_not_gt hT
    have hzero : concreteRightHalfDegree T = 0 := by
      rw [concreteRightHalfDegree_eq_zero_iff_bounded_critical_line]
      intro ρ hρ hIm hBelow
      exfalso
      linarith
    rw [hzero]
    simpa using mul_nonneg hC.le (hnonneg T)

/-- Conversely, the exact argument-principle identity transports any raw-count decay bound to
all padded rectangles with no loss. -/
theorem rawContourDecayCertificate_of_strictRight
    (h : StrictRightDecayCertificate) : RawRightHalfContourDecayCertificate := by
  rcases h with ⟨C, hC, remainder, hnonneg, hdecay, hbound⟩
  refine ⟨C, hC, remainder, hnonneg, hdecay, ?_⟩
  intro T R
  rw [← concreteRightHalfDegree_eq_neg_rectangle_re R]
  exact hbound T

/-- The contour and raw-count decay formulations are literally equivalent. -/
theorem rawRightHalfContourDecayCertificate_iff_strictRightDecayCertificate :
    RawRightHalfContourDecayCertificate ↔ StrictRightDecayCertificate :=
  ⟨strictRightDecayCertificate_of_rawContour,
    rawContourDecayCertificate_of_strictRight⟩

/-- Final classification: the exact decaying right-half contour statement is itself equivalent to RH. -/
theorem rawRightHalfContourDecayCertificate_iff_riemannHypothesis :
    RawRightHalfContourDecayCertificate ↔ RiemannHypothesis :=
  rawRightHalfContourDecayCertificate_iff_strictRightDecayCertificate.trans
    strictRightDecayCertificate_iff_riemannHypothesis

#print axioms RhGap.allConcreteRightHalfCountsZero_iff_riemannHypothesis
#print axioms RhGap.eventuallyConcreteRightHalfCountSubunit_iff_riemannHypothesis
#print axioms RhGap.strictRightDecayCertificate_iff_riemannHypothesis
#print axioms RhGap.rawRightHalfContourDecayCertificate_iff_strictRightDecayCertificate
#print axioms RhGap.rawRightHalfContourDecayCertificate_iff_riemannHypothesis

end RhGap
