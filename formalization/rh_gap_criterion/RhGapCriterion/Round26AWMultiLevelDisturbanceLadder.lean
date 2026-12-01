/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26AVReflectedDifferenceClosedForm
import RhGapCriterion.ZeroPrimeCompleteGrammarOccurrences
import RhGapCriterion.Round26B4ReflectedPairLabelledTransport

/-!
# Tour 10AW — multi-level disturbance ladder

Tour 10AV closes `DefectColumnMeetsChangeFamily`: an off-critical reflected pair has a
cofinite tail of individual row defects, and at a genuine change-family (`2/4`) column that
defect survives the nonzero grammatical weight.

The terminal search must not require the contradiction to occur at that first local impact.
This module formalises a stricter rule:

> follow the same row-labelled disturbance through every information-preserving layer and
> search for the first layer where an unconditional prime-side rigidity forbids it.

Four attack surfaces are kept distinct.

1. weighted individual transition (`grammarVoiceStep`);
2. labelled transition window, kept as a vector rather than prematurely summed;
3. the same vector conditioned by the canonical family and by the canonical pattern occurring
   at the witness position;
4. the later labelled complex `psi` bridge, where LEFT and RIGHT are already known to remain
   distinct while their exact total decomposition still holds.

No new incompatibility law is postulated.  In particular this file does NOT assume
`ReflectedChangeFamilyCompatibility`, `PrimeSideLabelledEntryUniqueness`, real-psi separation,
non-cancellation, or RH.  The scalar `grammarVoiceRow` is recorded only as the sum of the
labelled window; the vector is the lossless carrier.
-/

noncomputable section

open Complex Finset

namespace RhGap

/-! ## AW-A — lossless labelled windows -/

/-- The row-labelled weighted window.  Unlike `grammarVoiceRow`, this object does not sum its
columns: every canonical transition remains individually addressable. -/
noncomputable def weightedRowWindow
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) : Fin K → ℂ :=
  fun k => grammarVoiceStep ρ n k.1

/-- `grammarVoiceRow` is exactly the scalar aggregation of the lossless vector above.  This
identity locates the aggregation operator; it does not assert that aggregation is injective. -/
theorem weightedRowWindow_sum_eq_grammarVoiceRow
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) :
    (∑ k : Fin K, weightedRowWindow ρ n K k) = grammarVoiceRow ρ n K := by
  calc
    (∑ k : Fin K, weightedRowWindow ρ n K k) = grammarVoiceRowFin ρ n K := by rfl
    _ = grammarVoiceRow ρ n K := grammarVoiceRowFin_eq_grammarVoiceRow ρ n K

/-- A defect in the first cell survives in every nonempty labelled window containing it. -/
theorem weightedRowWindow_ne_of_zero_step_ne
    (ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) (hK : 0 < K)
    (hstep : grammarVoiceStep ρ n 0 ≠ grammarVoiceStep σ n 0) :
    weightedRowWindow ρ n K ≠ weightedRowWindow σ n K := by
  intro hEq
  apply hstep
  have h0 := congrFun hEq (⟨0, hK⟩ : Fin K)
  simpa [weightedRowWindow] using h0

/-! ## AW-B — canonical family-conditioned carrier -/

/-- Keep only columns belonging to the same canonical gap family as the first column of the
window.  The selector is prime-only (`gnat`), while the retained value remains row-sensitive. -/
noncomputable def canonicalFamilyMaskedWindow
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) : Fin K → ℂ :=
  fun k =>
    if gnat (n + k.1) % 6 = gnat n % 6 then grammarVoiceStep ρ n k.1 else 0

/-- The base cell is never lost by its own canonical-family mask. -/
theorem canonicalFamilyMaskedWindow_ne_of_zero_step_ne
    (ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) (hK : 0 < K)
    (hstep : grammarVoiceStep ρ n 0 ≠ grammarVoiceStep σ n 0) :
    canonicalFamilyMaskedWindow ρ n K ≠ canonicalFamilyMaskedWindow σ n K := by
  intro hEq
  apply hstep
  have h0 := congrFun hEq (⟨0, hK⟩ : Fin K)
  simpa [canonicalFamilyMaskedWindow] using h0

/-- The one-column family object realised at `n`, used only to connect the mask to the already
compiled occurrence transport `M^Z=M`. -/
def canonicalSingletonFamily (n : ℕ) : Fin 1 → ℕ :=
  fun _ => gnat n % 6

/-- The canonical family realised at `n` is an occurrence at exactly the same position in the
prime history and in the zero-reconstructed history. -/
theorem canonical_family_occurs_in_both_histories (n : ℕ) :
    n ∈ familyOccurrenceSet gnat 1 (canonicalSingletonFamily n) ∧
    n ∈ familyOccurrenceSet zerosPrimeGap 1 (canonicalSingletonFamily n) := by
  have hp : n ∈ familyOccurrenceSet gnat 1 (canonicalSingletonFamily n) := by
    change (fun i : Fin 1 => gnat (n + i.1) % 6) = canonicalSingletonFamily n
    funext i
    fin_cases i
    simp [canonicalSingletonFamily]
  exact ⟨hp, (zero_prime_family_occurrence_iff 1 (canonicalSingletonFamily n) n).2 hp⟩

/-! ## AW-C — canonical pattern-conditioned carrier -/

/-- Keep only columns whose canonical prime pattern of width `w` is the same as the pattern
starting at the first column.  Again the selector is prime-only and the retained value is the
row-sensitive weighted contribution. -/
noncomputable def canonicalPatternMaskedWindow
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K w : ℕ) : Fin K → ℂ :=
  fun k =>
    haveI := Classical.propDecidable
      (patternShapeOf p gnat (n + k.1) w = patternShapeOf p gnat n w)
    if patternShapeOf p gnat (n + k.1) w = patternShapeOf p gnat n w
    then grammarVoiceStep ρ n k.1
    else 0

/-- The base cell is never lost by conditioning on the actual canonical pattern that starts at
that same position. -/
theorem canonicalPatternMaskedWindow_ne_of_zero_step_ne
    (ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K w : ℕ) (hK : 0 < K)
    (hstep : grammarVoiceStep ρ n 0 ≠ grammarVoiceStep σ n 0) :
    canonicalPatternMaskedWindow ρ n K w ≠ canonicalPatternMaskedWindow σ n K w := by
  intro hEq
  apply hstep
  have h0 := congrFun hEq (⟨0, hK⟩ : Fin K)
  simpa [canonicalPatternMaskedWindow] using h0

/-- The canonical pattern selected at `n` occurs at the same position in `M` and `M^Z`, for
arbitrary width.  This theorem prevents a future proof from silently replacing the common
prime grammar by a row-dependent pseudo-pattern. -/
theorem canonical_pattern_occurs_in_both_histories (n w : ℕ) :
    n ∈ patternOccurrenceSet p gnat w (patternShapeOf p gnat n w) ∧
    n ∈ patternOccurrenceSet zerosPrimePosition zerosPrimeGap w (patternShapeOf p gnat n w) := by
  have hp : n ∈ patternOccurrenceSet p gnat w (patternShapeOf p gnat n w) := by
    change patternShapeOf p gnat n w = patternShapeOf p gnat n w
    rfl
  exact ⟨hp, (zero_prime_pattern_occurrence_iff w (patternShapeOf p gnat n w) n).2 hp⟩

/-! ## AW-D — the change-family transition is now unconditional -/

/-- A genuine `2/4` family forces a nonzero grammatical weight at column zero. -/
theorem grammarWeight_ne_zero_of_change_family
    (n : ℕ) (hn : 2 ≤ n) (hfam : gnat n % 6 = 2 ∨ gnat n % 6 = 4) :
    grammarWeight n 0 ≠ 0 := by
  have hweight :
      grammarWeight n 0
        = (if gnat n % 6 = 4 then (1 : ℤ) else 0)
          - (if gnat n % 6 = 2 then (1 : ℤ) else 0) := by
    simpa using grammarWeight_eq_family_signed n 0 (by simpa using hn)
  rcases hfam with h2 | h4
  · rw [hweight, h2]
    norm_num
  · rw [hweight, h4]
    norm_num

/-- 10AV, rewritten with the family label retained explicitly.  The same column carries a
canonical change family, a nonzero weight and a row-sensitive weighted-step defect. -/
theorem change_family_weighted_step_defect_proved
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ n : ℕ, 2 ≤ n ∧
      (gnat n % 6 = 2 ∨ gnat n % 6 = 4) ∧
      grammarWeight n 0 ≠ 0 ∧
      grammarVoiceStep ρ n 0 ≠ grammarVoiceStep (reflectConjZero ρ) n 0 := by
  have hmeet : DefectColumnMeetsChangeFamily := defectColumnMeetsChangeFamily_proved
  obtain ⟨n, hn, hdef, hfam⟩ := hmeet ρ hoff
  have hw : grammarWeight n 0 ≠ 0 := grammarWeight_ne_zero_of_change_family n hn hfam
  have hstep : grammarVoiceStep ρ n 0 ≠ grammarVoiceStep (reflectConjZero ρ) n 0 :=
    (rowContributionDefect_grammarVoiceStep_iff_of_weight_ne_zero
      ρ (reflectConjZero ρ) n 0 hw).2 hdef
  exact ⟨n, hn, hfam, hw, hstep⟩

/-! ## AW-E — one witness, three early attack levels -/

/-- A rigid certificate that keeps the SAME prime index and the SAME two reflected rows while
lifting the already-proved weighted defect through three non-lossy views.

The vector fields are deliberately not scalar sums.  They certify attack surfaces; they do not
assert that a prime-side theorem already forbids the values. -/
structure EarlyMultiLevelDisturbance
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) where
  primeIndex : ℕ
  primeIndex_ge_two : 2 ≤ primeIndex
  changeFamily : gnat primeIndex % 6 = 2 ∨ gnat primeIndex % 6 = 4
  weight_ne_zero : grammarWeight primeIndex 0 ≠ 0
  weightedStepDefect :
    grammarVoiceStep ρ primeIndex 0
      ≠ grammarVoiceStep (reflectConjZero ρ) primeIndex 0
  everyLabelledWindowDefect : ∀ K : ℕ, 0 < K →
    weightedRowWindow ρ primeIndex K
      ≠ weightedRowWindow (reflectConjZero ρ) primeIndex K
  everyFamilyMaskedWindowDefect : ∀ K : ℕ, 0 < K →
    canonicalFamilyMaskedWindow ρ primeIndex K
      ≠ canonicalFamilyMaskedWindow (reflectConjZero ρ) primeIndex K
  everyPatternMaskedWindowDefect : ∀ w K : ℕ, 0 < K →
    canonicalPatternMaskedWindow ρ primeIndex K w
      ≠ canonicalPatternMaskedWindow (reflectConjZero ρ) primeIndex K w
  familyOccursPrime :
    primeIndex ∈ familyOccurrenceSet gnat 1 (canonicalSingletonFamily primeIndex)
  familyOccursReconstructed :
    primeIndex ∈ familyOccurrenceSet zerosPrimeGap 1 (canonicalSingletonFamily primeIndex)
  patternOccursPrime : ∀ w : ℕ,
    primeIndex ∈ patternOccurrenceSet p gnat w (patternShapeOf p gnat primeIndex w)
  patternOccursReconstructed : ∀ w : ℕ,
    primeIndex ∈ patternOccurrenceSet zerosPrimePosition zerosPrimeGap w
      (patternShapeOf p gnat primeIndex w)

/-- Every genuine off-critical zero supplies the full early multi-level certificate. -/
theorem earlyMultiLevelDisturbance_exists
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    Nonempty (EarlyMultiLevelDisturbance ρ) := by
  obtain ⟨n, hn, hfam, hw, hstep⟩ := change_family_weighted_step_defect_proved hoff
  have hfamily := canonical_family_occurs_in_both_histories n
  refine ⟨{
    primeIndex := n
    primeIndex_ge_two := hn
    changeFamily := hfam
    weight_ne_zero := hw
    weightedStepDefect := hstep
    everyLabelledWindowDefect := ?_
    everyFamilyMaskedWindowDefect := ?_
    everyPatternMaskedWindowDefect := ?_
    familyOccursPrime := hfamily.1
    familyOccursReconstructed := hfamily.2
    patternOccursPrime := ?_
    patternOccursReconstructed := ?_
  }⟩
  · intro K hK
    exact weightedRowWindow_ne_of_zero_step_ne ρ (reflectConjZero ρ) n K hK hstep
  · intro K hK
    exact canonicalFamilyMaskedWindow_ne_of_zero_step_ne
      ρ (reflectConjZero ρ) n K hK hstep
  · intro w K hK
    exact canonicalPatternMaskedWindow_ne_of_zero_step_ne
      ρ (reflectConjZero ρ) n K w hK hstep
  · intro w
    exact (canonical_pattern_occurs_in_both_histories n w).1
  · intro w
    exact (canonical_pattern_occurs_in_both_histories n w).2

/-! ## AW-F — a genuinely later attack level: the complex psi bridge -/

/-- A later witness need not be the first impacted column.  It records a possibly different
integer scale where the two labelled reflected components are still distinct at the last
complex `psi` level while the exact LEFT+RIGHT+REST decomposition of the canonical zero side
holds at that same scale. -/
structure ComplexPsiDisturbance
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) where
  psiIndex : ℕ
  psiIndex_ge_two : 2 ≤ psiIndex
  leftRightSeparated :
    primitivePsiPart (reflectedPairLeftPrimitive ρ) (psiIndex : ℝ)
      ≠ primitivePsiPart (reflectedPairRightPrimitive ρ) (psiIndex : ℝ)
  exactTotalDecomposition :
    psiRecoveredFromZeros (psiIndex : ℝ)
      = primitivePsiPart (reflectedPairLeftPrimitive ρ) (psiIndex : ℝ)
        + primitivePsiPart (reflectedPairRightPrimitive ρ) (psiIndex : ℝ)
        + primitivePsiPart (reflectedPairRestPrimitive ρ) (psiIndex : ℝ)

/-- The late complex-psi attack surface exists for every off-critical zero, with no additional
hypothesis. -/
theorem complexPsiDisturbance_exists
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    Nonempty (ComplexPsiDisturbance ρ) := by
  obtain ⟨hre0, hre1⟩ := isNontrivialZetaZero_re_mem_Ioo ρ.property
  obtain ⟨n, hn, hsep⟩ := reflectedPair_psi_separated hre0 hre1 hoff
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdecomp := psiRecoveredFromZeros_eq_left_add_right_add_rest
    (t := (n : ℝ)) hnR (ρ := ρ) hoff
  exact ⟨{
    psiIndex := n
    psiIndex_ge_two := hn
    leftRightSeparated := hsep
    exactTotalDecomposition := hdecomp
  }⟩

/-- At the next canonical transport level the real-part map is already known to be
non-injective.  Thus complex `psi` is a certified late attack level; real projection is a
certified information-loss boundary, not a contradiction. -/
theorem complexPsi_attack_survives_before_real_projection
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    Nonempty (ComplexPsiDisturbance ρ) ∧ ¬ Function.Injective Complex.re :=
  ⟨complexPsiDisturbance_exists hoff, complex_re_not_injective⟩

/-! ## AW-G — the multi-level search surface -/

/-- Formal statement of the terminal search principle: a single off-critical pair produces
several independently addressable disturbance levels.  A future contradiction may be found at
any one of them; nothing requires it to be the first local impact. -/
theorem offline_has_multiple_preserved_disturbance_levels
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    Nonempty (EarlyMultiLevelDisturbance ρ) ∧
    Nonempty (ComplexPsiDisturbance ρ) ∧
    ¬ Function.Injective Complex.re :=
  ⟨earlyMultiLevelDisturbance_exists hoff,
    complexPsiDisturbance_exists hoff,
    complex_re_not_injective⟩

end RhGap

/-!
## Axiom audit targets
-/

#print axioms RhGap.weightedRowWindow_sum_eq_grammarVoiceRow
#print axioms RhGap.canonical_family_occurs_in_both_histories
#print axioms RhGap.canonical_pattern_occurs_in_both_histories
#print axioms RhGap.change_family_weighted_step_defect_proved
#print axioms RhGap.earlyMultiLevelDisturbance_exists
#print axioms RhGap.complexPsiDisturbance_exists
#print axioms RhGap.complexPsi_attack_survives_before_real_projection
#print axioms RhGap.offline_has_multiple_preserved_disturbance_levels
