/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26ATCompiledTerminalJunctionAudit

/-!
# Tour 10AU — reflected-defect eventuality and the next terminal boundary

This file starts exactly from the compiled Tour 10AT boundary.  It introduces no new grammar,
no synthetic zero state, no energy and no collective projection.

The key observation is that the cofinality counterexample of 10AT-D is purely set-theoretic.
It disappears if the reflected-row defect is eventually present at *every* prime transition.
The exact analytic object carrying that stronger statement is the complex difference

`term(x, ρ) - term(x, reflectConjZero ρ)`.

The file therefore does four things, all without assuming the conclusion of RH.

1. It identifies a row defect at a prime transition with a change of that exact complex
   reflected difference between the two consecutive prime scales.
2. It names the stronger, grammar-independent analytic candidate
   `ReflectedDifferenceEventuallyStrictOnPrimes`: off the critical line, the norm of this
   difference is eventually strictly increasing along consecutive prime scales.
3. It proves that this candidate is sufficient to close the 10AT interface
   `DefectColumnMeetsChangeFamily`, because change-family columns are already known to be
   unbounded by Dirichlet.
4. It writes the *entire remaining terminal chain* to Mathlib's `RiemannHypothesis` under a
   second property, `ReflectedChangeFamilyCompatibility`, and immediately proves the
   non-circularity warning: once the eventual-defect candidate is available, that second
   property is equivalent to RH.  It is therefore a terminal boundary diagnostic, NOT a
   permissible new premise.

Consequently this module does NOT claim RH.  The live mathematical task after this file is
precisely to decide `ReflectedDifferenceEventuallyStrictOnPrimes` from the already compiled
Perron term, preferably through an exact norm-square formula and eventual monotonicity.  If
that succeeds, `DefectColumnMeetsChangeFamily` is closed unconditionally and the remaining
prime-side compatibility boundary is exposed as target-strength rather than hidden.
-/

noncomputable section

open Complex Finset

namespace RhGap

/-! ## AU-A — the exact reflected difference -/

/-- Exact complex difference between the two individual reflected rows at real scale `x`.
This is only a transparent name for two already existing Perron contributions. -/
noncomputable def reflectedResidueDifference
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (x : ℝ) : ℂ :=
  nontrivialZeroResidueTerm x ρ - nontrivialZeroResidueTerm x (reflectConjZero ρ)

/-- A row defect at column `0` is exactly a change of the reflected difference between the
consecutive prime scales `p n` and `p (n+1)`.  No norm or projection is used in this identity. -/
theorem rowContributionDefect_iff_reflectedResidueDifference_changes
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n : ℕ) :
    RowContributionDefect ρ (reflectConjZero ρ) n 0 ↔
      reflectedResidueDifference ρ (p (n + 1) : ℝ)
        ≠ reflectedResidueDifference ρ (p n : ℝ) := by
  constructor
  · intro hdef hsame
    apply hdef
    unfold zeroPrimeStepContribution
    simp only [Nat.add_zero]
    unfold reflectedResidueDifference at hsame
    linear_combination hsame
  · intro hchange hsteps
    apply hchange
    unfold zeroPrimeStepContribution at hsteps
    simp only [Nat.add_zero] at hsteps
    unfold reflectedResidueDifference
    linear_combination hsteps

/-- Strict growth of the norm of the reflected difference across one prime step forces the
individual row defect on that same step. -/
theorem rowContributionDefect_of_reflectedDifference_norm_lt
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n : ℕ)
    (h : ‖reflectedResidueDifference ρ (p n : ℝ)‖
      < ‖reflectedResidueDifference ρ (p (n + 1) : ℝ)‖) :
    RowContributionDefect ρ (reflectConjZero ρ) n 0 := by
  rw [rowContributionDefect_iff_reflectedResidueDifference_changes]
  intro heq
  rw [heq] at h
  exact (lt_irrefl _ h)

/-! ## AU-B — stronger analytic candidate than mere cofinality -/

/-- **Candidate to decide, not an assumption of the program.**

For every genuine nontrivial zero off the critical line, the norm of the exact reflected-row
difference is eventually strictly increasing at every consecutive prime scale.

This statement contains no grammar family and no conclusion about the critical line.  Its role
is to replace the generic set-theoretic cofinality of AT-A by a cofinite defect tail.  The
intended proof route is analytic and local to the already compiled Perron term:

`term(x,ρ) = -m(ρ) * x^ρ / (ρ(ρ+1))`.

Because `ρ` and `reflectConjZero ρ` have the same imaginary part and complementary real parts,
the squared norm of their difference is a sum of two real powers plus one `x` cross term; one
of the two powers dominates when `Re ρ ≠ 1/2`.  That calculus statement is deliberately NOT
asserted in this file. -/
def ReflectedDifferenceEventuallyStrictOnPrimes : Prop :=
  ∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, (ρ : ℂ).re ≠ 1 / 2 →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖reflectedResidueDifference ρ (p n : ℝ)‖
        < ‖reflectedResidueDifference ρ (p (n + 1) : ℝ)‖

/-- The analytic candidate yields a cofinite, not merely cofinal, tail of defect columns. -/
theorem reflectedDifferenceEventuallyStrict_gives_defect_tail
    (hstrict : ReflectedDifferenceEventuallyStrictOnPrimes)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ})
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      RowContributionDefect ρ (reflectConjZero ρ) n 0 := by
  obtain ⟨N, hN⟩ := hstrict ρ hoff
  refine ⟨N, ?_⟩
  intro n hn
  exact rowContributionDefect_of_reflectedDifference_norm_lt ρ n (hN n hn)

/-! ## AU-C — closing the 10AT intersection interface from a cofinite defect tail -/

/-- If the reflected difference is eventually strict on consecutive prime scales, then the
10AT missing interface is no longer missing: choose a non-maintenance (`2/4`) prime-gap column
beyond the defect threshold supplied by AU-B. -/
theorem defectColumnMeetsChangeFamily_of_reflectedDifferenceEventuallyStrict
    (hstrict : ReflectedDifferenceEventuallyStrictOnPrimes) :
    DefectColumnMeetsChangeFamily := by
  intro ρ hoff
  obtain ⟨N, htail⟩ := reflectedDifferenceEventuallyStrict_gives_defect_tail hstrict ρ hoff
  obtain ⟨n, hnmax, hclass0⟩ := exists_gap_class_ne_zero_ge (max N 2)
  have hnN : N ≤ n := le_trans (Nat.le_max_left N 2) hnmax
  have hn2 : 2 ≤ n := le_trans (Nat.le_max_right N 2) hnmax
  have hdef := htail n hnN
  rcases gap_mod6_exhaustive (le_trans (by norm_num) hn2) with h0 | h2 | h4
  · exact False.elim (hclass0 h0)
  · exact ⟨n, hn2, hdef, Or.inl h2⟩
  · exact ⟨n, hn2, hdef, Or.inr h4⟩

/-- Concrete payoff: the analytic candidate reaches the strong AS4 branch at an actual
change-family column. -/
theorem strong_change_family_defect_of_reflectedDifferenceEventuallyStrict
    (hstrict : ReflectedDifferenceEventuallyStrictOnPrimes)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ n : ℕ, 2 ≤ n ∧ grammarWeight n 0 ≠ 0 ∧
      grammarVoiceStep ρ n 0 ≠ grammarVoiceStep (reflectConjZero ρ) n 0 :=
  strong_dichotomy_branch_of_defectColumnMeetsChangeFamily
    (defectColumnMeetsChangeFamily_of_reflectedDifferenceEventuallyStrict hstrict) hoff

/-! ## AU-D — terminal boundary exposed, not assumed -/

/-- A prime-side compatibility statement saying that reflected rows cannot differ on a genuine
change-family column.  This is introduced ONLY to expose the exact remaining terminal logical
boundary.  It is not declared true and must not be used as an input to future work. -/
def ReflectedChangeFamilyCompatibility : Prop :=
  ∀ (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n : ℕ), 2 ≤ n →
    (gnat n % 6 = 2 ∨ gnat n % 6 = 4) →
    ¬ RowContributionDefect ρ (reflectConjZero ρ) n 0

/-- `DefectColumnMeetsChangeFamily` plus the compatibility boundary excludes every off-line
nontrivial zero. -/
theorem critical_line_of_defectColumnMeetsChangeFamily_and_compatibility
    (hmeet : DefectColumnMeetsChangeFamily)
    (hcompat : ReflectedChangeFamilyCompatibility) :
    ∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, (ρ : ℂ).re = 1 / 2 := by
  intro ρ
  by_contra hoff
  obtain ⟨n, hn2, hdef, hfam⟩ := hmeet ρ hoff
  exact hcompat ρ n hn2 hfam hdef

/-- Full Mathlib RH wrapper, with every premise visible. -/
theorem riemannHypothesis_of_defectColumnMeetsChangeFamily_and_compatibility
    (hmeet : DefectColumnMeetsChangeFamily)
    (hcompat : ReflectedChangeFamilyCompatibility) :
    RH := by
  have hline := critical_line_of_defectColumnMeetsChangeFamily_and_compatibility hmeet hcompat
  unfold RH RiemannHypothesis
  intro s hz htriv hs1
  have hnt : ¬ IsTrivialZetaZero s := by
    simpa [IsTrivialZetaZero] using htriv
  exact hline ⟨s, hz, hnt, hs1⟩

/-- The whole proposed AU route reaches Mathlib RH if both the analytic eventuality and the
terminal compatibility boundary are supplied.  This theorem is a dependency certificate, not
a proof of either premise. -/
theorem riemannHypothesis_of_reflectedDifferenceEventuallyStrict_and_compatibility
    (hstrict : ReflectedDifferenceEventuallyStrictOnPrimes)
    (hcompat : ReflectedChangeFamilyCompatibility) :
    RH :=
  riemannHypothesis_of_defectColumnMeetsChangeFamily_and_compatibility
    (defectColumnMeetsChangeFamily_of_reflectedDifferenceEventuallyStrict hstrict) hcompat

/-! ## AU-E — non-circularity audit of the terminal boundary -/

/-- RH trivially supplies reflected change-family compatibility, because the reflection fixes
all nontrivial zeros. -/
theorem reflectedChangeFamilyCompatibility_of_RH (hRH : RH) :
    ReflectedChangeFamilyCompatibility := by
  intro ρ n _hn _hfam
  have hon : (ρ : ℂ).re = 1 / 2 := by
    unfold RH RiemannHypothesis at hRH
    have hnt : ¬ ∃ k : ℕ, (ρ : ℂ) = -2 * ((k : ℂ) + 1) := by
      simpa [IsTrivialZetaZero] using ρ.property.2.1
    exact hRH (ρ : ℂ) ρ.property.1 hnt ρ.property.2.2
  rw [reflectConjZero_eq_self_iff.mpr hon]
  exact fun hdef => hdef rfl

/-- **Critical audit.** Once AU-B is proved, `ReflectedChangeFamilyCompatibility` is exactly
RH-strength.  Therefore it is NOT a legitimate successor lemma to assume or attack as though it
were a weaker prime law.  The only live new mathematical content introduced by 10AU is the
analytic eventuality candidate itself; after it is decided, a genuinely weaker row-sensitive
prime consequence must still be found if RH has not already been reached by another route. -/
theorem reflectedChangeFamilyCompatibility_iff_RH_of_eventualStrict
    (hstrict : ReflectedDifferenceEventuallyStrictOnPrimes) :
    ReflectedChangeFamilyCompatibility ↔ RH := by
  constructor
  · intro hcompat
    exact riemannHypothesis_of_reflectedDifferenceEventuallyStrict_and_compatibility
      hstrict hcompat
  · exact reflectedChangeFamilyCompatibility_of_RH

end RhGap

/-!
## Axiom audit targets
-/

#print axioms RhGap.rowContributionDefect_iff_reflectedResidueDifference_changes
#print axioms RhGap.defectColumnMeetsChangeFamily_of_reflectedDifferenceEventuallyStrict
#print axioms RhGap.strong_change_family_defect_of_reflectedDifferenceEventuallyStrict
#print axioms RhGap.critical_line_of_defectColumnMeetsChangeFamily_and_compatibility
#print axioms RhGap.riemannHypothesis_of_reflectedDifferenceEventuallyStrict_and_compatibility
#print axioms RhGap.reflectedChangeFamilyCompatibility_iff_RH_of_eventualStrict
