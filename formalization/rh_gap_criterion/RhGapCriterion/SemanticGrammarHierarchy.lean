/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticProofSpine
import RhGapCriterion.ZeroPrimeCompleteGrammarOccurrences
import RhGapCriterion.PrimeDeterminedZeroCompleteGrammar

/-!
# Semantic grammar hierarchy

This module exposes semantic levels that were already carried by the historical grammar
objects but were not named in the active proof API.

It introduces no new arithmetic hypothesis and no terminal critical-line premise.

The active distinctions are:

* primitive family = the mod-6 family attached to one gap/transition;
* pattern family = a higher-level class of pattern shapes sharing the same ordered primitive
  family signature while their exact gap values may differ;
* meta-pattern = the ordered organization of transitions, patterns, pattern families,
  primitive families and block boundaries;
* global occupation profile = exact occurrence counts on every initial segment, not an
  asymptotic density claim;
* multiplicity determination = the prime-determined zero source contains the same
  multiplicities as the canonical zeta-zero source.
-/

open Finset

noncomputable section

namespace RhGap

/-- Ordered primitive-family signature carried by a pattern shape.  This is a higher-level
projection: exact gaps may differ while their ordered grammatical family classes agree. -/
abbrev PatternFamilySignature (k : ℕ) := Fin k → ℕ

namespace PatternShape

/-- The grammatical family signature of a pattern, obtained from the ordered gap classes. -/
def familySignature {k : ℕ} (S : PatternShape k) : PatternFamilySignature k :=
  fun i => S.gap i % 6

end PatternShape

/-- A family of patterns is identified by the ordered primitive-family role shared by its
members.  It is intentionally distinct from the primitive family of one gap. -/
structure PatternFamily (k : ℕ) where
  signature : PatternFamilySignature k

namespace PatternFamily

/-- Membership in a pattern family: same ordered primitive-family signature. -/
def Contains {k : ℕ} (F : PatternFamily k) (S : PatternShape k) : Prop :=
  S.familySignature = F.signature

end PatternFamily

/-- Canonical pattern family containing a given pattern shape. -/
def patternFamilyOf {k : ℕ} (S : PatternShape k) : PatternFamily k :=
  ⟨S.familySignature⟩

@[simp] theorem patternFamilyOf_contains {k : ℕ} (S : PatternShape k) :
    (patternFamilyOf S).Contains S := rfl

/-- Pattern-family class at a real history position. -/
def patternFamilyAt (pos gap : ℕ → ℕ) (n k : ℕ) : PatternFamily k :=
  patternFamilyOf (patternShapeOf pos gap n k)

/-- The higher-level pattern family reconstructed from the zero history is exactly the one
read from the canonical prime history. -/
theorem zero_prime_patternFamilyAt_eq (n k : ℕ) :
    patternFamilyAt zerosPrimePosition zerosPrimeGap n k
      = patternFamilyAt p gnat n k :=
  zero_reconstructed_any_derived_object_eq
    (fun pos gap => patternFamilyAt pos gap n k)

/-- Semantic meta-pattern view of a grammar block.  This is not merely a longer pattern: it
records the ordered organization of local patterns and their higher-level families together
with primitive families and block boundaries. -/
structure MetaPatternView where
  transitions : List Transform6
  patterns : List (PatternShape 1)
  patternFamilies : List (PatternFamily 1)
  primitiveFamilies : List ℕ
  entry : ℕ
  exitState : ℕ

/-- Canonical meta-pattern projection of a complete grammar block. -/
def metaPatternViewOfBlock {n k : ℕ} (B : CompleteGrammarBlock n k) : MetaPatternView where
  transitions := B.transitionOrder
  patterns := B.patternOrder
  patternFamilies := B.patternOrder.map patternFamilyOf
  primitiveFamilies := B.familyOrder
  entry := B.entry
  exitState := B.exitState

/-- The complete meta-pattern view is transported exactly from the reconstructed zero history
to the canonical prime history. -/
theorem zero_prime_metaPatternView_eq (n k : ℕ) :
    metaPatternViewOfBlock
        (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k)
      = metaPatternViewOfBlock (completeGrammarBlockOf piCount p gnat n k) :=
  zero_reconstructed_any_count_position_gap_object_eq
    (fun count pos gap => metaPatternViewOfBlock (completeGrammarBlockOf count pos gap n k))

/-- Exact global occupation profile of one pattern: number of occurrences in every initial
segment.  This is deliberately not called an asymptotic density. -/
noncomputable def patternOccupationProfile
    (pos gap : ℕ → ℕ) (k : ℕ) (S : PatternShape k) : ℕ → ℕ :=
  fun N => by
    classical
    exact ((Finset.range N).filter (fun n => patternShapeOf pos gap n k = S)).card

/-- Exact global occupation profile of one primitive-family word. -/
noncomputable def primitiveFamilyOccupationProfile
    (gap : ℕ → ℕ) (k : ℕ) (f : Fin k → ℕ) : ℕ → ℕ :=
  fun N => by
    classical
    exact ((Finset.range N).filter
      (fun n => (fun i : Fin k => gap (n + i.1) % 6) = f)).card

/-- Pattern occupation profiles agree at every scale between reconstructed and prime histories. -/
theorem zero_prime_patternOccupationProfile_eq
    (k : ℕ) (S : PatternShape k) :
    patternOccupationProfile zerosPrimePosition zerosPrimeGap k S
      = patternOccupationProfile p gnat k S := by
  funext N
  exact zero_prime_pattern_occurrence_count_eq k N S

/-- Primitive-family occupation profiles agree at every scale between reconstructed and prime
histories. -/
theorem zero_prime_primitiveFamilyOccupationProfile_eq
    (k : ℕ) (f : Fin k → ℕ) :
    primitiveFamilyOccupationProfile zerosPrimeGap k f
      = primitiveFamilyOccupationProfile gnat k f := by
  funext N
  exact zero_prime_family_occurrence_count_eq k N f

/-- Prime determination fixes multiplicity as part of the zero source, not merely zero
membership. -/
theorem prime_history_determines_zero_multiplicity
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) :
    (primeDeterminedZeroSource F).mult = canonicalZetaZeroSource.mult := by
  exact congrArg ZeroSource.mult (primeDeterminedZeroSource_eq_canonical F hF)

/-- Active semantic hierarchy coverage.  Every item is nonterminal and already follows from
existing transport/determination theorems. -/
structure PrimeZeroSemanticHierarchyCoverage : Prop where
  patternFamilyTransport : ∀ n k : ℕ,
    patternFamilyAt zerosPrimePosition zerosPrimeGap n k
      = patternFamilyAt p gnat n k
  metaPatternTransport : ∀ n k : ℕ,
    metaPatternViewOfBlock
        (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k)
      = metaPatternViewOfBlock (completeGrammarBlockOf piCount p gnat n k)
  patternOccupationTransport : ∀ (k : ℕ) (S : PatternShape k),
    patternOccupationProfile zerosPrimePosition zerosPrimeGap k S
      = patternOccupationProfile p gnat k S
  primitiveFamilyOccupationTransport : ∀ (k : ℕ) (f : Fin k → ℕ),
    primitiveFamilyOccupationProfile zerosPrimeGap k f
      = primitiveFamilyOccupationProfile gnat k f
  multiplicityDetermination : ∀ (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F),
    (primeDeterminedZeroSource F).mult = canonicalZetaZeroSource.mult

/-- The complete nonterminal semantic grammar hierarchy is already derivable. -/
theorem primeZeroSemanticHierarchyCoverage_holds : PrimeZeroSemanticHierarchyCoverage := {
  patternFamilyTransport := zero_prime_patternFamilyAt_eq
  metaPatternTransport := zero_prime_metaPatternView_eq
  patternOccupationTransport := zero_prime_patternOccupationProfile_eq
  primitiveFamilyOccupationTransport := zero_prime_primitiveFamilyOccupationProfile_eq
  multiplicityDetermination := prime_history_determines_zero_multiplicity
}

end RhGap

#check RhGap.PatternFamily
#check RhGap.patternFamilyAt
#check RhGap.MetaPatternView
#check RhGap.zero_prime_patternFamilyAt_eq
#check RhGap.zero_prime_metaPatternView_eq
#check RhGap.zero_prime_patternOccupationProfile_eq
#check RhGap.prime_history_determines_zero_multiplicity
#check RhGap.PrimeZeroSemanticHierarchyCoverage
#check RhGap.primeZeroSemanticHierarchyCoverage_holds
