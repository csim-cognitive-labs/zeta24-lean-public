/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Prime.CanonicalEventPaths
import RHV5Fresh.Global.M9Port

/-! Reuse of the global reconstruction, without asserting a contact localization.
SOURCE_LEMMA=RHV4Lean.thm_M9_canonicalGrammar_components
ASSUMPTION_MAP=PROVED: this source has no arguments.
CONCLUSION_MAP=PROVED: its primality and primeAt equalities are applied directly.
EXTRA_SCIENTIFIC_PREMISE=0; C3_OR_NP1_CONTAMINATION=0.
The missing F16 contact/progression correspondence is not a field of these paths.
-/
namespace RHV5Fresh
open RHV3Lean

theorem thm_preOff_event_belongs_reconstructedPrimeHistory (e : PrimeGrammarEvent) :
    (fnReconstructGrammar rPsiZeroChannel).isPrime e.initial ∧
      (fnReconstructGrammar rPsiZeroChannel).isPrime e.terminal := by
  rw [thm_M9_canonicalGrammar_components.1]
  exact ⟨e.initial_prime, e.terminal_prime⟩

theorem thm_reconstructedPrimeHistory_eventSum (start r : ℕ) :
    primeEventSum (canonicalPrimePath start) r =
      ((fnReconstructGrammar rPsiZeroChannel).primeAt (start + r) : ℤ) -
        (fnReconstructGrammar rPsiZeroChannel).primeAt start := by
  rw [thm_M9_canonicalGrammar_components.2.1]
  exact thm_canonicalPrimePath_eventSum start r

theorem thm_reconstructedPrimeHistory_from_two (r : ℕ) :
    2 + primeEventSum (canonicalPrimePath 0) r =
      ((fnReconstructGrammar rPsiZeroChannel).primeAt r : ℤ) := by
  rw [thm_M9_canonicalGrammar_components.2.1]
  exact thm_canonicalPrimePath_from_two r

end RHV5Fresh
