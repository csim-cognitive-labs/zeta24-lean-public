/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CanonicalEntryEvent
import RHV2Fresh.Master.CanonicalStateProducer
import RHV2Fresh.Master.PrimeLocalization

/-!
# RHV2 Fresh — F13 canonical localization gate

This file no longer declares F13 "superseded".  It exposes exactly what is
actually produced and exactly what still has to be materialized before T1 can
be certified on the master's canonical terminal cell.

Produced upstream:
* the full zero-only harmonic Tower orbit;
* the unique entry address relative to any supplied positive geometric
  reference;
* all contacts/cell/inversion theorems for any concrete member-owned state;
* generic prime counting and the count-one <-> unique-prime equivalence.

Not produced here:
* a zero-only law selecting the master's terminal span m;
* therefore no concrete directCanonicalStateProducer;
* therefore no unconditional directCanonicalT1.

No prime, rank, count, C3, T1 or psi is allowed to select kappa or m.
No sorry, admit or new axiom.
-/

namespace RHV2Fresh

/-- Honest F13 entry half: the zero-only first incidence after a positive
reference. -/
noncomputable def canonicalEntryAddressRelativeTo
    (z : TUpperNonTrivialZetaZero) (A : ℝ) : ℤ :=
  fnFirstAddressAfter z A

theorem canonicalEntryAddressRelativeTo_existsUnique
    (z : TUpperNonTrivialZetaZero) {A : ℝ} (hA : 0 < A) :
    ∃! k : ℤ,
      A < rTowerIncidence z k ∧
        ∀ j : ℤ, A < rTowerIncidence z j → k ≤ j :=
  thm_existsUnique_firstAddressAfter z hA

/-- F13 must eventually replace this *type* by a concrete theorem-producing
definition.  It is deliberately only the required type, not an inhabitant. -/
abbrev TCanonicalTowerTranslation := TCanonicalStateProducer

/-- The exact T1 proposition that must be proved after a concrete translation
is available. -/
def PCanonicalPrimeCountEqOne
    (P : TCanonicalTowerTranslation) : Prop :=
  P.PT1

/-- Generic downstream equivalence only: once T1 is proved on the concrete
canonical state, the cell has exactly one prime in the mathematical sense. -/
theorem canonicalPrimeCountEqOne_iff_existsUnique
    (P : TCanonicalTowerTranslation) (z : TUpperNonTrivialZetaZero) :
    PCanonicalPrimeCountEqOne P →
      ∃! p : ℕ,
        Nat.Prime p ∧
          P.contactMinus z < (p : ℝ) ∧
          (p : ℝ) ≤ P.contactPlus z := by
  intro hT1
  exact (thm_canonicalTerminalPrimeCountOne_iff_existsUnique (P.state z)).mp (hT1 z)

end RHV2Fresh

#check RHV2Fresh.canonicalEntryAddressRelativeTo
#check RHV2Fresh.canonicalEntryAddressRelativeTo_existsUnique
#check RHV2Fresh.TCanonicalTowerTranslation
#check RHV2Fresh.PCanonicalPrimeCountEqOne
#check RHV2Fresh.canonicalPrimeCountEqOne_iff_existsUnique
