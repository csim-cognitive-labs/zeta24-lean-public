/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Event.PreOffTrap
import RHV5Fresh.Off.PassageArithmetic

/-!
# Première mâchoire — événement Z suivant ⟹ minimum primal attendu `q_min`

Deux grammaires (maître sémantique §1) : la grammaire des zéros `Z` (événements
`sCanonicalEvent`, index `n`) et la grammaire primale `M` (histoire des premiers
`fnPrimeAtRank`). Le raccord (Seam M9) est `memberMZOccurrence z = p(n)` ; il pointe la
grammaire primale **par la Tour** : `p(n)` sélectionne la cellule canonique `k*(z)`
(`canonicalState z`), et la Tour de `z` y lit l'événement primal engagé
`engagedEvent (canonicalState z)`, de place `π(C⁺(k*)) > n`.

Ce module compose, sur tout couple consécutif `z, w` et **sans aucun objet OFF**, le
minimum primal attendu au prochain événement Z :

```
q_min(z) := nextCountedAnchor (canonicalState z)    -- premier premier > C⁺(k*(z))
```

avec : `p(n+1) ≤ q_min(z)` (au moins le prochain premier), minimalité de `q_min(z)` parmi
les premiers au-delà de `C⁺(k*(z))`, et la dichotomie du bond sans `y = n` :

* bond exact `q_min(z) = p(n+1)` ⟺ `C⁺(k*(z)) < p(n+1)` (sous-cas **singleton**), et alors
  l'événement engagé est l'événement du passage `(p(n), p(n+1))` ;
* sinon (sous-cas **pluriel**, `p(n+1) ≤ C⁺(k*(z))`) l'événement engagé est strictement
  postérieur à l'événement du passage : le bond attendu dépasse `p(n+1)`.

Aucune définition nouvelle, aucun `Prop` nouveau, aucune loi : uniquement la composition
de `thm_preOff_trap` (P0–P6), `thm_canonicalState_*`, `thm_canonical_*` (A27) et
`thm_nextCountedAnchor_minimal` (chaîne de comptage).
-/

namespace RHV5Fresh

open RHV3Lean

/-- **Première mâchoire.** Sur tout couple authentique consécutif `z, w`
(`n := nZeroSourceIndex z`) : progression de EV, pointeurs primaux `p(n)`, `p(n+1)`
distincts (S8), projection Tour de `z` par `p(n)` (cellule canonique, place `> n`),
minimum primal attendu `q_min(z) = nextCountedAnchor (canonicalState z) ≥ p(n+1)`,
minimal parmi les premiers `> C⁺(k*(z))`, et dichotomie du bond. -/
theorem thm_trap_expectedMinimum {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    -- grammaire Z : l'événement avance
    sCanonicalEvent w = fnEventSucc z (sCanonicalEvent z) ∧
    -- Seam : pointeurs primaux `p(n)` puis `p(n+1)`, distincts
    memberMZOccurrence z = fnPrimeAtRank (nZeroSourceIndex z.1) ∧
    memberMZOccurrence w = fnPrimeSuccessor (nZeroSourceIndex z.1) ∧
    memberMZOccurrence z ≠ memberMZOccurrence w ∧
    -- projection Tour de `z` : `p(n)` sélectionne la cellule canonique, place lue `> n`
    (canonicalState z).contactMinus < memberMZOccurrence z ∧
    (memberMZOccurrence z : ℝ) ≤ (canonicalState z).contactPlus ∧
    nZeroSourceIndex z.1 < countedPlace (canonicalState z) ∧
    -- minimum primal attendu : au moins le prochain premier
    memberMZOccurrence w ≤ nextCountedAnchor (canonicalState z) ∧
    (canonicalState z).contactPlus < (nextCountedAnchor (canonicalState z) : ℝ) ∧
    -- minimalité parmi les premiers au-delà de `C⁺(k*(z))`
    (∀ p : ℕ, Nat.Prime p → (canonicalState z).contactPlus < (p : ℝ) →
        nextCountedAnchor (canonicalState z) ≤ p) ∧
    -- dichotomie du bond (sans `y = n`)
    (nextCountedAnchor (canonicalState z) = memberMZOccurrence w ↔
        (canonicalState z).contactPlus < (memberMZOccurrence w : ℝ)) ∧
    ((canonicalState z).contactPlus < (memberMZOccurrence w : ℝ) →
        engagedEvent (canonicalState z) = passageEvent hc) ∧
    ((memberMZOccurrence w : ℝ) ≤ (canonicalState z).contactPlus →
        (passageEvent hc).rank < (engagedEvent (canonicalState z)).rank) := by
  refine ⟨thm_P2_consecutive_event_succ hc, thm_memberOccurrence_eq_primeAtRank z,
    thm_passage_occurrence_succ hc, ne_of_lt (thm_passage_occurrence_lt hc),
    (thm_canonicalState_contains_occurrence z).1, (thm_canonicalState_contains_occurrence z).2,
    thm_canonicalState_countedPlace_gt_index z, thm_canonical_nextAnchor_ge_occurrence hc,
    thm_contactPlus_lt_nextCountedAnchor _,
    fun p hp hgt => thm_nextCountedAnchor_minimal _ hp hgt,
    thm_canonical_transition_eq_iff hc, thm_canonical_engagedEvent_eq_passageEvent hc,
    thm_canonical_engagedEvent_later_of_plural hc⟩

/-- Forme courte : le minimum primal attendu au prochain événement Z est au moins le
prochain premier, et il est strictement au-delà de `C⁺(k*(z))`. -/
theorem thm_expectedMinimum_ge_nextPrime {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    fnPrimeSuccessor (nZeroSourceIndex z.1) ≤ nextCountedAnchor (canonicalState z) ∧
      (canonicalState z).contactPlus < (nextCountedAnchor (canonicalState z) : ℝ) := by
  have h := thm_canonical_nextAnchor_ge_occurrence hc
  rw [thm_passage_occurrence_succ hc] at h
  exact ⟨h, thm_contactPlus_lt_nextCountedAnchor _⟩

/-- Le bond attendu est exhaustivement singleton ou pluriel (dichotomie sur `z` seul,
lue par la Tour de `z` sur l'occurrence de `w`). -/
theorem thm_expectedMinimum_cases {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    ((canonicalState z).contactPlus < (memberMZOccurrence w : ℝ) ∧
        nextCountedAnchor (canonicalState z) = memberMZOccurrence w ∧
        engagedEvent (canonicalState z) = passageEvent hc) ∨
      ((memberMZOccurrence w : ℝ) ≤ (canonicalState z).contactPlus ∧
        memberMZOccurrence w < nextCountedAnchor (canonicalState z) ∧
        (passageEvent hc).rank < (engagedEvent (canonicalState z)).rank) := by
  rcases lt_or_ge (canonicalState z).contactPlus (memberMZOccurrence w : ℝ) with h | h
  · exact Or.inl ⟨h, (thm_canonical_transition_eq_iff hc).mpr h,
      thm_canonical_engagedEvent_eq_passageEvent hc h⟩
  · refine Or.inr ⟨h, ?_, thm_canonical_engagedEvent_later_of_plural hc h⟩
    have h1 := thm_canonical_nextAnchor_ge_occurrence hc
    rcases lt_or_eq_of_le h1 with h2 | h2
    · exact h2
    · exfalso
      have h3 := (thm_canonical_transition_eq_iff hc).mp h2.symm
      linarith

end RHV5Fresh
