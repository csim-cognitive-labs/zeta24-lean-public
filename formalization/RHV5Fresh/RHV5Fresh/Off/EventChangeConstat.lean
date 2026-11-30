/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Event.ExpectedMinimum
import RHV5Fresh.Off.PassageTravel

/-!
# Constat OFF sur les états canoniques — classification de ce qui est compilé

Ce module ne pose **pas** le constat OFF recherché (« OFF ne réussit pas à changer
d'événement primal »). Il classe, sur le couple à même hauteur `z, w` (`w` postérieur,
`T(w) = T(z)`), ce que la bibliothèque sait de la cible

```
¬ PGrammaticalProgression (canonicalState z) (canonicalState w)
```

lorsque la projection Tour du second membre est sélectionnée par **son** occurrence
`p(n+1)` (`canonicalState w = countingState w (p(n+1))`).

Résultat (trichotomie exhaustive, `thm_sameHeight_canonical_trichotomy`) :

| sous-cas (lu sur `z` seul) | adresses canoniques | cible |
|---|---|---|
| singleton `C⁺(k*(z)) < p(n+1)` | `k*(z) < k*(w)` | **fausse** : `canonicalState w` progresse |
| pluriel, `k*(w) = k*(z)` | même barreau | **vraie** |
| pluriel, `k*(w) = k*(z)+1` | barreau suivant | ⟺ `C⁺(w,k*(z)+1) < q_min(z)` (fenêtre) |

`thm_sameHeight_canonical_noProgression_iff` donne la forme exacte de la cible sur les
états canoniques ; `thm_canonicalState_reads_own_index` établit que `canonicalState w` ne
dépend de `w` que par sa Tour et par `p(index w)` : la sélection du miroir par
`n+1 ↦ p(n+1) ↦ cellule` est l'identification « événement Z `n+1` ↦ événement primal `n+1`
sans projection », et c'est elle — non OFF — qui fait « progresser » le miroir dans le
sous-cas singleton. La lecture OFF recherchée n'est donc pas `canonicalState z*`.

Aucun `Prop` nouveau, aucune loi, aucune hypothèse terminale, aucun conditionnel.
-/

namespace RHV5Fresh

open RHV3Lean

/-! ## 1. Le sous-cas pluriel borne l'adresse canonique de `w` -/

/-- **Pluriel ⇒ barreau suivant au plus.** À même hauteur, si `p(n+1) ≤ C⁺(k*(z))`, alors
`k*(w) ≤ k*(z) + 1` (entrelacement `C⁺(z,k) < C⁺(w,k+1)`). -/
theorem thm_sameHeight_plural_canonicalAddress_le_succ {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1)
    (h : (memberMZOccurrence w : ℝ) ≤ (canonicalState z).contactPlus) :
    canonicalAddress w ≤ canonicalAddress z + 1 := by
  apply thm_canonicalAddress_le_of_occurrence_le
  have h1 : (canonicalState z).contactPlus < contactPlusAt w (canonicalAddress z + 1) :=
    (thm_sameHeight_interleave hc.1 hH (canonicalAddress z)).2
  linarith

/-- Pluriel ⇒ `k*(w) ∈ {k*(z), k*(z)+1}`. -/
theorem thm_sameHeight_plural_canonicalAddress_cases {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1)
    (h : (memberMZOccurrence w : ℝ) ≤ (canonicalState z).contactPlus) :
    canonicalAddress w = canonicalAddress z ∨ canonicalAddress w = canonicalAddress z + 1 := by
  have h1 := thm_sameHeight_canonicalAddress_le hc hH
  have h2 := thm_sameHeight_plural_canonicalAddress_le_succ hc hH h
  omega

/-! ## 2. Même barreau canonique ⇒ pas de progression ; barreau suivant ⇒ fenêtre -/

/-- Même adresse canonique, même hauteur ⇒ aucune progression canonique. -/
theorem thm_sameHeight_sameCanonicalAddress_noProgression {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1)
    (hk : canonicalAddress w = canonicalAddress z) :
    ¬ PGrammaticalProgression (canonicalState z) (canonicalState w) := by
  apply thm_sameHeight_sameRung_noProgression _ _ hc.1 hH
  change stateAddress (canonicalState z) = stateAddress (canonicalState w)
  rw [thm_canonicalState_address, thm_canonicalState_address, hk]

/-- Adresse canonique suivante : la progression canonique est exactement l'atteinte de
`q_min(z)` par `C⁺(w, k*(z)+1)`. -/
theorem thm_sameHeight_nextCanonicalAddress_progression_iff {z w : TUpperNonTrivialZetaZero}
    (hk : canonicalAddress w = canonicalAddress z + 1) :
    PGrammaticalProgression (canonicalState z) (canonicalState w) ↔
      (nextCountedAnchor (canonicalState z) : ℝ) ≤ contactPlusAt w (canonicalAddress z + 1) := by
  rw [thm_progression_iff_nextAnchor_le]
  rw [← hk]
  exact Iff.rfl

/-! ## 3. Trichotomie exhaustive de la cible sur les états canoniques -/

/-- **Trichotomie.** À même hauteur, exactement l'un des trois sous-cas, chacun avec ce que
la bibliothèque compile de la cible `¬ PGrammaticalProgression (canonicalState z)
(canonicalState w)`. -/
theorem thm_sameHeight_canonical_trichotomy {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    -- singleton : la cible est fausse
    ((canonicalState z).contactPlus < (memberMZOccurrence w : ℝ) ∧
        canonicalAddress z < canonicalAddress w ∧
        PGrammaticalProgression (canonicalState z) (canonicalState w)) ∨
      -- pluriel, même barreau canonique : la cible est vraie
      ((memberMZOccurrence w : ℝ) ≤ (canonicalState z).contactPlus ∧
        canonicalAddress w = canonicalAddress z ∧
        ¬ PGrammaticalProgression (canonicalState z) (canonicalState w)) ∨
      -- pluriel, barreau canonique suivant : la cible est une fenêtre arithmétique
      ((memberMZOccurrence w : ℝ) ≤ (canonicalState z).contactPlus ∧
        canonicalAddress w = canonicalAddress z + 1 ∧
        (PGrammaticalProgression (canonicalState z) (canonicalState w) ↔
          (nextCountedAnchor (canonicalState z) : ℝ) ≤
            contactPlusAt w (canonicalAddress z + 1))) := by
  rcases lt_or_ge (canonicalState z).contactPlus (memberMZOccurrence w : ℝ) with h | h
  · exact Or.inl ⟨h, thm_sameHeight_canonicalAddress_gt hc hH h,
      thm_canonical_progression_of_singleton hc h⟩
  · rcases thm_sameHeight_plural_canonicalAddress_cases hc hH h with hk | hk
    · exact Or.inr (Or.inl ⟨h, hk, thm_sameHeight_sameCanonicalAddress_noProgression hc hH hk⟩)
    · exact Or.inr (Or.inr ⟨h, hk, thm_sameHeight_nextCanonicalAddress_progression_iff hk⟩)

/-- **Forme exacte de la cible sur les états canoniques.** À même hauteur :
`¬ progression canonique` ⟺ pluriel ∧ (même barreau ∨ (barreau suivant ∧ `C⁺(w,k*(z)+1) <
q_min(z)`)). Tout le contenu de la cible est arithmétique (position de `p(n+1)` et de
`q_min(z)` relativement aux contacts) ; rien n'y est fourni par OFF. -/
theorem thm_sameHeight_canonical_noProgression_iff {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    ¬ PGrammaticalProgression (canonicalState z) (canonicalState w) ↔
      ((memberMZOccurrence w : ℝ) ≤ (canonicalState z).contactPlus ∧
        (canonicalAddress w = canonicalAddress z ∨
          (canonicalAddress w = canonicalAddress z + 1 ∧
            contactPlusAt w (canonicalAddress z + 1) <
              (nextCountedAnchor (canonicalState z) : ℝ)))) := by
  rcases thm_sameHeight_canonical_trichotomy hc hH with
    ⟨h, _, hp⟩ | ⟨h, hk, hnp⟩ | ⟨h, hk, hiff⟩
  · constructor
    · intro hn; exact absurd hp hn
    · rintro ⟨h', _⟩; linarith
  · constructor
    · intro _; exact ⟨h, Or.inl hk⟩
    · intro _; exact hnp
  · constructor
    · intro hn
      refine ⟨h, Or.inr ⟨hk, ?_⟩⟩
      by_contra hle
      exact hn (hiff.mpr (not_lt.mp hle))
    · rintro ⟨_, hk' | ⟨_, hlt⟩⟩
      · omega
      · intro hp
        have := hiff.mp hp
        linarith

/-! ## 4. Pourquoi `canonicalState z*` n'est pas la lecture OFF recherchée -/

/-- `canonicalState w` est sélectionné dans la Tour de `w` par `p(index w)` seul :
c'est l'identification `événement Z (n+1) ↦ p(n+1) ↦ cellule`, sans aucune donnée de
`z` ni de OFF. -/
theorem thm_canonicalState_reads_own_index (w : TUpperNonTrivialZetaZero) :
    canonicalState w = countingState w (fnPrimeAtRank (nZeroSourceIndex w.1)) ∧
      canonicalAddress w = countingAddress w (fnPrimeAtRank (nZeroSourceIndex w.1)) := by
  unfold canonicalState canonicalAddress
  rw [thm_memberOccurrence_eq_primeAtRank]
  exact ⟨rfl, rfl⟩

/-- **Singleton ⇒ la cible canonique est réfutée sans OFF.** Toute lecture OFF qui
imposerait `¬ progression canonique` sur un couple à même hauteur impose le sous-cas
pluriel `p(n+1) ≤ C⁺(k*(z))`, un fait arithmétique sur `z` seul. -/
theorem thm_sameHeight_canonical_noProgression_imp_plural {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1)
    (hn : ¬ PGrammaticalProgression (canonicalState z) (canonicalState w)) :
    (memberMZOccurrence w : ℝ) ≤ (canonicalState z).contactPlus :=
  ((thm_sameHeight_canonical_noProgression_iff hc hH).mp hn).1

/-- Dans le sous-cas singleton, la progression canonique du miroir est **produite par la
sélection** : `canonicalState w` est la réception de la transition arithmétique de
`canonicalState z` (`receptionState`), qui progresse par construction pour tout `w`. -/
theorem thm_sameHeight_singleton_progression_is_reception {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1)
    (h : (canonicalState z).contactPlus < (memberMZOccurrence w : ℝ)) :
    canonicalState w = receptionState (canonicalState z) w ∧
      PGrammaticalProgression (canonicalState z) (receptionState (canonicalState z) w) :=
  ⟨(thm_canonical_reception_eq_canonical hc h).symm, thm_reception_progression _ w⟩

/-- **Ce que la bibliothèque sait du constat OFF sur les états canoniques** : à même
hauteur, la cible se réduit exactement à l'égalité des adresses canoniques dès que
`p(n+1)` et `q_min(z)` ne tombent pas dans la fenêtre `(C⁺(z,k*), C⁺(w,k*+1)]` ; et
elle est fausse dans le sous-cas singleton. -/
theorem thm_sameHeight_canonical_offReading_scope {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    ((canonicalState z).contactPlus < (memberMZOccurrence w : ℝ) →
        PGrammaticalProgression (canonicalState z) (canonicalState w)) ∧
      (canonicalAddress w = canonicalAddress z →
        ¬ PGrammaticalProgression (canonicalState z) (canonicalState w)) ∧
      (canonicalAddress w = canonicalAddress z + 1 →
        (nextCountedAnchor (canonicalState z) : ℝ) ≤ contactPlusAt w (canonicalAddress z + 1) →
        PGrammaticalProgression (canonicalState z) (canonicalState w)) :=
  ⟨thm_canonical_progression_of_singleton hc,
    thm_sameHeight_sameCanonicalAddress_noProgression hc hH,
    fun hk hle => (thm_sameHeight_nextCanonicalAddress_progression_iff hk).mpr hle⟩

end RHV5Fresh
