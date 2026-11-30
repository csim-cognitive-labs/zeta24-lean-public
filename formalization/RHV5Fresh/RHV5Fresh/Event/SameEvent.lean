/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.CountingChain
import RHV5Fresh.Prime.HeightEventPrimeGap
import RHV5Fresh.Global.M9Port
import RHV5Fresh.Zeta.TrueOffMirror
import RHV5Fresh.Terminal.ConditionalRH
import RHV5Fresh.Terminal.Universalization

/-!
# Correspondance S2–S7 du maître sémantique ⇒ théorèmes Lean

Aucun `canonicalEvent` n'est choisi ici. Chaque étape du maître sémantique est mise en
face du théorème compilé qui la transcrit, sur les lectures existantes :

| étape | lecture | théorème |
|---|---|---|
| S2 progression au changement de membre | membre `nZeroSourceIndex` | `thm_S2_member_progression` |
| S3 la Tour/chaîne/contacts transportent la même progression | Tour `countingAnchor`, `chainState` | `thm_S3_tower_transports_progression`, `thm_S3_tower_anchor_in_cell` |
| S3 la lecture hauteur ne s'incrémente pas à même `T` | hauteur `heightEventOf` | `thm_S3_height_no_increment` |
| S4 raccord M^Z=M : la progression se lit `p_n → p_(n+1)` | M^Z `memberMZOccurrence` | `thm_S4_MZ_read`, `thm_S4_MZ_progression`, `thm_S4_prime_distinct` |
| S6 vrai miroir OFF : membre distinct de même `T` | `trueOffMirror` | `thm_S6_offMirror_distinct_event` |
| S7 même `T` ⇒ même événement (lecture hauteur du même EV) | membre ∘ hauteur | `thm_S7_scope` / `thm_S3_heightWeld_implies_riemannHypothesis` (portée) |

Les deux théorèmes de portée mesurent exactement l'étape dont le corpus ne contient pas
la transcription : la conservation du même événement de la lecture membre à la lecture
hauteur. Ils ne contiennent aucune prémisse ; ce sont des équivalences compilées.
-/

namespace RHV5Fresh

open RHV3Lean

/-! ## S2 — progression grammaticale au changement de membre (lecture membre) -/

theorem thm_S2_member_progression {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    nZeroSourceIndex w.1 = nZeroSourceIndex z.1 + 1 :=
  thm_zeroSourceIndex_succ_of_consecutive z.2 hc

theorem thm_S2_member_injective {z w : TUpperNonTrivialZetaZero}
    (h : nZeroSourceIndex w.1 = nZeroSourceIndex z.1) : w = z :=
  thm_zeroSourceIndex_injective h

/-! ## S3 — la Tour de l'état authentique transporte la même progression -/

/-- L'ancre de chaîne du membre suivant est produite par l'état de chaîne du précédent :
la Tour lit l'événement par transport, elle n'en crée pas un second. -/
theorem thm_S3_tower_transports_progression {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    countingAnchor w = nextCountedAnchor (chainState z) ∧
      Nat.count Nat.Prime (countingAnchor z) < Nat.count Nat.Prime (countingAnchor w) :=
  ⟨thm_countingAnchor_of_consecutive hc, thm_chain_rank_strictMono hc⟩

theorem thm_S3_tower_anchor_in_cell (z : TUpperNonTrivialZetaZero) :
    (chainState z).contactMinus < (countingAnchor z : ℝ) ∧
      (countingAnchor z : ℝ) ≤ (chainState z).contactPlus :=
  thm_chain_anchor_in_cell z

theorem thm_S3_tower_dominates_member (z : TUpperNonTrivialZetaZero) :
    nZeroSourceIndex z.1 ≤ Nat.count Nat.Prime (countingAnchor z) :=
  thm_chain_rank_ge_index z

/-! ## S3 — la lecture hauteur ne s'incrémente pas à même `T` -/

theorem thm_S3_height_no_increment {z w : TUpperNonTrivialZetaZero}
    (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    heightEventOf w = heightEventOf z ∧
      nZeroHeightEventIndex (tZeroHeightEvent w) = nZeroHeightEventIndex (tZeroHeightEvent z) :=
  ⟨thm_rhv4_sameHeight_sameHeightEvent hH, thm_heightEventIndex_eq_of_sameHeight hH⟩

/-! ## S4 — raccord M^Z=M -/

theorem thm_S4_MZ_read (z : TUpperNonTrivialZetaZero) :
    memberMZOccurrence z = fnPrimeAtRank (nZeroSourceIndex z.1) := by
  rw [thm_M9_memberOccurrence_eq_canonicalAnchor,
    thm_M9_canonicalAnchor_eq_primeAtZeroSourceIndex]

theorem thm_S4_MZ_progression {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    memberMZOccurrence w = fnPrimeAtRank (nZeroSourceIndex z.1 + 1) := by
  rw [thm_S4_MZ_read, thm_S2_member_progression hc]

theorem thm_S4_prime_distinct (n : ℕ) : fnPrimeAtRank (n + 1) ≠ fnPrimeAtRank n :=
  fun h => Nat.succ_ne_self n (thm_primeAtRank_injective h)

/-! ## S6 — vrai miroir OFF -/

theorem thm_S6_offMirror_distinct_event (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1) :
    ∃ m : TUpperNonTrivialZetaZero,
      m ≠ z ∧ rZeroHeight m.1 = rZeroHeight z.1 ∧
      nZeroSourceIndex m.1 ≠ nZeroSourceIndex z.1 ∧
      memberMZOccurrence m ≠ memberMZOccurrence z := by
  obtain ⟨m, hne, hH, _⟩ := trueOffMirror z hOff
  exact ⟨m, hne, hH, fun h => hne (thm_S2_member_injective h),
    fun h => hne (thm_M9_memberOccurrence_injective h)⟩

/-! ## Identité analytique du membre -/

theorem thm_upperZero_ext {z w : TUpperNonTrivialZetaZero}
    (hH : rZeroHeight w.1 = rZeroHeight z.1)
    (hB : rZeroRadialPosition w.1 = rZeroRadialPosition z.1) : w = z := by
  apply Subtype.ext
  apply Subtype.ext
  apply Complex.ext
  · exact hB
  · exact hH

/-! ## S7 — portée exacte de l'étape non transcrite -/

/-- **S7 (portée)** : « même `T` ⇒ même événement » lu sur la lecture membre est
exactement équivalent à RH. Direction → = S7 ∧ S6 → False → RH (phases F–G). -/
theorem thm_S7_scope :
    (∀ z w : TUpperNonTrivialZetaZero,
      rZeroHeight w.1 = rZeroHeight z.1 → nZeroSourceIndex w.1 = nZeroSourceIndex z.1) ↔
    RiemannHypothesis := by
  constructor
  · intro hS7
    have hAllCentral : ∀ z : TUpperNonTrivialZetaZero,
        rZeroRadialPosition z.1 = (1 : ℝ) / 2 := by
      intro z
      by_contra hOff
      obtain ⟨m, _, hH, hEV, _⟩ := thm_S6_offMirror_distinct_event z hOff
      exact hEV (hS7 z m hH)
    exact riemannHypothesis_of_rhv4_allUpperCentral hAllCentral
  · intro hRH z w hH
    have hz := thm_upperCentral_of_riemannHypothesis hRH z
    have hw := thm_upperCentral_of_riemannHypothesis hRH w
    rw [thm_upperZero_ext hH (hw.trans hz.symm)]

/-- **S3 hauteur (portée)** : si la lecture hauteur est une lecture du même événement que
la lecture membre (soudure index membre = index de hauteur pour tout membre), alors RH.
C'est la seule direction utile ; la réciproque est un diagnostic déjà connu
(`Bridge/FibreOccurrence.lean`, `Terminal/ConditionalRH.lean`). -/
theorem thm_S3_heightWeld_implies_riemannHypothesis
    (hW : ∀ z : TUpperNonTrivialZetaZero,
      nZeroSourceIndex z.1 = nZeroHeightEventIndex (tZeroHeightEvent z)) :
    RiemannHypothesis := by
  apply thm_S7_scope.mp
  intro z w hH
  rw [hW w, hW z, (thm_S3_height_no_increment hH).2]

end RHV5Fresh
