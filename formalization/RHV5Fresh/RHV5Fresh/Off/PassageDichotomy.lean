/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.PassageArithmetic
import RHV5Fresh.Off.OffSameHeightPassage
import RHV5Fresh.Bridge.InterMemberProgression

/-!
# A28 — Route terminale simplifiée : dichotomie locale A24 contre progression canonique

Ordre A28 (2026-09-18) : ne plus demander aux cellules ni singleton, ni
`syncState = receptionState`, ni `cellule = événement`, ni barreau canonique commun.
Les cellules servent uniquement d'**instrument de lecture locale** (dichotomie A24 :
aucun premier / un premier entre les deux contacts supérieurs au même barreau) ; la
progression vient de l'autre côté, du **passage canonique** (`M^Z = M`).

## 1. Mécanismes de progression compilés (classement)

| mécanisme | objet | théorème | portée |
|---|---|---|---|
| membres | `PZeroMembersConsecutive` | `thm_zeroSourceIndex_succ_of_consecutive` | intr. |
| succession des index | `nZeroSourceIndex` | `thm_passage_index_succ` | intrinsèque |
| succession `M^Z` | `memberMZOccurrence` | `thm_passage_occurrence_succ` | intrinsèque |
| `M^Z = M` | `memberCanonicalAnchor` | `thm_M9_memberOccurrence_eq_canonicalAnchor` | intrinsèque |
| ordre strict | `memberMZOccurrence` | `thm_passage_occurrence_lt`, `thm_pc3Increasing` | intr. |
| événement du passage | `passageEvent` | `thm_passageEvent_leftPrime/rightPrime/next` | intr. |
| histoire première | `memberGrammarRightEvent` | `thm_nextEvent_strict_advance` | intrinsèque |
| Tour | `countedPlace` | `thm_reception_progression`, `thm_chain_progression` | sél.|

Les sept premiers portent sur les objets `n = nZeroSourceIndex z`, `p(n) = occ z`,
`p(n+1) = occ w` ; ils suffisent pour la **progression canonique** du passage
(`thm_canonical_progression`). Le huitième est un énoncé de Tour sur une sélection.

## 2. Table de vérification (ordre A28 §5), pour chaque branche A24 au barreau `k`

| | gauche A24 | droit A24 | gauche canonique | droit canonique |
|---|---|---|---|---|
| cas A | `engagedEvent (z,k)` | `engagedEvent (w,k)`, **égal** | `passageEvent hc` | `⟨n+1⟩` |
| cas B | `engagedEvent (z,k)` | `engagedEvent (w,k)`, rang **<** | `⟨n⟩` | `⟨n+1⟩` |

(`engagedEvent (x,k)` a le rang `place(x,k) − 1` ; `passageEvent hc = ⟨n⟩` ;
`⟨n+1⟩ = memberGrammarRightEvent w`.)

Les types coïncident (`TPrimeGapEvent`) mais les objets **ne sont pas les mêmes** :
les objets A24 sont indexés par le barreau `k`, les objets canoniques par l'index `n`.
Le seul transport compilé entre les deux est la dichotomie de lecture A27
(`thm_index_lt_countedPlace_iff` : `n < place(S) ↔ p(n) ≤ C⁺(S)`) et le comptage
`thm_rank_lt_countedPlace_of_le` — des **inégalités**, jamais une égalité
`place = n + 1` (ancienne transcription `y = n`, interdite). Aucune prémisse n'est
créée pour le transport.

## 3. Ce qui compile

Le pont minimal exigé par les deux branches est : au barreau `k`,
`z` engage au plus l'événement du passage (`place(z,k) ≤ n + 1`) et `w` a atteint
son occurrence (`n + 1 < place(w,k)`, i.e. `p(n+1) ≤ C⁺(w,k)`).

* `thm_caseA_vs_canonical`, `thm_caseB_vs_canonical` : OFF + cas + pont → `False`
  (composition directe des inégalités de rang, sans égalité de cellules).
* `thm_off_localRead_vs_canonical` : par exhaustivité, OFF + pont → `False`.
* `thm_sameHeight_bridge_refuted` : le pont est **faux à tout barreau** à même
  hauteur, par la seule géométrie OFF (`C⁺_k(w) < C⁺_k(z)`), sans passer par A24.
  Les deux énoncés précédents sont donc exactement la réfutation du pont, pas de OFF.
* `thm_sameHeight_twoRung_read_lt` : pour deux barreaux quelconques `j` (lecture de
  `z`) et `k` (lecture de `w`), le pont implique `j < k` : toute lecture locale du
  passage est **progressive**, dans la direction canonique.
* `thm_sameHeight_localRead_exists` : une telle lecture existe
  (`j = k_c(z) − 1`, `k = k_c(w)`), donc la lecture locale et la progression canonique
  sont **compatibles** sur tout passage OFF de même hauteur.

Résidu exact (rien n'est posé) : la route A28 « OFF → passage → progression
canonique → dichotomie A24 → contradiction » se ferme dans les deux branches
**sous le pont**, et le pont est réfuté à tout barreau par la géométrie OFF elle-même ;
lu sur deux barreaux, il est satisfait et progressif. Aucun contrat des maîtres ne
fixe le barreau où un membre lit sa propre occurrence (A5, A20).
-/

namespace RHV5Fresh

open RHV3Lean

/-! ## 1. Progression canonique du passage (côté histoire première) -/

/-- **Progression canonique** d'un passage consécutif, entièrement intrinsèque :
index `+1`, occurrence strictement croissante, événement droit strictement postérieur.
Aucune cellule n'intervient. -/
theorem thm_canonical_progression {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    nZeroSourceIndex w.1 = nZeroSourceIndex z.1 + 1 ∧
      memberMZOccurrence z < memberMZOccurrence w ∧
      (memberGrammarRightEvent z).rank < (memberGrammarRightEvent w).rank ∧
      (passageEvent hc).leftPrime = memberMZOccurrence z ∧
      (passageEvent hc).rightPrime = memberMZOccurrence w :=
  ⟨thm_passage_index_succ hc, thm_passage_occurrence_lt hc,
    thm_nextEvent_strict_advance z w hc, thm_passageEvent_leftPrime hc,
    thm_passageEvent_rightPrime hc⟩

/-! ## 2. Transport lecture locale ↔ objets canoniques (inégalités seulement) -/

/-- `z` engage au plus l'événement du passage au barreau `k` ssi `C⁺(z,k) < p(n+1)`. -/
theorem thm_readAtMostPassage_iff {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (k : ℤ) :
    countedPlace (towerStateAt z k) ≤ nZeroSourceIndex z.1 + 1 ↔
      contactPlusAt z k < (memberMZOccurrence w : ℝ) := by
  rw [thm_countedPlace_eq_edgeRank, thm_memberOccurrence_eq_primeAtRank w,
    thm_passage_index_succ hc]
  exact thm_edgeRank_le_iff_lt_primeAtRank (towerStateAt z k).contactPlus_pos.le _

/-- `w` a atteint sa propre occurrence au barreau `k` ssi `n + 1 < place(w,k)`. -/
theorem thm_reachedOccurrence_iff {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (k : ℤ) :
    nZeroSourceIndex z.1 + 1 < countedPlace (towerStateAt w k) ↔
      (memberMZOccurrence w : ℝ) ≤ contactPlusAt w k := by
  rw [← thm_passage_index_succ hc]
  exact thm_index_lt_countedPlace_iff (towerStateAt w k)

/-! ## 3. Les deux branches A24 contre la progression canonique, sous le pont -/

/-- **Cas A** (aucun premier entre `C⁺(w,k)` et `C⁺(z,k)`). La lecture locale
conserve la place ; si `z` engage au plus l'événement du passage et `w` a atteint
l'occurrence suivante, les rangs se contredisent. -/
theorem thm_caseA_vs_canonical {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ)
    (hno : ∀ p : ℕ, Nat.Prime p → contactPlusAt w k < p → contactPlusAt z k < p)
    (hz : countedPlace (towerStateAt z k) ≤ nZeroSourceIndex z.1 + 1)
    (hw : nZeroSourceIndex z.1 + 1 < countedPlace (towerStateAt w k)) : False := by
  have heq := (thm_sameHeight_sameRung_countedPlace_eq_iff_noPrimeInWindow hc.1 hH k).mpr hno
  omega

/-- **Cas B** (un premier `p` avec `C⁺(w,k) < p ≤ C⁺(z,k)`). A24 donne l'ordre
`place(w,k) < place(z,k)`, opposé à la direction canonique ; composition directe. -/
theorem thm_caseB_vs_canonical {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ)
    {p : ℕ} (hp : Nat.Prime p) (hpw : contactPlusAt w k < p) (hpz : (p : ℝ) ≤ contactPlusAt z k)
    (hz : countedPlace (towerStateAt z k) ≤ nZeroSourceIndex z.1 + 1)
    (hw : nZeroSourceIndex z.1 + 1 < countedPlace (towerStateAt w k)) : False := by
  have hlt := (thm_offCase2_earlierEvent_noProgression hc.1 hH k hp hpw hpz).1
  omega

/-- **Exhaustivité A24** : OFF (même hauteur) + pont au barreau `k` → `False`. -/
theorem thm_off_localRead_vs_canonical {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ)
    (hz : countedPlace (towerStateAt z k) ≤ nZeroSourceIndex z.1 + 1)
    (hw : nZeroSourceIndex z.1 + 1 < countedPlace (towerStateAt w k)) : False := by
  rcases thm_off_sameRung_cases (z := z) (w := w) k with hno | ⟨p, hp, hpw, hpz⟩
  · exact thm_caseA_vs_canonical hc hH k hno hz hw
  · exact thm_caseB_vs_canonical hc hH k hp hpw hpz hz hw

/-! ## 4. Le pont est réfuté par la géométrie OFF seule -/

/-- Le pont est faux à tout barreau, sans A24 : `p(n+1) ≤ C⁺(w,k) < C⁺(z,k)` force
`place(z,k) ≥ n + 2`. Les théorèmes du §3 sont donc la réfutation du pont, non de OFF. -/
theorem thm_sameHeight_bridge_refuted {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) :
    ¬ (countedPlace (towerStateAt z k) ≤ nZeroSourceIndex z.1 + 1 ∧
        nZeroSourceIndex z.1 + 1 < countedPlace (towerStateAt w k)) := by
  rintro ⟨hz, hw⟩
  have h1 := (thm_readAtMostPassage_iff hc k).mp hz
  have h2 := (thm_reachedOccurrence_iff hc k).mp hw
  have h3 := thm_sameHeight_contactPlus_lt hc.1 hH k
  linarith

/-! ## 5. Lecture sur deux barreaux : toujours progressive, toujours possible -/

/-- Sur deux barreaux quelconques (`j` pour `z`, `k` pour `w`), le pont force `j < k` :
la lecture locale du passage est dans la direction canonique. -/
theorem thm_sameHeight_twoRung_read_lt {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (j k : ℤ)
    (hz : countedPlace (towerStateAt z j) ≤ nZeroSourceIndex z.1 + 1)
    (hw : nZeroSourceIndex z.1 + 1 < countedPlace (towerStateAt w k)) : j < k := by
  by_contra hnot
  have hkj : k ≤ j := not_lt.mp hnot
  have h1 := (thm_readAtMostPassage_iff hc j).mp hz
  have h2 := (thm_reachedOccurrence_iff hc k).mp hw
  have h3 := thm_sameHeight_contactPlus_lt hc.1 hH k
  have h4 := thm_contactPlusAt_mono z hkj
  linarith

/-- Le barreau sous l'image canonique de `z` engage au plus l'événement du passage. -/
theorem thm_belowCanonical_readAtMostPassage {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    countedPlace (towerStateAt z (canonicalAddress z - 1)) ≤ nZeroSourceIndex z.1 + 1 := by
  rw [thm_readAtMostPassage_iff hc]
  have hminus : contactPlusAt z (canonicalAddress z - 1) =
      contactMinusAt z (canonicalAddress z) := by
    unfold contactPlusAt contactMinusAt
    congr 1
    ring
  rw [hminus]
  have h1 : contactMinusAt z (canonicalAddress z) < (memberMZOccurrence z : ℝ) :=
    (thm_canonicalState_contains_occurrence z).1
  have h2 : (memberMZOccurrence z : ℝ) < (memberMZOccurrence w : ℝ) := by
    exact_mod_cast thm_passage_occurrence_lt hc
  linarith

/-- L'image canonique de `w` a atteint son occurrence. -/
theorem thm_canonical_reachedOccurrence {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    nZeroSourceIndex z.1 + 1 < countedPlace (towerStateAt w (canonicalAddress w)) := by
  rw [thm_reachedOccurrence_iff hc]
  exact (thm_canonicalState_contains_occurrence w).2

/-- **Compatibilité** : sur tout passage OFF de même hauteur, il existe deux barreaux
`j < k` où `z` engage au plus l'événement du passage et `w` a atteint son occurrence.
La lecture locale réalise la progression canonique ; elle ne la contredit pas. -/
theorem thm_sameHeight_localRead_exists {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    ∃ j k : ℤ, j < k ∧
      countedPlace (towerStateAt z j) ≤ nZeroSourceIndex z.1 + 1 ∧
      nZeroSourceIndex z.1 + 1 < countedPlace (towerStateAt w k) := by
  refine ⟨canonicalAddress z - 1, canonicalAddress w, ?_,
    thm_belowCanonical_readAtMostPassage hc, thm_canonical_reachedOccurrence hc⟩
  exact thm_sameHeight_twoRung_read_lt hc hH _ _
    (thm_belowCanonical_readAtMostPassage hc) (thm_canonical_reachedOccurrence hc)

/-! ## 6. Résidu exact de la route A28 sur un passage OFF réel -/

/-- Sur le passage OFF de même hauteur fourni par la symétrie zêta, la progression
canonique est acquise, la dichotomie A24 est acquise à tout barreau, et la route se
ferme **ssi** un barreau porte le pont ; ce barreau n'existe pas. -/
theorem thm_a28_residue (z : TUpperNonTrivialZetaZero) (hOff : PIsOffCriticalLine z.1) :
    ∃ (a b : TUpperNonTrivialZetaZero) (_ : PZeroMembersConsecutive a.1 b.1),
      rZeroHeight b.1 = rZeroHeight a.1 ∧
      memberMZOccurrence a < memberMZOccurrence b ∧
      (∀ k : ℤ,
        countedPlace (towerStateAt a k) ≤ nZeroSourceIndex a.1 + 1 →
        nZeroSourceIndex a.1 + 1 < countedPlace (towerStateAt b k) → False) ∧
      ¬ ∃ k : ℤ, countedPlace (towerStateAt a k) ≤ nZeroSourceIndex a.1 + 1 ∧
        nZeroSourceIndex a.1 + 1 < countedPlace (towerStateAt b k) := by
  obtain ⟨P, hPositive, hHeight, _⟩ :=
    thm_rhv4_off_exists_positive_sameHeight_distinctRadial_passage ⟨z, hOff⟩
  have hLater : 0 < rZeroHeight P.zLaterMember := by rw [hHeight]; exact hPositive
  refine ⟨⟨P.zEarlierMember, hPositive⟩, ⟨P.zLaterMember, hLater⟩, P.hConsecutive, hHeight,
    thm_passage_occurrence_lt P.hConsecutive,
    fun k => thm_off_localRead_vs_canonical P.hConsecutive hHeight k, ?_⟩
  rintro ⟨k, hk⟩
  exact thm_sameHeight_bridge_refuted P.hConsecutive hHeight k hk

end RHV5Fresh
