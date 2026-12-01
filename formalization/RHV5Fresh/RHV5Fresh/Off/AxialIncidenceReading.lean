/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.EventChangeContradiction

/-!
# Lecture « cellule axiale » du miroir OFF — vérification compilée

Proposition analysée : « revenir à l'objet déjà défini qui représente l'incidence /
cellule terminale sur l'axe algébrique et comparer exclusivement les deux Tours à cette
incidence ; ne pas rechercher le prochain premier ailleurs dans la Tour ».

Ce que le code définit réellement :

* la Tour est la famille **entière** des incidences `incidence k = exp((φ + kπ)/T)`,
  `k ∈ ℤ` (`trueTowerOf`) ; **chaque** incidence est un point de l'axe algébrique `ℝ⁺`
  (maître sémantique, « support algébrique ») ; `terminalCell S` est définie pour **tout**
  état `S = towerStateAt z k` (`TTrueHarmonicTowerState.terminalCell`, projection des deux
  contacts). Il n'existe aucun objet compilé qui sélectionne, sans entrée première, **une**
  cellule « qui touche l'axe » : le seul barreau distingué sans premier est `k = 0`
  (`betaTContactState`/`baseContacts`), interdit comme cellule du membre (CLAUDE.md §2).

* La seule lecture intrinsèque « à l'incidence de `a` » qui ne recherche pas `p(n+1)` :
  la cellule de la Tour de `b` **contenant le point axial** `x = C⁺(a, k*(a))`, i.e.
  `countingState b x` — objet déjà défini (`countingAddress`, aucune entrée première).

Ce module compile cette lecture. Résultat (`thm_sameHeight_axialIncidence_address`) :
la cellule de `b` à l'incidence `C⁺(a,k)` est **toujours le barreau `k+1`**
(entrelacement `C⁺(b,k) < C⁺(a,k) < C⁺(b,k+1)`), avec
`place(a,k) ≤ place(b,k+1) ≤ place(a,k+1)`. À `k = k*(a)` : `n < place(b, k*(a)+1)`, donc
cette cellule a **au moins atteint `p(n)`** — jamais « vide de tout événement » — et
la grammaire n'impose rien de plus à ce barreau : les deux cas « `p(n+1)` atteint »
(`k*(b) ≤ k*(a)+1`) et « `p(n+1)` non atteint » (`k*(a)+1 < k*(b)`) sont tous deux
cohérents (`thm_off_axialIncidence_dichotomy`). Il n'y a pas de contradiction, car rien ne
force EV(`b`) à être lu à l'incidence de `a` : c'est exactement l'objet manquant S7
(lecture unique de EV sur la Tour), et non une erreur d'implémentation de `canonicalState`.

Aucune définition, aucun `Prop`, aucune loi, aucun terminal.
-/

namespace RHV5Fresh

open RHV3Lean

/-! ## 1. La cellule de `b` à l'incidence axiale `C⁺(a,k)` est le barreau `k+1` -/

/-- À même hauteur, la cellule de la Tour de `b` qui contient le point axial `C⁺(a,k)` est
le barreau `k+1` (entrelacement `thm_sameHeight_interleave`). -/
theorem thm_sameHeight_axialIncidence_address {a b : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes a.1 b.1) (hH : rZeroHeight b.1 = rZeroHeight a.1) (k : ℤ) :
    countingAddress b (contactPlusAt a k) = k + 1 := by
  have hx := thm_contactPlusAt_positive a k
  obtain ⟨hlo, hhi⟩ := thm_countingCell_contains b (contactPlusAt a k) hx
  obtain ⟨h1, h2⟩ := thm_sameHeight_interleave hprec hH k
  set m := countingAddress b (contactPlusAt a k) with hm
  rcases lt_trichotomy m (k + 1) with hlt | heq | hgt
  · exfalso
    have : contactPlusAt b m ≤ contactPlusAt b k := thm_contactPlusAt_mono b (by omega)
    linarith
  · exact heq
  · exfalso
    have : contactPlusAt b (k + 1) ≤ contactPlusAt b (m - 1) := thm_contactPlusAt_mono b (by omega)
    rw [thm_contactPlusAt_pred] at this
    linarith

/-- Comptage à la cellule axiale : encadré par les deux barreaux de `a`. -/
theorem thm_sameHeight_axialIncidence_place {a b : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes a.1 b.1) (hH : rZeroHeight b.1 = rZeroHeight a.1) (k : ℤ) :
    countedPlace (towerStateAt a k) ≤ countedPlace (towerStateAt b (k + 1)) ∧
      countedPlace (towerStateAt b (k + 1)) ≤ countedPlace (towerStateAt a (k + 1)) := by
  refine ⟨?_, thm_sameHeight_sameRung_countedPlace_le hprec hH (k + 1)⟩
  rw [thm_countedPlace_eq_edgeRank, thm_countedPlace_eq_edgeRank]
  unfold nEdgePrimeRank
  apply Nat.count_monotone
  apply Nat.succ_le_succ
  apply Nat.floor_le_floor
  exact (thm_sameHeight_interleave hprec hH k).2.le

/-! ## 2. Lecture à l'incidence canonique de `a` -/

/-- **La cellule axiale de `b` (à l'incidence `C⁺(a,k*(a))`) n'est jamais vide
d'événement** : elle a au moins atteint `p(n)` (`n < place`), et elle est le barreau
`k*(a)+1`. -/
theorem thm_off_axialIncidence_reads_at_least_previous {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1) (hH : rZeroHeight b.1 = rZeroHeight a.1) :
    countingAddress b (canonicalState a).contactPlus = canonicalAddress a + 1 ∧
      nZeroSourceIndex a.1 < countedPlace (towerStateAt b (canonicalAddress a + 1)) := by
  refine ⟨thm_sameHeight_axialIncidence_address hab.1 hH _, ?_⟩
  have h1 := thm_canonicalState_countedPlace_gt_index a
  have h2 := (thm_sameHeight_axialIncidence_place hab.1 hH (canonicalAddress a)).1
  change nZeroSourceIndex a.1 < countedPlace (towerStateAt a (canonicalAddress a)) at h1
  omega

/-- **Dichotomie à la cellule axiale**, sans contradiction : soit `b` y lit déjà
`p(n+1)` (`k*(b) ≤ k*(a)+1`, et `n+1 < place(b,k*(a)+1) ≤ place(a,k*(a)+1)`), soit `b`
n'y lit pas encore `p(n+1)` (`k*(a)+1 < k*(b)`, `place(b,k*(a)+1) ≤ n+1`). Aucune des deux
branches n'est `False` ; les deux sont compatibles avec `n < place(b,k*(a)+1)`. -/
theorem thm_off_axialIncidence_dichotomy {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1) (hH : rZeroHeight b.1 = rZeroHeight a.1) :
    ((memberMZOccurrence b : ℝ) ≤ contactPlusAt b (canonicalAddress a + 1) ∧
        canonicalAddress b ≤ canonicalAddress a + 1 ∧
        nZeroSourceIndex a.1 + 1 < countedPlace (towerStateAt b (canonicalAddress a + 1)) ∧
        countedPlace (towerStateAt b (canonicalAddress a + 1)) ≤
          countedPlace (towerStateAt a (canonicalAddress a + 1))) ∨
      (contactPlusAt b (canonicalAddress a + 1) < (memberMZOccurrence b : ℝ) ∧
        canonicalAddress a + 1 < canonicalAddress b ∧
        countedPlace (towerStateAt b (canonicalAddress a + 1)) ≤ nZeroSourceIndex a.1 + 1) := by
  rcases le_or_gt (memberMZOccurrence b : ℝ) (contactPlusAt b (canonicalAddress a + 1))
    with hle | hlt
  · exact Or.inl ⟨hle, thm_canonicalAddress_le_of_occurrence_le b _ hle,
      (thm_reachedOccurrence_iff hab _).mpr hle,
      (thm_sameHeight_axialIncidence_place hab.1 hH _).2⟩
  · refine Or.inr ⟨hlt, thm_lt_canonicalAddress_of_contactPlus_lt b _ hlt, ?_⟩
    have := thm_countedPlace_le_index_of_lt_occurrence (towerStateAt b (canonicalAddress a + 1)) hlt
    rw [thm_passage_index_succ hab] at this
    exact this

/-- **Portée exacte de la lecture axiale.** Sur tout passage OFF extrait : la cellule
axiale de `b` est `k*(a)+1`, elle a atteint au moins `p(n)`, et le seul énoncé qui
fermerait le conflit à cette incidence — « `b` y lit `p(n+1)` » — est exactement
`k*(b) ≤ k*(a)+1`, une identification de la lecture de EV(`b`) sur la Tour (S7), que ni
OFF ni la grammaire ne fournissent. -/
theorem thm_off_axialIncidence_scope (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1) :
    ∃ a b : TUpperNonTrivialZetaZero,
      PZeroMembersConsecutive a.1 b.1 ∧
      rZeroHeight b.1 = rZeroHeight a.1 ∧
      countingAddress b (canonicalState a).contactPlus = canonicalAddress a + 1 ∧
      nZeroSourceIndex a.1 < countedPlace (towerStateAt b (canonicalAddress a + 1)) ∧
      ((memberMZOccurrence b : ℝ) ≤ contactPlusAt b (canonicalAddress a + 1) ↔
        canonicalAddress b ≤ canonicalAddress a + 1) := by
  obtain ⟨a, b, hab, ha, hb⟩ := thm_off_exists_fibre_passage z hOff
  have hH : rZeroHeight b.1 = rZeroHeight a.1 := hb.trans ha.symm
  obtain ⟨h1, h2⟩ := thm_off_axialIncidence_reads_at_least_previous hab hH
  refine ⟨a, b, hab, hH, h1, h2, ?_⟩
  constructor
  · exact fun h => thm_canonicalAddress_le_of_occurrence_le b _ h
  · intro h
    exact le_trans (thm_canonicalState_contains_occurrence b).2 (thm_contactPlusAt_mono b h)

end RHV5Fresh
