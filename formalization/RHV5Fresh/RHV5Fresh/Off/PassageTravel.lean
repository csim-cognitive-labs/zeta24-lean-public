/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.PassageDichotomy
import RHV3Lean.Objects.TowerPrimeGapSpan

/-!
# A29 — Le voyage de la Tour entre les deux occurrences premières successives

**Ordre A29** : retirer le « même barreau » du terminal. A28 a compilé
`thm_sameHeight_localRead_exists` (la progression canonique est lisible sur deux barreaux
distincts `j` pour `z`, `k` pour `w`) et `thm_sameHeight_twoRung_read_lt` (`j < k`).
Ce module traduit exactement `j < k` en termes de voyage de la Tour, puis applique OFF à la
hauteur commune, et compose ce que la bibliothèque impose à ce voyage.

Route minimale : membre `z` → occurrence canonique `occ z = p(n)` → cellule canonique de `z`
(`canonicalAddress z`) → voyage de Tour → cellule de `w` contenant `occ w = p(n+1)`
(`canonicalAddress w`) → membre `w`.

## Traduction de `j < k`

| objet du voyage | énoncé compilé |
|---|---|
| barreaux d'une Tour | `thm_travel_logDisplacement` : `log C⁺(z,k) − log C⁺(z,j) = (k−j)π/T` |
| passage d'une Tour à l'autre | `thm_sameHeight_crossDisplacement` : `(φ_w − φ_z + (k−j)π)/T` |
| phase à même hauteur (OFF) | `thm_sameHeight_phaseWindow` : `0 < φ_z − φ_w < π/2` |
| contacts rencontrés | `thm_sameHeight_interleave` : `C⁺(w,k) < C⁺(z,k) < C⁺(w,k+1)` |
| nombre de barreaux | `thm_twoRung_travel_phaseBound` : `φ_z − φ_w < (k−j)π`, donc `k−j ≥ 1` |
| fenêtre du déplacement | `thm_sameHeight_crossDisplacement_window` |
| premiers rencontrés | `thm_twoRung_travel_count` : `place(w,k) − place(z,j)` = premiers de
  `(C⁺(z,j), C⁺(w,k)]`, `p(n+1)` en fait partie |
| adresses canoniques | `thm_sameHeight_canonicalAddress_le` : `k_c(z) ≤ k_c(w)` |
| progression sur l'axe | `thm_sameHeight_canonicalTravel_spanWindow` : `k_c(w) − k_c(z)` = portée
  `T/π·log(p(n+1)/p(n))` + décalage de phase, à `±1` |
| même portée pour les deux membres | `thm_sameHeight_span_eq` |

## Résultat

Aucun théorème compilé (phase, angle, position radiale, contacts, voyage, fibre, `M^Z=M`,
comptage) ne nie la conjonction de ces contraintes : elles sont toutes dérivées ensemble sur
le passage OFF réel (`thm_a29_travel_compatible`). Le voyage `j < k` entre `p(n)` et `p(n+1)`
est **compatible** avec la géométrie des deux membres miroir à même hauteur, au sens exact :
la bibliothèque produit la conjonction, elle ne produit pas `False`. Ce n'est ni une
réfutation d'une thèse (aucun théorème ne la nie), ni un terminal. Rien n'est posé.

Portée : sous `hOff` toute conjonction est possiblement vide ; le théorème de compatibilité
atteste seulement que les théorèmes cités ne composent pas en `False`.
-/

namespace RHV5Fresh

open RHV3Lean

/-! ## 1. Le voyage d'une Tour, et de deux Tours à même hauteur -/

theorem thm_log_contactPlusAt (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    Real.log (contactPlusAt z k) =
      ((trueTowerOf z).phase + ((k : ℝ) + 1) * Real.pi) / rZeroHeight z.1 := by
  rw [thm_contactPlusAt_eq, Real.log_exp]

theorem thm_log_contactMinusAt (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    Real.log (contactMinusAt z k) =
      ((trueTowerOf z).phase + (k : ℝ) * Real.pi) / rZeroHeight z.1 := by
  unfold contactMinusAt
  rw [thm_trueTower_incidence, Real.log_exp]

/-- Barreaux parcourus dans une seule Tour : déplacement logarithmique `(k−j)π/T`. -/
theorem thm_travel_logDisplacement (z : TUpperNonTrivialZetaZero) (j k : ℤ) :
    Real.log (contactPlusAt z k) - Real.log (contactPlusAt z j) =
      ((k - j : ℤ) : ℝ) * Real.pi / rZeroHeight z.1 := by
  have hT : rZeroHeight z.1 ≠ 0 := ne_of_gt (thm_trueMember_height_positive z)
  rw [thm_log_contactPlusAt, thm_log_contactPlusAt]
  push_cast
  field_simp
  ring

/-- Passage du barreau `j` de `z` au barreau `k` de `w`, à même hauteur : le terme de
phase reste visible. -/
theorem thm_sameHeight_crossDisplacement {z w : TUpperNonTrivialZetaZero}
    (hH : rZeroHeight w.1 = rZeroHeight z.1) (j k : ℤ) :
    Real.log (contactPlusAt w k) - Real.log (contactPlusAt z j) =
      ((trueTowerOf w).phase - (trueTowerOf z).phase + ((k - j : ℤ) : ℝ) * Real.pi) /
        rZeroHeight z.1 := by
  have hT : rZeroHeight z.1 ≠ 0 := ne_of_gt (thm_trueMember_height_positive z)
  rw [thm_log_contactPlusAt, thm_log_contactPlusAt, hH]
  push_cast
  field_simp
  ring

/-- **OFF à la hauteur commune** : le membre postérieur a la phase strictement plus petite,
et l'écart de phase est strictement sous `π/2`. -/
theorem thm_sameHeight_phaseWindow {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    0 < (trueTowerOf z).phase - (trueTowerOf w).phase ∧
      (trueTowerOf z).phase - (trueTowerOf w).phase < Real.pi / 2 := by
  have h1 := thm_sameHeight_later_phase_lt hprec hH
  have h2 := thm_sameHeight_phaseShift_lt_halfPi z w hH
  rw [abs_lt] at h2
  constructor <;> linarith

/-- **Contacts rencontrés** : à même hauteur les deux Tours s'entrelacent barreau par
barreau, `C⁺(w,k) < C⁺(z,k) < C⁺(w,k+1)`. -/
theorem thm_sameHeight_interleave {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) :
    contactPlusAt w k < contactPlusAt z k ∧ contactPlusAt z k < contactPlusAt w (k + 1) := by
  refine ⟨thm_sameHeight_contactPlus_lt hprec hH k, ?_⟩
  rw [thm_contactPlusAt_eq, thm_contactPlusAt_eq, hH]
  apply Real.exp_lt_exp.mpr
  apply div_lt_div_of_pos_right _ (thm_trueMember_height_positive z)
  have := (thm_sameHeight_phaseWindow hprec hH).2
  push_cast
  linarith [Real.pi_pos]

/-! ## 2. Traduction exacte de `j < k` -/

/-- La lecture sur deux barreaux, en contacts : `C⁺(z,j) < p(n+1) ≤ C⁺(w,k)`. -/
theorem thm_twoRung_read_contacts {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (j k : ℤ)
    (hz : countedPlace (towerStateAt z j) ≤ nZeroSourceIndex z.1 + 1)
    (hw : nZeroSourceIndex z.1 + 1 < countedPlace (towerStateAt w k)) :
    contactPlusAt z j < (memberMZOccurrence w : ℝ) ∧
      (memberMZOccurrence w : ℝ) ≤ contactPlusAt w k :=
  ⟨(thm_readAtMostPassage_iff hc j).mp hz, (thm_reachedOccurrence_iff hc k).mp hw⟩

/-- **Nombre de barreaux** : le voyage de `C⁺(z,j)` à `C⁺(w,k)` est positif, donc
`(k−j)π` dépasse l'écart de phase `φ_z − φ_w > 0` ; c'est la forme géométrique de `j < k`. -/
theorem thm_twoRung_travel_phaseBound {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (j k : ℤ)
    (hz : countedPlace (towerStateAt z j) ≤ nZeroSourceIndex z.1 + 1)
    (hw : nZeroSourceIndex z.1 + 1 < countedPlace (towerStateAt w k)) :
    (trueTowerOf z).phase - (trueTowerOf w).phase < ((k - j : ℤ) : ℝ) * Real.pi := by
  obtain ⟨h1, h2⟩ := thm_twoRung_read_contacts hc j k hz hw
  have hT := thm_trueMember_height_positive z
  have hlt : Real.log (contactPlusAt z j) < Real.log (contactPlusAt w k) :=
    Real.log_lt_log (thm_contactPlusAt_positive z j) (by linarith)
  have hd := thm_sameHeight_crossDisplacement hH j k
  have hpos : 0 < ((trueTowerOf w).phase - (trueTowerOf z).phase +
      ((k - j : ℤ) : ℝ) * Real.pi) / rZeroHeight z.1 := by
    rw [← hd]; linarith
  have := (div_pos_iff_of_pos_right hT).mp hpos
  linarith

/-- **Fenêtre du déplacement** entre les barreaux `j` (Tour de `z`) et `k` (Tour de `w`) :
strictement entre `(k−j−1/2)π/T` et `(k−j)π/T`. -/
theorem thm_sameHeight_crossDisplacement_window {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (j k : ℤ) :
    (((k - j : ℤ) : ℝ) - 1 / 2) * Real.pi / rZeroHeight z.1 <
        Real.log (contactPlusAt w k) - Real.log (contactPlusAt z j) ∧
      Real.log (contactPlusAt w k) - Real.log (contactPlusAt z j) <
        ((k - j : ℤ) : ℝ) * Real.pi / rZeroHeight z.1 := by
  rw [thm_sameHeight_crossDisplacement hH j k]
  have hT := thm_trueMember_height_positive z
  obtain ⟨hp1, hp2⟩ := thm_sameHeight_phaseWindow hprec hH
  constructor
  · apply div_lt_div_of_pos_right _ hT; linarith
  · apply div_lt_div_of_pos_right _ hT; linarith

theorem thm_countedPlace_towerStateAt (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    countedPlace (towerStateAt z k) = nEdgePrimeRank (contactPlusAt z k) :=
  thm_countedPlace_eq_edgeRank _

/-- L'intervalle algébrique du voyage `(C⁺(z,j), C⁺(w,k)]`. -/
noncomputable def travelInterval {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (j k : ℤ)
    (hz : countedPlace (towerStateAt z j) ≤ nZeroSourceIndex z.1 + 1)
    (hw : nZeroSourceIndex z.1 + 1 < countedPlace (towerStateAt w k)) : TAlgebraicInterval where
  rLeftEndpoint := contactPlusAt z j
  rRightEndpoint := contactPlusAt w k
  hLeftPositive := thm_contactPlusAt_positive z j
  hOrdered := by
    obtain ⟨h1, h2⟩ := thm_twoRung_read_contacts hc j k hz hw
    linarith

/-- **Premiers rencontrés** : la différence des places comptées est exactement le nombre de
premiers de l'intervalle du voyage, et `p(n+1)` en fait partie. -/
theorem thm_twoRung_travel_count {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (j k : ℤ)
    (hz : countedPlace (towerStateAt z j) ≤ nZeroSourceIndex z.1 + 1)
    (hw : nZeroSourceIndex z.1 + 1 < countedPlace (towerStateAt w k)) :
    nCellFoundCount (travelInterval hc j k hz hw) =
        countedPlace (towerStateAt w k) - countedPlace (towerStateAt z j) ∧
      memberMZOccurrence w ∈ sAlgebraicIntervalFoundPrimes (travelInterval hc j k hz hw) ∧
      1 ≤ nCellFoundCount (travelInterval hc j k hz hw) := by
  obtain ⟨h1, h2⟩ := thm_twoRung_read_contacts hc j k hz hw
  have hcount : nCellFoundCount (travelInterval hc j k hz hw) =
      countedPlace (towerStateAt w k) - countedPlace (towerStateAt z j) := by
    rw [thm_cellFoundCount_eq_edgeRankDifference,
      thm_countedPlace_towerStateAt, thm_countedPlace_towerStateAt]
    rfl
  refine ⟨hcount, ?_, ?_⟩
  · rw [thm_mem_foundPrimes_iff]
    exact ⟨thm_memberOccurrence_prime w, h1, h2⟩
  · rw [hcount]; omega

/-! ## 3. Progression sur l'axe : adresses canoniques et portée première -/

/-- Le contact gauche du barreau `k` est le contact droit du barreau `k−1`. -/
theorem thm_contactPlusAt_pred (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    contactPlusAt z (k - 1) = contactMinusAt z k := by
  unfold contactPlusAt contactMinusAt
  congr 1
  ring

/-- **Adresses canoniques** : à même hauteur, la cellule canonique de `w` n'est jamais sous
celle de `z` (`k_c(z) ≤ k_c(w)`). Stricte dans le cas singleton
(`thm_sameHeight_canonicalAddress_gt`). -/
theorem thm_sameHeight_canonicalAddress_le {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    canonicalAddress z ≤ canonicalAddress w := by
  by_contra hnot
  have hle : canonicalAddress w ≤ canonicalAddress z - 1 := by omega
  have h1 : contactPlusAt z (canonicalAddress w) ≤ contactPlusAt z (canonicalAddress z - 1) :=
    thm_contactPlusAt_mono z hle
  rw [thm_contactPlusAt_pred] at h1
  have h2 : contactMinusAt z (canonicalAddress z) < (memberMZOccurrence z : ℝ) :=
    (thm_canonicalState_contains_occurrence z).1
  have h3 : (memberMZOccurrence z : ℝ) < (memberMZOccurrence w : ℝ) := by
    exact_mod_cast thm_passage_occurrence_lt hc
  have h4 : (memberMZOccurrence w : ℝ) ≤ contactPlusAt w (canonicalAddress w) :=
    (thm_canonicalState_contains_occurrence w).2
  have h5 := thm_sameHeight_contactPlus_lt hc.1 hH (canonicalAddress w)
  linarith

/-- La portée première `T/π · log(p(n+1)/p(n))` est la même pour les deux membres du passage
à même hauteur. -/
theorem thm_sameHeight_span_eq {z w : TUpperNonTrivialZetaZero}
    (hH : rZeroHeight w.1 = rZeroHeight z.1) (n : ℕ) :
    TowerPrimeGapSpan w n = TowerPrimeGapSpan z n :=
  (thm_towerPrimeGapSpan_eq_iff_height_eq z w n).mpr hH

/-- La portée du passage est le déplacement logarithmique entre les deux occurrences. -/
theorem thm_passage_span_eq_log {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    TowerPrimeGapSpan z (nZeroSourceIndex z.1) =
      rZeroHeight z.1 / Real.pi *
        (Real.log (memberMZOccurrence w : ℝ) - Real.log (memberMZOccurrence z : ℝ)) := by
  unfold TowerPrimeGapSpan rPrimeGapLogRatio rTowerHeight
  rw [← thm_passage_occurrence_succ hc, ← thm_memberOccurrence_eq_primeAtRank z]
  have hz : (memberMZOccurrence z : ℝ) ≠ 0 := by
    exact_mod_cast (thm_memberOccurrence_pos z).ne'
  have hw : (memberMZOccurrence w : ℝ) ≠ 0 := by
    exact_mod_cast (thm_memberOccurrence_pos w).ne'
  rw [Real.log_div hw hz]

/-- **Progression sur l'axe** : le nombre de barreaux entre les deux cellules canoniques,
`k_c(w) − k_c(z)`, est la portée première du passage corrigée du décalage de phase
`(φ_w − φ_z)/π`, à strictement moins d'un barreau près. -/
theorem thm_sameHeight_canonicalTravel_spanWindow {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    ((canonicalAddress w - canonicalAddress z : ℤ) : ℝ) - 1 +
          ((trueTowerOf w).phase - (trueTowerOf z).phase) / Real.pi <
        TowerPrimeGapSpan z (nZeroSourceIndex z.1) ∧
      TowerPrimeGapSpan z (nZeroSourceIndex z.1) <
        ((canonicalAddress w - canonicalAddress z : ℤ) : ℝ) + 1 +
          ((trueTowerOf w).phase - (trueTowerOf z).phase) / Real.pi := by
  have hT := thm_trueMember_height_positive z
  have hpi := Real.pi_pos
  set kz := canonicalAddress z
  set kw := canonicalAddress w
  set Lz := Real.log (memberMZOccurrence z : ℝ)
  set Lw := Real.log (memberMZOccurrence w : ℝ)
  set φz := (trueTowerOf z).phase
  set φw := (trueTowerOf w).phase
  have hzpos : (0 : ℝ) < memberMZOccurrence z := by exact_mod_cast thm_memberOccurrence_pos z
  have hwpos : (0 : ℝ) < memberMZOccurrence w := by exact_mod_cast thm_memberOccurrence_pos w
  -- `p(n)` dans la cellule canonique de `z`
  have hz1 : contactMinusAt z kz < (memberMZOccurrence z : ℝ) :=
    (thm_canonicalState_contains_occurrence z).1
  have hz2 : (memberMZOccurrence z : ℝ) ≤ contactPlusAt z kz :=
    (thm_canonicalState_contains_occurrence z).2
  have hz1' := Real.log_lt_log (thm_contactMinusAt_positive z kz) hz1
  have hz2' := Real.log_le_log hzpos hz2
  rw [thm_log_contactMinusAt, div_lt_iff₀ hT] at hz1'
  rw [thm_log_contactPlusAt, le_div_iff₀ hT] at hz2'
  -- `p(n+1)` dans la cellule canonique de `w`
  have hw1 : contactMinusAt w kw < (memberMZOccurrence w : ℝ) :=
    (thm_canonicalState_contains_occurrence w).1
  have hw2 : (memberMZOccurrence w : ℝ) ≤ contactPlusAt w kw :=
    (thm_canonicalState_contains_occurrence w).2
  have hw1' := Real.log_lt_log (thm_contactMinusAt_positive w kw) hw1
  have hw2' := Real.log_le_log hwpos hw2
  rw [thm_log_contactMinusAt, hH, div_lt_iff₀ hT] at hw1'
  rw [thm_log_contactPlusAt, hH, le_div_iff₀ hT] at hw2'
  rw [thm_passage_span_eq_log hc]
  have e2 : rZeroHeight z.1 / Real.pi * (Lw - Lz) = rZeroHeight z.1 * (Lw - Lz) / Real.pi := by
    ring
  rw [e2]
  constructor
  · have e1 : ((kw - kz : ℤ) : ℝ) - 1 + (φw - φz) / Real.pi =
        ((((kw - kz : ℤ) : ℝ) - 1) * Real.pi + (φw - φz)) / Real.pi := by
      field_simp
    rw [e1]
    apply div_lt_div_of_pos_right _ hpi
    push_cast
    nlinarith
  · have e1 : ((kw - kz : ℤ) : ℝ) + 1 + (φw - φz) / Real.pi =
        ((((kw - kz : ℤ) : ℝ) + 1) * Real.pi + (φw - φz)) / Real.pi := by
      field_simp
    rw [e1]
    apply div_lt_div_of_pos_right _ hpi
    push_cast
    nlinarith

/-! ## 4. Compatibilité exacte du voyage `j < k` avec la géométrie OFF à même hauteur -/

/-- **Théorème de compatibilité A29.** Sur le passage OFF de même hauteur fourni par la
symétrie zêta, tout ce que la bibliothèque impose au voyage entre les deux occurrences
premières successives tient ensemble : lecture sur deux barreaux `j < k`, borne de phase
`φ_a − φ_b < (k−j)π` avec `0 < φ_a − φ_b < π/2`, entrelacement des contacts à tout barreau,
adresses canoniques `k_c(a) ≤ k_c(b)`, fenêtre de portée, même portée pour les deux membres,
et absence de barreau commun. Aucun théorème compilé ne nie cette conjonction. -/
theorem thm_a29_travel_compatible (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1) :
    ∃ (a b : TUpperNonTrivialZetaZero) (_ : PZeroMembersConsecutive a.1 b.1),
      rZeroHeight b.1 = rZeroHeight a.1 ∧
      rZeroRadialPosition b.1 ≠ rZeroRadialPosition a.1 ∧
      (0 < (trueTowerOf a).phase - (trueTowerOf b).phase ∧
        (trueTowerOf a).phase - (trueTowerOf b).phase < Real.pi / 2) ∧
      (∀ k : ℤ, contactPlusAt b k < contactPlusAt a k ∧
        contactPlusAt a k < contactPlusAt b (k + 1)) ∧
      (∃ j k : ℤ, j < k ∧
        countedPlace (towerStateAt a j) ≤ nZeroSourceIndex a.1 + 1 ∧
        nZeroSourceIndex a.1 + 1 < countedPlace (towerStateAt b k) ∧
        (trueTowerOf a).phase - (trueTowerOf b).phase < ((k - j : ℤ) : ℝ) * Real.pi) ∧
      canonicalAddress a ≤ canonicalAddress b ∧
      (((canonicalAddress b - canonicalAddress a : ℤ) : ℝ) - 1 +
          ((trueTowerOf b).phase - (trueTowerOf a).phase) / Real.pi <
        TowerPrimeGapSpan a (nZeroSourceIndex a.1) ∧
        TowerPrimeGapSpan a (nZeroSourceIndex a.1) <
        ((canonicalAddress b - canonicalAddress a : ℤ) : ℝ) + 1 +
          ((trueTowerOf b).phase - (trueTowerOf a).phase) / Real.pi) ∧
      TowerPrimeGapSpan b (nZeroSourceIndex a.1) = TowerPrimeGapSpan a (nZeroSourceIndex a.1) ∧
      ¬ ∃ k : ℤ, countedPlace (towerStateAt a k) ≤ nZeroSourceIndex a.1 + 1 ∧
        nZeroSourceIndex a.1 + 1 < countedPlace (towerStateAt b k) := by
  obtain ⟨P, hPositive, hHeight, hRadial⟩ :=
    thm_rhv4_off_exists_positive_sameHeight_distinctRadial_passage ⟨z, hOff⟩
  have hLater : 0 < rZeroHeight P.zLaterMember := by rw [hHeight]; exact hPositive
  set a : TUpperNonTrivialZetaZero := ⟨P.zEarlierMember, hPositive⟩
  set b : TUpperNonTrivialZetaZero := ⟨P.zLaterMember, hLater⟩
  have hc : PZeroMembersConsecutive a.1 b.1 := P.hConsecutive
  have hH : rZeroHeight b.1 = rZeroHeight a.1 := hHeight
  obtain ⟨j, k, hjk, hz, hw⟩ := thm_sameHeight_localRead_exists hc hH
  refine ⟨a, b, hc, hH, hRadial, thm_sameHeight_phaseWindow hc.1 hH,
    fun k => thm_sameHeight_interleave hc.1 hH k,
    ⟨j, k, hjk, hz, hw, thm_twoRung_travel_phaseBound hc hH j k hz hw⟩,
    thm_sameHeight_canonicalAddress_le hc hH,
    thm_sameHeight_canonicalTravel_spanWindow hc hH,
    thm_sameHeight_span_eq hH _, ?_⟩
  rintro ⟨k, hk⟩
  exact thm_sameHeight_bridge_refuted hc hH k hk

end RHV5Fresh
