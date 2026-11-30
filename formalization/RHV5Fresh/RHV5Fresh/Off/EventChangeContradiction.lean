/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.EventChangeConstat
import RHV5Fresh.Off.TrapApplication

/-!
# Deux mâchoires sur le passage OFF — composition terminale et résidu exact

Lecture proposée du conflit (maître sémantique §1, deux grammaires) :

```
z ≺_Z w  ⟹  w = succ_Z z  ⟹  Occ(w) = p(n+1)  ⟹(M^Z=M + Tour)  q_min(z) ≥ p(n+1)      (Δ_Z > 0)
OFF      ⟹  T(w) = T(z)   ⟹  ∀ k, countedPlace(w,k) ≤ countedPlace(z,k)                (Δ_P ≤ 0)
```

Ce module compose les deux mâchoires **telles qu'elles compilent** sur le passage
authentique consécutif `a, b` extrait d'un OFF (`thm_off_exists_fibre_passage`), puis
lit `b` au barreau conservé `k := k*(a)` (adresse canonique de `a`).

Ce que le compilateur décide (tentative terminale `attempt_off_false`, non retenue) :
les deux mâchoires ne se rencontrent jamais sur la même lecture. Au barreau conservé,
exactement deux configurations, toutes deux compilées **cohérentes** :

* **(R1)** `p(n+1) ≤ C⁺(b,k)` : `b` lit son événement au barreau conservé ; alors
  `n+1 < place(b,k) ≤ place(a,k)`, donc `place(a,k) ≥ n+2` — la cellule canonique de `a`
  contient déjà `p(n+1)` (sous-cas pluriel), `q_min(a) ≥ p(n+2)`, et `Δ_P ≤ 0` n'est en
  conflit avec rien : la mâchoire Z n'impose rien à `b` sur ce barreau ;
* **(R2)** `C⁺(b,k) < p(n+1)` : la lecture de `b` au barreau conservé n'a pas atteint
  l'événement Z de `b` (`place(b,k) ≤ n+1`, `k < k*(b)`) ; `Δ_P ≤ 0` porte sur une lecture
  qui n'est pas celle de l'événement.

Le conflit `Δ_P ≥ Δ_P,min > 0` contre `Δ_P ≤ 0` est bien contradictoire quand il est posé
**sur une seule lecture** (`thm_off_conservedRung_conflict_iff_false`) ; mais à même
hauteur cette lecture unique force `place(a,k) ≥ n+2`, i.e. la configuration exigée
(`place(a,k) = n+1`, écart engagé de `a` = événement du passage) est exclue par la
géométrie OFF elle-même (`thm_off_conservedRung_forces_plural`).

Résidu (rapport, pas prémisse) : l'objet manquant est la lecture unique `EV` sur la Tour
(S7), i.e. l'identification du barreau qui porte `EV(b)` avec le barreau conservé `k*(a)`
(`canonicalAddress b = canonicalAddress a`), équivalente à RH sur le miroir OFF
(`thm_S7_scope`). Aucune définition, aucun `Prop`, aucune loi, aucun terminal conditionnel.
-/

namespace RHV5Fresh

open RHV3Lean

/-! ## 1. Les deux mâchoires sur le passage OFF extrait -/

/-- **Deux mâchoires.** Sur le passage `a, b` extrait d'un OFF `z` : mâchoire Z → P
(`thm_trap_expectedMinimum`, sans OFF) et mâchoire OFF (barreau par barreau,
`place(b,k) ≤ place(a,k)` et aucune progression au même barreau). -/
theorem thm_off_passage_two_jaws (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1) :
    ∃ a b : TUpperNonTrivialZetaZero,
      PZeroMembersConsecutive a.1 b.1 ∧
      rZeroHeight b.1 = rZeroHeight a.1 ∧
      -- mâchoire Z → P : `Δ_Z > 0`, pointeur `p(n+1)`, minimum primal attendu `q_min(a) ≥ p(n+1)`
      nZeroSourceIndex b.1 = nZeroSourceIndex a.1 + 1 ∧
      memberMZOccurrence b = fnPrimeSuccessor (nZeroSourceIndex a.1) ∧
      nZeroSourceIndex a.1 < countedPlace (canonicalState a) ∧
      memberMZOccurrence b ≤ nextCountedAnchor (canonicalState a) ∧
      -- mâchoire OFF : `Δ_P ≤ 0` barreau par barreau
      (∀ k : ℤ, countedPlace (towerStateAt b k) ≤ countedPlace (towerStateAt a k)) ∧
      (∀ k : ℤ, ¬ PGrammaticalProgression (towerStateAt a k) (towerStateAt b k)) := by
  obtain ⟨a, b, hab, ha, hb⟩ := thm_off_exists_fibre_passage z hOff
  have hH : rZeroHeight b.1 = rZeroHeight a.1 := hb.trans ha.symm
  refine ⟨a, b, hab, hH, thm_passage_index_succ hab, thm_passage_occurrence_succ hab,
    thm_canonicalState_countedPlace_gt_index a, thm_canonical_nextAnchor_ge_occurrence hab,
    fun k => thm_sameHeight_sameRung_countedPlace_le hab.1 hH k, fun k => ?_⟩
  apply thm_sameHeight_sameRung_noProgression _ _ hab.1 hH
  change stateAddress (towerStateAt a k) = stateAddress (towerStateAt b k)
  rw [thm_towerStateAt_address, thm_towerStateAt_address]

/-! ## 2. Lecture de `b` au barreau conservé `k*(a)` : dichotomie exacte -/

/-- **(R1)/(R2).** Au barreau conservé `k := k*(a)`, soit `b` lit `p(n+1)` et alors
`n+1 < place(b,k) ≤ place(a,k)` (donc `place(a,k) ≥ n+2`), soit `b` ne le lit pas et alors
`place(b,k) ≤ n+1` avec `k < k*(b)`. Dans les deux cas `place(b,k) ≤ place(a,k)`. -/
theorem thm_off_conservedRung_dichotomy {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1) (hH : rZeroHeight b.1 = rZeroHeight a.1) :
    countedPlace (towerStateAt b (canonicalAddress a)) ≤ countedPlace (canonicalState a) ∧
    (((memberMZOccurrence b : ℝ) ≤ contactPlusAt b (canonicalAddress a) ∧
        nZeroSourceIndex a.1 + 1 < countedPlace (towerStateAt b (canonicalAddress a)) ∧
        nZeroSourceIndex a.1 + 2 ≤ countedPlace (canonicalState a)) ∨
      (contactPlusAt b (canonicalAddress a) < (memberMZOccurrence b : ℝ) ∧
        countedPlace (towerStateAt b (canonicalAddress a)) ≤ nZeroSourceIndex a.1 + 1 ∧
        canonicalAddress a < canonicalAddress b)) := by
  have hPk : countedPlace (towerStateAt b (canonicalAddress a)) ≤
      countedPlace (towerStateAt a (canonicalAddress a)) :=
    thm_sameHeight_sameRung_countedPlace_le hab.1 hH _
  refine ⟨hPk, ?_⟩
  rcases le_or_gt (memberMZOccurrence b : ℝ) (contactPlusAt b (canonicalAddress a)) with hle | hlt
  · left
    have hBk : nZeroSourceIndex a.1 + 1 < countedPlace (towerStateAt b (canonicalAddress a)) :=
      (thm_reachedOccurrence_iff hab _).mpr hle
    exact ⟨hle, hBk, by change _ ≤ countedPlace (towerStateAt a (canonicalAddress a)); omega⟩
  · right
    have hBk : countedPlace (towerStateAt b (canonicalAddress a)) ≤ nZeroSourceIndex b.1 :=
      thm_countedPlace_le_index_of_lt_occurrence (towerStateAt b (canonicalAddress a)) hlt
    rw [thm_passage_index_succ hab] at hBk
    exact ⟨hlt, hBk, thm_lt_canonicalAddress_of_contactPlus_lt b _ hlt⟩

/-- La lecture de `b` au barreau conservé est exactement « même adresse canonique » :
`p(n+1) ≤ C⁺(b, k*(a)) ⟺ k*(b) = k*(a)`. -/
theorem thm_off_conservedRung_read_iff_sameCanonicalAddress {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1) (hH : rZeroHeight b.1 = rZeroHeight a.1) :
    (memberMZOccurrence b : ℝ) ≤ contactPlusAt b (canonicalAddress a) ↔
      canonicalAddress b = canonicalAddress a := by
  constructor
  · intro h
    have h1 := thm_canonicalAddress_le_of_occurrence_le b _ h
    have h2 := thm_sameHeight_canonicalAddress_le hab hH
    omega
  · intro h
    rw [← h]
    exact (thm_canonicalState_contains_occurrence b).2

/-! ## 3. Le conflit `Δ_P ≥ Δ_P,min > 0` vs `Δ_P ≤ 0` sur une seule lecture -/

/-- **Le conflit est bien une contradiction** quand les deux mâchoires portent sur le même
barreau `k*(a)` : « `b` lit `p(n+1)` au barreau conservé » et « l'écart engagé par `a` à ce
barreau est l'événement du passage (`place(a,k*(a)) = n+1`, i.e. `q_min(a) = p(n+1)`) »
sont incompatibles avec `place(b,k) ≤ place(a,k)`. -/
theorem thm_off_conservedRung_conflict_iff_false {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1) (hH : rZeroHeight b.1 = rZeroHeight a.1) :
    ((memberMZOccurrence b : ℝ) ≤ contactPlusAt b (canonicalAddress a) ∧
        countedPlace (canonicalState a) = nZeroSourceIndex a.1 + 1) ↔ False := by
  refine ⟨fun ⟨hle, hy⟩ => ?_, False.elim⟩
  obtain ⟨hPk, hcases⟩ := thm_off_conservedRung_dichotomy hab hH
  rcases hcases with ⟨_, _, h2⟩ | ⟨hlt, _, _⟩
  · omega
  · linarith

/-- **Mais la géométrie OFF exclut la configuration du conflit** : à même hauteur, si `b`
lit `p(n+1)` au barreau conservé, alors `p(n+1) ≤ C⁺(b,k) < C⁺(a,k)` — la cellule
canonique de `a` contient déjà `p(n+1)` (pluriel), `place(a,k*(a)) ≥ n+2`, et le minimum
primal attendu `q_min(a)` est au moins `p(n+2)` : la mâchoire Z n'impose rien à `b` sur
ce barreau. -/
theorem thm_off_conservedRung_forces_plural {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1) (hH : rZeroHeight b.1 = rZeroHeight a.1)
    (h : (memberMZOccurrence b : ℝ) ≤ contactPlusAt b (canonicalAddress a)) :
    (memberMZOccurrence b : ℝ) ≤ (canonicalState a).contactPlus ∧
      nZeroSourceIndex a.1 + 2 ≤ countedPlace (canonicalState a) ∧
      fnPrimeAtRank (nZeroSourceIndex a.1 + 2) ≤ nextCountedAnchor (canonicalState a) ∧
      (passageEvent hab).rank < (engagedEvent (canonicalState a)).rank := by
  have hlt : contactPlusAt b (canonicalAddress a) < contactPlusAt a (canonicalAddress a) :=
    thm_sameHeight_contactPlus_lt hab.1 hH _
  have hplural : (memberMZOccurrence b : ℝ) ≤ (canonicalState a).contactPlus := by
    change (memberMZOccurrence b : ℝ) ≤ contactPlusAt a (canonicalAddress a)
    linarith
  obtain ⟨_, hcases⟩ := thm_off_conservedRung_dichotomy hab hH
  have h2 : nZeroSourceIndex a.1 + 2 ≤ countedPlace (canonicalState a) := by
    rcases hcases with ⟨_, _, h2⟩ | ⟨hlt', _, _⟩
    · exact h2
    · linarith
  refine ⟨hplural, h2, ?_, thm_canonical_engagedEvent_later_of_plural hab hplural⟩
  unfold nextCountedAnchor
  exact thm_primeAtRank_strictMono.monotone h2

/-! ## 4. Résidu exact sur le passage OFF (rapport) -/

/-- **Résidu.** Sur tout passage OFF extrait, `k*(a) ≤ k*(b)`, et :
soit `k*(b) = k*(a)` (une seule lecture : `Δ_P ≤ 0` sur les états canoniques, cohérent car
`place(a,k*) ≥ n+2`), soit `k*(a) < k*(b)` (deux lectures : `Δ_P ≤ 0` porte sur un barreau
de `b` qui n'a pas atteint `EV(b)`). Le conflit posé n'est réfuté dans aucune branche. -/
theorem thm_off_passage_residual (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1) :
    ∃ a b : TUpperNonTrivialZetaZero,
      PZeroMembersConsecutive a.1 b.1 ∧ rZeroHeight b.1 = rZeroHeight a.1 ∧
      canonicalAddress a ≤ canonicalAddress b ∧
      ((canonicalAddress b = canonicalAddress a ∧
          ¬ PGrammaticalProgression (canonicalState a) (canonicalState b) ∧
          nZeroSourceIndex a.1 + 2 ≤ countedPlace (canonicalState a)) ∨
        (canonicalAddress a < canonicalAddress b ∧
          countedPlace (towerStateAt b (canonicalAddress a)) ≤ nZeroSourceIndex a.1 + 1)) := by
  obtain ⟨a, b, hab, ha, hb⟩ := thm_off_exists_fibre_passage z hOff
  have hH : rZeroHeight b.1 = rZeroHeight a.1 := hb.trans ha.symm
  refine ⟨a, b, hab, hH, thm_sameHeight_canonicalAddress_le hab hH, ?_⟩
  obtain ⟨_, hcases⟩ := thm_off_conservedRung_dichotomy hab hH
  rcases hcases with ⟨hle, _, h2⟩ | ⟨_, hBk, hkb⟩
  · left
    have hk := (thm_off_conservedRung_read_iff_sameCanonicalAddress hab hH).mp hle
    exact ⟨hk, thm_sameHeight_sameCanonicalAddress_noProgression hab hH hk, h2⟩
  · right
    exact ⟨hkb, hBk⟩

end RHV5Fresh
