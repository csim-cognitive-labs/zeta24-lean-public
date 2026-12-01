/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.MirrorOrientation

/-!
# Cellule géométrique orientée, lecture par franchissement, conservation OFF

Trois productions demandées (2026-09-19) pour la route terminale, transcrites ici sans
premier dans la sélection, sans `Prop`, sans loi, sans terminal conditionnel :

1. **Cellule géométrique orientée** (§1). Le sens du voyage d'une Tour est le signe du
   déplacement miroir `Δ(z)` (`towerSense`) : direct pour `β ≤ 1/2`, inversé pour
   `β > 1/2`, nul exactement sur la ligne critique ; `sense(z*) = −sense(z)`. La cellule
   orientée à l'étage `k` a un contact d'**entrée** et un contact de **sortie**
   (`orientedEntry`, `orientedExit`) : `(C⁻, C⁺)` en sens direct, `(C⁺, C⁻)` en sens
   inversé — c'est l'inversion observée `C⁻/C⁺` du membre miroir OFF
   (`thm_offMirror_contacts_inverted`). L'intervalle algébrique sous-jacent est le même
   (`thm_oriented_algebraic_interval`). Le passage de même hauteur reste dans l'étage :
   les cellules des deux Tours au même étage se recouvrent
   (`thm_sameHeight_passage_within_stage`).

2. **Lecture par franchissement orienté** (§2) : `orientedReading z k` est le rang de
   comptage du dernier événement premier franchi par la traversée orientée de la cellule
   (ou du dernier événement avant l'entrée si aucun n'est franchi). Sens direct : `π(C⁺)`
   (= `countedPlace`). Sens inversé (descente de `C⁺` vers `C⁻`) : `π(C⁻)+1` si la cellule
   contient un premier, `π(C⁻)` sinon. Ce n'est pas « chercher `Occ z` dans la cellule ».

   **Conservation OFF** (§3) : sur toute paire de même hauteur, à tout étage commun, le
   membre postérieur (en retrait, `thm_sameHeight_later_behind`) lit **au plus** ce que lit
   l'antérieur : `orientedReading b j ≤ orientedReading a k` pour `j ≤ k`
   (`thm_sameHeight_later_orientedReading_le_of_le`). Sur la vraie paire miroir `(z, z*)`
   d'un zéro OFF : le postérieur des deux ne lit jamais au-delà de l'antérieur
   (`thm_off_mirror_orientedReading_le`). **Les deux cas** (singleton et pluriel) sont
   couverts : la lecture orientée du postérieur ne franchit jamais l'événement suivant.

3. **Soudure** (§4) : la soudure par événements « l'événement lu par le franchissement
   orienté est l'événement de `M^Z`, puis `M^Z = M` » se formule
   `orientedReading z k = π(Occ_MZ z)` avec `π(Occ_MZ z) = n(z) + 1`
   (`thm_edgeRank_occurrence`). Composée avec (2) et l'aval compilé (`n(b) = n(a)+1`,
   `n(z) < n(z*)`), elle donne `False` à tout étage commun, sans distinction de cas
   (`thm_oriented_weld_sameStage_false`, `thm_off_mirror_weld_false`). La portée exacte :
   sous tout sélecteur d'étage soudé `g`, OFF force `g(postérieur) > g(antérieur)`
   (`thm_oriented_route_scope`) — le résidu est l'étage du postérieur (objet S7), et
   c'est le seul.
-/

namespace RHV5Fresh

open RHV3Lean

/-! ## 1. Cellule géométrique orientée -/

/-- **Sens du voyage** d'une Tour : signe du déplacement miroir `Δ(z)`. Aucune donnée
première : `(β, T)` seulement. -/
noncomputable def towerSense (z : TUpperNonTrivialZetaZero) : SignType :=
  SignType.sign (mirrorPhaseDisplacement z)

theorem thm_towerSense_neg_iff (z : TUpperNonTrivialZetaZero) :
    towerSense z = -1 ↔ rZeroRadialPosition z.1 < 1 / 2 := by
  unfold towerSense
  rw [sign_eq_neg_one_iff]
  exact thm_mirrorPhaseDisplacement_neg_iff z

theorem thm_towerSense_pos_iff (z : TUpperNonTrivialZetaZero) :
    towerSense z = 1 ↔ 1 / 2 < rZeroRadialPosition z.1 := by
  unfold towerSense
  rw [sign_eq_one_iff]
  exact thm_mirrorPhaseDisplacement_pos_iff z

/-- Le sens est nul exactement sur la ligne critique. -/
theorem thm_towerSense_zero_iff (z : TUpperNonTrivialZetaZero) :
    towerSense z = 0 ↔ rZeroRadialPosition z.1 = 1 / 2 := by
  unfold towerSense
  rw [sign_eq_zero_iff]
  constructor
  · intro h
    by_contra hne
    exact thm_off_mirrorPhaseDisplacement_ne_zero z hne h
  · intro h
    unfold mirrorPhaseDisplacement
    rw [h]
    norm_num

/-- **Le sens s'inverse au miroir.** -/
theorem thm_towerSense_mirror (z : TUpperNonTrivialZetaZero) :
    towerSense (zUpperMirrorZero z) = -towerSense z := by
  unfold towerSense
  rw [thm_mirrorPhaseDisplacement_antisymm, Left.sign_neg]

theorem thm_off_towerSense_ne_zero (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1) : towerSense z ≠ 0 := by
  rw [Ne, thm_towerSense_zero_iff]
  exact hOff

/-- **Contact d'entrée** de la cellule orientée à l'étage `k` : `C⁻` en sens direct,
`C⁺` en sens inversé. -/
noncomputable def orientedEntry (z : TUpperNonTrivialZetaZero) (k : ℤ) : ℝ :=
  if 0 < mirrorPhaseDisplacement z then contactPlusAt z k else contactMinusAt z k

/-- **Contact de sortie** de la cellule orientée à l'étage `k`. -/
noncomputable def orientedExit (z : TUpperNonTrivialZetaZero) (k : ℤ) : ℝ :=
  if 0 < mirrorPhaseDisplacement z then contactMinusAt z k else contactPlusAt z k

theorem thm_not_reversed_of_le (z : TUpperNonTrivialZetaZero)
    (h : rZeroRadialPosition z.1 ≤ 1 / 2) : ¬ 0 < mirrorPhaseDisplacement z := by
  rw [thm_mirrorPhaseDisplacement_pos_iff]
  exact not_lt.mpr h

theorem thm_reversed_of_lt (z : TUpperNonTrivialZetaZero)
    (h : 1 / 2 < rZeroRadialPosition z.1) : 0 < mirrorPhaseDisplacement z :=
  (thm_mirrorPhaseDisplacement_pos_iff z).mpr h

/-- Sens direct (`β ≤ 1/2`) : entrée en `C⁻`, sortie en `C⁺`. -/
theorem thm_oriented_direct (z : TUpperNonTrivialZetaZero)
    (h : rZeroRadialPosition z.1 ≤ 1 / 2) (k : ℤ) :
    orientedEntry z k = contactMinusAt z k ∧ orientedExit z k = contactPlusAt z k := by
  have hn := thm_not_reversed_of_le z h
  simp [orientedEntry, orientedExit, hn]

/-- Sens inversé (`β > 1/2`) : entrée en `C⁺`, sortie en `C⁻`. -/
theorem thm_oriented_reversed (z : TUpperNonTrivialZetaZero)
    (h : 1 / 2 < rZeroRadialPosition z.1) (k : ℤ) :
    orientedEntry z k = contactPlusAt z k ∧ orientedExit z k = contactMinusAt z k := by
  have hp := thm_reversed_of_lt z h
  simp [orientedEntry, orientedExit, hp]

/-- **L'intervalle algébrique ordonné est le même** : `{entrée, sortie} = {C⁻, C⁺}`. -/
theorem thm_oriented_algebraic_interval (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    min (orientedEntry z k) (orientedExit z k) = contactMinusAt z k ∧
      max (orientedEntry z k) (orientedExit z k) = contactPlusAt z k := by
  have hord := le_of_lt (thm_contactAt_ordered z k)
  unfold orientedEntry orientedExit
  by_cases h : 0 < mirrorPhaseDisplacement z
  · simp [h, min_eq_right hord, max_eq_left hord]
  · simp [h, min_eq_left hord, max_eq_right hord]

/-- Le miroir d'un membre `β < 1/2` a `β* = 1 − β > 1/2`. -/
theorem thm_mirror_radial_gt (z : TUpperNonTrivialZetaZero)
    (hβ : rZeroRadialPosition z.1 < 1 / 2) :
    1 / 2 < rZeroRadialPosition (zUpperMirrorZero z).1 := by
  change 1 / 2 < rZeroRadialPosition (zMirrorZero z.1)
  rw [thm_mirror_radialPosition]
  linarith

theorem thm_mirror_radial_lt (z : TUpperNonTrivialZetaZero)
    (hβ : 1 / 2 < rZeroRadialPosition z.1) :
    rZeroRadialPosition (zUpperMirrorZero z).1 < 1 / 2 := by
  change rZeroRadialPosition (zMirrorZero z.1) < 1 / 2
  rw [thm_mirror_radialPosition]
  linarith

theorem thm_mirror_height_eq (z : TUpperNonTrivialZetaZero) :
    rZeroHeight (zUpperMirrorZero z).1 = rZeroHeight z.1 :=
  thm_mirror_sameHeight z.1

/-- **Inversion observée des contacts `C⁻/C⁺` au membre miroir OFF** : pour `β < 1/2`, le
membre entre en `C⁻` et sort en `C⁺` ; son miroir entre en `C⁺` et sort en `C⁻`. -/
theorem thm_offMirror_contacts_inverted (z : TUpperNonTrivialZetaZero)
    (hβ : rZeroRadialPosition z.1 < 1 / 2) (k : ℤ) :
    orientedEntry z k = contactMinusAt z k ∧ orientedExit z k = contactPlusAt z k ∧
      orientedEntry (zUpperMirrorZero z) k = contactPlusAt (zUpperMirrorZero z) k ∧
      orientedExit (zUpperMirrorZero z) k = contactMinusAt (zUpperMirrorZero z) k := by
  obtain ⟨h1, h2⟩ := thm_oriented_direct z hβ.le k
  obtain ⟨h3, h4⟩ := thm_oriented_reversed (zUpperMirrorZero z) (thm_mirror_radial_gt z hβ) k
  exact ⟨h1, h2, h3, h4⟩

/-- Le contact `C⁻` est croissant en l'étage. -/
theorem thm_contactMinusAt_mono (z : TUpperNonTrivialZetaZero) {k l : ℤ} (hkl : k ≤ l) :
    contactMinusAt z k ≤ contactMinusAt z l := by
  rw [← thm_contactPlusAt_pred, ← thm_contactPlusAt_pred]
  exact thm_contactPlusAt_mono z (by omega)

/-- **Le passage de même hauteur reste dans l'étage** : le déplacement `|Δ| < 1/T²` est plus
petit que la largeur `π/T` de la cellule (dès que `1 ≤ T`), donc au même étage la cellule
du postérieur recouvre celle de l'antérieur : `C⁻(a,k) < C⁺(b,k)`. -/
theorem thm_sameHeight_passage_within_stage {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1)
    (hT : 1 ≤ rZeroHeight z.1) (k : ℤ) :
    contactMinusAt z k < contactPlusAt w k := by
  have hT0 := thm_trueMember_height_positive z
  have h1 := (thm_sameHeight_later_logShift_plus hprec hH k).1
  have h2 := thm_contactAt_consecutive_logWidth z k
  have h3 : 1 / rZeroHeight z.1 ^ 2 < Real.pi / rZeroHeight z.1 := by
    have hsq : 0 < rZeroHeight z.1 ^ 2 := by positivity
    rw [div_lt_div_iff₀ hsq hT0]
    nlinarith [Real.pi_gt_three]
  have : Real.log (contactMinusAt z k) < Real.log (contactPlusAt w k) := by linarith
  exact (Real.log_lt_log_iff (thm_trueTower_incidence_positive z k)
    (thm_contactPlusAt_positive w k)).mp this

/-! ## 2. Lecture par franchissement orienté -/

/-- Monotonie du rang de comptage au bord. -/
theorem thm_edgeRank_mono {x y : ℝ} (h : x ≤ y) : nEdgePrimeRank x ≤ nEdgePrimeRank y := by
  unfold nEdgePrimeRank
  exact Nat.count_monotone Nat.Prime (Nat.add_le_add_right (Nat.floor_le_floor h) 1)

/-- **Lecture déterminée par le franchissement orienté** de la cellule `k` : rang de
comptage du dernier événement premier franchi par la traversée orientée, ou du dernier
événement avant l'entrée si aucun n'est franchi.

* sens direct (montée `C⁻ → C⁺`) : `π(C⁺)` ;
* sens inversé (descente `C⁺ → C⁻`) : `π(C⁻) + 1` si la cellule contient un premier
  (le plus petit premier `> C⁻` est le dernier franchi), `π(C⁻)` sinon ; soit
  `min (π(C⁻)+1) (π(C⁺))`.

Le comptage `π` est une **lecture** de la cellule déjà donnée ; il ne sélectionne rien. -/
noncomputable def orientedReading (z : TUpperNonTrivialZetaZero) (k : ℤ) : ℕ :=
  if 0 < mirrorPhaseDisplacement z then
    min (nEdgePrimeRank (contactMinusAt z k) + 1) (nEdgePrimeRank (contactPlusAt z k))
  else nEdgePrimeRank (contactPlusAt z k)

/-- Sens direct : la lecture orientée est la place comptée. -/
theorem thm_orientedReading_direct (z : TUpperNonTrivialZetaZero)
    (h : rZeroRadialPosition z.1 ≤ 1 / 2) (k : ℤ) :
    orientedReading z k = countedPlace (towerStateAt z k) := by
  unfold orientedReading
  rw [if_neg (thm_not_reversed_of_le z h), thm_countedPlace_towerStateAt]

/-- Sens inversé, cellule contenant un premier : le dernier franchi est le plus petit
premier `> C⁻`, de rang `π(C⁻) + 1`. -/
theorem thm_orientedReading_reversed_crossed (z : TUpperNonTrivialZetaZero)
    (h : 1 / 2 < rZeroRadialPosition z.1) (k : ℤ)
    (hp : nEdgePrimeRank (contactMinusAt z k) < nEdgePrimeRank (contactPlusAt z k)) :
    orientedReading z k = nEdgePrimeRank (contactMinusAt z k) + 1 := by
  unfold orientedReading
  rw [if_pos (thm_reversed_of_lt z h)]
  exact min_eq_left hp

/-- Sens inversé, cellule vide de premier : rien n'est franchi, lecture `π(C⁻) = π(C⁺)`. -/
theorem thm_orientedReading_reversed_primeFree (z : TUpperNonTrivialZetaZero)
    (h : 1 / 2 < rZeroRadialPosition z.1) (k : ℤ)
    (hp : nEdgePrimeRank (contactMinusAt z k) = nEdgePrimeRank (contactPlusAt z k)) :
    orientedReading z k = nEdgePrimeRank (contactMinusAt z k) := by
  unfold orientedReading
  rw [if_pos (thm_reversed_of_lt z h), hp]
  exact min_eq_right (Nat.le_succ _)

/-- La lecture orientée ne dépasse jamais la place comptée `π(C⁺)`. -/
theorem thm_orientedReading_le_countedPlace (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    orientedReading z k ≤ nEdgePrimeRank (contactPlusAt z k) := by
  unfold orientedReading
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

/-- La lecture orientée est au moins `π(C⁻)`. -/
theorem thm_edgeRank_minus_le_orientedReading (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    nEdgePrimeRank (contactMinusAt z k) ≤ orientedReading z k := by
  have hm := thm_edgeRank_mono (le_of_lt (thm_contactAt_ordered z k))
  unfold orientedReading
  split_ifs
  · exact le_min (Nat.le_succ _) hm
  · exact hm

/-- La lecture orientée est croissante en l'étage (dans les deux sens). -/
theorem thm_orientedReading_mono (z : TUpperNonTrivialZetaZero) {k l : ℤ} (hkl : k ≤ l) :
    orientedReading z k ≤ orientedReading z l := by
  have hm := thm_edgeRank_mono (thm_contactMinusAt_mono z hkl)
  have hp := thm_edgeRank_mono (thm_contactPlusAt_mono z hkl)
  unfold orientedReading
  split_ifs
  · exact min_le_min (Nat.succ_le_succ hm) hp
  · exact hp

/-! ## 3. Conservation OFF : le postérieur ne franchit jamais l'événement suivant -/

/-- À même hauteur et même étage, la lecture orientée du postérieur est bornée par la
place comptée de l'antérieur (quel que soit le sens de l'antérieur). -/
theorem thm_sameHeight_later_orientedReading_le_countedPlace {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) :
    orientedReading w k ≤ nEdgePrimeRank (contactPlusAt z k) :=
  le_trans (thm_orientedReading_le_countedPlace w k)
    (thm_edgeRank_mono (le_of_lt (thm_sameHeight_contactPlus_lt hprec hH k)))

/-- **Conservation OFF au même étage** : si l'antérieur est en sens direct, le postérieur
(en retrait) lit au plus ce que lit l'antérieur — cas singleton et pluriel confondus. -/
theorem thm_sameHeight_later_orientedReading_le {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1)
    (hz : rZeroRadialPosition z.1 ≤ 1 / 2) (k : ℤ) :
    orientedReading w k ≤ orientedReading z k := by
  rw [thm_orientedReading_direct z hz k, thm_countedPlace_towerStateAt]
  exact thm_sameHeight_later_orientedReading_le_countedPlace hprec hH k

/-- Idem à tout étage `j ≤ k` du postérieur. -/
theorem thm_sameHeight_later_orientedReading_le_of_le {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1)
    (hz : rZeroRadialPosition z.1 ≤ 1 / 2) {j k : ℤ} (hjk : j ≤ k) :
    orientedReading w j ≤ orientedReading z k :=
  le_trans (thm_orientedReading_mono w hjk) (thm_sameHeight_later_orientedReading_le hprec hH hz k)

/-- Pour `β < 1/2`, le membre précède son miroir dans l'ordre de `Z⁺`. -/
theorem thm_mirror_precedes (z : TUpperNonTrivialZetaZero)
    (hβ : rZeroRadialPosition z.1 < 1 / 2) :
    PZeroMemberPrecedes z.1 (zUpperMirrorZero z).1 := by
  rw [thm_zeroMemberPrecedes_iff_height_radial_lex]
  right
  refine ⟨(thm_mirror_height_eq z).symm, ?_⟩
  exact lt_trans hβ (thm_mirror_radial_gt z hβ)

/-- Pour `β > 1/2`, le miroir précède le membre. -/
theorem thm_mirror_precedes' (z : TUpperNonTrivialZetaZero)
    (hβ : 1 / 2 < rZeroRadialPosition z.1) :
    PZeroMemberPrecedes (zUpperMirrorZero z).1 z.1 := by
  rw [thm_zeroMemberPrecedes_iff_height_radial_lex]
  right
  refine ⟨thm_mirror_height_eq z, ?_⟩
  exact lt_trans (thm_mirror_radial_lt z hβ) hβ

/-- **Vraie paire miroir, `β < 1/2`** : à tout étage commun, le miroir (postérieur, sens
inversé) lit au plus ce que lit le membre (antérieur, sens direct). -/
theorem thm_offMirror_orientedReading_le (z : TUpperNonTrivialZetaZero)
    (hβ : rZeroRadialPosition z.1 < 1 / 2) {j k : ℤ} (hjk : j ≤ k) :
    orientedReading (zUpperMirrorZero z) j ≤ orientedReading z k :=
  thm_sameHeight_later_orientedReading_le_of_le (thm_mirror_precedes z hβ)
    (thm_mirror_height_eq z) hβ.le hjk

/-- **Vraie paire miroir, `β > 1/2`** : le membre (postérieur, sens inversé) lit au plus ce
que lit son miroir (antérieur, sens direct). -/
theorem thm_offMirror_orientedReading_le' (z : TUpperNonTrivialZetaZero)
    (hβ : 1 / 2 < rZeroRadialPosition z.1) {j k : ℤ} (hjk : j ≤ k) :
    orientedReading z j ≤ orientedReading (zUpperMirrorZero z) k :=
  thm_sameHeight_later_orientedReading_le_of_le (thm_mirror_precedes' z hβ)
    (thm_mirror_height_eq z).symm (thm_mirror_radial_lt z hβ).le hjk

/-- **Conservation OFF sur la vraie paire `(z, z*)`** : le déplacement disponible entre les
deux Tours, orientation comprise, n'atteint jamais l'événement premier suivant — le
postérieur des deux lit au plus ce que lit l'antérieur, à tout étage commun ou antérieur. -/
theorem thm_off_mirror_orientedReading_le (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1) {j k : ℤ} (hjk : j ≤ k) :
    (rZeroRadialPosition z.1 < 1 / 2 →
        orientedReading (zUpperMirrorZero z) j ≤ orientedReading z k) ∧
      (1 / 2 < rZeroRadialPosition z.1 →
        orientedReading z j ≤ orientedReading (zUpperMirrorZero z) k) ∧
      (rZeroRadialPosition z.1 < 1 / 2 ∨ 1 / 2 < rZeroRadialPosition z.1) :=
  ⟨fun hβ => thm_offMirror_orientedReading_le z hβ hjk,
    fun hβ => thm_offMirror_orientedReading_le' z hβ hjk, lt_or_gt_of_ne hOff⟩

/-! ## 4. Soudure par événements et portée exacte -/

/-- **Le rang de comptage de l'occurrence `M^Z = M` est l'index zéro-source plus un** :
`π(Occ_MZ z) = π(p(n(z))) = n(z) + 1`. -/
theorem thm_edgeRank_occurrence (z : TUpperNonTrivialZetaZero) :
    nEdgePrimeRank (memberMZOccurrence z : ℝ) = nZeroSourceIndex z.1 + 1 := by
  have hInf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  rw [thm_memberOccurrence_eq_primeAtRank]
  unfold nEdgePrimeRank fnPrimeAtRank
  rw [Nat.floor_natCast, Nat.count_succ, Nat.count_nth_of_infinite hInf,
    if_pos (Nat.nth_mem_of_infinite hInf _)]

/-- **Route (1)+(2)+(3) composée avec l'aval** sur une paire consécutive de même hauteur
dont l'antérieur est en sens direct : si la lecture orientée des deux cellules effectives
est soudée à l'événement `M^Z` de chaque membre, et si l'étage du postérieur ne dépasse
pas celui de l'antérieur, alors `False` — dans tous les cas (singleton ou pluriel). -/
theorem thm_oriented_weld_sameStage_false {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1)
    (hz : rZeroRadialPosition z.1 ≤ 1 / 2) {j k : ℤ} (hjk : j ≤ k)
    (hwz : orientedReading z k = nEdgePrimeRank (memberMZOccurrence z : ℝ))
    (hww : orientedReading w j = nEdgePrimeRank (memberMZOccurrence w : ℝ)) : False := by
  have h := thm_sameHeight_later_orientedReading_le_of_le hc.1 hH hz hjk
  rw [hwz, hww, thm_edgeRank_occurrence, thm_edgeRank_occurrence,
    thm_zeroSourceIndex_succ_of_consecutive z.2 hc] at h
  omega

/-- L'index zéro-source est strictement croissant le long de l'ordre de `Z⁺`. -/
theorem thm_zeroSourceIndex_lt_of_precedes {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) : nZeroSourceIndex z.1 < nZeroSourceIndex w.1 := by
  rw [← thm_P1_eventIndex_eq_zeroSourceIndex, ← thm_P1_eventIndex_eq_zeroSourceIndex]
  exact thm_P1_eventIndex_strictMono ((thm_P0_lt_iff_precedes z w).mpr hprec)

/-- **Collision sur la vraie paire `(z, z*)`** : soudure des deux lectures orientées à
`Occ_MZ z`, `Occ_MZ z*` à un étage commun (ou antérieur pour le postérieur) `⇒ False`. Les
deux lectures contradictoires portent sur les occurrences `M^Z = M` des deux mêmes membres
`z`, `z*`. Aucune consécutivité n'est requise : `n(antérieur) < n(postérieur)` suffit. -/
theorem thm_off_mirror_weld_false (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1) {j k : ℤ} (hjk : j ≤ k)
    (hwz : rZeroRadialPosition z.1 < 1 / 2 →
      orientedReading z k = nEdgePrimeRank (memberMZOccurrence z : ℝ) ∧
      orientedReading (zUpperMirrorZero z) j =
        nEdgePrimeRank (memberMZOccurrence (zUpperMirrorZero z) : ℝ))
    (hwz' : 1 / 2 < rZeroRadialPosition z.1 →
      orientedReading z j = nEdgePrimeRank (memberMZOccurrence z : ℝ) ∧
      orientedReading (zUpperMirrorZero z) k =
        nEdgePrimeRank (memberMZOccurrence (zUpperMirrorZero z) : ℝ)) : False := by
  rcases lt_or_gt_of_ne hOff with hβ | hβ
  · obtain ⟨h1, h2⟩ := hwz hβ
    have h := thm_offMirror_orientedReading_le z hβ hjk
    have hn := thm_zeroSourceIndex_lt_of_precedes (thm_mirror_precedes z hβ)
    rw [h1, h2, thm_edgeRank_occurrence, thm_edgeRank_occurrence] at h
    omega
  · obtain ⟨h1, h2⟩ := hwz' hβ
    have h := thm_offMirror_orientedReading_le' z hβ hjk
    have hn := thm_zeroSourceIndex_lt_of_precedes (thm_mirror_precedes' z hβ)
    rw [h1, h2, thm_edgeRank_occurrence, thm_edgeRank_occurrence] at h
    omega

/-- **Portée exacte de la route.** Sous tout sélecteur d'étage `g` (géométrique ou non)
dont la lecture orientée est soudée à l'événement `M^Z` de chaque membre, OFF force l'étage
du postérieur de la paire `(z, z*)` **strictement au-delà** de celui de l'antérieur. Le
résidu de la route est donc exactement : l'étage effectif du postérieur (objet S7) ; toute
production géométrique de cet étage qui ne dépasse pas celui de l'antérieur ferme `False`
par `thm_off_mirror_weld_false`. -/
theorem thm_oriented_route_scope (g : TUpperNonTrivialZetaZero → ℤ)
    (hweld : ∀ z, orientedReading z (g z) = nEdgePrimeRank (memberMZOccurrence z : ℝ))
    (z : TUpperNonTrivialZetaZero) (hOff : PIsOffCriticalLine z.1) :
    (rZeroRadialPosition z.1 < 1 / 2 → g z < g (zUpperMirrorZero z)) ∧
      (1 / 2 < rZeroRadialPosition z.1 → g (zUpperMirrorZero z) < g z) := by
  constructor
  · intro hβ
    by_contra hle
    exact thm_off_mirror_weld_false z hOff (not_lt.mp hle)
      (fun _ => ⟨hweld z, hweld _⟩) (fun h => absurd hβ (not_lt.mpr h.le))
  · intro hβ
    by_contra hle
    exact thm_off_mirror_weld_false z hOff (not_lt.mp hle)
      (fun h => absurd hβ (not_lt.mpr h.le)) (fun _ => ⟨hweld z, hweld _⟩)

end RHV5Fresh
