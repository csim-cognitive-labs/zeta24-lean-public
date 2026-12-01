/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Event.TowerReading
import RHV5Fresh.Prime.HeightEventPrimeGap

/-!
# P4 — Tour/contacts → fibre → hauteur : ce que la fibre et la hauteur lisent de EV

Socle amont (P0–P3) : `EV(z) = sCanonicalEvent z = Set.Iio z`, `index_EV = nEventIndex`,
la Tour conserve `(β,T)` donc EV (`Event/TowerReading.lean`).

Maître sémantique §1 « La fibre de hauteur organise les membres authentiques à hauteur
commune. Elle n'est pas une nouvelle grammaire » ; S3 « la Tour propre, la fibre, les
contacts/cellules … sont des lectures ou des transporteurs du même EV canonique » ;
math §1 `F(T) = { w ∈ Z⁺ : T(w) = T }`.

**Quatre objets, jamais confondus :**

| objet | Lean | nature |
|---|---|---|
| événement canonique complet | `sCanonicalEvent z` | position de `z` dans la grammaire Z⁺ |
| index membre de EV | `nEventIndex (sCanonicalEvent z)` (= `n(z)`) | cardinal de EV |
| nœud de hauteur | `heightEventOf z` (= `⟨T(z), _⟩`) | **observable** de EV : la seule coordonnée `T` |
| index de hauteur | `nZeroHeightEventIndex (heightEventOf z)` (= `h(z)`) | cardinal des hauteurs habitées `< T(z)` |

**Verdicts par théorème (test central P4) :**

* T1 (P3) transporte une information qui **détermine** EV : `(β,T)`.
* T2 (`stateHeightNode`) transporte **une observable** de EV : `T` seul. EV détermine le nœud
  (`thm_P4_event_determines_heightNode`) ; le nœud détermine EV **exactement quand la fibre
  est un singleton** (`thm_P4_heightNode_determines_event_iff_fibre_singleton`) ; le nœud
  **plus la position dans la fibre** détermine EV (`thm_P4_heightNode_fibrePosition_determine_event`).
* T6 (fibre ↔ nœud) transporte la même observable `T` dans les deux sens : ni plus, ni moins.
* `h(z)` est une lecture cardinale de EV (`thm_P4_heightIndex_reads_event`) qui ne dépend de
  `z` que par `T(z)` (`thm_P4_heightIndex_eq_iff_sameHeight`) : elle ne détermine EV que si la
  fibre est un singleton.
* `index_EV(z) = h(z) + d(z)` (`thm_P4_eventIndex_eq_heightIndex_add_fibreLater`), où
  `d(z)` compte, dans `succ_z(EV z)`, les membres qui ne sont pas le premier de leur fibre
  (`thm_P4_fibreLaterCount_reads_event`). Cette identité est une **décomposition de
  l'index**, pas SAME_EVENT : l'index détermine EV (`thm_P4_eventIndex_determines_event`),
  donc `h + d` reconstruit EV lui-même (`thm_P4_heightIndex_fibreLater_determine_event`).

Aucun premier, aucun OFF, aucun terminal, aucune hypothèse.
-/

namespace RHV5Fresh

open RHV3Lean

/-! ## 1. La fibre de hauteur et le nœud, comme observables de EV -/

/-- La fibre de hauteur `F(T)` (math §1) : les membres authentiques de hauteur `T`. -/
def sHeightFibre (T : ℝ) : Set TUpperNonTrivialZetaZero := {w | rZeroHeight w.1 = T}

theorem thm_P4_mem_own_fibre (z : TUpperNonTrivialZetaZero) :
    z ∈ sHeightFibre (rZeroHeight z.1) := rfl

/-- Le nœud de hauteur d'un membre porte exactement `T(z)`. -/
theorem thm_P4_heightNode_height (z : TUpperNonTrivialZetaZero) :
    (heightEventOf z).height = rZeroHeight z.1 := rfl

/-- **Même nœud ⇔ même hauteur ⇔ même fibre.** Le nœud est l'observable `T`. -/
theorem thm_P4_heightNode_iff_sameHeight (z w : TUpperNonTrivialZetaZero) :
    heightEventOf w = heightEventOf z ↔ rZeroHeight w.1 = rZeroHeight z.1 :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem thm_P4_heightNode_iff_sameFibre (z w : TUpperNonTrivialZetaZero) :
    heightEventOf w = heightEventOf z ↔ w ∈ sHeightFibre (rZeroHeight z.1) :=
  thm_P4_heightNode_iff_sameHeight z w

/-- **EV détermine le nœud** : le nœud est une lecture de l'événement canonique. -/
theorem thm_P4_event_determines_heightNode {z w : TUpperNonTrivialZetaZero}
    (h : sCanonicalEvent w = sCanonicalEvent z) : heightEventOf w = heightEventOf z := by
  rw [thm_P1_event_determines_member h]

/-- **Le nœud détermine EV exactement quand la fibre est un singleton.** Ce n'est ni
affirmé ni nié en général : c'est le contenu exact du transport T2. -/
theorem thm_P4_heightNode_determines_event_iff_fibre_singleton (z : TUpperNonTrivialZetaZero) :
    (∀ w : TUpperNonTrivialZetaZero,
        heightEventOf w = heightEventOf z → sCanonicalEvent w = sCanonicalEvent z) ↔
      sHeightFibre (rZeroHeight z.1) = {z} := by
  constructor
  · intro h
    ext w
    constructor
    · intro hw
      exact thm_P1_event_determines_member (h w ((thm_P4_heightNode_iff_sameFibre z w).mpr hw))
    · rintro rfl
      exact thm_P4_mem_own_fibre w
  · intro h w hw
    have hw' : w ∈ sHeightFibre (rZeroHeight z.1) := (thm_P4_heightNode_iff_sameFibre z w).mp hw
    rw [h] at hw'
    rw [Set.mem_singleton_iff.mp hw']

/-! ## 2. Position dans la fibre : nœud + position déterminent EV -/

/-- La position de `z` dans sa fibre : les membres de `EV(z)` qui partagent sa hauteur. -/
noncomputable def nFibrePosition (z : TUpperNonTrivialZetaZero) : ℕ :=
  (sCanonicalEvent z ∩ sHeightFibre (rZeroHeight z.1)).ncard

theorem thm_P4_fibrePosition_finite (z : TUpperNonTrivialZetaZero) :
    (sCanonicalEvent z ∩ sHeightFibre (rZeroHeight z.1)).Finite :=
  (thm_P1_event_finite z).inter_of_left _

/-- Dans une même fibre, la position est strictement croissante avec l'ordre canonique. -/
theorem thm_P4_fibrePosition_strictMono {w z : TUpperNonTrivialZetaZero}
    (hH : rZeroHeight w.1 = rZeroHeight z.1) (hwz : w < z) :
    nFibrePosition w < nFibrePosition z := by
  unfold nFibrePosition
  rw [hH]
  apply Set.ncard_lt_ncard _ (thm_P4_fibrePosition_finite z)
  refine ⟨fun u hu => ⟨lt_trans hu.1 hwz, hu.2⟩, fun hsub => ?_⟩
  have : w ∈ sCanonicalEvent w ∩ sHeightFibre (rZeroHeight z.1) :=
    hsub ⟨hwz, hH⟩
  exact thm_P1_member_not_mem_own_event w this.1

/-- **Nœud + position dans la fibre déterminent EV.** -/
theorem thm_P4_heightNode_fibrePosition_determine_event {z w : TUpperNonTrivialZetaZero}
    (hN : heightEventOf w = heightEventOf z) (hP : nFibrePosition w = nFibrePosition z) :
    sCanonicalEvent w = sCanonicalEvent z := by
  have hH := (thm_P4_heightNode_iff_sameHeight z w).mp hN
  rcases lt_trichotomy w z with hwz | rfl | hzw
  · exact absurd hP (ne_of_lt (thm_P4_fibrePosition_strictMono hH hwz))
  · rfl
  · exact absurd hP.symm (ne_of_lt (thm_P4_fibrePosition_strictMono hH.symm hzw))

/-! ## 3. L'index de hauteur `h(z)` : ce qu'il lit de EV -/

/-- Les hauteurs habitées sous le nœud de `z` sont les hauteurs des membres de `EV(z)`,
privées de `T(z)`. -/
theorem thm_P4_heightsBelow_eq_event_heights (z : TUpperNonTrivialZetaZero) :
    sZeroHeightsBelow (heightEventOf z) =
      (fun w : TUpperNonTrivialZetaZero => rZeroHeight w.1) '' sCanonicalEvent z \
        {rZeroHeight z.1} := by
  ext T
  constructor
  · rintro ⟨⟨w, hwT⟩, hlt⟩
    refine ⟨⟨w, ?_, hwT⟩, ?_⟩
    · change w < z
      rw [thm_P0_lt_iff_height_radial_lex]
      left; rw [hwT]; exact hlt
    · simp only [Set.mem_singleton_iff]
      exact ne_of_lt hlt
  · rintro ⟨⟨w, hwz, rfl⟩, hne⟩
    simp only [Set.mem_singleton_iff] at hne
    refine ⟨⟨w, rfl⟩, ?_⟩
    have := (thm_P0_lt_iff_height_radial_lex w z).mp hwz
    rcases this with h | h
    · exact h
    · exact absurd h.1 hne

/-- **`h(z)` lit de EV le nombre de hauteurs distinctes de ses membres, hors `T(z)`.** -/
theorem thm_P4_heightIndex_reads_event (z : TUpperNonTrivialZetaZero) :
    nZeroHeightEventIndex (heightEventOf z) =
      ((fun w : TUpperNonTrivialZetaZero => rZeroHeight w.1) '' sCanonicalEvent z \
        {rZeroHeight z.1}).ncard := by
  unfold nZeroHeightEventIndex
  rw [← Set.ncard_eq_toFinset_card _ (thm_zeroHeightsBelow_finite _),
    thm_P4_heightsBelow_eq_event_heights]

/-- EV détermine `h`. -/
theorem thm_P4_event_determines_heightIndex {z w : TUpperNonTrivialZetaZero}
    (h : sCanonicalEvent w = sCanonicalEvent z) :
    nZeroHeightEventIndex (heightEventOf w) = nZeroHeightEventIndex (heightEventOf z) := by
  rw [thm_P1_event_determines_member h]

/-- `h` est croissante le long de la grammaire (les hauteurs habitées sous `T(a)` le sont
sous `T(b)`). -/
theorem thm_P4_heightIndex_mono {a b : TUpperNonTrivialZetaZero} (hab : a ≤ b) :
    nZeroHeightEventIndex (heightEventOf a) ≤ nZeroHeightEventIndex (heightEventOf b) := by
  unfold nZeroHeightEventIndex
  apply Finset.card_le_card
  rw [Set.Finite.toFinset_subset_toFinset]
  intro T hT
  refine ⟨hT.1, lt_of_lt_of_le hT.2 ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact thm_P0_height_mono hlt

/-- Si `T(a) < T(b)`, alors `h(a) < h(b)` : `T(a)` est une hauteur habitée sous `T(b)`,
absente sous `T(a)`. -/
theorem thm_P4_heightIndex_lt_of_height_lt {a b : TUpperNonTrivialZetaZero}
    (hH : rZeroHeight a.1 < rZeroHeight b.1) :
    nZeroHeightEventIndex (heightEventOf a) < nZeroHeightEventIndex (heightEventOf b) := by
  unfold nZeroHeightEventIndex
  apply Finset.card_lt_card
  rw [Set.Finite.toFinset_ssubset_toFinset]
  refine ⟨fun T hT => ⟨hT.1, lt_trans hT.2 hH⟩, fun hsub => ?_⟩
  have hmem : rZeroHeight a.1 ∈ sZeroHeightsBelow (heightEventOf b) := ⟨⟨a, rfl⟩, hH⟩
  exact lt_irrefl _ (hsub hmem).2

/-- **`h` ne dépend de `z` que par `T(z)`** : `h(w) = h(z) ⇔ T(w) = T(z)`. -/
theorem thm_P4_heightIndex_eq_iff_sameHeight (z w : TUpperNonTrivialZetaZero) :
    nZeroHeightEventIndex (heightEventOf w) = nZeroHeightEventIndex (heightEventOf z) ↔
      rZeroHeight w.1 = rZeroHeight z.1 := by
  constructor
  · intro h
    rcases lt_trichotomy (rZeroHeight w.1) (rZeroHeight z.1) with hlt | heq | hgt
    · exact absurd h (ne_of_lt (thm_P4_heightIndex_lt_of_height_lt hlt))
    · exact heq
    · exact absurd h.symm (ne_of_lt (thm_P4_heightIndex_lt_of_height_lt hgt))
  · intro h
    rw [(thm_P4_heightNode_iff_sameHeight z w).mpr h]

/-- **`h` détermine EV exactement quand la fibre est un singleton** — comme le nœud. -/
theorem thm_P4_heightIndex_determines_event_iff_fibre_singleton (z : TUpperNonTrivialZetaZero) :
    (∀ w : TUpperNonTrivialZetaZero,
        nZeroHeightEventIndex (heightEventOf w) = nZeroHeightEventIndex (heightEventOf z) →
          sCanonicalEvent w = sCanonicalEvent z) ↔
      sHeightFibre (rZeroHeight z.1) = {z} := by
  rw [← thm_P4_heightNode_determines_event_iff_fibre_singleton]
  constructor
  · intro h w hw
    exact h w (by rw [hw])
  · intro h w hw
    exact h w ((thm_P4_heightNode_iff_sameHeight z w).mpr
      ((thm_P4_heightIndex_eq_iff_sameHeight z w).mp hw))

/-- `h(z) ≤ index_EV(z)` : les hauteurs habitées sous `T(z)` s'injectent dans `EV(z)`. -/
theorem thm_P4_heightIndex_le_eventIndex (z : TUpperNonTrivialZetaZero) :
    nZeroHeightEventIndex (heightEventOf z) ≤ nEventIndex (sCanonicalEvent z) := by
  rw [thm_P4_heightIndex_reads_event, nEventIndex]
  calc ((fun w : TUpperNonTrivialZetaZero => rZeroHeight w.1) '' sCanonicalEvent z \
          {rZeroHeight z.1}).ncard
      ≤ ((fun w : TUpperNonTrivialZetaZero => rZeroHeight w.1) '' sCanonicalEvent z).ncard :=
        Set.ncard_le_ncard Set.sdiff_subset ((thm_P1_event_finite z).image _)
    _ ≤ (sCanonicalEvent z).ncard := Set.ncard_image_le (thm_P1_event_finite z)

/-- **Dichotomie sur un couple consécutif** : la hauteur change et `h` avance de un, ou la
hauteur est conservée et le nœud est le même. Aucun état de chaîne n'est requis. -/
theorem thm_P4_consecutive_height_dichotomy {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1) :
    (rZeroHeight a.1 < rZeroHeight b.1 ∧
        nZeroHeightEventIndex (heightEventOf b) = nZeroHeightEventIndex (heightEventOf a) + 1) ∨
      (rZeroHeight b.1 = rZeroHeight a.1 ∧ heightEventOf b = heightEventOf a) := by
  obtain ⟨hlt, hno⟩ := (thm_P0_consecutive_iff a b).mp hab
  rcases (thm_P0_lt_iff_height_radial_lex a b).mp hlt with hH | ⟨hH, _⟩
  · left
    refine ⟨hH, ?_⟩
    let g : TZeroHeightGap :=
      { earlier := heightEventOf a
        later := heightEventOf b
        height_lt := hH
        consecutive := by
          rintro ⟨m, ham, hmb⟩
          obtain ⟨u, hu⟩ := m.2
          apply hno
          refine ⟨u, ?_, ?_⟩
          · rw [thm_P0_lt_iff_height_radial_lex]; left; rw [hu]; exact ham
          · rw [thm_P0_lt_iff_height_radial_lex]; left; rw [hu]; exact hmb }
    exact thm_consecutiveHeightEvents_index_succ g
  · right
    exact ⟨hH.symm, (thm_P4_heightNode_iff_sameHeight a b).mpr hH.symm⟩

/-! ## 4. T2 / T6 sur un état de Tour : le nœud lu par la largeur de cellule -/

/-- **T2.** Nœud de hauteur lu sur un état propre par sa seule largeur de cellule
`π/(log C⁺ − log C⁻)`. Ce transport ne lit pas `β` : il transporte l'observable `T` de EV. -/
noncomputable def stateHeightNode {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) : THeightEvent :=
  ⟨S.rDecodedHeight, z, S.thm_decodedHeight_eq_zeroHeight.symm⟩

theorem thm_T2_stateHeightNode_eq_heightEvent {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    stateHeightNode S = heightEventOf z :=
  Subtype.ext S.thm_decodedHeight_eq_zeroHeight

/-- Deux états, de deux membres quelconques, de même largeur de cellule lisent le même
nœud : le transport contacts → fibre est aveugle à `β`. -/
theorem thm_T2_sameWidth_sameNode {z w : TUpperNonTrivialZetaZero}
    (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w)
    (hW : Real.log Sw.contactPlus - Real.log Sw.contactMinus =
      Real.log Sz.contactPlus - Real.log Sz.contactMinus) :
    stateHeightNode Sw = stateHeightNode Sz := by
  apply Subtype.ext
  change Sw.rDecodedHeight = Sz.rDecodedHeight
  unfold TTrueHarmonicTowerState.rDecodedHeight
  rw [hW]

/-- Même hauteur des membres ⇒ même nœud sur tout couple d'états. -/
theorem thm_T2_sameHeight_sameNode {z w : TUpperNonTrivialZetaZero}
    (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w)
    (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    stateHeightNode Sw = stateHeightNode Sz := by
  rw [thm_T2_stateHeightNode_eq_heightEvent, thm_T2_stateHeightNode_eq_heightEvent]
  exact (thm_P4_heightNode_iff_sameHeight z w).mpr hH

/-- **T6a.** Le nœud lu sur un état détermine la fibre. -/
theorem thm_T6_node_determines_fibre {z w : TUpperNonTrivialZetaZero}
    (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w)
    (hN : stateHeightNode Sw = stateHeightNode Sz) :
    rZeroHeight w.1 = rZeroHeight z.1 := by
  rw [thm_T2_stateHeightNode_eq_heightEvent, thm_T2_stateHeightNode_eq_heightEvent] at hN
  exact (thm_P4_heightNode_iff_sameHeight z w).mp hN

/-- **T6.** fibre ↔ nœud : la même observable `T`, dans les deux sens. -/
theorem thm_T6_fibre_iff_node {z w : TUpperNonTrivialZetaZero}
    (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w) :
    rZeroHeight w.1 = rZeroHeight z.1 ↔ stateHeightNode Sw = stateHeightNode Sz :=
  ⟨thm_T2_sameHeight_sameNode Sz Sw, thm_T6_node_determines_fibre Sz Sw⟩

/-- **T6b.** Le rang de la lecture hauteur ne dépasse jamais l'index membre. -/
theorem thm_T6_height_rank_le_member_rank (z : TUpperNonTrivialZetaZero) :
    nZeroHeightEventIndex (heightEventOf z) ≤ nZeroSourceIndex z.1 := by
  rw [← thm_P1_eventIndex_eq_zeroSourceIndex]
  exact thm_P4_heightIndex_le_eventIndex z

/-- **Verdict T2 sur un état** : ce que l'état transporte vers la fibre est exactement
l'observable `T` de EV — le nœud lu et `h` sont des fonctions de `T(z)` seul, et EV les
détermine ; ils ne déterminent EV qu'à fibre singleton. -/
theorem thm_P4_T2_transports_observable_only {z w : TUpperNonTrivialZetaZero}
    (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w) :
    (stateHeightNode Sw = stateHeightNode Sz ↔ rZeroHeight w.1 = rZeroHeight z.1) ∧
      (sCanonicalEvent w = sCanonicalEvent z → stateHeightNode Sw = stateHeightNode Sz) ∧
      ((stateHeightNode Sw = stateHeightNode Sz → sCanonicalEvent w = sCanonicalEvent z) ↔
        (rZeroHeight w.1 = rZeroHeight z.1 → w = z)) := by
  refine ⟨(thm_T6_fibre_iff_node Sz Sw).symm, fun h => ?_, ?_⟩
  · exact thm_T2_sameHeight_sameNode Sz Sw (by rw [thm_P1_event_determines_member h])
  · rw [← thm_T6_fibre_iff_node Sz Sw]
    constructor
    · intro h hH
      exact thm_P1_event_determines_member (h hH)
    · intro h hH
      rw [h hH]

/-! ## 5. Le défaut `d(z)` : membres qui ne sont pas le premier de leur fibre -/

/-- Les membres qui ne sont pas le premier de leur fibre : un membre strictement antérieur
partage leur hauteur (forme sur les vrais zéros, compatible avec les lectures RHV3). -/
def sFibreLaterMembers : Set TNonTrivialZetaZero :=
  {w | ∃ w' : TNonTrivialZetaZero, PZeroMemberPrecedes w' w ∧ rZeroHeight w' = rZeroHeight w}

/-- La même propriété lue sur Z⁺ : un membre antérieur dans la même fibre. -/
def PFibreLater (w : TUpperNonTrivialZetaZero) : Prop :=
  ∃ w' : TUpperNonTrivialZetaZero, w' < w ∧ rZeroHeight w'.1 = rZeroHeight w.1

theorem thm_P4_fibreLater_iff (w : TUpperNonTrivialZetaZero) :
    w.1 ∈ sFibreLaterMembers ↔ PFibreLater w := by
  constructor
  · rintro ⟨w', hw'w, hH⟩
    have hpos : 0 < rZeroHeight w' := by rw [hH]; exact w.2
    exact ⟨⟨w', hpos⟩, hw'w, hH⟩
  · rintro ⟨w', hw'w, hH⟩
    exact ⟨w'.1, hw'w, hH⟩

/-- `z` n'est pas le premier de sa fibre exactement quand sa position dans la fibre est
strictement positive. -/
theorem thm_P4_fibreLater_iff_fibrePosition_pos (z : TUpperNonTrivialZetaZero) :
    PFibreLater z ↔ 0 < nFibrePosition z := by
  unfold nFibrePosition
  rw [Set.ncard_pos (thm_P4_fibrePosition_finite z)]
  constructor
  · rintro ⟨w, hwz, hH⟩
    exact ⟨w, hwz, hH⟩
  · rintro ⟨w, hwz, hH⟩
    exact ⟨w, hwz, hH⟩

/-- Les membres jusqu'à `z` inclus qui ne sont pas le premier de leur fibre. -/
def sFibreLaterMembersUpTo (z : TUpperNonTrivialZetaZero) : Set TNonTrivialZetaZero :=
  (sUpperZerosBelow z.1 ∪ {z.1}) ∩ sFibreLaterMembers

theorem thm_fibreLaterMembersUpTo_finite (z : TUpperNonTrivialZetaZero) :
    (sFibreLaterMembersUpTo z).Finite :=
  (((thm_upperZerosBelow_finite z.1).union (Set.finite_singleton z.1)).inter_of_left _)

/-- Le défaut compté : `d(z)`. -/
noncomputable def nFibreLaterCount (z : TUpperNonTrivialZetaZero) : ℕ :=
  (sFibreLaterMembersUpTo z).ncard

/-- **`d(z)` lit de EV** : c'est le nombre de membres de `succ_z(EV z)` (l'événement
augmenté de `z`) qui ne sont pas le premier de leur fibre. -/
theorem thm_P4_fibreLaterCount_reads_event (z : TUpperNonTrivialZetaZero) :
    nFibreLaterCount z =
      (fnEventSucc z (sCanonicalEvent z) ∩ {w | PFibreLater w}).ncard := by
  unfold nFibreLaterCount sFibreLaterMembersUpTo
  have himg : (sUpperZerosBelow z.1 ∪ {z.1}) ∩ sFibreLaterMembers =
      fnMemberZero '' (fnEventSucc z (sCanonicalEvent z) ∩ {w | PFibreLater w}) := by
    ext w
    constructor
    · rintro ⟨hw, hD⟩
      have hpos : 0 < rZeroHeight w := by
        rcases hw with hw | hw
        · exact hw.1
        · rw [Set.mem_singleton_iff.mp hw]; exact z.2
      refine ⟨⟨w, hpos⟩, ⟨?_, (thm_P4_fibreLater_iff ⟨w, hpos⟩).mp hD⟩, rfl⟩
      rcases hw with hw | hw
      · exact Or.inr hw.2
      · exact Or.inl (Subtype.ext (Set.mem_singleton_iff.mp hw))
    · rintro ⟨u, ⟨hu, hD⟩, rfl⟩
      refine ⟨?_, (thm_P4_fibreLater_iff u).mpr hD⟩
      rcases hu with rfl | hu
      · exact Or.inr rfl
      · exact Or.inl ⟨u.2, hu⟩
  rw [himg, thm_fnMemberZero_injective.injOn.ncard_image]

/-! ## 6. Lemmes de la grammaire Z pour la décomposition de l'index -/

/-- Tout membre sous `z` a, dans sa fibre, un premier membre, lui aussi sous `z`. -/
theorem thm_exists_fibreFirst_below (z : TUpperNonTrivialZetaZero)
    {w : TNonTrivialZetaZero} (hw : w ∈ sUpperZerosBelow z.1) :
    ∃ w₀ ∈ sUpperZerosBelow z.1 \ sFibreLaterMembers, rZeroHeight w₀ = rZeroHeight w := by
  classical
  set F : Finset TNonTrivialZetaZero :=
    (thm_upperZerosBelow_finite z.1).toFinset.filter (fun v => rZeroHeight v = rZeroHeight w)
  have hwF : w ∈ F := by
    simp only [F, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨hw, trivial⟩
  obtain ⟨w₀, hw₀F, hmin⟩ := Finset.exists_min_image F fnZeroOrderKey ⟨w, hwF⟩
  simp only [F, Finset.mem_filter, Set.Finite.mem_toFinset] at hw₀F
  refine ⟨w₀, ⟨hw₀F.1, ?_⟩, hw₀F.2⟩
  rintro ⟨w', hw'w₀, hw'H⟩
  have hw'F : w' ∈ F := by
    simp only [F, Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨⟨?_, thm_zeroMemberPrecedes_transitive hw'w₀ hw₀F.1.2⟩, hw'H.trans hw₀F.2⟩
    rw [hw'H]; exact hw₀F.1.1
  exact absurd hw'w₀ (not_lt.mpr (hmin w' hw'F))

/-- La hauteur est injective sur les premiers membres de fibre. -/
theorem thm_fibreFirst_height_injOn :
    Set.InjOn rZeroHeight sFibreLaterMembersᶜ := by
  intro u hu v hv hH
  by_contra hne
  rcases thm_distinctZeroMembers_comparable hne with huv | hvu
  · exact hv ⟨u, huv, hH⟩
  · exact hu ⟨v, hvu, hH.symm⟩

/-- Les hauteurs des membres sous `z` sont les hauteurs de leurs premiers membres. -/
theorem thm_heights_below_eq_heights_of_fibreFirst (z : TUpperNonTrivialZetaZero) :
    rZeroHeight '' sUpperZerosBelow z.1 =
      rZeroHeight '' (sUpperZerosBelow z.1 \ sFibreLaterMembers) := by
  apply Set.Subset.antisymm
  · rintro T ⟨w, hw, rfl⟩
    obtain ⟨w₀, hw₀, hH⟩ := thm_exists_fibreFirst_below z hw
    exact ⟨w₀, hw₀, hH⟩
  · exact Set.image_mono Set.sdiff_subset

/-- Les hauteurs habitées sous le nœud de `z` sont les hauteurs des membres sous `z`,
privées de la hauteur de `z` (forme RHV3 de `thm_P4_heightsBelow_eq_event_heights`). -/
theorem thm_heightsBelow_eq_image_diff (z : TUpperNonTrivialZetaZero) :
    sZeroHeightsBelow (heightEventOf z) =
      rZeroHeight '' sUpperZerosBelow z.1 \ {rZeroHeight z.1} := by
  rw [thm_P4_heightsBelow_eq_event_heights, ← thm_P0_image_Iio, Set.image_image]
  rfl

/-- La hauteur de `z` est portée par un membre sous `z` exactement quand `z` n'est pas le
premier membre de sa fibre. -/
theorem thm_height_mem_image_iff_fibreLater (z : TUpperNonTrivialZetaZero) :
    rZeroHeight z.1 ∈ rZeroHeight '' sUpperZerosBelow z.1 ↔ z.1 ∈ sFibreLaterMembers := by
  constructor
  · rintro ⟨w, ⟨_, hwz⟩, hH⟩
    exact ⟨w, hwz, hH⟩
  · rintro ⟨w, hwz, hH⟩
    refine ⟨w, ⟨?_, hwz⟩, hH⟩
    rw [hH]; exact z.2

/-! ## 7. Décomposition de l'index : `index_EV(z) = h(z) + d(z)` -/

/-- **Décomposition de l'index membre** (forme `n`) : `n(z) = h(z) + d(z)`. Aucune
hypothèse. C'est une identité entre trois cardinaux de la grammaire Z, pas SAME_EVENT. -/
theorem thm_P4_zeroSourceIndex_eq_heightIndex_add_fibreLater (z : TUpperNonTrivialZetaZero) :
    nZeroSourceIndex z.1 = nZeroHeightEventIndex (heightEventOf z) + nFibreLaterCount z := by
  classical
  set B := sUpperZerosBelow z.1 with hB
  have hBfin : B.Finite := thm_upperZerosBelow_finite z.1
  have hzB : z.1 ∉ B := fun h => thm_zeroMemberPrecedes_irreflexive z.1 h.2
  -- n(z) = |B ∩ D| + |B \ D|
  have hn : nZeroSourceIndex z.1 =
      (B ∩ sFibreLaterMembers).ncard + (B \ sFibreLaterMembers).ncard := by
    unfold nZeroSourceIndex
    rw [← Set.ncard_eq_toFinset_card _ hBfin, ← Set.ncard_union_eq
      (Set.disjoint_left.mpr fun x (hx : x ∈ B ∩ sFibreLaterMembers)
        (hx' : x ∈ B \ sFibreLaterMembers) => hx'.2 hx.2)
      (hBfin.inter_of_left _) hBfin.sdiff,
      Set.inter_union_sdiff]
  -- |B \ D| = |T '' B|
  have hI : (rZeroHeight '' B).ncard = (B \ sFibreLaterMembers).ncard := by
    rw [thm_heights_below_eq_heights_of_fibreFirst]
    exact (thm_fibreFirst_height_injOn.mono
      (fun x (hx : x ∈ B \ sFibreLaterMembers) => hx.2)).ncard_image
  -- h(z) = |T '' B \ {T z}|
  have hh : nZeroHeightEventIndex (heightEventOf z) =
      (rZeroHeight '' B \ {rZeroHeight z.1}).ncard := by
    unfold nZeroHeightEventIndex
    rw [← Set.ncard_eq_toFinset_card _ (thm_zeroHeightsBelow_finite _),
      thm_heightsBelow_eq_image_diff]
  -- d(z) = |B ∩ D| + [z ∈ D]
  have hd : nFibreLaterCount z =
      (B ∩ sFibreLaterMembers).ncard + ({z.1} ∩ sFibreLaterMembers).ncard := by
    unfold nFibreLaterCount sFibreLaterMembersUpTo
    rw [Set.union_inter_distrib_right, Set.ncard_union_eq
      (Set.disjoint_left.mpr fun x hx hx' => hzB (by rw [← hx'.1]; exact hx.1))
      (hBfin.inter_of_left _) ((Set.finite_singleton _).inter_of_left _)]
  have hImFin : (rZeroHeight '' B).Finite := hBfin.image _
  rw [hn, hh, hd, ← hI]
  by_cases hzD : z.1 ∈ sFibreLaterMembers
  · have hmem : rZeroHeight z.1 ∈ rZeroHeight '' B :=
      (thm_height_mem_image_iff_fibreLater z).mpr hzD
    have hsing : ({z.1} ∩ sFibreLaterMembers) = {z.1} :=
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hzD)
    rw [hsing, Set.ncard_singleton, ← Set.ncard_sdiff_singleton_add_one hmem hImFin]
    ring
  · have hnmem : rZeroHeight z.1 ∉ rZeroHeight '' B :=
      fun h => hzD ((thm_height_mem_image_iff_fibreLater z).mp h)
    have hsing : ({z.1} ∩ sFibreLaterMembers) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x ⟨hx, hx'⟩ =>
        hzD (by rw [← Set.mem_singleton_iff.mp hx]; exact hx')
    rw [hsing, Set.ncard_empty, Set.sdiff_singleton_eq_self hnmem]
    ring

/-- **Décomposition de l'index de EV** : `index_EV(z) = h(z) + d(z)`. -/
theorem thm_P4_eventIndex_eq_heightIndex_add_fibreLater (z : TUpperNonTrivialZetaZero) :
    nEventIndex (sCanonicalEvent z) =
      nZeroHeightEventIndex (heightEventOf z) + nFibreLaterCount z := by
  rw [thm_P1_eventIndex_eq_zeroSourceIndex]
  exact thm_P4_zeroSourceIndex_eq_heightIndex_add_fibreLater z

/-- `z` est compté dans `d(z)` exactement quand un membre antérieur partage sa hauteur. -/
theorem thm_fibreLater_mem_upTo_self (z : TUpperNonTrivialZetaZero) :
    z.1 ∈ sFibreLaterMembersUpTo z ↔ z.1 ∈ sFibreLaterMembers :=
  ⟨fun h => h.2, fun h => ⟨Or.inr rfl, h⟩⟩

/-- Le membre postérieur d'une fibre a un défaut strictement positif. -/
theorem thm_fibreLaterCount_pos_of_fibreLater (z : TUpperNonTrivialZetaZero)
    (hz : z.1 ∈ sFibreLaterMembers) : 0 < nFibreLaterCount z :=
  Set.ncard_pos (thm_fibreLaterMembersUpTo_finite z) |>.mpr
    ⟨z.1, (thm_fibreLater_mem_upTo_self z).mpr hz⟩

/-- Sur un couple consécutif, `d` avance de un exactement quand la hauteur est conservée
et reste fixe sinon (dérivé de P2 et de la dichotomie hauteur, sans état de chaîne). -/
theorem thm_P4_fibreLaterCount_consecutive {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1) :
    nFibreLaterCount b = nFibreLaterCount a +
      (if rZeroHeight b.1 = rZeroHeight a.1 then 1 else 0) := by
  have hn := thm_P2_consecutive_eventIndex_succ hab
  have ha := thm_P4_eventIndex_eq_heightIndex_add_fibreLater a
  have hb := thm_P4_eventIndex_eq_heightIndex_add_fibreLater b
  rcases thm_P4_consecutive_height_dichotomy hab with ⟨hLt, hSucc⟩ | ⟨hH, hNode⟩
  · rw [if_neg hLt.ne']
    omega
  · rw [if_pos hH]
    have hh : nZeroHeightEventIndex (heightEventOf b) =
        nZeroHeightEventIndex (heightEventOf a) := congrArg nZeroHeightEventIndex hNode
    omega

/-! ## 8. L'index détermine EV : `h + d` reconstruit EV lui-même -/

/-- **L'index de EV détermine EV** (grammaire linéaire : deux sections initiales de même
cardinal sont égales). Produit depuis P0–P1 seuls. -/
theorem thm_P4_eventIndex_determines_event {a b : TUpperNonTrivialZetaZero}
    (h : nEventIndex (sCanonicalEvent a) = nEventIndex (sCanonicalEvent b)) :
    sCanonicalEvent a = sCanonicalEvent b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact absurd h (ne_of_lt (thm_P1_eventIndex_strictMono hab))
  · rfl
  · exact absurd h.symm (ne_of_lt (thm_P1_eventIndex_strictMono hba))

theorem thm_P4_eventIndex_determines_member {a b : TUpperNonTrivialZetaZero}
    (h : nEventIndex (sCanonicalEvent a) = nEventIndex (sCanonicalEvent b)) : a = b :=
  thm_P1_event_determines_member (thm_P4_eventIndex_determines_event h)

/-- **`h + d` reconstruit EV lui-même**, et non seulement son index. -/
theorem thm_P4_heightIndex_fibreLater_determine_event {a b : TUpperNonTrivialZetaZero}
    (h : nZeroHeightEventIndex (heightEventOf a) + nFibreLaterCount a =
      nZeroHeightEventIndex (heightEventOf b) + nFibreLaterCount b) :
    sCanonicalEvent a = sCanonicalEvent b := by
  apply thm_P4_eventIndex_determines_event
  rw [thm_P4_eventIndex_eq_heightIndex_add_fibreLater,
    thm_P4_eventIndex_eq_heightIndex_add_fibreLater]
  exact h

/-- **Lecture pré-OFF de la décomposition** : `d(z) = 0` ⇔ aucun membre jusqu'à `z` n'est un
membre postérieur de sa fibre ; alors `index_EV(z) = h(z)`. Ce n'est pas une hypothèse :
c'est la lecture du cas `d = 0`. -/
theorem thm_P4_eventIndex_eq_heightIndex_of_noFibreLater (z : TUpperNonTrivialZetaZero)
    (hd : nFibreLaterCount z = 0) :
    nEventIndex (sCanonicalEvent z) = nZeroHeightEventIndex (heightEventOf z) := by
  rw [thm_P4_eventIndex_eq_heightIndex_add_fibreLater, hd, Nat.add_zero]

/-- Réciproquement, `index_EV(z) = h(z)` force `d(z) = 0`. -/
theorem thm_P4_noFibreLater_of_eventIndex_eq_heightIndex (z : TUpperNonTrivialZetaZero)
    (h : nEventIndex (sCanonicalEvent z) = nZeroHeightEventIndex (heightEventOf z)) :
    nFibreLaterCount z = 0 := by
  have := thm_P4_eventIndex_eq_heightIndex_add_fibreLater z
  omega

end RHV5Fresh
