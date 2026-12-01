/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV3Lean.Objects.MemberZeroSourceOccurrence

/-!
# Socle P0–P2 — vrai zéro → membre → (β,T) → ordre canonique → EV → progression

Reconstruction du début de la démonstration, exclusivement depuis les maîtres
sémantique (S1–S2) et mathématique (§1, §5). Aucune Tour, aucune fibre, aucun OFF,
aucun premier, aucun terminal n'entre dans ce fichier.

## P0 — objets et ordre initiaux (S1 ; math §1)

```
vrai zéro non trivial  (riemannZeta ρ = 0, 0 < Re ρ < 1)     TNonTrivialZetaZero
→ membre authentique   (Im ρ > 0, Z⁺)                        TUpperNonTrivialZetaZero
→ (β,T) = (Re ρ, Im ρ)  projections du support                rZeroRadialPosition, rZeroHeight
→ ordre canonique       lexicographique (T puis β)            instance LinearOrder sur Z⁺
```

## P1 — événement grammatical canonique EV (S2 ; math §1, §5)

S2 : deux membres successifs « déterminent un seul et même événement grammatical
canonique EV, lu ensuite par les différentes représentations ». Math §1 : l'index d'un
membre est `n(z) = #{w ∈ Z⁺ : w < z}`. Math §5 : `Consecutive_Z(a,b) ⇒ n(b) = n(a)+1
⇒ E(b) = E(a)+1`, puis `E(a) ↦ p_{n(a)}`.

L'événement est donc l'objet de la grammaire Z dont `n` est l'index : la **position de
`z` dans la grammaire ordonnée**, c'est-à-dire le segment initial des membres déjà
traversés, `EV(z) = {w ∈ Z⁺ : w < z}`. Son successeur est l'adjonction du membre que
la grammaire vient de traverser ; son index est son cardinal. Aucun wrapper
(`nZeroSourceIndex`, hauteur, comptage, occurrence première) n'est *choisi* comme
événement : `nZeroSourceIndex` est démontré être la lecture d'index de EV
(`thm_P1_eventIndex_eq_zeroSourceIndex`), conformément à math §1.

## P2 — progression (S2)

`Consecutive_Z(a,b) ⟹ EV(b) = succ(EV(a))` et `index_EV(b) = index_EV(a) + 1`,
démontrées depuis P0 et P1 seulement.
-/

namespace RHV5Fresh

open RHV3Lean

/-! ## P0 — vrai zéro → membre authentique → (β,T) -/

/-- **S1.** Un membre authentique est un vrai zéro non trivial de zêta de hauteur
strictement positive : ses quatre faits constitutifs sont des projections du support,
jamais des hypothèses. -/
theorem thm_P0_member_is_true_zero (z : TUpperNonTrivialZetaZero) :
    riemannZeta (cZeroSupport z.1) = 0 ∧
      0 < rZeroRadialPosition z.1 ∧ rZeroRadialPosition z.1 < 1 ∧
        0 < rZeroHeight z.1 :=
  ⟨z.1.2.1, z.1.2.2.1, z.1.2.2.2, z.2⟩

/-- **(β,T) sont des coordonnées du membre** : elles sont lues sur le support et le
déterminent. -/
theorem thm_P0_coordinates_determine_member {z w : TUpperNonTrivialZetaZero}
    (hB : rZeroRadialPosition w.1 = rZeroRadialPosition z.1)
    (hT : rZeroHeight w.1 = rZeroHeight z.1) : w = z :=
  Subtype.ext (thm_zero_identity_of_sameSupport (Complex.ext hB hT))

/-! ## P0 — ordre canonique des membres (math §1 : Z⁺ totalement ordonné, T puis β) -/

/-- **L'ordre canonique de Z⁺** : ordre lexicographique (hauteur, position radiale),
relevé par la clé d'ordre injective `fnZeroOrderKey`. C'est un ordre linéaire, pas une
relation ad hoc. -/
noncomputable instance instLinearOrderUpperMember : LinearOrder TUpperNonTrivialZetaZero :=
  LinearOrder.lift' (fun z => fnZeroOrderKey z.1)
    (fun _ _ h => Subtype.ext (thm_zeroOrderKey_injective h))

theorem thm_P0_lt_iff_precedes (a b : TUpperNonTrivialZetaZero) :
    a < b ↔ PZeroMemberPrecedes a.1 b.1 := Iff.rfl

theorem thm_P0_lt_iff_height_radial_lex (a b : TUpperNonTrivialZetaZero) :
    a < b ↔ rZeroHeight a.1 < rZeroHeight b.1 ∨
      (rZeroHeight a.1 = rZeroHeight b.1 ∧
        rZeroRadialPosition a.1 < rZeroRadialPosition b.1) :=
  thm_zeroMemberPrecedes_iff_height_radial_lex a.1 b.1

/-- Précéder ne fait jamais descendre la hauteur. -/
theorem thm_P0_height_mono {a b : TUpperNonTrivialZetaZero} (hab : a < b) :
    rZeroHeight a.1 ≤ rZeroHeight b.1 := by
  rcases (thm_P0_lt_iff_height_radial_lex a b).mp hab with h | h
  · exact le_of_lt h
  · exact le_of_eq h.1

/-- **La consécutivité de la grammaire Z est interne à Z⁺** : tout membre interposé
entre deux membres authentiques est lui-même authentique. -/
theorem thm_P0_consecutive_iff (a b : TUpperNonTrivialZetaZero) :
    PZeroMembersConsecutive a.1 b.1 ↔
      a < b ∧ ¬ ∃ c : TUpperNonTrivialZetaZero, a < c ∧ c < b := by
  constructor
  · rintro ⟨hab, hno⟩
    exact ⟨hab, fun ⟨c, h1, h2⟩ => hno ⟨c.1, h1, h2⟩⟩
  · rintro ⟨hab, hno⟩
    refine ⟨hab, fun ⟨c, h1, h2⟩ => ?_⟩
    have hc : 0 < rZeroHeight c := by
      have := thm_zeroPairHeightGap_nonnegative h1
      unfold rZeroPairHeightGap at this
      linarith [z_pos a]
    exact hno ⟨⟨c, hc⟩, h1, h2⟩
where z_pos (a : TUpperNonTrivialZetaZero) : 0 < rZeroHeight a.1 := a.2

/-- Projection d'un membre authentique sur le vrai zéro qu'il porte. -/
def fnMemberZero (w : TUpperNonTrivialZetaZero) : TNonTrivialZetaZero := w.1

theorem thm_fnMemberZero_injective : Function.Injective fnMemberZero :=
  fun _ _ h => Subtype.ext h

/-- Les prédécesseurs d'un membre dans Z⁺ sont exactement les membres supérieurs qui le
précèdent (math §1 : `{w ∈ Z⁺ : w < z}`). -/
theorem thm_P0_image_Iio (z : TUpperNonTrivialZetaZero) :
    fnMemberZero '' Set.Iio z = sUpperZerosBelow z.1 := by
  ext w
  constructor
  · rintro ⟨w', hw', rfl⟩
    exact ⟨w'.2, hw'⟩
  · rintro ⟨hpos, hprec⟩
    exact ⟨⟨w, hpos⟩, hprec, rfl⟩

theorem thm_P0_Iio_finite (z : TUpperNonTrivialZetaZero) : (Set.Iio z).Finite :=
  Set.Finite.of_finite_image
    (thm_P0_image_Iio z ▸ thm_upperZerosBelow_finite z.1) thm_fnMemberZero_injective.injOn

/-- **L'index d'un membre** (math §1) est le cardinal de ses prédécesseurs dans Z⁺. -/
theorem thm_P0_index_eq_ncard_Iio (z : TUpperNonTrivialZetaZero) :
    nZeroSourceIndex z.1 = (Set.Iio z).ncard := by
  unfold nZeroSourceIndex
  rw [← Set.ncard_eq_toFinset_card _ (thm_upperZerosBelow_finite z.1), ← thm_P0_image_Iio z,
    thm_fnMemberZero_injective.injOn.ncard_image]

/-! ## P1 — l'événement grammatical canonique EV -/

/-- **EV(z)** : la position du membre `z` dans la grammaire ordonnée Z⁺, c'est-à-dire
le segment initial des membres déjà traversés. Objet de la seule grammaire Z : aucune
Tour, aucune hauteur seule, aucun comptage, aucun premier. -/
def sCanonicalEvent (z : TUpperNonTrivialZetaZero) : Set TUpperNonTrivialZetaZero :=
  Set.Iio z

/-- **succ** : la progression de la grammaire adjoint le membre qu'elle vient de
traverser. -/
def fnEventSucc (a : TUpperNonTrivialZetaZero) (E : Set TUpperNonTrivialZetaZero) :
    Set TUpperNonTrivialZetaZero :=
  insert a E

/-- **index_EV** : le cardinal de l'événement. -/
noncomputable def nEventIndex (E : Set TUpperNonTrivialZetaZero) : ℕ := E.ncard

theorem thm_P1_event_finite (z : TUpperNonTrivialZetaZero) : (sCanonicalEvent z).Finite :=
  thm_P0_Iio_finite z

theorem thm_P1_member_not_mem_own_event (z : TUpperNonTrivialZetaZero) :
    z ∉ sCanonicalEvent z := lt_irrefl z

/-- **EV est canonique** : il détermine le membre et est déterminé par lui. -/
theorem thm_P1_event_determines_member {z w : TUpperNonTrivialZetaZero}
    (h : sCanonicalEvent z = sCanonicalEvent w) : z = w :=
  Set.Iio_injective h

/-- **L'ordre de la grammaire est l'ordre des événements** : `a < b ↔ EV(a) ⊂ EV(b)`. -/
theorem thm_P1_event_ssubset_iff (a b : TUpperNonTrivialZetaZero) :
    sCanonicalEvent a ⊂ sCanonicalEvent b ↔ a < b := by
  unfold sCanonicalEvent
  constructor
  · intro h
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact hlt
    · exact absurd (heq ▸ h) (lt_irrefl _)
    · exact absurd (Set.Iio_subset_Iio (le_of_lt hgt)) (fun hsub => h.2 hsub)
  · intro hab
    exact ⟨Set.Iio_subset_Iio (le_of_lt hab), fun hsub => lt_irrefl a (hsub hab)⟩

/-- **Lecture d'index de EV** : `index_EV(z) = n(z)` (math §1). `nZeroSourceIndex` n'est
pas choisi comme événement : il est la lecture cardinale de l'événement. -/
theorem thm_P1_eventIndex_eq_zeroSourceIndex (z : TUpperNonTrivialZetaZero) :
    nEventIndex (sCanonicalEvent z) = nZeroSourceIndex z.1 :=
  (thm_P0_index_eq_ncard_Iio z).symm

/-- L'index de l'événement est strictement monotone le long de la grammaire. -/
theorem thm_P1_eventIndex_strictMono {a b : TUpperNonTrivialZetaZero} (hab : a < b) :
    nEventIndex (sCanonicalEvent a) < nEventIndex (sCanonicalEvent b) :=
  Set.ncard_lt_ncard ((thm_P1_event_ssubset_iff a b).mpr hab) (thm_P1_event_finite b)

/-! ## P2 — progression : `Consecutive_Z(a,b) ⟹ EV(b) = succ(EV(a))` -/

/-- **S2, forme événementielle.** Sur deux membres consécutifs, l'événement de `b` est le
successeur de l'événement de `a` : la grammaire a traversé exactement `a` de plus. -/
theorem thm_P2_consecutive_event_succ {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1) :
    sCanonicalEvent b = fnEventSucc a (sCanonicalEvent a) := by
  obtain ⟨hlt, hno⟩ := (thm_P0_consecutive_iff a b).mp hab
  ext w
  simp only [sCanonicalEvent, fnEventSucc, Set.mem_Iio, Set.mem_insert_iff]
  constructor
  · intro hwb
    rcases lt_trichotomy w a with hwa | hwa | haw
    · exact Or.inr hwa
    · exact Or.inl hwa
    · exact absurd ⟨w, haw, hwb⟩ hno
  · rintro (rfl | hwa)
    · exact hlt
    · exact lt_trans hwa hlt

/-- **S2, forme indicielle.** `index_EV(b) = index_EV(a) + 1`, dérivée de la forme
événementielle seule. -/
theorem thm_P2_consecutive_eventIndex_succ {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1) :
    nEventIndex (sCanonicalEvent b) = nEventIndex (sCanonicalEvent a) + 1 := by
  rw [nEventIndex, nEventIndex, thm_P2_consecutive_event_succ hab, fnEventSucc,
    Set.ncard_insert_of_notMem (thm_P1_member_not_mem_own_event a) (thm_P1_event_finite a)]

/-- La même progression lue sur l'index membre `n` (math §1), obtenue par P1–P2 et non
par un théorème séparé. -/
theorem thm_P2_consecutive_zeroSourceIndex_succ {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1) :
    nZeroSourceIndex b.1 = nZeroSourceIndex a.1 + 1 := by
  rw [← thm_P1_eventIndex_eq_zeroSourceIndex, ← thm_P1_eventIndex_eq_zeroSourceIndex]
  exact thm_P2_consecutive_eventIndex_succ hab

/-- Deux membres consécutifs sont distincts et leurs événements aussi. -/
theorem thm_P2_consecutive_events_distinct {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1) :
    sCanonicalEvent b ≠ sCanonicalEvent a := by
  intro h
  have := thm_P2_consecutive_eventIndex_succ hab
  rw [h] at this
  omega

end RHV5Fresh
