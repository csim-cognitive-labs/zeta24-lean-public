/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Event.PreOffTrap
import RHV5Fresh.Off.OffSameHeightPassage
import RHV5Fresh.Terminal.Universalization

/-!
# Application du piège pré-OFF au passage OFF (B) et mâchoire OFF (C)

**B.** Un zéro supérieur OFF `z` produit, via `trueOffMirror` puis
`thm_rhv4_off_exists_sameHeight_consecutivePassage`, un passage authentique consécutif
`a, b` de la même fibre (hauteur `T(z)`). Le piège `thm_preOff_trap` s'applique tel quel :
`Oa.terminalPrimePosition.val ≠ Ob.terminalPrimePosition.val` (**progression obligatoire**).

**C.** La mâchoire OFF exigée est
`Oa.terminalPrimePosition.val = Ob.terminalPrimePosition.val` (**non-saut**).
Ce module compile exactement ce que les Tours/contacts/cellules livrent sur ce passage :

* la lecture *hauteur* est bien invariante : même nœud, même `h`, même `p_{h}`
  (`thm_off_passage_height_reading_invariant`) ;
* la lecture *arithmétique* `terminalPrimePosition` est celle de EV, et les deux lectures
  coïncident en `m` ssi `d(m) = 0` ; or sur le passage OFF `d(b) = d(a) + 1`
  (`thm_off_passage_two_readings`) ;
* le non-saut sur la lecture arithmétique est, sur tout passage consécutif, équivalent
  à `False` (`thm_noJump_target_iff_false`) ; par conséquent « OFF ⇒ non-saut » est
  équivalent à « ¬ OFF » (`thm_offNoJump_iff_noOff`) et, universellement, à RH
  (`thm_offNoJump_forall_iff_riemannHypothesis`).

Aucune hypothèse n'est posée : les énoncés C sont des équivalences compilées qui fixent
la portée exacte de la proposition manquante.
-/

namespace RHV5Fresh

open RHV3Lean

/-- **B.** Passage authentique consécutif extrait d'un OFF, dans la fibre de `z`. -/
theorem thm_off_exists_fibre_passage (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1) :
    ∃ a b : TUpperNonTrivialZetaZero,
      PZeroMembersConsecutive a.1 b.1 ∧
      rZeroHeight a.1 = rZeroHeight z.1 ∧ rZeroHeight b.1 = rZeroHeight z.1 := by
  obtain ⟨P, hEarlier, hLater⟩ :=
    thm_rhv4_off_exists_sameHeight_consecutivePassage ⟨z, hOff⟩
  have hPosA : 0 < rZeroHeight P.zEarlierMember := by rw [hEarlier]; exact z.2
  have hPosB : 0 < rZeroHeight P.zLaterMember := by rw [hLater]; exact z.2
  exact ⟨⟨P.zEarlierMember, hPosA⟩, ⟨P.zLaterMember, hPosB⟩, P.hConsecutive, hEarlier, hLater⟩

/-- **B (piège appliqué).** Sur le passage OFF extrait, pour tout couple d'états propres,
la progression obligatoire du piège pré-OFF vaut. -/
theorem thm_off_passage_trap_advance (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1) :
    ∃ a b : TUpperNonTrivialZetaZero,
      PZeroMembersConsecutive a.1 b.1 ∧
      rZeroHeight a.1 = rZeroHeight z.1 ∧ rZeroHeight b.1 = rZeroHeight z.1 ∧
      ∀ (Sa : TTrueHarmonicTowerState a) (Sb : TTrueHarmonicTowerState b),
        (grammarOccurrenceOfState Sa).terminalPrimePosition.val ≠
          (grammarOccurrenceOfState Sb).terminalPrimePosition.val := by
  obtain ⟨a, b, hab, ha, hb⟩ := thm_off_exists_fibre_passage z hOff
  exact ⟨a, b, hab, ha, hb, fun Sa Sb => thm_preOff_trap_advance hab Sa Sb⟩

/-! ## C — ce que la géométrie OFF (même hauteur, deux Tours, contacts, cellules, fibre) livre -/

/-- La lecture *hauteur* du passage OFF est invariante : même nœud, même index de hauteur,
même occurrence lue à l'index de hauteur `p_h`. -/
theorem thm_off_passage_height_reading_invariant {a b : TUpperNonTrivialZetaZero}
    (hH : rZeroHeight b.1 = rZeroHeight a.1) :
    heightEventOf b = heightEventOf a ∧
      nZeroHeightEventIndex (heightEventOf b) = nZeroHeightEventIndex (heightEventOf a) ∧
      nHeightEventMZOccurrence (heightEventOf b) =
        nHeightEventMZOccurrence (heightEventOf a) := by
  have hNode : heightEventOf b = heightEventOf a :=
    (thm_P4_heightNode_iff_sameHeight a b).2 hH
  exact ⟨hNode, by rw [hNode], by rw [hNode]⟩

/-- Les deux lectures sur le passage OFF `a, b` : la lecture arithmétique (pointeur premier)
est celle de EV ; elle coïncide avec la lecture hauteur en `m` ssi `d(m) = 0` ; et
`d(b) = d(a) + 1`. La coïncidence aux deux membres est donc impossible : la lecture hauteur
n'est pas la lecture arithmétique de `b`. -/
theorem thm_off_passage_two_readings {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1)
    (hH : rZeroHeight b.1 = rZeroHeight a.1)
    (Sa : TTrueHarmonicTowerState a) (Sb : TTrueHarmonicTowerState b) :
    (grammarOccurrenceOfState Sa).terminalPrimePosition.val =
        occurrenceOfEvent (sCanonicalEvent a) ∧
      (grammarOccurrenceOfState Sb).terminalPrimePosition.val =
        occurrenceOfEvent (sCanonicalEvent b) ∧
      (nHeightEventMZOccurrence (heightEventOf a) =
        (grammarOccurrenceOfState Sa).terminalPrimePosition.val ↔
        nFibreLaterCount a = 0) ∧
      (nHeightEventMZOccurrence (heightEventOf b) =
        (grammarOccurrenceOfState Sb).terminalPrimePosition.val ↔
        nFibreLaterCount b = 0) ∧
      nFibreLaterCount b = nFibreLaterCount a + 1 ∧
      ¬ (nFibreLaterCount a = 0 ∧ nFibreLaterCount b = 0) := by
  obtain ⟨hPa, hMa, _⟩ := thm_trap_terminalPosition_reads_event Sa
  obtain ⟨hPb, hMb, _⟩ := thm_trap_terminalPosition_reads_event Sb
  have hd := thm_P4_fibreLaterCount_consecutive hab
  rw [if_pos hH] at hd
  refine ⟨hPa.trans hMa, hPb.trans hMb, ?_, ?_, hd, ?_⟩
  · rw [hPa, hMa]; exact thm_P5_T5_occurrence_eq_event_occurrence_iff a
  · rw [hPb, hMb]; exact thm_P5_T5_occurrence_eq_event_occurrence_iff b
  · rintro ⟨_, hb0⟩; omega

/-- **Portée exacte de la mâchoire C.** Sur tout passage consécutif, le non-saut de la lecture
arithmétique est équivalent à `False` : la cible C n'est pas un énoncé OFF-spécifique à
dériver des Tours, c'est la négation de la mâchoire A. -/
theorem thm_noJump_target_iff_false {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1)
    (Sa : TTrueHarmonicTowerState a) (Sb : TTrueHarmonicTowerState b) :
    ((grammarOccurrenceOfState Sa).terminalPrimePosition.val =
      (grammarOccurrenceOfState Sb).terminalPrimePosition.val) ↔ False :=
  ⟨fun h => thm_preOff_trap_advance hab Sa Sb h, False.elim⟩

/-- Forme du non-saut OFF exigée par C (sur le passage extrait, pour tout état). -/
def POffNoJump (z : TUpperNonTrivialZetaZero) : Prop :=
  ∃ a b : TUpperNonTrivialZetaZero,
    PZeroMembersConsecutive a.1 b.1 ∧
    rZeroHeight a.1 = rZeroHeight z.1 ∧ rZeroHeight b.1 = rZeroHeight z.1 ∧
    ∃ (Sa : TTrueHarmonicTowerState a) (Sb : TTrueHarmonicTowerState b),
      (grammarOccurrenceOfState Sa).terminalPrimePosition.val =
        (grammarOccurrenceOfState Sb).terminalPrimePosition.val

/-- **D (déclenchement, forme portée).** Le non-saut OFF déclenche le piège : `POffNoJump z → False`,
donc « OFF ⇒ non-saut » équivaut exactement à « ¬ OFF » pour ce `z`. -/
theorem thm_offNoJump_iff_noOff (z : TUpperNonTrivialZetaZero) :
    (PIsOffCriticalLine z.1 → POffNoJump z) ↔ ¬ PIsOffCriticalLine z.1 := by
  constructor
  · intro hC hOff
    obtain ⟨a, b, hab, _, _, Sa, Sb, hEq⟩ := hC hOff
    exact thm_preOff_trap_advance hab Sa Sb hEq
  · intro hNo hOff
    exact absurd hOff hNo

/-- Sous RH (Mathlib), tout membre supérieur est central (copie locale, pour ne pas importer
la bibliothèque OFF conditionnelle). -/
theorem thm_trap_upperCentral_of_riemannHypothesis (hRH : RiemannHypothesis)
    (z : TUpperNonTrivialZetaZero) : rZeroRadialPosition z.1 = (1 : ℝ) / 2 := by
  obtain ⟨hzero, hre0, hre1⟩ := z.1.2
  have htriv : ¬ ∃ n : ℕ, z.1.1 = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have : z.1.1.re = -2 * (n + 1) := by rw [hn]; simp
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hne1 : z.1.1 ≠ 1 := by
    intro h; rw [h] at hre1; simp at hre1
  exact hRH z.1.1 hzero htriv hne1

/-- **E (portée).** « OFF ⇒ non-saut » pour tout membre supérieur équivaut à RH. -/
theorem thm_offNoJump_forall_iff_riemannHypothesis :
    (∀ z : TUpperNonTrivialZetaZero, PIsOffCriticalLine z.1 → POffNoJump z) ↔
      RiemannHypothesis := by
  constructor
  · intro hC
    apply riemannHypothesis_of_rhv4_allUpperCentral
    intro z
    by_contra hne
    exact (thm_offNoJump_iff_noOff z).1 (hC z) hne
  · intro hRH z hOff
    exfalso
    exact hOff (thm_trap_upperCentral_of_riemannHypothesis hRH z)

end RHV5Fresh
