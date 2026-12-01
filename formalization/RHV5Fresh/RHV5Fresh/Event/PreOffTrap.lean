/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Event.OccurrenceReading
import RHV5Fresh.Bridge.MemberSensitivePreOffWeld

/-!
# Piège pré-OFF — armement (composition P0–P6 × raccord membre-sensible)

Ce module ne construit rien : il compose les objets déjà compilés

* `sCanonicalEvent` (P0–P2), `TTrueHarmonicTowerState` (P3),
* `TMemberSensitiveGrammarOccurrence`, `terminalCell`, `terminalPrimePosition`
  (`Bridge/MemberSensitivePreOffWeld`),
* `occurrenceOfEvent`, `memberMZOccurrence` (P5–P6),

en un unique théorème d'armement `thm_preOff_trap` sur tout couple authentique consécutif
`a, b` : l'événement progresse (`EV b = succ EV a`), la cellule terminale de l'occurrence
est celle de l'état, le pointeur premier de l'occurrence est `Occ_MZ = occurrenceOfEvent(EV) = p_n`
puis `p_{n+1}`, et ces deux pointeurs sont distincts.

Aucun objet OFF, aucun terminal, aucune loi conditionnelle n'entre dans la clôture
transitive (certifié par `Diagnostics/PreOffTrapDepAudit`).
-/

namespace RHV5Fresh

open RHV3Lean

/-- La cellule terminale d'une occurrence est, par définition, celle de son état. -/
theorem thm_trap_terminalCell_eq_state
    {z : TUpperNonTrivialZetaZero} (S : TTrueHarmonicTowerState z) :
    (grammarOccurrenceOfState S).terminalCell = S.terminalCell := rfl

/-- Le pointeur premier de toute occurrence d'un état de `z` est l'occurrence
de EV(z) lue dans `M^Z` (P5), donc `p_{index(EV z)}` (P6). -/
theorem thm_trap_terminalPosition_reads_event
    {z : TUpperNonTrivialZetaZero} (S : TTrueHarmonicTowerState z) :
    (grammarOccurrenceOfState S).terminalPrimePosition.val = memberMZOccurrence z ∧
      memberMZOccurrence z = occurrenceOfEvent (sCanonicalEvent z) ∧
      occurrenceOfEvent (sCanonicalEvent z) =
        fnPrimeAtRank (nEventIndex (sCanonicalEvent z)) :=
  ⟨thm_occurrence_terminalPosition_eq_sameMemberM9Occurrence _,
    (thm_P5_occurrenceOfEvent_eq_memberMZOccurrence z).symm,
    thm_P6_occurrenceOfEvent_eq_primeAtRank z⟩

/-- **Piège pré-OFF (armement).** Sur tout couple authentique consécutif `a, b`
et tout couple d'états propres `Sa, Sb`, avec `Oa := grammarOccurrenceOfState Sa`,
`Ob := grammarOccurrenceOfState Sb` et `n := nEventIndex (EV a)` :
progression de EV, cellules terminales lues sur les états, pointeurs premiers
`p_n` et `p_{n+1}`, distincts. -/
theorem thm_preOff_trap {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1)
    (Sa : TTrueHarmonicTowerState a) (Sb : TTrueHarmonicTowerState b) :
    -- P2 : progression de l'événement
    sCanonicalEvent b = fnEventSucc a (sCanonicalEvent a) ∧
    -- cellules terminales = cellules des états
    (grammarOccurrenceOfState Sa).terminalCell = Sa.terminalCell ∧
    (grammarOccurrenceOfState Sb).terminalCell = Sb.terminalCell ∧
    -- pointeur de a : Occ_MZ a = occurrenceOfEvent (EV a) = p_n
    (grammarOccurrenceOfState Sa).terminalPrimePosition.val = memberMZOccurrence a ∧
    memberMZOccurrence a = occurrenceOfEvent (sCanonicalEvent a) ∧
    occurrenceOfEvent (sCanonicalEvent a) = fnPrimeAtRank (nEventIndex (sCanonicalEvent a)) ∧
    -- pointeur de b : Occ_MZ b = occurrenceOfEvent (EV b) = p_{n+1}
    (grammarOccurrenceOfState Sb).terminalPrimePosition.val = memberMZOccurrence b ∧
    memberMZOccurrence b = occurrenceOfEvent (sCanonicalEvent b) ∧
    occurrenceOfEvent (sCanonicalEvent b) =
      fnPrimeAtRank (nEventIndex (sCanonicalEvent a) + 1) ∧
    -- progression obligatoire
    (grammarOccurrenceOfState Sa).terminalPrimePosition.val ≠
      (grammarOccurrenceOfState Sb).terminalPrimePosition.val := by
  obtain ⟨hSucc, hOa, hOb, hNe⟩ := thm_P6_consecutive_occurrence_succ hab
  obtain ⟨hPa, hMa, _⟩ := thm_trap_terminalPosition_reads_event Sa
  obtain ⟨hPb, hMb, _⟩ := thm_trap_terminalPosition_reads_event Sb
  refine ⟨hSucc, rfl, rfl, hPa, hMa, hOa, hPb, hMb, hOb, ?_⟩
  intro h
  apply hNe
  rw [← hMb, ← hPb, ← h, hPa, hMa]

/-- Forme courte de la mâchoire « progression obligatoire » : sur tout couple
consécutif, les deux pointeurs premiers diffèrent. -/
theorem thm_preOff_trap_advance {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1)
    (Sa : TTrueHarmonicTowerState a) (Sb : TTrueHarmonicTowerState b) :
    (grammarOccurrenceOfState Sa).terminalPrimePosition.val ≠
      (grammarOccurrenceOfState Sb).terminalPrimePosition.val :=
  (thm_preOff_trap hab Sa Sb).2.2.2.2.2.2.2.2.2

/-- Le pointeur premier ne dépend pas de l'état choisi dans la Tour du membre :
toute lecture d'un état de `z` pointe la même occurrence `Occ_MZ z`. -/
theorem thm_trap_terminalPosition_state_independent
    {z : TUpperNonTrivialZetaZero} (S S' : TTrueHarmonicTowerState z) :
    (grammarOccurrenceOfState S).terminalPrimePosition.val =
      (grammarOccurrenceOfState S').terminalPrimePosition.val := rfl

end RHV5Fresh
