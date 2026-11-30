/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Event.FibreReading
import RHV5Fresh.Global.M9Port

/-!
# P5 — EV → M^Z ; P6 — Seam M^Z = M : l'occurrence première de l'événement canonique

Maître sémantique §2 « riemannZeta → vrais zéros → formule explicite / von Mangoldt → ψ →
rPsiZeroChannel → fnReconstructGrammar → M^Z ; M^Z = M » ; S4 « le même événement EV est
lu dans l'unique histoire première : EV_n ↔ événement premier canonique n » ; math §4
« Occ_MZ(z) := M^Z.primeAt(n(z)) … le Seam est le théorème Occ_MZ(z) = p_{n(z)} » ; math §5
« E(a) ↦ p_n, E(b) ↦ p_(n+1) ; donc, avant toute hypothèse OFF, p_n ≠ p_(n+1) ».

**P5 — composition explicite** `EV(z) → index(EV(z)) → M^Z.primeAt(index(EV(z)))` :

```
occurrenceOfEvent E := (fnReconstructGrammar rPsiZeroChannel).primeAt (nEventIndex E)
```

C'est la lecture de l'événement dans la grammaire **reconstruite depuis les zéros**
(`rPsiZeroChannel → fnReconstructGrammar → M^Z`), jamais `fnPrimeAtRank` posé côté zéro.
`thm_P5_occurrenceOfEvent_eq_memberMZOccurrence` : `occurrenceOfEvent (EV z) = Occ_MZ z`
— M9 est ainsi raccordé à l'EV construit en P1, et plus seulement à `nZeroSourceIndex`.

**P6 — Seam** : la chaîne analytique compilée du corpus (`smoothed_riemann_explicit_formula`
→ `psiRecoveredFromZeros_eq_psi` → `thm_M9aChannelIdentityOnNaturals_proved` →
`thm_M9a_M9b_components_unconditional`) n'est pas réécrite ; elle est **consommée** une
fois : `occurrenceOfEvent (EV z) = p_{index(EV z)}`, puis sur deux membres consécutifs
`EV(b) = succ(EV(a))` ⇒ `occurrenceOfEvent (EV a) = p_n`, `occurrenceOfEvent (EV b) = p_{n+1}`,
`p_n ≠ p_{n+1}`. Tout est produit avant OFF.

La lecture hauteur `nHeightEventMZOccurrence (heightEventOf z) = p_{h(z)}` (T5) est
hébergée ici avec son verdict : c'est l'occurrence **à l'index de hauteur**, une lecture
dérivée de l'observable `T` ; elle coïncide avec l'occurrence de EV exactement quand
`d(z) = 0` (`thm_P5_T5_occurrence_eq_event_occurrence_iff`).

Aucun OFF, aucun terminal, aucune hypothèse.
-/

namespace RHV5Fresh

open RHV3Lean

/-! ## P5.1 — la grammaire reconstruite depuis les zéros -/

/-- **M^Z** : la grammaire première reconstruite par le foncteur de reconstruction appliqué
au canal zéro (`rPsiZeroChannel`, issu des vrais zéros par la formule explicite). -/
noncomputable def eventReconstructedGrammar : TReconstructedPrimeGrammar :=
  fnReconstructGrammar rPsiZeroChannel

/-- **L'occurrence d'un événement dans M^Z** : le premier reconstruit lu à l'index de
l'événement. Définie sur les événements (`Set Z⁺`) ; évaluée sur `sCanonicalEvent z`. -/
noncomputable def occurrenceOfEvent (E : Set TUpperNonTrivialZetaZero) : ℕ :=
  eventReconstructedGrammar.primeAt (nEventIndex E)

/-- La composition explicite `EV(z) → index(EV(z)) → M^Z.primeAt(index(EV(z)))`. -/
theorem thm_P5_occurrenceOfEvent_chain (z : TUpperNonTrivialZetaZero) :
    occurrenceOfEvent (sCanonicalEvent z) =
      (fnReconstructGrammar rPsiZeroChannel).primeAt (nEventIndex (sCanonicalEvent z)) :=
  rfl

/-- **M9 raccordé à EV** : l'occurrence de l'événement canonique de `z` est l'occurrence
membre-sensible `Occ_MZ(z)` du corpus (`memberMZOccurrence`), parce que `index(EV z) = n(z)`
(P1). -/
theorem thm_P5_occurrenceOfEvent_eq_memberMZOccurrence (z : TUpperNonTrivialZetaZero) :
    occurrenceOfEvent (sCanonicalEvent z) = memberMZOccurrence z := by
  unfold occurrenceOfEvent eventReconstructedGrammar memberMZOccurrence nMemberMZOccurrence
  rw [thm_P1_eventIndex_eq_zeroSourceIndex]

/-- EV détermine son occurrence M^Z (fonction). -/
theorem thm_P5_event_determines_occurrence {z w : TUpperNonTrivialZetaZero}
    (h : sCanonicalEvent w = sCanonicalEvent z) :
    occurrenceOfEvent (sCanonicalEvent w) = occurrenceOfEvent (sCanonicalEvent z) := by
  rw [h]

/-! ## P6 — Seam M^Z = M, consommé une fois sur l'occurrence de l'événement -/

/-- **Seam sur EV** : `occurrenceOfEvent (EV z) = p_{index(EV z)}` — théorème, via
`M^Z.primeAt = fnPrimeAtRank` (M9a/M9b, inconditionnel), jamais une définition. -/
theorem thm_P6_occurrenceOfEvent_eq_primeAtRank (z : TUpperNonTrivialZetaZero) :
    occurrenceOfEvent (sCanonicalEvent z) = fnPrimeAtRank (nEventIndex (sCanonicalEvent z)) := by
  unfold occurrenceOfEvent eventReconstructedGrammar
  rw [thm_M9a_M9b_components_unconditional.2.1]

/-- Forme sur `n` : `occurrenceOfEvent (EV z) = p_{n(z)}`. -/
theorem thm_P6_occurrenceOfEvent_eq_primeAtZeroSourceIndex (z : TUpperNonTrivialZetaZero) :
    occurrenceOfEvent (sCanonicalEvent z) = fnPrimeAtRank (nZeroSourceIndex z.1) := by
  rw [thm_P6_occurrenceOfEvent_eq_primeAtRank, thm_P1_eventIndex_eq_zeroSourceIndex]

/-- L'occurrence de l'événement est un vrai premier de l'unique histoire M. -/
theorem thm_P6_occurrenceOfEvent_isPrime (z : TUpperNonTrivialZetaZero) :
    Nat.Prime (occurrenceOfEvent (sCanonicalEvent z)) := by
  rw [thm_P6_occurrenceOfEvent_eq_primeAtRank]
  exact thm_primeAtRank_isPrime _

/-- **L'occurrence détermine EV** : deux événements de même occurrence sont le même
événement (injectivité de `p_·` + l'index détermine EV, P4). -/
theorem thm_P6_occurrence_determines_event {a b : TUpperNonTrivialZetaZero}
    (h : occurrenceOfEvent (sCanonicalEvent a) = occurrenceOfEvent (sCanonicalEvent b)) :
    sCanonicalEvent a = sCanonicalEvent b := by
  rw [thm_P6_occurrenceOfEvent_eq_primeAtRank, thm_P6_occurrenceOfEvent_eq_primeAtRank] at h
  exact thm_P4_eventIndex_determines_event (thm_primeAtRank_injective h)

theorem thm_P6_occurrence_determines_member {a b : TUpperNonTrivialZetaZero}
    (h : occurrenceOfEvent (sCanonicalEvent a) = occurrenceOfEvent (sCanonicalEvent b)) :
    a = b :=
  thm_P1_event_determines_member (thm_P6_occurrence_determines_event h)

/-- **Progression rigide (math §5, S4)** : sur deux membres consécutifs, `EV(b) = succ(EV a)`
donne `occurrenceOfEvent (EV a) = p_n`, `occurrenceOfEvent (EV b) = p_{n+1}` avec
`n = index(EV a)`, et `p_n ≠ p_{n+1}`. Produit avant OFF. -/
theorem thm_P6_consecutive_occurrence_succ {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1) :
    sCanonicalEvent b = fnEventSucc a (sCanonicalEvent a) ∧
      occurrenceOfEvent (sCanonicalEvent a) = fnPrimeAtRank (nEventIndex (sCanonicalEvent a)) ∧
      occurrenceOfEvent (sCanonicalEvent b) =
        fnPrimeAtRank (nEventIndex (sCanonicalEvent a) + 1) ∧
      occurrenceOfEvent (sCanonicalEvent b) ≠ occurrenceOfEvent (sCanonicalEvent a) := by
  refine ⟨thm_P2_consecutive_event_succ hab, thm_P6_occurrenceOfEvent_eq_primeAtRank a, ?_, ?_⟩
  · rw [thm_P6_occurrenceOfEvent_eq_primeAtRank, thm_P2_consecutive_eventIndex_succ hab]
  · intro h
    exact thm_P2_consecutive_events_distinct hab (thm_P6_occurrence_determines_event h)

/-- Forme M^Z du successeur : l'occurrence de `b` est le successeur premier reconstruit de
l'index de `a` (composante `succ` de M^Z = M). -/
theorem thm_P6_consecutive_occurrence_eq_primeSuccessor {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1) :
    occurrenceOfEvent (sCanonicalEvent b) = fnPrimeSuccessor (nEventIndex (sCanonicalEvent a)) := by
  rw [(thm_P6_consecutive_occurrence_succ hab).2.2.1]
  rfl

/-- Deux occurrences premières successives sont distinctes (M6, forme `p`). -/
theorem thm_P6_prime_succ_ne (n : ℕ) : fnPrimeAtRank (n + 1) ≠ fnPrimeAtRank n :=
  fun h => Nat.succ_ne_self n (thm_primeAtRank_injective h)

/-! ## T4 / T5 revalidés : les deux lectures d'un état, et leur verdict -/

/-- **T4.** L'occurrence de EV lue sur tout état de la Tour de `z` est `Occ_MZ z = p_{n(z)}` :
l'état transporte EV (P3), donc son occurrence. -/
theorem thm_P5_T4_state_event_occurrence {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    stateOrderKey S = fnZeroOrderKey z.1 ∧
      occurrenceOfEvent (sCanonicalEvent z) = memberMZOccurrence z ∧
      memberMZOccurrence z = fnPrimeAtRank (nZeroSourceIndex z.1) :=
  ⟨thm_P3_state_decodes_orderKey S, thm_P5_occurrenceOfEvent_eq_memberMZOccurrence z,
    thm_P6_occurrenceOfEvent_eq_primeAtZeroSourceIndex z ▸
      (thm_P5_occurrenceOfEvent_eq_memberMZOccurrence z).symm⟩

/-- **T5.** La lecture hauteur d'un état est l'occurrence reconstruite **à l'index de
hauteur** `h(z)` : `p_{h(z)}`. Ce n'est pas l'occurrence de EV, c'est une lecture dérivée de
l'observable `T` (P4). -/
theorem thm_P5_T5_node_occurrence {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    nHeightEventMZOccurrence (stateHeightNode S) =
      fnPrimeAtRank (nZeroHeightEventIndex (heightEventOf z)) := by
  rw [thm_T2_stateHeightNode_eq_heightEvent]
  exact thm_heightEventMZOccurrence_eq_canonicalPrime_unconditional _

/-- **Verdict T5** : la lecture hauteur coïncide avec l'occurrence de EV exactement quand
`d(z) = 0`, c'est-à-dire quand `index_EV(z) = h(z)` (P4). Aucune loi de fibre n'est posée. -/
theorem thm_P5_T5_occurrence_eq_event_occurrence_iff (z : TUpperNonTrivialZetaZero) :
    nHeightEventMZOccurrence (heightEventOf z) = occurrenceOfEvent (sCanonicalEvent z) ↔
      nFibreLaterCount z = 0 := by
  rw [thm_heightEventMZOccurrence_eq_canonicalPrime_unconditional, nHeightEventCanonicalPrime,
    thm_P6_occurrenceOfEvent_eq_primeAtRank]
  constructor
  · intro h
    exact thm_P4_noFibreLater_of_eventIndex_eq_heightIndex z (thm_primeAtRank_injective h).symm
  · intro hd
    rw [thm_P4_eventIndex_eq_heightIndex_of_noFibreLater z hd]

/-- Les deux lectures d'un même état sont deux rangs du **même** M^Z, `h(z) ≤ index_EV(z)`,
et leur écart est exactement `d(z)`. -/
theorem thm_P5_two_readings_same_MZ {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    occurrenceOfEvent (sCanonicalEvent z) =
        eventReconstructedGrammar.primeAt (nEventIndex (sCanonicalEvent z)) ∧
      nHeightEventMZOccurrence (stateHeightNode S) =
        eventReconstructedGrammar.primeAt (nZeroHeightEventIndex (heightEventOf z)) ∧
      nEventIndex (sCanonicalEvent z) =
        nZeroHeightEventIndex (heightEventOf z) + nFibreLaterCount z :=
  ⟨rfl, by rw [thm_T2_stateHeightNode_eq_heightEvent]; rfl,
    thm_P4_eventIndex_eq_heightIndex_add_fibreLater z⟩

/-! ## Chaîne complète pré-OFF -/

/-- **`vrai zéro → EV → Tour/contacts → M^Z → M → p_n, p_{n+1} distincts`**, sur tout couple
consécutif et tout couple d'états de leurs Tours. Rien d'OFF n'est injecté. -/
theorem thm_P6_full_chain {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1)
    (Sa : TTrueHarmonicTowerState a) (Sb : TTrueHarmonicTowerState b) :
    -- P0 : vrais zéros
    riemannZeta (cZeroSupport a.1) = 0 ∧ riemannZeta (cZeroSupport b.1) = 0 ∧
    -- P2 : progression de EV
    sCanonicalEvent b = fnEventSucc a (sCanonicalEvent a) ∧
    -- P3 : la Tour lit l'ordre
    stateOrderKey Sa < stateOrderKey Sb ∧
    -- P5/P6 : M^Z = M sur EV
    occurrenceOfEvent (sCanonicalEvent a) = fnPrimeAtRank (nEventIndex (sCanonicalEvent a)) ∧
    occurrenceOfEvent (sCanonicalEvent b) =
      fnPrimeAtRank (nEventIndex (sCanonicalEvent a) + 1) ∧
    occurrenceOfEvent (sCanonicalEvent b) ≠ occurrenceOfEvent (sCanonicalEvent a) :=
  ⟨(thm_P0_member_is_true_zero a).1, (thm_P0_member_is_true_zero b).1,
    thm_P2_consecutive_event_succ hab,
    (thm_P3_consecutive_states_read_succ hab Sa Sb).1,
    (thm_P6_consecutive_occurrence_succ hab).2.1,
    (thm_P6_consecutive_occurrence_succ hab).2.2.1,
    (thm_P6_consecutive_occurrence_succ hab).2.2.2⟩

end RHV5Fresh
