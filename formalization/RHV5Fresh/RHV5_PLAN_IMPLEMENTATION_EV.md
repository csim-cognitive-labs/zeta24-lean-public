# RHV5Fresh — PLAN D'IMPLÉMENTATION EV (A → Z, jusqu'à certification)

## 0. Autorité

```
RHV5_STRATEGIE_SEMANTIQUE.md (S1–S9, §8 contrat EV)
→ RHV5_STRATEGIE_MATHEMATIQUE.md (§5–§10, M1–M7)
→ RHV5_STRATEGIE_LEAN.md (§7 UN SEUL ÉVÉNEMENT, §8–§17 phases A–G)
→ ce plan
→ code
```

Ce plan ne redéfinit aucun sens. Il transcrit les phases A–G du maître Lean en fichiers,
identifiants Lean existants, signatures cibles et critères de sortie. Exécution : Haiku
uniquement, phase par phase, rapport à chaque phase.

Base : `main` @ `b2acd9a3`. `lake build` PASS, sorry 0, admit 0,
axiomes `[propext, Classical.choice, Quot.sound]`.

## 1. Objet unique à transcrire

Un seul événement canonique `EV`, lu par quatre représentations Lean existantes :

| Lecture | Représentation compilée | Fichier | Théorème porté aujourd'hui |
|---|---|---|---|
| Z (membre) | `nZeroSourceIndex z.1`, `memberGrammarRank z` | RHV3 `Objects/MemberZeroSourceOccurrence.lean`, `Prime/ContactProgression.lean` | `thm_zeroSourceIndex_succ_of_consecutive`, `thm_zeroSourceIndex_injective`, `thm_authenticPair_rankIncreases` |
| Tour/fibre/contacts | `chainState z`, `countingAnchor z`, `chainAddress z` | `Tower/CountingChain.lean` | `thm_chain_exit`, `thm_chain_rank_strictMono`, `thm_chain_rank_ge_index`, `thm_chain_anchor_in_cell` |
| hauteur | `heightEventOf z`, `nZeroHeightEventIndex`, `nHeightEventMZOccurrence` | `Prime/HeightEventPrimeGap.lean`, RHV3 `Objects/HeightEventPrimeGap.lean` | `thm_rhv4_sameHeight_sameHeightEvent`, `thm_rhv4_betaChange_does_not_increment_primeEvent`, `thm_rhv4_consecutiveHeightEvents_rank_succ` |
| M^Z / M | `memberMZOccurrence z`, `fnPrimeAtRank` | `Global/M9Port.lean`, RHV3 `Objects/PrimeGapGrammar.lean` | `thm_M9_memberOccurrence_eq_canonicalAnchor`, `thm_M9_memberOccurrence_succ_of_passage`, `thm_M9_memberOccurrence_injective`, `thm_primeAtRank_strictMono` |

Fait de portée compilé (à connaître, à ne jamais contourner) :
`thm_heightNodeWeld_iff_indices_eq` (`Bridge/FibreOccurrence.lean`) : pour un `z` donné,
« occurrence membre = occurrence du nœud de hauteur » ⟺ `nZeroSourceIndex z = nZeroHeightEventIndex (tZeroHeightEvent z)` ;
universalisé, c'est `PFibreOccurrenceLaw` ⟺ RH (`Terminal/ConditionalRH.lean`). Et
`thm_sameHeight_passage_indices_diverge` (`Diagnostics/HeightAddressIndependence.lean`) : sur un
passage consécutif à même hauteur, l'index membre avance de 1 et l'index de hauteur reste égal.

Conséquence opératoire : **EV canonique n'est ni posé égal à `nZeroSourceIndex` ni à
`nZeroHeightEventIndex`, et leur égalité n'est jamais une hypothèse.** La représentation
canonique est la lecture par la Tour de l'état authentique (M1), et les deux contraintes
(M2 successeur, M3 non-incrément à même T) sont des théorèmes de cette même lecture,
obtenus par composition des contrats existants ci-dessus.

## 2. Arborescence cible

```
RHV5Fresh/Event/SameEvent.lean        Phase C — M1 : représentation canonique EV + raccords
RHV5Fresh/Event/Successor.lean        Phase D — M2 : EV(later) = EV(earlier) + 1
RHV5Fresh/Event/OffNoIncrement.lean   Phase E — M3 : miroir OFF, même T ⇒ EV(z*) = EV(z)
RHV5Fresh/Event/Collision.lean        Phase F — M4/M5 : EV+1 = EV, puis p_(n+1) = p_n via Seam
RHV5Fresh/Terminal/SameEventTerminal.lean  Phase G — M6/M7 : False → RiemannHypothesis
audits/TERMINAL_REDUCTION.md          Phase A — table SAME_EVENT
audits/CERTIFICATION_EV.md            Phase G — certification
```

Aucune nouvelle `structure`, aucun nouveau `Prop` nommé `P...`, aucun `axiom`, aucun
`sorry`/`admit`. Toute `def` nouvelle est une **lecture** (une fonction sur des objets
existants), jamais un champ contenant le résultat.

## 3. Phase A — inventaire SAME_EVENT (documentaire)

Produire `audits/TERMINAL_REDUCTION.md` avec la table du maître Lean §8
(`REPRESENTATION / FILE / SEMANTIC_OBJECT=SAME_EVENT / INDEX_USED / SUCCESSOR_THEOREM /
SAME_HEIGHT_THEOREM / MZ_PROJECTION_THEOREM / CANONICAL / REPLACED_OR_PROJECTED_BY`) pour
les quatre lectures du §1, plus la divergence d'adresses `selectedAddress` (floor) vs
`countingAddress` (ceil−1), sans bridge.

Sortie A : rapport, aucun code, `lake build` PASS inchangé.

## 4. Phase B — surface minimale

Pas de façade de réexport. `Event/SameEvent.lean` importe uniquement :

```
RHV5Fresh.Tower.CountingChain
RHV5Fresh.Prime.HeightEventPrimeGap
RHV5Fresh.Global.M9Port
RHV5Fresh.Zeta.TrueOffMirror
```

Mesurer et rapporter `DIRECT_IMPORTS`, `TRANSITIVE_IMPORTS`, `DECLARATIONS_VISIBLE_TO_TERMINAL`.

## 5. Phase C — M1 SAME_EVENT (chemin critique)

But : une lecture `EV` sur la Tour de l'état authentique et ses raccords aux lectures
membre et hauteur, **par composition**.

Signatures cibles (noms indicatifs, à garder si elles compilent telles quelles) :

```lean
/-- Lecture événementielle canonique sur la Tour de l'état authentique du membre. -/
noncomputable def canonicalEvent (z : TUpperNonTrivialZetaZero) : ℕ := ...

/-- Raccord Z : la lecture membre de EV. -/
theorem thm_EV_member_read (z : TUpperNonTrivialZetaZero) :
    canonicalEvent z = nZeroSourceIndex z.1 ∨ (énoncé de raccord exact retenu) := ...

/-- Raccord hauteur : la lecture par hauteur de EV. -/
theorem thm_EV_height_read {z w : TUpperNonTrivialZetaZero}
    (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    canonicalEvent w = canonicalEvent z := ...

/-- Raccord M^Z : projection de EV dans l'unique histoire première. -/
theorem thm_EV_MZ_read (z : TUpperNonTrivialZetaZero) :
    memberMZOccurrence z = fnPrimeAtRank (canonicalEvent z) := ...
```

Le contenu exact de `canonicalEvent` est à choisir parmi les lectures **déjà compilées**
de la Tour/fibre/contacts de l'état authentique (`chainState`, `countingAnchor`,
`countedPlace`, `contactPlusAt`, `stateAddress`, `trueTowerOf`, la fibre `F(T)`) ;
il ne doit être ni `nZeroSourceIndex` ni `nZeroHeightEventIndex` par définition.

Entrées compilées disponibles pour la composition (liste non exhaustive, à auditer) :

```
thm_chain_anchor_in_cell, thm_chain_exit, thm_chain_rank_succ, thm_chain_rank_strictMono,
thm_chain_rank_ge_index, thm_countingAnchor_of_consecutive          (Tower/CountingChain)
thm_sameHeight_phaseWindow                                           (Off/PassageTravel)
thm_travel_logDisplacement                                           (Tower/TowerTravel)
thm_rhv4_sameHeight_sameHeightEvent, thm_rhv4_betaChange_does_not_increment_primeEvent
thm_rhv4_consecutiveHeightEvents_rank_succ, thm_rhv4_heightGap_entryPrime/exitPrime
thm_M9_memberOccurrence_eq_canonicalAnchor, thm_M9_memberOccurrence_succ_of_passage
thm_zeroSourceIndex_succ_of_consecutive, thm_zeroSourceIndex_injective
trueOffMirror
```

Règle absolue de la phase C : si un goal ne ferme pas, **ne pas** ajouter d'hypothèse, de
`P...Law`, d'axiome ni de `sorry` ; **ne pas** conclure « réfuté » ; produire le rapport

```
FILE / THEOREM / GOAL / AVAILABLE_FACTS / MISSING_INTERFACE / ARCHITECTURAL_LAYER
```

avec le goal Lean exact (copié de `lake build`), puis s'arrêter pour coordination.
Les trois raccords doivent tenir sur **la même** `def canonicalEvent`.

Sortie C : `Event/SameEvent.lean` compile, trois raccords sur la même lecture, ou rapport
six champs.

## 6. Phase D — M2 EVENT_SUCCESSOR

`Event/Successor.lean` :

```lean
theorem thm_EV_succ_of_consecutive {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    canonicalEvent w = canonicalEvent z + 1
theorem thm_EV_injective : Function.Injective canonicalEvent
```

Par `thm_EV_member_read` + `thm_zeroSourceIndex_succ_of_consecutive` /
`thm_zeroSourceIndex_injective`. Aucune nouvelle preuve de progression.

## 7. Phase E — M3 OFF_NO_INCREMENT

`Event/OffNoIncrement.lean` :

```lean
theorem thm_EV_offMirror_eq (z : TUpperNonTrivialZetaZero) (hOff : PIsOffCriticalLine z.1) :
    ∃ m : TUpperNonTrivialZetaZero, m ≠ z ∧ rZeroHeight m.1 = rZeroHeight z.1 ∧
      canonicalEvent m = canonicalEvent z
```

Par `trueOffMirror` + `thm_EV_height_read`.

## 8. Phase F — M4/M5 collision et Seam

`Event/Collision.lean` :

```lean
theorem thm_EV_collision (z) (hOff) : ∃ m, m ≠ z ∧ canonicalEvent m = canonicalEvent z
theorem thm_samePrime_collision (z) (hOff) :
    ∃ m, m ≠ z ∧ memberMZOccurrence m = memberMZOccurrence z     -- via thm_EV_MZ_read
```

## 9. Phase G — M6/M7 terminal et certification

`Terminal/SameEventTerminal.lean` :

```lean
theorem thm_offMirror_terminal_false (z) (hOff : PIsOffCriticalLine z.1) : False
  -- thm_samePrime_collision + thm_M9_memberOccurrence_injective (= S8 compilée)
theorem thm_allUpperCentral : ∀ z : TUpperNonTrivialZetaZero, rZeroRadialPosition z.1 = 1/2
theorem riemannHypothesis_sameEvent : RiemannHypothesis
  -- riemannHypothesis_of_rhv4_allUpperCentral thm_allUpperCentral
```

Certification (`audits/CERTIFICATION_EV.md`) :

```
lake build                         PASS
sorry/admit                        via compilateur (grep du code hors docstrings) = 0
#print axioms riemannHypothesis_sameEvent = [propext, Classical.choice, Quot.sound]
aucun import Pending / Bridge.CellExit / Bridge.FibreOccurrence sur le chemin terminal
signature terminale : aucun argument
S7 et S8 sur memberMZOccurrence des mêmes z, m
```

Rapport final au format maître Lean §16 ; `RH_FOUND = TRUE` seulement si le terme
inconditionnel compile avec ces axiomes.

## 10. Après fermeture (Phase F du plan de refonte)

Seulement après G : statuts des trois maîtres et CLAUDE.md §2 mis à jour (statuts, jamais
un sens dérivé du code) ; aucun déplacement massif.

## 11. Interdictions (rappel, maître Lean §15)

Aucune nouvelle prémisse ; aucune `P...Law` ; aucune hypothèse ⟺ RH ; aucun
`sameHeight → sameOccurrence` global ; aucun same-rung, `q=1`, `contact=prime`,
`address=rank` ; aucun deuxième événement scientifique ; aucun classement « S7 OPEN » ;
zéro `sorry`/`admit` ; axiomes standard seulement ; ne jamais toucher `.lake`, jamais
`lake clean`/`lake update` ; ne jamais committer `.lake`.
