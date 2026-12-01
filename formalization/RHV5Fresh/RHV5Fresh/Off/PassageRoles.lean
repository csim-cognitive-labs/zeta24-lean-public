/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.OffGrammaticalProgression

/-!
# Rôles d'un passage : observation, événement, transition, réception (A26)

Correction architecturale du 2026-09-18. Le module `Tower/CountingChain.lean`
construit `chainState w` comme **la cellule de la Tour de `w` qui reçoit la cible
arithmétique produite par l'état de chaîne du prédécesseur**. C'est un état de
**réception** (rôle D), sélectionné par la sortie de la transition précédente ;
ce n'est pas, par lui-même, l'état dans lequel `w` est **observé** (rôle A). A25
avait composé la dichotomie OFF (qui lit `w` au barreau de `z`) avec la
progression de la chaîne (qui lit `w` à son barreau de réception) comme si les
deux lectures portaient sur le même état. Ce module sépare les quatre rôles et
énonce, sans aucune hypothèse, ce que chacun établit.

* **Rôle A — état d'observation** : tout état authentique `S : TTrueHarmonicTowerState z`.
  Aucun état n'est canonique (toute adresse est habitée, `thm_towerStateAt_address`).
* **Rôle B — événement engagé** : `engagedEvent S`, place `countedPlace S`
  (lus sur les contacts de `S` seulement).
* **Rôle C — transition** : cible `nextCountedAnchor S` (premier droit de l'écart
  engagé), saut `minimalJump S > 0`.
* **Rôle D — état de réception** : `receptionState S w` = cellule de la Tour de `w`
  qui contient la cible `nextCountedAnchor S`. Sur la chaîne,
  `chainState w = receptionState (chainState z) w` (`thm_chainState_eq_receptionState`).
* **Observation synchronisée** (jumeau OFF) : `syncState S w` = `w` lu au barreau
  de `S`. C'est l'objet auquel s'appliquent la géométrie OFF (A12–A13) et les deux
  cas A24.

Ce qui est établi, pour **tout** état d'observation `S` de `z` et tout `w` :

1. la réception progresse **par construction** (`thm_reception_progression`),
   même lorsque `w = z` : la progression est une propriété de la sélection par
   la sortie, pas une propriété de `w` ;
2. à même hauteur, l'observation synchronisée ne progresse pas
   (`thm_sameHeight_sync_noProgression`) et recouvre la cellule de `S`
   (`thm_sameHeight_sync_insideCell`) ;
3. à même hauteur, l'adresse de réception dépasse strictement l'adresse
   d'observation (`thm_sameHeight_receptionAddress_gt`) ; l'avance d'adresse de la
   chaîne (`thm_sameHeight_chain_addressAdvance`) en est le cas particulier
   `S = chainState z` (`thm_chain_addressAdvance_of_reception`) ;
4. donc les deux états de `w` — synchronisé et de réception — sont **toujours
   distincts** à même hauteur (`thm_sameHeight_sync_ne_reception`), quel que soit
   l'état d'observation choisi pour `z` (chaîne, `selectedState`, `towerStateAt`,
   paire de contrôle).

La composition « dichotomie OFF × progression » ferme en `False` exactement sous
l'identification `syncState S w = receptionState S w` (`thm_roles_residue`), et
cette identification est réfutée par (4). Le terme manquant n'est donc pas un
transport absent ni une adresse mal choisie : c'est l'identification de l'état
d'observation de `w` avec son état de réception, qui n'existe dans aucun objet du
dépôt et qui est fausse pour tous les objets existants. Rien n'est posé à sa
place : ni loi, ni Prop terminale, ni hypothèse.
-/

namespace RHV5Fresh
open RHV3Lean

/-! ## 1. Rôle D — l'état de réception d'une transition -/

/-- Rôle D — **adresse de réception** : barreau de la Tour de `w` dont la cellule
contient la cible `nextCountedAnchor S` produite par l'état d'observation `S`. -/
noncomputable def receptionAddress {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (w : TUpperNonTrivialZetaZero) : ℤ :=
  countingAddress w (nextCountedAnchor S)

/-- Rôle D — **état de réception** : la cellule de la Tour de `w` qui contient la
cible produite par `S`. Sélectionné par la sortie de la transition, non lu sur `w`. -/
noncomputable def receptionState {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (w : TUpperNonTrivialZetaZero) :
    TTrueHarmonicTowerState w :=
  countingState w (nextCountedAnchor S)

theorem thm_receptionState_address {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (w : TUpperNonTrivialZetaZero) :
    stateAddress (receptionState S w) = receptionAddress S w :=
  thm_countingState_address w _

theorem thm_receptionState_def {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (w : TUpperNonTrivialZetaZero) :
    receptionState S w = towerStateAt w (receptionAddress S w) := rfl

theorem thm_nextCountedAnchor_pos {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) : (0 : ℝ) < (nextCountedAnchor S : ℝ) := by
  exact_mod_cast (thm_primeAtRank_isPrime (countedPlace S)).pos

/-- La cellule de réception contient la cible : `C⁻ < p(y) ≤ C⁺`. -/
theorem thm_reception_contains_target {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (w : TUpperNonTrivialZetaZero) :
    (receptionState S w).contactMinus < (nextCountedAnchor S : ℝ) ∧
      (nextCountedAnchor S : ℝ) ≤ (receptionState S w).contactPlus :=
  thm_countingCell_contains w _ (thm_nextCountedAnchor_pos S)

/-- **Progression par construction de la réception.** Pour tout état
d'observation `S` et toute Tour de réception `w` — y compris `w = z`, et sans
aucune relation entre `z` et `w` — la réception progresse. La progression est
une propriété de la sélection par la sortie, pas une propriété du membre `w`. -/
theorem thm_reception_progression {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (w : TUpperNonTrivialZetaZero) :
    PGrammaticalProgression S (receptionState S w) := by
  rw [thm_progression_iff_nextAnchor_le]
  exact (thm_reception_contains_target S w).2

/-- Cas `w = z` : la réception dans la Tour de `z` elle-même progresse aussi. -/
theorem thm_reception_progression_self {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    PGrammaticalProgression S (receptionState S z) :=
  thm_reception_progression S z

/-! ## 2. La chaîne est une suite d'états de réception -/

/-- **Connexion définitionnelle** : sur un passage consécutif, l'état de chaîne du
suivant est l'état de réception de la transition engagée par l'état de chaîne du
précédent. `chainState w` est un rôle D. -/
theorem thm_chainState_eq_receptionState {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    chainState w = receptionState (chainState z) w := by
  change countingState w (countingAnchor w : ℝ) =
    countingState w (nextCountedAnchor (chainState z) : ℝ)
  rw [thm_countingAnchor_of_consecutive hc]

theorem thm_chainAddress_eq_receptionAddress {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    chainAddress w = receptionAddress (chainState z) w := by
  change countingAddress w (countingAnchor w : ℝ) =
    countingAddress w (nextCountedAnchor (chainState z) : ℝ)
  rw [thm_countingAnchor_of_consecutive hc]

/-- La progression de la chaîne est le cas particulier `S = chainState z` de la
progression par construction de la réception. -/
theorem thm_chain_progression_of_reception {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    PGrammaticalProgression (chainState z) (chainState w) := by
  rw [thm_chainState_eq_receptionState hc]
  exact thm_reception_progression _ w

/-! ## 3. L'observation synchronisée : `w` lu au barreau de `S` -/

/-- **Observation synchronisée** (jumeau OFF) : l'état de la Tour de `w` au barreau
de `S`. C'est l'objet des cas A24 et de la géométrie OFF (A12–A13). -/
noncomputable def syncState {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (w : TUpperNonTrivialZetaZero) :
    TTrueHarmonicTowerState w :=
  towerStateAt w (stateAddress S)

theorem thm_syncState_address {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (w : TUpperNonTrivialZetaZero) :
    stateAddress (syncState S w) = stateAddress S :=
  thm_towerStateAt_address w _

theorem thm_syncState_sameRung {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (w : TUpperNonTrivialZetaZero) :
    PSameRung S (syncState S w) := by
  unfold PSameRung
  rw [thm_syncState_address]

/-- A13 sur l'observation synchronisée : à même hauteur, `w` lu au barreau de `S`
recouvre la cellule de `S`. -/
theorem thm_sameHeight_sync_insideCell {z w : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    (syncState S w).contactMinus < S.contactPlus :=
  thm_sameRung_sameHeight_insideCell S _ hH (thm_syncState_sameRung S w)

/-- Rôle B sur l'observation synchronisée : la place de `w` au barreau de `S` est
au plus celle de `S` (égale — cas 1 — ou strictement plus petite — cas 2). -/
theorem thm_sameHeight_sync_countedPlace_le {z w : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z)
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    countedPlace (syncState S w) ≤ countedPlace S := by
  rw [thm_countedPlace_eq_at_address S]
  exact thm_sameHeight_sameRung_countedPlace_le hprec hH (stateAddress S)

/-- A24 (cas 1 et 2 réunis) sur l'observation synchronisée : à même hauteur, `w` lu
au barreau de `S` n'a pas progressé. -/
theorem thm_sameHeight_sync_noProgression {z w : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z)
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    ¬ PGrammaticalProgression S (syncState S w) :=
  thm_sameHeight_sameRung_noProgression S _ hprec hH (thm_syncState_sameRung S w)

/-! ## 4. Transport entre les deux rôles de `w` -/

/-- **Transport observation → réception.** À même hauteur, pour tout état
d'observation `S` de `z`, l'adresse de réception dans la Tour de `w` dépasse
strictement l'adresse de `S`. Preuve : `C⁺(w, k) < C⁺(z, k) = C⁺(S) < p(y) ≤
C⁺(w, réception)` et la monotonie du contact supérieur en l'adresse. -/
theorem thm_sameHeight_receptionAddress_gt {z w : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z)
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    stateAddress S < receptionAddress S w := by
  by_contra hnot
  have hle : receptionAddress S w ≤ stateAddress S := not_lt.mp hnot
  have h1 : (nextCountedAnchor S : ℝ) ≤ contactPlusAt w (receptionAddress S w) :=
    (thm_reception_contains_target S w).2
  have h2 : contactPlusAt w (receptionAddress S w) ≤ contactPlusAt w (stateAddress S) :=
    thm_contactPlusAt_mono w hle
  have h3 : contactPlusAt w (stateAddress S) < contactPlusAt z (stateAddress S) :=
    thm_sameHeight_contactPlus_lt hprec hH _
  have h4 : contactPlusAt z (stateAddress S) < (nextCountedAnchor S : ℝ) := by
    rw [← thm_state_contactPlus_eq_contactPlusAt S]
    exact thm_contactPlus_lt_nextCountedAnchor S
  linarith

/-- L'avance d'adresse de la chaîne (`thm_sameHeight_chain_addressAdvance`) est le
cas particulier `S = chainState z` du transport observation → réception : c'est un
théorème sur la sélection récursive, non un théorème intrinsèque sur la façon
dont deux Tours de même hauteur sont observées. -/
theorem thm_chain_addressAdvance_of_reception {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    chainAddress z < chainAddress w := by
  rw [thm_chainAddress_eq_receptionAddress hc, ← thm_chainState_address z]
  exact thm_sameHeight_receptionAddress_gt (chainState z) hc.1 hH

/-- **Forme générale du transport.** À même hauteur, *tout* état `Sw` de `w` qui a
progressé par rapport à `S` est strictement au-dessus du barreau de `S` : aucun
choix de représentation ne peut placer un état progressé de `w` au barreau de `z`.
(Pour `Sw = receptionState S w` c'est `thm_sameHeight_receptionAddress_gt`.) -/
theorem thm_sameHeight_progression_addressGt {z w : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w)
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1)
    (hprog : PGrammaticalProgression S Sw) : stateAddress S < stateAddress Sw := by
  by_contra hnot
  have hle : stateAddress Sw ≤ stateAddress S := not_lt.mp hnot
  rw [thm_progression_iff_nextAnchor_le] at hprog
  have h1 : Sw.contactPlus = contactPlusAt w (stateAddress Sw) :=
    thm_state_contactPlus_eq_contactPlusAt Sw
  have h2 : contactPlusAt w (stateAddress Sw) ≤ contactPlusAt w (stateAddress S) :=
    thm_contactPlusAt_mono w hle
  have h3 : contactPlusAt w (stateAddress S) < contactPlusAt z (stateAddress S) :=
    thm_sameHeight_contactPlus_lt hprec hH _
  have h4 : contactPlusAt z (stateAddress S) < (nextCountedAnchor S : ℝ) := by
    rw [← thm_state_contactPlus_eq_contactPlusAt S]
    exact thm_contactPlus_lt_nextCountedAnchor S
  linarith

/-- **Les deux états de `w` sont toujours distincts** à même hauteur, quel que soit
l'état d'observation `S` de `z`. -/
theorem thm_sameHeight_sync_ne_reception {z w : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z)
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    syncState S w ≠ receptionState S w := by
  intro h
  have ha := congrArg stateAddress h
  rw [thm_syncState_address, thm_receptionState_address] at ha
  exact absurd ha (ne_of_lt (thm_sameHeight_receptionAddress_gt S hprec hH))

/-- Forme en adresses : l'observation synchronisée et la réception ne sont jamais
au même barreau. -/
theorem thm_sameHeight_sync_reception_notSameRung {z w : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z)
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    ¬ PSameRung (syncState S w) (receptionState S w) := by
  unfold PSameRung
  rw [thm_syncState_address, thm_receptionState_address]
  exact ne_of_lt (thm_sameHeight_receptionAddress_gt S hprec hH)

/-! ## 5. Composition avec rôles séparés -/

/-- **Résidu exact, rôles séparés.** La dichotomie OFF (sur `syncState S w`) et la
progression (sur `receptionState S w`) ferment en `False` exactement sous
l'identification des deux états de `w`. Cette identification est réfutée pour
tout `S` par `thm_sameHeight_sync_ne_reception` : le résidu est vide de témoin. -/
theorem thm_roles_residue {z w : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z)
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1)
    (hid : syncState S w = receptionState S w) : False := by
  apply thm_sameHeight_sync_noProgression S hprec hH
  rw [hid]
  exact thm_reception_progression S w

/-- **Compatibilité, rôles séparés** : pour tout état d'observation `S` de `z`, à
même hauteur, la réception progresse, l'observation synchronisée ne progresse
pas, et les deux états de `w` sont distincts (réception strictement au-dessus). -/
theorem thm_roles_compatible {z w : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z)
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    PGrammaticalProgression S (receptionState S w) ∧
      ¬ PGrammaticalProgression S (syncState S w) ∧
      stateAddress (syncState S w) < stateAddress (receptionState S w) :=
  ⟨thm_reception_progression S w, thm_sameHeight_sync_noProgression S hprec hH, by
    rw [thm_syncState_address, thm_receptionState_address]
    exact thm_sameHeight_receptionAddress_gt S hprec hH⟩

end RHV5Fresh
