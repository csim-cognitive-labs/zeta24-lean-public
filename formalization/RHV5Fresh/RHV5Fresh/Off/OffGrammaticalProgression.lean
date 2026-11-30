/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.SameRungCounting
import RHV5Fresh.Off.OffSameHeightPassage

/-!
# Passage OFF : progression grammaticale vers le prochain événement premier

Le non-recouvrement des cellules (`PCellExit`) est remplacé par la seule
propriété réellement nécessaire au passage : **la progression grammaticale**.
Le contact `C⁺` de l'état de `z` engage un écart premier dont le premier droit
est `p(y) = nextCountedAnchor`, à distance `J = minimalJump > 0`. Le passage
progresse si le contact `C⁺` du suivant atteint ce premier :
`C⁺(z) + J(z) ≤ C⁺(w)`. C'est exactement ce que la chaîne de comptage prouve sur
tout passage consécutif (`thm_chain_contactPlus_advance`), et c'est équivalent à
« la place comptée avance strictement ».

Sur un couple OFF (même hauteur, `β_z < β_w`) lu au **même barreau** `k`, les
deux cas de `thm_sameHeight_sameRung_countedPlace_eq_iff_noPrimeInWindow` sont
traités exhaustivement :

* **Cas 1** — aucun premier dans `(C⁺(w), C⁺(z)]` : les deux branches engagent le
  même écart, visent le même successeur `q`, avec `J(w) = J(z) + (C⁺(z) − C⁺(w))`
  strictement plus grand ; `C⁺(w) < q` : la branche de `w` n'a pas progressé.
* **Cas 2** — un premier `p` dans la fenêtre : `w` engage un écart **strictement
  antérieur** (`q(w) ≤ p ≤ C⁺(z) < q(z)`), alors que `w` est le membre postérieur.
  Inversion d'ordre entre membres et histoire première : pas de progression.

Les deux cas ferment sur les mêmes états et les mêmes événements, sans imposer
ni même membre, ni même ancre, ni même adresse de chaîne, ni non-recouvrement.
§6 (A25) tente la composition inconditionnelle de `thm_chain_progression` avec
ces deux cas, sans aucune loi ni égalité de barreau postulée : le seul terme
manquant est `chainAddress z = chainAddress w`, réfuté par
`thm_sameHeight_chain_addressAdvance`. Aucune prémisse n'est posée.
-/

namespace RHV5Fresh
open RHV3Lean

/-! ## 1. Progression grammaticale d'un passage -/

/-- **Progression grammaticale** : le contact `C⁺` du suivant atteint le premier
droit de l'écart engagé par `C⁺(z)`, i.e. `C⁺(z) + J(z) ≤ C⁺(w)`. -/
def PGrammaticalProgression {z w : TUpperNonTrivialZetaZero}
    (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w) : Prop :=
  Sz.contactPlus + minimalJump Sz ≤ Sw.contactPlus

theorem thm_progression_iff_nextAnchor_le {z w : TUpperNonTrivialZetaZero}
    (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w) :
    PGrammaticalProgression Sz Sw ↔ (nextCountedAnchor Sz : ℝ) ≤ Sw.contactPlus := by
  unfold PGrammaticalProgression minimalJump
  constructor <;> intro h <;> linarith

/-- La progression est exactement l'avance stricte de la place comptée. -/
theorem thm_progression_iff_countedPlace_lt {z w : TUpperNonTrivialZetaZero}
    (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w) :
    PGrammaticalProgression Sz Sw ↔ countedPlace Sz < countedPlace Sw := by
  rw [thm_progression_iff_nextAnchor_le, thm_countedPlace_eq_edgeRank Sw]
  unfold nextCountedAnchor
  have hdual := thm_edgeRank_le_iff_lt_primeAtRank Sw.contactPlus_pos.le (countedPlace Sz)
  constructor
  · intro h
    by_contra hnot
    exact absurd h (not_le.mpr (hdual.mp (not_lt.mp hnot)))
  · intro h
    by_contra hnot
    have := hdual.mpr (not_le.mp hnot)
    omega

/-- La chaîne de comptage progresse sur tout passage consécutif. -/
theorem thm_chain_progression {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    PGrammaticalProgression (chainState z) (chainState w) :=
  thm_chain_contactPlus_advance hc

/-! ## 2. Un état est la cellule de sa propre adresse -/

theorem thm_state_contactPlus_eq_contactPlusAt {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) : S.contactPlus = contactPlusAt z (stateAddress S) := by
  have h := thm_stateAddress_plus S
  unfold contactPlusAt
  rw [(trueTowerOf z).incidence_eq, ← h, Real.exp_log S.contactPlus_pos]

theorem thm_countedPlace_eq_at_address {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    countedPlace S = countedPlace (towerStateAt z (stateAddress S)) := by
  rw [thm_countedPlace_eq_edgeRank, thm_countedPlace_eq_edgeRank,
    thm_state_contactPlus_eq_contactPlusAt S]
  rfl

/-! ## 3. Cas 1 — aucun premier entre les deux contacts supérieurs -/

/-- **Cas 1.** Même écart engagé, même successeur `q`, saut de `w` strictement plus
grand (`J(w) = J(z) + (C⁺(z) − C⁺(w))`), et `w` n'a pas progressé. -/
theorem thm_offCase1_sameEvent_noProgression {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ)
    (hno : ∀ p : ℕ, Nat.Prime p → contactPlusAt w k < p → contactPlusAt z k < p) :
    engagedEvent (towerStateAt w k) = engagedEvent (towerStateAt z k) ∧
      nextCountedAnchor (towerStateAt w k) = nextCountedAnchor (towerStateAt z k) ∧
      minimalJump (towerStateAt w k) =
        minimalJump (towerStateAt z k) + (contactPlusAt z k - contactPlusAt w k) ∧
      0 < contactPlusAt z k - contactPlusAt w k ∧
      ¬ PGrammaticalProgression (towerStateAt z k) (towerStateAt w k) := by
  have heq := (thm_sameHeight_sameRung_countedPlace_eq_iff_noPrimeInWindow hprec hH k).mpr hno
  have hq := (thm_sameHeight_sameRung_samePointedPrime k heq).2
  have hlt := thm_sameHeight_contactPlus_lt hprec hH k
  refine ⟨?_, hq, ?_, by linarith, ?_⟩
  · unfold engagedEvent; rw [heq]
  · unfold minimalJump; rw [hq]
    change (nextCountedAnchor (towerStateAt z k) : ℝ) - contactPlusAt w k =
      (nextCountedAnchor (towerStateAt z k) : ℝ) - contactPlusAt z k +
        (contactPlusAt z k - contactPlusAt w k)
    ring
  · rw [thm_progression_iff_countedPlace_lt]; omega

/-! ## 4. Cas 2 — un premier entre les deux contacts supérieurs -/

/-- **Cas 2.** Le membre postérieur `w` engage un écart strictement antérieur :
`q(w) ≤ p ≤ C⁺(z) < q(z)`, place de `w` strictement plus petite ; pas de progression. -/
theorem thm_offCase2_earlierEvent_noProgression {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ)
    {p : ℕ} (hp : Nat.Prime p) (hpw : contactPlusAt w k < p) (hpz : (p : ℝ) ≤ contactPlusAt z k) :
    countedPlace (towerStateAt w k) < countedPlace (towerStateAt z k) ∧
      nextCountedAnchor (towerStateAt w k) ≤ p ∧
      (p : ℝ) < (nextCountedAnchor (towerStateAt z k) : ℝ) ∧
      ¬ PGrammaticalProgression (towerStateAt z k) (towerStateAt w k) := by
  have hle := thm_sameHeight_sameRung_countedPlace_le hprec hH k
  have hne : countedPlace (towerStateAt w k) ≠ countedPlace (towerStateAt z k) := by
    intro heq
    have := (thm_sameHeight_sameRung_countedPlace_eq_iff_noPrimeInWindow hprec hH k).mp heq p hp hpw
    linarith
  refine ⟨lt_of_le_of_ne hle hne, thm_nextCountedAnchor_minimal (towerStateAt w k) hp hpw,
    lt_of_le_of_lt hpz (thm_contactPlus_lt_nextCountedAnchor (towerStateAt z k)), ?_⟩
  rw [thm_progression_iff_countedPlace_lt]; omega

/-- Cas 2, lecture en événements : dès que `2 ≤ C⁺(w)`, le rang de l'écart engagé
par `w` est strictement inférieur à celui engagé par `z`. -/
theorem thm_offCase2_eventRank_lt {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ)
    (h2 : (2 : ℝ) ≤ contactPlusAt w k)
    {p : ℕ} (hp : Nat.Prime p) (hpw : contactPlusAt w k < p) (hpz : (p : ℝ) ≤ contactPlusAt z k) :
    (engagedEvent (towerStateAt w k)).rank < (engagedEvent (towerStateAt z k)).rank := by
  have hpos := thm_countedPlace_pos_of_two_le (towerStateAt w k) h2
  have hlt := (thm_offCase2_earlierEvent_noProgression hprec hH k hp hpw hpz).1
  unfold engagedEvent; simp only
  omega

/-! ## 5. Exhaustivité : au même barreau, aucun état ne progresse -/

/-- Les deux cas sont exhaustifs. -/
theorem thm_off_sameRung_cases {z w : TUpperNonTrivialZetaZero} (k : ℤ) :
    (∀ p : ℕ, Nat.Prime p → contactPlusAt w k < p → contactPlusAt z k < p) ∨
      ∃ p : ℕ, Nat.Prime p ∧ contactPlusAt w k < p ∧ (p : ℝ) ≤ contactPlusAt z k := by
  by_cases h : ∀ p : ℕ, Nat.Prime p → contactPlusAt w k < p → contactPlusAt z k < p
  · exact Or.inl h
  · right; push Not at h; exact h

/-- **Même hauteur, même barreau ⇒ pas de progression**, pour deux états
authentiques quelconques (pas seulement `towerStateAt`). -/
theorem thm_sameHeight_sameRung_noProgression {z w : TUpperNonTrivialZetaZero}
    (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w)
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1)
    (hR : PSameRung Sz Sw) : ¬ PGrammaticalProgression Sz Sw := by
  rw [thm_progression_iff_countedPlace_lt, thm_countedPlace_eq_at_address Sz,
    thm_countedPlace_eq_at_address Sw]
  unfold PSameRung at hR
  rw [← hR]
  have := thm_sameHeight_sameRung_countedPlace_le hprec hH (stateAddress Sz)
  omega

/-! ## 6. Tentative de composition inconditionnelle (A25) — aucune loi

On tente d'opposer directement `thm_chain_progression` (progression des états
de chaîne sur tout passage) aux deux cas exhaustifs (§4–§5, réunis dans
`thm_sameHeight_sameRung_noProgression`), sans poser d'égalité de barreau.

* Définitionnellement, `chainState z = towerStateAt z (chainAddress z)`
  (`thm_chainState_def`, `rfl`). Les états auxquels les deux cas s'appliquent
  sont `towerStateAt z k` et `towerStateAt w k` **au même `k`** ; les états de
  `thm_chain_progression` sont `towerStateAt z (chainAddress z)` et
  `towerStateAt w (chainAddress w)`.
* La composition laisse exactement un but : `chainAddress z = chainAddress w`
  (`thm_composition_residue` compile la composition sous ce but). Ce but n'est
  pas ouvert : il est réfuté par `thm_sameHeight_chain_addressAdvance`.
* Le seul transport existant entre `towerStateAt w (chainAddress z)` et
  `chainState w` est `thm_contactPlusAt_mono`, qui va dans le sens
  `C⁺(w, chainAddress z) ≤ C⁺(w, chainAddress w)` ; il rend les deux théorèmes
  **compatibles** (`thm_composition_compatible`) et n'en tire aucune contradiction.

Rien n'est postulé. Aucune loi ne remplace `PGrammaticalProgressionLaw`
(supprimée le 2026-09-18).

Correction architecturale (A26, `Off/PassageRoles.lean`) : `chainState w` est
l'état de **réception** de la transition engagée par `chainState z`
(`thm_chainState_eq_receptionState`) ; les deux cas s'appliquent à l'observation
**synchronisée** `syncState (chainState z) w`. Le but résiduel ci-dessous est la
forme, sur la chaîne, de l'identification `syncState S w = receptionState S w`,
réfutée pour tout état d'observation `S` (`thm_sameHeight_sync_ne_reception`). -/

/-- Les états de chaîne sont les états de Tour à l'adresse de chaîne (définitionnel). -/
theorem thm_chainState_def (z : TUpperNonTrivialZetaZero) :
    chainState z = towerStateAt z (chainAddress z) := rfl

/-- **Résidu exact de la composition** : progression de la chaîne contre absence de
progression au même barreau ferme si et seulement si les deux adresses de chaîne
coïncident. Le but résiduel `chainAddress z = chainAddress w` est le seul terme
manquant ; il est réfuté par `thm_sameHeight_chain_addressAdvance`. -/
theorem thm_composition_residue {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1)
    (hk : chainAddress z = chainAddress w) : False := by
  refine thm_sameHeight_sameRung_noProgression (chainState z) (chainState w) hc.1 hH ?_
    (thm_chain_progression hc)
  unfold PSameRung
  rw [thm_chainState_address, thm_chainState_address, hk]

/-- **Compatibilité** : au barreau de `z`, l'état de `w` ne progresse pas
(cas 1/2) ; à son propre barreau de chaîne, strictement plus haut, il progresse ;
le transport `thm_contactPlusAt_mono` ordonne les deux contacts dans le sens qui
rend ces trois faits simultanément vrais. -/
theorem thm_composition_compatible {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    ¬ PGrammaticalProgression (chainState z) (towerStateAt w (chainAddress z)) ∧
      PGrammaticalProgression (chainState z) (chainState w) ∧
      chainAddress z < chainAddress w ∧
      (towerStateAt w (chainAddress z)).contactPlus ≤ (chainState w).contactPlus := by
  refine ⟨?_, thm_chain_progression hc, thm_sameHeight_chain_addressAdvance hc hH, ?_⟩
  · exact thm_sameHeight_sameRung_noProgression (chainState z)
      (towerStateAt w (chainAddress z)) hc.1 hH
      (by unfold PSameRung; rw [thm_chainState_address, thm_towerStateAt_address])
  · exact thm_contactPlusAt_mono w (le_of_lt (thm_sameHeight_chain_addressAdvance hc hH))

end RHV5Fresh
