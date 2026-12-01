/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Event.Foundation
import RHV5Fresh.Tower.StateAddress

/-!
# P3 — EV → Tour propre → état → contacts/cellule : ce que la Tour conserve de EV

Chaîne (maître sémantique §1-T, S3, S5 ; math §2) :

```
z → EV(z) → trueTowerOf z → état(z,k) = towerStateAt z k → contacts / cellule
```

Ce que la Tour conserve de EV — exactement :

* **le membre entier `(β,T)`** : tout état authentique décode `(β,T)` de son membre par
  ses seuls deux contacts (T1 : `thm_P3_T1_state_transports_member`) ; deux états de
  mêmes contacts sont des états du même membre ;
* **donc la clé d'ordre canonique** `(T,β)` de P0 (`thm_P3_state_decodes_orderKey`) et
  l'ordre entre membres lu sur leurs états (`thm_P3_states_order_iff`) ;
* **donc EV lui-même** (`thm_P3_same_contacts_same_event`) et sa progression sur deux
  membres consécutifs (`thm_P3_consecutive_states_read_succ`).

Ce que la Tour **n'ajoute pas** à EV : sa coordonnée interne `k` (adresse). Deux états
de la même Tour à des adresses distinctes ont des contacts distincts mais lisent la même
clé d'ordre, donc le même EV (`thm_P3_address_is_not_event`). La Tour est une lecture de
EV, pas un second événement (S3, S5).

Aucun premier, aucune fibre, aucun OFF, aucun terminal.
-/

namespace RHV5Fresh

open RHV3Lean

/-! ## T1 — l'état propre décode son membre (revalidé contre EV : conservé) -/

/-- **T1.** Les deux contacts d'un état authentique décodent `(β,T)` du membre. Énoncé
identique à `thm_T1_state_transports_member` (`Event/Transport.lean`), hébergé ici en
amont de toute fibre, comptage ou OFF. -/
theorem thm_P3_T1_state_transports_member {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    S.rDecodedRadialPosition = rZeroRadialPosition z.1 ∧
      S.rDecodedHeight = rZeroHeight z.1 :=
  ⟨S.thm_decodedRadialPosition_eq_zeroRadialPosition, S.thm_decodedHeight_eq_zeroHeight⟩

/-- **T1, injectivité.** Deux états qui décodent le même `(β,T)` sont des états du même
membre (P0 : les coordonnées déterminent le membre). -/
theorem thm_P3_T1_decoded_member_injective {z w : TUpperNonTrivialZetaZero}
    (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w)
    (hR : Sw.rDecodedRadialPosition = Sz.rDecodedRadialPosition)
    (hH : Sw.rDecodedHeight = Sz.rDecodedHeight) : w = z := by
  apply thm_P0_coordinates_determine_member
  · rw [← Sw.thm_decodedRadialPosition_eq_zeroRadialPosition,
      ← Sz.thm_decodedRadialPosition_eq_zeroRadialPosition]
    exact hR
  · rw [← Sw.thm_decodedHeight_eq_zeroHeight, ← Sz.thm_decodedHeight_eq_zeroHeight]
    exact hH

/-! ## La Tour conserve la clé d'ordre canonique -/

/-- Clé d'ordre lue sur un état par ses seuls contacts : `(T, β)` décodés. -/
noncomputable def stateOrderKey {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) : Lex (ℝ × ℝ) :=
  toLex (S.rDecodedHeight, S.rDecodedRadialPosition)

/-- **La Tour conserve l'ordre canonique** : la clé lue sur tout état est la clé du
membre (P0). -/
theorem thm_P3_state_decodes_orderKey {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    stateOrderKey S = fnZeroOrderKey z.1 := by
  unfold stateOrderKey fnZeroOrderKey
  rw [S.thm_decodedHeight_eq_zeroHeight, S.thm_decodedRadialPosition_eq_zeroRadialPosition]

/-- L'ordre entre deux membres est lisible sur n'importe quels états de leurs Tours. -/
theorem thm_P3_states_order_iff {a b : TUpperNonTrivialZetaZero}
    (Sa : TTrueHarmonicTowerState a) (Sb : TTrueHarmonicTowerState b) :
    stateOrderKey Sa < stateOrderKey Sb ↔ a < b := by
  rw [thm_P3_state_decodes_orderKey, thm_P3_state_decodes_orderKey]
  exact Iff.rfl

/-! ## La Tour conserve EV -/

/-- **Mêmes contacts ⇒ même membre ⇒ même EV.** Les contacts/cellule d'un état
déterminent l'événement canonique. -/
theorem thm_P3_same_contacts_same_event {z w : TUpperNonTrivialZetaZero}
    (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w)
    (hMinus : Sz.contactMinus = Sw.contactMinus)
    (hPlus : Sz.contactPlus = Sw.contactPlus) :
    w = z ∧ sCanonicalEvent w = sCanonicalEvent z := by
  have h : z = w :=
    TTrueHarmonicTowerState.thm_same_true_contacts_same_member Sz Sw hMinus hPlus
  exact ⟨h.symm, by rw [h]⟩

/-- **Même clé décodée ⇒ même EV.** -/
theorem thm_P3_same_orderKey_same_event {z w : TUpperNonTrivialZetaZero}
    (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w)
    (h : stateOrderKey Sw = stateOrderKey Sz) :
    sCanonicalEvent w = sCanonicalEvent z := by
  rw [thm_P3_state_decodes_orderKey, thm_P3_state_decodes_orderKey] at h
  rw [Subtype.ext (thm_zeroOrderKey_injective h)]

/-- La cellule d'un état est bornée par ses deux contacts, qui décodent le membre :
la cellule ne porte rien de plus que EV et la coordonnée interne de la Tour. -/
theorem thm_P3_cell_decodes_member {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    S.terminalCell.rLeftEndpoint = S.contactMinus ∧
      S.terminalCell.rRightEndpoint = S.contactPlus ∧
        Complex.mk S.rDecodedRadialPosition S.rDecodedHeight = cZeroSupport z.1 :=
  ⟨rfl, rfl, S.thm_contacts_decode_same_member⟩

/-! ## z → EV(z) → trueTowerOf z → état(z,k) → contacts : composition explicite -/

/-- **Chaîne P3 sur la Tour propre.** À toute adresse `k`, l'état `towerStateAt z k` de
la Tour intrinsèque `trueTowerOf z` porte : ses contacts aux incidences `k, k+1`, son
adresse `k`, la largeur `π/T`, et il décode `(β,T)` et la clé d'ordre du membre. -/
theorem thm_P3_tower_state_chain (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    (towerStateAt z k).contactMinus = (trueTowerOf z).incidence k ∧
      (towerStateAt z k).contactPlus = (trueTowerOf z).incidence (k + 1) ∧
        stateAddress (towerStateAt z k) = k ∧
          Real.log (towerStateAt z k).contactPlus - Real.log (towerStateAt z k).contactMinus =
            Real.pi / rZeroHeight z.1 ∧
            stateOrderKey (towerStateAt z k) = fnZeroOrderKey z.1 :=
  ⟨rfl, rfl, thm_towerStateAt_address z k, (towerStateAt z k).consecutive_width,
    thm_P3_state_decodes_orderKey _⟩

/-- **L'adresse de Tour n'est pas l'événement.** Deux états de la même Tour à des
adresses distinctes ont des contacts distincts (la coordonnée interne bouge) mais
lisent la même clé d'ordre, donc le même EV (l'événement ne bouge pas). -/
theorem thm_P3_address_is_not_event (z : TUpperNonTrivialZetaZero) {k l : ℤ}
    (hkl : k ≠ l) :
    (towerStateAt z k).contactMinus ≠ (towerStateAt z l).contactMinus ∧
      stateOrderKey (towerStateAt z k) = stateOrderKey (towerStateAt z l) := by
  refine ⟨fun h => hkl ?_, ?_⟩
  · have h1 := thm_stateAddress_minus (towerStateAt z k)
    rw [thm_towerStateAt_address] at h1
    have h2 := thm_stateAddress_minus (towerStateAt z l)
    rw [thm_towerStateAt_address] at h2
    exact thm_logIncidence_injective z (h1.symm.trans (h ▸ h2))
  · rw [thm_P3_state_decodes_orderKey, thm_P3_state_decodes_orderKey]

/-- **Progression lue par la Tour.** Sur deux membres consécutifs, tout état de la Tour
de `a` et tout état de la Tour de `b` lisent des clés ordonnées, et l'événement de `b`
est le successeur de l'événement de `a` (P2) : la Tour transporte la progression sans
la modifier. -/
theorem thm_P3_consecutive_states_read_succ {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1)
    (Sa : TTrueHarmonicTowerState a) (Sb : TTrueHarmonicTowerState b) :
    stateOrderKey Sa < stateOrderKey Sb ∧
      sCanonicalEvent b = fnEventSucc a (sCanonicalEvent a) ∧
        nEventIndex (sCanonicalEvent b) = nEventIndex (sCanonicalEvent a) + 1 :=
  ⟨(thm_P3_states_order_iff Sa Sb).mpr ((thm_P0_consecutive_iff a b).mp hab).1,
    thm_P2_consecutive_event_succ hab, thm_P2_consecutive_eventIndex_succ hab⟩

end RHV5Fresh
