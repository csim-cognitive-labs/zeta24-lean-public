/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.CountingChain
import RHV5Fresh.Prime.HeightEventPrimeGap

/-!
# Diagnostic — la hauteur ne fixe pas l'adresse ; les deux comptages divergent
exactement à même hauteur

Question posée : la fidélité Tour/fibre lie-t-elle `rZeroHeight w − rZeroHeight z`
à `chainAddress w − chainAddress z` ? Ce module ne pose aucune hypothèse ; il
compile ce que les objets existants disent réellement.

1. **La hauteur ne fixe rien sur l'adresse.** Pour tout `z` et tout `k : ℤ`,
   `towerStateAt z k` est un état authentique d'adresse `k`. À même hauteur,
   tout déplacement d'adresse `d : ℤ` est donc réalisé par un couple d'états
   authentiques (`thm_sameHeight_anyAddressDisplacement`). Aucun théorème de la
   Tour ou de la fibre ne peut relier `ΔT = 0` à `Δk` sans un sélecteur.

2. **Le seul sélecteur formalisé est la chaîne**, indexée par l'index zéro-source
   (membre-sensible). Le comptage d'événements de hauteur (`RHV4`,
   `HeightEventPrimeGap`) est indexé par la hauteur (β-aveugle). Sur un passage
   consécutif de même hauteur, ces deux index **divergent** : l'index membre
   avance de un, l'index de hauteur reste égal
   (`thm_sameHeight_passage_indices_diverge`).

3. **Conséquence sur les premiers** : à même hauteur, l'occurrence `M^Z=M` du
   nœud de hauteur est la même pour les deux membres, tandis que l'ancre de
   chaîne avance strictement (`thm_sameHeight_passage_heightPrime_eq_chainAnchor_lt`).

Le raccord demandé (« ΔT = 0 ⇒ Δk = 0 » sur les états de chaîne, ou « ΔT = 0 ⇒
même ancre ») n'est donc dérivable d'aucun objet existant : composé avec
`thm_sameHeight_chain_addressAdvance`, il donnerait immédiatement l'absence de
passage de même hauteur. Il n'est pas posé ici.
-/

namespace RHV5Fresh
open RHV3Lean

/-! ## 1. La hauteur ne contraint pas l'adresse -/

/-- À même hauteur, tout déplacement d'adresse est réalisé par deux états
authentiques : la géométrie de Tour seule n'impose aucune relation `ΔT ↦ Δk`. -/
theorem thm_sameHeight_anyAddressDisplacement (z w : TUpperNonTrivialZetaZero)
    (_hH : rZeroHeight w.1 = rZeroHeight z.1) (d : ℤ) :
    ∃ (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w),
      stateAddress Sw - stateAddress Sz = d :=
  ⟨towerStateAt z 0, towerStateAt w d, by
    rw [thm_towerStateAt_address, thm_towerStateAt_address]; simp⟩

/-! ## 2. Les deux index divergent exactement à même hauteur -/

/-- Sur un passage consécutif de même hauteur : l'index zéro-source (membre)
avance de un, l'index d'événement de hauteur (β-aveugle) reste égal. -/
theorem thm_sameHeight_passage_indices_diverge {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    nZeroSourceIndex w.1 = nZeroSourceIndex z.1 + 1 ∧
      nZeroHeightEventIndex (tZeroHeightEvent w) = nZeroHeightEventIndex (tZeroHeightEvent z) :=
  ⟨thm_zeroSourceIndex_succ_of_consecutive z.2 hc, thm_heightEventIndex_eq_of_sameHeight hH⟩

/-! ## 3. Même premier de hauteur, ancre de chaîne strictement plus loin -/

/-- À même hauteur, l'occurrence `M^Z=M` du nœud de hauteur est commune aux deux
membres, mais l'ancre de chaîne du second est strictement au-delà de celle du
premier (elle dépasse même `C⁺(z)`). -/
theorem thm_sameHeight_passage_heightPrime_eq_chainAnchor_lt {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    nHeightEventMZOccurrence (tZeroHeightEvent w) = nHeightEventMZOccurrence (tZeroHeightEvent z) ∧
      countingAnchor z < countingAnchor w := by
  refine ⟨thm_sameHeight_sameReconstructedPrime hH, ?_⟩
  have h1 := (thm_chain_anchor_in_cell z).2
  have h2 := thm_chain_exit hc
  exact_mod_cast lt_of_le_of_lt h1 h2

end RHV5Fresh
