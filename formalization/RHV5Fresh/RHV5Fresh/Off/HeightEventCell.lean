/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.SameHeightTowerShift
import RHV5Fresh.Off.GeometricSelectorScope
import RHV5Fresh.Event.SameEventRaccord

/-!
# La cellule de l'événement de hauteur — même premier pour la seconde Tour

Piste imposée (2026-09-19) : la seconde Tour d'une paire OFF `(a,b)` de même hauteur et
ses contacts lisent le **même premier** que la première. Ce module compile cette lecture
comme une **lecture** (pas une `Prop`, pas une loi) et donne sa portée exacte.

## Deux lectures d'un membre `z`, toutes deux compilées

| lecture | comptage | cellule | premier lu |
|---|---|---|---|
| membre (`M^Z=M`, index `n`) | `n(z)` membres en dessous | `canonicalState z` | `p(n(z))` |
| événement de hauteur (index `h`) | `h(z)` hauteurs en dessous | `heightEventState z` | `p(h(z))` |

`n = h + d` (`thm_M1_member_eq_height_add_fibreLater`) ; les deux lectures coïncident
exactement quand `d(z) = 0`.

## Ce que la seconde Tour lit

Pour `(a,b)` consécutifs de même hauteur (paire OFF, `thm_M1_offPair_defect_succ`) :

* `heightEventState a` et `heightEventState b` lisent le **même premier** `p(h)`
  (`thm_sameHeight_heightEventState_samePrime`) — c'est la lecture « même premier pour la
  seconde Tour », compilée sans hypothèse ;
* `memberMZOccurrence b = p(n(a)+1) = p(h + d(b))` avec `d(b) ≥ 1`, donc
  `memberMZOccurrence b ≠ p(h)` (`thm_offPair_member_reading_ne_heightEvent_reading`).

Le point de contradiction demandé — « la cellule de `b` lit `Occ_MZ(b)` ET lit `p(h)` » —
exige l'identité `Occ_MZ(z) = premier lu sur la cellule d'événement de hauteur de `z``,
i.e. `n(z) = h(z)`, pour le membre `b`. Cette identité est compilée pour `d(z) = 0`
(`thm_M1_preOff_same_reading`), fausse pour `b` par `d(b) ≥ 1`, et sa forme universelle est
`thm_S3_heightWeld_implies_riemannHypothesis`. Elle est le résidu, reporté tel quel.
-/

namespace RHV5Fresh

open RHV3Lean

/-! ## 1. La cellule de l'événement de hauteur -/

/-- Premier de l'événement de hauteur de `z` (lecture `M^Z`, index de hauteur). -/
noncomputable def heightEventPrime (z : TUpperNonTrivialZetaZero) : ℕ :=
  nHeightEventMZOccurrence (heightEventOf z)

theorem thm_heightEventPrime_eq (z : TUpperNonTrivialZetaZero) :
    heightEventPrime z = fnPrimeAtRank (nZeroHeightEventIndex (heightEventOf z)) := by
  unfold heightEventPrime
  rw [thm_heightEventMZOccurrence_eq_canonicalPrime_unconditional, nHeightEventCanonicalPrime]

theorem thm_heightEventPrime_pos (z : TUpperNonTrivialZetaZero) :
    (0 : ℝ) < heightEventPrime z := by
  rw [thm_heightEventPrime_eq]
  exact_mod_cast (thm_primeAtRank_isPrime _).pos

/-- Cellule de la Tour de `z` où le comptage atteint le premier de son événement de
hauteur. Même producteur (`countingState`) que `canonicalState`, index de hauteur au lieu
de l'index membre. -/
noncomputable def heightEventState (z : TUpperNonTrivialZetaZero) :
    TTrueHarmonicTowerState z :=
  countingState z (heightEventPrime z)

theorem thm_heightEventState_contains (z : TUpperNonTrivialZetaZero) :
    (heightEventState z).contactMinus < heightEventPrime z ∧
      (heightEventPrime z : ℝ) ≤ (heightEventState z).contactPlus :=
  thm_countingCell_contains z _ (thm_heightEventPrime_pos z)

/-! ## 2. Même hauteur ⇒ même premier lu sur les deux Tours -/

theorem thm_sameHeight_heightEventPrime_eq {z w : TUpperNonTrivialZetaZero}
    (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    heightEventPrime w = heightEventPrime z :=
  thm_rhv4_betaChange_does_not_increment_primeEvent hH

/-- **Même premier pour la seconde Tour** : à même hauteur, les cellules d'événement de
hauteur des deux Tours contiennent le même premier. -/
theorem thm_sameHeight_heightEventState_samePrime {z w : TUpperNonTrivialZetaZero}
    (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    (heightEventState z).contactMinus < heightEventPrime z ∧
      (heightEventPrime z : ℝ) ≤ (heightEventState z).contactPlus ∧
      (heightEventState w).contactMinus < heightEventPrime z ∧
      (heightEventPrime z : ℝ) ≤ (heightEventState w).contactPlus := by
  obtain ⟨h1, h2⟩ := thm_heightEventState_contains z
  obtain ⟨h3, h4⟩ := thm_heightEventState_contains w
  rw [thm_sameHeight_heightEventPrime_eq hH] at h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-! ## 3. Rapport à la lecture membre -/

/-- Quand aucun membre antérieur ne partage la hauteur, la cellule d'événement de hauteur
est la cellule canonique (même premier, même barreau). -/
theorem thm_heightEventState_eq_canonicalState_of_noFibreLater (z : TUpperNonTrivialZetaZero)
    (hd : nFibreLaterCount z = 0) :
    heightEventState z = canonicalState z := by
  unfold heightEventState canonicalState heightEventPrime
  rw [(thm_M1_preOff_same_reading z hd).2]

/-- Sur la paire OFF `(a,b)` : même premier de hauteur, mais la lecture membre de `b` est
un autre premier. -/
theorem thm_offPair_member_reading_ne_heightEvent_reading (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1) :
    ∃ a b : TUpperNonTrivialZetaZero,
      PZeroMembersConsecutive a.1 b.1 ∧ rZeroHeight b.1 = rZeroHeight a.1 ∧
      heightEventPrime b = heightEventPrime a ∧
      (heightEventState b).contactMinus < heightEventPrime a ∧
      (heightEventPrime a : ℝ) ≤ (heightEventState b).contactPlus ∧
      memberMZOccurrence b = fnPrimeAtRank (nZeroSourceIndex a.1 + 1) ∧
      memberMZOccurrence b ≠ heightEventPrime b := by
  obtain ⟨a, b, hab, haH, hbH, hn, -, hd, -⟩ := thm_M1_offPair_defect_succ z hOff
  have hH : rZeroHeight b.1 = rZeroHeight a.1 := hbH.trans haH.symm
  have hP := thm_sameHeight_heightEventPrime_eq hH
  obtain ⟨-, -, h3, h4⟩ := thm_sameHeight_heightEventState_samePrime hH
  refine ⟨a, b, hab, hH, hP, h3, h4, ?_, ?_⟩
  · rw [thm_S4_MZ_read, hn]
  · rw [thm_S4_MZ_read, thm_heightEventPrime_eq, thm_M1_member_eq_height_add_fibreLater]
    intro hEq
    have := thm_primeAtRank_strictMono.injective hEq
    omega

/-- **Résidu exact** : si la lecture membre de tout membre est le premier de sa cellule
d'événement de hauteur, alors RH. C'est la soudure S3 `n = h`, jamais une prémisse. -/
theorem thm_heightEventReading_weld_implies_riemannHypothesis
    (hW : ∀ z : TUpperNonTrivialZetaZero, memberMZOccurrence z = heightEventPrime z) :
    RiemannHypothesis := by
  apply thm_S3_heightWeld_implies_riemannHypothesis
  intro z
  have h := hW z
  rw [thm_S4_MZ_read, thm_heightEventPrime_eq] at h
  exact thm_primeAtRank_strictMono.injective h

end RHV5Fresh
