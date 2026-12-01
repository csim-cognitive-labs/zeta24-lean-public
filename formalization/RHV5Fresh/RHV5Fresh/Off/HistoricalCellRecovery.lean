/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.OrientedCell
import RHV5Fresh.Off.GeometricSelectorScope

/-!
# Récupération de la cellule géométrique historique (E44 / E45 / E60 / E64)

Question (2026-09-19) : la démonstration expérimentale faisait-elle voyager la Tour du vrai
zéro et obtenait-elle **géométriquement**, sans premier, ses deux contacts effectifs
`C⁻, C⁺` — objet que nos formalisations auraient remplacé à tort par un sélecteur
d'adresse ? Réponse par les **équations** des scripts historiques, pas par leurs noms.

Les trois formules réellement exécutées (`research/e44_*`, `e45_*`, `e60_*`, `e64_*`) :

1. **E44 forward** (`forward_contacts(beta, gamma, stage, branch)`) :
   `A = exp(stage·(atan2(γ,β) + branch·π)/γ)`, `B = exp(stage·(atan2(γ,β) + (branch+1)·π)/γ)`
   avec, dans **toutes** les répliques sans premier, `stage = 1`, `branch = 0`
   (« principal-branch control used by every prior … »). C'est `historicalContact` ci-dessous ;
   à l'étage 1 et à la branche `k` c'est **exactement** `contactMinusAt z k`
   (`thm_historicalContact_eq_contactMinusAt`) ; à la branche `0`, la paire de contrôle
   `baseContacts z` (`thm_historical_origin_cell`), vide de premier pour `T ≥ 7`
   (`thm_firstRung_prime_free`).
2. **E44 conjugaison** : « under conjugation gamma → −gamma, branch k maps to −k−1, the same
   geometric cell is recovered with reversed orientation ». Identité exacte
   (`thm_historicalContact_conj_swap`) : `(C⁻, C⁺) ↦ (C⁺, C⁻)` sur `ρ̄`, **pas** sur le
   miroir `1−ρ̄`.
3. **E45 branche** (`private_branch_containing_pivot(gamma, pivot) = ⌊(γ·log p − φ)/π⌋`),
   gelée dans E60 (`ROWS = (idx, T, pivot, k)`) et E64 : la branche est **sélectionnée à
   partir du pivot premier**. Hors du cas de mesure nulle `(T·log p − φ)/π ∈ ℤ`, c'est
   `countingAddress z p` (`thm_historicalBranch_eq_countingAddress`) ; avec `p = Occ_MZ z`
   c'est `canonicalAddress z` (`thm_historicalBranch_occurrence_eq_canonicalAddress`).

Le miroir fonctionnel `z* = (1−β, T)` ne permute pas les contacts : il **translate** la
cellule de `Δ = (arctan(T/(1−β)) − arctan(T/β))/T` en coordonnée logarithmique
(`thm_historical_mirror_translation`, `thm_mirrorPhaseDisplacement_eq_contactShift`), avec
`|Δ| < 1/T²`, et n'est jamais une permutation `(C⁻,C⁺) ↦ (C⁺,C⁻)` dès que `1 ≤ T`
(`thm_mirror_not_swap`).

Conclusion compilée : la donnée historique « cellule effective produite par le voyage sans
premier » est la branche `0` (vide de premier), et la donnée historique « cellule portant le
premier » est la branche `⌊(T·log p − φ)/π⌋`, sélectionnée par le premier ; aucune formule
historique ne produit une branche `k ≠ 0` à partir de `(β, T)` seuls. Le « même premier dans
100 % des cas » de E60 provient d'un **pivot de référence commun** aux deux membres
(`reference_prime`) et d'un étage de capture choisi jusqu'à ce que le pivot soit dans les
deux cellules ; sous `M^Z = M` les deux membres de la vraie paire portent des occurrences
distinctes (`thm_e60_common_pivot_presupposes_collision`). Aucune `Prop`, aucune loi.
-/

namespace RHV5Fresh

open RHV3Lean

/-! ## 1. La formule E44 et son identification aux incidences de la Tour -/

/-- `forward_contacts` de E44 : `exp(stage·(arctan(T/β) + branch·π)/T)`. Pour `β > 0`,
`atan2(T, β) = arctan(T/β)`, ce qui couvre tous les cas historiques (`β ∈ {1/2, 3/5, 2/5}`,
`T = ±γ`). -/
noncomputable def historicalContact (β T : ℝ) (stage : ℕ) (branch : ℤ) : ℝ :=
  Real.exp ((stage : ℝ) * (Real.arctan (T / β) + (branch : ℝ) * Real.pi) / T)

/-- À l'étage 1 et à la branche `k`, le contact E44 du vrai zéro est `contactMinusAt z k`. -/
theorem thm_historicalContact_eq_contactMinusAt (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    historicalContact (rZeroRadialPosition z.1) (rZeroHeight z.1) 1 k = contactMinusAt z k := by
  unfold historicalContact contactMinusAt
  rw [thm_trueTower_incidence, thm_trueTower_phase]
  push_cast
  ring_nf

/-- Le second contact E44 (branche `k+1`) est `contactPlusAt z k`. -/
theorem thm_historicalContact_succ_eq_contactPlusAt (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    historicalContact (rZeroRadialPosition z.1) (rZeroHeight z.1) 1 (k + 1) =
      contactPlusAt z k := by
  rw [thm_historicalContact_eq_contactMinusAt]
  rfl

/-- La cellule E44 « sans premier » (`stage = 1`, `branch = 0`) est la paire de contrôle
`baseContacts z` (`betaTContactState`), interdite comme cellule du membre. -/
theorem thm_historical_origin_cell (z : TUpperNonTrivialZetaZero) :
    historicalContact (rZeroRadialPosition z.1) (rZeroHeight z.1) 1 0 =
        (baseContacts z).contactMinus ∧
      historicalContact (rZeroRadialPosition z.1) (rZeroHeight z.1) 1 1 =
        (baseContacts z).contactPlus := by
  refine ⟨?_, ?_⟩
  · rw [thm_historicalContact_eq_contactMinusAt, thm_baseContactMinus_eq_incidence_zero]
  · rw [show (1 : ℤ) = 0 + 1 from rfl, thm_historicalContact_succ_eq_contactPlusAt,
      thm_baseContactPlus_eq_incidence_one]

/-- La cellule historique sans premier ne contient aucun premier (`T ≥ 7`). -/
theorem thm_historical_origin_cell_prime_free (z : TUpperNonTrivialZetaZero)
    (hT7 : 7 ≤ rZeroHeight z.1) :
    nEdgePrimeRank (historicalContact (rZeroRadialPosition z.1) (rZeroHeight z.1) 1 1) = 0 := by
  rw [show (1 : ℤ) = 0 + 1 from rfl, thm_historicalContact_succ_eq_contactPlusAt]
  have := thm_firstRung_prime_free z hT7
  rwa [thm_countedPlace_towerStateAt] at this

/-! ## 2. Conjugaison E44 : même cellule, orientation inversée -/

/-- **Inversion des contacts sous conjugaison** (`γ ↦ −γ`, `k ↦ −k−1`) : identité exacte,
`(A, B)(β, −T, −k−1) = (C⁺, C⁻)(β, T, k)`. C'est l'« orientation inversée » observée par
E44 ; elle concerne le conjugué `ρ̄`, non le miroir `1 − ρ̄`. -/
theorem thm_historicalContact_conj_swap (β T : ℝ) (k : ℤ) :
    historicalContact β (-T) 1 (-k - 1) = historicalContact β T 1 (k + 1) ∧
      historicalContact β (-T) 1 (-k - 1 + 1) = historicalContact β T 1 k := by
  unfold historicalContact
  have hneg : ∀ a : ℝ, a / (-T) = (-a) / T := fun a => by rw [div_neg, neg_div]
  refine ⟨?_, ?_⟩
  · rw [hneg, neg_div β T, Real.arctan_neg]
    congr 1
    push_cast
    ring
  · rw [hneg, neg_div β T, Real.arctan_neg]
    congr 1
    push_cast
    ring

/-- Sur le vrai zéro, la cellule conjuguée est `(contactPlusAt z k, contactMinusAt z k)`. -/
theorem thm_conj_cell_eq_swapped_contacts (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    historicalContact (rZeroRadialPosition z.1) (-rZeroHeight z.1) 1 (-k - 1) =
        contactPlusAt z k ∧
      historicalContact (rZeroRadialPosition z.1) (-rZeroHeight z.1) 1 (-k - 1 + 1) =
        contactMinusAt z k := by
  obtain ⟨h1, h2⟩ := thm_historicalContact_conj_swap (rZeroRadialPosition z.1) (rZeroHeight z.1) k
  rw [h1, h2, thm_historicalContact_succ_eq_contactPlusAt, thm_historicalContact_eq_contactMinusAt]
  exact ⟨rfl, rfl⟩

/-! ## 3. Miroir fonctionnel : translation, jamais permutation -/

/-- Le miroir `β ↦ 1−β` à même `T` translate le contact de `Δ = (arctan(T/(1−β)) −
arctan(T/β))/T` en coordonnée logarithmique, à toute branche. -/
theorem thm_historical_mirror_translation (β T : ℝ) (k : ℤ) :
    Real.log (historicalContact (1 - β) T 1 k) - Real.log (historicalContact β T 1 k) =
      (Real.arctan (T / (1 - β)) - Real.arctan (T / β)) / T := by
  unfold historicalContact
  rw [Real.log_exp, Real.log_exp]
  ring

/-- Sur la vraie paire, cette translation est `mirrorPhaseDisplacement z`. -/
theorem thm_historical_mirror_translation_eq_displacement (z : TUpperNonTrivialZetaZero)
    (k : ℤ) :
    Real.log (contactMinusAt (zUpperMirrorZero z) k) - Real.log (contactMinusAt z k) =
      mirrorPhaseDisplacement z :=
  thm_mirrorPhaseDisplacement_eq_contactShift z k

/-- **Le miroir ne permute pas les contacts** : pour `1 ≤ T`, `C⁻(z*, k) ≠ C⁺(z, k)` et
`C⁺(z*, k) ≠ C⁻(z, k)`, car `|Δ| < 1/T² ≤ 1/T < π/T`. -/
theorem thm_mirror_not_swap (z : TUpperNonTrivialZetaZero) (hT : 1 ≤ rZeroHeight z.1) (k : ℤ) :
    contactMinusAt (zUpperMirrorZero z) k ≠ contactPlusAt z k ∧
      contactPlusAt (zUpperMirrorZero z) k ≠ contactMinusAt z k := by
  have hT0 : 0 < rZeroHeight z.1 := thm_trueMember_height_positive z
  have hΔ := thm_mirrorPhaseDisplacement_abs_lt_inv_sq z
  have hshift := thm_mirrorPhaseDisplacement_eq_contactShift z k
  have hwidth := thm_contactAt_consecutive_logWidth z k
  have hwidth' := thm_contactAt_consecutive_logWidth (zUpperMirrorZero z) k
  have hHm : rZeroHeight (zUpperMirrorZero z).1 = rZeroHeight z.1 := thm_mirror_height_eq z
  rw [hHm] at hwidth'
  have hinv : 1 / rZeroHeight z.1 ^ 2 ≤ 1 / rZeroHeight z.1 := by
    rw [div_le_div_iff₀ (by positivity) hT0]
    nlinarith
  have hpiT : 1 / rZeroHeight z.1 < Real.pi / rZeroHeight z.1 :=
    div_lt_div_of_pos_right (by linarith [Real.pi_gt_three]) hT0
  have habs := abs_lt.mp hΔ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg Real.log h
    linarith [this, hshift, hwidth, hinv, hpiT, habs.2]
  · have := congrArg Real.log h
    linarith [this, hshift, hwidth', hinv, hpiT, habs.1]

/-! ## 4. La branche E45 est une adresse sélectionnée par le premier -/

/-- `private_branch_containing_pivot` de E45 : `⌊(T·log p − φ)/π⌋`. -/
noncomputable def historicalBranch (z : TUpperNonTrivialZetaZero) (p : ℝ) : ℤ :=
  ⌊(rZeroHeight z.1 * Real.log p - (trueTowerOf z).phase) / Real.pi⌋

/-- Hors du cas de mesure nulle où `(T·log p − φ)/π` est entier, la branche E45 est
`countingAddress z p` (`⌈x⌉ − 1`). -/
theorem thm_historicalBranch_eq_countingAddress (z : TUpperNonTrivialZetaZero) (p : ℝ)
    (hp : (rZeroHeight z.1 * Real.log p - (trueTowerOf z).phase) / Real.pi ∉
      Set.range (Int.cast : ℤ → ℝ)) :
    historicalBranch z p = countingAddress z p := by
  unfold historicalBranch countingAddress
  have := (Int.ceil_eq_floor_add_one_iff_notMem _).mpr hp
  omega

/-- Avec le pivot `p = Occ_MZ z`, la branche E45 est `canonicalAddress z`. -/
theorem thm_historicalBranch_occurrence_eq_canonicalAddress (z : TUpperNonTrivialZetaZero)
    (hp : (rZeroHeight z.1 * Real.log (memberMZOccurrence z) - (trueTowerOf z).phase) /
      Real.pi ∉ Set.range (Int.cast : ℤ → ℝ)) :
    historicalBranch z (memberMZOccurrence z) = canonicalAddress z :=
  thm_historicalBranch_eq_countingAddress z _ hp

/-- Toute branche satisfaisant l'assertion E45 `left < pivot ≤ right` avec `pivot = Occ_MZ z`
est `canonicalAddress z` (sans hypothèse de mesure nulle : par unicité de la cellule). -/
theorem thm_historicalAssertion_eq_canonicalAddress (z : TUpperNonTrivialZetaZero) (k : ℤ)
    (hlo : contactMinusAt z k < memberMZOccurrence z)
    (hhi : (memberMZOccurrence z : ℝ) ≤ contactPlusAt z k) :
    k = canonicalAddress z :=
  thm_countingAddress_unique z _ (thm_memberOccurrence_pos z) k hlo hhi

/-! ## 5. Le protocole E60 : pivot de référence commun aux deux membres -/

/-- **E60 présuppose la collision.** Le protocole E60 lit le *même* `reference_prime` `p`
dans les cellules du membre et de son miroir. Si `p` est l'occurrence `M^Z` du membre `z`
(`p ∈ cellule(z, k)` ⇒ `k = canonicalAddress z`), alors `p` est l'occurrence du miroir
`z*` **si et seulement si** `Occ_MZ z = Occ_MZ z*` — l'égalité S7 elle-même, jamais un
résultat du protocole. Sous `M^Z = M` sur la vraie paire OFF, `n(z) ≠ n(z*)` et les deux
occurrences sont distinctes. -/
theorem thm_e60_common_pivot_presupposes_collision (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1) :
    memberMZOccurrence z ≠ memberMZOccurrence (zUpperMirrorZero z) := by
  intro h
  have hn : nZeroSourceIndex z.1 ≠ nZeroSourceIndex (zUpperMirrorZero z).1 := by
    rcases lt_or_gt_of_ne (show rZeroRadialPosition z.1 ≠ 1 / 2 from hOff) with hβ | hβ
    · exact ne_of_lt (thm_zeroSourceIndex_lt_of_precedes (thm_mirror_precedes z hβ))
    · exact ne_of_gt (thm_zeroSourceIndex_lt_of_precedes (thm_mirror_precedes' z hβ))
  apply hn
  have h1 := thm_edgeRank_occurrence z
  have h2 := thm_edgeRank_occurrence (zUpperMirrorZero z)
  rw [h] at h1
  omega

end RHV5Fresh
