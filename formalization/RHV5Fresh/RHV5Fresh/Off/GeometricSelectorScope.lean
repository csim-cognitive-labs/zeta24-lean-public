/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.AxialIncidenceReading
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sélecteur géométrique d'adresse — portée compilée

Proposition analysée : un prédicat géométrique `PGeometricTerminalAddress z k`, sans premier,
sans rang, sans `countingAddress`, avec `∃! k`, produirait « l'état authentique »
`authenticState z = towerStateAt z k_geo(z)`, et sa cellule terminale serait la bonne cellule.

Ce module laisse le compilateur trancher, en trois faits :

1. **Tout sélecteur d'adresse qui porte l'occurrence du membre est l'adresse canonique.**
   Pour toute fonction `f : membre → ℤ`, quelle que soit sa provenance (phase, rotation,
   rayon, incidence…), `Occ z ∈ cellule(z, f z) ↔ f z = canonicalAddress z`
   (`thm_selector_carries_occurrence_iff`). L'objet « unique cellule contenant l'occurrence »
   existe déjà : c'est `canonicalAddress` (`countingAddress z (Occ z)`), et il dépend de
   `Occ z = p(n)` par construction. Un sélecteur sans premier ne peut donc porter
   l'occurrence que s'il coïncide avec `canonicalAddress` — énoncé sur les premiers, jamais
   géométrique.

2. **Le seul événement géométrique intrinsèque sans premier est `k = 0`.** La rotation
   `x ↦ T log x` partant de `x = 1` rencontre l'axe pour la première fois à l'incidence
   `k = 0` : `1 < incidence k ↔ 0 ≤ k` (`thm_incidence_gt_one_iff`). Ce barreau est le
   contrôle `betaTContactState` (interdit comme cellule du membre, CLAUDE.md §2), et sa
   cellule est **vide de tout premier** dès que `7 ≤ T` (`thm_firstRung_prime_free`) :
   il ne porte aucun événement premier.

3. **Sous n'importe quel sélecteur porteur, OFF donne exactement le résidu déjà compilé.**
   `thm_off_selector_scope` : si `f` porte l'occurrence sur tout membre, alors sur le passage
   OFF extrait `f a = k*(a)`, `f b = k*(b)` et l'alternative de `thm_off_passage_residual`
   (même adresse ⇒ pas de progression, pluriel ; adresse avancée ⇒ `b` non lu au barreau
   de `a`). Aucune branche `False`. Le résidu reste `k*(b) = k*(a)` (S7).

4. Le squelette `PGeometricTerminalAddress z k := True` avec `∃!` est réfuté par le
   compilateur (`thm_placeholder_geometricAddress_not_unique`).

Aucune définition nouvelle, aucun `Prop`, aucune loi, aucun terminal.
-/

namespace RHV5Fresh

open RHV3Lean

/-! ## 1. Unicité de la cellule contenant un point ; tout sélecteur porteur est canonique -/

/-- L'adresse de la cellule contenant `q` (`C⁻ < q ≤ C⁺`) est unique. -/
theorem thm_countingAddress_unique (z : TUpperNonTrivialZetaZero) (q : ℝ) (hq : 0 < q) (k : ℤ)
    (hlo : contactMinusAt z k < q) (hhi : q ≤ contactPlusAt z k) : k = countingAddress z q := by
  obtain ⟨hlo', hhi'⟩ := thm_countingCell_contains z q hq
  set m := countingAddress z q with hm
  rcases lt_trichotomy k m with hlt | heq | hgt
  · exfalso
    have : contactPlusAt z k ≤ contactPlusAt z (m - 1) := thm_contactPlusAt_mono z (by omega)
    rw [thm_contactPlusAt_pred] at this
    linarith
  · exact heq
  · exfalso
    have : contactPlusAt z m ≤ contactPlusAt z (k - 1) := thm_contactPlusAt_mono z (by omega)
    rw [thm_contactPlusAt_pred] at this
    linarith

/-- **Tout sélecteur d'adresse porteur de l'occurrence est `canonicalAddress`**, quelle que
soit sa provenance : la cellule sélectionnée contient `Occ z` si et seulement si l'adresse
est l'adresse canonique. -/
theorem thm_selector_carries_occurrence_iff (f : TUpperNonTrivialZetaZero → ℤ)
    (z : TUpperNonTrivialZetaZero) :
    (contactMinusAt z (f z) < memberMZOccurrence z ∧
        (memberMZOccurrence z : ℝ) ≤ contactPlusAt z (f z)) ↔
      f z = canonicalAddress z := by
  constructor
  · intro ⟨hlo, hhi⟩
    exact thm_countingAddress_unique z _ (thm_memberOccurrence_pos z) _ hlo hhi
  · intro h
    rw [h]
    exact thm_canonicalState_contains_occurrence z

/-! ## 2. Le seul événement géométrique intrinsèque est `k = 0`, et il est vide de premier -/

/-- La phase est dans `(0, π/2)`. -/
theorem thm_trueTower_phase_bounds (z : TUpperNonTrivialZetaZero) :
    0 < (trueTowerOf z).phase ∧ (trueTowerOf z).phase < Real.pi / 2 := by
  rw [thm_trueTower_phase]
  exact ⟨Real.arctan_pos.mpr
      (div_pos (thm_trueMember_height_positive z) (thm_zeroRadialPosition_positive z.1)),
    Real.arctan_lt_pi_div_two _⟩

/-- **Première rencontre de l'axe** : la rotation `x ↦ T log x` issue de `x = 1` rencontre
une incidence de la Tour si et seulement si `0 ≤ k`. La « première incidence terminale »
sans premier est donc `k = 0`, le contrôle `betaTContactState`. -/
theorem thm_incidence_gt_one_iff (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    1 < contactMinusAt z k ↔ 0 ≤ k := by
  have hT := thm_trueMember_height_positive z
  obtain ⟨hφ0, hφ1⟩ := thm_trueTower_phase_bounds z
  have hpi := Real.pi_pos
  unfold contactMinusAt
  rw [(trueTowerOf z).incidence_eq, (trueTowerOf z).logIncidence_eq, Real.one_lt_exp_iff,
    div_pos_iff_of_pos_right hT]
  constructor
  · intro h
    by_contra hneg
    have hk : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith
  · intro h
    have hk : (0 : ℝ) ≤ k := by exact_mod_cast h
    nlinarith

/-- **La cellule `k = 0` ne contient aucun premier** dès que `7 ≤ T` : son contact supérieur
`exp((φ+π)/T) < exp(3π/14) < 2`. Le seul barreau géométriquement distingué sans premier ne
porte aucun événement premier. -/
theorem thm_firstRung_prime_free (z : TUpperNonTrivialZetaZero) (hT7 : 7 ≤ rZeroHeight z.1) :
    countedPlace (towerStateAt z 0) = 0 := by
  have hT := thm_trueMember_height_positive z
  obtain ⟨hφ0, hφ1⟩ := thm_trueTower_phase_bounds z
  have hpi := Real.pi_lt_d2
  have hlog2 := Real.log_two_gt_d9
  have hC : contactPlusAt z 0 < 2 := by
    rw [thm_contactPlusAt_eq]
    simp only [Int.cast_zero, zero_add, one_mul]
    rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), Real.exp_lt_exp, div_lt_iff₀ hT]
    nlinarith
  have hC0 : 0 ≤ contactPlusAt z 0 := (thm_contactPlusAt_positive z 0).le
  rw [thm_countedPlace_eq_edgeRank]
  unfold nEdgePrimeRank
  change Nat.count Nat.Prime (⌊contactPlusAt z 0⌋₊ + 1) = 0
  have hfl : ⌊contactPlusAt z 0⌋₊ < 2 := (Nat.floor_lt hC0).mpr (by exact_mod_cast hC)
  have h2 : Nat.count Nat.Prime 2 = 0 := by
    simp [Nat.count_succ, Nat.not_prime_zero, Nat.not_prime_one]
  have := Nat.count_monotone Nat.Prime (show ⌊contactPlusAt z 0⌋₊ + 1 ≤ 2 by omega)
  omega


/-- **Le sélecteur géométrique d'origine (`k = 0`, seule sélection sans premier) ne porte
pas l'occurrence** : `Occ z ≥ 2 > C⁺(z,0)`. Historique : RHV2 `CanonicalEntryEvent`
(opérateur d'entrée `firstIncidenceAfter (z, A)`, référence `A` obligatoire) et
`CanonicalEntryOriginRefutation` (la seule référence sans premier, `A = 1`, réfutée). -/
theorem thm_originSelector_not_carrying (z : TUpperNonTrivialZetaZero)
    (hT7 : 7 ≤ rZeroHeight z.1) :
    ¬ (contactMinusAt z 0 < memberMZOccurrence z ∧
        (memberMZOccurrence z : ℝ) ≤ contactPlusAt z 0) := by
  rintro ⟨-, hhi⟩
  have h2 : (2 : ℝ) ≤ memberMZOccurrence z := by
    exact_mod_cast (thm_memberOccurrence_prime z).two_le
  have hC : contactPlusAt z 0 < 2 := by
    have hT := thm_trueMember_height_positive z
    obtain ⟨hφ0, hφ1⟩ := thm_trueTower_phase_bounds z
    have hpi := Real.pi_lt_d2
    have hlog2 := Real.log_two_gt_d9
    rw [thm_contactPlusAt_eq]
    simp only [Int.cast_zero, zero_add, one_mul]
    rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), Real.exp_lt_exp, div_lt_iff₀ hT]
    nlinarith
  linarith

/-! ## 3. OFF sous un sélecteur porteur quelconque : le résidu déjà compilé -/

/-- **Portée OFF de tout sélecteur porteur.** Si `f` sélectionne, sur chaque membre, une
cellule contenant son occurrence, alors sur le passage OFF extrait `f` coïncide avec
`canonicalAddress` et l'alternative est exactement celle de `thm_off_passage_residual` ;
aucune branche n'est `False`. -/
theorem thm_off_selector_scope (f : TUpperNonTrivialZetaZero → ℤ)
    (hf : ∀ z, contactMinusAt z (f z) < memberMZOccurrence z ∧
      (memberMZOccurrence z : ℝ) ≤ contactPlusAt z (f z))
    (z : TUpperNonTrivialZetaZero) (hOff : PIsOffCriticalLine z.1) :
    ∃ a b : TUpperNonTrivialZetaZero,
      PZeroMembersConsecutive a.1 b.1 ∧ rZeroHeight b.1 = rZeroHeight a.1 ∧
      f a = canonicalAddress a ∧ f b = canonicalAddress b ∧ f a ≤ f b ∧
      ((f a = f b ∧ ¬ PGrammaticalProgression (towerStateAt a (f a)) (towerStateAt b (f b)) ∧
          nZeroSourceIndex a.1 + 2 ≤ countedPlace (towerStateAt a (f a))) ∨
        (f a < f b ∧ countedPlace (towerStateAt b (f a)) ≤ nZeroSourceIndex a.1 + 1)) := by
  obtain ⟨a, b, hab, hH, hle, hres⟩ := thm_off_passage_residual z hOff
  have ha := (thm_selector_carries_occurrence_iff f a).mp (hf a)
  have hb := (thm_selector_carries_occurrence_iff f b).mp (hf b)
  refine ⟨a, b, hab, hH, ha, hb, by rw [ha, hb]; exact hle, ?_⟩
  rw [ha, hb]
  rcases hres with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · left
    refine ⟨h1.symm, ?_, h3⟩
    rw [thm_canonicalState_def, thm_canonicalState_def] at h2
    exact h2
  · right
    exact ⟨h1, h2⟩

/-! ## 4. Le squelette proposé, tel quel, est réfuté -/

/-- Le placeholder `PGeometricTerminalAddress z k := True` ne satisfait pas `∃!`. -/
theorem thm_placeholder_geometricAddress_not_unique : ¬ ∃! _k : ℤ, True := by
  rintro ⟨k, -, h⟩
  have := h (k + 1) trivial
  omega

end RHV5Fresh
