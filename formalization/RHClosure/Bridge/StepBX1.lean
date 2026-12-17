import Bridge.StepN
import Bridge.StepF
import RHV6Fresh.Terminal.ClosureRoutes
import RHV6Fresh.Terminal.RemainderExponent

/-!
# E523 BX1 : la limite appliquée partout, puis lue au raccord sur le terme de la Tour

La Tour `K : RHV6Fresh.OffCarrier` reste une hypothèse active dans tout le module.
Sections A à C et E : nos preuves seules (aucun appel à la preuve externe).
Section D : seul appel à `own_ceiling` (théorème d'Alpöge avec Claude, via notre équivalence).
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-! ## A. Définitions du pré-enregistrement -/

/-- La limite existe partout, à un exposant sous la position de la Tour. -/
def LimitEverywhereBelowTower (K : RHV6Fresh.OffCarrier) : Prop :=
  ∃ θ C : ℝ, θ < 1 / 2 + K.radialShift ∧
    ∀ x : ℝ, 1 < x → ‖RHV6Fresh.smoothedRemainder x‖ ≤ C * x ^ θ

/-- La limite lue au raccord, sur le terme de la Tour. -/
def TowerLimitAtJunction (K : RHV6Fresh.OffCarrier) : Prop :=
  ∃ θ : ℝ, θ < 1 / 2 + K.radialShift ∧
    ‖nontrivialZeroResidueTerm (sharedPrime K) (mirrorIndex K)‖ ≤ mirrorWeight K * sharedPrime K ^ θ

/-! ## B. Transport (sans la contrainte) -/

/-- La limite partout se transporte sur le terme de chaque Tour, en tout point `x > 1`. -/
theorem term_norm_le_of_limitEverywhere {θ C : ℝ}
    (h : ∀ x : ℝ, 1 < x → ‖RHV6Fresh.smoothedRemainder x‖ ≤ C * x ^ θ)
    (z : RHV6Fresh.TrueZero) {x : ℝ} (hx : 1 < x) :
    ‖nontrivialZeroResidueTerm x (RHV6Fresh.memberIndex z)‖ ≤
      RHV6Fresh.indexWeight (RHV6Fresh.memberIndex z) * x ^ θ := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hpos := RHV6Fresh.radial_le_of_remainder_growth h z
  rw [RHV6Fresh.norm_residueTerm_eq _ hx0]
  have hre : ((RHV6Fresh.memberIndex z : RHV6Fresh.ExplicitIndex) : ℂ).re =
      rZeroRadialPosition z.1 := RHV6Fresh.zeroPoint_re z
  rw [hre]
  have hw : 0 ≤ RHV6Fresh.indexWeight (RHV6Fresh.memberIndex z) := by
    unfold RHV6Fresh.indexWeight
    exact div_nonneg (Nat.cast_nonneg _) (RHV6Fresh.indexDenominator_pos _).le
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx.le hpos) hw

theorem towerLimitAtJunction_of_limitEverywhere (K : RHV6Fresh.OffCarrier) :
    LimitEverywhereBelowTower K → TowerLimitAtJunction K := by
  rintro ⟨θ, C, hθ, h⟩
  exact ⟨θ, hθ, term_norm_le_of_limitEverywhere h (RHV6Fresh.mirrorMember K.zero)
    (one_lt_sharedPrime K)⟩

/-! ## C. Lecture exacte au raccord -/

theorem junction_contradiction_tower (K : RHV6Fresh.OffCarrier) (h : TowerLimitAtJunction K) :
    False := by
  obtain ⟨θ, hθ, hle⟩ := h
  rw [mirror_term_norm_at_sharedPrime] at hle
  have hw := mirrorWeight_pos K
  have hlt : sharedPrime K ^ θ < sharedPrime K ^ (1 / 2 + K.radialShift) :=
    Real.rpow_lt_rpow_of_exponent_lt (one_lt_sharedPrime K) hθ
  have := (mul_le_mul_iff_right₀ hw).mp hle
  linarith

/-! ## D. Avec la contrainte (seul appel à la preuve externe, via `own_ceiling`) -/

theorem limitEverywhereBelowTower_of_ceiling (K : RHV6Fresh.OffCarrier) :
    LimitEverywhereBelowTower K := by
  obtain ⟨C, hC⟩ := own_ceiling (K.radialShift / 2) (by linarith [K.radialShift_pos])
  exact ⟨1 / 2 + K.radialShift / 2, C, by linarith [K.radialShift_pos], hC⟩

theorem reference_test (K : RHV6Fresh.OffCarrier) : False :=
  junction_contradiction_tower K
    (towerLimitAtJunction_of_limitEverywhere K (limitEverywhereBelowTower_of_ceiling K))

/-! ## E. Après retrait de la contrainte -/

/-- Équivalence exacte, par nos définitions : la limite partout sous la Tour équivaut à
`remainderExponent < 1/2 + δ`. -/
theorem limitEverywhereBelowTower_iff (K : RHV6Fresh.OffCarrier) :
    LimitEverywhereBelowTower K ↔ RHV6Fresh.remainderExponent < 1 / 2 + K.radialShift := by
  constructor
  · rintro ⟨θ, C, hθ, h⟩
    exact lt_of_le_of_lt (csInf_le RHV6Fresh.remainderExponents_bddBelow ⟨C, h⟩) hθ
  · intro h
    obtain ⟨θ, ⟨C, hC⟩, hθlt⟩ :=
      exists_lt_of_csInf_lt ⟨1, RHV6Fresh.one_mem_remainderExponents⟩ h
    exact ⟨θ, C, hθlt, hC⟩

/-- Ce que le corpus donne sans la contrainte : la limite partout à l'exposant 1 (Tchebychev). -/
theorem limitEverywhere_exponent_one :
    ∃ C : ℝ, ∀ x : ℝ, 1 < x → ‖RHV6Fresh.smoothedRemainder x‖ ≤ C * x ^ (1 : ℝ) :=
  RHV6Fresh.one_mem_remainderExponents

/-- L'énoncé manquant après retrait de la contrainte (NON supposé, NON démontré sans elle) :
un exposant strictement sous `1/2 + δ`, donc `< 1`. Meilleur exposant disponible : `1`. -/
def MissingBelowTowerExponent (K : RHV6Fresh.OffCarrier) : Prop :=
  RHV6Fresh.remainderExponent < 1 / 2 + K.radialShift

theorem missing_iff_limitEverywhere (K : RHV6Fresh.OffCarrier) :
    MissingBelowTowerExponent K ↔ LimitEverywhereBelowTower K :=
  (limitEverywhereBelowTower_iff K).symm

/-- Pour la Tour active `K`, sans la contrainte : `1/2 + δ ≤ remainderExponent`. -/
theorem tower_position_le_remainderExponent (K : RHV6Fresh.OffCarrier) :
    1 / 2 + K.radialShift ≤ RHV6Fresh.remainderExponent := by
  have h := RHV6Fresh.mirror_pair_exponent_le_remainderExponent (RHV6Fresh.mirrorMember K.zero)
  rw [K.mirror_radial_eq] at h
  have hδ := K.radialShift_pos
  exact le_trans (le_max_left _ _) h

/-- Conséquence : pour la Tour active, la limite partout sous la Tour est fausse (nos preuves seules). -/
theorem not_limitEverywhereBelowTower (K : RHV6Fresh.OffCarrier) :
    ¬ LimitEverywhereBelowTower K := fun h =>
  absurd ((limitEverywhereBelowTower_iff K).mp h) (not_lt.mpr (tower_position_le_remainderExponent K))

/-- Et `1/2 + δ ≤ 1`, depuis l'encadrement sans condition. -/
theorem tower_position_le_one (K : RHV6Fresh.OffCarrier) : 1 / 2 + K.radialShift ≤ 1 :=
  le_trans (tower_position_le_remainderExponent K) RHV6Fresh.remainderExponent_mem_bracket.2

end RHClosure

assert_avoids RHClosure.term_norm_le_of_limitEverywhere : New.grh riemannHypothesis RiemannHypothesis RHClosure.own_ceiling
assert_avoids RHClosure.towerLimitAtJunction_of_limitEverywhere : New.grh riemannHypothesis RiemannHypothesis RHClosure.own_ceiling
assert_avoids RHClosure.junction_contradiction_tower : New.grh riemannHypothesis RiemannHypothesis RHClosure.own_ceiling
assert_avoids RHClosure.limitEverywhereBelowTower_iff : New.grh riemannHypothesis RiemannHypothesis RHClosure.own_ceiling
assert_avoids RHClosure.tower_position_le_remainderExponent : New.grh riemannHypothesis RiemannHypothesis RHClosure.own_ceiling
assert_avoids RHClosure.not_limitEverywhereBelowTower : New.grh riemannHypothesis RiemannHypothesis RHClosure.own_ceiling

#print axioms RHClosure.term_norm_le_of_limitEverywhere
#print axioms RHClosure.towerLimitAtJunction_of_limitEverywhere
#print axioms RHClosure.junction_contradiction_tower
#print axioms RHClosure.limitEverywhereBelowTower_of_ceiling
#print axioms RHClosure.reference_test
#print axioms RHClosure.limitEverywhereBelowTower_iff
#print axioms RHClosure.limitEverywhere_exponent_one
#print axioms RHClosure.missing_iff_limitEverywhere
#print axioms RHClosure.tower_position_le_remainderExponent
#print axioms RHClosure.not_limitEverywhereBelowTower
#print axioms RHClosure.tower_position_le_one
