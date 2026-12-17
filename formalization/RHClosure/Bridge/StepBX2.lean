import Bridge.StepBX1
import Bridge.StepBW2
import RHV6Fresh.Terminal.ExactMeetingAudit
import RHV6Fresh.Terminal.PairBreakAtPrime

/-!
# E524 BX2 : la chaîne complète, de la dernière lecture de la Tour à la contradiction, avec une seule entrée

La Tour `K : RHV6Fresh.OffCarrier` reste une hypothèse active dans les sections B et C.
Sections A, B, C, E : nos preuves seules. Section D : seul appel à `own_ceiling`
(théorème d'Alpöge avec Claude). Nous ne démontrons pas l'hypothèse de Riemann.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-! ## A. L'entrée unique -/

/-- L'entrée unique : l'exposant du reste lissé est au plus `1/2`. -/
def LimitAcquired : Prop := RHV6Fresh.remainderExponent ≤ 1 / 2

theorem limitAcquired_iff_all_eps :
    LimitAcquired ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 < x →
      ‖RHV6Fresh.smoothedRemainder x‖ ≤ C * x ^ (1 / 2 + ε) := by
  constructor
  · intro h ε hε
    have hlt : RHV6Fresh.remainderExponent < 1 / 2 + ε := by
      unfold LimitAcquired at h; linarith
    obtain ⟨θ, hθ, hθlt⟩ :=
      exists_lt_of_csInf_lt ⟨1, RHV6Fresh.one_mem_remainderExponents⟩ hlt
    exact RHV6Fresh.remainderExponents_mono hθ hθlt.le
  · intro h
    unfold LimitAcquired
    refine le_of_forall_pos_le_add fun ε hε => ?_
    exact csInf_le RHV6Fresh.remainderExponents_bddBelow (h ε hε)

/-! ## B. La chaîne par la limite au raccord, Tour active -/

theorem limitEverywhereBelowTower_of_limitAcquired (h : LimitAcquired) (K : RHV6Fresh.OffCarrier) :
    LimitEverywhereBelowTower K :=
  (limitEverywhereBelowTower_iff K).mpr (lt_of_le_of_lt h (by linarith [K.radialShift_pos]))

theorem q475_of_limitAcquired (h : LimitAcquired) : ∀ K : RHV6Fresh.OffCarrier, False :=
  fun K => junction_contradiction_tower K
    (towerLimitAtJunction_of_limitEverywhere K (limitEverywhereBelowTower_of_limitAcquired h K))

/-! ## C. La dernière lecture de la Tour -/

/-- (a) Lecture exacte de la Tour miroir au dernier contact avant son premier partagé. -/
theorem last_reading_exact (K : RHV6Fresh.OffCarrier) :
    |RHV6Fresh.contactRealValue (1 / 2 + K.radialShift) ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im
        (RHV6Fresh.lastContactBefore (1 / 2 + K.radialShift) ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im
          (sharedPrime K))| =
      sharedPrime K ^ (1 / 2 + K.radialShift) *
        Real.exp (-((1 / 2 + K.radialShift) * Real.pi *
          RHV6Fresh.cellFraction (1 / 2 + K.radialShift) ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im
            (sharedPrime K) / ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im)) /
        ‖(⟨1 / 2 + K.radialShift, ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im⟩ : ℂ)‖ :=
  RHV6Fresh.break_amplitude_exact (by linarith [K.radialShift_pos])
    (BW2.mirror_im_pos K) (lt_trans zero_lt_one (one_lt_sharedPrime K))

/-- (b) La limite au raccord, lue sur la valeur au dernier contact. -/
def ContactLimitAtJunction (K : RHV6Fresh.OffCarrier) : Prop :=
  ∃ θ : ℝ, θ < 1 / 2 + K.radialShift ∧
    |RHV6Fresh.contactRealValue (1 / 2 + K.radialShift) ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im
        (RHV6Fresh.lastContactBefore (1 / 2 + K.radialShift) ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im
          (sharedPrime K))| ≤
      sharedPrime K ^ θ *
        Real.exp (-((1 / 2 + K.radialShift) * Real.pi *
          RHV6Fresh.cellFraction (1 / 2 + K.radialShift) ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im
            (sharedPrime K) / ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im)) /
        ‖(⟨1 / 2 + K.radialShift, ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im⟩ : ℂ)‖

/-- (c) La contradiction dans la forme de contact. -/
theorem contact_contradiction (K : RHV6Fresh.OffCarrier) : ContactLimitAtJunction K → False := by
  rintro ⟨θ, hθ, hle⟩
  rw [last_reading_exact K] at hle
  have hn : 0 < ‖(⟨1 / 2 + K.radialShift, ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im⟩ : ℂ)‖ := by
    rw [norm_pos_iff]
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith [K.radialShift_pos]
  have he := Real.exp_pos
    (-((1 / 2 + K.radialShift) * Real.pi *
          RHV6Fresh.cellFraction (1 / 2 + K.radialShift) ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im
            (sharedPrime K) / ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im))
  have h1 := (div_le_div_iff_of_pos_right hn).mp hle
  have h2 := (mul_le_mul_iff_left₀ he).mp h1
  have hlt : sharedPrime K ^ θ < sharedPrime K ^ (1 / 2 + K.radialShift) :=
    Real.rpow_lt_rpow_of_exponent_lt (one_lt_sharedPrime K) hθ
  linarith

/-- (d) La limite partout sous la Tour donne la limite de contact au raccord. La preuve est PAR L'ABSURDE :
la limite partout contredit la position radiale du miroir (`radial_le_of_remainder_growth` : `1/2 + δ ≤ θ`,
contre `θ < 1/2 + δ`) ; ce n'est pas un transport de la borne du terme vers la valeur de contact. -/
theorem contactLimitAtJunction_of_limitEverywhere (K : RHV6Fresh.OffCarrier) :
    LimitEverywhereBelowTower K → ContactLimitAtJunction K := by
  rintro ⟨θ, C, hθ, h⟩
  have hr := RHV6Fresh.radial_le_of_remainder_growth h (RHV6Fresh.mirrorMember K.zero)
  rw [K.mirror_radial_eq] at hr
  exact absurd hθ (not_lt.mpr hr)

/-- (e) La chaîne par la forme de contact. -/
theorem q475_of_limitAcquired_by_contacts (h : LimitAcquired) : ∀ K : RHV6Fresh.OffCarrier, False :=
  fun K => contact_contradiction K
    (contactLimitAtJunction_of_limitEverywhere K (limitEverywhereBelowTower_of_limitAcquired h K))

/-! ## D. L'entrée par la contrainte (seul appel à la preuve externe, via `own_ceiling`) -/

theorem limitAcquired : LimitAcquired :=
  limitAcquired_iff_all_eps.mpr own_ceiling

theorem q475 : ∀ K : RHV6Fresh.OffCarrier, False := q475_of_limitAcquired limitAcquired

theorem remainderExponent_eq_half : RHV6Fresh.remainderExponent = 1 / 2 :=
  le_antisymm limitAcquired RHV6Fresh.remainderExponent_mem_bracket.1

/-! ## E. Sens inverse, par nos preuves -/

theorem limitAcquired_of_no_carrier (h : ∀ K : RHV6Fresh.OffCarrier, False) : LimitAcquired :=
  limitAcquired_iff_all_eps.mpr
    (RHV6Fresh.riemannHypothesis_iff_remainder_growth_all_eps.mp
      (RHV6Fresh.no_carrier_iff_riemannHypothesis.mp h))

theorem limitAcquired_iff_no_carrier : LimitAcquired ↔ ∀ K : RHV6Fresh.OffCarrier, False :=
  ⟨q475_of_limitAcquired, limitAcquired_of_no_carrier⟩

end RHClosure

assert_avoids RHClosure.limitAcquired_iff_all_eps : New.grh riemannHypothesis RiemannHypothesis RHClosure.own_ceiling
assert_avoids RHClosure.limitEverywhereBelowTower_of_limitAcquired : New.grh riemannHypothesis RiemannHypothesis RHClosure.own_ceiling
assert_avoids RHClosure.q475_of_limitAcquired : New.grh riemannHypothesis RiemannHypothesis RHClosure.own_ceiling
assert_avoids RHClosure.last_reading_exact : New.grh riemannHypothesis RiemannHypothesis RHClosure.own_ceiling
assert_avoids RHClosure.contact_contradiction : New.grh riemannHypothesis RiemannHypothesis RHClosure.own_ceiling
assert_avoids RHClosure.contactLimitAtJunction_of_limitEverywhere : New.grh riemannHypothesis RiemannHypothesis RHClosure.own_ceiling
assert_avoids RHClosure.q475_of_limitAcquired_by_contacts : New.grh riemannHypothesis RiemannHypothesis RHClosure.own_ceiling
-- l'équivalence intermédiaire « aucun porteur ⟺ RiemannHypothesis » cite la définition Prop `RiemannHypothesis`
-- (énoncé, pas le théorème externe) : `RiemannHypothesis` est donc retirée de la liste pour ce théorème.
assert_avoids RHClosure.limitAcquired_of_no_carrier : New.grh riemannHypothesis RHClosure.own_ceiling
-- l'équivalence intermédiaire « aucun porteur ⟺ RiemannHypothesis » cite la définition Prop `RiemannHypothesis`
-- (énoncé, pas le théorème externe) : `RiemannHypothesis` est donc retirée de la liste pour ce théorème.
assert_avoids RHClosure.limitAcquired_iff_no_carrier : New.grh riemannHypothesis RHClosure.own_ceiling

#print axioms RHClosure.limitAcquired_iff_all_eps
#print axioms RHClosure.limitEverywhereBelowTower_of_limitAcquired
#print axioms RHClosure.q475_of_limitAcquired
#print axioms RHClosure.last_reading_exact
#print axioms RHClosure.contact_contradiction
#print axioms RHClosure.contactLimitAtJunction_of_limitEverywhere
#print axioms RHClosure.q475_of_limitAcquired_by_contacts
#print axioms RHClosure.limitAcquired
#print axioms RHClosure.q475
#print axioms RHClosure.remainderExponent_eq_half
#print axioms RHClosure.limitAcquired_of_no_carrier
#print axioms RHClosure.limitAcquired_iff_no_carrier
