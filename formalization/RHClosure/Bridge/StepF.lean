import Bridge.StepE
import RHV6Fresh.Terminal.ClosureRoutes
import RHV6Fresh.Terminal.RemainderExponent
import RHV6Fresh.Terminal.RawMeetingRemainder

/-!
# E484 : notre plafond du reste, notre dépassement, et leur collision

Le théorème externe `riemannHypothesis` (Alpöge, avec Claude) donne, par notre équivalence
`riemannHypothesis_iff_remainder_growth_all_eps`, le plafond `‖A(x)‖ ≤ C·x^{1/2+ε}` du reste lissé (F1), en
particulier aux rencontres `M_n = p_{n+1}` (F2). Notre part : le membre miroir d'un porteur OFF, à la position
radiale `1/2 + δ`, force un dépassement de tout plafond d'exposant `θ < 1/2 + δ` (F3), et même une rencontre brute
où le reste brut dépasse `K·E^θ` (F4). Les deux se heurtent pour `θ = 1/2 + δ/2` (F5).
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- **F1.** Notre plafond du reste lissé, tiré de `riemannHypothesis` par l'équivalence. -/
theorem own_ceiling : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 < x →
    ‖RHV6Fresh.smoothedRemainder x‖ ≤ C * x ^ (1 / 2 + ε) :=
  RHV6Fresh.riemannHypothesis_iff_remainder_growth_all_eps.mp _root_.riemannHypothesis

/-- **F2.** Le plafond aux rencontres `M_n = p_{n+1}`. -/
theorem own_ceiling_at_meetings : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
    ‖RHV6Fresh.smoothedRemainder ((fnPrimeAtRank (n + 1) : ℕ) : ℝ)‖ ≤
      C * ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) ^ (1 / 2 + ε) := by
  intro ε hε
  obtain ⟨C, hC⟩ := own_ceiling ε hε
  exact ⟨C, fun n ↦ hC _ (Nat.one_lt_cast.mpr (thm_primeAtRank_isPrime (n + 1)).one_lt)⟩

/-- **F3.** Le miroir d'un porteur OFF force un dépassement de tout plafond d'exposant `θ` sous sa position. -/
theorem OffCarrier_own_excess (C : RHV6Fresh.OffCarrier) {θ : ℝ}
    (hθ : θ < rZeroRadialPosition (RHV6Fresh.mirrorMember C.zero).1) (K : ℝ) :
    ∃ x : ℝ, 1 < x ∧ K * x ^ θ < ‖RHV6Fresh.smoothedRemainder x‖ := by
  by_contra hcon
  have h : ∀ x : ℝ, 1 < x → ‖RHV6Fresh.smoothedRemainder x‖ ≤ K * x ^ θ := fun x hx ↦ by
    by_contra h2
    exact hcon ⟨x, hx, not_le.mp h2⟩
  have := RHV6Fresh.mirror_pair_exponent_le h (RHV6Fresh.mirrorMember C.zero)
  have h3 := le_max_left (rZeroRadialPosition (RHV6Fresh.mirrorMember C.zero).1)
    (1 - rZeroRadialPosition (RHV6Fresh.mirrorMember C.zero).1)
  linarith

/-- **F4.** Une rencontre brute où le reste brut dépasse `K·E^θ` d'un côté ou de l'autre. -/
theorem OffCarrier_raw_excess_at_meeting (C : RHV6Fresh.OffCarrier) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ < rZeroRadialPosition (RHV6Fresh.mirrorMember C.zero).1) (K : ℝ) :
    ∃ E : ℕ, RHV6Fresh.IsRawEvent E ∧
      (K * (E : ℝ) ^ θ < |RHV6Fresh.psiRemainder E| ∨
        K * (E : ℝ) ^ θ < |RHV6Fresh.psiRemainder (E - 1)|) := by
  by_contra hcon
  push Not at hcon
  have h2 := (hcon 2 (RHV6Fresh.isRawEvent_of_prime Nat.prime_two)).1
  have h2θ : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ θ := Real.rpow_pos_of_pos (by norm_num) _
  have hK : 0 ≤ K := (mul_nonneg_iff_of_pos_right h2θ).mp ((abs_nonneg _).trans h2)
  obtain ⟨C', hC'⟩ := RHV6Fresh.mem_remainderExponents_of_psiRemainder hθ0 (by positivity)
    (RHV6Fresh.psiRemainder_bound_of_events hθ0 hK hcon)
  have := RHV6Fresh.mirror_pair_exponent_le hC' (RHV6Fresh.mirrorMember C.zero)
  have h3 := le_max_left (rZeroRadialPosition (RHV6Fresh.mirrorMember C.zero).1)
    (1 - rZeroRadialPosition (RHV6Fresh.mirrorMember C.zero).1)
  linarith

/-- **F5.** Le plafond (F1) et le dépassement (F3) se heurtent pour `ε = δ/2`. -/
theorem OffCarrier_own_ceiling_and_excess_collide (C : RHV6Fresh.OffCarrier) :
    ∃ (ε K x : ℝ), 1 < x ∧ ‖RHV6Fresh.smoothedRemainder x‖ ≤ K * x ^ (1 / 2 + ε) ∧
      K * x ^ (1 / 2 + ε) < ‖RHV6Fresh.smoothedRemainder x‖ := by
  have hpos := C.radialShift_pos
  obtain ⟨K, hK⟩ := own_ceiling (C.radialShift / 2) (by linarith)
  obtain ⟨x, hx, hlt⟩ := OffCarrier_own_excess C (θ := 1 / 2 + C.radialShift / 2)
    (by rw [C.mirror_radial_eq]; linarith) K
  exact ⟨C.radialShift / 2, K, x, hx, hK x hx, hlt⟩

/-- **Aucun porteur OFF**, par la collision du plafond et du dépassement. -/
theorem no_off_carrier_by_own_collision : ∀ _ : RHV6Fresh.OffCarrier, False := by
  intro C
  obtain ⟨ε, K, x, _, h1, h2⟩ := OffCarrier_own_ceiling_and_excess_collide C
  exact absurd h1 (not_le.mpr h2)

end RHClosure

assert_avoids RHClosure.OffCarrier_own_excess : New.grh riemannHypothesis
assert_avoids RHClosure.OffCarrier_raw_excess_at_meeting : New.grh riemannHypothesis
#print axioms RHClosure.own_ceiling
#print axioms RHClosure.own_ceiling_at_meetings
#print axioms RHClosure.OffCarrier_own_excess
#print axioms RHClosure.OffCarrier_raw_excess_at_meeting
#print axioms RHClosure.OffCarrier_own_ceiling_and_excess_collide
#print axioms RHClosure.no_off_carrier_by_own_collision
