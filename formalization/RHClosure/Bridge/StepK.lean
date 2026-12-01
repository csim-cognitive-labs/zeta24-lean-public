import Bridge.StepJ

/-!
# E486, module H4 : plafond à l'exposant `1/2 + ε`, dépassement, collision : aucun porteur OFF

Le plafond vient du théorème externe `riemannHypothesis` d'Alpöge avec Claude (K1, puis K2 par le module H3) ;
le dépassement (E484, `OffCarrier_raw_excess_at_meeting`) est à nous. Collision sur le reste brut, du même
côté d'une rencontre brute, pour tout porteur OFF (sans hypothèse de profondeur). Contenu logique : RH
entraîne aucun porteur OFF.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- **K1.** Tout zéro non trivial indexé est sur la ligne, par le théorème externe. -/
theorem explicitIndex_on_line : ∀ ρ : RHV6Fresh.ExplicitIndex, (ρ : ℂ).re = 1 / 2 :=
  fun ρ => _root_.riemannHypothesis (ρ : ℂ) ρ.property.1 ρ.property.2.1 ρ.property.2.2

/-- **K2.** Notre plafond du reste brut aux entiers, exposant `1/2 + ε`. -/
theorem own_raw_ceiling_half {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      |RHV6Fresh.psiRemainder N| ≤ C * (N : ℝ) ^ (1 / 2 + ε) :=
  raw_ceiling_of_line explicitIndex_on_line hε hε'

/-- **K3.** Le plafond aux deux côtés de chaque rencontre brute. -/
theorem own_raw_ceiling_half_at_meetings {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ E : ℕ, RHV6Fresh.IsRawEvent E →
      |RHV6Fresh.psiRemainder E| ≤ C * (E : ℝ) ^ (1 / 2 + ε) ∧
        |RHV6Fresh.psiRemainder (E - 1)| ≤ C * (E : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨C', hC'0, hC'⟩ := own_raw_ceiling_half hε hε'
  refine ⟨C', hC'0, fun E hE => ?_⟩
  have hE2 := isRawEvent_two_le hE
  refine ⟨hC' E (by omega), ?_⟩
  have h1 := hC' (E - 1) (by omega)
  have h2 : ((E - 1 : ℕ) : ℝ) ^ (1 / 2 + ε) ≤ (E : ℝ) ^ (1 / 2 + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le E 1)) (by linarith)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hC'0)

/-- **K4.** Tout porteur OFF : une rencontre brute où le plafond de K3 est à la fois vrai et faux
d'un même côté. -/
theorem OffCarrier_raw_collision_at_meeting (C : RHV6Fresh.OffCarrier) :
    ∃ (ε K : ℝ) (E : ℕ), RHV6Fresh.IsRawEvent E ∧
      ((|RHV6Fresh.psiRemainder E| ≤ K * (E : ℝ) ^ (1 / 2 + ε) ∧
          K * (E : ℝ) ^ (1 / 2 + ε) < |RHV6Fresh.psiRemainder E|) ∨
        (|RHV6Fresh.psiRemainder (E - 1)| ≤ K * (E : ℝ) ^ (1 / 2 + ε) ∧
          K * (E : ℝ) ^ (1 / 2 + ε) < |RHV6Fresh.psiRemainder (E - 1)|)) := by
  have hlt1 := thm_zeroRadialPosition_lt_one (RHV6Fresh.mirrorMember C.zero).1
  have hmir := C.mirror_radial_eq
  have hpos := C.radialShift_pos
  have hs : C.radialShift < 1 / 2 := by linarith
  obtain ⟨K, hK0, hK⟩ := own_raw_ceiling_half_at_meetings
    (ε := C.radialShift / 2) (by linarith) (by linarith)
  obtain ⟨E, hE, hor⟩ := OffCarrier_raw_excess_at_meeting C
    (θ := 1 / 2 + C.radialShift / 2) (by linarith) (by rw [hmir]; linarith) K
  refine ⟨C.radialShift / 2, K, E, hE, ?_⟩
  obtain ⟨hb1, hb2⟩ := hK E hE
  rcases hor with h | h
  · exact Or.inl ⟨hb1, h⟩
  · exact Or.inr ⟨hb2, h⟩

/-- **Aucun porteur OFF**, par collision brute aux rencontres, sous le théorème externe `riemannHypothesis`. -/
theorem no_off_carrier_by_raw_collision_at_meeting : ∀ _ : RHV6Fresh.OffCarrier, False := by
  intro C
  obtain ⟨ε, K, E, _, h⟩ := OffCarrier_raw_collision_at_meeting C
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd h1 (not_le.mpr h2)
  · exact absurd h1 (not_le.mpr h2)

end RHClosure

#print axioms RHClosure.own_raw_ceiling_half
#print axioms RHClosure.own_raw_ceiling_half_at_meetings
#print axioms RHClosure.OffCarrier_raw_collision_at_meeting
#print axioms RHClosure.no_off_carrier_by_raw_collision_at_meeting
