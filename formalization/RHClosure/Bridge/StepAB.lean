import Bridge.StepAA

/-!
# E495 (AB) : l'écart de corde encadré aux trois rencontres consécutives

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E495_LA_CHAINE_D_ALPOGE_VERS_L_ECART_DE_CORDE_20261202.md`.
Borne inférieure : les premiers seuls (T1, R1, R2, R2'). Borne supérieure : plafonds en `a`, `b` (Z3) et plancher
trivial en `p` (AA1). Ni `New.grh` ni `riemannHypothesis` ne sont appelés.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- Encadrement de l'écart de corde en un entier `pn = p`, avec bornes `Ba`, `Bb` aux deux extrémités. -/
theorem chord_gap_bracket_of (P : Parameters) (pn : ℕ) {a p b Ba Bb : ℝ} (hpn : (pn : ℝ) = p)
    (ha : 0 < a) (hap : a < p) (hpb : p < b)
    (hRa : primeError P.d P.N₀ a ≤ Ba) (hRb : primeError P.d P.N₀ b ≤ Bb) :
    (lambdaClass P.d P.N₀ pn / p * ((p - a) * (b - p) / (b - a)) -
        (((b - p) * (∫ t in a..p, (t - a) / t) + (p - a) * (∫ t in p..b, (b - t) / t)) / (b - a)) /
          (Nat.totient P.N₀ : ℝ) ≤
      ((b - p) * (a * primeError P.d P.N₀ a) + (p - a) * (b * primeError P.d P.N₀ b)) / (b - a) -
        p * primeError P.d P.N₀ p) ∧
    (((b - p) * (a * primeError P.d P.N₀ a) + (p - a) * (b * primeError P.d P.N₀ b)) / (b - a) -
        p * primeError P.d P.N₀ p ≤
      ((b - p) * (a * Ba) + (p - a) * (b * Bb)) / (b - a) +
        p * (Real.log p / (Nat.totient P.N₀ : ℝ) + (logDerivMean P.d P.N₀ 1).re)) := by
  subst hpn
  have hbA : b ≤ ((⌈b⌉₊ : ℕ) : ℝ) := Nat.le_ceil b
  have hp0 : (0 : ℝ) < pn := ha.trans hap
  constructor
  · have T1 := chord_gap_mul_primeError_eq P.d P.N₀ ⌈b⌉₊ ha hap hpb hbA
    have e1 := chord_gap_eq_tent_sum P.d P.N₀ ⌈b⌉₊ ha hap hpb hbA
    have e2 := chord_gap_eq_break_trace_add P.d P.N₀ ⌈b⌉₊ pn ha hap hpb hbA
    have hsum := e1.symm.trans e2
    have hE := tent_sum_erase_nonneg P.d P.N₀ ⌈b⌉₊ pn hap hpb
    linarith [T1, hsum, hE]
  · have hfl := primeError_floor P.d P.N₀ hp0
    have hRp : -(Real.log (pn : ℝ) / (Nat.totient P.N₀ : ℝ) + (logDerivMean P.d P.N₀ 1).re) ≤
        primeError P.d P.N₀ (pn : ℝ) := by linarith
    exact chord_gap_le_of_ceilings_and_floor ha hap hpb hRa hRb hRp

/-- **AB1.** Encadrement de l'écart de corde aux trois rencontres consécutives, pour `n` assez grand. -/
theorem chord_gap_bracket_at_meetings (q : ℕ) [NeZero q] {ε : ℝ}
    (hε : 0 < ε / 6 ∧ ε < 1 / 100) (d : Nat.Primes) (hd : InClass q d) :
    ∀ᶠ n : ℕ in atTop,
      (lambdaClass (classParameters q d hd).d (classParameters q d hd).N₀ (fnPrimeAtRank (n + 2)) /
            meetingScale (n + 1) *
            ((meetingScale (n + 1) - meetingScale n) * (meetingScale (n + 2) - meetingScale (n + 1)) /
              (meetingScale (n + 2) - meetingScale n)) -
          (((meetingScale (n + 2) - meetingScale (n + 1)) *
              (∫ t in meetingScale n..meetingScale (n + 1), (t - meetingScale n) / t) +
            (meetingScale (n + 1) - meetingScale n) *
              (∫ t in meetingScale (n + 1)..meetingScale (n + 2), (meetingScale (n + 2) - t) / t)) /
            (meetingScale (n + 2) - meetingScale n)) /
          (Nat.totient (classParameters q d hd).N₀ : ℝ) ≤
        ((meetingScale (n + 2) - meetingScale (n + 1)) *
              (meetingScale n * primeError (classParameters q d hd).d (classParameters q d hd).N₀
                (meetingScale n)) +
            (meetingScale (n + 1) - meetingScale n) *
              (meetingScale (n + 2) * primeError (classParameters q d hd).d
                (classParameters q d hd).N₀ (meetingScale (n + 2)))) /
            (meetingScale (n + 2) - meetingScale n) -
          meetingScale (n + 1) * primeError (classParameters q d hd).d (classParameters q d hd).N₀
            (meetingScale (n + 1))) ∧
      (((meetingScale (n + 2) - meetingScale (n + 1)) *
              (meetingScale n * primeError (classParameters q d hd).d (classParameters q d hd).N₀
                (meetingScale n)) +
            (meetingScale (n + 1) - meetingScale n) *
              (meetingScale (n + 2) * primeError (classParameters q d hd).d
                (classParameters q d hd).N₀ (meetingScale (n + 2)))) /
            (meetingScale (n + 2) - meetingScale n) -
          meetingScale (n + 1) * primeError (classParameters q d hd).d (classParameters q d hd).N₀
            (meetingScale (n + 1)) ≤
        ((meetingScale (n + 2) - meetingScale (n + 1)) *
              (meetingScale n * meetingScale n ^ (8 * ε + 2⁻¹ - 1)) +
            (meetingScale (n + 1) - meetingScale n) *
              (meetingScale (n + 2) * meetingScale (n + 2) ^ (8 * ε + 2⁻¹ - 1))) /
            (meetingScale (n + 2) - meetingScale n) +
          meetingScale (n + 1) *
            (Real.log (meetingScale (n + 1)) / (Nat.totient (classParameters q d hd).N₀ : ℝ) +
              (logDerivMean (classParameters q d hd).d (classParameters q d hd).N₀ 1).re)) := by
  have h1 := ceiling_at_meetings_by_own_assembly q hε d hd
  have h2 := (tendsto_add_atTop_nat 2).eventually h1
  filter_upwards [h1, h2] with n hn1 hn2
  have hnb : primeError (classParameters q d hd).d (classParameters q d hd).N₀ (meetingScale (n + 2))
      ≤ meetingScale (n + 2) ^ (8 * ε + 2⁻¹ - 1) := hn2
  have ha0 : 0 < meetingScale n := lt_of_lt_of_le one_pos (one_le_meetingScale n)
  exact chord_gap_bracket_of (classParameters q d hd) (fnPrimeAtRank (n + 2)) rfl ha0
    (meetingScale_lt_succ n) (meetingScale_lt_succ (n + 1)) hn1 hnb

end RHClosure

assert_avoids RHClosure.chord_gap_bracket_of : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.chord_gap_bracket_at_meetings : New.grh riemannHypothesis RiemannHypothesis
#print axioms RHClosure.chord_gap_bracket_of
#print axioms RHClosure.chord_gap_bracket_at_meetings
