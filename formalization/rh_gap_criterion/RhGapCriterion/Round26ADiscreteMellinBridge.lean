/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.Round25M50TerminalMellinEnergy
import RhGapCriterion.Round25G2CCorrectedTEmbedding
import RhGapCriterion.Round25G2CNormalizedWindowEnergy

/-!
# Tour 26-A (M.54, Phase I) — pont exact discret → continu

Mission M.54, Phase I. `docs/Strategie_Fondatrice_Recherche_RH.md` §7.1 (Tour 26-A) is the
mathematical authority for the scope of this file.

## What this file proves (unconditional, no `sorry`/`admit`/new axiom)

1. **`thetaErrorReal_between_primes`**: the exact affine identity of the continuous θ-error
   signal `thetaErrorReal t = t - θ(⌊t⌋₊)` between two consecutive primes `p m ≤ t < p (m+1)`,
   reusing `theta_locally_const` (`Basic.lean`, already proved) and
   `correctedTAtPrime_eq_p_sub_chebyshev` (`Round25G2CCorrectedTEmbedding.lean`) verbatim.

2. **`thetaLocalEnergy_prime_gap_le`**: an explicit, unconditional bound on the local Mellin
   energy integral over a single prime gap `[p m, p (m+1)]`, in terms of the exact gap
   `(g m : ℝ)` and `correctedTAtPrime m` only — no external hypothesis on the size of the gap.
-/

open MeasureTheory Real Finset

namespace RhGap

/-! ## 1. Exact affine identity between consecutive primes -/

/-- **`thetaErrorReal_between_primes` (26-A, step 1).** Between two consecutive primes
`p m ≤ t < p (m + 1)`, the continuous θ-error signal is exactly the affine function
`(t - p m) + correctedTAtPrime m`. -/
theorem thetaErrorReal_between_primes {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht1 : (p m : ℝ) ≤ t) (ht2 : t < (p (m + 1) : ℝ)) :
    thetaErrorReal t = (t - (p m : ℝ)) + correctedTAtPrime m := by
  have ht0 : (0 : ℝ) ≤ t := le_trans (by exact_mod_cast Nat.zero_le (p m)) ht1
  have hfloor_ge : p m ≤ ⌊t⌋₊ := Nat.le_floor ht1
  have hfloor_lt : ⌊t⌋₊ < p (m + 1) := (Nat.floor_lt ht0).mpr ht2
  have hloc : chebyshevθ ⌊t⌋₊ = chebyshevθ (p m) := theta_locally_const hfloor_ge hfloor_lt
  have hcp := correctedTAtPrime_eq_p_sub_chebyshev m hm
  unfold thetaErrorReal
  rw [hloc]
  linarith

/-- The θ-error signal evaluated exactly at a prime is exactly `correctedTAtPrime`. -/
theorem thetaErrorReal_at_prime {m : ℕ} (hm : 1 ≤ m) :
    thetaErrorReal (p m : ℝ) = correctedTAtPrime m := by
  have ht1 : (p m : ℝ) ≤ (p m : ℝ) := le_refl _
  have ht2 : (p m : ℝ) < (p (m + 1) : ℝ) := by
    exact_mod_cast p_strictMono (Nat.lt_succ_self m)
  have := thetaErrorReal_between_primes hm ht1 ht2
  simpa using this

/-! ## 2. Real-valued exact prime gap -/

/-- The canonical integer gap `g m`, cast to `ℝ`, equals `p (m+1) - p m`. -/
theorem gReal_eq (m : ℕ) : ((g m : ℤ) : ℝ) = (p (m + 1) : ℝ) - (p m : ℝ) := by
  unfold g
  push_cast
  ring

theorem gReal_nonneg (m : ℕ) : (0 : ℝ) ≤ ((g m : ℤ) : ℝ) := by
  rw [gReal_eq]
  have h : p m ≤ p (m + 1) := p_strictMono.monotone (Nat.le_succ m)
  have : (p m : ℝ) ≤ (p (m + 1) : ℝ) := by exact_mod_cast h
  linarith

/-! ## 3. Local Mellin energy bound over a single prime gap -/

/-- Uniform bound on `|thetaErrorReal|` over the CLOSED gap `[p m, p (m+1)]` (needed only for
interval integrability; not the tight quadratic bound used for the value inequality). -/
theorem thetaErrorReal_bound_on_prime_gap {m : ℕ} (hm : 1 ≤ m) :
    ∀ t ∈ Set.Icc (p m : ℝ) (p (m + 1) : ℝ),
      |thetaErrorReal t|
        ≤ ((g m : ℤ) : ℝ) + |correctedTAtPrime m| + |correctedTAtPrime (m + 1)| := by
  intro t ht
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · have haff := thetaErrorReal_between_primes hm ht.1 hlt
    have hnn : 0 ≤ t - (p m : ℝ) := by linarith [ht.1]
    have hle : t - (p m : ℝ) ≤ ((g m : ℤ) : ℝ) := by rw [gReal_eq]; linarith [hlt.le]
    calc |thetaErrorReal t| = |(t - (p m : ℝ)) + correctedTAtPrime m| := by rw [haff]
      _ ≤ |t - (p m : ℝ)| + |correctedTAtPrime m| := abs_add_le _ _
      _ = (t - (p m : ℝ)) + |correctedTAtPrime m| := by rw [abs_of_nonneg hnn]
      _ ≤ ((g m : ℤ) : ℝ) + |correctedTAtPrime m| := by linarith [hle]
      _ ≤ ((g m : ℤ) : ℝ) + |correctedTAtPrime m| + |correctedTAtPrime (m + 1)| := by
          linarith [abs_nonneg (correctedTAtPrime (m + 1))]
  · have he : thetaErrorReal (p (m + 1) : ℝ) = correctedTAtPrime (m + 1) :=
      thetaErrorReal_at_prime (by omega)
    rw [heq, he]
    have hgnn := gReal_nonneg m
    linarith [abs_nonneg (correctedTAtPrime m), le_abs_self (correctedTAtPrime (m + 1))]

theorem thetaErrorReal_measurable' : Measurable thetaErrorReal := thetaErrorReal_measurable

/-- Interval integrability of the θ-Mellin energy density over a single prime gap. -/
theorem thetaLocalEnergy_prime_gap_intervalIntegrable {m : ℕ} (hm : 1 ≤ m) :
    IntervalIntegrable (fun t => (thetaErrorReal t) ^ 2 / t ^ 2)
      MeasureTheory.volume (p m : ℝ) (p (m + 1) : ℝ) :=
  bounded_measurable_sq_div_sq_intervalIntegrable
    (show (0:ℝ) < (p m : ℝ) by have := two_le_p_real m; linarith)
    (by exact_mod_cast (p_strictMono.monotone (Nat.le_succ m)))
    thetaErrorReal_measurable (thetaErrorReal_bound_on_prime_gap hm)

/-- **`thetaLocalEnergy_prime_gap_le` (26-A, step 2 target).** Explicit, unconditional bound
on the local θ-Mellin energy integral over a single prime gap `[p m, p (m+1)]`, purely in
terms of the exact gap `g m` and `correctedTAtPrime m` — no external hypothesis on the size
of the gap (no PNT-strength gap conjecture is used). -/
theorem thetaLocalEnergy_prime_gap_le {m : ℕ} (hm : 1 ≤ m) :
    (∫ t in (p m : ℝ)..(p (m + 1) : ℝ), (thetaErrorReal t) ^ 2 / t ^ 2)
      ≤ (2 * ((g m : ℤ) : ℝ) ^ 2 + 2 * (correctedTAtPrime m) ^ 2)
          * ((g m : ℤ) : ℝ) / (p m : ℝ) ^ 2 := by
  set c : ℝ := correctedTAtPrime m with hc
  set gm : ℝ := ((g m : ℤ) : ℝ) with hgm
  have hpm_pos : (0 : ℝ) < (p m : ℝ) := by
    have := two_le_p_real m; linarith
  have hab : (p m : ℝ) ≤ (p (m + 1) : ℝ) := by
    exact_mod_cast (p_strictMono.monotone (Nat.le_succ m))
  have hgnn : 0 ≤ gm := gReal_nonneg m
  have hCbound : (0:ℝ) ≤ (2 * gm ^ 2 + 2 * c ^ 2) / (p m : ℝ) ^ 2 := by positivity
  have hIf : IntervalIntegrable (fun t => (thetaErrorReal t) ^ 2 / t ^ 2)
      MeasureTheory.volume (p m : ℝ) (p (m + 1) : ℝ) :=
    thetaLocalEnergy_prime_gap_intervalIntegrable hm
  have hIg : IntervalIntegrable (fun _ : ℝ => (2 * gm ^ 2 + 2 * c ^ 2) / (p m : ℝ) ^ 2)
      MeasureTheory.volume (p m : ℝ) (p (m + 1) : ℝ) := intervalIntegrable_const
  have hpt : ∀ t ∈ Set.Ioo (p m : ℝ) (p (m + 1) : ℝ),
      (thetaErrorReal t) ^ 2 / t ^ 2 ≤ (2 * gm ^ 2 + 2 * c ^ 2) / (p m : ℝ) ^ 2 := by
    intro t ht
    have ht1 : (p m : ℝ) ≤ t := ht.1.le
    have ht2 : t < (p (m + 1) : ℝ) := ht.2
    have htpos : 0 < t := lt_of_lt_of_le hpm_pos ht1
    have haff : thetaErrorReal t = (t - (p m : ℝ)) + c := thetaErrorReal_between_primes hm ht1 ht2
    have hu_nonneg : 0 ≤ t - (p m : ℝ) := by linarith
    have hu_le : t - (p m : ℝ) ≤ gm := by rw [hgm, gReal_eq]; linarith
    have hsq : ((t - (p m : ℝ)) + c) ^ 2 ≤ 2 * gm ^ 2 + 2 * c ^ 2 := by
      nlinarith [sq_nonneg ((t - (p m : ℝ)) - gm), sq_nonneg ((t - (p m : ℝ)) + gm),
        sq_nonneg ((t - (p m : ℝ)) - c), hu_nonneg, hu_le]
    have ht2sq : (p m : ℝ) ^ 2 ≤ t ^ 2 := by
      apply pow_le_pow_left₀ hpm_pos.le ht1
    rw [haff]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((t - (p m:ℝ)) + c) ^ 2 * (p m : ℝ) ^ 2
        ≤ (2 * gm ^ 2 + 2 * c ^ 2) * (p m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ ≤ (2 * gm ^ 2 + 2 * c ^ 2) * t ^ 2 :=
          mul_le_mul_of_nonneg_left ht2sq (by positivity)
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hab hIf hIg hpt
  rw [intervalIntegral.integral_const] at hmono
  calc (∫ t in (p m : ℝ)..(p (m + 1) : ℝ), (thetaErrorReal t) ^ 2 / t ^ 2)
      ≤ ((p (m+1):ℝ) - (p m:ℝ)) • ((2 * gm ^ 2 + 2 * c ^ 2) / (p m : ℝ) ^ 2) := hmono
    _ = (2 * gm ^ 2 + 2 * c ^ 2) * gm / (p m : ℝ) ^ 2 := by
        rw [smul_eq_mul, hgm, gReal_eq]; ring

/-! ## 4. Global window bound via Chasles telescoping over prime gaps -/

/-- Generic global bound on `|thetaErrorReal|`, valid for every `t ≥ 0` (no window
restriction). Same classical ingredients as `thetaErrorReal_bound_on_window`
(`Chebyshev.theta_nonneg`, `Chebyshev.theta_le_log4_mul_x`), without the window hypothesis. -/
theorem thetaErrorReal_bound_global {t : ℝ} (ht : 0 ≤ t) :
    |thetaErrorReal t| ≤ (1 + Real.log 4) * t := by
  rw [thetaErrorReal_eq]
  have hlog4 : (0:ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hθnonneg : 0 ≤ Chebyshev.theta t := Chebyshev.theta_nonneg t
  have hθub : Chebyshev.theta t ≤ Real.log 4 * t := Chebyshev.theta_le_log4_mul_x ht
  rw [abs_le]
  constructor <;> nlinarith

/-- **Discrete canonical bridge energy (Phase I / 26-A).** Finite sum over the primes
enclosed by `[p 1, p ⌈2 e^U⌉₊]`, built purely from exact prime-gap data (`g`,
`correctedTAtPrime`) — no external hypothesis on the size of any gap. This is a genuinely
new canonical object: unlike `normalizedRWindowEnergy`/`normalizedCorrectedSampleEnergy`
(M.49), which use a Gram clipped-interval-length weight and a single global `exp(-2U)`
normalization, this object carries the EXACT per-gap `1/(p k)^2` weight forced by the
actual Mellin measure `dt/t^2` — the quantity directly produced by Chasles telescoping of
the continuous integral, with no approximation beyond the single-gap bound
`thetaLocalEnergy_prime_gap_le`. Identifying it exactly with the M.49 discrete energy
(up to explicit bounded constants) is the exact remaining obligation for 26-B1. -/
noncomputable def primeGapDiscreteEnergy (U : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 (⌈2 * Real.exp U⌉₊),
    (2 * ((g k : ℤ) : ℝ) ^ 2 + 2 * (correctedTAtPrime k) ^ 2) * ((g k : ℤ) : ℝ) / (p k : ℝ) ^ 2

theorem primeGapDiscreteEnergy_nonneg (U : ℝ) : 0 ≤ primeGapDiscreteEnergy U := by
  unfold primeGapDiscreteEnergy
  apply Finset.sum_nonneg
  intro k _
  have hgnn := gReal_nonneg k
  have hpk_pos : (0:ℝ) < (p k:ℝ) := by have := two_le_p_real k; linarith
  positivity

/-- **`thetaMellinLocalEnergy_le_canonical_discrete_energy` (Phase I / 26-A terminal
target).** The continuous θ-Mellin local energy over the dyadic window `[e^U, 2e^U]` is
bounded, for every `U ≥ log 3`, by the explicit finite discrete sum `primeGapDiscreteEnergy
U`. Proof: extend the window to `[p 1, p ⌈2e^U⌉₊]` (nonneg integrand,
`intervalIntegral.integral_mono_interval`), Chasles-telescope this superset interval into
exact adjacent prime gaps (`sum_integral_adjacent_intervals_Ico`), and bound each gap by
`thetaLocalEnergy_prime_gap_le`. No `g_m` gap-size hypothesis is used anywhere. -/
theorem thetaMellinLocalEnergy_le_canonical_discrete_energy
    {U : ℝ} (hU : Real.log 3 ≤ U) :
    thetaMellinLocalEnergy U ≤ primeGapDiscreteEnergy U := by
  unfold primeGapDiscreteEnergy
  set m1 : ℕ := ⌈2 * Real.exp U⌉₊ with hm1def
  have heU3 : (3:ℝ) ≤ Real.exp U := by
    have hmono := Real.exp_le_exp.mpr hU
    rwa [Real.exp_log (by norm_num : (0:ℝ) < 3)] at hmono
  have hexpU_pos : 0 < Real.exp U := Real.exp_pos U
  have hp1 : (p 1 : ℝ) = 3 := by exact_mod_cast p_one
  have hca : (p 1 : ℝ) ≤ Real.exp U := by rw [hp1]; exact heU3
  have hab : Real.exp U ≤ 2 * Real.exp U := by linarith
  have hm1_ge : (2 : ℝ) * Real.exp U ≤ (m1 : ℝ) := by rw [hm1def]; exact Nat.le_ceil _
  have hp_ge_index : ∀ k : ℕ, (k : ℝ) ≤ (p k : ℝ) := fun k => by exact_mod_cast le_p k
  have hbd : 2 * Real.exp U ≤ (p m1 : ℝ) := le_trans hm1_ge (hp_ge_index m1)
  have hm1_ge6 : 1 ≤ m1 := by
    have h6 : (6:ℝ) ≤ (m1:ℝ) := by nlinarith [hm1_ge, heU3]
    have : (1:ℝ) ≤ (m1:ℝ) := by linarith
    exact_mod_cast this
  have hIf : IntervalIntegrable (fun t => (thetaErrorReal t) ^ 2 / t ^ 2)
      MeasureTheory.volume (p 1 : ℝ) (p m1 : ℝ) :=
    IntervalIntegrable.trans_iterate_Ico (a := fun k => (p k : ℝ)) (m := 1) (n := m1) hm1_ge6
      (fun k hk => thetaLocalEnergy_prime_gap_intervalIntegrable
        (by rw [Set.mem_Ico] at hk; omega))
  have hf_nonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (p 1 : ℝ) (p m1 : ℝ))]
      (fun t => (thetaErrorReal t) ^ 2 / t ^ 2) :=
    Filter.Eventually.of_forall (fun t => by positivity)
  have hext := intervalIntegral.integral_mono_interval hca hab hbd hf_nonneg hIf
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (f := fun t => (thetaErrorReal t) ^ 2 / t ^ 2) (a := fun k => (p k : ℝ)) hm1_ge6
    (fun k hk => thetaLocalEnergy_prime_gap_intervalIntegrable
      (by rw [Set.mem_Ico] at hk; omega))
  have hterm : ∀ k ∈ Finset.Ico 1 m1,
      (∫ t in (p k : ℝ)..(p (k + 1) : ℝ), (thetaErrorReal t) ^ 2 / t ^ 2)
        ≤ (2 * ((g k : ℤ) : ℝ) ^ 2 + 2 * (correctedTAtPrime k) ^ 2)
            * ((g k : ℤ) : ℝ) / (p k : ℝ) ^ 2 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    exact thetaLocalEnergy_prime_gap_le (by omega)
  have hboundsum := Finset.sum_le_sum hterm
  show (∫ t in Real.exp U..(2 * Real.exp U), (thetaErrorReal t) ^ 2 / t ^ 2) ≤ _
  calc (∫ t in Real.exp U..(2 * Real.exp U), (thetaErrorReal t) ^ 2 / t ^ 2)
      ≤ ∫ t in (p 1 : ℝ)..(p m1 : ℝ), (thetaErrorReal t) ^ 2 / t ^ 2 := hext
    _ = ∑ k ∈ Finset.Ico 1 m1, ∫ t in (p k : ℝ)..(p (k + 1) : ℝ), (thetaErrorReal t) ^ 2 / t ^ 2 :=
        hsum.symm
    _ ≤ ∑ k ∈ Finset.Ico 1 m1,
          (2 * ((g k : ℤ) : ℝ) ^ 2 + 2 * (correctedTAtPrime k) ^ 2)
            * ((g k : ℤ) : ℝ) / (p k : ℝ) ^ 2 := hboundsum

end RhGap
