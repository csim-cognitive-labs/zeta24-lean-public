/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Prime.Canonical
import Mathlib.NumberTheory.Chebyshev

/-!
# RHV2 Fresh — M9: functional reconstruction of the prime history

Authority order: `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, then `docs/RHV2_STRATEGIE_LEAN.md`.

Mathematical master §22 requires the chain

    Z  ->  psi_Z  ->  pi_Z  ->  p_n^Z  ->  g_n^Z  ->  G_P^Z

together with the rigidity `psi_Z = psi`, `pi_Z = pi`, `p_n^Z = p_n`,
`g_n^Z = g_n`, `G_P^Z = G_P`.

The retired certificate satisfied this by `zeroPrimeGrammar := canonical` plus
`rfl` — a definitional alias with no content, which `Master/CertificateAudit.lean`
exposes.  This module replaces it with a genuine **reconstruction functor**.

## The factorization

M9 splits cleanly into two halves:

* **M9a (analytic)** — `psi_Z = psi`: the explicit formula, which turns the
  complete genuine zero source into the Chebyshev function.  This is *not*
  available in Mathlib and is *not* asserted anywhere in this file.

* **M9b (deterministic)** — everything downstream of `psi_Z`.  Given only a
  `psi` channel, the whole prime history is recomputed by explicit functions:
  von Mangoldt weights by first difference, primality by the exact
  characterisation `Lambda n = log n`, then counting, ranks and gaps.

M9b is proved here in full.  The reconstruction is applied to the *channel*, so
the rigidity is `congrArg` through real functions, never `rfl` on an alias:

    reconstruct psi_Z = reconstruct psi   requires the hypothesis  psi_Z = psi .

That the reconstruction has genuine content is itself proved:
`thm_reconstruction_is_not_a_definitional_alias` exhibits a channel whose
reconstruction differs from the canonical history.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

open ArithmeticFunction

/-! ## 1. The reconstruction functor, applied to an arbitrary psi channel -/

/-- Von Mangoldt weight recovered from a `psi` channel by first difference. -/
noncomputable def fnWeightFromPsi (psiChannel : ℝ → ℝ) (n : ℕ) : ℝ :=
  psiChannel (n : ℝ) - psiChannel ((n : ℝ) - 1)

/-- Primality recovered from a `psi` channel.

The characterisation is exact: a prime power `p^k` carries weight `log p`,
while its own logarithm is `k log p`; the two agree exactly when `k = 1`. -/
def PPrimeFromPsi (psiChannel : ℝ → ℝ) (n : ℕ) : Prop :=
  2 ≤ n ∧ fnWeightFromPsi psiChannel n = Real.log (n : ℝ)

/-- Prime counting recovered from a `psi` channel. -/
noncomputable def fnCountingFromPsi (psiChannel : ℝ → ℝ) (nBound : ℕ) : ℕ :=
  letI := Classical.dec
  ((Finset.range (nBound + 1)).filter (PPrimeFromPsi psiChannel)).card

/-- Prime at a given rank, recovered from a `psi` channel. -/
noncomputable def fnPrimeAtRankFromPsi
    (psiChannel : ℝ → ℝ) (nRank : ℕ) : ℕ :=
  Nat.nth (PPrimeFromPsi psiChannel) nRank

/-- Prime gap at a given rank, recovered from a `psi` channel. -/
noncomputable def fnGapAtRankFromPsi
    (psiChannel : ℝ → ℝ) (nRank : ℕ) : ℕ :=
  fnPrimeAtRankFromPsi psiChannel (nRank + 1) -
    fnPrimeAtRankFromPsi psiChannel nRank

/-- The complete reconstructed prime history of a `psi` channel.

Every component is a function of the channel alone.  There is no field that
stores a conclusion. -/
structure TPrimeGrammar where
  psi : ℝ → ℝ
  weight : ℕ → ℝ
  isPrime : ℕ → Prop
  counting : ℕ → ℕ
  primeAt : ℕ → ℕ
  gapAt : ℕ → ℕ

/-- **The reconstruction functor.**  One function, applied to the channel. -/
noncomputable def fnReconstructGrammar (psiChannel : ℝ → ℝ) : TPrimeGrammar where
  psi := psiChannel
  weight := fnWeightFromPsi psiChannel
  isPrime := PPrimeFromPsi psiChannel
  counting := fnCountingFromPsi psiChannel
  primeAt := fnPrimeAtRankFromPsi psiChannel
  gapAt := fnGapAtRankFromPsi psiChannel

/-- The canonical arithmetic history is the reconstruction of the genuine
Chebyshev channel.  It is *not* a separate definition: the canonical object and
the zero-side object are the same functor at two arguments. -/
noncomputable def rhv2CanonicalGrammar : TPrimeGrammar :=
  fnReconstructGrammar Chebyshev.psi

/-! ## 2. The channel really does carry the von Mangoldt weights -/

/-- First difference of the genuine Chebyshev function returns `Lambda`. -/
theorem thm_weightFromPsi_chebyshev
    {n : ℕ} (hn : 1 ≤ n) :
    fnWeightFromPsi Chebyshev.psi n = Λ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold fnWeightFromPsi Chebyshev.psi
  have hFloorSucc : ⌊((m + 1 : ℕ) : ℝ)⌋₊ = m + 1 := by
    rw [Nat.floor_natCast]
  have hFloorPred : ⌊((m + 1 : ℕ) : ℝ) - 1⌋₊ = m := by
    push_cast
    rw [show (m : ℝ) + 1 - 1 = (m : ℝ) by ring]
    simp
  rw [hFloorSucc, hFloorPred]
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le m)]
  ring

/-! ## 3. Primality is exactly recoverable -/

/-- **Exact recovery of primality from the von Mangoldt weight.**

`n` is prime iff `n >= 2` and `Lambda n = log n`.  This is the arithmetic core
of M9b: it is what makes the prime history a *function* of the `psi` channel. -/
theorem thm_prime_iff_vonMangoldt_eq_log
    (n : ℕ) :
    Nat.Prime n ↔ (2 ≤ n ∧ Λ n = Real.log (n : ℝ)) := by
  constructor
  · intro hp
    exact ⟨hp.two_le, vonMangoldt_apply_prime hp⟩
  · rintro ⟨hTwo, hWeight⟩
    have hLogPos : 0 < Real.log (n : ℝ) := by
      apply Real.log_pos
      exact_mod_cast hTwo.trans_lt' one_lt_two
    by_cases hPP : IsPrimePow n
    · obtain ⟨p, k, hpPrime, hkPos, hpk⟩ := hPP
      have hpNat : Nat.Prime p := Nat.prime_iff.mpr hpPrime
      have hkNe : k ≠ 0 := hkPos.ne'
      have hLambda : Λ n = Real.log (p : ℝ) := by
        rw [← hpk, vonMangoldt_apply_pow hkNe, vonMangoldt_apply_prime hpNat]
      have hLogN : Real.log (n : ℝ) = (k : ℝ) * Real.log (p : ℝ) := by
        rw [← hpk]
        push_cast
        rw [Real.log_pow]
      have hLogPPos : 0 < Real.log (p : ℝ) := by
        apply Real.log_pos
        exact_mod_cast hpNat.one_lt
      have hkOne : (k : ℝ) = 1 := by
        rw [hLambda, hLogN] at hWeight
        nlinarith [hWeight, hLogPPos]
      have : k = 1 := by exact_mod_cast hkOne
      subst this
      rw [pow_one] at hpk
      exact hpk ▸ hpNat
    · rw [vonMangoldt_eq_zero_iff.mpr hPP] at hWeight
      linarith [hWeight, hLogPos]

/-- Primality recovered from the genuine Chebyshev channel is exactly
`Nat.Prime`. -/
theorem thm_primeFromPsi_chebyshev_iff (n : ℕ) :
    PPrimeFromPsi Chebyshev.psi n ↔ Nat.Prime n := by
  unfold PPrimeFromPsi
  rw [thm_prime_iff_vonMangoldt_eq_log n]
  constructor
  · rintro ⟨hTwo, hEq⟩
    exact ⟨hTwo, by rwa [thm_weightFromPsi_chebyshev (by omega)] at hEq⟩
  · rintro ⟨hTwo, hEq⟩
    exact ⟨hTwo, by rwa [thm_weightFromPsi_chebyshev (by omega : 1 ≤ n)]⟩

/-- The reconstructed primality predicate of the genuine channel is `Nat.Prime`
as a predicate. -/
theorem thm_primeFromPsi_chebyshev_eq :
    PPrimeFromPsi Chebyshev.psi = Nat.Prime := by
  funext n
  exact propext (thm_primeFromPsi_chebyshev_iff n)

/-- The reconstructed rank function of the genuine channel is the canonical
prime sequence of `Prime/Canonical.lean`. -/
theorem thm_primeAtRankFromPsi_chebyshev_eq :
    fnPrimeAtRankFromPsi Chebyshev.psi = fnPrimeAtRank := by
  funext r
  unfold fnPrimeAtRankFromPsi fnPrimeAtRank
  rw [thm_primeFromPsi_chebyshev_eq]

/-! ## 4. M9b: the rigidity, obtained by transport and not by `rfl` -/

/-- **M9b.**  If the zero-side channel agrees with the genuine Chebyshev
channel, then the *entire* reconstructed history agrees with the canonical
history — weights, primality, counting, ranks and gaps.

The proof is transport along the hypothesis through the reconstruction functor.
It is unavailable without that hypothesis, which is exactly the difference
between this module and the retired definitional alias. -/
theorem thm_M9b_grammar_rigidity
    {psiZ : ℝ → ℝ}
    (hChannel : psiZ = Chebyshev.psi) :
    fnReconstructGrammar psiZ = rhv2CanonicalGrammar := by
  unfold rhv2CanonicalGrammar
  rw [hChannel]

/-- Component form of M9b, matching the master's list. -/
theorem thm_M9b_components
    {psiZ : ℝ → ℝ}
    (hChannel : psiZ = Chebyshev.psi) :
    (fnReconstructGrammar psiZ).psi = Chebyshev.psi ∧
      (fnReconstructGrammar psiZ).isPrime = Nat.Prime ∧
      (fnReconstructGrammar psiZ).primeAt = fnPrimeAtRank ∧
      (fnReconstructGrammar psiZ).counting =
        fnCountingFromPsi Chebyshev.psi ∧
      (fnReconstructGrammar psiZ).gapAt =
        fnGapAtRankFromPsi Chebyshev.psi := by
  subst hChannel
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩
  · exact thm_primeFromPsi_chebyshev_eq
  · exact thm_primeAtRankFromPsi_chebyshev_eq

/-- Every deterministic observable of the prime history is transported, which
covers the master's presence/absence/order/neighbourhood/entry/exit/transition/
pattern/family/return/occurrence list without inventing ad-hoc definitions. -/
theorem thm_M9b_transports_every_observable
    {psiZ : ℝ → ℝ}
    (hChannel : psiZ = Chebyshev.psi)
    {α : Type*} (F : TPrimeGrammar → α) :
    F (fnReconstructGrammar psiZ) = F rhv2CanonicalGrammar := by
  rw [thm_M9b_grammar_rigidity hChannel]

/-! ## 5. The reconstruction is not a definitional alias

The retired certificate could be inhabited by `zeroGrammar := canonical` with
`rfl`.  Here that is impossible: the reconstruction genuinely depends on its
channel, as the zero channel witnesses. -/

/-- The zero channel reconstructs no primes at all. -/
theorem thm_zeroChannel_reconstructs_no_primes (n : ℕ) :
    ¬ PPrimeFromPsi (fun _ => 0) n := by
  rintro ⟨hTwo, hWeight⟩
  have hLogPos : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast hTwo.trans_lt' one_lt_two
  unfold fnWeightFromPsi at hWeight
  simp only [sub_self] at hWeight
  linarith [hWeight, hLogPos]

/-- **The reconstruction has genuine content.**  There is a channel whose
reconstruction differs from the canonical history, so `fnReconstructGrammar`
is not a constant function and M9b is not provable by `rfl`. -/
theorem thm_reconstruction_is_not_a_definitional_alias :
    fnReconstructGrammar (fun _ => 0) ≠ rhv2CanonicalGrammar := by
  intro hEq
  have hPred :
      PPrimeFromPsi (fun _ => 0) = Nat.Prime := by
    have hProj := congrArg TPrimeGrammar.isPrime hEq
    simp only [fnReconstructGrammar, rhv2CanonicalGrammar] at hProj
    rw [thm_primeFromPsi_chebyshev_eq] at hProj
    exact hProj
  have hTwo : PPrimeFromPsi (fun _ => 0) 2 := by
    rw [hPred]; exact Nat.prime_two
  exact thm_zeroChannel_reconstructs_no_primes 2 hTwo

/-! ## 6. M9b component equalities, stated explicitly

Mathematical master §52 requires the reconstruction to be exposed *component by
component*, not merely covered by an arbitrary transported observable.  The five
identities

    Lambda_Z = Lambda,  Prime_Z = Prime,  pi_Z = pi,  p_n^Z = p_n,  g_n^Z = g_n

are produced individually below and then regrouped. -/

/-- Component 1 (weights): the reconstructed weight function of the genuine
channel is the von Mangoldt function on every index `>= 1`. -/
theorem thm_weightFromPsi_chebyshev_eq_vonMangoldt :
    ∀ n : ℕ, 1 ≤ n → fnWeightFromPsi Chebyshev.psi n = Λ n :=
  fun _ hn => thm_weightFromPsi_chebyshev hn

/-- Component 3 (counting): the reconstructed counting function of the genuine
channel is exactly Mathlib's inclusive `Nat.primeCounting`. -/
theorem thm_countingFromPsi_chebyshev_eq_primeCounting :
    fnCountingFromPsi Chebyshev.psi = Nat.primeCounting := by
  funext nBound
  unfold fnCountingFromPsi
  rw [thm_primeFromPsi_chebyshev_eq]
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Component 5 (gaps): the reconstructed gap function of the genuine channel is
the canonical prime gap of `Prime/Canonical.lean` at every rank. -/
theorem thm_gapAtRankFromPsi_chebyshev_eq_canonicalGap :
    ∀ nRank : ℕ,
      fnGapAtRankFromPsi Chebyshev.psi nRank =
        nCanonicalPrimeGap (fnCanonicalPrimeEdge nRank) := by
  intro nRank
  unfold fnGapAtRankFromPsi nCanonicalPrimeGap
  rw [thm_primeAtRankFromPsi_chebyshev_eq]
  rfl

/-- **M9b, complete.**  Once the zero channel is the genuine Chebyshev channel,
every one of the master's five reconstructed components equals its canonical
counterpart, individually and by name. -/
theorem thm_M9b_complete_component_equalities
    {psiZ : ℝ → ℝ}
    (hChannel : psiZ = Chebyshev.psi) :
    (∀ n : ℕ, 1 ≤ n → (fnReconstructGrammar psiZ).weight n = Λ n) ∧
      (fnReconstructGrammar psiZ).isPrime = Nat.Prime ∧
      (fnReconstructGrammar psiZ).counting = Nat.primeCounting ∧
      (fnReconstructGrammar psiZ).primeAt = fnPrimeAtRank ∧
      (∀ nRank : ℕ, (fnReconstructGrammar psiZ).gapAt nRank =
        nCanonicalPrimeGap (fnCanonicalPrimeEdge nRank)) := by
  subst hChannel
  exact ⟨thm_weightFromPsi_chebyshev_eq_vonMangoldt,
    thm_primeFromPsi_chebyshev_eq,
    thm_countingFromPsi_chebyshev_eq_primeCounting,
    thm_primeAtRankFromPsi_chebyshev_eq,
    thm_gapAtRankFromPsi_chebyshev_eq_canonicalGap⟩

/-! Surface audit. -/

#check thm_weightFromPsi_chebyshev
#check thm_prime_iff_vonMangoldt_eq_log
#check thm_primeAtRankFromPsi_chebyshev_eq
#check thm_M9b_grammar_rigidity
#check thm_M9b_transports_every_observable
#check thm_countingFromPsi_chebyshev_eq_primeCounting
#check thm_gapAtRankFromPsi_chebyshev_eq_canonicalGap
#check thm_M9b_complete_component_equalities
#check thm_reconstruction_is_not_a_definitional_alias

end RHV2Fresh
