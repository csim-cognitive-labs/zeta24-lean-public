/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.Round26AMPrimeScaleCharacterFaithfulness
import RhGapCriterion.ScientificRebuild20260828.VonMangoldtRigidGrammar
import RhGapCriterion.TrueZeroPerronGrammarCarrierWeld

/-!
# Pre-OFF zero/prime-edge rigidity

This module isolates the rigidity that must exist BEFORE any OFF contradiction is studied.
It contains no OFF assumption and no RH assumption.

The raw ordinate difference `Delta gamma` is deliberately NOT declared positive here: a
universal theorem excluding two distinct genuine zeros at the same height would already carry
terminal RH strength through functional reflection.

Instead we use the lossless transformed zero-side carrier already compiled in the repository.
On one canonical consecutive-prime edge

```text
p n  --->  p (n+1)
```

the two endpoint scale characters form a faithful signature of the complete complex zero.
This is possible because the endpoints are two DISTINCT primes.  The load-bearing theorem is
`voiceScaleCharacter_two_prime_scales_injective`, whose proof uses unique factorization.

Von Mangoldt then certifies that the edge reconstructed through the complete zero channel is
exactly this same canonical edge and has exactly the same positive canonical gap.  Finally the
Perron weld identifies the individual zero/prime table contribution with the endpoint
difference on that same edge, before any sum.

Thus the pre-OFF statement is:

* prime gaps are not free;
* the zero-channel prime edge is not free;
* the member-sensitive transformed zero signature on that edge is not free;
* two distinct genuine zeros cannot have the same transformed edge signature;
* the individual Perron contribution is attached to the same edge before aggregation.

No numerical identity `Delta gamma = g_n` is asserted or needed.
-/

open Real Complex

noncomputable section

namespace RhGap.ScientificRebuild20260829

/-- Lossless transformed signature of a complex zero on ONE canonical consecutive-prime edge.
The edge is represented by its two prime endpoints, not by a lossy scalar projection. -/
noncomputable def canonicalPrimeEdgeVoiceSignature (rho : ℂ) (n : ℕ) : ℂ × ℂ :=
  (RhGap.voiceScaleCharacter rho (Real.log (RhGap.p n)),
    RhGap.voiceScaleCharacter rho (Real.log (RhGap.p (n + 1))))

/-- **Pre-OFF rigidity, core theorem.** On every canonical consecutive-prime edge, the two
endpoint scale characters determine the whole complex zero.  No zeta-zerohood, OFF assumption,
or RH assumption is required for the injectivity itself. -/
theorem canonicalPrimeEdgeVoiceSignature_injective
    {rho sigma : ℂ} (n : ℕ)
    (h : canonicalPrimeEdgeVoiceSignature rho n =
      canonicalPrimeEdgeVoiceSignature sigma n) :
    rho = sigma := by
  exact RhGap.voiceScaleCharacter_two_prime_scales_injective
    (RhGap.p_prime n)
    (RhGap.p_prime (n + 1))
    (ne_of_lt (RhGap.p_strictMono (Nat.lt_succ_self n)))
    (congrArg Prod.fst h)
    (congrArg Prod.snd h)

/-- Therefore every pair of DISTINCT genuine nontrivial zeros has a non-null transformed
signature on EVERY canonical prime edge.  This is the rigorous pre-OFF replacement for the
invalid universal claim that every raw ordinate gap must already be positive. -/
theorem distinct_trueZeros_separated_on_every_canonicalPrimeEdge
    (rho sigma : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hne : rho ≠ sigma) (n : ℕ) :
    canonicalPrimeEdgeVoiceSignature (rho : ℂ) n ≠
      canonicalPrimeEdgeVoiceSignature (sigma : ℂ) n := by
  intro h
  exact hne (Subtype.ext (canonicalPrimeEdgeVoiceSignature_injective n h))

/-- Same signature, but with the prime positions reconstructed from the complete zero/von
Mangoldt channel. -/
noncomputable def vonMangoldtPrimeEdgeVoiceSignature (rho : ℂ) (n : ℕ) : ℂ × ℂ :=
  (RhGap.voiceScaleCharacter rho (Real.log (RhGap.zerosPrimePosition n)),
    RhGap.voiceScaleCharacter rho (Real.log (RhGap.zerosPrimePosition (n + 1))))

/-- Von Mangoldt reconstruction does not change either endpoint of the edge. -/
theorem vonMangoldtPrimeEdgeVoiceSignature_eq_canonical (rho : ℂ) (n : ℕ) :
    vonMangoldtPrimeEdgeVoiceSignature rho n = canonicalPrimeEdgeVoiceSignature rho n := by
  unfold vonMangoldtPrimeEdgeVoiceSignature canonicalPrimeEdgeVoiceSignature
  rw [RhGap.ScientificRebuild20260828.vonMangoldt_prime_position_lock n,
    RhGap.ScientificRebuild20260828.vonMangoldt_prime_position_lock (n + 1)]

/-- Hence the ZERO-RECONSTRUCTED prime edge carries the same injective transformed-zero
signature. -/
theorem distinct_trueZeros_separated_on_every_vonMangoldtPrimeEdge
    (rho sigma : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hne : rho ≠ sigma) (n : ℕ) :
    vonMangoldtPrimeEdgeVoiceSignature (rho : ℂ) n ≠
      vonMangoldtPrimeEdgeVoiceSignature (sigma : ℂ) n := by
  intro h
  apply hne
  apply Subtype.ext
  apply canonicalPrimeEdgeVoiceSignature_injective n
  rw [← vonMangoldtPrimeEdgeVoiceSignature_eq_canonical (rho : ℂ) n,
    ← vonMangoldtPrimeEdgeVoiceSignature_eq_canonical (sigma : ℂ) n]
  exact h

/-- Complete pre-OFF arithmetic lock for one edge: both reconstructed endpoints, the
reconstructed gap, and positivity are the canonical prime data. -/
theorem vonMangoldt_consecutivePrimeEdge_lock (n : ℕ) :
    RhGap.zerosPrimePosition n = RhGap.p n
      ∧ RhGap.zerosPrimePosition (n + 1) = RhGap.p (n + 1)
      ∧ RhGap.zerosPrimeGap n = RhGap.gnat n
      ∧ 0 < RhGap.gnat n := by
  exact ⟨
    RhGap.ScientificRebuild20260828.vonMangoldt_prime_position_lock n,
    RhGap.ScientificRebuild20260828.vonMangoldt_prime_position_lock (n + 1),
    RhGap.ScientificRebuild20260828.vonMangoldt_prime_gap_lock n,
    RhGap.gnat_pos n⟩

/-- The individual zero contribution on this exact prime edge is already an endpoint
difference of the SAME true-zero Perron carrier.  There is no zero-sum aggregation here. -/
theorem individualPerronContribution_is_same_canonicalPrimeEdge
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) (n : ℕ) :
    RhGap.zeroPrimeStepContribution rho n 0 =
      RhGap.carrierPerronEndpoint rho (n + 1) - RhGap.carrierPerronEndpoint rho n := by
  simpa using RhGap.zeroPrimeStepContribution_eq_carrier_endpoint_difference rho n 0

/-- **Bundled pre-OFF rigidity certificate.** Every positive canonical prime gap supports a
member-sensitive transformed zero signature which separates any two distinct genuine zeros,
and the complete zero/von-Mangoldt channel reconstructs exactly that same gap.

This is a pointwise, non-summed zero<->prime-edge rigidity theorem. -/
theorem preOff_zeroPrimeEdge_rigidity
    (rho sigma : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hne : rho ≠ sigma) (n : ℕ) :
    RhGap.zerosPrimeGap n = RhGap.gnat n
      ∧ 0 < RhGap.gnat n
      ∧ canonicalPrimeEdgeVoiceSignature (rho : ℂ) n ≠
        canonicalPrimeEdgeVoiceSignature (sigma : ℂ) n := by
  exact ⟨
    RhGap.ScientificRebuild20260828.vonMangoldt_prime_gap_lock n,
    RhGap.gnat_pos n,
    distinct_trueZeros_separated_on_every_canonicalPrimeEdge rho sigma hne n⟩

end RhGap.ScientificRebuild20260829

#print axioms RhGap.ScientificRebuild20260829.canonicalPrimeEdgeVoiceSignature_injective
#print axioms RhGap.ScientificRebuild20260829.distinct_trueZeros_separated_on_every_canonicalPrimeEdge
#print axioms RhGap.ScientificRebuild20260829.vonMangoldtPrimeEdgeVoiceSignature_eq_canonical
#print axioms RhGap.ScientificRebuild20260829.distinct_trueZeros_separated_on_every_vonMangoldtPrimeEdge
#print axioms RhGap.ScientificRebuild20260829.vonMangoldt_consecutivePrimeEdge_lock
#print axioms RhGap.ScientificRebuild20260829.individualPerronContribution_is_same_canonicalPrimeEdge
#print axioms RhGap.ScientificRebuild20260829.preOff_zeroPrimeEdge_rigidity
