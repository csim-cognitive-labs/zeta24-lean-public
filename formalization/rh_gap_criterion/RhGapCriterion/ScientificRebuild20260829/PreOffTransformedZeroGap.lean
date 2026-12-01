/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260829.PreOffZeroPrimeEdgeRigidity

/-!
# Pre-OFF transformed zero gap

A raw ordinate gap is only one coordinate of the zero relation.  The lossless relation carried
by the transformed zero grammar on a canonical prime edge is the ordered pair of differences of
its two endpoint scale characters.

For the edge `p n -> p (n+1)` define

```text
TGAP_n(rho,sigma)
  = ( chi_sigma(log p_n)     - chi_rho(log p_n),
      chi_sigma(log p_{n+1}) - chi_rho(log p_{n+1}) ).
```

The two endpoint scales are distinct primes, hence this transformed gap is zero IF AND ONLY IF
the two complex members are identical.  This is entirely pre-OFF: no functional mirror, no RH,
no zero ordering and no sum occur in the theorem.
-/

open Real Complex

noncomputable section

namespace RhGap.ScientificRebuild20260829

/-- Lossless transformed difference between two complex members on one canonical prime edge. -/
noncomputable def transformedZeroGapOnPrimeEdge (rho sigma : ℂ) (n : ℕ) : ℂ × ℂ :=
  (RhGap.voiceScaleCharacter sigma (Real.log (RhGap.p n))
      - RhGap.voiceScaleCharacter rho (Real.log (RhGap.p n)),
    RhGap.voiceScaleCharacter sigma (Real.log (RhGap.p (n + 1)))
      - RhGap.voiceScaleCharacter rho (Real.log (RhGap.p (n + 1))))

/-- The transformed edge gap vanishes exactly when the two full complex members coincide. -/
theorem transformedZeroGapOnPrimeEdge_eq_zero_iff
    (rho sigma : ℂ) (n : ℕ) :
    transformedZeroGapOnPrimeEdge rho sigma n = (0, 0) ↔ rho = sigma := by
  constructor
  · intro h
    apply canonicalPrimeEdgeVoiceSignature_injective n
    apply Prod.ext
    · have hfst :
          RhGap.voiceScaleCharacter sigma (Real.log (RhGap.p n))
            - RhGap.voiceScaleCharacter rho (Real.log (RhGap.p n)) = 0 := by
        simpa [transformedZeroGapOnPrimeEdge] using congrArg Prod.fst h
      exact (sub_eq_zero.mp hfst).symm
    · have hsnd :
          RhGap.voiceScaleCharacter sigma (Real.log (RhGap.p (n + 1)))
            - RhGap.voiceScaleCharacter rho (Real.log (RhGap.p (n + 1))) = 0 := by
        simpa [transformedZeroGapOnPrimeEdge] using congrArg Prod.snd h
      exact (sub_eq_zero.mp hsnd).symm
  · intro h
    subst sigma
    simp [transformedZeroGapOnPrimeEdge]

/-- Consequently every two distinct genuine nontrivial zeros have a NONZERO transformed gap on
every canonical prime edge. -/
theorem transformedZeroGapOnPrimeEdge_ne_zero_of_distinct_trueZeros
    (rho sigma : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hne : rho ≠ sigma) (n : ℕ) :
    transformedZeroGapOnPrimeEdge (rho : ℂ) (sigma : ℂ) n ≠ (0, 0) := by
  intro hzero
  have heq : (rho : ℂ) = (sigma : ℂ) :=
    (transformedZeroGapOnPrimeEdge_eq_zero_iff (rho : ℂ) (sigma : ℂ) n).mp hzero
  exact hne (Subtype.ext heq)

/-- Von Mangoldt-reconstructed endpoint version of the same transformed gap. -/
noncomputable def transformedZeroGapOnVonMangoldtEdge (rho sigma : ℂ) (n : ℕ) : ℂ × ℂ :=
  (RhGap.voiceScaleCharacter sigma (Real.log (RhGap.zerosPrimePosition n))
      - RhGap.voiceScaleCharacter rho (Real.log (RhGap.zerosPrimePosition n)),
    RhGap.voiceScaleCharacter sigma (Real.log (RhGap.zerosPrimePosition (n + 1)))
      - RhGap.voiceScaleCharacter rho (Real.log (RhGap.zerosPrimePosition (n + 1))))

/-- VM reconstructs exactly the canonical edge, so it reconstructs exactly this lossless
transformed zero gap as well. -/
theorem transformedZeroGapOnVonMangoldtEdge_eq_canonical
    (rho sigma : ℂ) (n : ℕ) :
    transformedZeroGapOnVonMangoldtEdge rho sigma n =
      transformedZeroGapOnPrimeEdge rho sigma n := by
  unfold transformedZeroGapOnVonMangoldtEdge transformedZeroGapOnPrimeEdge
  rw [RhGap.ScientificRebuild20260828.vonMangoldt_prime_position_lock n,
    RhGap.ScientificRebuild20260828.vonMangoldt_prime_position_lock (n + 1)]

/-- Therefore the transformed gap reconstructed on the von-Mangoldt edge is nonzero for every
two distinct genuine zeros. -/
theorem transformedZeroGapOnVonMangoldtEdge_ne_zero_of_distinct_trueZeros
    (rho sigma : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hne : rho ≠ sigma) (n : ℕ) :
    transformedZeroGapOnVonMangoldtEdge (rho : ℂ) (sigma : ℂ) n ≠ (0, 0) := by
  rw [transformedZeroGapOnVonMangoldtEdge_eq_canonical]
  exact transformedZeroGapOnPrimeEdge_ne_zero_of_distinct_trueZeros rho sigma hne n

end RhGap.ScientificRebuild20260829

#print axioms RhGap.ScientificRebuild20260829.transformedZeroGapOnPrimeEdge_eq_zero_iff
#print axioms RhGap.ScientificRebuild20260829.transformedZeroGapOnPrimeEdge_ne_zero_of_distinct_trueZeros
#print axioms RhGap.ScientificRebuild20260829.transformedZeroGapOnVonMangoldtEdge_eq_canonical
#print axioms RhGap.ScientificRebuild20260829.transformedZeroGapOnVonMangoldtEdge_ne_zero_of_distinct_trueZeros
