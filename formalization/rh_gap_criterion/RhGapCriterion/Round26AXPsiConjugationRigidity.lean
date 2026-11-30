/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs
-/
import RhGapCriterion.Round26AWMultiLevelDisturbanceLadder
import RhGapCriterion.ZetaRealAxisNonvanishing

/-!
# Tour 10AX — the complex `psi` level: conjugation rigidity and its exact residual lock

Tour 10AW certifies that an off-critical reflected pair keeps a labelled disturbance alive at
the complex `psi` level, strictly before the information-losing map `Complex.re`.

This module attacks that level directly, in the order fixed by the tour:

* `Hψ1` — is the reflected pair support closed under conjugation?  **Answered negatively**,
  unconditionally: `psi_conj_not_carried_by_reflected_pair`.
* `Hψ2` / `Hψ3` — what is the exact conjugation law of the canonical zero-side `psi`?
  **Answered positively and unconditionally from the prime history**:
  `psiRecoveredFromZeros_conj_eq_self`.  This is a genuine prime-side rigidity holding at the
  complex level, not after real projection.
* `Hψ4` — does that rigidity constrain `LEFT + RIGHT`?  **Answered negatively**: the law is
  exactly absorbed by `REST` (`reflected_pair_psi_im_absorbed_by_rest`), and the absorption is
  shown to be purely algebraic by an explicit genericity test plus an explicit counter-model.

The exact surviving lock is isolated and named: `RestPsiImaginaryRigidity`.

Nothing here assumes RH, `Re ρ = 1/2`, `ReflectedChangeFamilyCompatibility`, or
`PrimeSideLabelledEntryUniqueness`.
-/

noncomputable section

open Complex

namespace RhGap

/-! ## AX-A — `Hψ3` : the canonical zero-side `psi` is real, unconditionally

`psiRecoveredFromZeros` is the complex object produced by the zero side.  The prime side
already identifies it with the Chebyshev function at every real argument `≥ 2`.  That
identification is a theorem of the prime history alone: it does not mention `ρ`, does not
assume `hoff`, and does not assume RH.

It therefore supplies a genuine unconditional constraint located **before** `Complex.re`. -/

/-- **`PSI_LEVEL_CONJUGATION_RIGIDITY`.**  The canonical zero-side `psi` is fixed by complex
conjugation at every argument `≥ 2`.  Unconditional, prime-derived, stated at the complex
level. -/
theorem psiRecoveredFromZeros_conj_eq_self {t : ℝ} (ht : 2 ≤ t) :
    (starRingEnd ℂ) (psiRecoveredFromZeros t) = psiRecoveredFromZeros t := by
  rw [psiRecoveredFromZeros_eq_psi ht]
  exact Complex.conj_ofReal _

/-- Equivalent imaginary-part form of the same unconditional rigidity. -/
theorem psiRecoveredFromZeros_im_eq_zero {t : ℝ} (ht : 2 ≤ t) :
    (psiRecoveredFromZeros t).im = 0 := by
  rw [psiRecoveredFromZeros_eq_psi ht]
  exact Complex.ofReal_im _

/-! ## AX-B — `Hψ1` : the reflected pair is never closed under conjugation

The reflected pair is `A = {ρ, 1 - conj ρ}`.  Its conjugate is `{conj ρ, 1 - ρ}`.  Off the
critical line these two supports are disjoint, so `REST` — defined as the sum over the
complement of `A` — always carries `conj ρ`.

Consequence: conjugation does **not** act inside the pair.  The symmetry that makes the total
real is realised by exchanging the pair with a part of `REST`, never inside `LEFT + RIGHT`. -/

/-- A nontrivial zero is never fixed by conjugation. -/
theorem nontrivialZero_ne_conj (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    (ρ : ℂ) ≠ (starRingEnd ℂ) (ρ : ℂ) := by
  intro h
  have him : (ρ : ℂ).im ≠ 0 := nontrivial_zeta_zero_im_ne_zero ρ.property
  apply him
  have := congrArg Complex.im h
  simp only [Complex.conj_im] at this
  linarith

/-- Off the critical line the reflected mate is never the conjugate either. -/
theorem reflectConjZero_ne_conj
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ)
      ≠ (starRingEnd ℂ) (ρ : ℂ) := by
  intro h
  apply hoff
  have hre := congrArg Complex.re h
  rw [reflectConjZero_re] at hre
  simp only [Complex.conj_re] at hre
  linarith

/-- **`Hψ1` COUNTER-THEOREM — `REFLECTED_PAIR_NOT_CONJUGATION_CLOSED`.**  No member of the
reflected pair support carries the conjugate of `ρ`.  Since `reflectedPairRestPrimitive` sums
exactly over the complement of that support, the conjugate of `ρ` is carried by `REST`.

The conjugation symmetry is therefore **lost** by the pair: it is not an internal symmetry of
`LEFT + RIGHT`. -/
theorem psi_conj_not_carried_by_reflected_pair
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2)
    (τ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (hτ : τ ∈ reflectedPairFinset ρ) :
    (τ : ℂ) ≠ (starRingEnd ℂ) (ρ : ℂ) := by
  rcases Finset.mem_insert.mp hτ with h | h
  · subst h
    exact nontrivialZero_ne_conj τ
  · rw [Finset.mem_singleton] at h
    subst h
    exact reflectConjZero_ne_conj hoff

/-! ## AX-C — `Hψ4` : the rigidity is exactly absorbed by `REST`

Combining AX-A with the already compiled exact decomposition
`psi = LEFT + RIGHT + REST` gives an exact identity — and that identity solves for `REST`.
It therefore places no restriction whatsoever on `LEFT + RIGHT`. -/

/-- **`PSI_REALITY_ABSORBED_BY_REST`.**  Under `hoff`, the unconditional `psi`-level
conjugation rigidity determines the imaginary part of the `REST` component exactly, as the
opposite of the pair's imaginary part. -/
theorem reflected_pair_psi_im_absorbed_by_rest
    {t : ℝ} (ht : 2 ≤ t)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    (primitivePsiPart (reflectedPairRestPrimitive ρ) t).im
      = - ((primitivePsiPart (reflectedPairLeftPrimitive ρ) t).im
          + (primitivePsiPart (reflectedPairRightPrimitive ρ) t).im) := by
  have him := psiRecoveredFromZeros_im_eq_zero ht
  rw [psiRecoveredFromZeros_eq_left_add_right_add_rest ht hoff] at him
  simp only [Complex.add_im] at him
  linarith

/-- **GENERICITY TEST.**  The absorption identity above uses no property of the zero, of the
primes, or of the grammar: it holds for three completely arbitrary complex-valued functions.

It is therefore purely algebraic and cannot, on its own, constrain `ρ`. -/
theorem psi_absorption_is_purely_algebraic
    (f g h : ℝ → ℂ) (t : ℝ) (hreal : (f t + g t + h t).im = 0) :
    (h t).im = - ((f t).im + (g t).im) := by
  simp only [Complex.add_im] at hreal
  linarith

/-- **COUNTER-MODEL.**  Reality of the total is strictly weaker than reality of the pair:
there are values satisfying the whole `psi`-level rigidity while the pair stays non-real.
Hence `Hψ4` cannot be closed by the conjugation law alone. -/
theorem psi_reality_does_not_constrain_pair :
    ∃ L R REST : ℂ, (L + R + REST).im = 0 ∧ (L + R).im ≠ 0 := by
  refine ⟨Complex.I, 0, -Complex.I, ?_, ?_⟩ <;> simp

/-! ## AX-D — the exact residual lock

The reduction above is lossless, so the surviving obstruction can be named exactly.  It is a
statement about `REST` only, and it is **not** a theorem of this development. -/

/-- The exact residual lock of the `psi` route: the `REST` component would have to be real at
the `psi` level, for every zero and every integer scale.

This is stated as a diagnostic target only.  It is never assumed below. -/
def RestPsiImaginaryRigidity : Prop :=
  ∀ (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (t : ℝ), 2 ≤ t →
    (primitivePsiPart (reflectedPairRestPrimitive ρ) t).im = 0

/-- **EXACT LOCK CHARACTERISATION.**  The residual lock is precisely what converts the
unconditional `psi`-level rigidity into a constraint on the reflected pair.  Together with
`psi_reality_does_not_constrain_pair`, this shows the lock is not merely sufficient but is the
whole of the missing information on this route. -/
theorem restPsiImaginaryRigidity_forces_real_pair
    (hrest : RestPsiImaginaryRigidity)
    {t : ℝ} (ht : 2 ≤ t)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    (primitivePsiPart (reflectedPairLeftPrimitive ρ) t).im
      + (primitivePsiPart (reflectedPairRightPrimitive ρ) t).im = 0 := by
  have habs := reflected_pair_psi_im_absorbed_by_rest ht hoff
  rw [hrest ρ t ht] at habs
  linarith

/-- **10AX ψ-ROUTE SUMMARY, COMPILED.**  For every off-critical zero and every integer scale
`≥ 2`: the labelled disturbance survives at the complex `psi` level, the canonical zero-side
`psi` is unconditionally conjugation-rigid, the conjugation symmetry is not internal to the
pair, and the rigidity is exactly absorbed by `REST`. -/
theorem psi_route_state
    {t : ℝ} (ht : 2 ≤ t)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    (starRingEnd ℂ) (psiRecoveredFromZeros t) = psiRecoveredFromZeros t ∧
    (∀ τ : {ρ : ℂ // IsNontrivialZetaZero ρ}, τ ∈ reflectedPairFinset ρ →
      (τ : ℂ) ≠ (starRingEnd ℂ) (ρ : ℂ)) ∧
    (primitivePsiPart (reflectedPairRestPrimitive ρ) t).im
      = - ((primitivePsiPart (reflectedPairLeftPrimitive ρ) t).im
          + (primitivePsiPart (reflectedPairRightPrimitive ρ) t).im) ∧
    Nonempty (ComplexPsiDisturbance ρ) :=
  ⟨psiRecoveredFromZeros_conj_eq_self ht,
    fun τ hτ => psi_conj_not_carried_by_reflected_pair hoff τ hτ,
    reflected_pair_psi_im_absorbed_by_rest ht hoff,
    complexPsiDisturbance_exists hoff⟩

end RhGap

/-!
## Axiom audit targets
-/

#print axioms RhGap.psiRecoveredFromZeros_conj_eq_self
#print axioms RhGap.psiRecoveredFromZeros_im_eq_zero
#print axioms RhGap.nontrivialZero_ne_conj
#print axioms RhGap.reflectConjZero_ne_conj
#print axioms RhGap.psi_conj_not_carried_by_reflected_pair
#print axioms RhGap.reflected_pair_psi_im_absorbed_by_rest
#print axioms RhGap.psi_absorption_is_purely_algebraic
#print axioms RhGap.psi_reality_does_not_constrain_pair
#print axioms RhGap.restPsiImaginaryRigidity_forces_real_pair
#print axioms RhGap.psi_route_state
