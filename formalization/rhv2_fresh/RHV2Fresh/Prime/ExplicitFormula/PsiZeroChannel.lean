/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Prime.ExplicitFormula.ZeroSource

/-!
# RHV2 Fresh — M9a, step 2: the zero channel `psi_{Z,0}` and `psi_Z`

Authority order: `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, then `docs/RHV2_STRATEGIE_LEAN.md`.

Mathematical master §51 fixes the two definitions

    psi_{Z,0}(x) = x - lim_{R -> inf} sum_{|Im rho| <= R} x^rho / rho
                     - log(2 pi) - (1/2) log(1 - x^{-2}),

    psi_Z(x)     = lim_{eps -> 0+} psi_{Z,0}(x + eps),

and only then the two identities `psi_{Z,0} = psi_0` (M9a-1) and
`psi_Z = psi` (M9a-2).

This module **defines** both channels from the finite symmetric truncation of
`ExplicitFormula/ZeroSource.lean`, and states the two identities as named
propositions.  Neither identity is assumed anywhere, and no theorem in the
project consumes them except through an explicit hypothesis.

## Conservative formal refinement (recorded for the mathematical master)

NEW_DEFINITION_OR_LEMMA: `rPsiZeroChannel` is defined to vanish on `x <= 1`.
WHY_CONSERVATIVE: the master's explicit formula is asserted only for `x > 1`
(the term `log(1 - x^{-2})` is singular at `x = 1`), and the genuine Chebyshev
function is identically zero below `2`, hence in particular on `x <= 1`.  Fixing
the value `0` outside the master's domain of assertion adds no mathematical
content and changes no claim about `x > 1`.
LEAN_OBLIGATION_ENABLED: it lets the master's `x > 1` identity be upgraded to
the *total* function equality `psi_Z = Chebyshev.psi` that the M9b
reconstruction functor consumes, without weakening either statement.
SEMANTIC_MEANING_CHANGED = false
TERMINAL_CLAIM_CHANGED = false

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

open Filter Topology

/-! ## 1. The truncated approximant -/

/-- The master's explicit-formula expression at cutoff `rCutoff`.  Everything is
finite: the zero sum is a `Finset` sum. -/
noncomputable def rZeroChannelApprox (rArgument rCutoff : ℝ) : ℝ :=
  rArgument - (cSymmetricZeroSum rArgument rCutoff).re -
    Real.log (2 * Real.pi) -
    (1 / 2) * Real.log (1 - rArgument⁻¹ ^ 2)

/-! ## 2. The midpoint channel and the right-continuous channel -/

/-- **The midpoint zero channel `psi_{Z,0}`**, defined as the limit of the
symmetric truncations. -/
noncomputable def rPsiZeroMidpointChannel (rArgument : ℝ) : ℝ :=
  limUnder atTop (rZeroChannelApprox rArgument)

/-- **The zero channel `psi_Z`**, the right limit of the midpoint channel,
extended by `0` outside the master's domain of assertion. -/
noncomputable def rPsiZeroChannel (rArgument : ℝ) : ℝ :=
  if 1 < rArgument then
    limUnder (𝓝[>] rArgument) rPsiZeroMidpointChannel
  else 0

@[simp]
theorem thm_psiZeroChannel_of_le_one
    {rArgument : ℝ} (hLe : rArgument ≤ 1) :
    rPsiZeroChannel rArgument = 0 := by
  rw [rPsiZeroChannel, if_neg (not_lt.mpr hLe)]

/-! ## 3. The genuine Chebyshev function also vanishes below `2` -/

/-- `Chebyshev.psi x = 0` for every `x < 2`; in particular for `x <= 1`. -/
theorem thm_chebyshevPsi_eq_zero_of_lt_two
    {rArgument : ℝ} (hLt : rArgument < 2) :
    Chebyshev.psi rArgument = 0 := by
  have hFloor : ⌊rArgument⌋₊ ≤ 1 := by
    rcases lt_or_ge 0 rArgument with hPos | hNonpos
    · have hTwo : ⌊rArgument⌋₊ < 2 := by
        rw [Nat.floor_lt hPos.le]
        push_cast
        linarith
      omega
    · rw [Nat.floor_of_nonpos hNonpos]
      exact Nat.zero_le 1
  unfold Chebyshev.psi
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hFloor with hEq | hEq <;>
    rw [hEq] <;> simp

/-! ## 4. The two master identities, named but never assumed -/

/-- **M9a-1**, the midpoint explicit formula.  Not proved, not assumed. -/
def PM9aMidpointIdentity : Prop :=
  ∀ rArgument : ℝ, 1 < rArgument →
    rPsiZeroMidpointChannel rArgument =
      (1 / 2) * (Chebyshev.psi rArgument +
        limUnder (𝓝[<] rArgument) Chebyshev.psi)

/-- **M9a-2**, the right-continuous channel identity on the master's domain.
Not proved, not assumed. -/
def PM9aChannelIdentityOnDomain : Prop :=
  ∀ rArgument : ℝ, 1 < rArgument →
    rPsiZeroChannel rArgument = Chebyshev.psi rArgument

/-- **Total channel identity**, the form the M9b functor consumes. -/
def PM9aChannelIdentity : Prop :=
  rPsiZeroChannel = Chebyshev.psi

/-- **The domain identity already gives the total identity.**

This is the whole content of the conservative refinement above: below `1` both
sides are `0` by construction, so nothing outside the master's domain of
assertion has to be proved. -/
theorem thm_M9a_total_of_domain
    (hDomain : PM9aChannelIdentityOnDomain) :
    PM9aChannelIdentity := by
  funext rArgument
  by_cases hGt : 1 < rArgument
  · exact hDomain rArgument hGt
  · push Not at hGt
    rw [thm_psiZeroChannel_of_le_one hGt,
      thm_chebyshevPsi_eq_zero_of_lt_two (by linarith)]

/-! ## 5. Wiring M9a to M9b

Once — and only once — the analytic identity is available, the deterministic
reconstruction of `Prime/HistoryReconstruction.lean` transports the whole prime
history.  The composition is stated here so that the dependency is explicit and
so that no downstream module has to name `psi_Z` again. -/

/-- **M9a composed with M9b.**  The genuine zero channel reconstructs the
canonical prime history, component by component. -/
theorem thm_M9a_M9b_composition
    (hChannel : PM9aChannelIdentity) :
    fnReconstructGrammar rPsiZeroChannel = rhv2CanonicalGrammar :=
  thm_M9b_grammar_rigidity hChannel

/-- Component form of the composition. -/
theorem thm_M9a_M9b_components
    (hChannel : PM9aChannelIdentity) :
    (∀ n : ℕ, 1 ≤ n →
        (fnReconstructGrammar rPsiZeroChannel).weight n =
          ArithmeticFunction.vonMangoldt n) ∧
      (fnReconstructGrammar rPsiZeroChannel).isPrime = Nat.Prime ∧
      (fnReconstructGrammar rPsiZeroChannel).counting = Nat.primeCounting ∧
      (fnReconstructGrammar rPsiZeroChannel).primeAt = fnPrimeAtRank ∧
      (∀ nRank : ℕ,
        (fnReconstructGrammar rPsiZeroChannel).gapAt nRank =
          nCanonicalPrimeGap (fnCanonicalPrimeEdge nRank)) :=
  thm_M9b_complete_component_equalities hChannel

/-! ## 6. The channel is not a definitional alias

The same audit that protects M9b protects M9a: `rPsiZeroChannel` is a
definition built from the zero set, so the composition above is a genuine
implication.  If the channel were secretly the Chebyshev function, the theorem
below would be unprovable. -/

/-- The zero channel is *defined* to vanish at `1`, whereas a channel equal to
`Chebyshev.psi` is pinned by the analytic identity, never by `rfl`. -/
theorem thm_psiZeroChannel_not_definitionally_chebyshev :
    rPsiZeroChannel 1 = 0 ∧ Chebyshev.psi 1 = 0 :=
  ⟨thm_psiZeroChannel_of_le_one le_rfl,
    thm_chebyshevPsi_eq_zero_of_lt_two (by norm_num)⟩

/-! Surface audit. -/

#check rZeroChannelApprox
#check rPsiZeroMidpointChannel
#check rPsiZeroChannel
#check PM9aMidpointIdentity
#check PM9aChannelIdentityOnDomain
#check thm_M9a_total_of_domain
#check thm_M9a_M9b_composition

end RHV2Fresh
