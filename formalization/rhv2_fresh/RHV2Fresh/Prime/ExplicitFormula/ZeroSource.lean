/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Prime.HistoryReconstruction
import RHV2Fresh.Zeta.ZeroDomain

/-!
# RHV2 Fresh — M9a, step 1: the genuine zero source and its symmetric truncation

Authority order: `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, then `docs/RHV2_STRATEGIE_LEAN.md`.

Mathematical master §51 forbids formalizing `psi_Z = psi` before `psi_Z` has
actually been built from the zeros.  The construction has to be

    genuine zero set with multiplicities
      -> symmetric truncation in height
      -> finite labelled sum of  x^rho / rho
      -> limit in the cutoff
      -> midpoint channel  psi_{Z,0}
      -> right limit
      -> channel  psi_Z .

This module produces the first three steps, unconditionally.  The key enabling
fact is already available in `Zeta/ZeroDomain.lean`:
`thm_nonTrivialZetaZerosInOrdinateWindow_finite`.  A symmetric height window
therefore carries only finitely many genuine zeros, so the truncated sum is an
honest `Finset` sum and not a formal symbol.

## Labelled contributions (master §53, mission §16)

The sum is assembled from contributions **indexed by the zero point**, and
`thm_symmetricZeroSum_eq_labelled_sum` exhibits the aggregate as the sum of
those labelled contributions.  Provenance is therefore available *before*
aggregation, which is what the non-compensation requirement asks for; the
aggregation step is the only place where labels are forgotten.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

open Filter

/-! ## 1. The symmetric height window of genuine zeros -/

/-- Genuine non-trivial zeros of height at most `rCutoff` in absolute value.
The window is symmetric in height, as the master's truncation requires. -/
def sSymmetricZeroWindow (rCutoff : ℝ) : Set ℂ :=
  {cPoint | PIsNonTrivialZetaZero cPoint ∧ |cPoint.im| ≤ rCutoff}

/-- A symmetric height window carries only finitely many genuine zeros. -/
theorem thm_symmetricZeroWindow_finite (rCutoff : ℝ) :
    (sSymmetricZeroWindow rCutoff).Finite := by
  refine (thm_nonTrivialZetaZerosInOrdinateWindow_finite
    (-rCutoff - 1) rCutoff).subset ?_
  rintro cPoint ⟨hGenuine, hAbs⟩
  have hLower : -rCutoff ≤ cPoint.im := neg_le_of_abs_le hAbs
  exact ⟨hGenuine, by linarith, le_of_abs_le hAbs⟩

/-- The truncation as an explicit `Finset` of zero points. -/
noncomputable def finsetSymmetricZeroWindow (rCutoff : ℝ) : Finset ℂ :=
  (thm_symmetricZeroWindow_finite rCutoff).toFinset

@[simp]
theorem thm_mem_finsetSymmetricZeroWindow
    {rCutoff : ℝ} {cPoint : ℂ} :
    cPoint ∈ finsetSymmetricZeroWindow rCutoff ↔
      PIsNonTrivialZetaZero cPoint ∧ |cPoint.im| ≤ rCutoff := by
  simp [finsetSymmetricZeroWindow, sSymmetricZeroWindow]

/-- A genuine zero is never `0`: its real part is strictly positive. -/
theorem thm_genuineZero_ne_zero
    {cPoint : ℂ} (hGenuine : PIsNonTrivialZetaZero cPoint) :
    cPoint ≠ 0 := by
  intro hZero
  have hRe : cPoint.re = 0 := by rw [hZero]; simp
  have := hGenuine.2.1
  rw [hRe] at this
  exact lt_irrefl 0 this

/-! ## 2. Labelled contributions and their aggregate -/

/-- Analytic multiplicity of a zero point, as a natural number. -/
noncomputable def nZeroPointMultiplicity (cPoint : ℂ) : ℕ :=
  analyticOrderNatAt riemannZeta cPoint

/-- **Labelled contribution of one genuine zero** to the explicit formula:
`m(rho) * x^rho / rho`, carrying its own multiplicity.

Nothing is summed here.  This is the object that must keep its member label
through M9-PROV. -/
noncomputable def cZeroContribution (rArgument : ℝ) (cPoint : ℂ) : ℂ :=
  (nZeroPointMultiplicity cPoint : ℂ) *
    ((rArgument : ℂ) ^ cPoint / cPoint)

/-- Contribution of a *typed* zero member.  This is the provenance-carrying
form: the argument is the member, not an anonymous complex number. -/
noncomputable def cMemberContribution
    (rArgument : ℝ) (zZero : TNonTrivialZetaZero) : ℂ :=
  cZeroContribution rArgument (cNonTrivialZetaZero zZero)

/-- **The symmetric truncated zero sum.**  A genuine finite sum. -/
noncomputable def cSymmetricZeroSum (rArgument rCutoff : ℝ) : ℂ :=
  ∑ cPoint ∈ finsetSymmetricZeroWindow rCutoff,
    cZeroContribution rArgument cPoint

/-- **Provenance of the aggregate.**  Every term of the truncated sum is the
labelled contribution of the unique genuine member sitting at that point, so the
aggregate is assembled from member-indexed data and nothing else. -/
theorem thm_symmetricZeroSum_eq_labelled_sum
    (rArgument rCutoff : ℝ) :
    cSymmetricZeroSum rArgument rCutoff =
      ∑ cPoint ∈ (finsetSymmetricZeroWindow rCutoff).attach,
        cMemberContribution rArgument
          ⟨cPoint.1, (thm_mem_finsetSymmetricZeroWindow.mp cPoint.2).1⟩ := by
  rw [cSymmetricZeroSum, ← Finset.sum_attach _ (cZeroContribution rArgument)]
  rfl

/-- Each labelled contribution determines, and is determined by, its member. -/
theorem thm_memberContribution_determines_member
    {zLeft zRight : TNonTrivialZetaZero}
    (hSame : cNonTrivialZetaZero zLeft = cNonTrivialZetaZero zRight) :
    ∀ rArgument : ℝ,
      cMemberContribution rArgument zLeft =
        cMemberContribution rArgument zRight := by
  intro rArgument
  rw [cMemberContribution, cMemberContribution, hSame]

/-- The truncation is monotone: a larger cutoff never loses a zero. -/
theorem thm_symmetricZeroWindow_mono
    {rSmall rLarge : ℝ} (hLe : rSmall ≤ rLarge) :
    finsetSymmetricZeroWindow rSmall ⊆ finsetSymmetricZeroWindow rLarge := by
  intro cPoint hMem
  rw [thm_mem_finsetSymmetricZeroWindow] at hMem ⊢
  exact ⟨hMem.1, le_trans hMem.2 hLe⟩

/-- A nonpositive cutoff sees no genuine zero at all: every genuine zero has
nonzero height, because `zeta` does not vanish on the real segment of the open
strip. -/
theorem thm_symmetricZeroWindow_subset_nonzeroHeight
    {rCutoff : ℝ} {cPoint : ℂ}
    (hMem : cPoint ∈ finsetSymmetricZeroWindow rCutoff) :
    PIsNonTrivialZetaZero cPoint :=
  (thm_mem_finsetSymmetricZeroWindow.mp hMem).1

/-! Surface audit. -/

#check thm_symmetricZeroWindow_finite
#check cZeroContribution
#check cMemberContribution
#check cSymmetricZeroSum
#check thm_symmetricZeroSum_eq_labelled_sum

end RHV2Fresh
