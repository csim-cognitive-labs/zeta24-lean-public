/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RiemannHypothesisProof.ZeroSymmetries

/-!
# RHV2 zero identity (S01--S12)

The contact reading is carried out on the positive-height representative.  This is a restriction
of the genuine zeta-zero subtype, not a synthetic zero and not a centrality assumption.
-/

open Complex

noncomputable section

namespace RiemannHypothesisProof

/-- A genuine nontrivial zeta zero in the positive-height half of its conjugation orbit. -/
structure TrueNontrivialZero where
  val : ℂ
  isTrue : ZeroNonTrivial val
  gamma_pos : 0 < GammaForZero val

instance : Coe TrueNontrivialZero ℂ := ⟨TrueNontrivialZero.val⟩

def Gamma (rho : TrueNontrivialZero) : ℝ := GammaForZero (rho : ℂ)
def Beta (rho : TrueNontrivialZero) : ℝ := BetaForZero (rho : ℂ)

theorem trueZero_is_source_member (rho : TrueNontrivialZero) :
    RhGap.IsNontrivialZetaZero (rho : ℂ) := rho.isTrue

theorem trivial_nontrivial_disjoint (rho : TrueNontrivialZero) :
    ¬ ZeroTrivial (rho : ℂ) := rho.isTrue.notZeroTrivial

theorem trueZero_individual_identity (rho : TrueNontrivialZero) : rho = rho := rfl

theorem same_member_all_readings (rho : TrueNontrivialZero) :
    (Gamma rho, Beta rho, MultiplicityForZero (rho : ℂ)) =
      (GammaForZero (rho : ℂ), BetaForZero (rho : ℂ),
        MultiplicityForZero (rho : ℂ)) := rfl

theorem no_member_substitution {rho sigma : TrueNontrivialZero}
    (h : (rho : ℂ) = (sigma : ℂ)) : rho = sigma := by
  cases rho
  cases sigma
  simp_all

/-- Conjugation stays in the genuine nontrivial-zero source family. -/
noncomputable def conjugate_trueNontrivialZero (rho : TrueNontrivialZero) :
    {z : ℂ // ZeroNonTrivial z} :=
  ⟨ConjugateForZero (rho : ℂ), ConjugateForZeroIsZeroNonTrivial rho.isTrue⟩

/-- Functional reflection preserves positive height and genuine zerohood. -/
noncomputable def functionalMirror_trueNontrivialZero
    (rho : TrueNontrivialZero) : TrueNontrivialZero where
  val := FunctionalMirrorForZero (rho : ℂ)
  isTrue := FunctionalMirrorForZeroIsZeroNonTrivial rho.isTrue
  gamma_pos := by
    rw [FunctionalMirrorPreservesGamma]
    exact rho.gamma_pos

@[simp] theorem functionalMirror_trueNontrivialZero_gamma (rho : TrueNontrivialZero) :
    Gamma (functionalMirror_trueNontrivialZero rho) = Gamma rho := by
  exact FunctionalMirrorPreservesGamma (rho : ℂ)

@[simp] theorem functionalMirror_trueNontrivialZero_beta (rho : TrueNontrivialZero) :
    Beta (functionalMirror_trueNontrivialZero rho) = 1 - Beta rho := by
  exact FunctionalMirrorComplementsBeta (rho : ℂ)

theorem off_member_ne_mirror (rho : TrueNontrivialZero)
    (hoff : Beta rho ≠ 1 / 2) :
    rho ≠ functionalMirror_trueNontrivialZero rho := by
  intro h
  apply hoff
  apply (FunctionalMirrorEqualsZeroIffCentral (rho : ℂ)).mp
  exact congrArg TrueNontrivialZero.val h |>.symm

theorem off_quartet_four_distinct (rho : TrueNontrivialZero)
    (hoff : Beta rho ≠ 1 / 2) :
    (ZeroNonTrivial (rho : ℂ) ∧
      ZeroNonTrivial (FunctionalMirrorForZero (rho : ℂ)) ∧
      ZeroNonTrivial (ConjugateForZero (rho : ℂ)) ∧
      ZeroNonTrivial (ConjugateFunctionalMirrorForZero (rho : ℂ))) ∧
    ((rho : ℂ) ≠ FunctionalMirrorForZero (rho : ℂ) ∧
      (rho : ℂ) ≠ ConjugateForZero (rho : ℂ) ∧
      (rho : ℂ) ≠ ConjugateFunctionalMirrorForZero (rho : ℂ) ∧
      FunctionalMirrorForZero (rho : ℂ) ≠ ConjugateForZero (rho : ℂ) ∧
      FunctionalMirrorForZero (rho : ℂ) ≠
        ConjugateFunctionalMirrorForZero (rho : ℂ) ∧
      ConjugateForZero (rho : ℂ) ≠ ConjugateFunctionalMirrorForZero (rho : ℂ)) ∧
    (MultiplicityForZero (FunctionalMirrorForZero (rho : ℂ)) =
        MultiplicityForZero (rho : ℂ) ∧
      MultiplicityForZero (ConjugateForZero (rho : ℂ)) =
        MultiplicityForZero (rho : ℂ) ∧
      MultiplicityForZero (ConjugateFunctionalMirrorForZero (rho : ℂ)) =
        MultiplicityForZero (rho : ℂ)) :=
  NonCentralFunctionalQuartetHasFourDistinctZeros rho.isTrue hoff

theorem off_quartet_multiplicity_lock (rho : TrueNontrivialZero) :
    MultiplicityForZero (FunctionalMirrorForZero (rho : ℂ)) =
      MultiplicityForZero (rho : ℂ) :=
  FunctionalMirrorPreservesMultiplicity rho.isTrue

theorem off_upperPair_sameHeight_distinctBeta (rho : TrueNontrivialZero)
    (hoff : Beta rho ≠ 1 / 2) :
    Gamma (functionalMirror_trueNontrivialZero rho) = Gamma rho ∧
      Beta (functionalMirror_trueNontrivialZero rho) = 1 - Beta rho ∧
      Beta (functionalMirror_trueNontrivialZero rho) ≠ Beta rho := by
  refine ⟨functionalMirror_trueNontrivialZero_gamma rho,
    functionalMirror_trueNontrivialZero_beta rho, ?_⟩
  intro h
  apply hoff
  rw [functionalMirror_trueNontrivialZero_beta] at h
  linarith

end RiemannHypothesisProof
