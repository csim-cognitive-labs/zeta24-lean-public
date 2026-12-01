/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
# UNIVERSALISATION ET PONT VERS L'ÉNONCÉ DE MATHLIB

Autorité : `docs/RH_STRATEGIE_SEMANTIQUE.md` → `docs/RH_STRATEGIE_MATHEMATIQUE.md`.

Ce module ne contient que l'universalisation analytique déjà démontrée :
une preuve inconditionnelle de `ZeroNonTrivialIsCentral` se transporte vers
`RiemannHypothesis`. Aucune proposition équivalente à RH n'est admise comme prémisse.
-/
import RiemannHypothesisProof.ZeroSymmetries
import RiemannHypothesisProof.RealSegmentNonvanishing
import RiemannHypothesisProof.ZeroGrammar

namespace RiemannHypothesisProof

/-- La hauteur d'un vrai zéro non trivial est strictement positive ou strictement négative. -/
theorem ZeroNonTrivialGammaPositiveOrNegative {rho : ℂ} (h : ZeroNonTrivial rho) :
    0 < GammaForZero rho ∨ GammaForZero rho < 0 :=
  lt_or_gt_of_ne (Ne.symm h.im_ne_zero)

/-- La conjugaison ramène une hauteur négative à une hauteur positive en conservant Beta. -/
theorem ConjugateMovesNegativeGammaToPositive {rho : ℂ} (h : ZeroNonTrivial rho)
    (hneg : GammaForZero rho < 0) :
    ZeroNonTrivial (ConjugateForZero rho) ∧ 0 < GammaForZero (ConjugateForZero rho) ∧
      BetaForZero (ConjugateForZero rho) = BetaForZero rho := by
  refine ⟨ConjugateForZeroIsZeroNonTrivial h, ?_, ConjugateForZeroPreservesBeta rho⟩
  rw [ConjugateForZeroOpposesGamma]
  linarith

/-- La centralité est conservée par conjugaison. -/
theorem CentralityPreservedByConjugation (rho : ℂ) :
    BetaForZero (ConjugateForZero rho) = 1 / 2 ↔ BetaForZero rho = 1 / 2 := by
  rw [ConjugateForZeroPreservesBeta]

/-- Il suffit de traiter la hauteur positive. -/
theorem ZeroNonTrivialIsCentral_of_positiveGamma
    (h : ∀ rho : ℂ, ZeroNonTrivial rho → 0 < GammaForZero rho → BetaForZero rho = 1 / 2) :
    ZeroNonTrivialIsCentral := by
  intro rho hrho
  rcases ZeroNonTrivialGammaPositiveOrNegative hrho with hpos | hneg
  · exact h rho hrho hpos
  · obtain ⟨hc, hcpos, hcbeta⟩ := ConjugateMovesNegativeGammaToPositive hrho hneg
    rw [← hcbeta]
    exact h _ hc hcpos

/-- Pont vers l'énoncé Mathlib, sans prémisse ajoutée autre que la conclusion propre du maître. -/
theorem riemannHypothesis_of_ZeroNonTrivialIsCentral (h : ZeroNonTrivialIsCentral) :
    RiemannHypothesis := by
  intro s hs htriv _
  exact h s (ZeroNonTrivial_of_riemannZeta_eq_zero noRealZetaZeroInOpenUnitSegment hs htriv)

/-- Réciproque utile uniquement comme audit logique. -/
theorem ZeroNonTrivialIsCentral_of_riemannHypothesis (h : RiemannHypothesis) :
    ZeroNonTrivialIsCentral := by
  intro rho hrho
  exact h rho hrho.isZero hrho.notZeroTrivial hrho.ne_one

/-- Équivalence de l'énoncé final propre avec l'énoncé Mathlib. Elle n'est jamais utilisée comme prémisse. -/
theorem ZeroNonTrivialIsCentral_iff_riemannHypothesis :
    ZeroNonTrivialIsCentral ↔ RiemannHypothesis :=
  ⟨riemannHypothesis_of_ZeroNonTrivialIsCentral, ZeroNonTrivialIsCentral_of_riemannHypothesis⟩

end RiemannHypothesisProof
