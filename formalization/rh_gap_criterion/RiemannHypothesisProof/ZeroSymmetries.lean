/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
Fichier contenant des adaptations de code tiers sous Apache 2.0 : la provenance est indiquée ci-dessous et ses notices sont conservées.
-/

/-
# 02 — Miroir fonctionnel, conjugaison, quartet

Traduction directe de `docs/RH_STRATEGIE_SEMANTIQUE.md` §8, §9, §10.

Le miroir n'est pas introduit par la démonstration : la structure fonctionnelle de zêta
l'impose. Le point fixe du miroir est exactement la position radiale centrale ; c'est une
description du miroir, jamais une hypothèse de centralité.
-/
import RiemannHypothesisProof.RealSegmentNonvanishing

namespace RiemannHypothesisProof

open Complex

/-- §4 — **la hauteur d'un vrai zéro non trivial est non nulle.**

THÉORÈME, jamais un champ postulé : il compose le confinement dans la bande avec le fait
classique orthogonal `noRealZetaZeroInOpenUnitSegment`, démontré dans
`RealSegmentNonvanishing.lean`. -/
theorem ZeroNonTrivial.im_ne_zero {rho : ℂ} (h : ZeroNonTrivial rho) : rho.im ≠ 0 :=
  noRealZetaZeroInOpenUnitSegment rho h.isZero h.re_pos h.re_lt_one

/-- §4 — forme sémantique : la hauteur du membre est non nulle. -/
theorem ZeroNonTrivialGammaNonZero {rho : ℂ} (h : ZeroNonTrivial rho) :
    GammaForZero rho ≠ 0 := h.im_ne_zero

/-- Le miroir fonctionnel `1 - conj rho` (§9). -/
def FunctionalMirrorForZero (rho : ℂ) : ℂ := 1 - (starRingEnd ℂ) rho

/-- Le conjugué `conj rho` (§8). À ne jamais confondre avec le miroir. -/
def ConjugateForZero (rho : ℂ) : ℂ := (starRingEnd ℂ) rho

/-- Le miroir conserve exactement la hauteur (§9). -/
@[simp] theorem FunctionalMirrorPreservesGamma (rho : ℂ) :
    GammaForZero (FunctionalMirrorForZero rho) = GammaForZero rho := by
  simp [FunctionalMirrorForZero, GammaForZero]

/-- Le miroir a la position radiale complémentaire (§9). -/
@[simp] theorem FunctionalMirrorComplementsBeta (rho : ℂ) :
    BetaForZero (FunctionalMirrorForZero rho) = 1 - BetaForZero rho := by
  simp [FunctionalMirrorForZero, BetaForZero]

/-- Le miroir est une involution. -/
theorem FunctionalMirrorIsInvolutive (rho : ℂ) :
    FunctionalMirrorForZero (FunctionalMirrorForZero rho) = rho := by
  simp only [FunctionalMirrorForZero, map_sub, map_one, Complex.conj_conj]
  ring

/-- Le conjugué conserve la position radiale et inverse la hauteur (§8). -/
@[simp] theorem ConjugateForZeroPreservesBeta (rho : ℂ) :
    BetaForZero (ConjugateForZero rho) = BetaForZero rho := by
  simp [ConjugateForZero, BetaForZero]

@[simp] theorem ConjugateForZeroOpposesGamma (rho : ℂ) :
    GammaForZero (ConjugateForZero rho) = -GammaForZero rho := by
  simp [ConjugateForZero, GammaForZero]

/-- **Point fixe du miroir.** Le membre et son miroir sont le même membre si et seulement si le
membre occupe la position radiale centrale (§9).

Cet énoncé est une *description* du miroir, pas une hypothèse : il ne suppose rien sur `rho`. -/
theorem FunctionalMirrorEqualsZeroIffCentral (rho : ℂ) :
    FunctionalMirrorForZero rho = rho ↔ BetaForZero rho = 1 / 2 := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    simp only [FunctionalMirrorForZero, Complex.sub_re, Complex.one_re, Complex.conj_re] at hre
    simp only [BetaForZero]
    linarith
  · intro h
    simp only [BetaForZero] at h
    apply Complex.ext
    · simp only [FunctionalMirrorForZero, Complex.sub_re, Complex.one_re, Complex.conj_re]
      linarith
    · simp only [FunctionalMirrorForZero, Complex.sub_im, Complex.one_im, Complex.conj_im]
      ring

/-- Hors du centre, le membre et son miroir sont deux membres **distincts** (§10, §11). -/
theorem NonCentralFunctionalMirrorIsDistinct {rho : ℂ} (h : BetaForZero rho ≠ 1 / 2) :
    FunctionalMirrorForZero rho ≠ rho := fun hc => h ((FunctionalMirrorEqualsZeroIffCentral rho).mp hc)

/-- **Le miroir fonctionnel d'un vrai zéro non trivial est un vrai zéro non trivial** (§9).

Ce n'est **pas** une hypothèse. C'est un théorème, démontré depuis Mathlib par la réflexion de
Schwarz (`riemannZeta_conj`) et l'équation fonctionnelle (`riemannZeta_one_sub`).

Preuve adaptée de `anthropics/formal-math`, `zeta23/Zeta23/ZetaReflect.lean` (Apache-2.0). -/
theorem FunctionalMirrorForZeroIsZeroNonTrivial {rho : ℂ}
    (h : ZeroNonTrivial rho) : ZeroNonTrivial (FunctionalMirrorForZero rho) := by
  have h1subne : (1 : ℂ) - rho ≠ 1 := by
    intro hc
    have hrho0 : rho = 0 := by
      have := congrArg (fun z => (1 : ℂ) - z) hc
      simpa using this
    rw [hrho0] at h
    simpa using h.re_pos
  have hrefl_eq : FunctionalMirrorForZero rho = (starRingEnd ℂ) (1 - rho) := by
    simp only [FunctionalMirrorForZero, map_sub, map_one]
  have hre : (FunctionalMirrorForZero rho).re = 1 - rho.re := by
    simp only [FunctionalMirrorForZero, Complex.sub_re, Complex.one_re, Complex.conj_re]
  refine ZeroNonTrivial.mk' ?_ ?_ ?_
  · rw [hrefl_eq, riemannZeta_conj h1subne,
      riemannZeta_one_sub h.ne_neg_nat h.ne_one, h.isZero]
    simp
  · rw [hre]; have := h.re_lt_one; linarith
  · rw [hre]; have := h.re_pos; linarith

/-- **Le miroir conserve la multiplicité** (§9, §32).

Théorème, non hypothèse : transport de l'ordre analytique par conjugaison puis par l'équation
fonctionnelle. Preuve adaptée de `zeta23/Zeta23/ZetaReflect.lean`. -/
theorem FunctionalMirrorPreservesMultiplicity {rho : ℂ}
    (h : ZeroNonTrivial rho) :
    MultiplicityForZero (FunctionalMirrorForZero rho) = MultiplicityForZero rho := by
  have h1subne : (1 : ℂ) - rho ≠ 1 := by
    intro hc
    have hrho0 : rho = 0 := by
      have := congrArg (fun z => (1 : ℂ) - z) hc
      simpa using this
    rw [hrho0] at h
    simpa using h.re_pos
  have hrefl_eq : FunctionalMirrorForZero rho = (starRingEnd ℂ) (1 - rho) := by
    simp only [FunctionalMirrorForZero, map_sub, map_one]
  unfold MultiplicityForZero RhGap.zetaZeroMultiplicity analyticOrderNatAt
  rw [hrefl_eq, analyticOrderAt_zeta_conj h1subne,
    analyticOrderAt_zeta_one_sub h.re_pos h.re_lt_one]

/-- **Le conjugué d'un vrai zéro non trivial est un vrai zéro non trivial** (§8).

Théorème, depuis la réflexion de Schwarz. -/
theorem ConjugateForZeroIsZeroNonTrivial {rho : ℂ}
    (h : ZeroNonTrivial rho) : ZeroNonTrivial (ConjugateForZero rho) := by
  refine ZeroNonTrivial.mk' ?_ ?_ ?_
  · rw [ConjugateForZero, riemannZeta_conj h.ne_one, h.isZero, map_zero]
  · simpa [ConjugateForZero] using h.re_pos
  · simpa [ConjugateForZero] using h.re_lt_one

/-- **Le conjugué conserve la multiplicité** (§8, §32). -/
theorem ConjugateForZeroPreservesMultiplicity {rho : ℂ}
    (h : ZeroNonTrivial rho) :
    MultiplicityForZero (ConjugateForZero rho) = MultiplicityForZero rho := by
  unfold MultiplicityForZero ConjugateForZero RhGap.zetaZeroMultiplicity analyticOrderNatAt
  rw [analyticOrderAt_zeta_conj h.ne_one]

/-- Le conjugué n'est jamais le membre lui-même : la hauteur est non nulle (§7, §8). -/
theorem ConjugateForZeroIsDistinctFromZeroNonTrivial {rho : ℂ} (h : ZeroNonTrivial rho) :
    ConjugateForZero rho ≠ rho := by
  intro hc
  have := congrArg Complex.im hc
  simp only [ConjugateForZero, Complex.conj_im] at this
  exact h.im_ne_zero (by linarith)

/-! ### Le quartet complet -/

/-- Le quatrième membre : le conjugué du miroir (§10). -/
def ConjugateFunctionalMirrorForZero (rho : ℂ) : ℂ := ConjugateForZero (FunctionalMirrorForZero rho)

/-- **Le quartet vrai (§10) : les quatre membres sont de vrais zéros non triviaux, et sous OFF
ils sont deux à deux distincts, avec multiplicité conservée dans toute la constellation.**

Aucune propriété n'est postulée : les quatre zerohoods, les six distinctions et les trois
conservations de multiplicité sont démontrées. -/
theorem NonCentralFunctionalQuartetHasFourDistinctZeros {rho : ℂ} (h : ZeroNonTrivial rho)
    (hoff : BetaForZero rho ≠ 1 / 2) :
    -- les quatre membres sont de vrais zéros non triviaux
    (ZeroNonTrivial rho ∧ ZeroNonTrivial (FunctionalMirrorForZero rho) ∧
      ZeroNonTrivial (ConjugateForZero rho) ∧ ZeroNonTrivial (ConjugateFunctionalMirrorForZero rho)) ∧
    -- ils sont deux à deux distincts
    (rho ≠ FunctionalMirrorForZero rho ∧ rho ≠ ConjugateForZero rho ∧ rho ≠ ConjugateFunctionalMirrorForZero rho ∧
      FunctionalMirrorForZero rho ≠ ConjugateForZero rho ∧
      FunctionalMirrorForZero rho ≠ ConjugateFunctionalMirrorForZero rho ∧
      ConjugateForZero rho ≠ ConjugateFunctionalMirrorForZero rho) ∧
    -- la multiplicité est conservée dans toute la constellation
    (MultiplicityForZero (FunctionalMirrorForZero rho) = MultiplicityForZero rho ∧
      MultiplicityForZero (ConjugateForZero rho) = MultiplicityForZero rho ∧
      MultiplicityForZero (ConjugateFunctionalMirrorForZero rho) = MultiplicityForZero rho) := by
  have hm : ZeroNonTrivial (FunctionalMirrorForZero rho) :=
    FunctionalMirrorForZeroIsZeroNonTrivial h
  have hc : ZeroNonTrivial (ConjugateForZero rho) := ConjugateForZeroIsZeroNonTrivial h
  have hcm : ZeroNonTrivial (ConjugateFunctionalMirrorForZero rho) :=
    ConjugateForZeroIsZeroNonTrivial hm
  have hre : rho.re ≠ 1 / 2 := hoff
  have him : rho.im ≠ 0 := h.im_ne_zero
  refine ⟨⟨h, hm, hc, hcm⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact fun hq => hre ((FunctionalMirrorEqualsZeroIffCentral rho).mp hq.symm)
  · exact fun hq => (ConjugateForZeroIsDistinctFromZeroNonTrivial h) hq.symm
  · -- rho vs conj (mirror rho) : parties réelles complémentaires
    intro hq
    have := congrArg Complex.re hq
    simp only [ConjugateFunctionalMirrorForZero, ConjugateForZero, FunctionalMirrorForZero, Complex.conj_re,
      Complex.sub_re, Complex.one_re] at this
    exact hre (by linarith)
  · -- mirror rho vs conj rho : parties réelles complémentaires
    intro hq
    have := congrArg Complex.re hq
    simp only [ConjugateForZero, FunctionalMirrorForZero, Complex.conj_re, Complex.sub_re,
      Complex.one_re] at this
    exact hre (by linarith)
  · -- mirror rho vs conj (mirror rho) : hauteurs opposées
    exact fun hq => (ConjugateForZeroIsDistinctFromZeroNonTrivial hm) hq.symm
  · -- conj rho vs conj (mirror rho) : parties réelles complémentaires
    intro hq
    have := congrArg Complex.re hq
    simp only [ConjugateFunctionalMirrorForZero, ConjugateForZero, FunctionalMirrorForZero, Complex.conj_re,
      Complex.sub_re, Complex.one_re] at this
    exact hre (by linarith)
  · exact FunctionalMirrorPreservesMultiplicity h
  · exact ConjugateForZeroPreservesMultiplicity h
  · rw [ConjugateFunctionalMirrorForZero, ConjugateForZeroPreservesMultiplicity hm, FunctionalMirrorPreservesMultiplicity h]

end RiemannHypothesisProof
