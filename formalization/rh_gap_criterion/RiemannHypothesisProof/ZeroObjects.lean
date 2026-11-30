/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
# 01 — Vraies familles de zéros de zêta

Traduction directe de `docs/RH_STRATEGIE_SEMANTIQUE.md` §3, §4, §7.

`re rho = 1/2` n'appartient PAS à la définition : la démonstration ne suppose jamais le
résultat qu'elle cherche. §7 exige en revanche « une position radiale strictement intérieure à
la bande critique », qui est donc dans la définition.
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Analytic.Order
import RhGapCriterion.ZetaZeroMultiplicity
import RhGapCriterion.ZetaZeroHeightTruncation

namespace RiemannHypothesisProof

/-- §3 — les zéros triviaux.

**Alias transparent de l'objet canonique du corpus** `RhGap.IsTrivialZetaZero` : même
définition, une seule ontologie. -/
def ZeroTrivial (rho : ℂ) : Prop := RhGap.IsTrivialZetaZero rho

theorem ZeroTrivial_eq_canonical : ZeroTrivial = RhGap.IsTrivialZetaZero := rfl

/-- §4 — un **vrai zéro non trivial** de zêta.

**Alias transparent de l'objet canonique du corpus** `RhGap.IsNontrivialZetaZero`. Ce n'est PAS
une seconde définition mathématique : la confinement dans la bande et la hauteur non nulle sont
des THÉORÈMES sur cet objet, pas des champs postulés. La centralité n'y figure pas. -/
def ZeroNonTrivial (rho : ℂ) : Prop := RhGap.IsNontrivialZetaZero rho

theorem ZeroNonTrivial_eq_canonical : ZeroNonTrivial = RhGap.IsNontrivialZetaZero := rfl

/-- Position radiale du même membre. -/
def BetaForZero (rho : ℂ) : ℝ := rho.re

/-- Hauteur du même membre. -/
def GammaForZero (rho : ℂ) : ℝ := rho.im

/-- Multiplicité analytique du même membre (§7, §9, §32).

C'est l'ordre d'annulation de zêta au point, jamais un paramètre libre. -/
noncomputable def MultiplicityForZero (rho : ℂ) : ℕ := RhGap.zetaZeroMultiplicity rho

theorem MultiplicityForZero_eq_canonical : MultiplicityForZero = RhGap.zetaZeroMultiplicity := rfl

@[simp] theorem zeroBeta_def (rho : ℂ) : BetaForZero rho = rho.re := rfl

@[simp] theorem zeroGamma_def (rho : ℂ) : GammaForZero rho = rho.im := rfl

/-! ### Projections du vrai zéro non trivial — THÉORÈMES sur l'objet canonique.

La hauteur non nulle `ZeroNonTrivial.im_ne_zero` n'est PAS ici : elle est démontrée dans
`ZeroSymmetries.lean`, une fois `noRealZetaZeroInOpenUnitSegment` disponible. Elle est donc un
théorème, jamais un champ postulé. -/

theorem ZeroNonTrivial.isZero {rho : ℂ} (h : ZeroNonTrivial rho) : riemannZeta rho = 0 := h.1

theorem ZeroNonTrivial.notZeroTrivial {rho : ℂ} (h : ZeroNonTrivial rho) : ¬ ZeroTrivial rho :=
  h.2.1

theorem ZeroNonTrivial.ne_one {rho : ℂ} (h : ZeroNonTrivial rho) : rho ≠ 1 := h.2.2

theorem ZeroNonTrivial.re_pos {rho : ℂ} (h : ZeroNonTrivial rho) : 0 < rho.re :=
  (RhGap.isNontrivialZetaZero_re_mem_Ioo h).1

theorem ZeroNonTrivial.re_lt_one {rho : ℂ} (h : ZeroNonTrivial rho) : rho.re < 1 :=
  (RhGap.isNontrivialZetaZero_re_mem_Ioo h).2

/-- Un point de partie réelle strictement positive n'est jamais un zéro trivial. -/
theorem not_ZeroTrivial_of_re_pos {rho : ℂ} (h : 0 < rho.re) : ¬ ZeroTrivial rho := by
  rintro ⟨n, rfl⟩
  have hval : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by
    simp [Complex.mul_re]
  rw [hval] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- Un point de partie réelle `< 1` n'est jamais le pôle. -/
theorem ne_one_of_re_lt_one {rho : ℂ} (h : rho.re < 1) : rho ≠ 1 := by
  intro hc; rw [hc] at h; simp at h

/-- **Constructeur canonique.** Annulation de zêta plus confinement strict dans la bande
suffisent : le reste est démontré, jamais postulé. -/
theorem ZeroNonTrivial.mk' {rho : ℂ} (hz : riemannZeta rho = 0)
    (h0 : 0 < rho.re) (h1 : rho.re < 1) : ZeroNonTrivial rho :=
  ⟨hz, not_ZeroTrivial_of_re_pos h0, ne_one_of_re_lt_one h1⟩

/-- Un vrai zéro non trivial n'est en aucun entier négatif (équation fonctionnelle). -/
theorem ZeroNonTrivial.ne_neg_nat {rho : ℂ}
    (h : ZeroNonTrivial rho) : ∀ n : ℕ, rho ≠ -n := by
  intro n hc
  have := h.re_pos
  rw [hc] at this
  simp only [Complex.neg_re, Complex.natCast_re] at this
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-! ### §2 — objets et théorèmes canoniques du maître mathématique -/

/-- §2.1 — un **vrai zéro de zêta**. -/
def ZeroZeta (rho : ℂ) : Prop := riemannZeta rho = 0

theorem ZeroZetaHasZeroValue {rho : ℂ} (h : ZeroZeta rho) : riemannZeta rho = 0 := h

/-! #### Régime trivial (§2.2) -/

theorem ZeroTrivialIsZeroZeta {rho : ℂ} (h : ZeroTrivial rho) : ZeroZeta rho := by
  obtain ⟨n, rfl⟩ := h
  exact riemannZeta_neg_two_mul_nat_add_one n

theorem ZeroTrivialHasRealNegativeCoordinate {rho : ℂ} (h : ZeroTrivial rho) :
    BetaForZero rho < 0 ∧ GammaForZero rho = 0 := by
  obtain ⟨n, rfl⟩ := h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hre : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by
    simp [Complex.mul_re]
  have him : ((-2 : ℂ) * ((n : ℂ) + 1)).im = 0 := by
    simp [Complex.mul_im]
  refine ⟨?_, him⟩
  simp only [BetaForZero, hre]
  linarith

theorem ZeroTrivialHasZeroGamma {rho : ℂ} (h : ZeroTrivial rho) : GammaForZero rho = 0 :=
  (ZeroTrivialHasRealNegativeCoordinate h).2

theorem ZeroTrivialIsFixedByConjugation {rho : ℂ} (h : ZeroTrivial rho) :
    (starRingEnd ℂ) rho = rho := by
  obtain ⟨n, rfl⟩ := h
  apply Complex.ext <;> simp [Complex.mul_im, Complex.mul_re]

/-! #### Régime non trivial (§2.3) -/

theorem ZeroNonTrivialIsZeroZeta {rho : ℂ} (h : ZeroNonTrivial rho) : ZeroZeta rho := h.isZero

theorem ZeroNonTrivialMultiplicityPositive' {rho : ℂ} (h : ZeroNonTrivial rho) :
    0 < MultiplicityForZero rho := RhGap.zetaZeroMultiplicity_pos h.isZero

theorem ZeroNonTrivialBetaPositive {rho : ℂ} (h : ZeroNonTrivial rho) : 0 < BetaForZero rho :=
  h.re_pos

theorem ZeroNonTrivialBetaLessThanOne {rho : ℂ} (h : ZeroNonTrivial rho) :
    BetaForZero rho < 1 := h.re_lt_one

theorem ZeroNonTrivialIsNotZeroTrivial {rho : ℂ} (h : ZeroNonTrivial rho) :
    ¬ ZeroTrivial rho := h.notZeroTrivial

/-- §19 — les deux régimes sont disjoints. -/
theorem ZeroTrivialAndZeroNonTrivialAreDisjoint (rho : ℂ) :
    ¬ (ZeroTrivial rho ∧ ZeroNonTrivial rho) := fun ⟨ht, hn⟩ => hn.notZeroTrivial ht

/-- §19 — la famille triviale est fixe : elle ne dépend d'aucun zéro non trivial. -/
theorem ZeroTrivialFamilyIsFixed : ∀ rho : ℂ, ZeroTrivial rho ↔ ∃ n : ℕ, rho = -2 * (n + 1) :=
  fun _ => Iff.rfl

/-- §19 — la multiplicité est entière. -/
theorem ZeroMultiplicityIsIntegral (rho : ℂ) : ∃ k : ℕ, MultiplicityForZero rho = k :=
  ⟨MultiplicityForZero rho, rfl⟩

end RiemannHypothesisProof
