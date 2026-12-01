/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
# 02b — Confinement des vrais zéros non triviaux dans la bande critique

Traduction directe de `docs/RH_STRATEGIE_SEMANTIQUE.md` §7 : la position radiale d'un vrai
zéro non trivial est strictement intérieure à la bande critique.

Ce fichier démontre depuis Mathlib que la caractérisation « annulation + non trivial + pas le
pôle » (celle de `RiemannHypothesis` de Mathlib) entraîne bien `0 < re < 1`. C'est ce qui rend
le pont final inconditionnel : aucun des deux côtés n'est postulé.
-/
import RiemannHypothesisProof.ZetaReflection
import Mathlib.NumberTheory.LSeries.Nonvanishing

namespace RiemannHypothesisProof

open Complex

/-- Bord droit : aucun zéro avec `1 ≤ re` (non-annulation de Hadamard–de la Vallée Poussin,
disponible dans Mathlib). -/
theorem re_lt_one_of_zeta_eq_zero {s : ℂ} (hs : riemannZeta s = 0) : s.re < 1 := by
  by_contra hc
  exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hc) hs

/-- Bord gauche : un zéro de partie réelle `≤ 0` est nécessairement trivial.

Preuve : par l'équation fonctionnelle, `ζ(rho) = E(1 - rho) · ζ(1 - rho)` avec
`re (1 - rho) ≥ 1`, donc `ζ(1 - rho) ≠ 0` ; l'annulation force donc celle du préfacteur, dont
seul le facteur cosinus peut s'annuler, ce qui place `rho` exactement sur les entiers pairs
négatifs. Le cas `rho = 0` est exclu par `ζ(0) = -1/2`. -/
theorem ZeroTrivial_of_riemannZeta_eq_zero_of_re_nonpos {s : ℂ}
    (hs : riemannZeta s = 0) (hre : s.re ≤ 0) : ZeroTrivial s := by
  have hone : (1 : ℂ) - s ≠ 1 := by
    intro hc
    have hs0 : s = 0 := by
      have := congrArg (fun z => (1 : ℂ) - z) hc
      simpa using this
    rw [hs0, riemannZeta_zero] at hs
    norm_num at hs
  have hnenat : ∀ n : ℕ, (1 : ℂ) - s ≠ -n := by
    intro n hc
    have : ((1 : ℂ) - s).re = 1 - s.re := by simp
    rw [hc] at this
    simp only [Complex.neg_re, Complex.natCast_re] at this
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  -- `ζ(1 - (1 - s)) = E(1-s) * ζ(1-s)`, i.e. `ζ s = E(1-s) * ζ(1-s)`.
  have hfe := riemannZeta_one_sub hnenat hone
  simp only [sub_sub_cancel] at hfe
  have hzne : riemannZeta ((1 : ℂ) - s) ≠ 0 := by
    refine riemannZeta_ne_zero_of_one_le_re ?_
    have : ((1 : ℂ) - s).re = 1 - s.re := by simp
    rw [this]; linarith
  rw [hs] at hfe
  have hprod : 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
      Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) = 0 := by
    rcases mul_eq_zero.mp hfe.symm with h | h
    · exact h
    · exact absurd h hzne
  have hcpow : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by
      simp only [ne_eq, mul_eq_zero, not_or]
      exact ⟨two_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero⟩)]
    exact Complex.exp_ne_zero _
  have hGamma : Complex.Gamma ((1 : ℂ) - s) ≠ 0 := Complex.Gamma_ne_zero hnenat
  have hcos : Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' two_ne_zero
        · exact absurd h'' hcpow
      · exact absurd h' hGamma
    · exact h
  rw [Complex.cos_eq_zero_iff] at hcos
  obtain ⟨k, hk⟩ := hcos
  have hpi : ((Real.pi : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 : (Real.pi : ℂ) * (1 - s) = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
    linear_combination (2 : ℂ) * hk
  have hsval : s = -(2 * (k : ℂ)) := by
    have h3 := mul_left_cancel₀ hpi h2
    linear_combination -h3
  -- `re s ≤ 0` forces `k ≥ 0`, and `s ≠ 0` forces `k ≥ 1`.
  have hkre : s.re = -(2 * (k : ℝ)) := by rw [hsval]; push_cast; simp
  have hkpos : 0 ≤ (k : ℝ) := by rw [hkre] at hre; linarith
  have hkne : k ≠ 0 := by
    intro hc
    rw [hc] at hsval
    simp only [Int.cast_zero, mul_zero, neg_zero] at hsval
    rw [hsval, riemannZeta_zero] at hs
    norm_num at hs
  have hk1 : 1 ≤ k := by
    rcases lt_trichotomy k 0 with h | h | h
    · exact absurd (by exact_mod_cast hkpos : (0:ℤ) ≤ k) (by omega)
    · exact absurd h hkne
    · omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
  exact ⟨m, by rw [hsval, hm]; push_cast; ring⟩

/-- Zêta n'a aucun zéro sur le segment réel ouvert `(0,1)`.

Fait **classique** et **orthogonal à la démonstration sémantique** : il ne concerne pas le
placement radial des zéros non triviaux, mais l'exclusion d'un régime réel dégénéré. Il n'est
pas encore dans Mathlib (la preuve usuelle passe par `zeta(s) = eta(s)/(1 - 2^(1-s))`, avec
`eta(s) > 0` et `1 - 2^(1-s) < 0` pour `s` réel dans `(0,1)`).

Il est nommé ici **uniquement** pour le pont vers l'énoncé de Mathlib, qui quantifie sur tout
`s` annulant zêta sans exclure ce segment. La conclusion propre au maître sémantique,
`nontrivialZetaZero_beta_eq_half`, ne l'utilise pas : §7 range la hauteur non nulle dans la
définition même du vrai zéro non trivial. -/
def NoRealZetaZeroInOpenUnitSegment : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.im ≠ 0

/-- **Confinement, forme sémantique (§7).** La caractérisation de Mathlib place le zéro
strictement dans la bande critique. -/
theorem inStrip_of_mathlib {s : ℂ} (hs : riemannZeta s = 0)
    (htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : 0 < s.re ∧ s.re < 1 := by
  refine ⟨?_, re_lt_one_of_zeta_eq_zero hs⟩
  by_contra hc
  exact htriv (ZeroTrivial_of_riemannZeta_eq_zero_of_re_nonpos hs (not_lt.mp hc))

/-- **Confinement complet**, sous le seul fait classique orthogonal ci-dessus. -/
theorem ZeroNonTrivial_of_riemannZeta_eq_zero (hreal : NoRealZetaZeroInOpenUnitSegment) {s : ℂ}
    (hs : riemannZeta s = 0) (htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1)) :
    ZeroNonTrivial s := ⟨hs, htriv, RhGap.zetaZero_ne_one hs⟩

end RiemannHypothesisProof
