/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26B4GrammarSpectralSectors
import RhGapCriterion.ZetaRealAxisNonvanishing
import RhGapCriterion.ZetaPerronFiniteResidues

/-!
# Tour 26-B4 / checkpoint 33 — anchoring the voice of an exact but arbitrary zero

This module answers the first open link of the semantic route: **what property lets two
distant manifestations be recognised as belonging to the same voice**, i.e. to one exact but
arbitrary nontrivial zero.

The result is a sharp dichotomy between two candidate carriers of the "voice".

## The modulus layer does NOT carry the identity of a zero

Every quantitative object of the grammar-spectral interface (`grammarResidueEnergy`,
`grammarZeroModeEnergy`, and every signature built from them) is assembled exclusively from
norms `‖·‖`.  Since `zeroMode_norm` gives `‖A·e^{(ρ-1/2)U}‖ = ‖A‖·e^{(Re ρ - 1/2)U}`, the
imaginary part of `ρ` is **annihilated** by that passage.  We prove this is not a cosmetic
loss: the sector energy assigns *identical values* to a nontrivial zero and to its conjugate,
which are two **distinct** nontrivial zeros (`nontrivial_zeta_zero_im_ne_zero`).

So the modulus layer represents a *loudness*, not a *voice*: it cannot tell one zero from
another.  This is the common root of three previously recorded defects — the blindness of
`weak_grammar_signature_holds_regardless_of_real_part` to `Re ρ`, the unbounded internal
redistribution of checkpoint 32 (a sum of complex numbers is constrained by *phase*, so once
only moduli are tracked, redistribution is free), and the missing "cross-scale organ", since
correlation between scales is a phase relation.

## The scale character DOES carry the identity of a zero

The eigenvalue of the mode under a scale translation,
`voiceScaleCharacter ρ a = e^{(ρ - 1/2)·a}`, is a character of the additive scale group.
It is *faithful*: knowing it for all real `a` determines `ρ` exactly
(`voiceScaleCharacter_injective`).  It is also carrier-independent — the intertwining
`windowed_mode_scale_intertwining` holds for **every** window, so the character survives an
arbitrary change of local pattern, family or window.

This makes precise the design constraint for any hardened sector interface: the field that
attaches a sector to real arithmetic must be **phase-carrying**; a modulus-valued field is
provably insufficient to anchor a voice.

Nothing here proves RH or bounds `B4`.  It is a scope theorem: it closes the modulus layer as
a candidate anchor, and names the exact object that replaces it.
-/

noncomputable section

open Finset Real Complex
open scoped BigOperators

namespace RhGap

/-! ## 1. The voice of a zero: its scale character -/

/-- **The voice of an exact but arbitrary zero `ρ`**, as a character of the scale group:
`a ↦ e^{(ρ - 1/2)·a}`.  This is exactly the eigenvalue by which a scale translation acts on
the zero mode `zeroMode ρ A`, for every amplitude `A`. -/
noncomputable def voiceScaleCharacter (ρ : ℂ) (a : ℝ) : ℂ :=
  Complex.exp ((ρ - ((1 / 2 : ℝ) : ℂ)) * (a : ℂ))

/-- The character is the exact scale eigenvalue of the mode, for any amplitude. This is the
`windowedPairing`-free form of `windowed_mode_scale_intertwining`. -/
theorem zeroMode_scale_eigen (ρ A : ℂ) (U a : ℝ) :
    zeroMode ρ A (U + a) = voiceScaleCharacter ρ a * zeroMode ρ A U := by
  unfold zeroMode voiceScaleCharacter
  rw [show (((U + a : ℝ)) : ℂ) = ((a : ℝ) : ℂ) + ((U : ℝ) : ℂ) by push_cast; ring]
  rw [mul_add, Complex.exp_add]
  ring

/-- The character is multiplicative in the scale parameter: a genuine group character. -/
theorem voiceScaleCharacter_add (ρ : ℂ) (a b : ℝ) :
    voiceScaleCharacter ρ (a + b)
      = voiceScaleCharacter ρ a * voiceScaleCharacter ρ b := by
  unfold voiceScaleCharacter
  rw [show (((a + b : ℝ)) : ℂ) = ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) by push_cast; ring]
  rw [mul_add, Complex.exp_add]

/-! ## 2. POSITIVE: the character is a faithful carrier of the zero's identity -/

/-- **Voice identity is preserved by the scale character.**  If two zeros act with the same
scale eigenvalue at every real scale, they are the *same* zero.  So the character separates
zeros completely: it is an admissible anchor for "same voice".

The proof uses only two scales, `a = 1` and `a = π`, together with the irrationality of `π`.
-/
theorem voiceScaleCharacter_injective {ρ₁ ρ₂ : ℂ}
    (h : ∀ a : ℝ, voiceScaleCharacter ρ₁ a = voiceScaleCharacter ρ₂ a) :
    ρ₁ = ρ₂ := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  -- Scale `a = 1`.
  have h1 := h 1
  unfold voiceScaleCharacter at h1
  rw [Complex.exp_eq_exp_iff_exists_int] at h1
  obtain ⟨n, hn⟩ := h1
  -- Scale `a = π`.
  have h2 := h Real.pi
  unfold voiceScaleCharacter at h2
  rw [Complex.exp_eq_exp_iff_exists_int] at h2
  obtain ⟨m, hm⟩ := h2
  -- Set `w = ρ₁ - ρ₂`.
  set w : ℂ := ρ₁ - ρ₂ with hw
  have hwn : w = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    have : (ρ₁ - ((1 / 2 : ℝ) : ℂ)) * ((1 : ℝ) : ℂ)
        = (ρ₂ - ((1 / 2 : ℝ) : ℂ)) * ((1 : ℝ) : ℂ) + n * (2 * Real.pi * Complex.I) := hn
    rw [hw]
    push_cast at this ⊢
    linear_combination this
  have hwm : w * (Real.pi : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    have : (ρ₁ - ((1 / 2 : ℝ) : ℂ)) * ((Real.pi : ℝ) : ℂ)
        = (ρ₂ - ((1 / 2 : ℝ) : ℂ)) * ((Real.pi : ℝ) : ℂ)
          + m * (2 * Real.pi * Complex.I) := hm
    rw [hw]
    push_cast at this ⊢
    linear_combination this
  -- Combine: `n·π = m` as complex numbers.
  have hkey : (n : ℂ) * (Real.pi : ℂ) = (m : ℂ) := by
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hpi' : ((Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hpi.ne'
    have hexp : (n : ℂ) * (2 * Real.pi * Complex.I) * (Real.pi : ℂ)
        = (m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [← hwn]; exact hwm
    have h2ne : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hpi') hI
    have hcancel : ((n : ℂ) * (Real.pi : ℂ)) * ((2 : ℂ) * (Real.pi : ℂ) * Complex.I)
        = (m : ℂ) * ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) := by
      linear_combination hexp
    exact mul_right_cancel₀ h2ne hcancel
  -- Descend to `ℝ` and use irrationality of `π`.
  have hkeyR : (n : ℝ) * Real.pi = (m : ℝ) := by
    have hcast : ((((n : ℝ) * Real.pi : ℝ)) : ℂ) = (((m : ℝ) : ℝ) : ℂ) := by
      push_cast
      linear_combination hkey
    exact Complex.ofReal_inj.mp hcast
  have hn0 : n = 0 := by
    by_contra hne
    have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
    have : Real.pi = (m : ℝ) / (n : ℝ) := by
      field_simp at hkeyR ⊢
      linarith [hkeyR]
    exact irrational_pi ⟨(m : ℚ) / (n : ℚ), by push_cast; rw [this]⟩
  have : w = 0 := by rw [hwn, hn0]; simp
  have := sub_eq_zero.mp (by rw [← hw]; exact this)
  exact this

/-! ## 3. NEGATIVE: the modulus layer destroys the zero's identity -/

/-- **Root cause.** The norm of a zero mode depends on `ρ` only through `Re ρ`.  The height
`Im ρ` — the *rhythm* that individuates the voice — is annihilated. -/
theorem zeroMode_norm_blind_to_height (ρ₁ ρ₂ A : ℂ) (hre : ρ₁.re = ρ₂.re) (U : ℝ) :
    ‖zeroMode ρ₁ A U‖ = ‖zeroMode ρ₂ A U‖ := by
  rw [zeroMode_norm, zeroMode_norm, hre]

/-- **The grammar sector energy is blind to the height of the zero.**  Two zeros sharing a
real part receive the *same* sector energy, for every residue vector and every scale. -/
theorem grammarZeroModeEnergy_blind_to_height
    (ρ₁ ρ₂ : ℂ) (hre : ρ₁.re = ρ₂.re) (v : Transform6 → ℂ) (U : ℝ) :
    grammarZeroModeEnergy ρ₁ v U = grammarZeroModeEnergy ρ₂ v U := by
  rw [grammarZeroModeEnergy_exact_growth, grammarZeroModeEnergy_exact_growth, hre]

/-- **Countermodel: the sector energy cannot separate two genuinely distinct zeros.**
For every nontrivial zero `ρ`, its conjugate is a *different* nontrivial zero, yet the whole
grammar-spectral energy interface assigns the two of them exactly the same values.

Consequently no functional of `grammarZeroModeEnergy` can anchor the voice of an exact but
arbitrary zero: the interface identifies `ρ` with `conj ρ`. -/
theorem grammarZeroModeEnergy_cannot_separate_conjugate_zeros
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    IsNontrivialZetaZero ((starRingEnd ℂ) ρ)
      ∧ (starRingEnd ℂ) ρ ≠ ρ
      ∧ ∀ (v : Transform6 → ℂ) (U : ℝ),
          grammarZeroModeEnergy ((starRingEnd ℂ) ρ) v U
            = grammarZeroModeEnergy ρ v U := by
  have him : ρ.im ≠ 0 := nontrivial_zeta_zero_im_ne_zero hρ
  refine ⟨(isNontrivialZetaZero_conj_iff ρ).mpr hρ, ?_, ?_⟩
  · intro hcontra
    have := congrArg Complex.im hcontra
    simp only [Complex.conj_im] at this
    exact him (by linarith)
  · intro v U
    exact grammarZeroModeEnergy_blind_to_height _ _ (by simp) v U

/-- **The contrast, on the same pair.** The scale character *does* separate a nontrivial zero
from its conjugate. So the loss recorded above is a defect of the modulus layer, not an
unavoidable feature of the zero-to-prime passage. -/
theorem voiceScaleCharacter_separates_conjugate_zeros
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    ∃ a : ℝ, voiceScaleCharacter ((starRingEnd ℂ) ρ) a ≠ voiceScaleCharacter ρ a := by
  by_contra hcon
  push Not at hcon
  have hEq : (starRingEnd ℂ) ρ = ρ := voiceScaleCharacter_injective hcon
  obtain ⟨_, hne, _⟩ := grammarZeroModeEnergy_cannot_separate_conjugate_zeros hρ
  exact hne hEq

/-! ## 4. Scope

What is proved:

* the scale character is a faithful invariant of an individual zero
  (`voiceScaleCharacter_injective`);
* the grammar-spectral energy interface is not — it identifies `ρ` with `conj ρ`
  (`grammarZeroModeEnergy_cannot_separate_conjugate_zeros`).

What is NOT proved, and must not be inferred:

* that the character can be *exhibited* on real prime occurrences (no arithmetic instance is
  constructed here — the `ACTUAL_SECTOR_INSTANCE_CONSTRUCTED = false` status is unchanged);
* any bound on `B4`, any zero-free region, or any part of RH;
* that a phase-carrying interface *suffices*; only that a modulus-carrying one is refuted.
-/

end RhGap
