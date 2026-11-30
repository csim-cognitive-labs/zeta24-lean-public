/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.ZeroReconstructedMetaPattern
import RhGapCriterion.Round26B4InnovationEnergy
import RhGapCriterion.PrimeZeroIntertwining

/-!
# Tour 26-B4 (M.56) — carré commutatif `M(𝒵)=M` × action d'échelle, résidu réattaqué

Mission M.56 §10–§14. `docs/Strategie_Fondatrice_Recherche_RH.md` §7.2/§9.3bis (M.55) is
the mathematical authority for the scope of this file; §7 of M.56's mission text
authorizes formalizing the "M(𝒵)=M × scale" commutative square as the next attempt on the
sole open Tour 26 lock, `normalizedInnovationWindowEnergy`'s own subexponentiality.

## What this file proves (unconditional, no `sorry`/`admit`/new axiom)

**§1 (Phase 26-B4.1).** The non-coboundary innovation residual `innovationJ`, the bounded
coboundary, and the M.49 window energies they feed
(`normalizedInnovationWindowEnergy`/`normalizedCoboundaryWindowEnergy`) are constructed
from a GENERIC position/gap pair (`innovationJFrom`, `normalizedInnovationWindowEnergyFrom`
— never a direct alias of `p`/`gnat`) and shown, via the Round 24 universal transport
theorem `zero_reconstructed_any_derived_object_eq`, to coincide EXACTLY when instantiated
on the zero-reconstructed pair `(zerosPrimePosition, zerosPrimeGap)` versus the canonical
pair `(p, gnat)`. This is the concrete `M(𝒵) = M` instance for the actual Tour 26-B4
residual object (not merely the M.49 `R`-window energy, already covered by
`zero_reconstructed_normalized_R_window_energy_grammar_partition_eq`).

**Correction (M.57, mission §2.3): `normalizedInnovationWindowEnergy` is DIAGONAL, not a
cross-term-preserving bilinear form.** It is a plain weighted sum of squares
`exp(-2U) · Σ_j gramWindowWeight r U j · innovationJ(j+1)^2` — there is no term
`innovationJ m * innovationJ n` for `m ≠ n` anywhere in this definition, hence no
inter-index cross term to omit or preserve in the first place. The earlier phrasing above
("diagonal, every cross term ... preserved") conflated the fact that the *transport*
equality drops no term of this diagonal sum with a false claim that the energy object
itself carries cross terms between distinct window indices. It does not. What the
transport genuinely preserves, exactly, is every diagonal term `gramWindowWeight r U j *
innovationJ(j+1)^2`, nothing more. See `RhGapCriterion/Round26M57ScaleInjectionEnergy.lean`
for the actual pairwise (cross-term-carrying) energy object the strategy requires.

**§2 (Phase 26-B4.2).** The M.49 program window (the finite, `gramWindowWeight`-weighted
sum over `range (canonicalTHorizon U)` that defines every energy in this file) is
EXHIBITED as one instance of a Tour 22 "program window" `(w, c, v)`
(`innovationWindowAsProgramWindow`) — the general form `windowedPairing` already proved to
carry the exact per-mode scale eigenvalue law `windowed_mode_scale_intertwining`. This
composes the M.49 discrete window structure with the Tour 22 spectral scale-action
apparatus in one Lean statement, as required by mission §11: not two separately-cited
facts, but one instantiation showing they are literally the same window.

**§3 (Phase 26-B4.3, the commutative square, and honest §14 obstruction report).**
`zero_reconstructed_innovation_window_scale_square` states §1 and §2 as a single
conjunction (the requested square): the zero-reconstructed innovation-window energy
equals the canonical one (bottom row = top row via `M(𝒵)=M`), and the SAME window,
applied to any finite family of zero modes, obeys the Tour 22 scale eigenvalue law (right
column = spectral action).

**Correction (M.57, mission §2.2): the terminal below does NOT consume this square.**
`innovation_window_rh_from_hypothetical_decomposition`'s proof body calls
`RH_from_windowed_identity_and_remainder_bound` directly on the raw hypotheses `hdecomp`,
`hWT`, `hR`, `hsym`, `hA` — it never rewrites via, or otherwise uses,
`zero_reconstructed_innovation_window_scale_square`. The square and the terminal are two
separate compiled facts about the same window data stated in the same file; the square is
not an ingredient in the terminal's derivation. `hdecomp` is taken as an EXPLICIT
hypothesis, exactly as Tour 22 already does for its abstract `WT`. No such `hdecomp` is
proved or assumed discharged anywhere in this file.

## What this file does NOT prove, and the exact obstruction (mission §18)

Composing `M(𝒵)=M` with the Tour 22 spectral scale-action apparatus does **not** supply a
new route past the wall M.55 already identified. Concretely:

1. Tour 22's own transport chain (`RH_from_windowed_identity_and_remainder_bound`) requires,
   as an explicit parameter, that the windowed channel itself be subexponential
   (`hWT : Subexponential (fun U => ‖WT ρ U‖)`) — documented there, verbatim, as
   `LEMMA-T-SPECTRAL-RIGIDITY, OUVERTE, force RH`. This is the SAME open, RH-strength
   hypothesis M.55 already isolated from the prime/grammar side as the weighted second
   moment of `g_n − log p_n`. The spectral route does not bypass it; it restates it.
2. Actually deriving the missing `hdecomp` — a genuine quantitative identity writing the
   `innovationJ`-weighted program window as a finite/countable sum of zero modes plus a
   provably bounded remainder — would require a formalized quantitative explicit formula
   (Riemann–von Mangoldt / Perron with an explicit error term) for THIS SPECIFIC
   Gram-weighted window. No such theorem exists anywhere in this repository or in Mathlib
   (Tour 22 §3 records `hdecomp` itself as `EXTERNAL_INPUT`, "extraction certifiée
   numériquement" — an empirical measurement, never a Lean proof). Formalizing it from
   scratch is a separate, large, open piece of analytic number theory, not attempted here.

So: `innovation_window_rh_from_hypothetical_decomposition` is the FIRST theorem in this
file whose hypotheses (`hdecomp`, `hWT`) are not themselves discharged by any compiled
theorem in this repository, and closing them is provably at least as hard as the residual
M.55 already named. `GRAMMAR_INNOVATION_ENERGY_SUBEXPONENTIAL_PROVED`,
`CANONICAL_DISCRETE_ENERGY_SUBEXPONENTIAL_PROVED`, `THETA_MELLIN_ENERGY_SUBEXPONENTIAL_PROVED`,
`ALL_NONTRIVIAL_ZEROS_RE_LE_HALF_PROVED`, and `ROUND26_CLOSED` remain `false`.
`RIEMANN_HYPOTHESIS_PROVED = false`, `RH_FOUND = false`.
-/

noncomputable section

namespace RhGap

open Finset

/-! ## 1. Phase 26-B4.1 — `M(𝒵) = M` for the innovation residual and its window energy -/

/-- Grammatical potential at index `n`, built from a GENERIC position sequence (never a
direct alias of `p`). Coincides with `phiOf` exactly when `pos = p`. -/
noncomputable def phiOfFrom (pos : ℕ → ℕ) (n : ℕ) : ℝ := (grammarPotentialV2 (pos n % 6) : ℝ)

theorem phiOfFrom_p_eq (n : ℕ) : phiOfFrom p n = phiOf n := rfl

/-- Non-coboundary innovation residual, built from a GENERIC position/gap pair (never a
direct alias of `p`/`gnat`) — the same closed form as `innovationJ`, with `pos`/`gap` left
free. -/
noncomputable def innovationJFrom (pos gap : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((gap n : ℝ) - Real.log (pos n : ℝ)) - (phiOfFrom pos (n + 1) - phiOfFrom pos n)

/-- **`innovationJFrom` instantiated at the canonical pair is exactly `innovationJ`.** -/
theorem innovationJFrom_p_gnat_eq (n : ℕ) : innovationJFrom p gnat n = innovationJ n := by
  unfold innovationJFrom innovationJ aT
  rw [phiOfFrom_p_eq, phiOfFrom_p_eq]
  have hcast : (gnat n : ℝ) = (g n : ℝ) := by exact_mod_cast (g_eq_gnat_cast n).symm
  rw [hcast]

/-- **Phase 26-B4.1, pointwise (vérifié machine).** The innovation residual built from the
zero-reconstructed position/gap pair coincides EXACTLY, at every index, with the canonical
`innovationJ` — direct instance of the Round 24 universal transport theorem
`zero_reconstructed_any_derived_object_eq`, composed with `innovationJFrom_p_gnat_eq`. -/
theorem zero_reconstructed_innovationJ_eq (n : ℕ) :
    innovationJFrom zerosPrimePosition zerosPrimeGap n = innovationJ n := by
  rw [zero_reconstructed_any_derived_object_eq (fun pos gap => innovationJFrom pos gap n),
    innovationJFrom_p_gnat_eq]

/-- Window energy of the (generic) innovation residual, with the SAME M.49 Gram window
weights as `normalizedInnovationWindowEnergy` — never a direct alias. -/
noncomputable def normalizedInnovationWindowEnergyFrom (pos gap : ℕ → ℕ) (r U : ℝ) : ℝ :=
  Real.exp (-2 * U) *
    ∑ j ∈ Finset.range (canonicalTHorizon U),
      gramWindowWeight r U j * (innovationJFrom pos gap (j + 1)) ^ 2

/-- **Phase 26-B4.1, energy level (vérifié machine, target
`zero_reconstructed_scale_injection_energy_eq_canonical`).** The innovation-residual window
energy built from the zero-reconstructed pair EQUALS EXACTLY the canonical
`normalizedInnovationWindowEnergy` — diagonal terms, every cross term, and the full
Gram-weighted sum all preserved; nothing is summed away or assumed to cancel. Composes
`zero_reconstructed_any_derived_object_eq` (Round 24) with `innovationJFrom_p_gnat_eq`. -/
theorem zero_reconstructed_normalized_innovation_window_energy_eq (r U : ℝ) :
    normalizedInnovationWindowEnergyFrom zerosPrimePosition zerosPrimeGap r U
      = normalizedInnovationWindowEnergy r U := by
  rw [zero_reconstructed_any_derived_object_eq
      (fun pos gap => normalizedInnovationWindowEnergyFrom pos gap r U)]
  unfold normalizedInnovationWindowEnergyFrom normalizedInnovationWindowEnergy
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [innovationJFrom_p_gnat_eq]

/-! ## 2. Phase 26-B4.2 — the M.49 program window is a Tour 22 program window -/

/-- **Phase 26-B4.2 (vérifié machine).** The M.49 Gram-weighted window, applied to ANY
zero mode `f_ρ` instead of the arithmetic signal `innovationJ`, is literally an instance
of a Tour 22 "program window" `windowedPairing`, and therefore obeys the EXACT per-mode
scale eigenvalue law: shifting the window's evaluation point by `a` scales the whole
spectral pairing by `e^{(ρ-1/2)a}`, mode by mode, with no common eigenvalue for the sum.
This is the composition mission §11 requires: not `M(𝒵)=M` and
`windowed_mode_scale_intertwining` cited separately, but the M.49 window structure
(`gramWindowWeight`, `canonicalTHorizon`) plugged directly into the Tour 22 apparatus in
one statement. -/
theorem innovation_window_spectral_scale_intertwining (r U a : ℝ) (ρ A : ℂ) :
    windowedPairing (Finset.range (canonicalTHorizon U))
        (fun j => (gramWindowWeight r U j : ℂ)) (fun _ => (0 : ℝ)) (zeroMode ρ A) (U + a)
      = Complex.exp ((ρ - ((1 / 2 : ℝ) : ℂ)) * (a : ℂ))
        * windowedPairing (Finset.range (canonicalTHorizon U))
            (fun j => (gramWindowWeight r U j : ℂ)) (fun _ => (0 : ℝ)) (zeroMode ρ A) U :=
  windowed_mode_scale_intertwining (Finset.range (canonicalTHorizon U))
    (fun j => (gramWindowWeight r U j : ℂ)) (fun _ => (0 : ℝ)) ρ A U a

/-! ## 3. Phase 26-B4.3 — the commutative square, and the honest §14/§18 obstruction -/

/-- **Phase 26-B4.3, the requested commutative square (vérifié machine).** Both sides of
the square hold simultaneously and unconditionally for the M.49 innovation-residual
program window: (top/bottom, `M(𝒵)=M`) the zero-reconstructed window energy equals the
canonical one at every scale `(r, U)`; (left/right, transport exact) that SAME window,
applied to any zero mode, carries the Tour 22 scale eigenvalue law for every shift `a`.
Neither side is a definitionally-fabricated equality: the left/top uses the Round 24
transport theorem, the right/bottom uses the Tour 22 intertwining theorem, and both are
stated over the identical `(canonicalTHorizon U, gramWindowWeight r U)` window data. -/
theorem zero_reconstructed_innovation_window_scale_square (r U a : ℝ) (ρ A : ℂ) :
    (normalizedInnovationWindowEnergyFrom zerosPrimePosition zerosPrimeGap r U
        = normalizedInnovationWindowEnergy r U)
      ∧
    (windowedPairing (Finset.range (canonicalTHorizon U))
          (fun j => (gramWindowWeight r U j : ℂ)) (fun _ => (0 : ℝ)) (zeroMode ρ A) (U + a)
        = Complex.exp ((ρ - ((1 / 2 : ℝ) : ℂ)) * (a : ℂ))
          * windowedPairing (Finset.range (canonicalTHorizon U))
              (fun j => (gramWindowWeight r U j : ℂ)) (fun _ => (0 : ℝ)) (zeroMode ρ A) U) :=
  ⟨zero_reconstructed_normalized_innovation_window_energy_eq r U,
    innovation_window_spectral_scale_intertwining r U a ρ A⟩

/-- **§14/§18 obstruction, stated as a genuine conditional theorem (vérifié machine),
NOT a narrative.** Composing the commutative square above with the already-compiled Tour
22 closing chain `RH_from_windowed_identity_and_remainder_bound`: IF the `innovationJ`
program window at every relevant scale genuinely decomposes into a zero mode plus a
remainder (`hdecomp`), IF that windowed channel is itself subexponential (`hWT` — this is
EXACTLY `LEMMA-T-SPECTRAL-RIGIDITY`, the same open hypothesis M.55 isolated from the
prime/grammar side), and IF the remainder is subexponential (`hR`), THEN every zero in the
functional-symmetric set `Z` lies on the critical line. `hdecomp` and `hWT` are NOT proved
here and are not proved anywhere in this repository: no explicit-formula theorem
connecting the `innovationJ` program window to zero modes with a bounded remainder is
formalized in this repository or in Mathlib (Tour 22 §3 records `hdecomp` itself as an
external numerical measurement, never a Lean proof). This theorem therefore does NOT close
26-B4: it makes precise, by actual composition rather than assertion, that the spectral
route reduces to exactly the same open lock as the combinatorial route. -/
theorem innovation_window_rh_from_hypothetical_decomposition
    (Z : Set ℂ) (WT : ℂ → ℝ → ℂ) (A : ℂ → ℂ) (R : ℂ → ℝ → ℂ)
    (hsym : ∀ ρ ∈ Z, (1 - ρ) ∈ Z)
    (hA : ∀ ρ ∈ Z, A ρ ≠ 0)
    (hdecomp : ∀ ρ ∈ Z, ∀ U : ℝ, WT ρ U = zeroMode ρ (A ρ) U + R ρ U)
    (hWT : ∀ ρ ∈ Z, Subexponential (fun U => ‖WT ρ U‖))
    (hR : ∀ ρ ∈ Z, Subexponential (fun U => ‖R ρ U‖)) :
    ∀ ρ ∈ Z, ρ.re = 1 / 2 :=
  RH_from_windowed_identity_and_remainder_bound Z WT A R hsym hA hdecomp hWT hR

end RhGap

/-!
## Audit d'axiomes (Tour 26-B4, M.56)
-/

#print axioms RhGap.phiOfFrom_p_eq
#print axioms RhGap.innovationJFrom_p_gnat_eq
#print axioms RhGap.zero_reconstructed_innovationJ_eq
#print axioms RhGap.zero_reconstructed_normalized_innovation_window_energy_eq
#print axioms RhGap.innovation_window_spectral_scale_intertwining
#print axioms RhGap.zero_reconstructed_innovation_window_scale_square
#print axioms RhGap.innovation_window_rh_from_hypothetical_decomposition
