/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs
-/
import RhGapCriterion.Round26B4ProjectedAnnularAccumulation
import RhGapCriterion.ZeroReconstructedMetaPattern
import RhGapCriterion.InverseSignaturePrototype

/-!
# Inverse-signature closure prototype — concrete bridges

This module instantiates the abstract wiring of `InverseSignaturePrototype.lean` with the
REAL canonical objects of the program, and attempts bridges P1–P7 of the inverse-signature
mission in order. It introduces NO new canonical object, no new energy family, no new
gate: every definition below is a direct reuse of already-compiled program objects
(`p`, `gnat`, `Transform6`, `zerosPrimePosition`, `canonicalThetaZeroMode`,
`projectedGrammarResidueState`, `ProjectedAnnularScaleFourAccumulation`, ...).

## Two candidate meta-pattern architectures, and why only one is a genuine bridge

The mission's abstract slot `metaFromSpectrum : SpectralPoint → MetaPattern` /
`canonicalMeta : MetaPattern` admits two candidate instantiations in this program, and it
is important to record why only the second is a nontrivial bridge:

1. **Global reconstruction** (`ZeroReconstructedMetaPattern.lean`): `zerosPrimePosition`,
   `zerosPrimeGap`, `zerosPrimeCount` are reconstructed from the COMPLETE nontrivial zero
   set (via `PiMangoldtFromZeros`, an explicit-formula/Möbius Perron sum over
   `{ρ : ℂ // IsNontrivialZetaZero ρ}`) and proved EXACTLY equal to the canonical prime
   objects `p`, `gnat`, `piCount` — unconditionally, with no dependence on any individual
   zero's real part. This is Pont P1–P3 in the strongest possible form
   (`zeros_prime_positions_eq_prime_positions`,
   `zero_reconstructed_complete_metapattern_eq`), but because the reconstructed object does
   not vary with a single admissible `ρ`, no `Signature` built from it can be a NONTRIVIAL
   per-zero bridge: a `ρ`-independent proposition about it is either forced by the
   unconditional identity (holds for every `ρ`, proving nothing about centrality) or would
   need to encode centrality itself (circular). This route is recorded here for P1–P3 but
   is NOT used as the P4–P6 signature.
2. **Per-zero projected residue state** (`Round26B4ProjectedAnnularAccumulation.lean`):
   `projectedGrammarResidueState F U` is the genuine `ρ`-dependent object, built from the
   Perron/Mellin sector residues of the SAME canonical `Transform6` grammar, with global
   coordinate `canonicalThetaZeroMode ρ U`. This is the object actually used below for
   P4–P7, because it is the only canonical construction that both depends on `ρ` and is
   not itself the conclusion.

`rh_claimed = false` throughout this file.
-/

noncomputable section

namespace RhGap
namespace InverseSignatureConcrete

open InverseSignaturePrototype

/-! ## Pont P1 — `M` is defined purely arithmetically

`p`, `gnat`, `Transform6`, `transformOf`, `pattern_family_closure` (all in `Basic.lean` /
`TransformDecomposition.lean`) are built from `Nat.nth Nat.Prime` alone: no zeta function,
no zero, no spectral type appears anywhere in their definitions. This is a structural fact
about the existing definitions, not a new theorem to prove; we record it as the following
tautological witness so that `#print axioms` on it shows no spectral dependency is even
`import`ed into its statement. -/

/-- **Pont P1 (structural).** The canonical prime position/gap pair is exactly the pair
built from `Nat.nth Nat.Prime`, with no other input. -/
theorem canonical_meta_arithmetically_defined :
    p = fun n => Nat.nth Nat.Prime n := rfl

/-! ## Pont P2 — `M^Z` (global form) is reconstructed independently of `M`

`zerosPrimeCount`/`zerosPrimePosition`/`zerosPrimeGap` are built from `zerosPrimeCountReal`,
itself a Möbius inversion of `zerosWeightedCount = PiMangoldtFromZeros`, itself built from
`psiRecoveredFromZeros`, itself a difference of `smoothedZeroPrimitive`, itself
`x * smoothedZeroFormula x`, and `smoothedZeroFormula` is a genuine sum over
`{ρ : ℂ // IsNontrivialZetaZero ρ}` (see `ZetaSmoothedZeroFormulaP5.lean`). None of these
definitions mention `p`, `gnat`, or `piCount`. -/

/-- **Pont P2 (structural).** The zero-reconstructed position sequence is definitionally
`posOfCount zerosPrimeCount`, itself built only from the Möbius/Perron machinery over
nontrivial zeta zeros — never from the canonical prime sequence. -/
theorem spectral_meta_independently_defined :
    zerosPrimePosition = fun n => posOfCount zerosPrimeCount n := rfl

/-! ## Pont P3 — exact identity `M^Z = M` (global form, already compiled) -/

/-- **Pont P3.** The zero-reconstructed position/gap/count triple is EXACTLY the canonical
arithmetic triple. Not a definitional coincidence: derived through the Möbius/Perron
reconstruction chain (`zeros_prime_positions_eq_prime_positions`,
`zeros_prime_gaps_eq_prime_gaps`, `zeros_prime_count_eq_prime_count`). -/
theorem exact_meta_reconstruction_identity :
    zerosPrimePosition = p ∧
      (∀ n, zerosPrimeGap n = gnat n) ∧
      (∀ n, zerosPrimeCount n = piCount n) :=
  ⟨funext zeros_prime_positions_eq_prime_positions,
    zeros_prime_gaps_eq_prime_gaps,
    zeros_prime_count_eq_prime_count⟩

/-! ## The genuine per-zero signature used for P4–P7

`CanonicalArithmeticSignature ρ U` is exactly `ProjectedAnnularScaleFourAccumulation ρ U` :
a polynomial accumulation bound, along the real scale-four orbit `U ↦ U + log 4`, of the
canonical Perron/Mellin theta zero mode `canonicalThetaZeroMode ρ U`. It is built purely
from the CELL/Walsh/Perron machinery already compiled for the grammar; it does not mention
`Central` or `ρ.re` in its definition. -/

/-- The concrete arithmetic signature: polynomial accumulation of the canonical projected
theta zero mode along the scale-four orbit. -/
def CanonicalArithmeticSignature (ρ : ℂ) (U : ℝ) : Prop :=
  ProjectedAnnularScaleFourAccumulation ρ U

/-! ## Pont P4 — `Central(ρ) → 𝒞(M^Z_ρ)` (already compiled in the program) -/

/-- **Pont P4.** `Central(ρ) ⇒ Signature`, via the already-compiled
`projected_annular_accumulation_of_re_le_half`. -/
theorem central_implies_canonical_signature
    (ρ : ℂ) (U : ℝ)
    (hcentral : InverseSignaturePrototype.Central Complex.re ρ) :
    CanonicalArithmeticSignature ρ U :=
  projected_annular_accumulation_of_re_le_half
    (le_of_eq hcentral) U

/-! ## Pont P5 — `𝒞(M^Z_ρ) → Central(ρ)` (already compiled in the program, RH-strength)

This is the genuine principal lock:
`round26_grammar_spectral_scale_rigidity_of_annular_accumulation`
proves `Signature → Re ρ ≤ 1/2` (the left-half bound, not yet the full centrality; the
remaining step to `Re ρ = 1/2` is the unconditional Round 27 reflection, already compiled
elsewhere and not re-derived here). -/

/-- **Pont P5 (left-half form).** `Signature ⇒ Re ρ ≤ 1/2`, via the already-compiled
`round26_grammar_spectral_scale_rigidity_of_annular_accumulation`. -/
theorem canonical_signature_implies_re_le_half
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) {U : ℝ}
    (hsig : CanonicalArithmeticSignature ρ U) :
    ρ.re ≤ 1 / 2 :=
  round26_grammar_spectral_scale_rigidity_of_annular_accumulation hρ hsig

/-- **Pont P4 ↔ P5 composed.** For every nontrivial zero, the signature is logically
equivalent to the left-half bound (already compiled as
`projected_annular_accumulation_iff_re_le_half`). This equivalence is the exact reason the
signature cannot be proved arithmetically without solving the terminal lock: it is
RH-equivalent by construction, not a genuine reduction. -/
theorem signature_iff_re_le_half
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) (U : ℝ) :
    CanonicalArithmeticSignature ρ U ↔ ρ.re ≤ 1 / 2 :=
  projected_annular_accumulation_iff_re_le_half hρ U

/-! ## Mandatory countermodel search (mission §9)

Before accepting any WEAKER candidate signature — built only from the coercivity/Walsh
decomposition facts that ARE provable unconditionally, with no dependence on `ρ.re` at
all — as sufficient, we exhibit a genuine countermodel: this weak signature holds for
every nontrivial zero regardless of its real part, hence cannot alone imply centrality. -/

/-- Weak candidate signature: nonzero, coercive (positive energy), coboundary-free
projected grammar residue state. This is exactly the natural "signature" one would
extract from `Transform6`/Walsh finiteness and Gram positivity alone. -/
def WeakGrammarSignature
    {ρ : ℂ} (F : GrammarSectorMeromorphicFamilyAt ρ) (U : ℝ) : Prop :=
  projectedGrammarResidueState F U ≠ 0 ∧
    0 < grammarResidueEnergy (projectedGrammarResidueState F U) ∧
    sectorCoboundaryCoord (projectedGrammarResidueState F U) = 0

/-- **Countermodel (mission §9): `WeakGrammarSignature` is NOT sufficient.** It holds for
every nontrivial zero and every scale-four base point, with NO hypothesis on `ρ.re` used
in the proof — so it cannot by itself force `Central(ρ)`. A zero with `ρ.re ≠ 1/2`
(inadmissible under RH, but not excluded by this proposition alone) would satisfy
`WeakGrammarSignature` exactly as well as a central one. Consumes only the already-compiled
`projectedGrammarResidueState_ne_zero`, `_energy_pos`, `_coboundary_zero`; `ρ.re` is
never mentioned. -/
theorem weak_grammar_signature_holds_regardless_of_real_part
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ)
    (F : GrammarSectorMeromorphicFamilyAt ρ)
    (hcob : sectorCoboundaryCoord (grammarSpectralResidue F) = 0) (U : ℝ) :
    WeakGrammarSignature F U :=
  ⟨projectedGrammarResidueState_ne_zero hρ F U,
    projectedGrammarResidueState_energy_pos hρ F U,
    projectedGrammarResidueState_coboundary_zero F hcob U⟩

/-! ## Pont P6 — arithmetic truth of the signature on the canonical object: OPEN

`ARITHMETIC_SIGNATURE_PROVED` would require proving `CanonicalArithmeticSignature ρ U`
(i.e. `ProjectedAnnularScaleFourAccumulation ρ U`) for every admissible `ρ` WITHOUT
assuming `ρ.re ≤ 1/2` — purely from the CELL/Walsh/Perron arithmetic of the grammar. This
is EXACTLY `GRAMMAR_SPECTRAL_SCALE_RIGIDITY_PROVED` in `docs/RH_TERMINAL_CLOSURE_GRAPH.md`,
recorded there as `false`, and the program's own `Round26B4GrammarSpectralClosure.lean`
records the attempted statement as not yet compiled. We do NOT restate it as a hypothesis
here (forbidden by `signature_iff_re_le_half`'s RH-equivalence) and do NOT fabricate a
proof. This bridge is left explicitly open; see the certificate file for the exact missing
theorem. -/

end InverseSignatureConcrete
end RhGap
