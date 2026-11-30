/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Core.Passage
import RHV5Fresh.Off.OffSameHeightPassage
import RHV5Fresh.Global.M9Port
import RHV3Lean.Objects.MemberPassagePrimeNonNull
import RHV3Lean.Objects.OffFibreAndPassage
import RHV3Lean.Objects.ZetaSmoothedZeroFormulaP5

/-!
# Assembly — les deux projections du même passage OFF `P : TZeroPassage`

Couche R5 (maître Lean §9), état après R0–R2 (`audits/R0_SEAM_PROVENANCE.md`,
`audits/R2_ASSEMBLY_AUDIT.md`). Aucun nouvel objet : tout est projeté depuis le seul
`P : TZeroPassage` produit par la fibre OFF (`thm_offCriticalLine_existsNullPassage`).

* projection A (zéro / OFF) : `PZeroPassageRelationNull P` (hauteurs égales), positions
  radiales distinctes ;
* projection B (Seam `M^Z = M`) : `fnPrimeAtRank n < fnPrimeAtRank (n+1)` avec
  `n = nZeroSourceIndex P.zEarlierMember`, et `occ_MZ(later) = fnPrimeSuccessor n`
  (`thm_M9_memberOccurrence_succ_of_passage`, provenance analytique auditée en R0) ;
* projection ψ : les deux extrémités sont des termes de la somme sur les zéros de la
  formule explicite lissée (`smoothed_riemann_explicit_formula`), dont le membre premier
  est `smoothedVonMangoldtSum`.

`thm_off_passage_projections` compile la conjonction des trois projections sur le même `P`.
La confrontation terminale (`False`) n'est **pas** composée : les conclusions A et B sont
deux propositions distinctes (écart de hauteur nul ; premiers successifs distincts), et le
seul lien formalisé dans le dépôt, `PZeroNullityForcesPrimeDiagonal`, est équivalent à
« aucun passage nul » (`thm_existsZeroNullityToPrimeDiagonal_iff_noNullPassage`). Aucune
prémisse n'est posée ; aucune thèse n'est déclarée réfutée.
-/

namespace RHV5Fresh

open RHV3Lean

/-- Un vrai zéro (bande critique ouverte) satisfait le prédicat `IsNontrivialZetaZero` de la
formule explicite : il annule ζ, n'est pas un zéro trivial (partie réelle ≤ −2), et n'est
pas le pôle. -/
theorem thm_trueZero_isNontrivialZetaZero (z : TNonTrivialZetaZero) :
    IsNontrivialZetaZero (cZeroSupport z) := by
  obtain ⟨hZero, hRePos, hReLt⟩ := z.2
  refine ⟨hZero, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    have hre : (cZeroSupport z).re = -2 * ((n : ℝ) + 1) := by
      have := congrArg Complex.re hn
      simpa using this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    change 0 < (cZeroSupport z).re at hRePos
    linarith
  · intro h1
    have : (cZeroSupport z).re = 1 := by rw [h1]; simp
    change (cZeroSupport z).re < 1 at hReLt
    linarith

/-- Les extrémités du passage comme termes de la somme sur les zéros du canal. -/
def TZeroPassage.earlierChannelZero (P : TZeroPassage) : {ρ : ℂ // IsNontrivialZetaZero ρ} :=
  ⟨cZeroSupport P.zEarlierMember, thm_trueZero_isNontrivialZetaZero _⟩

def TZeroPassage.laterChannelZero (P : TZeroPassage) : {ρ : ℂ // IsNontrivialZetaZero ρ} :=
  ⟨cZeroSupport P.zLaterMember, thm_trueZero_isNontrivialZetaZero _⟩

/-- Projection ψ : pour tout `x > 1`, le membre premier `smoothedVonMangoldtSum x` est la
somme du fond spectral et des termes de résidu de tous les zéros non triviaux — parmi
lesquels les deux extrémités de `P`. -/
theorem thm_passage_psiChannel (_P : TZeroPassage) {x : ℝ} (hx : 1 < x) :
    smoothedVonMangoldtSum x = smoothedZeroBackground x +
      ∑' ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, nontrivialZeroResidueTerm x ρ := by
  rw [← smoothedZeroFormula_eq_smoothedVonMangoldtSum hx]
  unfold smoothedZeroFormula smoothedZeroBackground
  ring

/-- **Les deux projections du même passage OFF.** Sur le `P` fourni par la fibre OFF :
(A) le passage est nul (hauteurs égales) et ses positions radiales sont distinctes ;
(B) par le Seam, sa transition première est strictement non nulle et l'occurrence `M^Z`
de la sortie est le successeur premier de l'index de l'entrée ;
(ψ) le membre premier de la formule explicite est la somme du fond et des résidus de tous
les zéros, dont `P.earlierChannelZero` et `P.laterChannelZero`. -/
theorem thm_off_passage_projections (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1) :
    ∃ (P : TZeroPassage) (hE : 0 < rZeroHeight P.zEarlierMember)
      (hL : 0 < rZeroHeight P.zLaterMember),
      PZeroPassageRelationNull P ∧
      rZeroRadialPosition P.zLaterMember ≠ rZeroRadialPosition P.zEarlierMember ∧
      fnPrimeAtRank (nZeroSourceIndex P.zEarlierMember) <
        fnPrimeAtRank (nZeroSourceIndex P.zEarlierMember + 1) ∧
      memberMZOccurrence (P.laterUpper hL) =
        fnPrimeSuccessor (nZeroSourceIndex P.zEarlierMember) ∧
      memberMZOccurrence (P.earlierUpper hE) = fnPrimeAtRank (nZeroSourceIndex P.zEarlierMember) ∧
      (∀ x : ℝ, 1 < x → smoothedVonMangoldtSum x = smoothedZeroBackground x +
        ∑' ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, nontrivialZeroResidueTerm x ρ) := by
  obtain ⟨P, hE, hH, hRad⟩ :=
    thm_rhv4_off_exists_positive_sameHeight_distinctRadial_passage ⟨z, hOff⟩
  have hL : 0 < rZeroHeight P.zLaterMember := thm_passage_laterHeight_pos P hE
  refine ⟨P, hE, hL, ?_, hRad, ?_, ?_, ?_, fun x hx => thm_passage_psiChannel P hx⟩
  · exact (thm_zeroPassage_null_iff_sameHeight P).mpr hH.symm
  · exact thm_primeAtRank_lt_successor _
  · exact thm_M9_memberOccurrence_succ_of_passage P hE hL
  · rw [thm_M9_memberOccurrence_eq_canonicalAnchor]; rfl

end RHV5Fresh
