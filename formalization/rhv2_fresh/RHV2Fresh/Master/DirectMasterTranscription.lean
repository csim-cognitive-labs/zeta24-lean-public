/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.SemanticProofChain
import RHV2Fresh.Master.SixBlockMaterialization
import RHV2Fresh.Master.CanonicalTerminalCellProducer
import RHV2Fresh.Master.CanonicalStateProducer
import RHV2Fresh.Master.CanonicalRigidityProducer
import RHV2Fresh.Master.CanonicalTerminalChain
import RHV2Fresh.Master.CanonicalZeroIndex
import RHV2Fresh.Prime.ExplicitFormula.ContourHeight
import RHV2Fresh.Prime.ExplicitFormula.FreshRectangleResidue
import RHV2Fresh.Prime.ExplicitFormula.PerronPrincipalParts
import RHV2Fresh.Prime.ExplicitFormula.SafePerronContour
import RHV2Fresh.Prime.ExplicitFormula.PerronBoundaryAssembly
import RHV2Fresh.Prime.ExplicitFormula.PerronBoundaryDecay
import RHV2Fresh.Prime.ExplicitFormula.PerronSideIntegrals
import RHV2Fresh.Prime.ExplicitFormula.SafeRemainingBoundary
import RHV2Fresh.Zeta.UnitBandContribution

/-!
# RHV2 Fresh — transcription directe complète des maîtres fermés

SOURCE_WRITTEN = true
COMPILED = false
CERTIFIED = false

Autorité: les trois maîtres RHV2 V3 uniquement :
1. docs/RHV2_STRATEGIE_SEMANTIQUE.md ;
2. docs/RHV2_STRATEGIE_MATHEMATIQUE.md ;
3. docs/RHV2_STRATEGIE_LEAN.md.

Projection pairwise historique, conservée comme consumer conditionnel :

genuine zeta zero
-> own zeta/Tower state
-> contacts and terminal cell
-> exactly one canonical prime
-> member place in the unique canonical prime history
-> one edge projected from a genuine three-zero grammar
-> preservation of endpoints, order and neighbourhood of that same passage
-> successive distinct canonical primes
-> same passage non-null
-> ordered height gap > 0
-> genuine OFF gives a distinct consecutive same-height passage
-> same passage height gap = 0
-> contradiction
-> no OFF
-> Re rho = 1/2.

La route terminale exige désormais trois zéros et deux arêtes simultanées ;
ce fichier seul ne constitue donc plus sa transcription complète.
Aucune fenêtre candidate, aucun kappa=0, aucun span=1, aucun premier ne
sélectionne la Tour.
Aucun sorry, admit, axiom ou postulate n'est introduit.

Ce fichier est volontairement livré avant compilation. Les noms de lemme
prefixés thm_master_ sont les transcriptions directes des identités fermées
des maîtres mathématique et Lean que la passe d'élaboration doit raccorder aux
bibliothèques Fresh/Mathlib. Ils sont placés exactement à l'endroit où leur
contenu est consommé afin que la compilation suivante corrige des corps
complets plutôt que des interfaces conditionnelles.
-/

namespace RHV2Fresh

open Complex Filter
open scoped Topology

/-! ==========================================================================
E1/E2 — vrai zéro -> producteur canonique -> cellule -> T1 -> C3 -> place
============================================================================

REWIRING DIRECT — the old prime-driven `PCanonicalAnchorProduction` surface is
retired from the active route.  The direct transcription now consumes the
prime-free-by-type `TCanonicalStateProducer` introduced in
`Master/CanonicalStateProducer.lean`.

Important: this section does NOT manufacture a fake global producer.  A concrete
canonical producer and its arithmetic properties must be supplied upstream.
This removes the invalid prime->anchor->kappa causal inversion without replacing
it by `kappa := 0`, `span := 1`, or a target-bearing `Classical.choose`.
-/ 

namespace DirectCanonicalProducerRoute

variable (P : TCanonicalStateProducer)

/-- The member's own state, exactly the state returned by the producer. -/
abbrev directCanonicalTowerState
    (z : TUpperNonTrivialZetaZero) : TCanonicalTowerState z :=
  P.state z

/-- The entry contact is a projection of that same state. -/
noncomputable abbrev directContactMinus (z : TUpperNonTrivialZetaZero) : ℝ :=
  P.contactMinus z

/-- The terminal contact is a projection of that same state. -/
noncomputable abbrev directContactPlus (z : TUpperNonTrivialZetaZero) : ℝ :=
  P.contactPlus z

/-- The terminal cell is the one belonging to the same state and same member. -/
noncomputable abbrev directTerminalCell (z : TUpperNonTrivialZetaZero) : TCompositeTowerCell :=
  P.terminalCell z

theorem directTerminalCell_recovers_member
    (z : TUpperNonTrivialZetaZero) :
    (P.terminalCell z).recoveredHeight = rZeroHeight z.1 ∧
      (P.terminalCell z).recoveredRadialPosition =
        rZeroRadialPosition z.1 :=
  P.terminalCell_recovers_member z

/-- T1 is downstream of the state/cell producer: it is an explicit property of
`P`, never a field of the state and never used to choose kappa/span. -/
theorem direct_T1_primeCount_eq_one
    (hT1 : P.PT1) (z : TUpperNonTrivialZetaZero) :
    PCanonicalTerminalPrimeCountOne (P.state z) :=
  hT1 z

/-- The canonical prime is extracted from the exact T1 proof on the same cell. -/
noncomputable def directCanonicalC3
    (hT1 : P.PT1) (z : TUpperNonTrivialZetaZero) : ℕ :=
  P.c3 hT1 z

theorem directCanonicalC3_spec
    (hT1 : P.PT1) (z : TUpperNonTrivialZetaZero) :
    Nat.Prime (P.c3 hT1 z) ∧
      P.contactMinus z < (P.c3 hT1 z : ℝ) ∧
      (P.c3 hT1 z : ℝ) ≤ P.contactPlus z :=
  ⟨P.c3_prime hT1 z, P.c3_mem_cell hT1 z⟩

/-- The place is the zero-based rank of that same C3 in the unique canonical
prime history.  No zero-index equality is postulated here. -/
noncomputable def directCanonicalC3Rank
    (hT1 : P.PT1) (z : TUpperNonTrivialZetaZero) : ℕ :=
  P.c3Rank hT1 z

theorem directCanonicalC3_eq_primeAtRank
    (hT1 : P.PT1) (z : TUpperNonTrivialZetaZero) :
    P.c3 hT1 z = fnPrimeAtRank (P.c3Rank hT1 z) :=
  P.c3_eq_primeAtRank hT1 z

/-- Direct member localization: member/state/T1/C3/rank all come from the same
producer and no reconstructed member is substituted. -/
abbrev directMemberLocalization
    (hT1 : P.PT1) (z : TUpperNonTrivialZetaZero) :
    TMemberLocalization :=
  P.localization hT1 z

end DirectCanonicalProducerRoute

/-! ==========================================================================
E3 — source complète des vrais zéros -> formule explicite -> histoire première
============================================================================ -/

/-- Rectangle de Perron direct. La droite de droite reste à Re=2; la gauche
recule vers -infinity et les hauteurs sont symétriques. -/
noncomputable def cDirectPerronLowerCorner (R : ℝ) : ℂ :=
  (-R : ℂ) - (R : ℂ) * Complex.I

noncomputable def cDirectPerronUpperCorner (R : ℝ) : ℂ :=
  (2 : ℂ) + (R : ℂ) * Complex.I

theorem thm_directPerronRectangle_re_le
    {R : ℝ} (hR : 2 < R) :
    (cDirectPerronLowerCorner R).re ≤
      (cDirectPerronUpperCorner R).re := by
  simp [cDirectPerronLowerCorner, cDirectPerronUpperCorner]
  linarith

theorem thm_directPerronRectangle_im_le
    {R : ℝ} (hR : 2 < R) :
    (cDirectPerronLowerCorner R).im ≤
      (cDirectPerronUpperCorner R).im := by
  simp [cDirectPerronLowerCorner, cDirectPerronUpperCorner]
  linarith

/-- Vrais zéros non triviaux strictement à l'intérieur des deux horizontales. -/
noncomputable def finsetDirectNontrivialPerronPoles
    (R : ℝ) : Finset ℂ :=
  (finsetSymmetricZeroWindow R).filter
    (fun rho => |rho.im| < R)

/-- At the safe contour height, the strict interior zero set is exactly the
master's symmetric zero window: no genuine zero lies on the horizontal sides. -/
theorem thm_directNontrivialPerronPoles_safeHeight_eq_window
    (R : ℝ) :
    finsetDirectNontrivialPerronPoles (rSafeContourHeight R) =
      finsetSymmetricZeroWindow (rSafeContourHeight R) := by
  classical
  ext rho
  rw [finsetDirectNontrivialPerronPoles, Finset.mem_filter]
  rw [thm_mem_finsetSymmetricZeroWindow]
  constructor
  · rintro ⟨⟨hGenuine, hLe⟩, _hLt⟩
    exact ⟨hGenuine, hLe⟩
  · rintro ⟨hGenuine, hLe⟩
    exact
      ⟨⟨hGenuine, hLe⟩,
        (thm_safeContourHeight_band_eq R hGenuine).mp hLe⟩

/-- Indices des zéros triviaux -2(n+1) capturés par le contour de hauteur R. -/
noncomputable def finsetDirectTrivialIndices (R : ℝ) : Finset ℕ := by
  classical
  exact
    (Finset.range (Nat.floor R + 1)).filter
      (fun n : ℕ => (2 * ((n : ℝ) + 1)) < R)

/-- Support complexe du zéro trivial d'indice n. -/
def cDirectTrivialZero (n : ℕ) : ℂ :=
  ((-(2 * ((n : ℝ) + 1)) : ℝ) : ℂ)

theorem thm_cDirectTrivialZero_injective :
    Function.Injective cDirectTrivialZero := by
  intro m n hEq
  have hRe := congrArg Complex.re hEq
  simp [cDirectTrivialZero] at hRe
  exact_mod_cast hRe

theorem thm_cDirectTrivialZero_re (n : ℕ) :
    (cDirectTrivialZero n).re = -(2 * ((n : ℝ) + 1)) := by
  simp [cDirectTrivialZero]

/-- Zéros triviaux -2,-4,... strictement à droite de la verticale Re=-R. -/
noncomputable def finsetDirectTrivialPerronPoles
    (R : ℝ) : Finset ℂ := by
  classical
  exact (finsetDirectTrivialIndices R).image cDirectTrivialZero

/-- Ensemble fini simultané de tous les pôles pris par le contour:
s=1, s=0, vrais zéros non triviaux et zéros triviaux intérieurs. -/
noncomputable def finsetDirectPerronPoles
    (R : ℝ) : Finset ℂ := by
  classical
  exact
    ({(1 : ℂ), (0 : ℂ)} ∪
      finsetDirectNontrivialPerronPoles R) ∪
      finsetDirectTrivialPerronPoles R

/-- Coefficient de la partie principale G_x(s) au pôle p.

Les quatre branches sont exactement celles des maîtres:
  1   -> x
  0   -> -log(2*pi)
  rho genuine -> -m(rho)x^rho/rho
  -2n trivial -> -x^p/p.
-/
noncomputable def cDirectPerronResidueCoefficient
    (x : ℝ) (p : ℂ) : ℂ := by
  classical
  exact
  if p = 1 then
    (x : ℂ)
  else if p = 0 then
    -(Real.log (2 * Real.pi) : ℂ)
  else if PIsNonTrivialZetaZero p then
    -(nZeroPointMultiplicity p : ℂ) * ((x : ℂ) ^ p / p)
  else
    -((x : ℂ) ^ p / p)

/-- Tout pôle de la Finset directe est strictement intérieur au rectangle.

Les cas p=0, p=1 et zéros triviaux sont arithmétiques; le cas non trivial
utilise 0<Re(rho)<1 et le filtre strict |Im rho|<R. -/
theorem thm_directPerronPole_interior
    {R : ℝ} (hR : 2 < R)
    {p : ℂ} (hp : p ∈ finsetDirectPerronPoles R) :
    Rectangle
      (cDirectPerronLowerCorner R)
      (cDirectPerronUpperCorner R) ∈ 𝓝 p := by
  classical
  have hRe := thm_directPerronRectangle_re_le hR
  have hIm := thm_directPerronRectangle_im_le hR
  have hInteriorOfBounds :
      ∀ {q : ℂ},
        -R < q.re →
        q.re < 2 →
        -R < q.im →
        q.im < R →
        Rectangle
          (cDirectPerronLowerCorner R)
          (cDirectPerronUpperCorner R) ∈ 𝓝 q := by
    intro q hLeft hRight hBottom hTop
    rw [rectangle_mem_nhds_iff,
      Set.uIoo_of_le hRe, Set.uIoo_of_le hIm,
      Complex.mem_reProdIm]
    simpa [cDirectPerronLowerCorner,
      cDirectPerronUpperCorner] using
      ⟨⟨hLeft, hRight⟩, ⟨hBottom, hTop⟩⟩

  rw [finsetDirectPerronPoles, Finset.mem_union] at hp
  rcases hp with hpMain | hpTrivial
  · rw [Finset.mem_union] at hpMain
    rcases hpMain with hpPole | hpNontrivial
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPole
      rcases hpPole with rfl | rfl
      · apply hInteriorOfBounds <;> norm_num <;> linarith
      · apply hInteriorOfBounds <;> norm_num <;> linarith
    · rw [finsetDirectNontrivialPerronPoles,
        Finset.mem_filter] at hpNontrivial
      have hGenuine :
          PIsNonTrivialZetaZero p :=
        (thm_mem_finsetSymmetricZeroWindow.mp
          hpNontrivial.1).1
      have hAbs : |p.im| < R := hpNontrivial.2
      have hBottom : -R < p.im :=
        (abs_lt.mp hAbs).1
      have hTop : p.im < R :=
        (abs_lt.mp hAbs).2
      exact
        hInteriorOfBounds
          (lt_trans (by linarith : -R < 0) hGenuine.2.1)
          (lt_trans hGenuine.2.2 (by norm_num : (1 : ℝ) < 2))
          hBottom hTop
  · rw [finsetDirectTrivialPerronPoles,
      Finset.mem_image] at hpTrivial
    rcases hpTrivial with ⟨n, hn, rfl⟩
    rw [finsetDirectTrivialIndices, Finset.mem_filter] at hn
    rw [cDirectTrivialZero]
    have hInside : 2 * ((n : ℝ) + 1) < R := hn.2
    apply hInteriorOfBounds
    · simpa using (neg_lt_neg hInside)
    · have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      norm_num
      linarith
    · simp
      linarith
    · simp
      linarith

/-! ### Décomposition exacte de la somme finie des résidus

Les quatre familles de pôles sont disjointes et la somme finie se sépare donc
exactement en `x`, `-log(2 pi)`, la somme symétrique des vrais zéros et la
somme finie des zéros triviaux. -/

/-- Au pôle d'un vrai zéro non trivial, le coefficient est l'opposé de la
contribution étiquetée du membre. -/
theorem thm_directPerronResidueCoefficient_nonTrivial
    (x : ℝ) {p : ℂ} (hGenuine : PIsNonTrivialZetaZero p) :
    cDirectPerronResidueCoefficient x p = -cZeroContribution x p := by
  classical
  have hNe0 : p ≠ 0 := thm_genuineZero_ne_zero hGenuine
  have hNe1 : p ≠ 1 := by
    intro hEq
    have hRe := hGenuine.2.2
    rw [hEq] at hRe
    simp at hRe
  unfold cDirectPerronResidueCoefficient cZeroContribution
  rw [if_neg hNe1, if_neg hNe0, if_pos hGenuine]
  ring

/-- **Somme des résidus des vrais zéros = somme symétrique du maître.**
À hauteur sûre, l'ensemble strict des pôles du contour est exactement la
fenêtre symétrique, donc il n'y a plus aucun écart `<` / `<=`. -/
theorem thm_directNontrivialResidues_eq_symmetricZeroSum_safeHeight
    (x R : ℝ) :
    ∑ p ∈ finsetDirectNontrivialPerronPoles (rSafeContourHeight R),
        cDirectPerronResidueCoefficient x p =
      -cSymmetricZeroSum x (rSafeContourHeight R) := by
  classical
  rw [thm_directNontrivialPerronPoles_safeHeight_eq_window, cSymmetricZeroSum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro p hp
  exact thm_directPerronResidueCoefficient_nonTrivial x
    (thm_mem_finsetSymmetricZeroWindow.mp hp).1

/-- Au pôle trivial `-2(n+1)`, le coefficient est exactement la contribution
triviale réelle du maître. -/
theorem thm_directPerronResidueCoefficient_trivial
    (x : ℝ) (hx : 1 < x) (n : ℕ) :
    cDirectPerronResidueCoefficient x (cDirectTrivialZero n) =
      ((rTrivialZeroContribution x n : ℝ) : ℂ) := by
  classical
  have hxPos : (0 : ℝ) < x := lt_trans zero_lt_one hx
  set c : ℝ := 2 * ((n : ℝ) + 1) with hc
  have hcPos : 0 < c := by positivity
  have hRe : (cDirectTrivialZero n).re = -c := thm_cDirectTrivialZero_re n
  have hNe1 : cDirectTrivialZero n ≠ 1 := by
    intro hEq
    have hEqRe := congrArg Complex.re hEq
    rw [hRe] at hEqRe
    simp only [Complex.one_re] at hEqRe
    linarith
  have hNe0 : cDirectTrivialZero n ≠ 0 := by
    intro hEq
    have hEqRe := congrArg Complex.re hEq
    rw [hRe] at hEqRe
    simp only [Complex.zero_re] at hEqRe
    linarith
  have hNotGenuine : ¬ PIsNonTrivialZetaZero (cDirectTrivialZero n) := by
    intro hGenuine
    have := hGenuine.2.1
    rw [hRe] at this
    linarith
  unfold cDirectPerronResidueCoefficient
  rw [if_neg hNe1, if_neg hNe0, if_neg hNotGenuine]
  have hCpow :
      (x : ℂ) ^ (cDirectTrivialZero n) = ((x ^ (-c) : ℝ) : ℂ) := by
    rw [cDirectTrivialZero, ← Complex.ofReal_cpow hxPos.le]
  rw [hCpow, cDirectTrivialZero]
  have hReal :
      x ^ (-c) / c = rTrivialZeroContribution x n := by
    unfold rTrivialZeroContribution
    rw [← hc]
    congr 1
    rw [show (-c) = (-2 : ℝ) * ((n : ℝ) + 1) by rw [hc]; ring,
      Real.rpow_mul hxPos.le]
    rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    congr 1
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    rw [zpow_neg]
    norm_num
  rw [← hReal]
  have hcC : ((c : ℝ) : ℂ) ≠ 0 := by
    simpa using ne_of_gt hcPos
  rw [Complex.ofReal_div, Complex.ofReal_neg]
  field_simp
  rw [← hc]

/-- **L3-trivial is now a direct theorem, not a missing residue axiom.**

At the direct trivial pole `cDirectTrivialZero n = -2(n+1)`, the complete
unsmoothed Perron integrand has principal coefficient exactly
`-x^rho/rho`.  This is the specialization of the generic
analytic-multiplicity principal-part theorem after the independently proved
simplicity of every trivial zeta zero. -/
theorem thm_direct_M9_trivialPole_localPrincipal_isBigO
    (x : ℝ) (hx : 1 < x) (n : ℕ) :
    ((cUnsmoothedZetaPerronIntegrand x) -
      fun s =>
        (-((x : ℂ) ^ cDirectTrivialZero n /
            cDirectTrivialZero n)) /
          (s - cDirectTrivialZero n))
      =O[𝓝[≠] cDirectTrivialZero n] (1 : ℂ → ℂ) := by
  have hxPos : 0 < x := lt_trans zero_lt_one hx
  simpa [cDirectTrivialZero] using
    (thm_M9a_unsmoothedPerron_sub_trivialZeroPrincipal_isBigO
      hxPos n)

/-- Somme des résidus triviaux, réindexée sur les indices entiers. -/
theorem thm_directTrivialResidues_eq_indexSum
    (x : ℝ) (hx : 1 < x) (R : ℝ) :
    ∑ p ∈ finsetDirectTrivialPerronPoles R,
        cDirectPerronResidueCoefficient x p =
      ((∑ n ∈ finsetDirectTrivialIndices R,
        rTrivialZeroContribution x n : ℝ) : ℂ) := by
  classical
  rw [finsetDirectTrivialPerronPoles,
    Finset.sum_image (fun a _ b _ hEq => thm_cDirectTrivialZero_injective hEq)]
  push_cast
  exact Finset.sum_congr rfl
    (fun n _ => thm_directPerronResidueCoefficient_trivial x hx n)

/-- Les indices triviaux capturés par les hauteurs sûres épuisent `ℕ`. -/
theorem thm_directTrivialIndices_tendsto_atTop :
    Tendsto
      (fun R : ℝ => finsetDirectTrivialIndices (rSafeContourHeight R))
      atTop atTop := by
  classical
  rw [Filter.tendsto_atTop]
  intro sIndices
  filter_upwards
    [eventually_gt_atTop (2 * (((sIndices.sup id : ℕ) : ℝ) + 1) + 1)]
    with R hR
  intro n hn
  have hSafe : R < rSafeContourHeight R := thm_safeContourHeight_gt R
  have hLeSup : n ≤ sIndices.sup id := Finset.le_sup (f := id) hn
  have hCast : ((n : ℝ)) ≤ ((sIndices.sup id : ℕ) : ℝ) := by
    exact_mod_cast hLeSup
  have hBound : 2 * ((n : ℝ) + 1) < rSafeContourHeight R := by
    have : 2 * ((n : ℝ) + 1) ≤ 2 * (((sIndices.sup id : ℕ) : ℝ) + 1) := by
      linarith
    linarith
  have hFloor : n ≤ Nat.floor (rSafeContourHeight R) := by
    apply Nat.le_floor
    have hnNonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  rw [finsetDirectTrivialIndices, Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, hBound⟩

/-- **Les résidus triviaux finis convergent vers le terme trivial du maître.**
Le terme infini n'apparaît donc qu'à la limite, jamais dans un rectangle. -/
theorem thm_directTrivialResidues_tendsto_trivialZeroTerm_safeHeight
    (x : ℝ) (hx : 1 < x) :
    Tendsto
      (fun R : ℝ =>
        ∑ n ∈ finsetDirectTrivialIndices (rSafeContourHeight R),
          rTrivialZeroContribution x n)
      atTop (𝓝 (rTrivialZeroTerm x)) :=
  by
  have hHasSum :
      Tendsto
        (fun sIndices : Finset ℕ =>
          ∑ n ∈ sIndices, rTrivialZeroContribution x n)
        atTop (𝓝 (rTrivialZeroTerm x)) :=
    thm_trivialZeroTerm_hasSum hx
  exact hHasSum.comp thm_directTrivialIndices_tendsto_atTop

/-! ### Séparation exacte des quatre familles de pôles -/

theorem thm_directPerronPoles_split (x R : ℝ) :
    ∑ p ∈ finsetSafePerronPoles R, cDirectPerronResidueCoefficient x p =
      cDirectPerronResidueCoefficient x 1 +
        cDirectPerronResidueCoefficient x 0 +
        (∑ p ∈ finsetSafeNontrivialPoles R,
          cDirectPerronResidueCoefficient x p) +
        ∑ p ∈ finsetSafeTrivialPoles R,
          cDirectPerronResidueCoefficient x p := by
  classical
  have hNotGenuineOne : (1 : ℂ) ∉ finsetSafeNontrivialPoles R := by
    intro hMem
    rw [finsetSafeNontrivialPoles, thm_mem_finsetSymmetricZeroWindow] at hMem
    have := hMem.1.2.2
    simp at this
  have hNotGenuineZero : (0 : ℂ) ∉ finsetSafeNontrivialPoles R := by
    intro hMem
    rw [finsetSafeNontrivialPoles, thm_mem_finsetSymmetricZeroWindow] at hMem
    have := hMem.1.2.1
    simp at this
  have hTrivialRe :
      ∀ q ∈ finsetSafeTrivialPoles R, q.re < 0 := by
    intro q hq
    rw [finsetSafeTrivialPoles, Finset.mem_image] at hq
    obtain ⟨n, _, rfl⟩ := hq
    rw [thm_cTrivialZeroPoint_re]
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hDisjoint :
      Disjoint
        (({(1 : ℂ), (0 : ℂ)} : Finset ℂ) ∪
          finsetSafeNontrivialPoles R)
        (finsetSafeTrivialPoles R) := by
    rw [Finset.disjoint_left]
    intro q hqLeft hqRight
    have hqNeg := hTrivialRe q hqRight
    rw [Finset.mem_union] at hqLeft
    rcases hqLeft with hqPair | hqGenuine
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hqPair
      rcases hqPair with rfl | rfl <;> simp at hqNeg <;> linarith
    · rw [finsetSafeNontrivialPoles, thm_mem_finsetSymmetricZeroWindow] at hqGenuine
      have := hqGenuine.1.2.1
      linarith
  have hDisjointPair :
      Disjoint ({(1 : ℂ), (0 : ℂ)} : Finset ℂ)
        (finsetSafeNontrivialPoles R) := by
    rw [Finset.disjoint_left]
    intro q hqPair hqGenuine
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqPair
    rcases hqPair with rfl | rfl
    · exact hNotGenuineOne hqGenuine
    · exact hNotGenuineZero hqGenuine
  rw [finsetSafePerronPoles, Finset.sum_union hDisjoint,
    Finset.sum_union hDisjointPair,
    Finset.sum_insert (by simp), Finset.sum_singleton]

/-- Somme des résidus des vrais zéros non triviaux, sur la fenêtre sûre:
`finsetSafeNontrivialPoles R` est exactement `finsetSymmetricZeroWindow`, donc
aucune étape de recollement `<` / `<=` n'est nécessaire. -/
theorem thm_directNontrivialResidues_eq_symmetricZeroSum_safe (x R : ℝ) :
    ∑ p ∈ finsetSafeNontrivialPoles R, cDirectPerronResidueCoefficient x p =
      -cSymmetricZeroSum x (rSafeContourHeight R) := by
  classical
  rw [finsetSafeNontrivialPoles, cSymmetricZeroSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro p hp
  exact thm_directPerronResidueCoefficient_nonTrivial x
    (thm_mem_finsetSymmetricZeroWindow.mp hp).1

/-- Les indices triviaux capturés par l'abscisse gauche sûre épuisent `ℕ`. -/
theorem thm_safeTrivialIndices_tendsto_atTop :
    Tendsto (fun R : ℝ => finsetSafeTrivialIndices R) atTop atTop := by
  classical
  rw [Filter.tendsto_atTop]
  intro sIndices
  filter_upwards
    [eventually_gt_atTop (2 * (((sIndices.sup id : ℕ) : ℝ) + 1) + 1)]
    with R hR
  intro n hn
  have hSafe : R < rSafeLeftAbscissa R :=
    lt_trans (thm_safeContourHeight_gt R) (thm_safeLeftAbscissa_gt_safeContourHeight R)
  have hLeSup : n ≤ sIndices.sup id := Finset.le_sup (f := id) hn
  have hCast : ((n : ℝ)) ≤ ((sIndices.sup id : ℕ) : ℝ) := by
    exact_mod_cast hLeSup
  have hBound : 2 * ((n : ℝ) + 1) < rSafeLeftAbscissa R := by
    have : 2 * ((n : ℝ) + 1) ≤ 2 * (((sIndices.sup id : ℕ) : ℝ) + 1) := by
      linarith
    linarith
  have hFloor : n ≤ Nat.floor (rSafeLeftAbscissa R) := by
    apply Nat.le_floor
    have hnNonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  rw [finsetSafeTrivialIndices, Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, hBound⟩

/-- **Les résidus triviaux sûrs convergent vers le terme trivial du maître.**
Le terme infini n'apparaît donc qu'à la limite, jamais dans un rectangle. -/
theorem thm_safeTrivialResidues_tendsto_trivialZeroTerm
    (x : ℝ) (hx : 1 < x) :
    Tendsto
      (fun R : ℝ =>
        ∑ n ∈ finsetSafeTrivialIndices R, rTrivialZeroContribution x n)
      atTop (𝓝 (rTrivialZeroTerm x)) :=
  (thm_trivialZeroTerm_hasSum hx).comp thm_safeTrivialIndices_tendsto_atTop

/-- Somme des résidus triviaux sûrs, réindexée sur les indices entiers. -/
theorem thm_safeTrivialResidues_eq_indexSum
    (x : ℝ) (hx : 1 < x) (R : ℝ) :
    ∑ p ∈ finsetSafeTrivialPoles R, cDirectPerronResidueCoefficient x p =
      ((∑ n ∈ finsetSafeTrivialIndices R,
        rTrivialZeroContribution x n : ℝ) : ℂ) := by
  classical
  have hInj : Function.Injective cTrivialZeroPoint := by
    intro m n hEq
    have hRe := congrArg Complex.re hEq
    rw [thm_cTrivialZeroPoint_re, thm_cTrivialZeroPoint_re] at hRe
    have hRe' : (m : ℝ) = (n : ℝ) := by linarith
    exact_mod_cast hRe'
  rw [finsetSafeTrivialPoles,
    Finset.sum_image (fun a _ b _ hEq => hInj hEq)]
  push_cast
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have hEqPoint : cTrivialZeroPoint n = cDirectTrivialZero n := by
    unfold cTrivialZeroPoint cDirectTrivialZero
    rfl
  rw [hEqPoint]
  exact thm_directPerronResidueCoefficient_trivial x hx n



/-- **Résidus finis moins approximant du canal zéro tend vers 0.**
C'est le raccord `résidus finis -> canal zéro symétrique` du maître mathématique V3, à
hauteur sûre, sans hypothèse résiduelle. -/
theorem thm_directFiniteResidues_tendsto_zeroChannel_safeHeight
    (x : ℝ) (hx : 1 < x) :
    Tendsto
      (fun R : ℝ =>
        (∑ p ∈ finsetSafePerronPoles R,
          cDirectPerronResidueCoefficient x p).re -
          rZeroChannelApprox x (rSafeContourHeight R))
      atTop
      (𝓝 0) := by
  classical
  have hCoefficientOne : cDirectPerronResidueCoefficient x 1 = (x : ℂ) := by
    unfold cDirectPerronResidueCoefficient
    rw [if_pos rfl]
  have hCoefficientZero :
      cDirectPerronResidueCoefficient x 0 =
        -(Real.log (2 * Real.pi) : ℂ) := by
    unfold cDirectPerronResidueCoefficient
    rw [if_neg (by norm_num : (0 : ℂ) ≠ 1), if_pos rfl]
  have hPointwise :
      ∀ R : ℝ,
        (∑ p ∈ finsetSafePerronPoles R,
          cDirectPerronResidueCoefficient x p).re -
            rZeroChannelApprox x (rSafeContourHeight R) =
          (∑ n ∈ finsetSafeTrivialIndices R,
            rTrivialZeroContribution x n) - rTrivialZeroTerm x := by
    intro R
    rw [thm_directPerronPoles_split,
      thm_directNontrivialResidues_eq_symmetricZeroSum_safe,
      thm_safeTrivialResidues_eq_indexSum x hx,
      hCoefficientOne, hCoefficientZero]
    rw [rZeroChannelApprox]
    have hTrivial : rTrivialZeroTerm x =
        -(1 / 2) * Real.log (1 - x⁻¹ ^ 2) := rfl
    simp only [Complex.sub_re, Complex.add_re, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im]
    rw [hTrivial]
    ring
  have hLimit :
      Tendsto
        (fun R : ℝ =>
          (∑ n ∈ finsetSafeTrivialIndices R,
            rTrivialZeroContribution x n) - rTrivialZeroTerm x)
        atTop (𝓝 0) := by
    have hSum :=
      thm_safeTrivialResidues_tendsto_trivialZeroTerm x hx
    have hConst :
        Tendsto (fun _ : ℝ => rTrivialZeroTerm x) atTop
          (𝓝 (rTrivialZeroTerm x)) := tendsto_const_nhds
    simpa using hSum.sub hConst
  exact hLimit.congr (fun R => (hPointwise R).symm)

/-- **Local principal part at every safe-rectangle pole.**

Lean totalizes division, so the raw remainder's syntactic value at a pole is
never the limit of the regularized remainder: a hypothesis of global
holomorphy on the *closed* rectangle (poles included) would be false.  This
theorem instead supplies exactly the local `O(1)` data the Fresh
multi-pole residue theorem consumes, one pole at a time, case-split on the
four families of `finsetSafePerronPoles`. -/
theorem thm_directSafePerronPole_localPrincipal
    {R : ℝ} (hR : 2 < R) {x : ℝ} (hx : 0 < x) {p : ℂ}
    (hp : p ∈ finsetSafePerronPoles R) :
    ((cUnsmoothedZetaPerronIntegrand x) -
        fun s => cDirectPerronResidueCoefficient x p / (s - p))
      =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
  classical
  rw [thm_mem_finsetSafePerronPoles] at hp
  rcases hp with rfl | rfl | ⟨hGenuine, _hBand⟩ | ⟨n, _hn, rfl⟩
  · have hCoeff : cDirectPerronResidueCoefficient x (1 : ℂ) = (x : ℂ) := by
      unfold cDirectPerronResidueCoefficient
      rw [if_pos rfl]
    rw [hCoeff]
    exact thm_M9a_unsmoothedPerron_sub_onePrincipal_isBigO hx
  · have hCoeff : cDirectPerronResidueCoefficient x (0 : ℂ) =
        -(Real.log (2 * Real.pi) : ℂ) := by
      unfold cDirectPerronResidueCoefficient
      rw [if_neg (by norm_num : (0 : ℂ) ≠ 1), if_pos rfl]
    rw [hCoeff]
    simpa using thm_M9a_unsmoothedPerron_sub_zeroConstantPrincipal_isBigO hx
  · have hNe0 : p ≠ 0 := thm_genuineZero_ne_zero hGenuine
    have hNe1 : p ≠ 1 := by
      intro hEq
      have hRe := hGenuine.2.2
      rw [hEq] at hRe
      simp at hRe
    have hCoeff : cDirectPerronResidueCoefficient x p =
        -(nZeroPointMultiplicity p : ℂ) * ((x : ℂ) ^ p / p) := by
      unfold cDirectPerronResidueCoefficient
      rw [if_neg hNe1, if_neg hNe0, if_pos hGenuine]
    rw [hCoeff]
    unfold nZeroPointMultiplicity
    exact thm_M9a_unsmoothedPerron_sub_zetaPointPrincipal_isBigO hx hNe0 hNe1
  · have hRe : (cTrivialZeroPoint n).re = -(2 * ((n : ℝ) + 1)) := thm_cTrivialZeroPoint_re n
    have hnNonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hNe1 : cTrivialZeroPoint n ≠ 1 := by
      intro hEq
      have hEqRe := congrArg Complex.re hEq
      rw [hRe] at hEqRe
      simp only [Complex.one_re] at hEqRe
      linarith
    have hNe0 : cTrivialZeroPoint n ≠ 0 := by
      intro hEq
      have hEqRe := congrArg Complex.re hEq
      rw [hRe] at hEqRe
      simp only [Complex.zero_re] at hEqRe
      linarith
    have hNotGenuine : ¬ PIsNonTrivialZetaZero (cTrivialZeroPoint n) := by
      intro hGenuine
      have hPos := hGenuine.2.1
      rw [hRe] at hPos
      linarith
    have hCoeff : cDirectPerronResidueCoefficient x (cTrivialZeroPoint n) =
        -((x : ℂ) ^ (cTrivialZeroPoint n) / cTrivialZeroPoint n) := by
      unfold cDirectPerronResidueCoefficient
      rw [if_neg hNe1, if_neg hNe0, if_neg hNotGenuine]
    rw [hCoeff, thm_cTrivialZeroPoint_eq]
    simpa using thm_M9a_unsmoothedPerron_sub_trivialZeroPrincipal_isBigO hx n

/-- Identité de résidus finie correcte, sur le rectangle doublement sûr: tous
les pôles sont traités simultanément par le théorème Fresh à plusieurs pôles,
à partir des parties principales locales, jamais d'une holomorphie globale du
reste sur le rectangle fermé. -/
theorem thm_direct_M9_finiteRectangleIdentity
    (x R : ℝ) (hx : 1 < x) (hR : 2 < R) :
    cFreshRectangleIntegralNormalized (cUnsmoothedZetaPerronIntegrand x)
        (cSafePerronLowerCorner R) (cSafePerronUpperCorner R)
      = ∑ p ∈ finsetSafePerronPoles R, cDirectPerronResidueCoefficient x p :=
    thm_freshRectangleIntegral_finiteSimplePoles_of_localBigO _ _
      (thm_safePerronRectangle_re_le hR) (thm_safePerronRectangle_im_le hR)
      (fun p hp => thm_safePerronPole_interior hR hp)
      (thm_safePerronIntegrand_holomorphicOff hR (lt_trans zero_lt_one hx))
      (fun p hp => thm_directSafePerronPole_localPrincipal hR (lt_trans zero_lt_one hx) hp)

/-- **Estimation classique de bande.**  La contribution des vrais zéros d'une
bande de hauteur bornée s'évanouit: c'est le seul reste du raccord entre la
troncature à hauteur sûre et la troncature symétrique du maître.

C'est exactement `N(T+1) - N(T) = O(log T)` combiné à `|x^rho / rho| <= x/|rho|`,
et rien d'autre. -/
def PUnitBandZeroContributionVanishes (x : ℝ) : Prop :=
  Tendsto
    (fun R : ℝ =>
      (cSymmetricZeroSum x (rSafeContourHeight R)).re -
        (cSymmetricZeroSum x R).re)
    atTop (𝓝 0)

/-- Les deux troncatures du canal zéro ne diffèrent que par cette bande. -/
theorem thm_directZeroChannelApprox_safeHeight_sub
    (x R : ℝ) :
    rZeroChannelApprox x (rSafeContourHeight R) - rZeroChannelApprox x R =
      -((cSymmetricZeroSum x (rSafeContourHeight R)).re -
        (cSymmetricZeroSum x R).re) := by
  unfold rZeroChannelApprox
  ring

/-- **Résidus finis à hauteur sûre moins approximant du maître à hauteur
brute.**  C'est le raccord complet §70 `résidus finis -> canal zéro`, une fois
l'estimation de bande fournie. -/
theorem thm_direct_M9_residueSum_minus_zeroChannelApprox_tendsto_zero
    (x : ℝ) (hx : 1 < x)
    (hBand : PUnitBandZeroContributionVanishes x) :
    Tendsto
      (fun R : ℝ =>
        (∑ p ∈ finsetSafePerronPoles R,
          cDirectPerronResidueCoefficient x p).re -
          rZeroChannelApprox x R)
      atTop
      (𝓝 0) := by
  have hSafe :=
    thm_directFiniteResidues_tendsto_zeroChannel_safeHeight x hx
  have hShift :
      Tendsto
        (fun R : ℝ =>
          rZeroChannelApprox x (rSafeContourHeight R) -
            rZeroChannelApprox x R)
        atTop (𝓝 0) := by
    have hNeg :
        Tendsto
          (fun R : ℝ =>
            -((cSymmetricZeroSum x (rSafeContourHeight R)).re -
              (cSymmetricZeroSum x R).re))
          atTop (𝓝 0) := by
      simpa using hBand.neg
    exact hNeg.congr
      (fun R => (thm_directZeroChannelApprox_safeHeight_sub x R).symm)
  have hSum := hSafe.add hShift
  simpa using hSum

/-- The one analytic remainder still required after the already-closed right
vertical side: the normalized lower/upper horizontals plus left vertical of the
same safe rectangle tend to zero.  This is a technical Perron boundary fact,
not a master joint and not a semantic premise. -/
def PSafePerronRemainingBoundaryVanishes : Prop :=
  ∀ x : ℝ, 1 < x →
    Tendsto
      (fun R : ℝ => (cSafePerronRemainingBoundary x R).re)
      atTop (𝓝 0)

/-- Actual safe-rectangle assembly.  No phantom `thm_master_*` name remains:
the proof is the existing boundary assembler applied to the exact remaining
boundary statement. -/
theorem thm_direct_M9_symmetricRectangle_tendsto_midpoint
    (hRemaining : PSafePerronRemainingBoundaryVanishes)
    (x : ℝ) (hx : 1 < x) :
    Tendsto
      (fun R : ℝ =>
        (cFreshRectangleIntegralNormalized
          (cUnsmoothedZetaPerronIntegrand x)
          (cSafePerronLowerCorner R)
          (cSafePerronUpperCorner R)).re)
      atTop
      (𝓝 ((1 / 2) *
        (Chebyshev.psi x +
          limUnder (𝓝[<] x) Chebyshev.psi))) :=
  thm_safePerronRectangle_tendsto_of_remaining x hx (hRemaining x hx)

/-- Les approximants du canal zéros convergent donc vers le midpoint exact. -/
theorem thm_direct_M9_zeroChannelApprox_tendsto_midpoint
    (hRemaining : PSafePerronRemainingBoundaryVanishes)
    (x : ℝ) (hx : 1 < x)
    (hBand : PUnitBandZeroContributionVanishes x) :
    Tendsto
      (rZeroChannelApprox x)
      atTop
      (𝓝 ((1 / 2) *
        (Chebyshev.psi x +
          limUnder (𝓝[<] x) Chebyshev.psi))) := by
  set midpoint : ℝ :=
    (1 / 2) *
      (Chebyshev.psi x +
        limUnder (𝓝[<] x) Chebyshev.psi) with hMidpoint
  have hRect :
      Tendsto
        (fun R : ℝ =>
          (cFreshRectangleIntegralNormalized
            (cUnsmoothedZetaPerronIntegrand x)
            (cSafePerronLowerCorner R)
            (cSafePerronUpperCorner R)).re)
        atTop (𝓝 midpoint) :=
    thm_direct_M9_symmetricRectangle_tendsto_midpoint hRemaining x hx
  have hResidueDiff :=
    thm_direct_M9_residueSum_minus_zeroChannelApprox_tendsto_zero x hx hBand
  have hEventuallyRectangleEqResidues :
      ∀ᶠ R : ℝ in atTop,
        (cFreshRectangleIntegralNormalized
          (cUnsmoothedZetaPerronIntegrand x)
          (cSafePerronLowerCorner R)
          (cSafePerronUpperCorner R)).re =
        (∑ p ∈ finsetSafePerronPoles R,
          cDirectPerronResidueCoefficient x p).re := by
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with R hR
    exact congrArg Complex.re
      (thm_direct_M9_finiteRectangleIdentity x R hx hR)
  have hDifference :
      Tendsto
        (fun R : ℝ =>
          (cFreshRectangleIntegralNormalized
            (cUnsmoothedZetaPerronIntegrand x)
            (cSafePerronLowerCorner R)
            (cSafePerronUpperCorner R)).re -
            rZeroChannelApprox x R)
        atTop
        (𝓝 0) := by
    apply hResidueDiff.congr'
    filter_upwards [hEventuallyRectangleEqResidues] with R hEq
    rw [hEq]
  have hRecover := hRect.sub hDifference
  simpa using hRecover

/-- M9a-1 direct: formule explicite médiane, with the sole remaining safe-boundary
analytic fact explicit at the technical boundary. -/
theorem direct_M9_midpointIdentity_of_remaining
    (hRemaining : PSafePerronRemainingBoundaryVanishes) :
    PM9aMidpointIdentity := by
  intro x hx
  unfold rPsiZeroMidpointChannel
  exact
    (thm_direct_M9_zeroChannelApprox_tendsto_midpoint hRemaining x hx
      (thm_unitBandZeroContribution_vanishes x hx)).limUnder_eq

/-- M9a-2 et égalité totale du canal. -/
theorem direct_M9_psi_eq_of_remaining
    (hRemaining : PSafePerronRemainingBoundaryVanishes) :
    PM9aChannelIdentity :=
  thm_M9a_total_of_midpoint
    (direct_M9_midpointIdentity_of_remaining hRemaining)

/-- Reconstruction complète de l'unique histoire première. -/
theorem direct_M9_primeHistory_eq_of_remaining
    (hRemaining : PSafePerronRemainingBoundaryVanishes) :
    fnReconstructGrammar rPsiZeroChannel =
      rhv2CanonicalGrammar :=
  thm_M9_from_midpointIdentity
    (direct_M9_midpointIdentity_of_remaining hRemaining)

/-! ==========================================================================
Réduction du résidu M9a au SEUL côté encore ouvert (P4a)
============================================================================

`Prime/ExplicitFormula/SafeRemainingBoundary.lean` ferme l'item G du contrat
§4.3 : le résidu à trois côtés du MÊME rectangle sûr est décomposé en
far-left + central sur chaque horizontale, et les quatre pièces déjà fermées
(P4b des deux côtés, P5) sont consommées.  Il ne reste que l'horizontale
centrale `Re s ∈ [-1,2]`. -/

/-- Le résidu à trois côtés se réduit à P4a seul. -/
theorem direct_remainingBoundary_of_central
    (hCentral : ∀ x : ℝ, 1 < x → PSafeCentralHorizontalVanishes x) :
    PSafePerronRemainingBoundaryVanishes :=
  fun x hx => thm_safePerronRemainingBoundary_tendsto_zero x hx (hCentral x hx)

/-- M9a-1 depuis la seule horizontale centrale. -/
theorem direct_M9_midpointIdentity_of_central
    (hCentral : ∀ x : ℝ, 1 < x → PSafeCentralHorizontalVanishes x) :
    PM9aMidpointIdentity :=
  direct_M9_midpointIdentity_of_remaining
    (direct_remainingBoundary_of_central hCentral)

/-- M9a-2 et identité totale du canal, depuis la seule horizontale centrale. -/
theorem direct_M9_psi_eq_of_central
    (hCentral : ∀ x : ℝ, 1 < x → PSafeCentralHorizontalVanishes x) :
    PM9aChannelIdentity :=
  direct_M9_psi_eq_of_remaining (direct_remainingBoundary_of_central hCentral)

/-- Reconstruction de l'unique histoire première, depuis la seule horizontale
centrale. -/
theorem direct_M9_primeHistory_eq_of_central
    (hCentral : ∀ x : ℝ, 1 < x → PSafeCentralHorizontalVanishes x) :
    fnReconstructGrammar rPsiZeroChannel = rhv2CanonicalGrammar :=
  direct_M9_primeHistory_eq_of_remaining
    (direct_remainingBoundary_of_central hCentral)

#check PSafeCentralHorizontalVanishes
#check direct_remainingBoundary_of_central
#check direct_M9_midpointIdentity_of_central
#check direct_M9_psi_eq_of_central
#check direct_M9_primeHistory_eq_of_central
/-! ==========================================================================
E4 — M9-PROV complet puis T2-COMP sur le même passage réel
============================================================================

V3 has one scientific arrow here:
`PCanonicalPrimeHistoryPreservesEveryZeroPassage`.
Order, neighbourhood and nullity are projections of that same preservation
theorem, not external terminal arguments.
-/

namespace DirectCanonicalProducerRoute

variable (P : TCanonicalStateProducer)
variable (hT1 : P.PT1)

include hT1 in
private theorem directOperatorT1 :
    P.toOperator.PCanonicalT1 :=
  (P.PT1_iff_toOperator_PCanonicalT1).mp hT1

/-- M9-PROV transport half: reconstruction returns the same member's C3 at the
same member's canonical rank. -/
theorem direct_M9_memberPlace_reconstructed
    (hChannel : PM9aChannelIdentity)
    (z : TUpperNonTrivialZetaZero) :
    (fnReconstructGrammar rPsiZeroChannel).primeAt (P.c3Rank hT1 z) =
      P.c3 hT1 z := by
  simpa [TCanonicalStateProducer.localization,
    TMemberLocalization.c3Rank, TMemberLocalization.c3,
    TCanonicalStateProducer.c3Rank, TCanonicalStateProducer.c3] using
    thm_M9PROV_place_is_reconstructed
      hChannel (P.localization hT1 z)

/-- Passage localization is literally localization of the same `E`. -/
abbrev directPassageLocalization
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    TZeroPassageLocalization :=
  P.passageLocalization hT1 E hEarlier hLater

theorem directPassageLocalization_passage
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    (P.passageLocalization hT1 E hEarlier hLater).passage = E :=
  P.passageLocalization_passage hT1 E hEarlier hLater

/-- The exact V3 parent: the unique canonical prime history preserves every
genuine zero passage member-sensitively. -/
abbrev PDirectPrimeHistoryPreservesEveryZeroPassage : Prop :=
  PCanonicalPrimeHistoryPreservesEveryZeroPassage
    P.toOperator (directOperatorT1 P hT1)

variable
  (hPreserves : PDirectPrimeHistoryPreservesEveryZeroPassage P hT1)

include hPreserves in
/-- T2-COMP: full rigidity of exactly `E`, produced from the one preservation
parent; no hOrder/hNeighbourhood/hNullity is exposed. -/
noncomputable def directMemberSensitivePrimeEvent
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    TPassageRigidities
      (fnCentralPrimeOfZetaZero
        P.toOperator (directOperatorT1 P hT1))
      E hEarlier hLater :=
  fnRigidityFamilyOfPassagePreservation
    P.toOperator (directOperatorT1 P hT1) hPreserves
    E hEarlier hLater

include hPreserves in
/-- The two canonical prime endpoints of the same passage are successive. -/
theorem direct_passage_C3_successive
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    ∃ rank : ℕ,
      fnCentralPrimeOfZetaZero
          P.toOperator (directOperatorT1 P hT1)
          (tUpperPassageEarlier E hEarlier) =
        fnPrimeAtRank rank ∧
      fnCentralPrimeOfZetaZero
          P.toOperator (directOperatorT1 P hT1)
          (tUpperPassageLater E hLater) =
        fnPrimeSuccessor rank :=
  (directMemberSensitivePrimeEvent P hT1 hPreserves
    E hEarlier hLater).transition_successive

include hPreserves in
/-- Hence the endpoint primes of the SAME passage are distinct. -/
theorem direct_passage_C3_distinct
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    fnCentralPrimeOfZetaZero
        P.toOperator (directOperatorT1 P hT1)
        (tUpperPassageEarlier E hEarlier) ≠
      fnCentralPrimeOfZetaZero
        P.toOperator (directOperatorT1 P hT1)
        (tUpperPassageLater E hLater) :=
  (directMemberSensitivePrimeEvent P hT1 hPreserves
    E hEarlier hLater).transported_edge_nonnull

include hT1 hPreserves in
/-- The SAME genuine zero passage is non-null. -/
theorem direct_passage_nonNull
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    PZeroPassageRelationNonNull E := by
  intro hNull
  have R :=
    directMemberSensitivePrimeEvent P hT1 hPreserves E hEarlier hLater
  exact R.transported_edge_nonnull (R.nullityPreserved hNull)

include hT1 hPreserves in
/-- Therefore its ordered zero-height gap is strictly positive. -/
theorem direct_passage_zeroGap_positive
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    0 < rZeroHeightGap E :=
  (directMemberSensitivePrimeEvent P hT1 hPreserves
    E hEarlier hLater).zeroHeightGap_positive

/-! ==========================================================================
Contradiction terminale — exactly the SAME OFF passage
============================================================================ -/

include hT1 hPreserves in
/-- Genuine OFF is impossible because FiberOrder produces a real null passage
and the general same-passage preservation theorem gives that exact passage a
strictly positive gap. -/
theorem direct_offUpperZero_impossible
    (zOff : TOffCriticalLineUpperZero) : False :=
  thm_offPassage_rigidities_contradiction
    (fnCentralPrimeOfZetaZero
      P.toOperator (directOperatorT1 P hT1))
    (fun E hEarlier hLater =>
      directMemberSensitivePrimeEvent
        P hT1 hPreserves E hEarlier hLater)
    zOff

include hT1 hPreserves in
/-- Every genuine upper nontrivial zero is central. -/
theorem direct_allUpperCentral
    (z : TUpperNonTrivialZetaZero) :
    rZeroRadialPosition z.1 = 1 / 2 :=
  allUpperOnCriticalLine_of_rigidities
    (fnCentralPrimeOfZetaZero
      P.toOperator (directOperatorT1 P hT1))
    (fun E hEarlier hLater =>
      directMemberSensitivePrimeEvent
        P hT1 hPreserves E hEarlier hLater)
    z

include hT1 hPreserves in
/-- Honest terminal composition on the exact V3 parent.  A future closed
`RiemannHypothesis_proved` must supply `P`, `hT1`, M9 and `hPreserves`
as concrete upstream theorems; it may not receive them as scientific inputs. -/
theorem RiemannHypothesis_of_canonicalGeometry :
    RiemannHypothesis :=
  thm_riemannHypothesis_of_semanticPassagePreservation
    P.toOperator (directOperatorT1 P hT1) hPreserves

#check PSafePerronRemainingBoundaryVanishes
#check direct_M9_midpointIdentity_of_remaining
#check direct_M9_psi_eq_of_remaining
#check direct_M9_primeHistory_eq_of_remaining
#check DirectCanonicalProducerRoute.direct_M9_memberPlace_reconstructed
#check DirectCanonicalProducerRoute.directPassageLocalization_passage
#check DirectCanonicalProducerRoute.PDirectPrimeHistoryPreservesEveryZeroPassage
#check DirectCanonicalProducerRoute.directMemberSensitivePrimeEvent
#check DirectCanonicalProducerRoute.direct_passage_C3_successive
#check DirectCanonicalProducerRoute.direct_passage_C3_distinct
#check DirectCanonicalProducerRoute.direct_passage_nonNull
#check DirectCanonicalProducerRoute.direct_passage_zeroGap_positive
#check DirectCanonicalProducerRoute.direct_offUpperZero_impossible
#check DirectCanonicalProducerRoute.RiemannHypothesis_of_canonicalGeometry


end DirectCanonicalProducerRoute


end RHV2Fresh
