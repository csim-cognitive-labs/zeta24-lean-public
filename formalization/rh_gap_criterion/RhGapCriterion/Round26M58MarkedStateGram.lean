/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26M58MarkedStateEnergy

/-!
# Tour 10E — factorisation de Gram réduite de l'énergie d'état marqué

## Objet sémantique réalisé

La **grammaire des paires d'incréments** : l'énergie de ligne écrite comme forme quadratique
sur les incréments de l'état marqué.

## Contenu

* `quadraticRemainder_eq_gram_Ico` : identité générique reliant, DANS LES DEUX SENS, la somme
  pondérée des carrés de sommes partielles et la forme quadratique de noyau
  `∑_{j ∈ Ico (max k l + 1) r} w j` ;
* factorisation de Gram **augmentée** puis **réduite** (l'incrément terminal est invisible :
  `gram_linear_drops_terminal`, `gram_quadratic_drops_terminal`) ;
* `rowActiveEnergy_reducedGram_closedFormKernel` : le noyau réduit sous forme FERMÉE
```text
  K(k,l) = 1 / scaleSubBreak U i (max k l + 1)
             − 1 / scaleSubBreak U i (rowActiveStop U i)
```
* `reducedGram_of_any_state` : la factorisation ne dépend d'aucune propriété arithmétique ;
* version centrée via `shiftedCellState`, et `globalCenteredEnergy_reducedGram_factorization`.

## DISTINCTIONS OBLIGATOIRES

```text
PSD  ≠  coercivité uniforme  ≠  majoration supérieure.
```

Le noyau ne dépend de `(k,l)` que par `max k l`, et il est positif et antitone en cet indice.
C'est EXACTEMENT la structure du Tour 10A : `quadraticRemainder_eq_gram_Ico` **est**
l'effondrement par indice maximal, lu dans l'autre sens. La forme est donc semi-définie
positive (elle est une somme pondérée positive de carrés de sommes partielles), mais cela ne
fournit NI coercivité uniforme NI aucune majoration supérieure.

## Provenance et discipline

Contenu **DÉPLACÉ** (non dupliqué) depuis `Round26B4TerminalArithmeticClosurePrototype.lean`,
qui n'était pas dans le graphe racine. Le prototype importe désormais ce module ; aucune
définition n'est dupliquée, aucun objet canonique n'est réimplémenté.

Inconditionnel sauf mention explicite d'hypothèse dans la signature. Zéro `sorry`, zéro
`admit`, aucun nouvel axiome.
-/

noncomputable section

open Finset Filter Complex Asymptotics MeasureTheory
open scoped BigOperators Topology

namespace RhGap

/-! ## §21 — obligation B4 steps 3-5: augmented state, cumulative operator, and the complete
Gram/Fubini factorization (master §20.3-§20.4).

**Step 3 (augmented state vector), representation decision.** No dedicated vector type
(`Fin n → ℝ` or similar) is introduced: per the principal's recommendation, a padding-free
`Fin n → ℝ` encoding would require proving all padding entries are provably zero for no
arithmetic gain, whereas the pair `(cellAffineState U i (rowActiveStart U i),
(rowLocalIncrement U i k)_{k ∈ Ico (rowActiveStart U i) (rowActiveStop U i)})` — the initial
marked state plus the exact active increments — is already the lightest faithful
representation, and is exactly what every theorem below consumes: no dimension is fixed, empty
and singleton rows are handled by `Finset.Ico` being empty/singleton with no special case.

**Step 4 (augmented triangular cumulative operator).** The operator sending the augmented
vector to `cellAffineState U i j` is already compiled exactly as
`cellAffineState_eq_initial_plus_active_increments`; it is invoked directly below and is not
reproved.

**Step 5 (complete Gram factorization).** The route is: (a) an `Ico`-indexed version of the
already-compiled `sum_weight_mul_partial_sum_eq_tail_bilinear`/`row_energy_expansion` (identical
proof technique, shifted base point `q` instead of `0`); (b) a genuine Fubini/indicator swap on
the resulting quadratic remainder, turning `Σ_j w(j)(Σ_{k<j} inc k)²` into the double sum with
kernel `K(k,l) = T(max k l)`, `T(m) := Σ_{j>m} w(j)`; (c) specialization to the row's true active
support via `cellAffineState_eq_initial_plus_active_increments`; (d) a sum over `i` linking back
to the canonical global recomposition proved in §20. Pure algebra throughout: no absolute value,
no Cauchy-Schwarz, no polarization, no estimate — exactly as required (master §20.4: the Gram
factorization is a necessary identity, not a bound). The closed forms for `Wtot` and `T(k)`
required by the master plan are already available unconditionally as
`rowActiveSupport_totalTailWeight_eq` (`Wtot`) and `rowActiveTailWeight_telescopes` (`T(k)`, at
arbitrary bounds `q ≤ r`); they are not reproved here, only invoked implicitly through the
generic `Ico` sum manipulation (the Gram identity below exposes the tail sums
`Σ_{j∈Ico(k+1) r} w j` directly in closed algebraic position; feeding
`rowActiveTailWeight_telescopes` into them recovers the `T(k)` closed form on demand). -/

/-- **`Ico` version of `sum_weight_mul_partial_sum_eq_tail_bilinear`.** Same proof technique
(induction via `Finset.sum_Ico_succ_top`), shifted to start at an arbitrary `q ≤ r` instead of
`0`. -/
theorem sum_weight_mul_partial_sum_eq_tail_bilinear_Ico
    (w inc : ℕ → ℝ) (q r : ℕ) (hqr : q ≤ r) :
    ∑ j ∈ Finset.Ico q r, w j * (∑ k ∈ Finset.Ico q j, inc k)
      = ∑ k ∈ Finset.Ico q r, inc k * (∑ j ∈ Finset.Ico (k + 1) r, w j) := by
  induction r, hqr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    rw [Finset.sum_Ico_succ_top hr, ih, Finset.sum_Ico_succ_top hr]
    have hrw : ∀ k ∈ Finset.Ico q r,
        inc k * (∑ j ∈ Finset.Ico (k + 1) (r + 1), w j)
          = inc k * (∑ j ∈ Finset.Ico (k + 1) r, w j) + inc k * w r := by
      intro k hk
      have hkr : k + 1 ≤ r := (Finset.mem_Ico.mp hk).2
      rw [Finset.sum_Ico_succ_top hkr]
      ring
    rw [Finset.sum_congr rfl hrw, Finset.sum_add_distrib]
    have hz : (∑ j ∈ Finset.Ico (r + 1) (r + 1), w j) = 0 := by simp
    rw [hz]
    have hM0 : inc r * (0 : ℝ) = 0 := by ring
    have hSM : (∑ k ∈ Finset.Ico q r, inc k * w r) = (∑ k ∈ Finset.Ico q r, inc k) * w r := by
      rw [Finset.sum_mul]
    rw [hM0, add_zero, hSM]
    ring

/-- **`Ico` version of `row_energy_expansion`.** Same statement/proof shifted to `Ico q r`. -/
theorem row_energy_expansion_Ico
    (w inc : ℕ → ℝ) (s0 : ℝ) (q r : ℕ) (hqr : q ≤ r) (state : ℕ → ℝ)
    (hstate : ∀ j ∈ Finset.Ico q r, state j = s0 + ∑ k ∈ Finset.Ico q j, inc k) :
    ∑ j ∈ Finset.Ico q r, w j * (state j) ^ 2
      = s0 ^ 2 * (∑ j ∈ Finset.Ico q r, w j)
        + 2 * s0 * (∑ k ∈ Finset.Ico q r, inc k * (∑ j ∈ Finset.Ico (k + 1) r, w j))
        + ∑ j ∈ Finset.Ico q r, w j * (∑ k ∈ Finset.Ico q j, inc k) ^ 2 := by
  have hexpand : ∀ j ∈ Finset.Ico q r,
      w j * (state j) ^ 2
        = w j * s0 ^ 2
          + 2 * s0 * (w j * (∑ k ∈ Finset.Ico q j, inc k))
          + w j * (∑ k ∈ Finset.Ico q j, inc k) ^ 2 := by
    intro j hj
    rw [hstate j hj]; ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum,
    ← sum_weight_mul_partial_sum_eq_tail_bilinear_Ico w inc q r hqr]
  ring

/-- **The core Gram/Fubini identity.** The quadratic remainder of the row energy expands exactly
into the double sum with kernel `K(k,l) = T(max k l)`, `T(m) := Σ_{j ∈ Ico (m+1) r} w j`. Proved
by turning each partial sum `Σ_{k∈Ico q j} inc k` into a full-range indicator sum
`Σ_{k∈Ico q r} (if k<j then inc k else 0)` (`Finset.sum_filter`), expanding the square via
`Finset.sum_mul_sum`, then swapping the resulting triple sum `Σ_j Σ_k Σ_l` to `Σ_k Σ_l Σ_j` via
`Finset.sum_comm_cycle` (twice), and finally collapsing the innermost indicator sum over `j` back
to `Finset.Ico (max k l + 1) r` via `Finset.sum_filter`. No estimate anywhere. -/
theorem quadraticRemainder_eq_gram_Ico
    (w inc : ℕ → ℝ) (q r : ℕ) :
    ∑ j ∈ Finset.Ico q r, w j * (∑ k ∈ Finset.Ico q j, inc k) ^ 2
      = ∑ k ∈ Finset.Ico q r, ∑ l ∈ Finset.Ico q r,
          inc k * inc l * (∑ j ∈ Finset.Ico (max k l + 1) r, w j) := by
  have hfilter : ∀ j ∈ Finset.Ico q r,
      ∑ k ∈ Finset.Ico q j, inc k = ∑ k ∈ Finset.Ico q r, if k < j then inc k else 0 := by
    intro j hj
    obtain ⟨hqj, hjr⟩ := Finset.mem_Ico.mp hj
    have heq : Finset.Ico q j = (Finset.Ico q r).filter (fun k => k < j) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_filter]
      omega
    rw [heq, Finset.sum_filter]
  have hsq : ∀ j ∈ Finset.Ico q r,
      w j * (∑ k ∈ Finset.Ico q j, inc k) ^ 2
        = ∑ k ∈ Finset.Ico q r, ∑ l ∈ Finset.Ico q r,
            (if max k l < j then w j * inc k * inc l else 0) := by
    intro j hj
    rw [sq, hfilter j hj, Finset.sum_mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hk : k < j <;> by_cases hl : l < j <;>
      simp only [hk, hl, max_lt_iff, if_true, if_false, and_true, and_false] <;> ring
  rw [Finset.sum_congr rfl hsq]
  rw [Finset.sum_comm_cycle, Finset.sum_comm_cycle]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  have hswap : ∑ j ∈ Finset.Ico q r, (if max k l < j then w j * inc k * inc l else 0)
      = inc k * inc l * ∑ j ∈ Finset.Ico q r, (if max k l < j then w j else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : max k l < j <;> simp [h] <;> ring
  rw [hswap]
  congr 1
  obtain ⟨hqk, hkr⟩ := Finset.mem_Ico.mp hk
  obtain ⟨hql, hlr⟩ := Finset.mem_Ico.mp hl
  have heqset : (Finset.Ico q r).filter (fun j => max k l < j) = Finset.Ico (max k l + 1) r := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter, heqset]

/-- **Combined `Ico` Gram identity**, general form: for ANY `state` obeying the shifted Chasles
recursion on `Ico q r`, the weighted energy splits into the affine term, the cumulative-operator
linear term, and the full Gram double sum with kernel `T(max k l)`. Pure composition of
`row_energy_expansion_Ico` with `quadraticRemainder_eq_gram_Ico`. -/
theorem row_energy_expansion_Ico_gram
    (w inc : ℕ → ℝ) (s0 : ℝ) (q r : ℕ) (hqr : q ≤ r) (state : ℕ → ℝ)
    (hstate : ∀ j ∈ Finset.Ico q r, state j = s0 + ∑ k ∈ Finset.Ico q j, inc k) :
    ∑ j ∈ Finset.Ico q r, w j * (state j) ^ 2
      = s0 ^ 2 * (∑ j ∈ Finset.Ico q r, w j)
        + 2 * s0 * (∑ k ∈ Finset.Ico q r, inc k * (∑ j ∈ Finset.Ico (k + 1) r, w j))
        + ∑ k ∈ Finset.Ico q r, ∑ l ∈ Finset.Ico q r,
            inc k * inc l * (∑ j ∈ Finset.Ico (max k l + 1) r, w j) := by
  rw [row_energy_expansion_Ico w inc s0 q r hqr state hstate,
    quadraticRemainder_eq_gram_Ico w inc q r]

/-- **`AUGMENTED_GRAM_FACTORIZATION_PROVED`: row-level augmented Gram factorization on the true
active support.** Specializes the general `Ico` Gram identity to `q = rowActiveStart U i`,
`r = rowActiveStop U i`, `inc = rowLocalIncrement U i`, `state = cellAffineState U i`, with the
`hstate` hypothesis discharged entirely from the already-compiled
`cellAffineState_eq_initial_plus_active_increments` — no new activity hypothesis anywhere. The
degenerate case (`rowActiveStop U i ≤ rowActiveStart U i`) is handled automatically: every sum
over `Finset.Ico (rowActiveStart U i) (rowActiveStop U i)` collapses to `0 = 0`. -/
theorem rowActiveEnergy_augmentedGram_factorization (U : ℝ) (i : ℕ) :
    ∑ j ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * (cellAffineState U i j) ^ 2
      = (cellAffineState U i (rowActiveStart U i)) ^ 2
          * (∑ j ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
              (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
        + 2 * cellAffineState U i (rowActiveStart U i)
            * (∑ k ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
                rowLocalIncrement U i k
                  * (∑ j ∈ Finset.Ico (k + 1) (rowActiveStop U i),
                      (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))))
        + ∑ k ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
            ∑ l ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
              rowLocalIncrement U i k * rowLocalIncrement U i l
                * (∑ j ∈ Finset.Ico (max k l + 1) (rowActiveStop U i),
                    (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))) := by
  by_cases hqr : rowActiveStart U i ≤ rowActiveStop U i
  · exact row_energy_expansion_Ico_gram
      (fun j => 1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
      (rowLocalIncrement U i) (cellAffineState U i (rowActiveStart U i))
      (rowActiveStart U i) (rowActiveStop U i) hqr (cellAffineState U i)
      (fun j hj =>
        cellAffineState_eq_initial_plus_active_increments
          (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2)
  · have hlt : rowActiveStop U i < rowActiveStart U i := not_le.mp hqr
    have hEmpty : Finset.Ico (rowActiveStart U i) (rowActiveStop U i) = ∅ :=
      Finset.Ico_eq_empty (not_lt.mpr hlt.le)
    simp [hEmpty]

/-- **`GLOBAL_SUM_OVER_i_LINKED_TO_STEP2`: global sum-over-`i` link to the canonical
recomposition.** Summing the row-level Gram factorization over the outer index reproduces the
canonical, unconditional global weighted-state energy at `Horizon = canonicalTHorizon U`
(`globalWeightedStateEnergy_eq_rowActiveSupport_canonical`, §20). Pure composition, no new
estimate. -/
theorem globalWeightedStateEnergy_augmentedGram_factorization (U : ℝ) (HorizonOuter : ℕ) :
    (∑ i ∈ Finset.range HorizonOuter, ∑ j ∈ Finset.range (canonicalTHorizon U),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * (cellAffineState U i j) ^ 2)
      =
    ∑ i ∈ Finset.range HorizonOuter,
      ((cellAffineState U i (rowActiveStart U i)) ^ 2
          * (∑ j ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
              (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
        + 2 * cellAffineState U i (rowActiveStart U i)
            * (∑ k ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
                rowLocalIncrement U i k
                  * (∑ j ∈ Finset.Ico (k + 1) (rowActiveStop U i),
                      (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))))
        + ∑ k ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
            ∑ l ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
              rowLocalIncrement U i k * rowLocalIncrement U i l
                * (∑ j ∈ Finset.Ico (max k l + 1) (rowActiveStop U i),
                    (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))) := by
  rw [globalWeightedStateEnergy_eq_rowActiveSupport_canonical U HorizonOuter]
  exact Finset.sum_congr rfl (fun i _ => rowActiveEnergy_augmentedGram_factorization U i)

/-! **`GRAM_FACTORIZATION_STATUS` (master §20.4, mandatory warning, non-closing).** The kernel
`K(k,l) = T(max k l)` above is exactly `Aᵀ D(w) A` with `A(j,a) = 1[a < j]`, hence automatically
positive semidefinite; this is a structurally necessary identity, not a quantitative gain. No
Cauchy-Schwarz, polarization, or absolute value is used above, and none should be inferred from
this factorization alone: any bound must come from the actual arithmetic constraints on the
increments `rowLocalIncrement U i k`, which are NOT analyzed here (steps 6-10 of the active
order, out of this session's scope). -/

/-! ## §22 — checkpoint 24, targets A + B + C (master §22.4): the augmented representation is
singular (one redundant coordinate, the unused terminal increment `inc(r-1)`); this section
formalizes its removal and produces the REDUCED Gram factorization, then substitutes the closed
tail-mass form so the kernel becomes literally explicit. All three targets are unconditional in
the free variables `w, inc, q, r` (`r = 0` included via `Nat.sub`); no new axiom, no `sorry`. -/

/-- **Target A, part 1 (`TERMINAL_INCREMENT_REDUNDANCY_PROVED`, tail-vanishing lemma).** The
tail mass on `Ico (k+1) r` is exactly `0` whenever `r ≤ k+1` — in particular at `k = r-1`
(any `r`, including `r = 0` where `Ico (k+1) 0` is trivially empty for every `k`). -/
theorem tailWeight_eq_zero_of_ge (w : ℕ → ℝ) {k r : ℕ} (h : r ≤ k + 1) :
    ∑ j ∈ Finset.Ico (k + 1) r, w j = 0 := by
  rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]

/-- **Target A, part 2: the linear Gram term ignores the terminal coordinate.** Dropping the
top index `r-1` from the summation range over `k` does not change the value, since its
contribution `inc(r-1) * (tail mass on Ico(r,r))` is `inc(r-1) * 0 = 0` by
`tailWeight_eq_zero_of_ge`. Holds for every `q, r : ℕ`, including `r = 0` (`Nat.sub` gives
`r - 1 = 0`, both ranges collapse to the same empty set) and the singleton case `r = q+1`. -/
theorem gram_linear_drops_terminal (w inc : ℕ → ℝ) (q r : ℕ) :
    ∑ k ∈ Finset.Ico q r, inc k * (∑ j ∈ Finset.Ico (k + 1) r, w j)
      = ∑ k ∈ Finset.Ico q (r - 1), inc k * (∑ j ∈ Finset.Ico (k + 1) r, w j) := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr; simp
  refine (Finset.sum_subset ?_ ?_).symm
  · intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
    exact Finset.mem_Ico.mpr ⟨h1, by omega⟩
  · intro k hk hknot
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
    have hkeq : k = r - 1 := by
      by_contra hne
      exact hknot (Finset.mem_Ico.mpr ⟨h1, by omega⟩)
    rw [tailWeight_eq_zero_of_ge w (by omega : r ≤ k + 1)]
    ring

/-- **Target A, part 3: the quadratic Gram term ignores the terminal coordinate in BOTH
indices.** Same phenomenon as `gram_linear_drops_terminal`, applied once per index: whenever
either `k = r-1` or `l = r-1`, `max k l = r-1`, so the corresponding tail mass
`Σ_{j∈Ico(max k l + 1) r} w j` vanishes by `tailWeight_eq_zero_of_ge`. Unconditional in
`q, r`, `r = 0` included. -/
theorem gram_quadratic_drops_terminal (w inc : ℕ → ℝ) (q r : ℕ) :
    ∑ k ∈ Finset.Ico q r, ∑ l ∈ Finset.Ico q r,
        inc k * inc l * (∑ j ∈ Finset.Ico (max k l + 1) r, w j)
      = ∑ k ∈ Finset.Ico q (r - 1), ∑ l ∈ Finset.Ico q (r - 1),
          inc k * inc l * (∑ j ∈ Finset.Ico (max k l + 1) r, w j) := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr; simp
  have hstep : ∀ k : ℕ,
      ∑ l ∈ Finset.Ico q r, inc k * inc l * (∑ j ∈ Finset.Ico (max k l + 1) r, w j)
        = ∑ l ∈ Finset.Ico q (r - 1), inc k * inc l
            * (∑ j ∈ Finset.Ico (max k l + 1) r, w j) := by
    intro k
    refine (Finset.sum_subset ?_ ?_).symm
    · intro l hl
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hl
      exact Finset.mem_Ico.mpr ⟨h1, by omega⟩
    · intro l hl hlnot
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hl
      have hleq : l = r - 1 := by
        by_contra hne
        exact hlnot (Finset.mem_Ico.mpr ⟨h1, by omega⟩)
      rw [tailWeight_eq_zero_of_ge w (by omega : r ≤ max k l + 1)]
      ring
  rw [Finset.sum_congr rfl (fun k _ => hstep k)]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
    exact Finset.mem_Ico.mpr ⟨h1, by omega⟩
  · intro k hk hknot
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
    have hkeq : k = r - 1 := by
      by_contra hne
      exact hknot (Finset.mem_Ico.mpr ⟨h1, by omega⟩)
    refine Finset.sum_eq_zero ?_
    intro l hl
    rw [tailWeight_eq_zero_of_ge w (by omega : r ≤ max k l + 1)]
    ring

/-- **Target B, part 1 (`REDUCED_GRAM_FACTORIZATION_PROVED`, generic form): the reduced Gram
identity.** Same statement as `row_energy_expansion_Ico_gram`, except the `k`- and
`l`-summation ranges are sharpened from `Ico q r` to `Ico q (r-1)` — the redundant terminal
coordinate `inc(r-1)` is dropped from both the linear and quadratic terms, per targets A.2/A.3.
Unconditional in `q ≤ r`; the affine/weight-mass term `s0^2 * (Σ w)` is untouched, exactly per
master §22 (only the augmented *increment* coordinates are reduced, not the support). -/
theorem row_energy_expansion_Ico_gram_reduced
    (w inc : ℕ → ℝ) (s0 : ℝ) (q r : ℕ) (hqr : q ≤ r) (state : ℕ → ℝ)
    (hstate : ∀ j ∈ Finset.Ico q r, state j = s0 + ∑ k ∈ Finset.Ico q j, inc k) :
    ∑ j ∈ Finset.Ico q r, w j * (state j) ^ 2
      = s0 ^ 2 * (∑ j ∈ Finset.Ico q r, w j)
        + 2 * s0 * (∑ k ∈ Finset.Ico q (r - 1), inc k * (∑ j ∈ Finset.Ico (k + 1) r, w j))
        + ∑ k ∈ Finset.Ico q (r - 1), ∑ l ∈ Finset.Ico q (r - 1),
            inc k * inc l * (∑ j ∈ Finset.Ico (max k l + 1) r, w j) := by
  rw [row_energy_expansion_Ico_gram w inc s0 q r hqr state hstate,
    gram_linear_drops_terminal w inc q r, gram_quadratic_drops_terminal w inc q r]

/-- **Target B, part 2: row-level reduced Gram factorization on the true active support**, no
residual hypothesis, exactly parallel to `rowActiveEnergy_augmentedGram_factorization` but with
the `k, l` ranges sharpened to `Ico (rowActiveStart U i) (rowActiveStop U i - 1)`. The
degenerate case (`rowActiveStop U i ≤ rowActiveStart U i`) is handled automatically: every sum
over the (possibly doubly-empty) support collapses to `0 = 0`. -/
theorem rowActiveEnergy_reducedGram_factorization (U : ℝ) (i : ℕ) :
    ∑ j ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * (cellAffineState U i j) ^ 2
      = (cellAffineState U i (rowActiveStart U i)) ^ 2
          * (∑ j ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
              (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
        + 2 * cellAffineState U i (rowActiveStart U i)
            * (∑ k ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
                rowLocalIncrement U i k
                  * (∑ j ∈ Finset.Ico (k + 1) (rowActiveStop U i),
                      (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))))
        + ∑ k ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
            ∑ l ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
              rowLocalIncrement U i k * rowLocalIncrement U i l
                * (∑ j ∈ Finset.Ico (max k l + 1) (rowActiveStop U i),
                    (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))) := by
  by_cases hqr : rowActiveStart U i ≤ rowActiveStop U i
  · exact row_energy_expansion_Ico_gram_reduced
      (fun j => 1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
      (rowLocalIncrement U i) (cellAffineState U i (rowActiveStart U i))
      (rowActiveStart U i) (rowActiveStop U i) hqr (cellAffineState U i)
      (fun j hj =>
        cellAffineState_eq_initial_plus_active_increments
          (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2)
  · have hlt : rowActiveStop U i < rowActiveStart U i := not_le.mp hqr
    have hEmpty : Finset.Ico (rowActiveStart U i) (rowActiveStop U i) = ∅ :=
      Finset.Ico_eq_empty (not_lt.mpr hlt.le)
    have hEmpty' : Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1) = ∅ :=
      Finset.Ico_eq_empty (by omega)
    simp [hEmpty, hEmpty']

/-- **Target B, part 3: global reduced Gram factorization**, summing the row-level identity
over the outer index, linked back to the canonical global recomposition exactly as
`globalWeightedStateEnergy_augmentedGram_factorization`. -/
theorem globalWeightedStateEnergy_reducedGram_factorization (U : ℝ) (HorizonOuter : ℕ) :
    (∑ i ∈ Finset.range HorizonOuter, ∑ j ∈ Finset.range (canonicalTHorizon U),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * (cellAffineState U i j) ^ 2)
      =
    ∑ i ∈ Finset.range HorizonOuter,
      ((cellAffineState U i (rowActiveStart U i)) ^ 2
          * (∑ j ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
              (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
        + 2 * cellAffineState U i (rowActiveStart U i)
            * (∑ k ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
                rowLocalIncrement U i k
                  * (∑ j ∈ Finset.Ico (k + 1) (rowActiveStop U i),
                      (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))))
        + ∑ k ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
            ∑ l ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
              rowLocalIncrement U i k * rowLocalIncrement U i l
                * (∑ j ∈ Finset.Ico (max k l + 1) (rowActiveStop U i),
                    (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))) := by
  rw [globalWeightedStateEnergy_eq_rowActiveSupport_canonical U HorizonOuter]
  exact Finset.sum_congr rfl (fun i _ => rowActiveEnergy_reducedGram_factorization U i)

/-- **Target C (`TAIL_WEIGHT_CLOSED_FORM_SUBSTITUTED`): the reduced row-level Gram
factorization with the tail masses substituted by their exact telescoped closed form**
(`rowActiveTailWeight_telescopes`), so the kernel becomes literally
`K(a,b) = 1/scaleSubBreak U i (max a b + 1) - 1/scaleSubBreak U i (rowActiveStop U i)`. The
order hypothesis `q ≤ r` required by `rowActiveTailWeight_telescopes` is discharged explicitly
at each site by `omega` from the ambient `Finset.Ico` membership (`k, l < rowActiveStop U i - 1`
⟹ `k+1, max k l + 1 ≤ rowActiveStop U i`, true even across the `Nat.sub` truncation at
`rowActiveStop U i = 0`, where the ranges are empty and the substitution sites are vacuous) —
it is never assumed as a blanket hypothesis. -/
theorem rowActiveEnergy_reducedGram_closedFormKernel (U : ℝ) (i : ℕ) :
    ∑ j ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * (cellAffineState U i j) ^ 2
      = (cellAffineState U i (rowActiveStart U i)) ^ 2
          * (1 / scaleSubBreak U i (rowActiveStart U i)
              - 1 / scaleSubBreak U i (rowActiveStop U i))
        + 2 * cellAffineState U i (rowActiveStart U i)
            * (∑ k ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
                rowLocalIncrement U i k
                  * (1 / scaleSubBreak U i (k + 1) - 1 / scaleSubBreak U i (rowActiveStop U i)))
        + ∑ k ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
            ∑ l ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
              rowLocalIncrement U i k * rowLocalIncrement U i l
                * (1 / scaleSubBreak U i (max k l + 1)
                    - 1 / scaleSubBreak U i (rowActiveStop U i)) := by
  have hL : ∑ k ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
      rowLocalIncrement U i k
        * (∑ j ∈ Finset.Ico (k + 1) (rowActiveStop U i),
            (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
      = ∑ k ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
          rowLocalIncrement U i k
            * (1 / scaleSubBreak U i (k + 1) - 1 / scaleSubBreak U i (rowActiveStop U i)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk2 : k < rowActiveStop U i - 1 := (Finset.mem_Ico.mp hk).2
    have hle : k + 1 ≤ rowActiveStop U i := by omega
    rw [rowActiveTailWeight_telescopes U i hle]
  have hQ : ∑ k ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
      ∑ l ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
        rowLocalIncrement U i k * rowLocalIncrement U i l
          * (∑ j ∈ Finset.Ico (max k l + 1) (rowActiveStop U i),
              (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
      = ∑ k ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
          ∑ l ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
            rowLocalIncrement U i k * rowLocalIncrement U i l
              * (1 / scaleSubBreak U i (max k l + 1)
                  - 1 / scaleSubBreak U i (rowActiveStop U i)) := by
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro l hl
    have hk2 : k < rowActiveStop U i - 1 := (Finset.mem_Ico.mp hk).2
    have hl2 : l < rowActiveStop U i - 1 := (Finset.mem_Ico.mp hl).2
    have hle : max k l + 1 ≤ rowActiveStop U i := by omega
    rw [rowActiveTailWeight_telescopes U i hle]
  rw [rowActiveEnergy_reducedGram_factorization U i, rowActiveSupport_totalTailWeight_eq U i,
    hL, hQ]

/-! ## §22 — the COMPLETE centered square as a weighted SHIFTED-state energy (mission
`Round26B4TerminalArithmeticClosurePrototype`, §12 steps 1-2 of the active order, per
`docs/RH_MASTER_SOLUTION.md` §20.3). Scope reminder (master §9): this is the complete centered
square `d²/w = Σ w·state² + Σ 2·state·drift + Σ drift²/w`, rewritten exactly as `Σ w·shiftedState²`
where `shiftedState = state + drift/w`. It is NOT the full B4 integral (the geometric
contribution `G/w` is untouched) and NOT an RH criterion: pure exact algebra, no inequality
introduced anywhere in this section. -/

/-- **`REDUCED_GRAM_OF_ANY_STATE_PROVED`**: the reduced Gram factorization holds for an
arbitrary state function `f : ℕ → ℝ`, with the increments taken as its own forward difference.
No activity/positivity/Chasles hypothesis survives beyond `q ≤ r`:
`sum_Ico_forward_difference` turns the Chasles recursion into a tautology, so
`row_energy_expansion_Ico_gram_reduced` applies unconditionally to any `f`. -/
theorem reducedGram_of_any_state (w f : ℕ → ℝ) (q r : ℕ) (hqr : q ≤ r) :
    ∑ j ∈ Finset.Ico q r, w j * (f j) ^ 2
      = (f q) ^ 2 * (∑ j ∈ Finset.Ico q r, w j)
        + 2 * (f q) * (∑ k ∈ Finset.Ico q (r - 1),
            (f (k + 1) - f k) * (∑ j ∈ Finset.Ico (k + 1) r, w j))
        + ∑ k ∈ Finset.Ico q (r - 1), ∑ l ∈ Finset.Ico q (r - 1),
            (f (k + 1) - f k) * (f (l + 1) - f l)
              * (∑ j ∈ Finset.Ico (max k l + 1) r, w j) := by
  refine row_energy_expansion_Ico_gram_reduced w (fun k => f (k + 1) - f k) (f q) q r hqr f ?_
  intro j hj
  obtain ⟨hqj, _⟩ := Finset.mem_Ico.mp hj
  have := sum_Ico_forward_difference f hqj
  linarith [this]

/-- **`SHIFTED_STATE_DEFINED`**: the marked state plus the geometric drift divided by the exact
cell weight, reusing `cellAffineState` and `cellStateDrift` verbatim — no reimplementation. At a
degenerate cell (`scaleSubBreak U i j = scaleSubBreak U i (j+1)`) the weight is `0` and division
by `0` returns `0` by Lean's convention, so `shiftedCellState` reduces to `cellAffineState` there;
this convention is never relied upon below (every use site is restricted to the active support,
where the weight is genuinely positive). -/
noncomputable def shiftedCellState (U : ℝ) (i j : ℕ) : ℝ :=
  cellAffineState U i j
    + cellStateDrift (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
        / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))

/-- **`CENTERED_CELL_EQ_WEIGHTED_SHIFTED_SQ_PROVED`**: on an active cell, the complete centered
square `d²/w` equals `w` times the shifted state squared — pure algebraic completion of the
square `(w·x+d)²/w = w·(x+d/w)²` (valid whenever `w ≠ 0`) applied to
`staircaseCellDiscrepancy_eq_weighted_state_add_drift`. -/
theorem centeredCellEnergy_eq_weighted_shiftedState_sq
    {U : ℝ} {i j : ℕ} (hcell : scaleSubBreak U i j < scaleSubBreak U i (j + 1)) :
    staircaseCellDiscrepancy
        (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
        (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
        / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
      = (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
          * (shiftedCellState U i j) ^ 2 := by
  have hspos : (0 : ℝ) < scaleSubBreak U i j :=
    lt_of_lt_of_le (Real.exp_pos U) (le_trans (windowBreak_ge U i) (le_max_left _ _))
  have hw : (0 : ℝ) < 1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1) :=
    cellWeight_pos_of_active hspos hcell
  have gen : ∀ (W x d : ℝ), 0 < W → (W * x + d) ^ 2 / W = W * (x + d / W) ^ 2 := by
    intro W x d hW
    field_simp
  rw [staircaseCellDiscrepancy_eq_weighted_state_add_drift hcell]
  unfold shiftedCellState
  exact gen _ _ _ hw

/-- **Row-level restriction of the complete centered square to the true active support.**
Every `j` in `Ico (rowActiveStart U i) (rowActiveStop U i)` is active
(`row_positive_support_interval` + `scaleSubBreak_weight_pos_iff_step_pos`), so
`centeredCellEnergy_eq_weighted_shiftedState_sq` applies cellwise; outside the support the exact
weight vanishes (`div_zero`), so the unrestricted range sum over `range (canonicalTHorizon U)`
equals the support sum (`Finset.sum_subset`, same technique as
`centeredMeanEnergyRow_eq_rowActiveSupport`). -/
theorem centeredRowEnergy_eq_rowActiveSupport_canonical (U : ℝ) (i : ℕ) :
    ∑ j ∈ Finset.range (canonicalTHorizon U),
        staircaseCellDiscrepancy
            (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
            (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
      =
    ∑ j ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
        staircaseCellDiscrepancy
            (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
            (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) := by
  refine (Finset.sum_subset ?_ ?_).symm
  · intro j hj
    have hj' : j < rowActiveStop U i := (Finset.mem_Ico.mp hj).2
    exact Finset.mem_range.mpr (lt_of_lt_of_le hj' (rowActiveStop_le_canonicalTHorizon U i))
  · intro j _ hjnot
    have hjnot' : j ∉ Finset.Ico (rowActiveStart U i) (rowActiveStop U i) := hjnot
    have hw0 : ¬ 0 < (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) := by
      rw [row_positive_support_interval]; exact hjnot'
    have hwnn : 0 ≤ (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le
        (lt_of_lt_of_le (Real.exp_pos U) (le_trans (windowBreak_ge U i) (le_max_left _ _)))
        (scaleSubBreak_step_nonneg U i j))
    have hw0' : (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) = 0 :=
      le_antisymm (not_lt.mp hw0) hwnn
    rw [hw0', div_zero]

/-- **`CENTERED_ROW_ENERGY_PROVED`**: the complete centered square summed over the true active
support equals the weighted shifted-state energy over the same support — no residual hypothesis
beyond `U`, `i`. -/
theorem centeredRowEnergy_eq_weighted_shiftedState_sq (U : ℝ) (i : ℕ) :
    ∑ j ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
        staircaseCellDiscrepancy
            (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
            (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
      =
    ∑ j ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)) * (shiftedCellState U i j) ^ 2 := by
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hcell : scaleSubBreak U i j < scaleSubBreak U i (j + 1) :=
    (scaleSubBreak_weight_pos_iff_step_pos U i j).mp
      ((row_positive_support_interval U i j).mpr hj)
  exact centeredCellEnergy_eq_weighted_shiftedState_sq hcell

/-- **`FULL_CENTERED_GRAM_WITH_DRIFT_PROVED`, row level, on the true active support**: applies
`reducedGram_of_any_state` to the shifted state via `centeredRowEnergy_eq_weighted_shiftedState_sq`.
The degenerate case (`rowActiveStop U i ≤ rowActiveStart U i`) collapses every sum to `0 = 0`
exactly as in `rowActiveEnergy_reducedGram_factorization`. No hypothesis beyond `U`, `i`. -/
theorem rowActiveEnergy_reducedGram_shiftedState_factorization (U : ℝ) (i : ℕ) :
    ∑ j ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
        staircaseCellDiscrepancy
            (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
            (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
      = (shiftedCellState U i (rowActiveStart U i)) ^ 2
          * (∑ j ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
              (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
        + 2 * shiftedCellState U i (rowActiveStart U i)
            * (∑ k ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
                (shiftedCellState U i (k + 1) - shiftedCellState U i k)
                  * (∑ j ∈ Finset.Ico (k + 1) (rowActiveStop U i),
                      (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))))
        + ∑ k ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
            ∑ l ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
              (shiftedCellState U i (k + 1) - shiftedCellState U i k)
                * (shiftedCellState U i (l + 1) - shiftedCellState U i l)
                * (∑ j ∈ Finset.Ico (max k l + 1) (rowActiveStop U i),
                    (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))) := by
  by_cases hqr : rowActiveStart U i ≤ rowActiveStop U i
  · rw [centeredRowEnergy_eq_weighted_shiftedState_sq]
    exact reducedGram_of_any_state
      (fun j => 1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
      (shiftedCellState U i) (rowActiveStart U i) (rowActiveStop U i) hqr
  · have hlt : rowActiveStop U i < rowActiveStart U i := not_le.mp hqr
    have hEmpty : Finset.Ico (rowActiveStart U i) (rowActiveStop U i) = ∅ :=
      Finset.Ico_eq_empty (not_lt.mpr hlt.le)
    have hEmpty' : Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1) = ∅ :=
      Finset.Ico_eq_empty (by omega)
    simp [hEmpty, hEmpty']

/-- **`centeredRowEnergy_reducedGram_factorization`**: the row-level reduced Gram factorization
of the complete centered square, stated over the unrestricted canonical inner range (matching
the shape of `centeredMeanEnergyRow_eq_rowActiveSupport_canonical` /
`rowActiveEnergy_reducedGram_factorization`), obtained by folding in the exact-support
restriction. No hypothesis beyond `U`, `i`. -/
theorem centeredRowEnergy_reducedGram_factorization (U : ℝ) (i : ℕ) :
    ∑ j ∈ Finset.range (canonicalTHorizon U),
        staircaseCellDiscrepancy
            (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
            (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
      = (shiftedCellState U i (rowActiveStart U i)) ^ 2
          * (∑ j ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
              (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
        + 2 * shiftedCellState U i (rowActiveStart U i)
            * (∑ k ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
                (shiftedCellState U i (k + 1) - shiftedCellState U i k)
                  * (∑ j ∈ Finset.Ico (k + 1) (rowActiveStop U i),
                      (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))))
        + ∑ k ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
            ∑ l ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
              (shiftedCellState U i (k + 1) - shiftedCellState U i k)
                * (shiftedCellState U i (l + 1) - shiftedCellState U i l)
                * (∑ j ∈ Finset.Ico (max k l + 1) (rowActiveStop U i),
                    (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))) := by
  rw [centeredRowEnergy_eq_rowActiveSupport_canonical]
  exact rowActiveEnergy_reducedGram_shiftedState_factorization U i

/-- **`GLOBAL_CENTERED_RECOMPOSITION_PROVED`**: summing the row-level reduced Gram factorization
of the complete centered square over the outer row index, exactly on the model of
`globalWeightedStateEnergy_reducedGram_factorization`. No hypothesis beyond `U`, `HorizonOuter`. -/
theorem globalCenteredEnergy_reducedGram_factorization (U : ℝ) (HorizonOuter : ℕ) :
    (∑ i ∈ Finset.range HorizonOuter, ∑ j ∈ Finset.range (canonicalTHorizon U),
        staircaseCellDiscrepancy
            (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
            (thetaScaleFourCellConstant (i + 1) (j + 1)) ^ 2
          / (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
      =
    ∑ i ∈ Finset.range HorizonOuter,
      ((shiftedCellState U i (rowActiveStart U i)) ^ 2
          * (∑ j ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i),
              (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))
        + 2 * shiftedCellState U i (rowActiveStart U i)
            * (∑ k ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
                (shiftedCellState U i (k + 1) - shiftedCellState U i k)
                  * (∑ j ∈ Finset.Ico (k + 1) (rowActiveStop U i),
                      (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))))
        + ∑ k ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
            ∑ l ∈ Finset.Ico (rowActiveStart U i) (rowActiveStop U i - 1),
              (shiftedCellState U i (k + 1) - shiftedCellState U i k)
                * (shiftedCellState U i (l + 1) - shiftedCellState U i l)
                * (∑ j ∈ Finset.Ico (max k l + 1) (rowActiveStop U i),
                    (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1)))) :=
  Finset.sum_congr rfl (fun i _ => centeredRowEnergy_reducedGram_factorization U i)
end RhGap

/-!
## Audit d'axiomes — Tour 10E
-/

#print axioms RhGap.quadraticRemainder_eq_gram_Ico
#print axioms RhGap.row_energy_expansion_Ico_gram
#print axioms RhGap.rowActiveEnergy_augmentedGram_factorization
#print axioms RhGap.gram_linear_drops_terminal
#print axioms RhGap.gram_quadratic_drops_terminal
#print axioms RhGap.rowActiveEnergy_reducedGram_factorization
#print axioms RhGap.globalWeightedStateEnergy_reducedGram_factorization
#print axioms RhGap.rowActiveEnergy_reducedGram_closedFormKernel
#print axioms RhGap.reducedGram_of_any_state
#print axioms RhGap.globalCenteredEnergy_reducedGram_factorization
