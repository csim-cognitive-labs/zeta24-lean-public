/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.PrimeZeroIntertwining

/-!
# Tour 23 (nouvelle stratégie) — reconstruction exacte zéros–premiers–gaps

Formalisation de la chaîne aval `Π → π → p_n → g_n` du document maître
(`docs/Strategie_Fondatrice_Recherche_RH.md`, §G/§I.1), théorèmes 23-A, 23-C,
23-D, 23-E, et wrapper 23-F. Dossier mathématique préalable :
`validation/p4_autoresearch_prime/rh_resolution_progression/stage31_round23_math_dossier.md`.

Prouvé ici (identités et inversions EXACTES, aucun squelette conditionnel) :

- **23-A** : la fonction pondérée de Riemann tronquée `PiWeighted x M` a un
  support fini prouvé (`piReal_rpow_eq_zero_of_log_lt`) et est STABLE en la
  troncature (`PiWeighted_truncation_stable`).
- **23-C** : l'inversion de Möbius EXACTE
  `Σ_{m≤M} (μ(m)/m)·PiWeighted(x^{1/m}, M) = π(x)` pour tout réel `x ≥ 1` et
  toute troncature admissible — c'est le maillon `Π → π` de la chaîne, prouvé
  pour les VRAIS objets (pas un schéma abstrait).
- **23-D** : l'inversion exacte de la fonction de comptage :
  `min{m : π(m) = n+1} = p_n` (`posOfCount_piCount_eq_p`), et la fidélité :
  toute fonction de comptage ÉGALE à `π` sur ℕ reconstruit toutes les
  positions (`reconstruction_positions_of_counting_eq`).
- **23-E** : la même hypothèse reconstruit tous les écarts
  (`reconstruction_gaps_of_counting_eq`, `= gnat n` du programme).
- **23-F** (wrapper) : le produit d'Euler détermine `ζ` sur `Re s > 1`
  (`primes_determine_zeta_in_halfplane`, Mathlib
  `riemannZeta_eulerProduct_tprod` — théorème externe E formalisé).

NON prouvé ici, bloqueurs exacts (aucun code, aucun squelette, §I.1) :

- **23-B** (formule explicite quantitative `Π_𝒵 = Π` avec reste) : la formule
  de Riemann–von Mangoldt n'existe pas dans Mathlib 4.31 (inventaire vérifié) ;
  `ROUND22_REMAINDER_BOUND_LEAN_FORMALIZED` reste `false`.
- **23-F** (moitié amont) : unicité du prolongement + multiensemble des zéros
  avec multiplicités.
- **23-G** : composition du diagramme — bloquée par 23-B ; la RÉDUCTION est
  prouvée : toute la chaîne aval de `Π_𝒵` est maintenant formalisée.

`rh_claimed = false`. Aucun drapeau RH ne bouge.
-/

open Finset BigOperators ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RhGap

/-! ## Définitions (dossier §1, correspondance §18) -/

/-- Nombre de premiers `≤ m` : `π(m) = Nat.count Nat.Prime (m+1)`. -/
def piCount (m : ℕ) : ℕ := Nat.count Nat.Prime (m + 1)

/-- Version réelle de la fonction de comptage : `π(x) = π(⌊x⌋)`. -/
noncomputable def piReal (x : ℝ) : ℝ := (piCount ⌊x⌋₊ : ℝ)

/-- Fonction pondérée de Riemann tronquée :
`Π(x, M) = Σ_{m=1}^{M} (1/m)·π(x^{1/m})`. -/
noncomputable def PiWeighted (x : ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, (1 / (m : ℝ)) * piReal (x ^ (1 / (m : ℝ) : ℝ))

/-- Position reconstruite depuis une fonction de comptage :
`p_n^c = min{m : c(m) = n+1}` (indexation `p_0 = 2`). -/
noncomputable def posOfCount (c : ℕ → ℕ) (n : ℕ) : ℕ := sInf {m : ℕ | c m = n + 1}

/-! ## 23-A — support fini et stabilité de troncature -/

/-- Aucun premier n'est `< 2` : `piCount m = 0` pour `m ≤ 1`. -/
theorem piCount_le_one {m : ℕ} (hm : m ≤ 1) : piCount m = 0 := by
  unfold piCount
  have h2 : m + 1 ≤ 2 := by omega
  have hmono := Nat.count_monotone Nat.Prime h2
  have hzero : Nat.count Nat.Prime 2 = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.count_succ, Nat.count_succ]
    simp [Nat.not_prime_one, Nat.not_prime_zero, Nat.count_zero]
  omega

/-- **23-A, support (vérifié machine).** Pour `x ≥ 1` et `m > log₂⌊x⌋₊`,
`x^{1/m} < 2` donc `π(x^{1/m}) = 0` : la fonction pondérée est une somme
FINIE, conformément à la convention exacte du dossier. -/
theorem piReal_rpow_eq_zero_of_log_lt {x : ℝ} (hx : 1 ≤ x) {m : ℕ}
    (hm : Nat.log 2 ⌊x⌋₊ < m) :
    piReal (x ^ (1 / (m : ℝ) : ℝ)) = 0 := by
  have hm1 : 1 ≤ m := by omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  -- x < 2^m
  have hfloor : ⌊x⌋₊ < 2 ^ m := by
    calc ⌊x⌋₊ < 2 ^ (Nat.log 2 ⌊x⌋₊ + 1) :=
          Nat.lt_pow_succ_log_self (by norm_num) _
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hxlt : x < (2 : ℝ) ^ (m : ℕ) := by
    have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ ((2 : ℕ) ^ m : ℕ) := by exact_mod_cast hfloor
    calc x < (⌊x⌋₊ : ℝ) + 1 := h1
      _ ≤ ((2 : ℕ) ^ m : ℕ) := h2
      _ = (2 : ℝ) ^ (m : ℕ) := by push_cast; ring
  -- x^{1/m} < 2
  have hx0 : (0 : ℝ) ≤ x := le_trans zero_le_one hx
  have hrpow : x ^ (1 / (m : ℝ) : ℝ) < 2 := by
    have hlt : x ^ (1 / (m : ℝ) : ℝ) < ((2 : ℝ) ^ (m : ℕ)) ^ (1 / (m : ℝ) : ℝ) := by
      apply Real.rpow_lt_rpow hx0 _ (by positivity)
      exact_mod_cast hxlt
    have hcomp : ((2 : ℝ) ^ (m : ℕ)) ^ (1 / (m : ℝ) : ℝ) = 2 := by
      rw [← Real.rpow_natCast 2 m, ← Real.rpow_mul (by norm_num)]
      rw [mul_one_div, div_self (ne_of_gt hmpos), Real.rpow_one]
    rwa [hcomp] at hlt
  -- floor ≤ 1, count = 0
  have hfloor1 : ⌊x ^ (1 / (m : ℝ) : ℝ)⌋₊ ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have h2le : (2 : ℕ) ≤ ⌊x ^ (1 / (m : ℝ) : ℝ)⌋₊ := hcon
    have := Nat.floor_le (by positivity : (0:ℝ) ≤ x ^ (1 / (m : ℝ) : ℝ))
    have h2r : (2 : ℝ) ≤ x ^ (1 / (m : ℝ) : ℝ) := by
      calc (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
        _ ≤ (⌊x ^ (1 / (m : ℝ) : ℝ)⌋₊ : ℝ) := by exact_mod_cast h2le
        _ ≤ x ^ (1 / (m : ℝ) : ℝ) := this
    linarith
  unfold piReal
  rw [piCount_le_one hfloor1]
  norm_num

/-- **23-A, stabilité de troncature (vérifié machine).** Deux troncatures
au-delà de `log₂⌊x⌋₊` donnent la MÊME valeur : `PiWeighted x M` ne dépend pas
du choix de `M ≥ log₂⌊x⌋₊` — la fonction pondérée est bien définie. -/
theorem PiWeighted_truncation_stable {x : ℝ} (hx : 1 ≤ x) {M M' : ℕ}
    (hM : Nat.log 2 ⌊x⌋₊ ≤ M) (hMM' : M ≤ M') :
    PiWeighted x M' = PiWeighted x M := by
  unfold PiWeighted
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hMM')]
  intro m hm hnot
  have hmM : Nat.log 2 ⌊x⌋₊ < m := by
    simp only [Finset.mem_Icc] at hm hnot
    omega
  rw [piReal_rpow_eq_zero_of_log_lt hx hmM, mul_zero]

/-! ## 23-C — inversion de Möbius exacte pour les vrais objets -/

/-- Composition exacte des puissances réelles : `(x^{1/m})^{1/k} = x^{1/(mk)}`. -/
theorem rpow_one_div_mul {x : ℝ} (hx : 0 ≤ x) (m k : ℕ) :
    (x ^ (1 / (m : ℝ) : ℝ)) ^ (1 / (k : ℝ) : ℝ)
      = x ^ (1 / ((m * k : ℕ) : ℝ) : ℝ) := by
  rw [← Real.rpow_mul hx]
  congr 1
  push_cast
  rw [div_mul_div_comm, one_mul]

/-- Noyau de Möbius : `Σ_{d ∣ N} μ(d) = [N = 1]` (dérivé de
`ArithmeticFunction.moebius_mul_coe_zeta` via `coe_mul_zeta_apply`). -/
theorem sum_divisors_moebius_eq_ite (N : ℕ) :
    ∑ d ∈ N.divisors, (μ d : ℝ) = if N = 1 then 1 else 0 := by
  have h : ∑ d ∈ N.divisors, (μ d : ℤ) = if N = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  calc ∑ d ∈ N.divisors, (μ d : ℝ)
      = ((∑ d ∈ N.divisors, μ d : ℤ) : ℝ) := by push_cast; rfl
    _ = _ := by rw [h]; split_ifs <;> norm_num

/-- **23-C — inversion de Möbius EXACTE (Tour 23, vérifié machine).** Pour tout
réel `x ≥ 1` et toute troncature `M ≥ log₂⌊x⌋₊` avec `1 ≤ M` :
`Σ_{m=1}^{M} (μ(m)/m) · Π(x^{1/m}, M) = π(x)`.
C'est le maillon `Π → π` de la chaîne de reconstruction, prouvé pour les VRAIS
objets (fonction de comptage réelle, puissances réelles, support fini prouvé) :
appliqué à `Π_𝒵` dès que 23-B fournira `Π_𝒵 = Π`, il rend `π_𝒵 = π`. -/
theorem pi_from_PiWeighted_moebius {x : ℝ} (hx : 1 ≤ x) {M : ℕ}
    (hM : Nat.log 2 ⌊x⌋₊ ≤ M) (hM1 : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, ((μ m : ℝ) / m) * PiWeighted (x ^ (1 / (m : ℝ) : ℝ)) M
      = piReal x := by
  have hx0 : (0 : ℝ) ≤ x := le_trans zero_le_one hx
  -- F(j) := piReal (x^{1/j}) ; support : F(j) = 0 pour j > M
  set F : ℕ → ℝ := fun j => piReal (x ^ (1 / (j : ℝ) : ℝ)) with hF
  have hsupp : ∀ j, M < j → F j = 0 := fun j hj =>
    piReal_rpow_eq_zero_of_log_lt hx (lt_of_le_of_lt hM hj)
  -- étape 1 : composition — PiWeighted (x^{1/m}) M = Σ_k (1/k) F (m k)
  have hcomp : ∀ m ∈ Finset.Icc 1 M,
      PiWeighted (x ^ (1 / (m : ℝ) : ℝ)) M
        = ∑ k ∈ Finset.Icc 1 M, (1 / (k : ℝ)) * F (m * k) := by
    intro m _
    unfold PiWeighted
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hF]
    simp only []
    rw [rpow_one_div_mul hx0 m k]
  -- étape 2 : double somme sur le produit Icc × Icc
  have hdouble :
      ∑ m ∈ Finset.Icc 1 M, ((μ m : ℝ) / m)
          * ∑ k ∈ Finset.Icc 1 M, (1 / (k : ℝ)) * F (m * k)
        = ∑ mk ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
            ((μ mk.1 : ℝ) / (mk.1 * mk.2)) * F (mk.1 * mk.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hmne : (m : ℝ) ≠ 0 := by positivity
    have hkne : (k : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  -- étape 3 : fibration par le produit N = m·k
  have hmaps : ∀ mk ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
      (fun mk : ℕ × ℕ => mk.1 * mk.2) mk ∈ Finset.Icc 1 (M * M) := by
    intro mk hmk
    simp only [Finset.mem_product, Finset.mem_Icc] at hmk
    exact Finset.mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
       Nat.mul_le_mul hmk.1.2 hmk.2.2⟩
  have hfiber :
      ∑ mk ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
          ((μ mk.1 : ℝ) / (mk.1 * mk.2)) * F (mk.1 * mk.2)
        = ∑ N ∈ Finset.Icc 1 (M * M),
            ∑ mk ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
                (fun mk => mk.1 * mk.2 = N),
              ((μ mk.1 : ℝ) / N) * F N := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps
        (fun mk : ℕ × ℕ => ((μ mk.1 : ℝ) / (mk.1 * mk.2)) * F (mk.1 * mk.2))]
    refine Finset.sum_congr rfl fun N _ => Finset.sum_congr rfl fun mk hmk => ?_
    have hprod : mk.1 * mk.2 = N := (Finset.mem_filter.mp hmk).2
    rw [hprod, ← Nat.cast_mul, hprod]
  -- étape 4+5 : pour N ≤ M la fibre est divisorsAntidiagonal ; sinon F N = 0
  have hkernel : ∀ N ∈ Finset.Icc 1 (M * M),
      (∑ mk ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
          (fun mk => mk.1 * mk.2 = N), ((μ mk.1 : ℝ) / N) * F N)
        = (if N = 1 then 1 else 0) * F N / N := by
    intro N hN
    have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN).1
    by_cases hNM : N ≤ M
    · -- fibre = divisorsAntidiagonal N
      have hset : (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
          (fun mk => mk.1 * mk.2 = N) = N.divisorsAntidiagonal := by
        ext mk
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Nat.mem_divisorsAntidiagonal]
        constructor
        · rintro ⟨⟨_, _⟩, hprod⟩
          exact ⟨hprod, by omega⟩
        · rintro ⟨hprod, hne⟩
          have h1 : mk.1 ≠ 0 := by rintro h; rw [h] at hprod; omega
          have h2 : mk.2 ≠ 0 := by rintro h; rw [h] at hprod; simp at hprod; omega
          have hle1 : mk.1 ≤ N := Nat.le_of_dvd (by omega) ⟨mk.2, hprod.symm⟩
          have hle2 : mk.2 ≤ N := Nat.le_of_dvd (by omega)
            ⟨mk.1, by rw [mul_comm]; exact hprod.symm⟩
          exact ⟨⟨⟨by omega, le_trans hle1 hNM⟩, ⟨by omega, le_trans hle2 hNM⟩⟩,
            hprod⟩
      rw [hset]
      have hmoeb : ∑ mk ∈ N.divisorsAntidiagonal, ((μ mk.1 : ℝ) / N) * F N
          = (∑ d ∈ N.divisors, (μ d : ℝ)) * F N / N := by
        rw [Finset.sum_mul, Finset.sum_div, ← Nat.map_div_right_divisors,
            Finset.sum_map]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [Function.Embedding.coeFn_mk]
        ring
      rw [hmoeb, sum_divisors_moebius_eq_ite N]
    · -- N > M : F N = 0 des deux côtés
      rw [hsupp N (by omega)]
      simp
  -- assemblage
  calc ∑ m ∈ Finset.Icc 1 M, ((μ m : ℝ) / m) * PiWeighted (x ^ (1 / (m : ℝ) : ℝ)) M
      = ∑ m ∈ Finset.Icc 1 M, ((μ m : ℝ) / m)
          * ∑ k ∈ Finset.Icc 1 M, (1 / (k : ℝ)) * F (m * k) :=
        Finset.sum_congr rfl fun m hm => by rw [hcomp m hm]
    _ = ∑ mk ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
          ((μ mk.1 : ℝ) / (mk.1 * mk.2)) * F (mk.1 * mk.2) := hdouble
    _ = ∑ N ∈ Finset.Icc 1 (M * M),
          ∑ mk ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
              (fun mk => mk.1 * mk.2 = N), ((μ mk.1 : ℝ) / N) * F N := hfiber
    _ = ∑ N ∈ Finset.Icc 1 (M * M), (if N = 1 then 1 else 0) * F N / N :=
        Finset.sum_congr rfl hkernel
    _ = F 1 := by
        rw [Finset.sum_eq_single_of_mem 1
          (Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_iff_ne_zero.mpr
            (Nat.mul_ne_zero (by omega) (by omega))⟩)
          (fun b _ hb => by simp [hb])]
        norm_num
    _ = piReal x := by
        rw [hF]
        simp only []
        norm_num

/-! ## 23-D — reconstruction exacte des positions -/

/-- `π(p_n) = n + 1` : la fonction de comptage saute à `n+1` exactement au
`(n+1)`-ième premier. -/
theorem piCount_p (n : ℕ) : piCount (p n) = n + 1 := by
  unfold piCount
  rw [Nat.count_succ, if_pos (p_prime n)]
  unfold p
  rw [Nat.count_nth_of_infinite Nat.infinite_setOf_prime]

/-- Sous `p_n`, le comptage reste `≤ n` : minimalité de la position. -/
theorem piCount_lt_p {m n : ℕ} (hm : m < p n) : piCount m ≤ n := by
  unfold piCount
  have h1 : m + 1 ≤ p n := hm
  have hmono := Nat.count_monotone Nat.Prime h1
  have hcount : Nat.count Nat.Prime (p n) = n := by
    unfold p
    rw [Nat.count_nth_of_infinite Nat.infinite_setOf_prime]
  omega

/-- **23-D (i) — inversion exacte du comptage (Tour 23, vérifié machine).**
`min{m : π(m) = n+1} = p_n` : la position de CHAQUE premier est entièrement
déterminée par la fonction de comptage — c'est le théorème d'inversion exacte
qui fonde la reconstruction `π_𝒵 → p_n^𝒵`. -/
theorem posOfCount_piCount_eq_p (n : ℕ) : posOfCount piCount n = p n := by
  unfold posOfCount
  have hmem : p n ∈ {m : ℕ | piCount m = n + 1} := piCount_p n
  have hne : {m : ℕ | piCount m = n + 1}.Nonempty := ⟨p n, hmem⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · have hinf_mem := Nat.sInf_mem hne
    by_contra hcon
    push_neg at hcon
    have hlt : sInf {m : ℕ | piCount m = n + 1} < p n := hcon
    have := piCount_lt_p hlt
    have heq : piCount (sInf {m : ℕ | piCount m = n + 1}) = n + 1 := hinf_mem
    omega

/-- **23-D (ii) — fidélité des positions (Tour 23, vérifié machine).** Toute
fonction de comptage ÉGALE à `π` sur ℕ (hypothèse d'égalité EXACTE — c'est ce
que 23-B devra fournir pour `π_𝒵`) reconstruit TOUTES les positions premières :
`p_n^c = p_n` pour tout `n`. -/
theorem reconstruction_positions_of_counting_eq (c : ℕ → ℕ)
    (hc : ∀ m, c m = piCount m) (n : ℕ) :
    posOfCount c n = p n := by
  have hset : {m : ℕ | c m = n + 1} = {m : ℕ | piCount m = n + 1} := by
    ext m; simp [hc m]
  unfold posOfCount
  rw [hset]
  exact posOfCount_piCount_eq_p n

/-! ## 23-E — reconstruction exacte des gaps -/

/-- **23-E — fidélité des écarts (Tour 23, vérifié machine).** La même
hypothèse d'égalité des comptages reconstruit TOUS les écarts :
`g_n^c = p_{n+1}^c − p_n^c = gnat n` — le méta-pattern aval (patterns,
familles, ordre, modes T/B/O des Tours 19–22) est alors entièrement déterminé,
puisqu'il est fonction des gaps. -/
theorem reconstruction_gaps_of_counting_eq (c : ℕ → ℕ)
    (hc : ∀ m, c m = piCount m) (n : ℕ) :
    posOfCount c (n + 1) - posOfCount c n = gnat n := by
  rw [reconstruction_positions_of_counting_eq c hc (n + 1),
      reconstruction_positions_of_counting_eq c hc n]
  rfl

/-! ## 23-F — direction premiers vers zéros (wrapper du théorème externe) -/

/-- **23-F (moitié prouvée) — le produit d'Euler sur les premiers détermine
`ζ` dans `Re s > 1` (théorème externe E, formalisé dans Mathlib, wrapper
vérifié machine).** `∏'_p (1 − p^{−s})⁻¹ = ζ(s)`. La moitié restante (unicité
du prolongement + multiensemble des zéros avec multiplicités) est un bloqueur
NOMMÉ du dossier, sans squelette. -/
theorem primes_determine_zeta_in_halfplane {s : ℂ} (hs : 1 < s.re) :
    ∏' q : Nat.Primes, (1 - (q : ℂ) ^ (-s))⁻¹ = riemannZeta s :=
  riemannZeta_eulerProduct_tprod hs

end RhGap

/-!
## Audit d'axiomes (Tour 23)
-/

#print axioms RhGap.piCount_le_one
#print axioms RhGap.piReal_rpow_eq_zero_of_log_lt
#print axioms RhGap.PiWeighted_truncation_stable
#print axioms RhGap.rpow_one_div_mul
#print axioms RhGap.sum_divisors_moebius_eq_ite
#print axioms RhGap.pi_from_PiWeighted_moebius
#print axioms RhGap.piCount_p
#print axioms RhGap.piCount_lt_p
#print axioms RhGap.posOfCount_piCount_eq_p
#print axioms RhGap.reconstruction_positions_of_counting_eq
#print axioms RhGap.reconstruction_gaps_of_counting_eq
#print axioms RhGap.primes_determine_zeta_in_halfplane
