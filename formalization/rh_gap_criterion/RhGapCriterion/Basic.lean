/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Fable 5
-/
import Mathlib

/-!
# RH Gap Criterion — machine-checked core (Étage 8)

Mission FABLE 5 — progression vers RH. Ce fichier vérifie machine le maillon NOUVEAU de la
chaîne de réduction (Théorème A : identité exacte de télescopage reliant le résidu cumulatif
de gaps premiers à θ de Chebyshev) et la chaîne d'équivalence du critère (Théorème B), les
ingrédients classiques (von Koch 1901 / Schoenfeld 1976 ; propagation aux points premiers)
étant isolés comme hypothèses nommées et sourcées.

Claim boundary : rien ici ne prouve RH. Sans placeholder : la partie nouvelle est intégralement
vérifiée ; ce qui reste ouvert est exactement le contenu des hypothèses nommées.
-/

open Finset BigOperators

namespace RhGap

/-- La suite des nombres premiers `p 0 = 2 < p 1 = 3 < …` (Mathlib : `Nat.nth Nat.Prime`). -/
noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime n

/-- Gap premier `g n = p (n+1) - p n` (dans ℤ pour un télescopage propre). -/
noncomputable def g (n : ℕ) : ℤ := (p (n + 1) : ℤ) - (p n : ℤ)

/-- θ restreint aux `m` premiers nombres premiers : `θm m = ∑_{n < m} log (p n)`. -/
noncomputable def θm (m : ℕ) : ℝ := ∑ n ∈ range m, Real.log (p n)

/-- Résidu cumulatif de gaps (objet central des Étages 1→6) :
`R m = ∑_{n < m} ((p (n+1) - p n) - log (p n))`. -/
noncomputable def R (m : ℕ) : ℝ := ∑ n ∈ range m, ((g n : ℝ) - Real.log (p n))

/-- **Théorème A (identité exacte, vérifiée machine).**
`R m = p m - p 0 - θm m` : le résidu cumulatif de gaps EST l'écart de Chebyshev aux points
premiers, à normalisation près. Forme numérique équivalente :
`R_m = p_m - θ(p_{m-1}) - 2 = p_m - θ(p_m) + log p_m - 2`. -/
theorem theoremA (m : ℕ) : R m = (p m : ℝ) - (p 0 : ℝ) - θm m := by
  unfold R θm
  rw [Finset.sum_sub_distrib]
  congr 1
  have h : ∀ n ∈ range m, ((g n : ℤ) : ℝ) = ((p (n + 1) : ℕ) : ℝ) - ((p n : ℕ) : ℝ) := by
    intro n _
    unfold g
    push_cast
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_range_sub (fun n => ((p n : ℕ) : ℝ))]

/-- Incrément de θm : `θm (m+1) = θm m + log (p m)` (vérifié machine). -/
theorem θm_succ (m : ℕ) : θm (m + 1) = θm m + Real.log (p m) := by
  unfold θm
  exact Finset.sum_range_succ _ m

/-- θ de Chebyshev (à argument entier). -/
noncomputable def chebyshevθ (x : ℕ) : ℝ :=
  ∑ q ∈ (range (x + 1)).filter Nat.Prime, Real.log q

/-- L'hypothèse de Riemann (définition Mathlib). -/
def RH : Prop := RiemannHypothesis

/-!
## Ingrédients classiques isolés (hypothèses nommées, sourcées)

Établis dans la littérature, pas encore dans Mathlib. Chaque hypothèse est un `Prop`
explicite : le build reste sans placeholder et la frontière ouverte est exactement visible.
-/

/-- von Koch 1901 / Schoenfeld 1976 : RH ⟺ `|θ(x) − x| = O(√x · log² x)`.
Sources : H. von Koch, *Acta Math.* 24 (1901) 159–182 ; L. Schoenfeld, *Math. Comp.* 30
(1976), Cor. 1 (forme explicite `1/(8π)·√x·log²x` pour `x ≥ 599`). -/
def VonKochSchoenfeld : Prop :=
  RH ↔ ∃ C > 0, ∀ x : ℕ, 2 ≤ x →
    |chebyshevθ x - (x : ℝ)| ≤ C * Real.sqrt x * (Real.log x) ^ 2

/-- Propagation points-premiers → tous points : la borne `√x log² x` sur `θ(x) − x` aux
arguments premiers l'implique partout (preuve élémentaire par sauts de θ et contrôle du gap
induit — stage6_rh_equivalence.md, Lemme 6.2). -/
def PrimePointPropagation : Prop :=
  (∃ C > 0, ∀ m : ℕ, |chebyshevθ (p m) - (p m : ℝ)| ≤
      C * Real.sqrt (p m) * (Real.log (p m)) ^ 2) ↔
  (∃ C > 0, ∀ x : ℕ, 2 ≤ x →
      |chebyshevθ x - (x : ℝ)| ≤ C * Real.sqrt x * (Real.log x) ^ 2)

/-- Comptabilité d'énumération : `θm (m+1) = θ(p m)` (la somme des logs des `m+1` premiers
nombres premiers est θ au point `p m`). Preuve : bijection `n ↦ p n` de `range (m+1)` sur
les premiers `≤ p m` (API `Nat.nth`/`Nat.count`) — élémentaire, isolée ici en hypothèse. -/
def EnumerationBookkeeping : Prop :=
  ∀ m : ℕ, θm (m + 1) = chebyshevθ (p m)

/-- Valeur (ℕ) du gap : `gnat n = p (n+1) − p n`. -/
noncomputable def gnat (n : ℕ) : ℕ := p (n + 1) - p n

/-- **Théorème C (décomposition exacte en familles, vérifié machine).**
`R m = Σ_{d ∈ alphabet} S_d(m)` où `S_d(m)` somme le résidu `g_n − log p_n` sur la famille
`F_d = {n < m : g_n = d}` : RH (via le Théorème B) est un énoncé de compensation exacte
entre les familles de gaps. -/
theorem theoremC (m : ℕ) :
    R m = ∑ d ∈ (range m).image gnat,
            ∑ n ∈ (range m).filter (fun n => gnat n = d), ((g n : ℝ) - Real.log (p n)) := by
  unfold R
  exact (Finset.sum_fiberwise_of_maps_to
    (fun n hn => Finset.mem_image_of_mem gnat hn)
    (fun n => (g n : ℝ) - Real.log (p n))).symm

/-- La comptabilité d'énumération est un THÉORÈME (vérifié machine) : bijection
`n ↦ p n` entre `range (m+1)` et l'ensemble des premiers `≤ p m`. -/
theorem enumeration_bookkeeping : EnumerationBookkeeping := by
  intro m
  unfold θm chebyshevθ
  refine Finset.sum_nbij' (i := fun n => p n) (j := fun q => Nat.count Nat.Prime q)
    ?_ ?_ ?_ ?_ ?_
  · -- n ∈ range (m+1) → p n ∈ (range (p m + 1)).filter Nat.Prime
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, Nat.prime_nth_prime n⟩
    have hle : p n ≤ p m := by
      unfold p
      exact (Nat.nth_le_nth Nat.infinite_setOf_prime).mpr
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    omega
  · -- q premier ≤ p m → count q ∈ range (m+1)
    intro q hq
    rw [Finset.mem_filter, Finset.mem_range] at hq
    rw [Finset.mem_range]
    have hqle : q ≤ p m := by omega
    have hcount : Nat.count Nat.Prime q ≤ Nat.count Nat.Prime (p m) :=
      Nat.count_monotone Nat.Prime hqle
    have hm : Nat.count Nat.Prime (p m) = m := by
      unfold p
      exact Nat.count_nth_of_infinite Nat.infinite_setOf_prime m
    omega
  · -- j (i n) = n
    intro n _
    unfold p
    exact Nat.count_nth_of_infinite Nat.infinite_setOf_prime n
  · -- i (j q) = q
    intro q hq
    rw [Finset.mem_filter] at hq
    unfold p
    exact Nat.nth_count hq.2
  · -- valeurs égales
    intro n _
    rfl

/-- **Pont exact (vérifié machine).** Sous la comptabilité d'énumération,
`θ(p m) − p m = −(R m + p 0 − log (p m))` : la déviation de Chebyshev au point `p m`
est EXACTEMENT le résidu cumulatif de gaps recentré. -/
theorem bridge (hθ : EnumerationBookkeeping) (m : ℕ) :
    chebyshevθ (p m) - (p m : ℝ) = -(R m + (p 0 : ℝ) - Real.log (p m)) := by
  have hA := theoremA m
  have hs := θm_succ m
  have he := hθ m
  -- θ(p m) = θm (m+1) = θm m + log (p m) et θm m = p m - p 0 - R m
  have : chebyshevθ (p m) = (p m : ℝ) - (p 0 : ℝ) - R m + Real.log (p m) := by
    rw [← he, hs]; linarith
  rw [this]; ring

/-- **Théorème B (critère RH en langage de gaps).**
Sous von Koch/Schoenfeld, la propagation points-premiers et la comptabilité d'énumération :

`RH ⟺ ∃ C > 0, ∀ m, |R m + 2 − log (p m)| ≤ C · √(p m) · log² (p m)`

(la constante `2 = p 0` explicite). La chaîne d'équivalence elle-même est vérifiée machine ;
les trois hypothèses nommées sont la frontière ouverte de formalisation (pas de recherche —
toutes trois sont établies ou élémentaires). -/
theorem theoremB (hvk : VonKochSchoenfeld) (hpp : PrimePointPropagation)
    (hθ : EnumerationBookkeeping) :
    RH ↔ ∃ C > 0, ∀ m : ℕ,
      |R m + (p 0 : ℝ) - Real.log (p m)| ≤
        C * Real.sqrt (p m) * (Real.log (p m)) ^ 2 := by
  unfold VonKochSchoenfeld at hvk
  unfold PrimePointPropagation at hpp
  rw [hvk, ← hpp]
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun m => ?_⟩
    have hb := bridge hθ m
    have : |R m + (p 0 : ℝ) - Real.log (p m)| = |chebyshevθ (p m) - (p m : ℝ)| := by
      rw [hb, abs_neg]
    rw [this]; exact h m
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun m => ?_⟩
    have hb := bridge hθ m
    have : |chebyshevθ (p m) - (p m : ℝ)| = |R m + (p 0 : ℝ) - Real.log (p m)| := by
      rw [hb, abs_neg]
    rw [this]; exact h m

/-- **Corollaire final (vérifié machine).** La comptabilité d'énumération étant démontrée,
le critère ne dépend plus QUE des deux théorèmes analytiques classiques :

`RH ⟺ ∃ C > 0, ∀ m, |R m + 2 − log (p m)| ≤ C √(p m) log² (p m)`

sous von Koch/Schoenfeld et la propagation points-premiers. -/
theorem gap_criterion (hvk : VonKochSchoenfeld) (hpp : PrimePointPropagation) :
    RH ↔ ∃ C > 0, ∀ m : ℕ,
      |R m + (p 0 : ℝ) - Real.log (p m)| ≤
        C * Real.sqrt (p m) * (Real.log (p m)) ^ 2 :=
  theoremB hvk hpp enumeration_bookkeeping

/-!
## Round 3 — La propagation points-premiers devient un THÉORÈME (OBL-RH-1c, partie élémentaire)

`PrimePointPropagation` cesse d'être une hypothèse : preuve élémentaire intégralement
formalisée — plus grand premier `p m ≤ x`, constance locale de θ entre premiers consécutifs,
identité exacte du gap (via la comptabilité d'énumération, déjà démontrée), et postulat de
Bertrand (`Nat.exists_prime_lt_and_le_two_mul`, Mathlib) pour `p (m+1) ≤ 2 p m`, avec la
constante explicite `10·C + 4`. La frontière ouverte de formalisation du critère se réduit à
la SEULE hypothèse analytique classique von Koch 1901 / Schoenfeld 1976.
-/

/-- La suite des premiers est strictement croissante. -/
theorem p_strictMono : StrictMono p := fun _ _ h =>
  (Nat.nth_lt_nth Nat.infinite_setOf_prime).mpr h

/-- `p n` est premier. -/
theorem p_prime (n : ℕ) : Nat.Prime (p n) := Nat.prime_nth_prime n

/-- `2 ≤ p n`. -/
theorem two_le_p (n : ℕ) : 2 ≤ p n := (p_prime n).two_le

/-- Croissance : `n ≤ p n`. -/
theorem le_p (n : ℕ) : n ≤ p n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have hk : p k < p (k + 1) := p_strictMono (Nat.lt_succ_self k)
      omega

/-- Le plus petit premier est 2. -/
theorem p_zero : p 0 = 2 := by
  unfold p
  rw [Nat.nth_zero]
  have h2 : (2 : ℕ) ∈ setOf Nat.Prime := Nat.prime_two
  refine le_antisymm (Nat.sInf_le h2) ?_
  have hmem := Nat.sInf_mem (⟨2, h2⟩ : (setOf Nat.Prime).Nonempty)
  rw [Set.mem_setOf_eq] at hmem
  exact hmem.two_le

/-- `p (m+1)` est le PLUS PETIT premier `> p m`. -/
theorem p_succ_le_of_prime_gt {q m : ℕ} (hq : Nat.Prime q) (h : p m < q) :
    p (m + 1) ≤ q := by
  have h1 : Nat.count Nat.Prime (p m + 1) ≤ Nat.count Nat.Prime q :=
    Nat.count_monotone Nat.Prime h
  have h2 : Nat.count Nat.Prime (p m + 1) = m + 1 := by
    rw [Nat.count_succ, if_pos (p_prime m)]
    unfold p
    rw [Nat.count_nth_of_infinite Nat.infinite_setOf_prime]
  have h3 : p (m + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) := by
    unfold p
    exact (Nat.nth_le_nth Nat.infinite_setOf_prime).mpr (by omega)
  rw [Nat.nth_count hq] at h3
  exact h3

/-- Encadrement : tout `x ≥ 2` est entre deux premiers consécutifs. -/
theorem exists_enclosing {x : ℕ} (hx : 2 ≤ x) : ∃ m, p m ≤ x ∧ x < p (m + 1) := by
  by_contra hcon
  push_neg at hcon
  have h0 : p 0 ≤ x := by rw [p_zero]; exact hx
  have hall : ∀ m, p m ≤ x := by
    intro m
    induction m with
    | zero => exact h0
    | succ k ih => exact hcon k ih
  have h1 := hall (x + 1)
  have h2 := le_p (x + 1)
  omega

/-- θ est localement constante entre premiers consécutifs. -/
theorem theta_locally_const {x m : ℕ} (h1 : p m ≤ x) (h2 : x < p (m + 1)) :
    chebyshevθ x = chebyshevθ (p m) := by
  have hset : (range (x + 1)).filter Nat.Prime
      = (range (p m + 1)).filter Nat.Prime := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hqx, hq⟩
      refine ⟨?_, hq⟩
      by_contra hgt
      push_neg at hgt
      have hle : p (m + 1) ≤ q := p_succ_le_of_prime_gt hq (by omega)
      omega
    · rintro ⟨hqm, hq⟩
      exact ⟨by omega, hq⟩
  unfold chebyshevθ
  rw [hset]

/-- Postulat de Bertrand transporté à la suite des premiers : `p (m+1) ≤ 2 · p m`. -/
theorem p_succ_le_two_mul (m : ℕ) : p (m + 1) ≤ 2 * p m := by
  obtain ⟨q, hq, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (p m) (p_prime m).pos.ne'
  exact le_trans (p_succ_le_of_prime_gt hq hlt) hle

/-- Identité exacte du gap (via la comptabilité d'énumération, THÉORÈME) :
`p (m+1) − p m = (p (m+1) − θ(p (m+1))) + log p (m+1) + (θ(p m) − p m)`. -/
theorem gap_identity (m : ℕ) :
    ((p (m + 1) : ℝ)) - (p m : ℝ)
      = ((p (m + 1) : ℝ) - chebyshevθ (p (m + 1))) + Real.log (p (m + 1))
        + (chebyshevθ (p m) - (p m : ℝ)) := by
  have h1 := enumeration_bookkeeping m
  have h2 := enumeration_bookkeeping (m + 1)
  have h3 := θm_succ (m + 1)
  linarith

/-- Monotonie de `t ↦ √t · log² t` sur `[1, ∞)`. -/
theorem sqrt_log_sq_mono {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    Real.sqrt u * (Real.log u) ^ 2 ≤ Real.sqrt v * (Real.log v) ^ 2 := by
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
  have hlv : Real.log u ≤ Real.log v := by
    gcongr
  have hs : Real.sqrt u ≤ Real.sqrt v := Real.sqrt_le_sqrt huv
  have h2 : (Real.log u) ^ 2 ≤ (Real.log v) ^ 2 := by
    gcongr
  exact mul_le_mul hs h2 (by positivity) (Real.sqrt_nonneg v)

/-- Contrôle du doublement : `√(2X) · log²(2X) ≤ 8 · (√X · log² X)` pour `X ≥ 2`. -/
theorem sqrt_log_sq_double {X : ℝ} (hX : 2 ≤ X) :
    Real.sqrt (2 * X) * (Real.log (2 * X)) ^ 2
      ≤ 8 * (Real.sqrt X * (Real.log X) ^ 2) := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hlX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlog2XA : Real.log (2 * X) = Real.log 2 + Real.log X :=
    Real.log_mul (by norm_num) (ne_of_gt hX0)
  have hl2 : Real.log 2 ≤ Real.log X := by
    gcongr
  have hlogb : Real.log (2 * X) ≤ 2 * Real.log X := by rw [hlog2XA]; linarith
  have hlognn : 0 ≤ Real.log (2 * X) := by
    have h0 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [hlog2XA]; linarith
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hs : Real.sqrt (2 * X) ≤ 2 * Real.sqrt X := by
    have h1 : Real.sqrt (2 * X) ≤ Real.sqrt (4 * X) := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (4 * X) = Real.sqrt 4 * Real.sqrt X :=
      Real.sqrt_mul (by norm_num) X
    rw [h2, hsq4] at h1
    exact h1
  have hp2 : (Real.log (2 * X)) ^ 2 ≤ 4 * (Real.log X) ^ 2 := by
    have h1 : (Real.log (2 * X)) ^ 2 ≤ (2 * Real.log X) ^ 2 :=
      sq_le_sq' (by linarith) hlogb
    linarith [h1]
  calc Real.sqrt (2 * X) * (Real.log (2 * X)) ^ 2
      ≤ (2 * Real.sqrt X) * (4 * (Real.log X) ^ 2) :=
        mul_le_mul hs hp2 (by positivity) (by positivity)
    _ = 8 * (Real.sqrt X * (Real.log X) ^ 2) := by ring

/-- **La propagation points-premiers est un THÉORÈME (vérifié machine).**
La borne `√x log² x` sur `θ(x) − x` aux arguments premiers l'implique partout, avec la
constante explicite `10·C + 4`. Preuve : constance locale de θ + identité du gap +
postulat de Bertrand. `PrimePointPropagation` n'est plus une frontière ouverte. -/
theorem prime_point_propagation : PrimePointPropagation := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨10 * C + 4, by linarith, fun x hx => ?_⟩
    obtain ⟨m, hmx, hxm⟩ := exists_enclosing hx
    have hX2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have haX : ((p m : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hmx
    have hXb : (x : ℝ) < ((p (m + 1) : ℕ) : ℝ) := by exact_mod_cast hxm
    have ha2 : (2 : ℕ) ≤ p m := two_le_p m
    have ha1 : (1 : ℝ) ≤ ((p m : ℕ) : ℝ) := by
      exact_mod_cast le_trans (by norm_num : (1 : ℕ) ≤ 2) ha2
    have hb2 : (2 : ℕ) ≤ p (m + 1) := two_le_p (m + 1)
    have hb1 : (1 : ℝ) ≤ ((p (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast le_trans (by norm_num : (1 : ℕ) ≤ 2) hb2
    have hb2X : ((p (m + 1) : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by
      have h1 : p (m + 1) ≤ 2 * x := le_trans (p_succ_le_two_mul m) (by omega)
      exact_mod_cast h1
    have hm1 := h m
    have hm2 := h (m + 1)
    rw [mul_assoc] at hm1 hm2
    have hmonA : Real.sqrt ((p m : ℕ) : ℝ) * (Real.log ((p m : ℕ) : ℝ)) ^ 2
        ≤ Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2 := sqrt_log_sq_mono ha1 haX
    have hmonB : Real.sqrt ((p (m + 1) : ℕ) : ℝ) * (Real.log ((p (m + 1) : ℕ) : ℝ)) ^ 2
        ≤ 8 * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2) :=
      le_trans (sqrt_log_sq_mono hb1 (le_trans hb2X (le_refl _))) (sqrt_log_sq_double hX2)
    have hA : |chebyshevθ (p m) - ((p m : ℕ) : ℝ)|
        ≤ C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2) :=
      le_trans hm1 (mul_le_mul_of_nonneg_left hmonA hC.le)
    have hB : |chebyshevθ (p (m + 1)) - ((p (m + 1) : ℕ) : ℝ)|
        ≤ C * (8 * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2)) :=
      le_trans hm2 (mul_le_mul_of_nonneg_left hmonB hC.le)
    have hAl := abs_le.mp hA
    have hBl := abs_le.mp hB
    have hlogb : Real.log ((p (m + 1) : ℕ) : ℝ)
        ≤ 4 * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2) := by
      have hX0 : (0 : ℝ) < (x : ℝ) := by linarith
      have hlX : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
      have h1 : Real.log ((p (m + 1) : ℕ) : ℝ) ≤ Real.log (2 * (x : ℝ)) := by
        gcongr
      have h2 : Real.log (2 * (x : ℝ)) = Real.log 2 + Real.log (x : ℝ) :=
        Real.log_mul (by norm_num) (ne_of_gt hX0)
      have hl2X : Real.log 2 ≤ Real.log (x : ℝ) := by
        gcongr
      have hl2 : (1 : ℝ) / 2 < Real.log 2 := by
        have hd9 := Real.log_two_gt_d9
        linarith
      have hsX1 : (1 : ℝ) ≤ Real.sqrt (x : ℝ) := by
        have h4 : Real.sqrt 1 ≤ Real.sqrt (x : ℝ) := Real.sqrt_le_sqrt (by linarith)
        rwa [Real.sqrt_one] at h4
      have hstep1 : Real.log ((p (m + 1) : ℕ) : ℝ) ≤ 2 * Real.log (x : ℝ) := by
        rw [h2] at h1; linarith
      have hstep2 : 2 * Real.log (x : ℝ) ≤ 4 * (Real.log (x : ℝ)) ^ 2 := by
        nlinarith [mul_nonneg hlX (by linarith : (0 : ℝ) ≤ Real.log (x : ℝ) - 1 / 2)]
      have hstep3 : 4 * (Real.log (x : ℝ)) ^ 2
          ≤ 4 * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2) := by
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt (x : ℝ) - 1)
          (sq_nonneg (Real.log (x : ℝ)))]
      linarith
    have hgap := gap_identity m
    have hloc : chebyshevθ x = chebyshevθ (p m) := theta_locally_const hmx hxm
    have hMnn : 0 ≤ Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2 := by positivity
    have hCB : 0 ≤ C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2) :=
      mul_nonneg hC.le hMnn
    rw [abs_le]
    exact ⟨by linarith [hAl.1, hAl.2, hBl.1, hBl.2],
           by linarith [hAl.1, hAl.2, hBl.1, hBl.2]⟩
  · rintro ⟨C, hC, h⟩
    exact ⟨C, hC, fun m => h (p m) (two_le_p m)⟩

/-- **Critère final Round 3 (vérifié machine) — UNE seule hypothèse classique restante.**
`RH ⟺ ∃ C > 0, ∀ m, |R m + 2 − log p m| ≤ C √(p m) log²(p m)` sous la SEULE hypothèse
von Koch 1901 / Schoenfeld 1976 : la propagation points-premiers et la comptabilité
d'énumération sont désormais des théorèmes de la chaîne. -/
theorem gap_criterion_vonKoch_only (hvk : VonKochSchoenfeld) :
    RH ↔ ∃ C > 0, ∀ m : ℕ,
      |R m + (p 0 : ℝ) - Real.log (p m)| ≤
        C * Real.sqrt (p m) * (Real.log (p m)) ^ 2 :=
  gap_criterion hvk prime_point_propagation

/-!
## Round 4 — Modes de compensation T/B/O : partition, formules inverses, conservation

Les sommes de classes mod 6 partitionnent exactement le résidu R (raffinement du
Théorème C au niveau des classes). Les trois modes T (total), B (répétition contre
changement du résidu mod 3), O (orientation) sont des contrastes ORTHOGONAUX : formules
inverses exactes et identité d'énergie ponctuelle S₀²+S₂²+S₄² = T²/3 + B²/6 + O²/2.
La conservation exacte (seul g₀ = 1 est impair, tous les autres gaps sont pairs) donne
T m = R m − (g₀ − log p₀) : le mode total porte à lui seul le contenu RH du critère —
le centrage total est fixé (D_T ≡ 0), il ne reste que 2 degrés de liberté internes B, O.
-/

/-- Somme de classe mod 6 : résidu `g_n − log p_n` sommé sur les gaps de classe `c`. -/
noncomputable def S6 (c m : ℕ) : ℝ :=
  ∑ n ∈ (range m).filter (fun n => gnat n % 6 = c), ((g n : ℝ) - Real.log (p n))

/-- **Partition exacte en classes (vérifiée machine).** `R m = Σ_{c<6} S6 c m` :
raffinement du Théorème C au niveau des classes de gaps mod 6. -/
theorem class_partition (m : ℕ) : R m = ∑ c ∈ range 6, S6 c m := by
  unfold R S6
  exact (Finset.sum_fiberwise_of_maps_to
    (fun n _ => Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    (fun n => (g n : ℝ) - Real.log (p n))).symm

/-- Mode total `T = S₀ + S₂ + S₄`. -/
noncomputable def Tmode (m : ℕ) : ℝ := S6 0 m + S6 2 m + S6 4 m

/-- Mode répétition contre changement `B = 2S₀ − S₂ − S₄`. -/
noncomputable def Bmode (m : ℕ) : ℝ := 2 * S6 0 m - S6 2 m - S6 4 m

/-- Mode orientation `O = S₂ − S₄`. -/
noncomputable def Omode (m : ℕ) : ℝ := S6 2 m - S6 4 m

/-- **Formules inverses exactes (vérifiées machine).**
`S₀ = (T+B)/3`, `S₂ = (2T−B+3O)/6`, `S₄ = (2T−B−3O)/6`. -/
theorem mode_inverse (m : ℕ) :
    S6 0 m = (Tmode m + Bmode m) / 3 ∧
    S6 2 m = (2 * Tmode m - Bmode m + 3 * Omode m) / 6 ∧
    S6 4 m = (2 * Tmode m - Bmode m - 3 * Omode m) / 6 := by
  unfold Tmode Bmode Omode
  exact ⟨by ring, by ring, by ring⟩

/-- **Identité d'énergie ponctuelle (vérifiée machine).** Les modes sont des contrastes
orthogonaux : `S₀² + S₂² + S₄² = T²/3 + B²/6 + O²/2`. Conséquence intégrée :
`V₀ + V₂ + V₄ = V_T/3 + V_B/6 + V_O/2` (recomposition des énergies L²). -/
theorem mode_energy (m : ℕ) :
    S6 0 m ^ 2 + S6 2 m ^ 2 + S6 4 m ^ 2
      = (Tmode m) ^ 2 / 3 + (Bmode m) ^ 2 / 6 + (Omode m) ^ 2 / 2 := by
  unfold Tmode Bmode Omode
  ring

/-- Pour `n ≥ 1`, `p n` est impair (premier strictement supérieur à 2). -/
theorem p_odd {n : ℕ} (hn : 1 ≤ n) : p n % 2 = 1 := by
  have h2 : 2 < p n := by
    have h := p_strictMono (show 0 < n from hn)
    rw [p_zero] at h
    exact h
  rcases (p_prime n).eq_two_or_odd with h | h
  · omega
  · exact h

/-- Pour `n ≥ 1`, le gap `gnat n` est PAIR (différence de deux premiers impairs). -/
theorem gnat_even {n : ℕ} (hn : 1 ≤ n) : gnat n % 2 = 0 := by
  have h1 : p n % 2 = 1 := p_odd hn
  have h2 : p (n + 1) % 2 = 1 := p_odd (le_trans hn (Nat.le_succ n))
  have h3 : p n < p (n + 1) := p_strictMono (Nat.lt_succ_self n)
  unfold gnat
  omega

/-- Un gap pair a sa classe mod 6 dans `{0, 2, 4}`. -/
theorem gnat_class_even {n : ℕ} (hn : 1 ≤ n) :
    gnat n % 6 = 0 ∨ gnat n % 6 = 2 ∨ gnat n % 6 = 4 := by
  have h := gnat_even hn
  omega

/-- Le deuxième nombre premier est 3. -/
theorem p_one : p 1 = 3 := by
  have h1 : 2 < p 1 := by
    have h := p_strictMono (show (0 : ℕ) < 1 by norm_num)
    rw [p_zero] at h
    exact h
  have h2 : p 1 ≤ 3 :=
    p_succ_le_of_prime_gt (by norm_num : Nat.Prime 3) (by rw [p_zero]; norm_num)
  omega

/-- `gnat 0 = 1` : le SEUL gap impair de la suite des premiers. -/
theorem gnat_zero : gnat 0 = 1 := by
  show p (0 + 1) - p 0 = 1
  norm_num [p_one, p_zero]

/-- Frontière des classes impaires : pour `m ≥ 1`, `S6 1 m = g₀ − log p₀` et
`S6 3 m = S6 5 m = 0` (le gap 1 est le seul représentant impair). -/
theorem odd_classes (m : ℕ) (hm : 1 ≤ m) :
    S6 1 m = (g 0 : ℝ) - Real.log (p 0) ∧ S6 3 m = 0 ∧ S6 5 m = 0 := by
  have hfilter1 : (range m).filter (fun n => gnat n % 6 = 1) = {0} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, hcls⟩
      by_contra hne
      have hn1 : 1 ≤ n := by omega
      rcases gnat_class_even hn1 with h | h | h <;> omega
    · rintro rfl
      exact ⟨by omega, by norm_num [gnat_zero]⟩
  have hfilter3 : (range m).filter (fun n => gnat n % 6 = 3) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro n _
    show ¬ gnat n % 6 = 3
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [gnat_zero]; omega
    · rcases gnat_class_even hpos with h | h | h <;> omega
  have hfilter5 : (range m).filter (fun n => gnat n % 6 = 5) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro n _
    show ¬ gnat n % 6 = 5
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [gnat_zero]; omega
    · rcases gnat_class_even hpos with h | h | h <;> omega
  refine ⟨?_, ?_, ?_⟩
  · unfold S6
    rw [hfilter1, Finset.sum_singleton]
  · unfold S6
    rw [hfilter3, Finset.sum_empty]
  · unfold S6
    rw [hfilter5, Finset.sum_empty]

/-- **Conservation exacte (vérifiée machine).** Pour `m ≥ 1`,
`Tmode m = R m − (g₀ − log p₀)` : le mode total est EXACTEMENT le résidu global privé
de la frontière du gap impair unique. Combinée au pont (`bridge`), elle fixe le
centrage total (`D_T ≡ 0`) : les trois classes n'ont que DEUX degrés de liberté
internes (B, O) au-delà du contenu RH porté par T. -/
theorem mode_conservation (m : ℕ) (hm : 1 ≤ m) :
    Tmode m = R m - ((g 0 : ℝ) - Real.log (p 0)) := by
  have hpart := class_partition m
  obtain ⟨h1, h3, h5⟩ := odd_classes m hm
  have hexp : ∑ c ∈ range 6, S6 c m
      = S6 0 m + S6 1 m + S6 2 m + S6 3 m + S6 4 m + S6 5 m := by
    rw [show (6 : ℕ) = 5 + 1 from rfl, Finset.sum_range_succ,
        show (5 : ℕ) = 4 + 1 from rfl, Finset.sum_range_succ,
        show (4 : ℕ) = 3 + 1 from rfl, Finset.sum_range_succ,
        show (3 : ℕ) = 2 + 1 from rfl, Finset.sum_range_succ,
        show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ,
        Finset.sum_range_one]
  unfold Tmode
  rw [hpart, hexp, h1, h3, h5]
  ring


/-- **Pont terminal exact du mode T vers l'erreur de Chebyshev.**

Pour tout indice premier `m ≥ 1`, le mode canonique corrigé est exactement
l'erreur de Chebyshev au point premier :

`Tmode m + (g₀ - log p₀) + p₀ - log p_m = p_m - θ(p_m)`.

Ce théorème ne suppose aucune borne asymptotique et ne suppose pas RH. -/
theorem Tmode_chebyshev_exact (m : ℕ) (hm : 1 ≤ m) :
    Tmode m
        + ((g 0 : ℝ) - Real.log (p 0))
        + (p 0 : ℝ)
        - Real.log (p m)
      = (p m : ℝ) - chebyshevθ (p m) := by
  calc
    Tmode m
          + ((g 0 : ℝ) - Real.log (p 0))
          + (p 0 : ℝ)
          - Real.log (p m)
        = R m + (p 0 : ℝ) - Real.log (p m) := by
            rw [mode_conservation m hm]
            ring
    _ = (p m : ℝ) - chebyshevθ (p m) := by
          have hb := bridge enumeration_bookkeeping m
          linarith


/-- **Critère final Round 4 en langage de MODES (vérifié machine).** Sous la SEULE
hypothèse classique von Koch 1901 / Schoenfeld 1976 :

`RH ⟺ ∃ C > 0, ∀ m ≥ 1, |T m + (g₀ − log p₀) + p₀ − log p_m| ≤ C √p_m log² p_m`

Le mode total T porte à lui seul le contenu RH du critère (conservation exacte) ;
B et O sont les deux degrés de liberté internes, sans contenu RH à cet ordre. -/
theorem mode_criterion_vonKoch_only (hvk : VonKochSchoenfeld) :
    RH ↔ ∃ C > 0, ∀ m : ℕ, 1 ≤ m →
      |Tmode m + ((g 0 : ℝ) - Real.log (p 0)) + (p 0 : ℝ) - Real.log (p m)| ≤
        C * Real.sqrt (p m) * (Real.log (p m)) ^ 2 := by
  rw [gap_criterion_vonKoch_only hvk]
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun m hm => ?_⟩
    have hT : Tmode m + ((g 0 : ℝ) - Real.log (p 0)) + (p 0 : ℝ) - Real.log (p m)
        = R m + (p 0 : ℝ) - Real.log (p m) := by
      rw [mode_conservation m hm]; ring
    rw [hT]
    exact h m
  · rintro ⟨C, hC, h⟩
    have hden : 0 < Real.sqrt (p 0) * (Real.log (p 0)) ^ 2 := by
      have hp2 : ((p 0 : ℕ) : ℝ) = 2 := by rw [p_zero]; norm_num
      have hs : 0 < Real.sqrt ((p 0 : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (by rw [hp2]; norm_num)
      have hl : 0 < Real.log ((p 0 : ℕ) : ℝ) := by
        rw [hp2]; exact Real.log_pos (by norm_num)
      exact mul_pos hs (pow_pos hl 2)
    set K := |R 0 + (p 0 : ℝ) - Real.log (p 0)|
        / (Real.sqrt (p 0) * (Real.log (p 0)) ^ 2) with hK
    have hKnn : 0 ≤ K := div_nonneg (abs_nonneg _) hden.le
    refine ⟨C + K + 1, by linarith, fun m => ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hKden : K * (Real.sqrt (p 0) * (Real.log (p 0)) ^ 2)
          = |R 0 + (p 0 : ℝ) - Real.log (p 0)| := by
        rw [hK]
        exact div_mul_cancel₀ _ (ne_of_gt hden)
      rw [mul_assoc, ← hKden]
      exact mul_le_mul_of_nonneg_right (by linarith) hden.le
    · have hT : Tmode m + ((g 0 : ℝ) - Real.log (p 0)) + (p 0 : ℝ) - Real.log (p m)
          = R m + (p 0 : ℝ) - Real.log (p m) := by
        rw [mode_conservation m hm]; ring
      have h1 := h m hm
      rw [hT] at h1
      have hMnn : 0 ≤ Real.sqrt (p m) * (Real.log (p m)) ^ 2 := by positivity
      calc |R m + (p 0 : ℝ) - Real.log (p m)|
          ≤ C * Real.sqrt (p m) * (Real.log (p m)) ^ 2 := h1
        _ ≤ (C + K + 1) * Real.sqrt (p m) * (Real.log (p m)) ^ 2 := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_right (by linarith) hMnn

/-!
## Round 5 — Grammaire finie du méta-pattern : états, transitions, classes, fermeture

Tout premier `p > 3` a pour état `q(p) = p mod 6 ∈ {1, 5}` (graphe fini `Q`). Les quatre
transitions `1→1, 1→5, 5→1, 5→5` se projettent EXACTEMENT sur les trois classes de gaps
`0, 4, 2 (mod 6)`. Tout pattern fini d'écarts premiers (au-delà des cas initiaux
`n = 0, 1`) est un chemin de ce graphe : aucune extension de périmètre ne peut créer un
nouvel état, une nouvelle transition ou une nouvelle classe primitive — le changement
d'échelle n'agit que sur les fréquences des chemins, jamais sur la grammaire.
-/

/-- Le troisième nombre premier est 5. -/
theorem p_two : p 2 = 5 := by
  have h1 : p 1 < p 2 := p_strictMono (by norm_num)
  have h2 : p 2 ≤ 5 :=
    p_succ_le_of_prime_gt (by norm_num : Nat.Prime 5) (by rw [p_one]; norm_num)
  have h4 : p 2 ≠ 4 := by
    intro h
    have hp := p_prime 2
    rw [h] at hp
    norm_num at hp
  rw [p_one] at h1
  omega

/-- **États de la grammaire (Mission 2, vérifié machine).** Pour `n ≥ 2` (c'est-à-dire
`p n > 3`), l'état `q(p n) = p n mod 6` appartient au graphe fini `Q = {1, 5}`. -/
theorem prime_mod6_state {n : ℕ} (hn : 2 ≤ n) : p n % 6 = 1 ∨ p n % 6 = 5 := by
  have h5 : 5 ≤ p n := by
    have h := p_strictMono.monotone hn
    rwa [p_two] at h
  have hp := p_prime n
  have h2 : p n % 2 ≠ 0 := by
    intro h
    have hd : 2 ∣ p n := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have h3 : p n % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ p n := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hd
    omega
  omega

/-- **Classes exhaustives (vérifié machine).** Chaque gap (`n ≥ 1`) appartient à l'une
des trois classes primitives `{0, 2, 4} mod 6` — alias grammatical de `gnat_class_even`. -/
theorem gap_mod6_exhaustive {n : ℕ} (hn : 1 ≤ n) :
    gnat n % 6 = 0 ∨ gnat n % 6 = 2 ∨ gnat n % 6 = 4 :=
  gnat_class_even hn

/-- **Transitions exhaustives (vérifié machine).** Toute transition entre premiers
consécutifs `> 3` est l'une des QUATRE arêtes du graphe fini `Q × Q`. -/
theorem transition_exhaustive {n : ℕ} (hn : 2 ≤ n) :
    (p n % 6 = 1 ∧ p (n + 1) % 6 = 1) ∨ (p n % 6 = 1 ∧ p (n + 1) % 6 = 5) ∨
    (p n % 6 = 5 ∧ p (n + 1) % 6 = 1) ∨ (p n % 6 = 5 ∧ p (n + 1) % 6 = 5) := by
  have h1 := prime_mod6_state hn
  have h2 := prime_mod6_state (le_trans hn (Nat.le_succ n))
  tauto

/-- **Projection transitions → classes, COMPLÈTE dans les deux sens (vérifié machine).**
Pour `n ≥ 2` : classe 0 ⟺ état conservé (`1→1` ou `5→5`) ; classe 2 ⟺ transition `5→1` ;
classe 4 ⟺ transition `1→5`. La classe du gap et la transition d'états se déterminent
mutuellement : la signature structurelle d'un pattern est exactement son chemin d'états. -/
theorem class_projection_complete {n : ℕ} (hn : 2 ≤ n) :
    (gnat n % 6 = 0 ↔ p (n + 1) % 6 = p n % 6) ∧
    (gnat n % 6 = 2 ↔ (p n % 6 = 5 ∧ p (n + 1) % 6 = 1)) ∧
    (gnat n % 6 = 4 ↔ (p n % 6 = 1 ∧ p (n + 1) % 6 = 5)) := by
  have hlt : p n < p (n + 1) := p_strictMono (show n < n + 1 by omega)
  have h1 := prime_mod6_state hn
  have h2 := prime_mod6_state (show 2 ≤ n + 1 by omega)
  unfold gnat
  omega

/-- **Tout pattern est un chemin de la grammaire (vérifié machine).** Pour `n ≥ 2` et
toute longueur `k`, chaque étape `i < k` du pattern `(g_n, …, g_{n+k−1})` relie deux
états de `Q = {1, 5}` et sa classe de gap est EXACTEMENT la projection de sa transition :
le pattern brut est représenté sans perte par son chemin d'états. -/
theorem pattern_is_grammar_path {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ∀ i < k,
      (p (n + i) % 6 = 1 ∨ p (n + i) % 6 = 5) ∧
      (p (n + i + 1) % 6 = 1 ∨ p (n + i + 1) % 6 = 5) ∧
      ((gnat (n + i) % 6 = 0 ↔ p (n + i + 1) % 6 = p (n + i) % 6) ∧
       (gnat (n + i) % 6 = 2 ↔ (p (n + i) % 6 = 5 ∧ p (n + i + 1) % 6 = 1)) ∧
       (gnat (n + i) % 6 = 4 ↔ (p (n + i) % 6 = 1 ∧ p (n + i + 1) % 6 = 5))) := by
  intro i _
  have hni : 2 ≤ n + i := le_trans hn (Nat.le_add_right n i)
  exact ⟨prime_mod6_state hni,
         prime_mod6_state (le_trans hni (Nat.le_succ _)),
         class_projection_complete hni⟩

/-- **Fermeture des familles primitives (vérifié machine).** Chaque gap (`n ≥ 1`)
appartient à EXACTEMENT une des trois classes primitives `{0, 2, 4}` : le support brut
(valeurs de gaps, patterns) peut s'enrichir indéfiniment, les familles primitives sont
closes — `F(P) = 3` pour tout périmètre `P`. -/
theorem pattern_family_closure {n : ℕ} (hn : 1 ≤ n) :
    ∃! c, c ∈ ({0, 2, 4} : Finset ℕ) ∧ gnat n % 6 = c := by
  refine ⟨gnat n % 6, ⟨?_, rfl⟩, ?_⟩
  · rcases gnat_class_even hn with h | h | h <;> simp [h]
  · rintro c ⟨_, h⟩
    exact h.symm

/-- **Théorème de fermeture de la grammaire du méta-pattern (vérifié machine).**
Il existe une grammaire finie canonique `𝔊* = (Q = {1,5}, E = Q×Q, classes {0,2,4},
projection transition→classe, poids de modes β_T/β_B/β_O)` telle que TOUT pattern fini
d'écarts premiers au-delà des cas initiaux (`n ≥ 2`) est un chemin de `𝔊*` : états dans
`Q`, classes dans `{0,2,4}`, classe et transition mutuellement déterminées. Aucune
extension de périmètre ne peut créer un nouvel état primitif, une nouvelle transition
primitive, une nouvelle classe primitive (ni donc un nouveau mode linéaire indépendant :
les modes T/B/O épuisent les 3 classes, cf. `mode_inverse`). Le changement d'échelle
n'agit que sur fréquences, poids, centrages, amplitudes, phases et restes ; le canal
RH reste le mode total T (`mode_conservation`, `mode_criterion_vonKoch_only`). -/
theorem meta_pattern_grammar_finite :
    ∀ n, 2 ≤ n → ∀ k, ∀ i < k,
      ((p (n + i) % 6 = 1 ∨ p (n + i) % 6 = 5) ∧
       (p (n + i + 1) % 6 = 1 ∨ p (n + i + 1) % 6 = 5)) ∧
      (gnat (n + i) % 6 = 0 ∨ gnat (n + i) % 6 = 2 ∨ gnat (n + i) % 6 = 4) ∧
      ((gnat (n + i) % 6 = 0 ↔ p (n + i + 1) % 6 = p (n + i) % 6) ∧
       (gnat (n + i) % 6 = 2 ↔ (p (n + i) % 6 = 5 ∧ p (n + i + 1) % 6 = 1)) ∧
       (gnat (n + i) % 6 = 4 ↔ (p (n + i) % 6 = 1 ∧ p (n + i + 1) % 6 = 5))) := by
  intro n hn k i hik
  obtain ⟨hs1, hs2, hproj⟩ := pattern_is_grammar_path hn k i hik
  exact ⟨⟨hs1, hs2⟩, gap_mod6_exhaustive (by omega), hproj⟩

/-!
## Round 6 — Rigidité spectrale du canal T : squelette de contradiction machine-vérifié

Le Round 6 formalise la STRUCTURE logique de la route directe vers RH par rigidité
spectrale du canal T. Machine-vérifiés ici : (i) la contradiction croissance
exponentielle / borne sous-exponentielle (cœur de THEOREM-F) ; (ii) le transport
discret énergie locale → énergie globale (route quadratique vers le Théorème E) ;
(iii) la symétrie fonctionnelle `ρ ↔ 1 − ρ` forçant `Re ρ = 1/2` depuis l'exclusion
unilatérale ; (iv) le bloc T UNIPOTENT du cocycle d'échelle (identité exacte, zéro
ajustement).

Claim boundary INCHANGÉE : les deux hypothèses analytiques de la route —
LEMMA-T-SPECTRAL-RIGIDITY (sous-exponentialité de l'énergie locale de T, de force
RH via le Théorème E) et LEMMA-OFFLINE-ZERO-FORCES-T-GROWTH (croissance forcée par
un zéro hors ligne, classique type Landau) — sont des PARAMÈTRES explicites des
théorèmes conditionnels, jamais des axiomes cachés. RIEN ici ne prouve RH.
-/

/-- Sous-exponentialité d'une fonctionnelle d'énergie sur l'échelle logarithmique :
`E(u) ≤ C_ε · e^{εu}` pour tout `ε > 0`. Appliquée à l'énergie locale fenêtrée du
canal T, c'est EXACTEMENT l'énoncé LEMMA-T-SPECTRAL-RIGIDITY — NON prouvé ici,
de force RH (équivalent au Théorème E). -/
def Subexponential (E : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ C > 0, ∀ u ≥ 0, E u ≤ C * Real.exp (ε * u)

/-- Croissance exponentielle de taux `a` le long d'une suite non bornée de fenêtres.
Appliquée à l'énergie locale du canal T avec `a = 2·Re ρ₀ − 1`, c'est la conclusion
de LEMMA-OFFLINE-ZERO-FORCES-T-GROWTH pour un zéro hors ligne `Re ρ₀ > 1/2`. -/
def ExponentialGrowthAlong (E : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ c > 0, ∀ N : ℝ, ∃ u ≥ N, c * Real.exp (a * u) ≤ E u

/-- **Contradiction centrale du Round 6 (vérifiée machine).** Une croissance
exponentielle de taux `a > 0` le long d'une suite non bornée contredit toute borne
sous-exponentielle : le cœur logique de THEOREM-F, intégralement formalisé. -/
theorem growth_contradicts_subexponential {E : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hsub : Subexponential E) (hgro : ExponentialGrowthAlong E a) : False := by
  obtain ⟨C, hC, hbound⟩ := hsub (a / 2) (by linarith)
  obtain ⟨c, hc, hseq⟩ := hgro
  have hCc : (0 : ℝ) < C / c := div_pos hC hc
  have hLpos : 0 < Real.log (C / c + 1) := Real.log_pos (by linarith)
  have ha' : a ≠ 0 := ne_of_gt ha
  obtain ⟨u, hu, hgrow⟩ := hseq (2 / a * Real.log (C / c + 1) + 1)
  have hNpos : (0 : ℝ) < 2 / a * Real.log (C / c + 1) + 1 := by positivity
  have hu0 : 0 ≤ u := le_trans hNpos.le hu
  have h1 : c * Real.exp (a * u) ≤ C * Real.exp (a / 2 * u) :=
    le_trans hgrow (hbound u hu0)
  have hsplit : Real.exp (a * u) = Real.exp (a / 2 * u) * Real.exp (a / 2 * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : (c * Real.exp (a / 2 * u)) * Real.exp (a / 2 * u)
      ≤ C * Real.exp (a / 2 * u) := by
    calc (c * Real.exp (a / 2 * u)) * Real.exp (a / 2 * u)
        = c * Real.exp (a * u) := by rw [hsplit]; ring
      _ ≤ C * Real.exp (a / 2 * u) := h1
  have h3 : c * Real.exp (a / 2 * u) ≤ C :=
    le_of_mul_le_mul_right h2 (Real.exp_pos _)
  have hmono : Real.exp (a / 2 * (2 / a * Real.log (C / c + 1) + 1))
      ≤ Real.exp (a / 2 * u) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu (by linarith))
  have hval : a / 2 * (2 / a * Real.log (C / c + 1) + 1)
      = Real.log (C / c + 1) + a / 2 := by
    field_simp
  have hexpN : Real.exp (a / 2 * (2 / a * Real.log (C / c + 1) + 1))
      = (C / c + 1) * Real.exp (a / 2) := by
    rw [hval, Real.exp_add, Real.exp_log (by linarith)]
  have h4 : c * ((C / c + 1) * Real.exp (a / 2)) ≤ C := by
    rw [← hexpN]
    exact le_trans (mul_le_mul_of_nonneg_left hmono hc.le) h3
  have hone : (1 : ℝ) ≤ Real.exp (a / 2) := by
    have := Real.add_one_le_exp (a / 2); linarith
  have h6 : c * (C / c + 1) = C + c := by field_simp
  have h7 : (c * (C / c + 1)) * 1 ≤ (c * (C / c + 1)) * Real.exp (a / 2) :=
    mul_le_mul_of_nonneg_left hone (by positivity)
  have h8 : c * ((C / c + 1) * Real.exp (a / 2))
      = (c * (C / c + 1)) * Real.exp (a / 2) := by ring
  rw [h8] at h4
  have hfin : C + c ≤ C := by
    calc C + c = (c * (C / c + 1)) * 1 := by rw [h6]; ring
      _ ≤ (c * (C / c + 1)) * Real.exp (a / 2) := h7
      _ ≤ C := h4
  linarith

/-- **Transport discret énergie locale → énergie globale (vérifié machine).**
Si l'énergie locale par fenêtre est sous-exponentielle (`E_n ≤ C·e^{εn}`), alors
l'énergie globale pondérée `Σ_{n<N} e^{2n}·E_n ≤ N·C·e^{(2+ε)N}` : squelette
discret de LEMMA-LOCAL-T-ENERGY-TO-GLOBAL-VT — la rigidité locale du canal T donne
la borne `V_T(X) ≪ X^{2+ε}` du Théorème E (route quadratique). -/
theorem local_energy_to_global_discrete (Egrid : ℕ → ℝ) (C ε : ℝ)
    (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hloc : ∀ n : ℕ, Egrid n ≤ C * Real.exp (ε * n)) (N : ℕ) :
    ∑ n ∈ range N, Real.exp (2 * n) * Egrid n
      ≤ N * (C * Real.exp ((2 + ε) * N)) := by
  have hterm : ∀ n ∈ range N,
      Real.exp (2 * n) * Egrid n ≤ C * Real.exp ((2 + ε) * N) := by
    intro n hn
    have hnN : (n : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.mem_range.mp hn).le
    have h1 : Real.exp (2 * n) * Egrid n
        ≤ Real.exp (2 * n) * (C * Real.exp (ε * n)) :=
      mul_le_mul_of_nonneg_left (hloc n) (Real.exp_pos _).le
    have h2 : Real.exp (2 * (n : ℝ)) * (C * Real.exp (ε * (n : ℝ)))
        = C * Real.exp ((2 + ε) * (n : ℝ)) := by
      rw [show Real.exp (2 * (n : ℝ)) * (C * Real.exp (ε * (n : ℝ)))
          = C * (Real.exp (2 * (n : ℝ)) * Real.exp (ε * (n : ℝ))) from by ring,
        ← Real.exp_add]
      congr 2
      ring
    have h3 : C * Real.exp ((2 + ε) * (n : ℝ)) ≤ C * Real.exp ((2 + ε) * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnN (by linarith))) hC
    calc Real.exp (2 * n) * Egrid n
        ≤ Real.exp (2 * n) * (C * Real.exp (ε * n)) := h1
      _ = C * Real.exp ((2 + ε) * (n : ℝ)) := h2
      _ ≤ C * Real.exp ((2 + ε) * (N : ℝ)) := h3
  calc ∑ n ∈ range N, Real.exp (2 * n) * Egrid n
      ≤ ∑ _n ∈ range N, C * Real.exp ((2 + ε) * (N : ℝ)) := Finset.sum_le_sum hterm
    _ = N * (C * Real.exp ((2 + ε) * (N : ℝ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **La symétrie fonctionnelle force la ligne critique (vérifié machine).**
Si l'ensemble des zéros est stable par `ρ ↦ 1 − ρ` (équation fonctionnelle de ζ)
et si aucun zéro n'a `Re ρ > 1/2` (exclusion unilatérale), alors TOUT zéro vérifie
`Re ρ = 1/2`. -/
theorem functional_symmetry_forces_half (Z : Set ℂ)
    (hsym : ∀ ρ ∈ Z, (1 - ρ) ∈ Z) (hupper : ∀ ρ ∈ Z, ρ.re ≤ 1 / 2) :
    ∀ ρ ∈ Z, ρ.re = 1 / 2 := by
  intro ρ hρ
  have h1 := hupper ρ hρ
  have h2 := hupper (1 - ρ) (hsym ρ hρ)
  rw [Complex.sub_re, Complex.one_re] at h2
  linarith

/-- **Bloc T du cocycle d'échelle : UNIPOTENT, dérivé sans ajustement (vérifié
machine).** Pour `1 ≤ m₁ ≤ m₂` : `T(m₂) = 1·T(m₁) + (R(m₂) − R(m₁))`. Le bloc T
de l'opérateur d'échelle est le scalaire EXACT 1 (conséquence de la conservation
`mode_conservation`) et le reste `E_{λ,T}` est EXACTEMENT l'incrément du résidu R :
le produit de cocycle du bloc T est trivialement borné (≡ 1). TOUTE la difficulté
de LEMMA-SCALE-COCYCLE-T-SUBEXPONENTIAL vit dans l'accumulation des restes —
c'est-à-dire OBL-RH-1, de force RH. -/
theorem T_cocycle_increment {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (h12 : m₁ ≤ m₂) :
    Tmode m₂ = 1 * Tmode m₁ + (R m₂ - R m₁) := by
  rw [mode_conservation m₂ (le_trans h1 h12), mode_conservation m₁ h1]
  ring

/-- **THEOREM-F, exclusion unilatérale (vérifié machine, CONDITIONNEL).** Si
l'énergie E est sous-exponentielle (hypothèse nommée LEMMA-T-SPECTRAL-RIGIDITY —
NON prouvée, force RH) et si tout zéro hors ligne force une croissance de taux
`2·Re ρ − 1 > 0` (hypothèse nommée LEMMA-OFFLINE-ZERO-FORCES-T-GROWTH — classique
type Landau, formule explicite fenêtrée), alors aucun zéro n'a `Re ρ > 1/2`. -/
theorem theoremF_offline_exclusion (Z : Set ℂ) (E : ℝ → ℝ)
    (hrigid : Subexponential E)
    (hforce : ∀ ρ ∈ Z, 1 / 2 < ρ.re → ExponentialGrowthAlong E (2 * ρ.re - 1)) :
    ∀ ρ ∈ Z, ρ.re ≤ 1 / 2 := by
  intro ρ hρ
  by_contra hcon
  push_neg at hcon
  exact growth_contradicts_subexponential (by linarith)
    hrigid (hforce ρ hρ hcon)

/-- **THEOREM-F (vérifié machine, CONDITIONNEL).** Rigidité sous-exponentielle du
canal T + croissance forcée par tout zéro hors ligne + symétrie fonctionnelle ⟹
tous les zéros sur la ligne critique. Les hypothèses analytiques sont des
PARAMÈTRES explicites : la chaîne logique est intégralement machine-vérifiée et la
frontière ouverte est exactement `hrigid` (LEMMA-T-SPECTRAL-RIGIDITY, de force RH
via le Théorème E) et `hforce` (LEMMA-OFFLINE-ZERO-FORCES-T-GROWTH, classique).
RIEN ici ne prouve RH : ce théorème IDENTIFIE le lemme bloquant exact. -/
theorem theoremF_RH_from_T_spectral_rigidity (Z : Set ℂ) (E : ℝ → ℝ)
    (hrigid : Subexponential E)
    (hforce : ∀ ρ ∈ Z, 1 / 2 < ρ.re → ExponentialGrowthAlong E (2 * ρ.re - 1))
    (hsym : ∀ ρ ∈ Z, (1 - ρ) ∈ Z) :
    ∀ ρ ∈ Z, ρ.re = 1 / 2 :=
  functional_symmetry_forces_half Z hsym (theoremF_offline_exclusion Z E hrigid hforce)

/-!
## Round 8 — Chaîne exacte gap → T, somme de chemin, et OBSTRUCTION de finitude

L'incrément du mode total est EXACTEMENT le résidu de Chebyshev du gap réel :
`ΔT_n = g_n − log p_n` (`T_increment_eq_gap_residual`). La somme de chemin télescope
exactement (`T_path_sum`, `T_path_concatenation`). Deux occurrences possédant la même
projection modulo 6 peuvent avoir des incréments différents.
Cette projection seule ne détermine pas `ΔT_n`. `rh_claimed=false`.
-/

/-- Le quatrième nombre premier est 7. -/
theorem p_three : p 3 = 7 := by
  have h1 : p 2 < p 3 := p_strictMono (by norm_num)
  have h2 : p 3 ≤ 7 :=
    p_succ_le_of_prime_gt (by norm_num : Nat.Prime 7) (by rw [p_two]; norm_num)
  have h6 : p 3 ≠ 6 := by
    intro h; have hp := p_prime 3; rw [h] at hp; norm_num at hp
  rw [p_two] at h1; omega

/-- Le cinquième nombre premier est 11. -/
theorem p_four : p 4 = 11 := by
  have h1 : p 3 < p 4 := p_strictMono (by norm_num)
  have h2 : p 4 ≤ 11 :=
    p_succ_le_of_prime_gt (by norm_num : Nat.Prime 11) (by rw [p_three]; norm_num)
  have h8 : p 4 ≠ 8 := by intro h; have hp := p_prime 4; rw [h] at hp; norm_num at hp
  have h9 : p 4 ≠ 9 := by intro h; have hp := p_prime 4; rw [h] at hp; norm_num at hp
  have h10 : p 4 ≠ 10 := by intro h; have hp := p_prime 4; rw [h] at hp; norm_num at hp
  rw [p_three] at h1; omega

/-- Le sixième nombre premier est 13. -/
theorem p_five : p 5 = 13 := by
  have h1 : p 4 < p 5 := p_strictMono (by norm_num)
  have h2 : p 5 ≤ 13 :=
    p_succ_le_of_prime_gt (by norm_num : Nat.Prime 13) (by rw [p_four]; norm_num)
  have h12 : p 5 ≠ 12 := by intro h; have hp := p_prime 5; rw [h] at hp; norm_num at hp
  rw [p_four] at h1; omega

/-- **ΔT exact (vérifié machine).** Pour `n ≥ 1`, l'incrément du mode total est
EXACTEMENT le résidu de Chebyshev du gap réel : `T_{n+1} − T_n = g_n − log p_n`. La
structure de pattern/famille est une fonction des gaps ; elle ne modifie pas cet
incrément. -/
theorem T_increment_eq_gap_residual {n : ℕ} (hn : 1 ≤ n) :
    Tmode (n + 1) - Tmode n = (g n : ℝ) - Real.log (p n) := by
  rw [mode_conservation (n + 1) (le_trans hn (Nat.le_succ n)), mode_conservation n hn]
  have hR : R (n + 1) = R n + ((g n : ℝ) - Real.log (p n)) := by
    unfold R; rw [Finset.sum_range_succ]
  rw [hR]; ring

/-- **Somme de chemin exacte (télescopage, vérifié machine).** Pour `1 ≤ a ≤ b`,
`T_b − T_a = Σ_{a ≤ n < b} (g_n − log p_n)`. -/
theorem T_path_sum {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Tmode b - Tmode a
      = ∑ n ∈ Finset.Ico a b, ((g n : ℝ) - Real.log (p n)) := by
  rw [mode_conservation b (le_trans ha hab), mode_conservation a ha,
      Finset.sum_Ico_eq_sub _ hab]
  unfold R; ring

/-- **Concaténation de chemins (vérifié machine).** Les incréments de T se composent
additivement le long d'une subdivision, sans terme de jonction. -/
theorem T_path_concatenation {a b c : ℕ} :
    (Tmode b - Tmode a) + (Tmode c - Tmode b) = Tmode c - Tmode a := by ring

/-!
### Round 10 — correction canonique du canal `T`

Le runner Round 9A additionnait le gap impair initial `a₀ = g₀ - log p₀`, donc il calculait le
résidu global `R`. Le mode canonique `T` commence à `n = 1`; son premier saut est `a₁` en
`p₂ = 5`. Les lemmes ci-dessous formalisent cette frontière exacte sans introduire de borne de
rigidité.
-/

/-- Incrément arithmétique canonique `a_n = g_n - log p_n`. -/
noncomputable def aT (n : ℕ) : ℝ := (g n : ℝ) - Real.log (p n)

/-- Le mode `T` vaut zéro juste avant le premier gap pair : `Tmode 1 = 0`. -/
theorem Tmode_one : Tmode 1 = 0 := by
  have hmc := mode_conservation 1 (by norm_num)
  have hR : R 1 = (g 0 : ℝ) - Real.log (p 0) := by
    unfold R
    simp
  rw [hmc, hR]
  ring

/-- **Somme canonique de `T` à partir de `n=1` (vérifié machine).**
Pour `m ≥ 1`, le gap initial `a₀ = 1 - log 2` est exclu du mode `T`. -/
theorem Tmode_as_sum_from_one {m : ℕ} (hm : 1 ≤ m) :
    Tmode m = ∑ n ∈ Finset.Ico 1 m, aT n := by
  have h := T_path_sum (a := 1) (b := m) (by norm_num) hm
  simpa [Tmode_one, aT] using h

/-- Extension réelle canonique du mode `T`, définie par une somme finie bornée.
Seuls les incréments `n ≥ 1` dont le saut `p_{n+1}` est déjà passé contribuent. -/
noncomputable def TReal (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Ico 1 (Nat.floor x + 1)).filter (fun n => ((p (n + 1) : ℝ) ≤ x)), aT n

/-- Ancien nom indexé, conservé comme alias de compatibilité : valeur réelle au point premier. -/
noncomputable def TRealPrimeIndex (m : ℕ) : ℝ := TReal (p m)

/-- **Valeur de l'extension réelle aux points premiers (vérifié machine).**
Pour `m ≥ 1`, `TReal(p_m) = Tmode(m)`. -/
theorem TReal_at_prime {m : ℕ} (hm : 1 ≤ m) :
    TReal (p m) = Tmode m := by
  rw [Tmode_as_sum_from_one hm]
  unfold TReal
  rw [Nat.floor_natCast]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · intro h
    rcases h with ⟨hrange, hp_le⟩
    rcases hrange with ⟨h1n, _hnrange⟩
    refine ⟨h1n, ?_⟩
    by_contra hnot
    have hmn : m ≤ n := Nat.le_of_not_gt hnot
    have hltp : p m < p (n + 1) := p_strictMono (by omega)
    have hple : p (n + 1) ≤ p m := by exact_mod_cast hp_le
    omega
  · intro h
    rcases h with ⟨h1n, hnm⟩
    refine ⟨⟨h1n, ?_⟩, ?_⟩
    · have hmp : m ≤ p m := le_p m
      omega
    · have hidx : n + 1 ≤ m := by omega
      have hp_le : p (n + 1) ≤ p m := p_strictMono.monotone hidx
      exact_mod_cast hp_le

/-- **Constance entre deux premiers consécutifs (vérifié machine).**
Si `p_m ≤ x < p_{m+1}`, l'extension en escalier vaut réellement `Tmode m`. -/
theorem TReal_between_consecutive_primes {m : ℕ} {x : ℝ} (hm : 1 ≤ m)
    (hx : (p m : ℝ) ≤ x ∧ x < (p (m + 1) : ℝ)) :
    TReal x = Tmode m := by
  rw [Tmode_as_sum_from_one hm]
  unfold TReal
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · intro h
    rcases h with ⟨hrange, hp_le_x⟩
    rcases hrange with ⟨h1n, _hnrange⟩
    refine ⟨h1n, ?_⟩
    by_contra hnot
    have hmn : m ≤ n := Nat.le_of_not_gt hnot
    have hp_m1_le : p (m + 1) ≤ p (n + 1) := p_strictMono.monotone (by omega)
    have hp_m1_le_x : (p (m + 1) : ℝ) ≤ x := by
      have hp_m1_le_real : (p (m + 1) : ℝ) ≤ p (n + 1) := by exact_mod_cast hp_m1_le
      exact le_trans hp_m1_le_real hp_le_x
    linarith [hx.2]
  · intro h
    rcases h with ⟨h1n, hnm⟩
    refine ⟨⟨h1n, ?_⟩, ?_⟩
    · have hn_le_m : n ≤ m := Nat.le_of_lt hnm
      have hm_le_pm : m ≤ p m := le_p m
      have hn_le_x : (n : ℝ) ≤ x := by
        have hn_le_pm : n ≤ p m := le_trans hn_le_m hm_le_pm
        exact le_trans (by exact_mod_cast hn_le_pm) hx.1
      have hn_floor : n ≤ Nat.floor x := Nat.le_floor hn_le_x
      omega
    · have hidx : n + 1 ≤ m := by omega
      have hp_le : p (n + 1) ≤ p m := p_strictMono.monotone hidx
      exact le_trans (by exact_mod_cast hp_le) hx.1

/-- Ancien nom Round 9A, maintenant relié à la vraie fonction réelle. -/
theorem T_real_at_prime {m : ℕ} (hm : 1 ≤ m) :
    TRealPrimeIndex m = Tmode m := by
  unfold TRealPrimeIndex
  exact TReal_at_prime hm

/-- Ancien nom Round 9A : l'hypothèse d'intervalle est utilisée via `TReal`. -/
theorem T_real_between_primes {m x : ℕ} (hm : 1 ≤ m)
    (hx : p m ≤ x ∧ x < p (m + 1)) :
    TReal (x : ℝ) = Tmode m :=
  TReal_between_consecutive_primes hm (by
    constructor
    · exact_mod_cast hx.1
    · exact_mod_cast hx.2)

/-- **Saut canonique de `T` (vérifié machine).**
Pour `n ≥ 1`, le saut `a_n` se produit au point `p_{n+1}`. -/
theorem T_real_jump {n : ℕ} (hn : 1 ≤ n) :
    Tmode (n + 1) - Tmode n = aT n := by
  unfold aT
  exact T_increment_eq_gap_residual hn

/-- **Saut réel au prochain premier (vérifié machine).**
La valeur réelle gagne exactement `a_n` entre `p_n` et `p_{n+1}`. -/
theorem TReal_jump_at_next_prime {n : ℕ} (hn : 1 ≤ n) :
    TReal (p (n + 1)) - TReal (p n) = aT n := by
  rw [TReal_at_prime (by omega : 1 ≤ n + 1), TReal_at_prime hn]
  exact T_real_jump hn

/-- **Zéro avant le premier gap pair (vérifié machine).**
Pour tout réel `x < 5`, aucun saut `n ≥ 1` n'a encore contribué. -/
theorem TReal_zero_before_five {x : ℝ} (hx : x < 5) : TReal x = 0 := by
  unfold TReal
  apply Finset.sum_eq_zero
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Ico] at hn
  rcases hn with ⟨hrange, hp_le_x⟩
  have h1n : 1 ≤ n := hrange.1
  have hp5 : (5 : ℝ) ≤ p (n + 1) := by
    have hp_nat : p 2 ≤ p (n + 1) := p_strictMono.monotone (by omega)
    rw [p_two] at hp_nat
    exact_mod_cast hp_nat
  linarith

/-- Ancien nom indexé : avant `p₂ = 5`, la valeur au point `p₁ = 3` est nulle. -/
theorem T_real_zero_before_first_even_gap : TRealPrimeIndex 1 = 0 := by
  unfold TRealPrimeIndex
  rw [TReal_at_prime (by norm_num : 1 ≤ 1), Tmode_one]

/-- **Identité cumulative canonique (vérifié machine).**
La valeur au point `p_m` est exactement la somme des incréments `a_n` avec `1 ≤ n < m`. -/
theorem T_real_cumulative_identity {m : ℕ} (hm : 1 ≤ m) :
    TReal (p m) = ∑ n ∈ Finset.Ico 1 m, aT n := by
  rw [TReal_at_prime hm, Tmode_as_sum_from_one hm]

/-- Alias demandé explicitement : au point premier `p_m`, `TReal` égale `Tmode`. -/
theorem TReal_equals_Tmode_at_prime {m : ℕ} (hm : 1 ≤ m) :
    TReal (p m) = Tmode m :=
  TReal_at_prime hm

/-- **Audit Round 9A : le signal cumulé incluant `a₀` est `R`, pas `T` (vérifié machine).**
Pour `m ≥ 1`, `R m = Tmode m + (g₀ - log p₀)`. -/
theorem round9A_signal_eq_Tmode_plus_boundary {m : ℕ} (hm : 1 ≤ m) :
    R m = Tmode m + ((g 0 : ℝ) - Real.log (p 0)) := by
  rw [mode_conservation m hm]
  ring

/-- Même correction exprimée via l'extension indexée : le signal Round 9A vaut
`T_R(p_m) + a₀`. -/
theorem round9A_signal_eq_T_real_plus_a0 {m : ℕ} (hm : 1 ≤ m) :
    R m = TReal (p m) + ((g 0 : ℝ) - Real.log (p 0)) := by
  rw [TReal_at_prime hm]
  exact round9A_signal_eq_Tmode_plus_boundary hm

/-- **Obstruction modulo 6 (vérifié machine).** Deux occurrences possédant la même projection
modulo 6 peuvent avoir des incréments différents.
Cette projection seule ne détermine pas `ΔT_n`. -/
theorem T_increment_not_grammar_function :
    ∃ n₁ n₂ : ℕ, 2 ≤ n₁ ∧ 2 ≤ n₂ ∧
      p n₁ % 6 = p n₂ % 6 ∧ p (n₁ + 1) % 6 = p (n₂ + 1) % 6 ∧
      gnat n₁ % 6 = gnat n₂ % 6 ∧
      Tmode (n₁ + 1) - Tmode n₁ ≠ Tmode (n₂ + 1) - Tmode n₂ := by
  refine ⟨2, 4, le_refl 2, by norm_num, ?_, ?_, ?_, ?_⟩
  · have a := p_two; have b := p_four; omega
  · show p 3 % 6 = p 5 % 6
    have a := p_three; have b := p_five; omega
  · show gnat 2 % 6 = gnat 4 % 6
    have e2 : gnat 2 = 2 := by
      have hh : p 3 - p 2 = 2 := by rw [p_three, p_two]
      exact hh
    have e4 : gnat 4 = 2 := by
      have hh : p 5 - p 4 = 2 := by rw [p_five, p_four]
      exact hh
    rw [e2, e4]
  · rw [T_increment_eq_gap_residual (by norm_num : (1 : ℕ) ≤ 2),
        T_increment_eq_gap_residual (by norm_num : (1 : ℕ) ≤ 4)]
    have g2 : (g 2 : ℝ) = 2 := by
      have h : g 2 = 2 := by
        have hh : (p 3 : ℤ) - (p 2 : ℤ) = 2 := by rw [p_three, p_two]; norm_num
        exact hh
      rw [h]; norm_num
    have g4 : (g 4 : ℝ) = 2 := by
      have h : g 4 = 2 := by
        have hh : (p 5 : ℤ) - (p 4 : ℤ) = 2 := by rw [p_five, p_four]; norm_num
        exact hh
      rw [h]; norm_num
    rw [g2, g4, p_two, p_four]
    intro h
    have hlog : Real.log (5 : ℕ) = Real.log (11 : ℕ) := by push_cast at h ⊢; linarith
    have hx := congrArg Real.exp hlog
    rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num)] at hx
    norm_num at hx

/-!
## Round 9 — Portée exacte, incrément normalisé, et rigidité spectrale d'échelle

Corrections et extensions du Round 8. (1) L'obstruction du Round 8 porte EXACTEMENT sur la
projection modulo 6 seule — `T_increment_not_mod6_projection_function` (renommage de portée) —
et NE ferme PAS l'état complet du méta-pattern : les deux occurrences y ont une ÉCHELLE et une
densité locale distinctes (`round8_examples_have_distinct_scale`,
`round8_examples_have_distinct_density_state`,
`round8_obstruction_does_not_apply_to_full_meta_state`). (2) L'incrément se factorise
exactement en échelle déterministe × fluctuation normalisée : `ΔT_n = log p_n · η_n`
(`normalized_T_increment_identity`). (3) L'action d'échelle `U ↦ U + a` sur le mode d'un zéro
`f_ρ(U) = c·e^{(ρ−½)U}` est diagonale de valeur propre exacte `e^{(ρ−½)a}`
(`zero_mode_scale_eigenvalue`), de module `e^{a(Re ρ−½)}` (`zero_scale_eigenvalue_abs`), avec
loi de cocycle exacte (`scale_state_composition`, `density_scale_cocycle`). (4) Une borne
SOUS-EXPONENTIELLE de l'opérateur d'échelle sous itération force `|λ_ρ| ≤ 1`
(`subexponential_operator_excludes_eigenvalue_gt_one`), donc `Re ρ ≤ ½` ; la symétrie
fonctionnelle donne alors `Re ρ = ½` (`functional_symmetry_forces_exact_half`,
`RH_from_density_order_scale_rigidity`). La chaîne logique est intégralement machine-vérifiée ;
la SEULE frontière ouverte est l'hypothèse de rigidité sous-exponentielle de l'opérateur — c'est
EXACTEMENT LEMMA-T-SPECTRAL-RIGIDITY, de force RH via le Théorème E. RIEN ici ne prouve RH.
`rh_claimed=false`. -/

/-- **Portée exacte de l'obstruction du Round 8 (vérifié machine).** L'incrément `ΔT_n` n'est
pas déterminé par la seule projection modulo 6 `(p_n mod 6, p_{n+1} mod 6, g_n mod 6)`. C'est
le renommage de portée exacte de `T_increment_not_grammar_function` : l'obstruction est
mod-6-projective, non pas « toute grammaire finie ». -/
theorem T_increment_not_mod6_projection_function :
    ∃ n₁ n₂ : ℕ, 2 ≤ n₁ ∧ 2 ≤ n₂ ∧
      p n₁ % 6 = p n₂ % 6 ∧ p (n₁ + 1) % 6 = p (n₂ + 1) % 6 ∧
      gnat n₁ % 6 = gnat n₂ % 6 ∧
      Tmode (n₁ + 1) - Tmode n₁ ≠ Tmode (n₂ + 1) - Tmode n₂ :=
  T_increment_not_grammar_function

/-- **Les deux témoins du Round 8 ont des ÉCHELLES distinctes (vérifié machine).**
`u_2 = log p_2 = log 5 ≠ log 11 = log p_4 = u_4`. La hauteur `u_n = log p_n` sépare deux
occurrences que la projection modulo 6 confond. -/
theorem round8_examples_have_distinct_scale :
    Real.log (p 2) ≠ Real.log (p 4) := by
  rw [p_two, p_four]
  intro h
  have hx := congrArg Real.exp h
  rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num)] at hx
  norm_num at hx

/-- **Les deux témoins ont des densités locales distinctes (vérifié machine).** La densité
locale `d_n = 1/log p_n` diffère : `1/log 5 ≠ 1/log 11`. Le contexte de densité fait donc partie
de l'état complet qui sépare les deux occurrences. -/
theorem round8_examples_have_distinct_density_state :
    (1 : ℝ) / Real.log (p 2) ≠ 1 / Real.log (p 4) := by
  rw [one_div, one_div]
  intro h
  exact round8_examples_have_distinct_scale (inv_injective h)

/-- **L'obstruction mod-6 ne s'applique pas à l'état complet (vérifié machine).** Les deux
témoins partagent la projection modulo 6 mais diffèrent en échelle : un état du méta-pattern
CONTENANT la hauteur (échelle) les distingue. L'obstruction du Round 8 est donc strictement
mod-6-projective. -/
theorem round8_obstruction_does_not_apply_to_full_meta_state :
    p 2 % 6 = p 4 % 6 ∧ Real.log (p 2) ≠ Real.log (p 4) :=
  ⟨by rw [p_two, p_four], round8_examples_have_distinct_scale⟩

/-- **État ordonné fidèle (vérifié machine).** L'assignation `n ↦ 𝔐_n` est injective en `n` :
l'ordre exact des premiers détermine l'indice. Le méta-pattern est un objet ordonné
déterministe, pas une variable aléatoire. -/
theorem ordered_meta_state_injective {n m : ℕ} (h : p n = p m) : n = m :=
  p_strictMono.injective h

/-- **Factorisation échelle × fluctuation (vérifié machine).** Pour `n ≥ 1`,
`ΔT_n = T_{n+1} − T_n = log p_n · η_n` avec l'incrément normalisé `η_n = g_n/log p_n − 1`. La
partie déterministe `log p_n` (loi des nombres premiers, densité locale) est séparée
exactement de la fluctuation ordonnée `η_n`. -/
theorem normalized_T_increment_identity {n : ℕ} (hn : 1 ≤ n) :
    Tmode (n + 1) - Tmode n
      = Real.log (p n) * ((g n : ℝ) / Real.log (p n) - 1) := by
  have h1 : (1 : ℝ) < (p n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le one_lt_two (two_le_p n)
  have hlog : Real.log (p n) ≠ 0 := ne_of_gt (Real.log_pos h1)
  rw [T_increment_eq_gap_residual hn, mul_sub, mul_one, mul_div_assoc',
      mul_comm (Real.log (p n)) ((g n : ℝ)), mul_div_assoc, div_self hlog, mul_one]

/-- **Valeur propre exacte de l'action d'échelle sur un mode de zéro (vérifié machine).**
Le mode `f_ρ(U) = c·e^{(ρ−½)U}` associé au zéro `ρ` vérifie `f_ρ(U+a) = e^{(ρ−½)a}·f_ρ(U)` :
l'action d'échelle `U ↦ U+a` est DIAGONALE, de valeur propre exacte `λ_ρ(a) = e^{(ρ−½)a}`.
C'est l'entrelacement arithmétique↔spectral au niveau du mode : `𝓔·𝓤_a = 𝓢_a·𝓔`. -/
theorem zero_mode_scale_eigenvalue (ρ c : ℂ) (a U : ℝ) :
    c * Complex.exp ((ρ - ((1 / 2 : ℝ) : ℂ)) * (((U + a : ℝ)) : ℂ))
      = Complex.exp ((ρ - ((1 / 2 : ℝ) : ℂ)) * (a : ℂ))
        * (c * Complex.exp ((ρ - ((1 / 2 : ℝ) : ℂ)) * (U : ℂ))) := by
  have hcast : (((U + a : ℝ)) : ℂ) = (U : ℂ) + (a : ℂ) := by push_cast; ring
  rw [hcast, mul_add, Complex.exp_add]; ring

/-- **Module exact de la valeur propre d'échelle (vérifié machine).**
`|λ_ρ(a)| = |e^{(ρ−½)a}| = e^{a(Re ρ − ½)}`. Le module dépend UNIQUEMENT de la partie réelle du
zéro : c'est le pont exact vers la ligne critique. -/
theorem zero_scale_eigenvalue_abs (ρ : ℂ) (a : ℝ) :
    ‖Complex.exp ((ρ - ((1 / 2 : ℝ) : ℂ)) * (a : ℂ))‖
      = Real.exp (a * (ρ.re - 1 / 2)) := by
  rw [Complex.norm_exp]
  congr 1
  rw [Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
  ring

/-- **Loi de composition d'échelle (cocycle additif, vérifié machine).**
`λ_ρ(a+b) = λ_ρ(a)·λ_ρ(b)` : l'opérateur d'échelle satisfait `𝓤_{a+b} = 𝓤_a 𝓤_b` sur chaque
mode de zéro. Loi de groupe à un paramètre, dérivée sans ajustement. -/
theorem scale_state_composition (ρ : ℂ) (a b : ℝ) :
    Complex.exp ((ρ - ((1 / 2 : ℝ) : ℂ)) * (((a + b : ℝ)) : ℂ))
      = Complex.exp ((ρ - ((1 / 2 : ℝ) : ℂ)) * (a : ℂ))
        * Complex.exp ((ρ - ((1 / 2 : ℝ) : ℂ)) * (b : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Cocycle d'échelle itéré (densité-normalisé, vérifié machine).**
`λ_ρ(a)^k = e^{k·(ρ−½)a}` : la `k`-ième itération de l'opérateur d'échelle agit sur le mode par
la puissance `k` de la valeur propre. C'est la loi de cocycle sous itération, normalisée par la
densité d'échelle `a = log(e^a)`. -/
theorem density_scale_cocycle (ρ : ℂ) (a : ℝ) (k : ℕ) :
    (Complex.exp ((ρ - ((1 / 2 : ℝ) : ℂ)) * (a : ℂ))) ^ k
      = Complex.exp ((k : ℂ) * ((ρ - ((1 / 2 : ℝ) : ℂ)) * (a : ℂ))) := by
  rw [← Complex.exp_nat_mul]

/-- **Une borne sous-exponentielle sous itération force le module `≤ 1` (vérifié machine).**
Si `r ≥ 0` et pour tout `ε > 0` il existe `C` avec `r^k ≤ C·e^{εk}` pour tout entier `k`, alors
`r ≤ 1`. Appliqué à `r = |λ_ρ(a)| = e^{a(Re ρ−½)}` (avec la borne d'opérateur d'échelle),
c'est l'exclusion de toute valeur propre de module `> 1`. -/
theorem subexponential_operator_excludes_eigenvalue_gt_one {r : ℝ} (hr : 0 < r)
    (hsub : ∀ ε > 0, ∃ C > 0, ∀ k : ℕ, r ^ k ≤ C * Real.exp (ε * k)) : r ≤ 1 := by
  by_contra hcon
  push_neg at hcon
  have hlogr : 0 < Real.log r := Real.log_pos hcon
  have hhalf : 0 < Real.log r / 2 := by linarith
  obtain ⟨C, hC, hb⟩ := hsub (Real.log r / 2) hhalf
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.log C / (Real.log r / 2))
  set s : ℝ := (Real.log r / 2) * (k : ℝ) with hs
  have hbk := hb k
  have hrk : r ^ k = Real.exp (s + s) := by
    rw [← Real.exp_log hr, ← Real.exp_nat_mul]
    congr 1
    rw [hs]; ring
  rw [hrk, Real.exp_add] at hbk
  have hes : Real.exp (Real.log r / 2 * (k : ℝ)) = Real.exp s := by rw [hs]
  rw [hes] at hbk
  have hexppos : 0 < Real.exp s := Real.exp_pos s
  have hle : Real.exp s ≤ C := le_of_mul_le_mul_right hbk hexppos
  have hgt : C < Real.exp s := by
    rw [hs, ← Real.exp_log hC]
    apply Real.exp_lt_exp.mpr
    rw [div_lt_iff₀ hhalf] at hk
    linarith [hk, mul_comm ((k : ℝ)) (Real.log r / 2)]
  linarith

/-- **Rigidité d'opérateur ⟹ module de valeur propre `≤ 1` (vérifié machine, CONDITIONNEL).**
Si l'opérateur d'échelle est sous-exponentiel sur le mode du zéro `ρ` (hypothèse nommée
LEMMA-T-SPECTRAL-RIGIDITY — NON prouvée, de force RH), alors `|λ_ρ(a)| = e^{a(Re ρ−½)} ≤ 1`. -/
theorem eigenvalue_modulus_le_one_of_operator_subexp (ρ : ℂ) (a : ℝ)
    (hsub : ∀ ε > 0, ∃ C > 0, ∀ k : ℕ,
        (Real.exp (a * (ρ.re - 1 / 2))) ^ k ≤ C * Real.exp (ε * k)) :
    Real.exp (a * (ρ.re - 1 / 2)) ≤ 1 :=
  subexponential_operator_excludes_eigenvalue_gt_one (Real.exp_pos _) hsub

/-- **La symétrie fonctionnelle force la ligne critique exacte (vérifié machine).** Alias de
portée : si les zéros sont stables par `ρ ↦ 1−ρ` et qu'aucun n'a `Re ρ > ½`, tout zéro vérifie
`Re ρ = ½`. -/
theorem functional_symmetry_forces_exact_half (Z : Set ℂ)
    (hsym : ∀ ρ ∈ Z, (1 - ρ) ∈ Z) (hupper : ∀ ρ ∈ Z, ρ.re ≤ 1 / 2) :
    ∀ ρ ∈ Z, ρ.re = 1 / 2 :=
  functional_symmetry_forces_half Z hsym hupper

/-- **RH depuis la rigidité d'échelle densité-ordonnée (vérifié machine, CONDITIONNEL).**
Soit `a > 0`. Si l'ensemble des zéros non triviaux `Z` est stable par symétrie fonctionnelle
`ρ ↦ 1−ρ`, et si la rigidité de l'opérateur d'échelle force `|λ_ρ(a)| = e^{a(Re ρ−½)} ≤ 1` pour
tout `ρ ∈ Z` (hypothèse `hrigid` = LEMMA-T-SPECTRAL-RIGIDITY, OUVERTE, de force RH), alors tout
zéro vérifie `Re ρ = ½`. La chaîne `rigidité ⟹ module ≤ 1 ⟹ Re ρ ≤ ½ ⟹ (symétrie) Re ρ = ½`
est intégralement machine-vérifiée ; l'hypothèse analytique `hrigid` est un PARAMÈTRE explicite.
RIEN ici ne prouve RH : ce théorème IDENTIFIE la frontière ouverte exacte. -/
theorem RH_from_density_order_scale_rigidity (Z : Set ℂ) (a : ℝ) (ha : 0 < a)
    (hsym : ∀ ρ ∈ Z, (1 - ρ) ∈ Z)
    (hrigid : ∀ ρ ∈ Z, Real.exp (a * (ρ.re - 1 / 2)) ≤ 1) :
    ∀ ρ ∈ Z, ρ.re = 1 / 2 := by
  apply functional_symmetry_forces_exact_half Z hsym
  intro ρ hρ
  have h := hrigid ρ hρ
  have hle : a * (ρ.re - 1 / 2) ≤ 0 := by
    have h0 : Real.exp (a * (ρ.re - 1 / 2)) ≤ Real.exp 0 := by rw [Real.exp_zero]; exact h
    exact Real.exp_le_exp.mp h0
  by_contra hgt
  push_neg at hgt
  have : 0 < a * (ρ.re - 1 / 2) := mul_pos ha (by linarith)
  linarith

/-! ### Round 9A — noyau d'énergie quadratique exact du canal `T` (vérifié machine, sans placeholder)

Correctif du Round 9 : la rigidité `E_{T,w}(U) ≤ C_ε e^{εU}` (LEMMA-T-SPECTRAL-RIGIDITY) reste
OUVERTE et de force RH. Le Round 9A n'ajoute AUCUN théorème RH inconditionnel : il formalise
seulement l'algèbre exacte du noyau d'énergie qui rend la cible explicite, en isolant la partie
diagonale (contrôlée) de la partie hors diagonale (le verrou de corrélation, = RH). -/

/-- Noyau d'énergie exact de l'extension en escalier de `T` :
`K_X(p_m,p_n) = (X − max(p_m,p_n))_+`. C'est un produit scalaire d'indicatrices dans
`L²([x₀,X])` (noyau de Gram). Formulation générique sur les hauteurs réelles `pm, pn`. -/
noncomputable def energyKernelG (X pm pn : ℝ) : ℝ := max 0 (X - max pm pn)

/-- Le noyau d'énergie est symétrique en ses deux indices de premier. -/
theorem energy_kernel_symm_G (X pm pn : ℝ) : energyKernelG X pm pn = energyKernelG X pn pm := by
  unfold energyKernelG; rw [max_comm pm pn]

/-- **Positivité PONCTUELLE** du noyau (borne inférieure triviale du `max`). ATTENTION : ce
lemme prouve seulement `K_X(u,v) ≥ 0` point par point ; il NE prouve PAS la positivité
semi-définie du noyau (voir `gram_kernel_psd` pour la PSD, forme de Gram discrète exacte). -/
theorem energy_kernel_nonneg_G (X pm pn : ℝ) : 0 ≤ energyKernelG X pm pn := le_max_left _ _

/-- Le noyau s'annule dès que la fenêtre est franchie (`X ≤ max(p_m,p_n)`). -/
theorem energy_kernel_eq_zero_of_le_G (X pm pn : ℝ) (h : X ≤ max pm pn) :
    energyKernelG X pm pn = 0 := by
  unfold energyKernelG; exact max_eq_left (by linarith)

/-- **Homogénéité géométrique exacte du noyau (vérifié machine).**
`K_{cX}(c·u, c·v) = c · K_X(u, v)` pour `c ≥ 0`. C'est une homogénéité du noyau RÉEL sous
dilatation SIMULTANÉE de la fenêtre `X` et des deux coordonnées `u, v`. Elle **ne constitue PAS**
la construction de l'opérateur arithmétique d'échelle sur la suite des nombres premiers, car
`p ↦ c·p` **ne préserve pas la primalité** : `c·p_m` n'est généralement pas un `p_k`. Portée
exacte : `EXACT_KERNEL_GEOMETRIC_HOMOGENEITY_PROVED`. -/
theorem energy_kernel_geometric_homogeneity_G (X pm pn c : ℝ) (hc : 0 ≤ c) :
    energyKernelG (c * X) (c * pm) (c * pn) = c * energyKernelG X pm pn := by
  unfold energyKernelG
  rw [mul_max_of_nonneg 0 (X - max pm pn) hc, mul_zero, mul_sub, mul_max_of_nonneg pm pn hc]

/-- **Positivité semi-définie du noyau d'énergie — forme de Gram discrète exacte (vérifié
machine).** Pour des poids `w j ≥ 0` et des « indicatrices » `ψ` arbitraires, le noyau de Gram
discret `G(m,n) = Σ_j w_j ψ_{m,j} ψ_{n,j}` est semi-défini positif :
`Σ_{m,n} z_m z_n G(m,n) = Σ_j w_j (Σ_m z_m ψ_{m,j})² ≥ 0`. En prenant `ψ_{n,j} = 1[p_n ≤ t_j]`
et `w_j` les poids d'une somme de Riemann de `∫_{x₀}^X · dt`, on obtient la PSD de la version
discrétisée du noyau d'énergie `K_{X,x₀}(u,v) = ∫_{x₀}^X 1[u≤t]1[v≤t] dt` (représentation
intégrale traitée au niveau papier dans `stage15A_exact_global_energy_kernel.md`). -/
theorem gram_kernel_psd {κ ι : Type*} (s : Finset κ) (J : Finset ι)
    (w : ι → ℝ) (hw : ∀ j ∈ J, 0 ≤ w j) (ψ : κ → ι → ℝ) (z : κ → ℝ) :
    0 ≤ ∑ m ∈ s, ∑ n ∈ s, z m * z n * (∑ j ∈ J, w j * ψ m j * ψ n j) := by
  have key : ∑ m ∈ s, ∑ n ∈ s, z m * z n * (∑ j ∈ J, w j * ψ m j * ψ n j)
      = ∑ j ∈ J, w j * (∑ m ∈ s, z m * ψ m j) ^ 2 := by
    calc ∑ m ∈ s, ∑ n ∈ s, z m * z n * (∑ j ∈ J, w j * ψ m j * ψ n j)
        = ∑ m ∈ s, ∑ n ∈ s, ∑ j ∈ J, z m * z n * (w j * ψ m j * ψ n j) := by
          refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
          rw [Finset.mul_sum]
      _ = ∑ m ∈ s, ∑ j ∈ J, ∑ n ∈ s, z m * z n * (w j * ψ m j * ψ n j) := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [Finset.sum_comm]
      _ = ∑ j ∈ J, ∑ m ∈ s, ∑ n ∈ s, z m * z n * (w j * ψ m j * ψ n j) := by
          rw [Finset.sum_comm]
      _ = ∑ j ∈ J, w j * (∑ m ∈ s, z m * ψ m j) ^ 2 := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          ring
  rw [key]
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (hw j hj) (sq_nonneg _))

/-- **Décomposition diagonale / hors-diagonale exacte d'une forme quadratique symétrique
(vérifié machine).** Identité combinatoire GÉNÉRIQUE : pour un noyau symétrique `c` sur `range N`,
`Σ_{m,n} c(m,n) = Σ_n c(n,n) + 2 · Σ_n Σ_{m<n} c(m,n)`, i.e. `Q = D + O`. Appliqué à
`c(m,n) = a_m a_n K_X(p_m,p_n)`, `D` est la diagonale et `O` la partie hors-diagonale. Ce lemme
énonce SEULEMENT l'identité `Q = D + O` : il ne déduit **aucun signe** de `O`, **aucune borne**
de `O`, **aucune annulation** et **aucune rigidité**. Le contrôle de `O` (LEMMA-META-DENSITY-
PAIR-CANCELLATION, OUVERTE, de force RH) n'est PAS un corollaire de cette identité. Preuve par
récurrence exacte, aucune donnée finie en hypothèse. -/
theorem double_sum_symm_split (c : ℕ → ℕ → ℝ) (hsym : ∀ m n, c m n = c n m) (N : ℕ) :
    ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, c m n
      = (∑ n ∈ Finset.range N, c n n)
        + 2 * ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range n, c m n := by
  induction N with
  | zero => simp
  | succ N ih =>
    have key : ∑ m ∈ Finset.range N, c m N = ∑ m ∈ Finset.range N, c N m :=
      Finset.sum_congr rfl (fun m _ => hsym m N)
    have hinner : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range (N + 1), c m n
        = ∑ m ∈ Finset.range N, ((∑ n ∈ Finset.range N, c m n) + c m N) :=
      Finset.sum_congr rfl (fun m _ => Finset.sum_range_succ (c m) N)
    rw [Finset.sum_range_succ, hinner, Finset.sum_add_distrib,
      Finset.sum_range_succ (fun n => c N n) N, ih,
      Finset.sum_range_succ (fun n => c n n) N,
      Finset.sum_range_succ (fun n => ∑ m ∈ Finset.range n, c m n) N, key]
    ring

/-!
### Round 10 — semi-norme locale et translation

Cette section prouve uniquement l'identité exacte de translation d'une énergie locale. Elle ne
déduit aucune borne uniforme et ne transforme pas cette identité en rigidité.
-/

/-- Énergie locale pondérée sur une fenêtre logarithmique :
`|F|²_{U,w} = ∫ v, F(U+v)² w(v) dv`. -/
noncomputable def localEnergySq (F w : ℝ → ℝ) (U : ℝ) : ℝ :=
  ∫ v, (F (U + v)) ^ 2 * w v

/-- Translation logarithmique `τ_a F(U) = F(U+a)`. -/
def scaleTranslate (a : ℝ) (F : ℝ → ℝ) : ℝ → ℝ := fun U => F (U + a)

/-- **Identité locale de translation (vérifié machine).**
`|τ_a F|²_{U,w} = |F|²_{U+a,w}`. C'est une identité exacte de changement de centre, pas une
borne de rigidité. -/
theorem local_energy_translation_identity (F w : ℝ → ℝ) (U a : ℝ) :
    localEnergySq (scaleTranslate a F) w U = localEnergySq F w (U + a) := by
  unfold localEnergySq scaleTranslate
  congr 1
  funext v
  congr 2
  ring_nf

/-!
## Round 11 — Dictionnaire exact des exposants énergie ↔ erreur

Round 10 a fixé le lemme terminal unique
`LEMMA-CHEBYSHEV-LOCAL-MEAN-SQUARE-UNIFORM` : pour `Q(x)=x−θ(x)` et `r>1`,
`E_r(X)=∫_{X/r}^X |Q(t)|²/t² dt ≪_ε X^ε`. Round 11 démontre le **dictionnaire
exact des exposants** qui relie un exposant d'erreur ponctuel `β` de `Q` à
l'exposant d'énergie `a = 2β−1`, et branche la sortie `a ≤ 0` sur le prédicat de
rigidité `Subexponential`. Rien ici ne prouve `hrigid` : le dictionnaire est
l'outil de mesure exact qui interdit les erreurs de normalisation. `rh_claimed=false`.
-/

/-- **Évaluation exacte du noyau d'énergie (vérifié machine).** Pour `β > 1/2` et
`0 < a < b`, l'intégrale de puissance qui borne l'énergie locale sous une erreur
`|Q(t)| ≤ M·t^β` vaut exactement `(b^{2β−1} − a^{2β−1})/(2β−1)`. L'exposant
d'énergie est donc EXACTEMENT `2β − 1`. -/
theorem energy_transfer_integral (β a b : ℝ) (hβ : 1 / 2 < β) :
    ∫ t in a..b, t ^ (2 * β - 2) = (b ^ (2 * β - 1) - a ^ (2 * β - 1)) / (2 * β - 1) := by
  have hr : (-1 : ℝ) < 2 * β - 2 := by linarith
  have hint := integral_rpow (a := a) (b := b) (Or.inl hr)
  have he : (2 * β - 2) + 1 = 2 * β - 1 := by ring
  rw [he] at hint
  exact hint

/-- **Sortie du dictionnaire → rigidité (vérifié machine).** Si l'énergie locale
est bornée par `C·e^{a·U}` sur `U ≥ 0` avec un taux `a ≤ 0`, alors elle est
sous-exponentielle au sens de `Subexponential`. C'est la traduction : un exposant
d'erreur `β ≤ 1/2` (donc `a = 2β−1 ≤ 0`) fournit exactement la rigidité. Le
contenu RH est entièrement dans l'obtention inconditionnelle d'un tel `β`. -/
theorem subexponential_of_nonpos_rate (E : ℝ → ℝ) (C a : ℝ) (hC : 0 < C)
    (ha : a ≤ 0) (hbound : ∀ U ≥ 0, E U ≤ C * Real.exp (a * U)) :
    Subexponential E := by
  intro ε hε
  refine ⟨C, hC, ?_⟩
  intro U hU
  refine le_trans (hbound U hU) ?_
  have hmono : Real.exp (a * U) ≤ Real.exp (ε * U) := by
    apply Real.exp_le_exp.mpr
    have h1 : a * U ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha hU
    have h2 : 0 ≤ ε * U := mul_nonneg hε.le hU
    linarith
  exact mul_le_mul_of_nonneg_left hmono hC.le

/-- **Pont Q → énergie locale (nouveau, vérifié machine).** Transfert COMPLET d'une
borne ponctuelle sur `Q` vers l'énergie locale, sur `[a,b] ⊂ (0,∞)`. Si
`|Q(t)| ≤ M·t^β·L` sur `[a,b]` (constantes, `β > 1/2`), alors
`∫_a^b (Q t)²/t² ≤ M²L²·(b^{2β−1} − a^{2β−1})/(2β−1)`. La preuve fait apparaître
explicitement : le carré de la borne, la division par `t²`, la monotonie de
l'intégrale et le noyau `t^{2β−2}` — elle ne se réduit pas à l'intégrale de
puissance. C'est l'implication `|Q| contrôlé ⟹ E_r contrôlée` du programme terminal. -/
theorem pointwise_bound_to_local_energy
    (Q : ℝ → ℝ) (M L a b β : ℝ)
    (hab : a ≤ b) (ha : 0 < a) (hβ : 1 / 2 < β)
    (hbound : ∀ t ∈ Set.Icc a b, |Q t| ≤ M * t ^ β * L)
    (hQint : IntervalIntegrable (fun t => (Q t) ^ 2 / t ^ 2) MeasureTheory.volume a b) :
    (∫ t in a..b, (Q t) ^ 2 / t ^ 2)
      ≤ M ^ 2 * L ^ 2 * ((b ^ (2 * β - 1) - a ^ (2 * β - 1)) / (2 * β - 1)) := by
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := Set.notMem_uIcc_of_lt ha hb0
  have hrpow_int : IntervalIntegrable (fun t => t ^ (2 * β - 2)) MeasureTheory.volume a b :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
  have hgint : IntervalIntegrable (fun t => M ^ 2 * L ^ 2 * t ^ (2 * β - 2))
      MeasureTheory.volume a b := hrpow_int.const_mul _
  have hpt : ∀ t ∈ Set.Icc a b, (Q t) ^ 2 / t ^ 2 ≤ M ^ 2 * L ^ 2 * t ^ (2 * β - 2) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have hbt := hbound t ht
    have h2 : (t ^ β) ^ 2 = t ^ (2 * β) := by
      rw [pow_two, ← Real.rpow_add htpos]; congr 1; ring
    have hnum0 : (Q t) ^ 2 ≤ (M * t ^ β * L) ^ 2 := by
      have hmm := mul_self_le_mul_self (abs_nonneg (Q t)) hbt
      rw [← pow_two, ← pow_two, sq_abs] at hmm
      exact hmm
    have hnum : (Q t) ^ 2 ≤ M ^ 2 * L ^ 2 * t ^ (2 * β) := by
      have hexp : (M * t ^ β * L) ^ 2 = M ^ 2 * L ^ 2 * t ^ (2 * β) := by
        rw [mul_pow, mul_pow, h2]; ring
      rwa [hexp] at hnum0
    have hdiv : t ^ (2 * β) / t ^ 2 = t ^ (2 * β - 2) := by
      have e2 : (t : ℝ) ^ (2 : ℕ) = t ^ (2 : ℝ) := by
        rw [← Real.rpow_natCast t 2]; norm_num
      rw [e2, ← Real.rpow_sub htpos]
    have htsq : (0 : ℝ) < t ^ 2 := by positivity
    calc (Q t) ^ 2 / t ^ 2 = (Q t) ^ 2 * (t ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (M ^ 2 * L ^ 2 * t ^ (2 * β)) * (t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr htsq.le)
      _ = M ^ 2 * L ^ 2 * t ^ (2 * β - 2) := by
          rw [← div_eq_mul_inv, mul_div_assoc, hdiv]
  calc (∫ t in a..b, (Q t) ^ 2 / t ^ 2)
      ≤ ∫ t in a..b, M ^ 2 * L ^ 2 * t ^ (2 * β - 2) :=
        intervalIntegral.integral_mono_on hab hQint hgint hpt
    _ = M ^ 2 * L ^ 2 * ∫ t in a..b, t ^ (2 * β - 2) :=
        intervalIntegral.integral_const_mul _ _
    _ = M ^ 2 * L ^ 2 * ((b ^ (2 * β - 1) - a ^ (2 * β - 1)) / (2 * β - 1)) := by
        rw [energy_transfer_integral β a b hβ]

/-- **Polynôme ≤ exponentielle (nouveau, vérifié machine).** Pour tout `k` et tout
`ε > 0`, il existe `C > 0` tel que `(1+U)^k ≤ C·e^{εU}` pour `U ≥ 0`. Construction
explicite `C = (1 + k/ε)^k`, via `1 + U ≤ (1 + k/ε)(1 + (ε/k)U)` et
`(1 + (ε/k)U)^k ≤ e^{εU}`. Aucun facteur exponentiel non trivial n'est supposé. -/
theorem polynomial_le_exponential (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ U : ℝ, 0 ≤ U → (1 + U) ^ k ≤ C * Real.exp (ε * U) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · refine ⟨1, one_pos, fun U hU => ?_⟩
    subst hk
    simp only [pow_zero, one_mul]
    exact Real.one_le_exp_iff.mpr (mul_nonneg hε.le hU)
  · have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    set d : ℝ := ε / (k : ℝ) with hd
    have hdpos : 0 < d := div_pos hε hkR
    have hdne : d ≠ 0 := ne_of_gt hdpos
    set c : ℝ := 1 + 1 / d with hc
    have hcpos : 0 < c := by rw [hc]; positivity
    refine ⟨c ^ k, by positivity, fun U hU => ?_⟩
    have hkd : (k : ℝ) * (d * U) = ε * U := by
      rw [hd]; field_simp
    have hexp : Real.exp (ε * U) = Real.exp (d * U) ^ k := by
      rw [← Real.exp_nat_mul, hkd]
    have h1 : (1 + d * U) ^ k ≤ Real.exp (ε * U) := by
      rw [hexp]
      apply pow_le_pow_left₀ (by positivity) _ k
      have := Real.add_one_le_exp (d * U)
      linarith
    have h2 : 1 + U ≤ c * (1 + d * U) := by
      have hexpand : c * (1 + d * U) = 1 + U + (d * U + 1 / d) := by
        rw [hc]; field_simp; ring
      rw [hexpand]
      have hpos : 0 ≤ d * U + 1 / d := by positivity
      linarith
    calc (1 + U) ^ k ≤ (c * (1 + d * U)) ^ k :=
          pow_le_pow_left₀ (by linarith) h2 k
      _ = c ^ k * (1 + d * U) ^ k := by rw [mul_pow]
      _ ≤ c ^ k * Real.exp (ε * U) := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **Cas polynôme × taux non positif → sous-exponentiel (nouveau, vérifié machine).**
Si `E U ≤ C·(1+U)^k·e^{aU}` sur `U ≥ 0` avec `a ≤ 0`, alors `Subexponential E`.
Ce théorème raccorde le régime critique `β = 1/2` (facteur poly-logarithmique) au
prédicat de rigidité, ce que `subexponential_of_nonpos_rate` (sans facteur
polynomial) ne pouvait pas fermer. -/
theorem polynomial_mul_nonpos_rate_subexponential (E : ℝ → ℝ) (C a : ℝ) (k : ℕ)
    (hC : 0 < C) (ha : a ≤ 0)
    (hbound : ∀ U ≥ 0, E U ≤ C * (1 + U) ^ k * Real.exp (a * U)) :
    Subexponential E := by
  intro ε hε
  obtain ⟨C₁, hC₁, hpoly⟩ := polynomial_le_exponential k hε
  refine ⟨C * C₁, by positivity, fun U hU => ?_⟩
  have hexp_le : Real.exp (a * U) ≤ 1 := by
    rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg ha hU)
  calc E U ≤ C * (1 + U) ^ k * Real.exp (a * U) := hbound U hU
    _ ≤ C * (C₁ * Real.exp (ε * U)) * 1 := by
        apply mul_le_mul _ hexp_le (Real.exp_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (hpoly U hU) hC.le
    _ = C * C₁ * Real.exp (ε * U) := by ring

/-- **Régime critique `β = 1/2` → rigidité (nouveau, vérifié machine).** Le
dictionnaire A donne, pour `|Q(t)| ≤ M·t^{1/2}·(log t)^k`, une énergie locale
poly-logarithmique `E(U) ≤ C·(1+U)^{2k}` en variable `U = log X`. Ce corollaire
prouve que cette borne critique implique EXACTEMENT `Subexponential`, i.e. `hrigid`.
Le contenu RH reste entièrement dans l'obtention inconditionnelle d'un tel `β = 1/2`. -/
theorem critical_polylog_implies_subexponential (E : ℝ → ℝ) (C : ℝ) (k : ℕ)
    (hC : 0 < C) (hbound : ∀ U ≥ 0, E U ≤ C * (1 + U) ^ k) :
    Subexponential E := by
  apply polynomial_mul_nonpos_rate_subexponential E C 0 k hC le_rfl
  intro U hU
  simpa using hbound U hU

end RhGap

-- Audit de la chaîne de vérification : liste des axiomes réellement utilisés.
#print axioms RhGap.energy_transfer_integral
#print axioms RhGap.subexponential_of_nonpos_rate
#print axioms RhGap.pointwise_bound_to_local_energy
#print axioms RhGap.polynomial_le_exponential
#print axioms RhGap.polynomial_mul_nonpos_rate_subexponential
#print axioms RhGap.critical_polylog_implies_subexponential
#print axioms RhGap.theoremA
#print axioms RhGap.theoremC
#print axioms RhGap.enumeration_bookkeeping
#print axioms RhGap.gap_criterion
#print axioms RhGap.prime_point_propagation
#print axioms RhGap.gap_criterion_vonKoch_only
#print axioms RhGap.class_partition
#print axioms RhGap.mode_inverse
#print axioms RhGap.mode_energy
#print axioms RhGap.mode_conservation
#print axioms RhGap.mode_criterion_vonKoch_only
#print axioms RhGap.prime_mod6_state
#print axioms RhGap.gap_mod6_exhaustive
#print axioms RhGap.transition_exhaustive
#print axioms RhGap.class_projection_complete
#print axioms RhGap.pattern_is_grammar_path
#print axioms RhGap.pattern_family_closure
#print axioms RhGap.meta_pattern_grammar_finite
#print axioms RhGap.growth_contradicts_subexponential
#print axioms RhGap.local_energy_to_global_discrete
#print axioms RhGap.functional_symmetry_forces_half
#print axioms RhGap.T_cocycle_increment
#print axioms RhGap.theoremF_offline_exclusion
#print axioms RhGap.theoremF_RH_from_T_spectral_rigidity
#print axioms RhGap.p_three
#print axioms RhGap.p_four
#print axioms RhGap.p_five
#print axioms RhGap.T_increment_eq_gap_residual
#print axioms RhGap.T_path_sum
#print axioms RhGap.T_path_concatenation
#print axioms RhGap.Tmode_one
#print axioms RhGap.Tmode_as_sum_from_one
#print axioms RhGap.TReal_at_prime
#print axioms RhGap.TReal_between_consecutive_primes
#print axioms RhGap.TReal_jump_at_next_prime
#print axioms RhGap.TReal_zero_before_five
#print axioms RhGap.TReal_equals_Tmode_at_prime
#print axioms RhGap.T_real_at_prime
#print axioms RhGap.T_real_between_primes
#print axioms RhGap.T_real_jump
#print axioms RhGap.T_real_zero_before_first_even_gap
#print axioms RhGap.T_real_cumulative_identity
#print axioms RhGap.round9A_signal_eq_Tmode_plus_boundary
#print axioms RhGap.round9A_signal_eq_T_real_plus_a0
#print axioms RhGap.T_increment_not_grammar_function
#print axioms RhGap.T_increment_not_mod6_projection_function
#print axioms RhGap.round8_examples_have_distinct_scale
#print axioms RhGap.round8_examples_have_distinct_density_state
#print axioms RhGap.round8_obstruction_does_not_apply_to_full_meta_state
#print axioms RhGap.ordered_meta_state_injective
#print axioms RhGap.normalized_T_increment_identity
#print axioms RhGap.zero_mode_scale_eigenvalue
#print axioms RhGap.zero_scale_eigenvalue_abs
#print axioms RhGap.scale_state_composition
#print axioms RhGap.density_scale_cocycle
#print axioms RhGap.subexponential_operator_excludes_eigenvalue_gt_one
#print axioms RhGap.eigenvalue_modulus_le_one_of_operator_subexp
#print axioms RhGap.functional_symmetry_forces_exact_half
#print axioms RhGap.RH_from_density_order_scale_rigidity
#print axioms RhGap.T_increment_not_grammar_function
#print axioms RhGap.energy_kernel_symm_G
#print axioms RhGap.energy_kernel_nonneg_G
#print axioms RhGap.energy_kernel_eq_zero_of_le_G
#print axioms RhGap.energy_kernel_geometric_homogeneity_G
#print axioms RhGap.gram_kernel_psd
#print axioms RhGap.double_sum_symm_split
#print axioms RhGap.local_energy_translation_identity
