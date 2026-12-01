/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26DMCombinedChannelDirichlet

/-!
# Tour 10CV / Round 26-DN — le cocycle de tour tordu et l'audit de déformation radiale

Ce module fait deux choses, et rien de plus.

## 1. Le cocycle tordu `Q`

On pose, sans aucune hypothèse supplémentaire,

  `twistedTowerCharacter n ρ = sigma n · towerCharacter (p n) ρ`,

c'est-à-dire, par `Round26DL.chi3_natCast_p_eq_sigma`, exactement `χ₃(p n) · q(p n, ρ)`.
Un unique objet porte alors les trois coordonnées :

  `sigma n = χ₃(p n)`        la grammaire,
  `arg = -γ log p n`          la hauteur,
  `‖·‖ = (p n) ^ (-(β-1/2))`  le défaut horizontal.

Faits compilés :

* `norm_twistedTowerCharacter` — la torsion grammaticale ne change PAS le rayon spectral ;
* `twistedTowerCharacter_succ` — le cocycle adjacent
  `Q (n+1) = (1 - 2·cross n) · towerCharacter (p (n+1) / p n) ρ · Q n` ;
* `twistedTowerCharacter_block` / `twistedTowerCharacter_block_prod` — sur tout bloc
  `M ≤ N`, le chemin grammatical intermédiaire ENTIER se télescope :
  `Q N = σ M · σ N · towerCharacter (p N / p M) ρ · Q M`, le produit
  `∏ (1 - 2·cross n)` de `Round26DF` étant exactement le facteur grammatical ;
* `twistedTowerCharacter_reflect` — la torsion est aveugle à la réflexion fonctionnelle :
  `Q n (1 - conj ρ) = (conj (Q n ρ))⁻¹`, exactement la loi de `Round26DH` ;
* `towerCharacter_pow_add_twisted_pow` — la sélection de parité de `Round26DL` s'écrit
  directement sur la tour : `q^m + Q^m = (1 + σ^m) q^m`, indépendamment de `‖q‖`.

## 2. L'audit de déformation radiale

`radialDeform d ρ = ρ + d` conserve exactement la hauteur, l'ordre des premiers, la
grammaire (`sigma`, `cross`, les quatre secteurs : aucun de ces objets ne mentionne `ρ`)
et la loi de réflexion.  Compilé :

* `twistedTowerCharacter_radialDeform` — la déformation agit sur TOUT le cocycle par un
  unique scalaire réel strictement positif `(p n) ^ (-d)` ;
* `twistedTower_ratio_radialDeform` — sur un bloc, par `(p N / p M) ^ (-d)` ;
* `radialDeform_im` — la hauteur est strictement conservée ;
* `norm_twistedTower_ratio_eq_one_iff` — et la SEULE fonctionnelle compilée qui sépare
  `d = 0` de `d ≠ 0` est le module du transport spectral.

## 3. Ce que cela dit du verrou

`GrammarSpectralTransportCompatibility ρ` nomme la prémisse manquante minimale : il
existe UN bloc `M < N` sur lequel le transport spectral a le même module `1` que le
transport grammatical télescopé de `Round26DF`.  `grammarSpectralTransportCompatibility_re`
compile qu'un seul tel bloc suffit à forcer `Re ρ = 1/2`.

Cet énoncé est un DÉTECTEUR au sens du registre : il est équivalent à la conclusion sur ce
`ρ`, il n'est démontré nulle part, et il n'est supposé nulle part dans ce module.  Aucune
hypothèse `W = 0`, `N = N₀`, absence de zéro à droite, borne du défaut ou annulation de bord
n'est utilisée.  RH n'est pas démontrée ici.
-/

open Real Complex
open scoped BigOperators

noncomputable section

namespace RhGap

/-! ### Préliminaires sur le caractère de tour -/

theorem towerCharacter_ne_zero {P : ℝ} (hP : 0 < P) (ρ : ℂ) : towerCharacter P ρ ≠ 0 := by
  unfold towerCharacter
  rw [cpow_ofReal_pos_eq_exp hP]
  exact Complex.exp_ne_zero _

/-- Le caractère de tour est multiplicatif en la base : c'est ce qui fait du transport
spectral un cocycle exact. -/
theorem towerCharacter_div {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (ρ : ℂ) :
    towerCharacter (A / B) ρ = towerCharacter A ρ / towerCharacter B ρ := by
  unfold towerCharacter
  rw [cpow_ofReal_pos_eq_exp hA, cpow_ofReal_pos_eq_exp hB,
    cpow_ofReal_pos_eq_exp (div_pos hA hB), ← Complex.exp_sub, Real.log_div hA.ne' hB.ne']
  congr 1
  push_cast
  ring

theorem towerCharacter_div_mul_cancel {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (ρ : ℂ) :
    towerCharacter (A / B) ρ * towerCharacter B ρ = towerCharacter A ρ := by
  rw [towerCharacter_div hA hB, div_mul_cancel₀ _ (towerCharacter_ne_zero hB ρ)]

/-! ### Le cocycle de tour tordu par la grammaire -/

/-- **Le cocycle tordu.**  Un seul objet portant grammaire, hauteur et défaut. -/
noncomputable def twistedTowerCharacter (n : ℕ) (ρ : ℂ) : ℂ :=
  (sigma n : ℂ) * towerCharacter (p n : ℝ) ρ

theorem sigma_ne_zero (n : ℕ) : (sigma n : ℂ) ≠ 0 := by
  rcases sigma_eq_one_or_neg_one n with h | h <;> rw [h] <;> norm_num

theorem twistedTowerCharacter_ne_zero (n : ℕ) (ρ : ℂ) : twistedTowerCharacter n ρ ≠ 0 :=
  mul_ne_zero (sigma_ne_zero n) (towerCharacter_ne_zero (p_pos_real n) ρ)

/-- **Le cocycle EST `χ₃ · q`.**  Le facteur grammatical est littéralement le caractère de
Dirichlet modulo `3`, par le pont de `Round26DL`. -/
theorem twistedTowerCharacter_eq_chi3_mul {n : ℕ} (hn : 2 ≤ n) (ρ : ℂ) :
    twistedTowerCharacter n ρ
      = chi3 ((p n : ℕ) : ZMod 3) * towerCharacter (p n : ℝ) ρ := by
  rw [twistedTowerCharacter, chi3_natCast_p_eq_sigma hn]

/-- **La grammaire ne touche pas au rayon.**  La torsion `χ₃` modifie le signe, la phase et
le support des étages, jamais le module spectral. -/
theorem norm_twistedTowerCharacter (n : ℕ) (ρ : ℂ) :
    ‖twistedTowerCharacter n ρ‖ = (p n : ℝ) ^ (-(ρ.re - 1 / 2)) := by
  rw [twistedTowerCharacter, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sigma,
    one_mul, norm_towerCharacter (p_pos_real n)]

/-- Le module du cocycle tordu vaut `1` exactement sur la ligne critique. -/
theorem norm_twistedTowerCharacter_eq_one_iff {n : ℕ} (hn : 1 < p n) (ρ : ℂ) :
    ‖twistedTowerCharacter n ρ‖ = 1 ↔ ρ.re = 1 / 2 := by
  rw [twistedTowerCharacter, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sigma, one_mul]
  exact norm_towerCharacter_eq_one_iff (by exact_mod_cast hn) ρ

/-! ### Le cocycle adjacent -/

/-- **Transition adjacente.**  Le passage d'un premier canonique au suivant se factorise
exactement en le canal de changement d'état `1 - 2·cross n` (le facteur grammatical, de
module `1`) et le transport spectral de rapport `p (n+1) / p n`. -/
theorem twistedTowerCharacter_succ {n : ℕ} (hn : 2 ≤ n) (ρ : ℂ) :
    twistedTowerCharacter (n + 1) ρ
      = ((1 - 2 * cross n : ℝ) : ℂ)
          * towerCharacter ((p (n + 1) : ℝ) / (p n : ℝ)) ρ * twistedTowerCharacter n ρ := by
  have hcancel := towerCharacter_div_mul_cancel (p_pos_real (n + 1)) (p_pos_real n) ρ
  have hσ : (sigma n : ℂ) * (sigma n : ℂ) = 1 := by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (sigma_mul_self n)
  rw [one_sub_two_cross_eq_sigma_mul hn, twistedTowerCharacter, twistedTowerCharacter]
  symm
  calc ((sigma n * sigma (n + 1) : ℝ) : ℂ)
        * towerCharacter ((p (n + 1) : ℝ) / (p n : ℝ)) ρ
        * ((sigma n : ℂ) * towerCharacter (p n : ℝ) ρ)
      = ((sigma n : ℂ) * (sigma n : ℂ)) * ((sigma (n + 1) : ℂ)
          * (towerCharacter ((p (n + 1) : ℝ) / (p n : ℝ)) ρ
              * towerCharacter (p n : ℝ) ρ)) := by push_cast; ring
    _ = (sigma (n + 1) : ℂ) * towerCharacter (p (n + 1) : ℝ) ρ := by
        rw [hσ, hcancel, one_mul]

/-! ### Le bloc : tout le chemin grammatical intermédiaire disparaît -/

/-- **Télescopage exact du bloc.**  Sur tout bloc `2 ≤ M ≤ N`, il ne reste du chemin
grammatical que ses deux extrémités `σ M · σ N`, multipliées par le transport spectral du
rapport `p N / p M`.  Aucune hypothèse sur le bloc n'est nécessaire : le télescopage est
inconditionnel, parce que `sigma M ^ 2 = 1` et que le transport spectral est un cocycle
exact. -/
theorem twistedTowerCharacter_block {M N : ℕ} (ρ : ℂ) :
    twistedTowerCharacter N ρ
      = ((sigma M * sigma N : ℝ) : ℂ)
          * towerCharacter ((p N : ℝ) / (p M : ℝ)) ρ * twistedTowerCharacter M ρ := by
  have hcancel := towerCharacter_div_mul_cancel (p_pos_real N) (p_pos_real M) ρ
  have hσ : (sigma M : ℂ) * (sigma M : ℂ) = 1 := by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (sigma_mul_self M)
  rw [twistedTowerCharacter, twistedTowerCharacter]
  symm
  calc ((sigma M * sigma N : ℝ) : ℂ)
        * towerCharacter ((p N : ℝ) / (p M : ℝ)) ρ
        * ((sigma M : ℂ) * towerCharacter (p M : ℝ) ρ)
      = ((sigma M : ℂ) * (sigma M : ℂ)) * ((sigma N : ℂ)
          * (towerCharacter ((p N : ℝ) / (p M : ℝ)) ρ
              * towerCharacter (p M : ℝ) ρ)) := by push_cast; ring
    _ = (sigma N : ℂ) * towerCharacter (p N : ℝ) ρ := by rw [hσ, hcancel, one_mul]

/-- Même énoncé, avec le facteur grammatical écrit comme le PRODUIT de toutes les
transitions intermédiaires — c'est `Round26DF.prod_one_sub_two_cross` qui le télescope. -/
theorem twistedTowerCharacter_block_prod {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) (ρ : ℂ) :
    twistedTowerCharacter N ρ
      = ((∏ n ∈ Finset.Ico M N, (1 - 2 * cross n) : ℝ) : ℂ)
          * towerCharacter ((p N : ℝ) / (p M : ℝ)) ρ * twistedTowerCharacter M ρ := by
  rw [prod_one_sub_two_cross hM hMN]
  exact twistedTowerCharacter_block ρ

/-- Forme quotient : le rapport du cocycle sur un bloc est (grammaire de module 1) fois
(transport spectral). -/
theorem twistedTower_ratio {M N : ℕ} (ρ : ℂ) :
    twistedTowerCharacter N ρ / twistedTowerCharacter M ρ
      = ((sigma M * sigma N : ℝ) : ℂ) * towerCharacter ((p N : ℝ) / (p M : ℝ)) ρ := by
  rw [twistedTowerCharacter_block (M := M) (N := N) ρ,
    mul_div_assoc, div_self (twistedTowerCharacter_ne_zero M ρ), mul_one]

/-- **Le rayon du bloc.**  Le module du rapport ne dépend QUE du défaut horizontal
`Re ρ - 1/2` : la grammaire télescopée, de module exactement `1`, y est invisible. -/
theorem norm_twistedTower_ratio {M N : ℕ} (ρ : ℂ) :
    ‖twistedTowerCharacter N ρ / twistedTowerCharacter M ρ‖
      = ((p N : ℝ) / (p M : ℝ)) ^ (-(ρ.re - 1 / 2)) := by
  rw [twistedTower_ratio (M := M) (N := N) ρ, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_sigma, abs_sigma, one_mul, one_mul,
    norm_towerCharacter (div_pos (p_pos_real N) (p_pos_real M))]

theorem one_lt_p_div_p {M N : ℕ} (hMN : M < N) : 1 < (p N : ℝ) / (p M : ℝ) := by
  rw [lt_div_iff₀ (p_pos_real M), one_mul]
  exact_mod_cast p_strictMono hMN

/-- **Le détecteur de bloc.**  Sur un bloc non trivial, le transport spectral a le module
`1` du transport grammatical si et seulement si `ρ` est sur la ligne critique. -/
theorem norm_twistedTower_ratio_eq_one_iff {M N : ℕ} (hMN : M < N) (ρ : ℂ) :
    ‖twistedTowerCharacter N ρ / twistedTowerCharacter M ρ‖ = 1 ↔ ρ.re = 1 / 2 := by
  rw [twistedTower_ratio (M := M) (N := N) ρ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_sigma, abs_sigma, one_mul, one_mul]
  exact norm_towerCharacter_eq_one_iff (one_lt_p_div_p hMN) ρ

/-! ### La réflexion fonctionnelle traverse la torsion sans la voir -/

/-- Le cocycle tordu obéit exactement à la même loi de réflexion que le caractère nu :
la grammaire est aveugle à `ρ ↦ 1 - conj ρ`.  Le partenaire fonctionnel porte donc la même
grammaire, la même hauteur et le rayon RÉCIPROQUE. -/
theorem twistedTowerCharacter_reflect (n : ℕ) (ρ : ℂ) :
    twistedTowerCharacter n (1 - (starRingEnd ℂ) ρ)
      = ((starRingEnd ℂ) (twistedTowerCharacter n ρ))⁻¹ := by
  have hσ : (starRingEnd ℂ) (sigma n : ℂ) = (sigma n : ℂ) := Complex.conj_ofReal _
  have hσinv : ((sigma n : ℂ))⁻¹ = (sigma n : ℂ) := by
    rcases sigma_eq_one_or_neg_one n with h | h <;> rw [h] <;> norm_num
  rw [twistedTowerCharacter, twistedTowerCharacter, towerCharacter_reflect (p_pos_real n),
    map_mul, hσ, mul_inv, hσinv]

/-- Le produit des deux modules réfléchis vaut identiquement `1`, à chaque premier : la
paire fonctionnelle hors ligne est bien une paire de rayons réciproques sur la MÊME
trajectoire grammaire/hauteur. -/
theorem norm_twistedTowerCharacter_mul_reflect (n : ℕ) (ρ : ℂ) :
    ‖twistedTowerCharacter n ρ‖
        * ‖twistedTowerCharacter n (1 - (starRingEnd ℂ) ρ)‖ = 1 := by
  rw [norm_twistedTowerCharacter, norm_twistedTowerCharacter, ← Real.rpow_add (p_pos_real n)]
  have hre : (1 - (starRingEnd ℂ) ρ).re = 1 - ρ.re := by simp
  rw [hre, show (-(ρ.re - 1 / 2) + -(1 - ρ.re - 1 / 2)) = 0 by ring, Real.rpow_zero]

/-! ### La sélection de parité, écrite sur la tour -/

/-- **Sélection de parité spectrale.**  Le canal combiné à l'étage `m` est exactement
`(1 + σ^m)` fois l'étage nu.  Le facteur de sélection ne dépend PAS de `‖q‖` : il est
identique pour tout défaut horizontal. -/
theorem towerCharacter_pow_add_twisted_pow (n : ℕ) (ρ : ℂ) (m : ℕ) :
    (towerCharacter (p n : ℝ) ρ) ^ m + (twistedTowerCharacter n ρ) ^ m
      = (1 + (sigma n : ℂ) ^ m) * (towerCharacter (p n : ℝ) ρ) ^ m := by
  rw [twistedTowerCharacter, mul_pow]
  ring

/-- État `5 mod 6`, étage impair : l'étage disparaît exactement, quel que soit le rayon. -/
theorem towerCharacter_pow_add_twisted_pow_eq_zero
    {n : ℕ} (hσ : sigma n = -1) {m : ℕ} (hm : Odd m) (ρ : ℂ) :
    (towerCharacter (p n : ℝ) ρ) ^ m + (twistedTowerCharacter n ρ) ^ m = 0 := by
  rw [towerCharacter_pow_add_twisted_pow, hσ]
  push_cast
  rw [hm.neg_one_pow]
  ring

/-- État `1 mod 6` : tous les étages survivent, doublés, quel que soit le rayon. -/
theorem towerCharacter_pow_add_twisted_pow_eq_two_mul
    {n : ℕ} (hσ : sigma n = 1) (m : ℕ) (ρ : ℂ) :
    (towerCharacter (p n : ℝ) ρ) ^ m + (twistedTowerCharacter n ρ) ^ m
      = 2 * (towerCharacter (p n : ℝ) ρ) ^ m := by
  rw [towerCharacter_pow_add_twisted_pow, hσ]
  push_cast
  rw [one_pow]
  ring

/-! ### L'audit de déformation radiale -/

/-- La déformation radiale `ρ ↦ ρ + d` : elle conserve la hauteur et déplace uniquement le
défaut horizontal. -/
noncomputable def radialDeform (d : ℝ) (ρ : ℂ) : ℂ := ρ + (d : ℂ)

@[simp] theorem radialDeform_im (d : ℝ) (ρ : ℂ) : (radialDeform d ρ).im = ρ.im := by
  simp [radialDeform]

@[simp] theorem radialDeform_re (d : ℝ) (ρ : ℂ) : (radialDeform d ρ).re = ρ.re + d := by
  simp [radialDeform]

/-- La déformation radiale agit sur le caractère de tour par un unique scalaire réel
strictement positif. -/
theorem towerCharacter_radialDeform {P : ℝ} (hP : 0 < P) (ρ : ℂ) (d : ℝ) :
    towerCharacter P (radialDeform d ρ) = ((P ^ (-d) : ℝ) : ℂ) * towerCharacter P ρ := by
  unfold towerCharacter radialDeform
  rw [cpow_ofReal_pos_eq_exp hP, cpow_ofReal_pos_eq_exp hP, Real.rpow_def_of_pos hP,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Le résultat central de l'audit.**  Toute déformation radiale multiplie le cocycle
tordu ENTIER par un unique scalaire réel strictement positif.  Grammaire (`σ = χ₃`), phase
(hauteur `γ`), ordre des premiers et loi de réflexion sont exactement conservés ; seul le
rayon bouge. -/
theorem twistedTowerCharacter_radialDeform (n : ℕ) (ρ : ℂ) (d : ℝ) :
    twistedTowerCharacter n (radialDeform d ρ)
      = (((p n : ℝ) ^ (-d) : ℝ) : ℂ) * twistedTowerCharacter n ρ := by
  rw [twistedTowerCharacter, twistedTowerCharacter,
    towerCharacter_radialDeform (p_pos_real n) ρ d]
  ring

/-- Sur un bloc, la déformation radiale agit par le seul scalaire `(p N / p M) ^ (-d)`. -/
theorem twistedTower_ratio_radialDeform {M N : ℕ} (ρ : ℂ) (d : ℝ) :
    twistedTowerCharacter N (radialDeform d ρ) / twistedTowerCharacter M (radialDeform d ρ)
      = ((((p N : ℝ) / (p M : ℝ)) ^ (-d) : ℝ) : ℂ)
          * (twistedTowerCharacter N ρ / twistedTowerCharacter M ρ) := by
  rw [twistedTower_ratio (M := M) (N := N), twistedTower_ratio (M := M) (N := N),
    towerCharacter_radialDeform (div_pos (p_pos_real N) (p_pos_real M)) ρ d]
  ring

/-- **Le facteur grammatical du bloc est un invariant strict de la déformation radiale.**
Le point déformé porte littéralement le même facteur `σ M · σ N` que le point de départ ;
seul le transport spectral change. -/
theorem twistedTower_ratio_radialDeform_grammar {M N : ℕ} (ρ : ℂ) (d : ℝ) :
    twistedTowerCharacter N (radialDeform d ρ) / twistedTowerCharacter M (radialDeform d ρ)
      = ((sigma M * sigma N : ℝ) : ℂ)
          * towerCharacter ((p N : ℝ) / (p M : ℝ)) (radialDeform d ρ) :=
  twistedTower_ratio (M := M) (N := N) (radialDeform d ρ)

/-- **La phase est la hauteur, et la déformation radiale conserve exactement la hauteur.**
Le cocycle tordu se sépare en (signe grammatical × rayon) et (phase déterminée par la seule
hauteur `Im ρ`) ; la déformation radiale ne touche qu'au premier facteur. -/
theorem twistedTowerCharacter_modulus_phase (n : ℕ) (ρ : ℂ) :
    twistedTowerCharacter n ρ
      = ((sigma n * ((p n : ℝ) ^ (-(ρ.re - 1 / 2))) : ℝ) : ℂ)
          * Complex.exp (-(ρ.im * Real.log (p n : ℝ)) * Complex.I) := by
  rw [twistedTowerCharacter, towerCharacter_eq_modulus_mul_phase (p_pos_real n)]
  push_cast
  ring

/-- Le facteur de phase du cocycle tordu est strictement invariant sous déformation
radiale : la hauteur, l'ordre des premiers et la grammaire sont conservés à l'identique. -/
theorem twistedTower_phase_radialDeform_invariant (n : ℕ) (ρ : ℂ) (d : ℝ) :
    Complex.exp (-((radialDeform d ρ).im * Real.log (p n : ℝ)) * Complex.I)
      = Complex.exp (-(ρ.im * Real.log (p n : ℝ)) * Complex.I) := by
  rw [radialDeform_im]

/-- **La déformation est fidèlement détectée par le module, et par lui seul parmi les
objets compilés.**  Le scalaire radial vaut `1` exactement quand `d = 0`. -/
theorem radial_scalar_eq_one_iff {M N : ℕ} (hMN : M < N) (d : ℝ) :
    ((p N : ℝ) / (p M : ℝ)) ^ (-d) = 1 ↔ d = 0 := by
  have h1 := one_lt_p_div_p hMN
  have h0 : (0 : ℝ) < (p N : ℝ) / (p M : ℝ) := lt_trans zero_lt_one h1
  rw [Real.rpow_def_of_pos h0, Real.exp_eq_one_iff]
  have hlog : Real.log ((p N : ℝ) / (p M : ℝ)) ≠ 0 := ne_of_gt (Real.log_pos h1)
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hlog
    · linarith [neg_eq_zero.mp h']
  · intro h
    rw [h]
    ring

/-! ### Le no-go de cécité radiale -/

/-- Une observable est *radialement aveugle* si elle ne distingue pas une famille de ses
remises à l'échelle par des scalaires réels strictement positifs.  C'est le cas, par
construction, de tout ce qui ne lit que le signe grammatical, la phase, l'ordre des
premiers, les quatre secteurs, le cobord ou la sélection de parité. -/
def RadiallyBlindObservable (F : (ℕ → ℂ) → Prop) : Prop :=
  ∀ (v : ℕ → ℂ) (c : ℕ → ℝ), (∀ n, 0 < c n) → (F (fun n => (c n : ℂ) * v n) ↔ F v)

/-- **NO-GO, quantifié sur toute la classe.**  Aucune observable radialement aveugle du
cocycle tordu ne peut séparer `d = 0` de `d ≠ 0` : la déformation radiale n'agit que par
une remise à l'échelle positive, à hauteur, ordre, grammaire et réflexion identiques.
Fermer LOCK-H exige donc de consommer une observable qui n'est PAS radialement aveugle. -/
theorem radiallyBlindObservable_cannot_separate_radial
    {F : (ℕ → ℂ) → Prop} (hF : RadiallyBlindObservable F) (ρ : ℂ) (d : ℝ) :
    F (fun n => twistedTowerCharacter n (radialDeform d ρ))
      ↔ F (fun n => twistedTowerCharacter n ρ) := by
  have hfun : (fun n => twistedTowerCharacter n (radialDeform d ρ))
      = fun n => ((((p n : ℝ) ^ (-d) : ℝ)) : ℂ) * twistedTowerCharacter n ρ := by
    funext n
    exact twistedTowerCharacter_radialDeform n ρ d
  rw [hfun]
  exact hF _ _ fun n => Real.rpow_pos_of_pos (p_pos_real n) _

/-- Instance concrète : l'ARGUMENT du transport de bloc — c'est-à-dire tout le contenu
grammaire + hauteur du cocycle — est strictement invariant par déformation radiale. -/
theorem arg_twistedTower_ratio_radialDeform_invariant {M N : ℕ} (ρ : ℂ) (d : ℝ) :
    Complex.arg (twistedTowerCharacter N (radialDeform d ρ)
        / twistedTowerCharacter M (radialDeform d ρ))
      = Complex.arg (twistedTowerCharacter N ρ / twistedTowerCharacter M ρ) := by
  rw [twistedTower_ratio_radialDeform (M := M) (N := N) ρ d]
  exact Complex.arg_real_mul _ (Real.rpow_pos_of_pos
    (div_pos (p_pos_real N) (p_pos_real M)) _)

/-! ### La prémisse manquante, nommée -/

/-- **L'interface minimale ouverte.**  Il existe UN bloc non trivial sur lequel le
transport spectral du cocycle tordu a exactement le module `1` du transport grammatical
télescopé de `Round26DF`.

Cette proposition n'est démontrée nulle part et n'est supposée nulle part dans ce module.
C'est précisément la compatibilité que `Round26DF` interdit d'injecter sans preuve
indépendante. -/
def GrammarSpectralTransportCompatibility (ρ : ℂ) : Prop :=
  ∃ M N : ℕ, M < N ∧ ‖twistedTowerCharacter N ρ / twistedTowerCharacter M ρ‖ = 1

/-- **Un seul bloc suffit.**  Si la compatibilité grammaire/spectre vaut sur un unique bloc
non trivial, alors `ρ` est sur la ligne critique.  C'est un DÉTECTEUR : l'énoncé est
équivalent à sa conclusion sur ce `ρ`, il ne la démontre pas. -/
theorem grammarSpectralTransportCompatibility_re {ρ : ℂ}
    (h : GrammarSpectralTransportCompatibility ρ) : ρ.re = 1 / 2 := by
  obtain ⟨M, N, hMN, hnorm⟩ := h
  exact (norm_twistedTower_ratio_eq_one_iff hMN ρ).mp hnorm

/-- Réciproque : sur la ligne critique la compatibilité vaut sur TOUS les blocs.  L'énoncé
nommé ci-dessus est donc exactement équivalent à `Re ρ = 1/2`, et ne peut pas servir de
prémisse indépendante. -/
theorem grammarSpectralTransportCompatibility_of_re {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    GrammarSpectralTransportCompatibility ρ :=
  ⟨2, 3, by norm_num,
    (norm_twistedTower_ratio_eq_one_iff (by norm_num) ρ).mpr hρ⟩

end RhGap

section Certification

#check @RhGap.twistedTowerCharacter_eq_chi3_mul
#check @RhGap.norm_twistedTowerCharacter
#check @RhGap.twistedTowerCharacter_succ
#check @RhGap.twistedTowerCharacter_block
#check @RhGap.twistedTowerCharacter_block_prod
#check @RhGap.twistedTower_ratio
#check @RhGap.norm_twistedTower_ratio
#check @RhGap.norm_twistedTower_ratio_eq_one_iff
#check @RhGap.twistedTowerCharacter_reflect
#check @RhGap.norm_twistedTowerCharacter_mul_reflect
#check @RhGap.towerCharacter_pow_add_twisted_pow
#check @RhGap.twistedTowerCharacter_radialDeform
#check @RhGap.twistedTower_ratio_radialDeform
#check @RhGap.radial_scalar_eq_one_iff
#check @RhGap.radiallyBlindObservable_cannot_separate_radial
#check @RhGap.arg_twistedTower_ratio_radialDeform_invariant
#check @RhGap.grammarSpectralTransportCompatibility_re

#print axioms RhGap.twistedTowerCharacter_eq_chi3_mul
#print axioms RhGap.norm_twistedTowerCharacter
#print axioms RhGap.twistedTowerCharacter_succ
#print axioms RhGap.twistedTowerCharacter_block
#print axioms RhGap.norm_twistedTower_ratio_eq_one_iff
#print axioms RhGap.twistedTowerCharacter_reflect
#print axioms RhGap.twistedTowerCharacter_radialDeform
#print axioms RhGap.radial_scalar_eq_one_iff
#print axioms RhGap.radiallyBlindObservable_cannot_separate_radial
#print axioms RhGap.arg_twistedTower_ratio_radialDeform_invariant
#print axioms RhGap.grammarSpectralTransportCompatibility_re

end Certification
