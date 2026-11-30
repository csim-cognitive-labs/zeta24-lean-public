/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26DTRankOneScalarCollapse

/-!
# Tour 10DA-R / Round 26-DU — réfutation du saut méta, et architecture de clôture conditionnelle

Ce module fait DEUX choses.

## Partie I — la réfutation, par théorème, du saut méta-mathématique du Tour 10DA

Le Tour 10DA a compilé `towerRadialObservable_eq_at_re : F ρ ↔ F ↑(ρ.re)`. C'est vrai.
Il en a ensuite INFÉRÉ, sans preuve, l'énoncé méta :

```text
« aucune preuve consommant ζ(ρ) = 0 ne peut établir F ».
```

Cet énoncé n'est **aucun théorème Lean** et l'inférence est **FAUSSE**. Contre-modèle
compilé ici :

```text
F(ρ) := (ρ.re < 1)
  · F EST une TowerRadialObservable                    (radialObservable_re_lt_one)
  · F EST un théorème sur les vrais zéros              (zetaZero_re_lt_one, via Mathlib)
    dont la preuve consomme le produit eulérien        (Hadamard–de la Vallée Poussin)
```

Donc : **appartenir à `TowerRadialObservable` n'est PAS un obstacle à la dérivabilité
depuis `ζ(ρ) = 0`.** La conclusion peut ne dépendre que de `Re ρ` tout en étant obtenue par
un théorème dont l'hypothèse est que `ρ` est un zéro de ζ.

Corollairement, l'audit `grep` du Tour 10DA prouve exactement :

```text
LE PONT N'EST PAS ACTUELLEMENT IMPLÉMENTÉ      (vrai)
LE PONT EST IMPOSSIBLE                          (NON PROUVÉ, et l'inférence est réfutée ici)
```

Ce qui SURVIT du Tour 10DA — et reste compilé, inchangé :

```text
scalar_partialIsometry_iff          si la réalisation reste z·τ, rien de plus que ‖z‖ = 1
singleBlock_bound_is_vacuous        une borne libre sur un bloc isolé est vide
nilpotent_offDiagonal_transition    le rayon spectral d'une FLÈCHE hors diagonale est aveugle
```

## Partie II — H13-LOOP est OUVERTE, et c'est une clôture conditionnelle réelle

`nilpotent_offDiagonal_transition` porte sur une flèche `1 → 5`, qui **n'est pas un chemin
fermé**. Elle ne dit rien de H13 dans son énoncé d'origine (`T(loop)` dans un compact fixe).

Sur une BOUCLE, la réalisation n'est pas aveugle — au contraire, elle **amplifie** :

```text
loop_iterate_smul :  (z • π)^n = z^n • π         pour π idempotent de rang 1
```

Donc l'itération de la boucle fait croître `‖z‖^n`, et une condition de compacité sur
l'holonomie de boucle FERME (`loopHolonomy_bounded_forces_critical`). H13-LOOP est
réouverte dans son scope exact.

## Partie III — les amplifications : ce qu'il suffit réellement de prouver

Six théorèmes qui RÉDUISENT la cible. Chacun transforme une hypothèse plus faible, plus
plausible ou seulement asymptotique, en la conclusion terminale.

```text
A1  réflexion       une borne UNILATÉRALE Re ρ ≤ 1/2 suffit          (la FE fournit l'autre)
A2  intégralité     une borne réelle STRICTE W < 1 suffit            (jamais l'annulation exacte)
A3  monotonie       la borne à des hauteurs COFINALES suffit         (jamais toutes les hauteurs)
A4  epsilon         une SUITE de régions sans zéro se resserrant suffit
A5  boucle          l'holonomie de boucle BORNÉE suffit              (H13-LOOP)
A6  Chebyshev       seul l'exposant SUPÉRIEUR θ ≤ 1/2 est nécessaire
```

## Classification

```text
radialObservable_re_lt_one / zetaZero_re_lt_one   EXACT_COUNTERMODEL (réfute le saut méta 10DA)
loop_iterate_smul                                  IDENTITY_LEMMA
loopHolonomy_bounded_forces_critical               THEOREM_CONSTRAINT (conditionnel, H13-LOOP)
reflection_oneSided_forces_critical                THEOREM_CONSTRAINT (A1)
offLineCount_lt_one_eq_zero                        THEOREM_CONSTRAINT (A2)
offLineCount_cofinal_lt_one_vanishes               THEOREM_CONSTRAINT (A3)
defect_le_all_pos_eq_zero                          THEOREM_CONSTRAINT (A4)
chebyshevExponent_half_forces_critical             THEOREM_CONSTRAINT (A6)
rh_claimed = false
```
-/

open Complex Matrix Filter

noncomputable section

namespace RhGap

/-! ## Partie I — Le contre-modèle : une observable radiale PROUVÉE depuis ζ -/

/-- `ρ.re < 1` est bien une observable radiale de tour : elle se factorise par le rayon du
cocycle au premier `p 0 = 2`. -/
theorem radialObservable_re_lt_one :
    TowerRadialObservable (fun ρ : ℂ => ρ.re < 1) := by
  refine ⟨fun r => (p 0 : ℝ) ^ (-(1 / 2 : ℝ)) < r 0, fun ρ => ?_⟩
  have hp : (1 : ℝ) < (p 0 : ℝ) := by exact_mod_cast one_lt_p_nat 0
  simp only [norm_twistedTowerCharacter]
  constructor
  · intro h
    exact Real.rpow_lt_rpow_of_exponent_lt hp (by linarith)
  · intro h
    by_contra hc
    push_neg at hc
    exact absurd (Real.rpow_le_rpow_of_exponent_le hp.le (by linarith : -(ρ.re - 1/2) ≤ -(1/2:ℝ)))
      (not_le.mpr h)

/-- **Un vrai zéro non trivial vérifie `Re ρ < 1`.**

Théorème de Hadamard–de la Vallée Poussin, via Mathlib. Sa preuve consomme le produit
eulérien. L'hypothèse consommée est bien `riemannZeta ρ = 0`. -/
theorem zetaZero_re_lt_one {ρ : ℂ} (hρ : riemannZeta ρ = 0) : ρ.re < 1 := by
  by_contra hc
  exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt (by simpa using hc)) hρ

/-- **LE CONTRE-MODÈLE — le saut méta du Tour 10DA est FAUX.**

Il existe une observable radiale de tour qui EST un théorème sur les vrais zéros. Donc
« `F` est une `TowerRadialObservable` » n'implique PAS « `F` n'est pas dérivable depuis
`ζ(ρ) = 0` ».

`towerRadialObservable_eq_at_re` reste vrai ; c'est l'INFÉRENCE qui en était tirée qui est
réfutée. Aucune route n'est fermée par appartenance à cette classe. -/
theorem towerRadial_does_not_block_zeta_provenance :
    ∃ F : ℂ → Prop, TowerRadialObservable F ∧ (∀ ρ : ℂ, riemannZeta ρ = 0 → F ρ) :=
  ⟨fun ρ => ρ.re < 1, radialObservable_re_lt_one, fun _ h => zetaZero_re_lt_one h⟩

/-! ## Partie II — H13-LOOP : la boucle n'est pas aveugle, elle amplifie -/

/-- Le projecteur idempotent de rang 1 modélisant une BOUCLE (`τ11` ou `τ55`). -/
def loopProjector : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

theorem loopProjector_idem : loopProjector * loopProjector = loopProjector := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [loopProjector, Matrix.mul_apply, Fin.sum_univ_two]

/-- **L'itération d'une boucle AMPLIFIE le scalaire.**

Contrairement à une flèche hors diagonale (nilpotente,
`nilpotent_offDiagonal_transition`), un chemin FERMÉ conserve exactement `z^n`. La boucle
n'est donc pas aveugle au module : H13-LOOP n'est pas réfutée par le Tour 10DA. -/
theorem loop_iterate_smul (z : ℂ) {n : ℕ} (hn : 0 < n) :
    (z • loopProjector) ^ n = z ^ n • loopProjector := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · rw [pow_succ, ih hk, smul_mul_smul_comm, loopProjector_idem, ← pow_succ]

/-- **H13-LOOP, forme conditionnelle : l'holonomie de boucle bornée ferme.**

Si les itérés de l'holonomie de boucle restent dans un compact fixe — c'est-à-dire si
`‖z‖^n` reste borné — alors `‖z‖ ≤ 1`. C'est la borne UNILATÉRALE, que la réflexion
transforme ensuite en égalité (A1 / `norm_twistedTower_ratio_eq_one_iff`).

L'hypothèse ne fixe aucune valeur : elle interdit seulement la dilatation cumulative. -/
theorem loopHolonomy_bounded_norm_le_one {x C : ℝ} (hx : 0 ≤ x)
    (h : ∀ n : ℕ, x ^ n ≤ C) : x ≤ 1 := by
  by_contra hc
  push_neg at hc
  obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt hc).eventually_gt_atTop C |>.exists
  exact absurd (h n) (not_le.mpr hn)

/-- Instanciation arithmétique : sur un bloc, l'holonomie de boucle bornée donne `d ≥ 0`,
et la borne réfléchie donne `d ≤ 0`. -/
theorem loopHolonomy_bounded_forces_critical {M N : ℕ} (hMN : M < N) (ρ : ℂ) {C C' : ℝ}
    (h : ∀ n : ℕ, ‖twistedTowerCharacter N ρ / twistedTowerCharacter M ρ‖ ^ n ≤ C)
    (h' : ∀ n : ℕ, ‖twistedTowerCharacter N ρ / twistedTowerCharacter M ρ‖⁻¹ ^ n ≤ C') :
    ρ.re = 1 / 2 := by
  have hx : (0 : ℝ) < ‖twistedTowerCharacter N ρ / twistedTowerCharacter M ρ‖ :=
    norm_pos_iff.mpr (div_ne_zero (twistedTowerCharacter_ne_zero N ρ)
      (twistedTowerCharacter_ne_zero M ρ))
  have h1 := loopHolonomy_bounded_norm_le_one (norm_nonneg _) h
  have h2 := loopHolonomy_bounded_norm_le_one (inv_nonneg.mpr (norm_nonneg _)) h'
  have hge : (1 : ℝ) ≤ ‖twistedTowerCharacter N ρ / twistedTowerCharacter M ρ‖ := by
    have hmul := mul_le_mul_of_nonneg_left h2 hx.le
    rwa [mul_inv_cancel₀ (ne_of_gt hx), mul_one] at hmul
  exact (norm_twistedTower_ratio_eq_one_iff hMN ρ).mp (le_antisymm h1 hge)

/-! ## Partie III — Les amplifications -/

/-! ### A1 — Réflexion : une borne UNILATÉRALE suffit -/

/-- **A1.** Si l'ensemble `Z` est stable par la réflexion fonctionnelle `ρ ↦ 1 - ρ` et si
tous ses membres vérifient la borne unilatérale `Re ρ ≤ 1/2`, alors tous sont sur la ligne.

Conséquence de conception : **il ne faut jamais prouver l'égalité.** Il suffit de la moitié,
l'équation fonctionnelle fournit l'autre. C'est la gate G4, sous forme de théorème. -/
theorem reflection_oneSided_forces_critical {Z : ℂ → Prop}
    (hrefl : ∀ ρ, Z ρ → Z (1 - ρ)) (hone : ∀ ρ, Z ρ → ρ.re ≤ 1 / 2)
    {ρ : ℂ} (hρ : Z ρ) : ρ.re = 1 / 2 := by
  have h1 := hone ρ hρ
  have h2 := hone (1 - ρ) (hrefl ρ hρ)
  simp only [Complex.sub_re, Complex.one_re] at h2
  linarith

/-- La même amplification, écrite sur le rayon de tour : la contractivité seule suffit. -/
theorem reflection_oneSided_norm_forces_critical {M N : ℕ} (hMN : M < N) (ρ : ℂ)
    (h : ‖twistedTowerCharacter N ρ / twistedTowerCharacter M ρ‖ ≤ 1)
    (h' : ‖twistedTowerCharacter N (1 - (starRingEnd ℂ) ρ)
            / twistedTowerCharacter M (1 - (starRingEnd ℂ) ρ)‖ ≤ 1) :
    ρ.re = 1 / 2 := by
  have hprod : ‖twistedTowerCharacter N ρ / twistedTowerCharacter M ρ‖
      * ‖twistedTowerCharacter N (1 - (starRingEnd ℂ) ρ)
          / twistedTowerCharacter M (1 - (starRingEnd ℂ) ρ)‖ = 1 := by
    rw [norm_twistedTower_ratio, norm_twistedTower_ratio, ← Real.rpow_add
      (div_pos (p_pos_real N) (p_pos_real M))]
    have hre : (1 - (starRingEnd ℂ) ρ).re = 1 - ρ.re := by simp
    rw [hre, show (-(ρ.re - 1 / 2) + -(1 - ρ.re - 1 / 2)) = 0 by ring, Real.rpow_zero]
  have hx : (0 : ℝ) < ‖twistedTowerCharacter N ρ / twistedTowerCharacter M ρ‖ :=
    norm_pos_iff.mpr (div_ne_zero (twistedTowerCharacter_ne_zero N ρ)
      (twistedTowerCharacter_ne_zero M ρ))
  refine (norm_twistedTower_ratio_eq_one_iff hMN ρ).mp ?_
  nlinarith [norm_nonneg (twistedTowerCharacter N (1 - (starRingEnd ℂ) ρ)
    / twistedTowerCharacter M (1 - (starRingEnd ℂ) ρ))]

/-! ### A2/A3 — Intégralité et monotonie du défaut `W` -/

/-- Le compteur de zéros hors ligne : à valeurs ENTIÈRES et MONOTONE en la hauteur.
Ce sont les deux seules propriétés utilisées ci-dessous. -/
structure OffLineCounter where
  /-- `W T` = nombre de paires de zéros hors ligne de hauteur `≤ T`. -/
  W : ℝ → ℕ
  /-- Le comptage ne peut que croître avec la hauteur. -/
  mono : Monotone W

/-- **A2 — l'intégralité : une borne réelle STRICTE en dessous de `1` suffit.**

On n'a JAMAIS besoin de prouver une annulation exacte. Il suffit d'une majoration
analytique dont la valeur numérique tombe strictement sous `1`. -/
theorem offLineCount_lt_one_eq_zero (Wc : OffLineCounter) {T f : ℝ}
    (hbound : (Wc.W T : ℝ) ≤ f) (hf : f < 1) : Wc.W T = 0 := by
  have : (Wc.W T : ℝ) < 1 := lt_of_le_of_lt hbound hf
  exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast this)

/-- **A3 — la monotonie : la borne à des hauteurs COFINALES suffit.**

On n'a pas besoin de la majoration à TOUTE hauteur. Il suffit qu'elle soit atteinte à des
hauteurs arbitrairement grandes : la monotonie la propage vers le bas, l'intégralité la
convertit en annulation. C'est une réduction réelle de la cible. -/
theorem offLineCount_cofinal_lt_one_vanishes (Wc : OffLineCounter)
    (hcof : ∀ T : ℝ, ∃ T' : ℝ, T ≤ T' ∧ (Wc.W T' : ℝ) < 1) (T : ℝ) : Wc.W T = 0 := by
  obtain ⟨T', hTT', hlt⟩ := hcof T
  have hle : Wc.W T ≤ Wc.W T' := Wc.mono hTT'
  have : (Wc.W T : ℝ) < 1 := lt_of_le_of_lt (by exact_mod_cast hle) hlt
  exact Nat.lt_one_iff.mp (by exact_mod_cast this)

/-! ### A4 — Une SUITE de régions sans zéro qui se resserrent suffit -/

/-- **A4.** Aucune borne exacte n'est requise : une famille de majorations
`|d| ≤ ε`, valable pour tout `ε > 0`, ferme. Autrement dit une suite de régions sans zéro
convergeant vers la ligne suffit, sans qu'aucun terme de la suite ne soit terminal. -/
theorem defect_le_all_pos_eq_zero {d : ℝ} (h : ∀ ε : ℝ, 0 < ε → |d| ≤ ε) : d = 0 := by
  by_contra hd
  have hpos : 0 < |d| := abs_pos.mpr hd
  have := h (|d| / 2) (by linarith)
  linarith

/-- Version tour : si le rayon du bloc est encadré par des couronnes arbitrairement
serrées, alors `d = 0`. -/
theorem tower_annulus_shrinking_forces_critical (ρ : ℂ)
    (h : ∀ ε : ℝ, 0 < ε → |ρ.re - 1 / 2| ≤ ε) : ρ.re = 1 / 2 := by
  have := defect_le_all_pos_eq_zero h
  linarith

/-! ### A6 — Seul l'exposant SUPÉRIEUR de Chebyshev est nécessaire -/

/-- **A6.** Un exposant d'erreur de Chebyshev `θ` fournit une majoration unilatérale des
parties réelles des zéros. Avec `θ = 1/2` et la réflexion (A1), il ferme.

Ceci nomme exactement l'objet analytique à produire : **une majoration, pas une identité,
et d'un seul côté.** -/
def ChebyshevExponentBound (Z : ℂ → Prop) (θ : ℝ) : Prop := ∀ ρ, Z ρ → ρ.re ≤ θ

theorem chebyshevExponent_half_forces_critical {Z : ℂ → Prop}
    (hrefl : ∀ ρ, Z ρ → Z (1 - ρ)) (h : ChebyshevExponentBound Z (1 / 2))
    {ρ : ℂ} (hρ : Z ρ) : ρ.re = 1 / 2 :=
  reflection_oneSided_forces_critical hrefl h hρ

/-- **Le défaut est majoré par l'excès de l'exposant.** Un exposant `θ` non terminal donne
malgré tout une majoration NON TRIVIALE du défaut : la route est graduelle, pas
tout-ou-rien. -/
theorem chebyshevExponent_bounds_defect {Z : ℂ → Prop} {θ : ℝ}
    (hrefl : ∀ ρ, Z ρ → Z (1 - ρ)) (h : ChebyshevExponentBound Z θ)
    {ρ : ℂ} (hρ : Z ρ) : |ρ.re - 1 / 2| ≤ θ - 1 / 2 := by
  have h1 := h ρ hρ
  have h2 := h (1 - ρ) (hrefl ρ hρ)
  simp only [Complex.sub_re, Complex.one_re] at h2
  rw [abs_le]
  constructor <;> linarith

end RhGap

end

section Certification

#check @RhGap.radialObservable_re_lt_one
#check @RhGap.zetaZero_re_lt_one
#check @RhGap.towerRadial_does_not_block_zeta_provenance
#check @RhGap.loop_iterate_smul
#check @RhGap.loopHolonomy_bounded_norm_le_one
#check @RhGap.loopHolonomy_bounded_forces_critical
#check @RhGap.reflection_oneSided_forces_critical
#check @RhGap.reflection_oneSided_norm_forces_critical
#check @RhGap.offLineCount_lt_one_eq_zero
#check @RhGap.offLineCount_cofinal_lt_one_vanishes
#check @RhGap.defect_le_all_pos_eq_zero
#check @RhGap.chebyshevExponent_half_forces_critical
#check @RhGap.chebyshevExponent_bounds_defect

#print axioms RhGap.towerRadial_does_not_block_zeta_provenance
#print axioms RhGap.loop_iterate_smul
#print axioms RhGap.loopHolonomy_bounded_forces_critical
#print axioms RhGap.reflection_oneSided_forces_critical
#print axioms RhGap.reflection_oneSided_norm_forces_critical
#print axioms RhGap.offLineCount_lt_one_eq_zero
#print axioms RhGap.offLineCount_cofinal_lt_one_vanishes
#print axioms RhGap.defect_le_all_pos_eq_zero
#print axioms RhGap.chebyshevExponent_half_forces_critical
#print axioms RhGap.chebyshevExponent_bounds_defect

end Certification
