/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26DPPoleLocalizationControl

/-!
# Tour 10CV / Round 26-DQ — un témoin symétrique (équation fonctionnelle + réflexion
conjuguée) portant un pôle simple hors ligne critique

`Round26DP` (E4a) a compilé que la localisation exacte d'un pôle simple de `-logDeriv G`
est un fait de méromorphie pur, aveugle à la position du zéro, en exhibant un témoin
`offLineWitness` totalement dégénéré (`s ↦ s - ρ₀`, sans aucune symétrie).

Objection naturelle : `ζ` n'est pas un témoin arbitraire, elle porte une équation
fonctionnelle ET une symétrie de réflexion conjuguée (`ζ(conj s) = conj(ζ(s))`). Ce module
ferme cette objection en montrant que même en imposant strictement CES DEUX symétries au
témoin, la classe entière des fonctions qui les possèdent reste aveugle à la position
radiale de leurs zéros.

`symmetricRadialWitness γ d` est le polynôme quartique dont les zéros sont exactement les
quatre points `1/2 ± d ± iγ` (le zéro `1/2 + d + iγ` et ses trois images sous
`s ↦ 1 - s`, `s ↦ conj s`, et leur composée). Il est entier, vérifie
`F(1-s) = F(s)` et `F(conj s) = conj(F(s))` EXACTEMENT — les deux symétries structurelles
de `ζ` — et pourtant place un pôle simple de `-logDeriv F` en `ρ = 1/2 + d + iγ` pour
n'importe quel `d ≠ 0` choisi à l'avance. Le caractère de tour `towerCharacter` y prend
la valeur `P^(-d)` exactement comme en `Round26DH`, donc AUCUNE trace de `d` n'est visible
dans l'appariement grammaire/tour.

`no_symmetry_package_law_forces_critical_line` est le no-go de classe correspondant : toute
loi qui ne consomme QUE (holomorphie entière + équation fonctionnelle + réflexion
conjuguée + `F ρ = 0`) pour conclure `Re ρ = 1/2` est réfutée, puisqu'elle serait
instanciée par `symmetricRadialWitness` à un point hors ligne.

Aucune hypothèse `W = 0`, `N = N₀`, absence de zéro à droite ou annulation de bord n'est
utilisée ici : ce module ajoute une contrainte négative supplémentaire à la classe des
routes irrecevables, il ne ferme pas LOCK-H.
-/

open Complex
open scoped BigOperators

noncomputable section

namespace RhGap

/-! ### Le témoin symétrique -/

/-- Le polynôme quartique dont les quatre zéros sont `1/2 ± d ± iγ` : par construction il
est invariant par `s ↦ 1 - s` (équation fonctionnelle) et par conjugaison complexe
(réflexion). -/
noncomputable def symmetricRadialWitness (γ d : ℝ) : ℂ → ℂ := fun s =>
  ((s - 1 / 2) ^ 2 - ((d : ℂ) + (γ : ℂ) * Complex.I) ^ 2) *
  ((s - 1 / 2) ^ 2 - ((d : ℂ) - (γ : ℂ) * Complex.I) ^ 2)

/-- Le zéro distingué du témoin, de partie réelle `1/2 + d` et de partie imaginaire `γ`. -/
noncomputable def radialZero (γ d : ℝ) : ℂ := 1 / 2 + (d : ℂ) + (γ : ℂ) * Complex.I

theorem symmetricRadialWitness_differentiable (γ d : ℝ) :
    Differentiable ℂ (symmetricRadialWitness γ d) := by
  unfold symmetricRadialWitness
  fun_prop

theorem symmetricRadialWitness_functional_equation (γ d : ℝ) (s : ℂ) :
    symmetricRadialWitness γ d (1 - s) = symmetricRadialWitness γ d s := by
  unfold symmetricRadialWitness
  have h : (1 : ℂ) - s - 1 / 2 = -(s - 1 / 2) := by ring
  rw [h, neg_pow]
  norm_num

theorem symmetricRadialWitness_conj (γ d : ℝ) (s : ℂ) :
    symmetricRadialWitness γ d ((starRingEnd ℂ) s) =
      (starRingEnd ℂ) (symmetricRadialWitness γ d s) := by
  unfold symmetricRadialWitness
  simp only [map_mul, map_sub, map_pow, map_add, map_ofNat, map_one, map_div₀,
    Complex.conj_I, Complex.conj_ofReal]
  ring_nf

theorem radialZero_re (γ d : ℝ) : (radialZero γ d).re = 1 / 2 + d := by
  simp [radialZero, Complex.add_re, Complex.mul_re]

theorem radialZero_im (γ d : ℝ) : (radialZero γ d).im = γ := by
  simp [radialZero, Complex.add_im, Complex.mul_im]

theorem symmetricRadialWitness_apply_radialZero (γ d : ℝ) :
    symmetricRadialWitness γ d (radialZero γ d) = 0 := by
  unfold symmetricRadialWitness radialZero
  have h : (1 : ℂ) / 2 + (d : ℂ) + (γ : ℂ) * Complex.I - 1 / 2 =
      (d : ℂ) + (γ : ℂ) * Complex.I := by ring
  rw [h]
  ring_nf

theorem symmetricRadialWitness_analyticAt (γ d : ℝ) (z : ℂ) :
    AnalyticAt ℂ (symmetricRadialWitness γ d) z := by
  unfold symmetricRadialWitness
  fun_prop

theorem symmetricRadialWitness_apply_half (γ d : ℝ) :
    symmetricRadialWitness γ d (1 / 2) = (((d ^ 2 + γ ^ 2 : ℝ)) : ℂ) ^ 2 := by
  unfold symmetricRadialWitness
  have h : (1 : ℂ) / 2 - 1 / 2 = 0 := by ring
  rw [h]
  push_cast
  ring_nf
  simp [Complex.I_sq]

theorem symmetricRadialWitness_analyticOrderAt_ne_top (γ d : ℝ) (hγ : γ ≠ 0) (z : ℂ) :
    analyticOrderAt (symmetricRadialWitness γ d) z ≠ ⊤ := by
  intro htop
  have hana : AnalyticOnNhd ℂ (symmetricRadialWitness γ d) Set.univ := fun w _ =>
    symmetricRadialWitness_analyticAt γ d w
  have hev : ∀ᶠ w in nhds z, symmetricRadialWitness γ d w = 0 :=
    analyticOrderAt_eq_top.mp htop
  have hzero : Set.EqOn (symmetricRadialWitness γ d) 0 Set.univ :=
    hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z) hev
  have hhalf := hzero (Set.mem_univ (1 / 2 : ℂ))
  rw [symmetricRadialWitness_apply_half] at hhalf
  have hne : ((((d ^ 2 + γ ^ 2 : ℝ)) : ℂ)) ≠ 0 := by
    have : d ^ 2 + γ ^ 2 > 0 := by positivity
    exact_mod_cast this.ne'
  simp only [Pi.zero_apply] at hhalf
  exact (pow_ne_zero 2 hne) hhalf

theorem symmetricRadialWitness_pole_localization (γ d : ℝ) (hγ : γ ≠ 0) :
    meromorphicOrderAt (fun s => -logDeriv (symmetricRadialWitness γ d) s) (radialZero γ d)
      = ((-1 : ℤ) : WithTop ℤ) :=
  meromorphicOrderAt_neg_logDeriv_eq_neg_one_of_zero
    (symmetricRadialWitness_analyticAt γ d (radialZero γ d))
    (symmetricRadialWitness_analyticOrderAt_ne_top γ d hγ (radialZero γ d))
    (symmetricRadialWitness_apply_radialZero γ d)

/-! ### Le caractère de tour est aveugle à `d` sur ce témoin -/

theorem norm_towerCharacter_radialZero {P : ℝ} (hP : 0 < P) (γ d : ℝ) :
    ‖towerCharacter P (radialZero γ d)‖ = P ^ (-d) := by
  rw [norm_towerCharacter hP, radialZero_re]
  norm_num

/-! ### Le témoin symétrique existe à tout rayon -/

/-- **Théorème principal.**  Pour n'importe quelle hauteur `γ ≠ 0` et n'importe quel défaut
radial `d`, il existe une fonction entière `F`, vérifiant EXACTEMENT l'équation
fonctionnelle `F(1-s) = F(s)` et la réflexion conjuguée `F(conj s) = conj(F(s))`, dont un
zéro `ρ` a pour hauteur `γ` et pour partie réelle `1/2 + d`, et dont la dérivée
logarithmique porte un pôle simple exact en `ρ`. -/
theorem exists_symmetric_witness_at_every_radius (γ d : ℝ) (hγ : γ ≠ 0) :
    ∃ (F : ℂ → ℂ) (ρ : ℂ),
      Differentiable ℂ F ∧
      (∀ s, F (1 - s) = F s) ∧
      (∀ s, F ((starRingEnd ℂ) s) = (starRingEnd ℂ) (F s)) ∧
      F ρ = 0 ∧ ρ.im = γ ∧ ρ.re = 1 / 2 + d ∧
      meromorphicOrderAt (fun s => -logDeriv F s) ρ = ((-1 : ℤ) : WithTop ℤ) :=
  ⟨symmetricRadialWitness γ d, radialZero γ d,
    symmetricRadialWitness_differentiable γ d,
    symmetricRadialWitness_functional_equation γ d,
    symmetricRadialWitness_conj γ d,
    symmetricRadialWitness_apply_radialZero γ d,
    radialZero_im γ d, radialZero_re γ d,
    symmetricRadialWitness_pole_localization γ d hγ⟩

/-- **Le no-go de classe.**  Aucune loi qui ne consomme que (holomorphie entière + équation
fonctionnelle + réflexion conjuguée + annulation en `ρ`) ne peut forcer `Re ρ = 1/2` : la
classe entière des témoins symétriques la réfute, à `d = 1/4` et `γ = 1`. -/
theorem no_symmetry_package_law_forces_critical_line
    (Law : (ℂ → ℂ) → ℂ → Prop)
    (hderive : ∀ F ρ, Differentiable ℂ F → (∀ s, F (1 - s) = F s) →
        (∀ s, F ((starRingEnd ℂ) s) = (starRingEnd ℂ) (F s)) → F ρ = 0 → Law F ρ)
    (hforces : ∀ F ρ, Law F ρ → ρ.re = 1 / 2) : False := by
  obtain ⟨F, ρ, hdiff, hfe, hconj, hzero, _, hre, _⟩ :=
    exists_symmetric_witness_at_every_radius 1 (1 / 4) (by norm_num)
  have hlaw : Law F ρ := hderive F ρ hdiff hfe hconj hzero
  have : ρ.re = 1 / 2 := hforces F ρ hlaw
  rw [hre] at this
  norm_num at this

end RhGap

section Certification

#check @RhGap.exists_symmetric_witness_at_every_radius
#check @RhGap.no_symmetry_package_law_forces_critical_line

#print axioms RhGap.exists_symmetric_witness_at_every_radius
#print axioms RhGap.no_symmetry_package_law_forces_critical_line

end Certification
