/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26DOSplitInertTowerStep

/-!
# Tour 10CV / Round 26-DP — E4a : la localisation du pôle est aveugle à la ligne critique,
et correction de lecture de E2 en coordonnée de norme idéale

Ce module exécute E4a du programme causal et corrige, en la compilant, la sur-lecture de E2.

## E4a — élimination de la famille « localisation du pôle = cause terminale »

`Round26DK` conclut `meromorphicOrderAt (-logDeriv (ζ·F)) ρ = -1` à partir de deux
hypothèses seulement : `ζ ρ = 0` et `F` analytique non dégénérée en `ρ`.  Aucune équation
fonctionnelle, aucune primitivité, aucune multiplicativité n'y entre.

`meromorphicOrderAt_neg_logDeriv_eq_neg_one_of_zero` compile la version STRICTEMENT PLUS
GÉNÉRALE : la conclusion vaut pour toute fonction `G` analytique en `ρ`, d'ordre fini, qui
s'y annule.  C'est un fait de méromorphie, pas d'arithmétique.

`exists_offLine_pole_localization` exhibe alors un témoin explicite dont le zéro est HORS
ligne critique et qui satisfait exactement la même conclusion.  Donc :

```text
localisation exacte d'un pôle simple  =>  ligne critique     REFUTÉ (classe entière)
```

Témoin externe correspondant dans un vrai univers arithmétique : Diamond–Montgomery–Vorhauer
(Math. Ann. 334, 2006) fournissent un système de Beurling avec produit eulérien et
`N_B(x) = κx + O(x^θ)` possédant une infinité de zéros hors ligne ; la dérivée logarithmique
de son zêta y porte les mêmes pôles simples par le théorème générique ci-dessus.  Le témoin
Lean est un contre-modèle exact ; le témoin DMV est sa réalisation arithmétique.

E4b (canal tordu de Beurling avec sélecteur `(1 + ε_p^m)/2`) n'est PAS effectué : il
exigerait de supposer une continuation méromorphe ou de fabriquer une pseudo-`L`, donc
d'injecter le résultat dans le contrôle.

## Correction de lecture de E2 — la coordonnée de norme idéale

`Round26DO` a compilé que la grammaire fixe le PAS de la tour sur les premiers rationnels
(`p` scindé : pas `log p` ; `p` inerte : pas `2 log p`), et que les deux grilles radiales
diffèrent hors ligne.  La cause primitive de ce fait est plus basse que `K` : elle
n'utilise que `σ ∈ {±1}` et le sélecteur `(1 + σ^m)/2`.

Et surtout, dans la bonne coordonnée `N(p) = p^(f(p))`, les deux grilles REDEVIENNENT la
même tour :

```text
m = f(p)·k   ==>   p^(-m d) = N(p)^(-k d),   e^(-iγ m log p) = e^(-iγ k log N(p))
```

`surviving_floor_eq_tower_over_idealNorm` et `towerCharacter_idealNorm_radialDeform`
compilent exactement cela : la grammaire fixe le DEGRÉ RÉSIDUEL, donc le pas ; après
passage à la norme idéale, `d` reste un paramètre radial parfaitement libre, et le no-go de
classe de `Round26DN` s'applique verbatim dans cette coordonnée.

E2 doit donc être lu comme le raccord exact `χ₃(p) → f(p) → log N(p) → tour harmonique`,
et NON comme une loi imposant `d = 0`.
-/

open Complex
open scoped BigOperators

noncomputable section

namespace RhGap

/-! ### E4a — la conclusion de DK est un théorème de méromorphie -/

/-- **Généralisation exacte de `Round26DK`.**  Pour TOUTE fonction analytique en `ρ`,
d'ordre d'annulation fini, qui s'annule en `ρ`, la dérivée logarithmique a un pôle
exactement simple.  Ni équation fonctionnelle, ni primitivité, ni multiplicativité, ni même
`ζ` n'interviennent. -/
theorem meromorphicOrderAt_neg_logDeriv_eq_neg_one_of_zero
    {G : ℂ → ℂ} {ρ : ℂ} (hG : AnalyticAt ℂ G ρ) (htop : analyticOrderAt G ρ ≠ ⊤)
    (hzero : G ρ = 0) :
    meromorphicOrderAt (fun s => -logDeriv G s) ρ = ((-1 : ℤ) : WithTop ℤ) := by
  have hnat : analyticOrderNatAt G ρ ≠ 0 :=
    analyticOrderNatAt_ne_zero_of_eq_zero hG htop hzero
  have hord : meromorphicOrderAt (logDeriv G) ρ = ((-1 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_logDeriv_eq_neg_one hG htop hnat
  exact (meromorphicOrderAt_neg (f := logDeriv G) (x := ρ)).symm.trans hord

/-- Le témoin le plus simple possible : une fonction entière dont l'unique zéro est placé où
l'on veut. -/
noncomputable def offLineWitness (ρ₀ : ℂ) : ℂ → ℂ := fun s => s - ρ₀

theorem offLineWitness_analyticAt (ρ₀ z : ℂ) : AnalyticAt ℂ (offLineWitness ρ₀) z :=
  (analyticAt_id.sub analyticAt_const)

@[simp] theorem offLineWitness_apply_self (ρ₀ : ℂ) : offLineWitness ρ₀ ρ₀ = 0 := by
  simp [offLineWitness]

theorem offLineWitness_analyticOrderAt_ne_top (ρ₀ : ℂ) :
    analyticOrderAt (offLineWitness ρ₀) ρ₀ ≠ ⊤ := by
  intro htop
  have hana : AnalyticOnNhd ℂ (offLineWitness ρ₀) Set.univ := fun z _ =>
    offLineWitness_analyticAt ρ₀ z
  have hev : ∀ᶠ z in nhds ρ₀, offLineWitness ρ₀ z = 0 := analyticOrderAt_eq_top.mp htop
  have hzero : Set.EqOn (offLineWitness ρ₀) 0 Set.univ :=
    hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ ρ₀) hev
  have := hzero (Set.mem_univ (ρ₀ + 1))
  simp [offLineWitness] at this

/-- La conclusion exacte de `Round26DK`, réalisée par le témoin, en n'importe quel point. -/
theorem offLineWitness_pole_localization (ρ₀ : ℂ) :
    meromorphicOrderAt (fun s => -logDeriv (offLineWitness ρ₀) s) ρ₀
      = ((-1 : ℤ) : WithTop ℤ) :=
  meromorphicOrderAt_neg_logDeriv_eq_neg_one_of_zero
    (offLineWitness_analyticAt ρ₀ ρ₀) (offLineWitness_analyticOrderAt_ne_top ρ₀)
    (offLineWitness_apply_self ρ₀)

/-- **E4a — VERDICT.**  Il existe une fonction entière, non dégénérée, dont le zéro est
strictement hors de la ligne critique et qui satisfait exactement la conclusion de
`Round26DK`/`Round26DL`.  La localisation exacte d'un pôle simple ne peut donc pas être une
cause terminale : elle est aveugle à la position du zéro. -/
theorem exists_offLine_pole_localization :
    ∃ (G : ℂ → ℂ) (ρ₀ : ℂ),
      AnalyticAt ℂ G ρ₀ ∧ G ρ₀ = 0 ∧ ρ₀.re ≠ 1 / 2 ∧
        meromorphicOrderAt (fun s => -logDeriv G s) ρ₀ = ((-1 : ℤ) : WithTop ℤ) := by
  refine ⟨offLineWitness (3 / 4 + Complex.I), 3 / 4 + Complex.I,
    offLineWitness_analyticAt _ _, offLineWitness_apply_self _, ?_,
    offLineWitness_pole_localization _⟩
  norm_num [Complex.add_re, Complex.div_re]

/-! ### Correction de lecture de E2 — degré résiduel et norme idéale -/

/-- Le degré résiduel lu sur la grammaire : `1` si le premier est scindé (`σ = 1`), `2` s'il
est inerte (`σ = -1`). -/
noncomputable def residueDegree (n : ℕ) : ℕ := if sigma n = 1 then 1 else 2

theorem residueDegree_pos (n : ℕ) : 0 < residueDegree n := by
  unfold residueDegree
  split <;> norm_num

/-- La norme du premier idéal au-dessus de `p n`. -/
noncomputable def idealNorm (n : ℕ) : ℝ := (p n : ℝ) ^ (residueDegree n)

theorem idealNorm_pos (n : ℕ) : 0 < idealNorm n :=
  pow_pos (p_pos_real n) _

/-- Le caractère de tour est multiplicatif en la base, donc changer de base pour une
puissance revient à changer le pas de la tour. -/
theorem towerCharacter_pow_base {A : ℝ} (hA : 0 < A) (ρ : ℂ) (f : ℕ) :
    towerCharacter (A ^ f) ρ = (towerCharacter A ρ) ^ f := by
  induction f with
  | zero => simp [towerCharacter]
  | succ k ih =>
      rw [pow_succ, towerCharacter_mul_base (pow_pos hA k) hA, ih, pow_succ]

/-- **La coordonnée qui réunifie les deux grilles.**  Les étages survivants au-dessus d'un
premier, scindé ou inerte, sont exactement les puissances du caractère de tour de base
`N(p) = p^(f(p))` : une seule et même tour harmonique dans la coordonnée de norme idéale. -/
theorem surviving_floor_eq_tower_over_idealNorm (n : ℕ) (ρ : ℂ) (k : ℕ) :
    (towerCharacter (p n : ℝ) ρ) ^ (residueDegree n * k)
      = (towerCharacter (idealNorm n) ρ) ^ k := by
  rw [idealNorm, towerCharacter_pow_base (p_pos_real n), ← pow_mul]

/-- Dans cette coordonnée, le module ne dépend que du défaut horizontal, uniformément en la
grammaire. -/
theorem norm_towerCharacter_idealNorm_pow (n : ℕ) (ρ : ℂ) (k : ℕ) :
    ‖(towerCharacter (idealNorm n) ρ) ^ k‖
      = (idealNorm n) ^ (-((k : ℝ) * (ρ.re - 1 / 2))) :=
  norm_towerCharacter_pow (idealNorm_pos n) ρ k

/-- **La correction décisive.**  Dans la coordonnée de norme idéale, la déformation radiale
agit encore par un unique scalaire réel strictement positif : le no-go de classe de
`Round26DN` s'applique VERBATIM.  La grammaire fixe le degré résiduel, donc le pas de la
tour vue sur les premiers rationnels ; elle ne fixe toujours pas `d`. -/
theorem towerCharacter_idealNorm_radialDeform (n : ℕ) (ρ : ℂ) (d : ℝ) :
    towerCharacter (idealNorm n) (radialDeform d ρ)
      = (((idealNorm n) ^ (-d) : ℝ) : ℂ) * towerCharacter (idealNorm n) ρ :=
  towerCharacter_radialDeform (idealNorm_pos n) ρ d

/-- Énoncé de synthèse de la correction : la grammaire détermine entièrement le degré
résiduel, et le degré résiduel détermine entièrement le pas ; mais le module reste
`N(p)^(-k·d)`, donc un détecteur de `d`, jamais une contrainte. -/
theorem residueDegree_determined_by_grammar (n : ℕ) :
    (sigma n = 1 → residueDegree n = 1) ∧ (sigma n = -1 → residueDegree n = 2) := by
  constructor
  · intro h
    simp [residueDegree, h]
  · intro h
    have : sigma n ≠ 1 := by rw [h]; norm_num
    simp [residueDegree, this]

end RhGap

section Certification

#check @RhGap.meromorphicOrderAt_neg_logDeriv_eq_neg_one_of_zero
#check @RhGap.offLineWitness_pole_localization
#check @RhGap.exists_offLine_pole_localization
#check @RhGap.surviving_floor_eq_tower_over_idealNorm
#check @RhGap.norm_towerCharacter_idealNorm_pow
#check @RhGap.towerCharacter_idealNorm_radialDeform
#check @RhGap.residueDegree_determined_by_grammar

#print axioms RhGap.meromorphicOrderAt_neg_logDeriv_eq_neg_one_of_zero
#print axioms RhGap.exists_offLine_pole_localization
#print axioms RhGap.surviving_floor_eq_tower_over_idealNorm
#print axioms RhGap.towerCharacter_idealNorm_radialDeform

end Certification
