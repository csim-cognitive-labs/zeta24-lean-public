/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26DJChi3WalshCompression
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Tour 10CV / Round 26-DK — le canal combiné `(Z + X)/2` et l'impossibilité de compensation

`Round26CP` isole le pôle de `Z = -ζ'/ζ` en un zéro droit de `ζ`.  La question restée
ouverte était de savoir si l'adjonction du canal différentiel `X = -L'/L(·,χ)` pouvait
annuler ce pôle — auquel cas il faudrait supposer `L(ρ,χ) ≠ 0`, c'est-à-dire une hypothèse
de type GRH, interdite par la gate anti-circularité.

La réponse est non, et elle est purement structurelle : la somme des deux dérivées
logarithmiques est la dérivée logarithmique du PRODUIT,

```text
Z + X = -ζ'/ζ - L'/L = -(ζ·L)'/(ζ·L) = -logDeriv (ζ·L)
```

et l'ordre d'annulation d'un produit est la SOMME des ordres.  Un éventuel zéro de `L` en
`ρ` augmente donc l'ordre du produit ; il ne peut pas le diminuer.  Aucun calcul de résidu
n'est nécessaire, et aucune non-annulation de `L` n'est supposée.

Le théorème générique `meromorphicOrderAt_neg_logDeriv_zeta_mul_eq_neg_one` est énoncé pour
un facteur `F` quelconque analytique et non identiquement nul en `ρ` : il couvre donc en une
fois toute la classe des canaux différentiels adjoints, pas seulement `χ₃`.

Anti-circularité : aucune hypothèse `W = 0`, `N = N₀`, absence de zéro droit, annulation de
bord, ni non-annulation de `L` n'est utilisée.  L'hypothèse portée est `ζ ρ = 0`, dont on
DÉDUIT un pôle — c'est une conséquence, jamais une prémisse.
-/

open Complex Filter
open scoped Topology

noncomputable section

namespace RhGap

/-! ### Ordre naturel non nul en un zéro d'ordre fini -/

/-- Si une fonction analytique s'annule en `x` sans y être identiquement nulle, son ordre
naturel d'annulation est non nul. -/
theorem analyticOrderNatAt_ne_zero_of_eq_zero
    {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x)
    (htop : analyticOrderAt f x ≠ ⊤) (hzero : f x = 0) :
    analyticOrderNatAt f x ≠ 0 := by
  have hne : analyticOrderAt f x ≠ 0 := hf.analyticOrderAt_ne_zero.mpr hzero
  unfold analyticOrderNatAt
  intro hcon
  exact hne (ENat.toNat_eq_zero.mp hcon |>.resolve_right htop)

/-! ### Le canal combiné a un pôle exactement simple, sans compensation possible -/

/-- **Impossibilité de compensation.**  En un zéro de `ζ`, la dérivée logarithmique du
produit `ζ·F` a un pôle exactement simple, pour TOUT facteur `F` analytique et non
identiquement nul en `ρ`.  Un zéro éventuel de `F` en `ρ` ajoute son ordre à celui de `ζ` :
il renforce le pôle au lieu de l'annuler. -/
theorem meromorphicOrderAt_neg_logDeriv_zeta_mul_eq_neg_one
    {F : ℂ → ℂ} {ρ : ℂ}
    (hρ : riemannZeta ρ = 0)
    (hF : AnalyticAt ℂ F ρ) (hFtop : analyticOrderAt F ρ ≠ ⊤) :
    meromorphicOrderAt (fun s => -logDeriv (fun z => riemannZeta z * F z) s) ρ
      = ((-1 : ℤ) : WithTop ℤ) := by
  have hζ : AnalyticAt ℂ riemannZeta ρ := analyticAt_riemannZeta_of_zero hρ
  have hζtop : analyticOrderAt riemannZeta ρ ≠ ⊤ := riemannZeta_analyticOrderAt_ne_top hρ
  have hmul : AnalyticAt ℂ (fun z => riemannZeta z * F z) ρ := hζ.mul hF
  have hmultop : analyticOrderAt (fun z => riemannZeta z * F z) ρ ≠ ⊤ := by
    rw [show (fun z => riemannZeta z * F z) = riemannZeta * F from rfl,
      analyticOrderAt_mul hζ hF]
    exact WithTop.add_ne_top.mpr ⟨hζtop, hFtop⟩
  have hmulzero : (fun z => riemannZeta z * F z) ρ = 0 := by simp [hρ]
  have hnat : analyticOrderNatAt (fun z => riemannZeta z * F z) ρ ≠ 0 :=
    analyticOrderNatAt_ne_zero_of_eq_zero hmul hmultop hmulzero
  have hord : meromorphicOrderAt (logDeriv (fun z => riemannZeta z * F z)) ρ
      = ((-1 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_logDeriv_eq_neg_one hmul hmultop hnat
  have hneg : meromorphicOrderAt (-(logDeriv (fun z => riemannZeta z * F z))) ρ
      = meromorphicOrderAt (logDeriv (fun z => riemannZeta z * F z)) ρ :=
    meromorphicOrderAt_neg.symm
  exact hneg.trans hord

/-! ### Instanciation sur une `L`-fonction de Dirichlet non triviale -/

/-- La `L`-fonction d'un caractère de Dirichlet non trivial n'est identiquement nulle au
voisinage d'aucun point : elle vaut une valeur non nulle en `1`.  Ce n'est PAS une
non-annulation ponctuelle en `ρ` — c'est seulement l'exclusion du cas dégénéré `L ≡ 0`. -/
theorem analyticOrderAt_LFunction_ne_top
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (ρ : ℂ) :
    analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ ⊤ := by
  intro htop
  have hana : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) Set.univ := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hev : ∀ᶠ z in 𝓝 ρ, DirichletCharacter.LFunction χ z = 0 :=
    analyticOrderAt_eq_top.mp htop
  have hzero : Set.EqOn (DirichletCharacter.LFunction χ) 0 Set.univ :=
    hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ ρ) hev
  exact DirichletCharacter.LFunction_apply_one_ne_zero hχ (hzero (Set.mem_univ 1))

/-- **Le canal combiné `Z + X`.**  Pour tout caractère de Dirichlet non trivial, la dérivée
logarithmique de `ζ · L(·,χ)` a un pôle exactement simple en chaque zéro de `ζ`.  Aucune
hypothèse de non-annulation de `L` en `ρ` n'est requise : un zéro de `L` renforcerait le
pôle. -/
theorem meromorphicOrderAt_combinedChannel_eq_neg_one
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) :
    meromorphicOrderAt
      (fun s => -logDeriv (fun z => riemannZeta z * DirichletCharacter.LFunction χ z) s) ρ
      = ((-1 : ℤ) : WithTop ℤ) :=
  meromorphicOrderAt_neg_logDeriv_zeta_mul_eq_neg_one hρ
    ((DirichletCharacter.differentiable_LFunction hχ).analyticAt ρ)
    (analyticOrderAt_LFunction_ne_top hχ ρ)

end RhGap
