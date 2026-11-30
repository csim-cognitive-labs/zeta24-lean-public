/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26DVChebyshevPoleObstruction

/-!
# Tour 10DC / Round 26-DW — le seuil de résidu, et les quatre hypothèses de pont

Le Tour 10DB a isolé l'unique maillon ouvert :

```text
ChebyshevExponentGivesLogDerivBound θ : ChebyshevErrorExponent θ → LogDerivBoundedRightOf θ
```

Ce module fait deux choses.

## Partie I — AFFAIBLIR LA CIBLE (gain immédiat, compilé)

`LogDerivBoundedNear` demande une borne `‖−ζ'/ζ‖ ≤ C` en TOUT point d'un voisinage épointé.
C'est plus que nécessaire.

La limite `(w−ρ)·(−ζ'/ζ)(w) → −m(ρ)` porte un ENTIER `m(ρ) ≥ 1`. Il suffit donc de faire
descendre `‖(w−ρ)·(−ζ'/ζ)(w)‖` **strictement sous 1**, et seulement asymptotiquement :

```text
LogDerivResidueBelowOne ρ :  ∃ c < 1, ∀ᶠ w in 𝓝[≠] ρ, ‖(w−ρ)·(−ζ'/ζ)(w)‖ ≤ c
```

C'est exactement l'amplification d'intégralité A2 (Tour 10DA-R), transportée du compteur
`W` vers la multiplicité `m`. Et c'est **strictement plus faible** : compilé,
`residueThreshold_strictly_weaker` exhibe une fonction non bornée près de `ρ` dont le
résidu échelonné vaut `1/2`.

```text
LogDerivBoundedNear ρ  ⇒  LogDerivResidueBelowOne ρ  ⇒  riemannZeta ρ ≠ 0
      (forte)                    (faible, suffisante)
```

## Partie II — les quatre hypothèses de pont, nommées

Aucune n'est prouvée. Elles sont déclarées pour que les cibles du programme soient
explicites et comparables. Voir `research/tour10dc_bridge_hypotheses_20260815/`.

```text
P1  Mellin / Abel + théorème d'identité      provenance : produit eulérien
P2  Perron / rectangle fini                  provenance : résidus, évite le prolongement
P3  Seuil de résidu (compilé ici)            provenance : intégralité de m
P4  Positivité du canal combiné ζ·L(χ₃)      provenance : Λ(n)(1+χ₃(n)) ≥ 0, contourne Chebyshev
```

## Classification

```text
residueBelowOne_forces_ne_zero       THEOREM_CONSTRAINT  inconditionnel  ← la force affaiblie
boundedNear_imp_residueBelowOne      TRANSPORT_LEMMA     (P3 est plus faible)
residueThreshold_strictly_weaker     EXACT_COUNTERMODEL  (strictement plus faible)
residueBelowOne_forces_re_le         THEOREM_CONSTRAINT  inconditionnel
P1_* P2_* P4_*                       PONTS OUVERTS, nommés, prouvés nulle part
rh_claimed = false
```
-/

open Complex Filter Topology

noncomputable section

namespace RhGap

/-! ## Partie I — Le seuil de résidu -/

/-- **La cible affaiblie.**

Le résidu échelonné `(w−ρ)·(−ζ'/ζ)(w)` reste asymptotiquement sous un seuil `c < 1`.

Aucune borne sur `−ζ'/ζ` elle-même n'est demandée : la fonction peut parfaitement être non
bornée près de `ρ`. Seul compte le franchissement du seuil `1`, parce que la limite est un
ENTIER. -/
def LogDerivResidueBelowOne (ρ : ℂ) : Prop :=
  ∃ c : ℝ, c < 1 ∧ ∀ᶠ w in 𝓝[≠] ρ, ‖(w - ρ) * (-logDeriv riemannZeta w)‖ ≤ c

/-- **LA FORCE, sous sa forme la plus faible connue.**

Si le résidu échelonné passe asymptotiquement sous `1`, alors `ρ` n'est pas un zéro.

La preuve est l'amplification d'intégralité : la limite vaut `m(ρ)`, un entier `≥ 1` ; une
majoration asymptotique par `c < 1` la contredit. C'est A2 appliquée à la multiplicité au
lieu du compteur `W`. -/
theorem residueBelowOne_forces_ne_zero {ρ : ℂ} (h : LogDerivResidueBelowOne ρ) :
    riemannZeta ρ ≠ 0 := by
  intro hρ
  obtain ⟨c, hc, hev⟩ := h
  have hpole := (tendsto_mul_neg_logDeriv_riemannZeta_zero hρ).norm
  have hlim : Tendsto (fun w => ‖(w - ρ) * (-logDeriv riemannZeta w)‖) (𝓝[≠] ρ)
      (𝓝 ((zetaZeroMultiplicity ρ : ℝ))) := by
    simpa using hpole
  have hle : ((zetaZeroMultiplicity ρ : ℕ) : ℝ) ≤ c := le_of_tendsto hlim hev
  have hpos := zetaZeroMultiplicity_pos hρ
  have : (1 : ℝ) ≤ ((zetaZeroMultiplicity ρ : ℕ) : ℝ) := by exact_mod_cast hpos
  linarith

/-- **P3 est bien plus faible que la borne locale.**

Une borne `‖−ζ'/ζ‖ ≤ C` près de `ρ` entraîne le seuil de résidu : le facteur `‖w−ρ‖` le
fait descendre sous n'importe quel seuil. -/
theorem boundedNear_imp_residueBelowOne {ρ : ℂ} (h : LogDerivBoundedNear ρ) :
    LogDerivResidueBelowOne ρ := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  have h0 : Tendsto (fun w => ‖(w - ρ) * (-logDeriv riemannZeta w)‖) (𝓝[≠] ρ) (𝓝 0) := by
    simpa using (tendsto_mul_of_boundedNear h).norm
  have hmem : ∀ᶠ w in 𝓝[≠] ρ, ‖(w - ρ) * (-logDeriv riemannZeta w)‖ < 1 / 2 :=
    h0 (Iio_mem_nhds (by norm_num))
  exact hmem.mono fun w hw => hw.le

/-- **Et STRICTEMENT plus faible.**

Contre-modèle : `g w = 1/(2w)` près de `ρ = 0`. Son résidu échelonné vaut identiquement
`1/2 < 1`, alors que `g` n'est bornée sur aucun voisinage épointé de `0`. Le seuil de
résidu est donc une condition réellement plus faible qu'une borne locale, et non une
reformulation. -/
theorem residueThreshold_strictly_weaker :
    ∃ g : ℂ → ℂ,
      (∀ w : ℂ, w ≠ 0 → ‖(w - 0) * g w‖ = 1 / 2) ∧
      ¬ (∃ C r : ℝ, 0 < r ∧ ∀ w : ℂ, w ≠ 0 → ‖w - 0‖ < r → ‖g w‖ ≤ C) := by
  refine ⟨fun w => 1 / (2 * w), fun w hw => ?_, ?_⟩
  · rw [sub_zero]
    rw [show w * (1 / (2 * w)) = 1 / 2 by field_simp]
    norm_num
  · rintro ⟨C, r, hr, hb⟩
    set M : ℝ := max C 0 + 1 with hM
    have hMpos : 0 < M := by positivity
    set ε : ℝ := min r M⁻¹ / 2 with hε
    have hεpos : 0 < ε := by
      have : 0 < min r M⁻¹ := lt_min hr (inv_pos.mpr hMpos)
      simpa [hε] using half_pos this
    have hεr : ε < r := by
      have h1 : min r M⁻¹ ≤ r := min_le_left _ _
      simp only [hε]
      linarith
    have hεM : ε ≤ M⁻¹ / 2 := by
      have : min r M⁻¹ ≤ M⁻¹ := min_le_right _ _
      simp only [hε]; linarith
    have hne : (ε : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hεpos
    have hnorm : ‖((ε : ℂ) - 0)‖ = ε := by simp [abs_of_pos hεpos]
    have hval : ‖(1 : ℂ) / (2 * (ε : ℂ))‖ = 1 / (2 * ε) := by
      rw [norm_div, norm_mul]
      simp [abs_of_pos hεpos]
    have hbig : M ≤ 1 / (2 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      have : 2 * ε ≤ M⁻¹ := by linarith
      calc M * (2 * ε) ≤ M * M⁻¹ := by nlinarith [hMpos]
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hMpos)
    have hCM : C < M := by
      have : C ≤ max C 0 := le_max_left _ _
      simp only [hM]; linarith
    have := hb (ε : ℂ) hne (by rw [hnorm]; exact hεr)
    rw [hval] at this
    linarith

/-- **Assemblage : le seuil de résidu à droite de `θ` majore les parties réelles.**

Version affaiblie de `logDerivBoundedRightOf_forces_re_le` (Tour 10DB). C'est désormais la
cible minimale connue du pont. -/
def LogDerivResidueBelowOneRightOf (θ : ℝ) : Prop :=
  ∀ ρ : ℂ, θ < ρ.re → ρ ≠ 1 → LogDerivResidueBelowOne ρ

theorem residueBelowOne_forces_re_le {θ : ℝ} (h : LogDerivResidueBelowOneRightOf θ)
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) (h1 : ρ ≠ 1) : ρ.re ≤ θ := by
  by_contra hc
  push_neg at hc
  exact residueBelowOne_forces_ne_zero (h ρ hc h1) hρ

/-- La cible du Tour 10DB implique la cible affaiblie : tout travail fait sur `P1`, `P2` ou
`P4` reste valable, et peut désormais viser le seuil plutôt que la borne. -/
theorem boundedRightOf_imp_residueBelowOneRightOf {θ : ℝ} (h : LogDerivBoundedRightOf θ) :
    LogDerivResidueBelowOneRightOf θ :=
  fun ρ hre h1 => boundedNear_imp_residueBelowOne (h ρ hre h1)

/-! ## Partie II — Les quatre hypothèses de pont, déclarées

Aucune n'est prouvée ici, aucune n'est supposée ailleurs dans le dépôt. Elles sont nommées
pour rendre les cibles explicites et comparables. -/

/-- **Le Mellin de l'erreur de Chebyshev.** L'objet nommé par l'ingénierie inverse du
Tour 10DB ; sa majoration intégrable est déjà compilée
(`chebyshevError_mellin_majorant`). -/
def mellinChebyshevError (s : ℂ) : ℂ :=
  ∫ x in Set.Ioi (1 : ℝ), ((chebyshevError x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)

/-- **P1 — Mellin / Abel.** L'identité de Mellin sur `Re s > 1`, à établir par sommation
d'Abel depuis `-logDeriv riemannZeta s = LSeries ↗Λ s` (produit eulérien).

C'est le premier des trois sous-lemmes de la route classique ; les deux autres sont la
convergence absolue (majorant déjà compilé, `chebyshevError_mellin_majorant`) et le
théorème d'identité. -/
def P1_MellinIdentity : Prop :=
  ∀ s : ℂ, 1 < s.re →
    -logDeriv riemannZeta s = s / (s - 1) + s * mellinChebyshevError s

/-- **P2 — Perron sur un rectangle fini.** Sur tout rectangle contenant `ρ` et évitant
`s = 1`, la formule de Perron confronte la taille `x^(Re ρ)` du résidu à la majoration
`x^θ` de l'erreur. Route qui évite le prolongement analytique global au profit d'un calcul
de résidus en région bornée — l'infrastructure `PerronPort/ResidueCalcOnRectangles` existe. -/
def P2_PerronRectangleContradiction (θ : ℝ) : Prop :=
  ChebyshevErrorExponent θ →
    ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ ≠ 1 → ρ.re ≤ θ

/-- **P4 — Positivité du canal combiné.** Les coefficients de Dirichlet du canal combiné
`-logDeriv (ζ · L(·,χ₃))` sont `Λ(n)·(1 + χ₃(n)) ≥ 0`, puisque `χ₃(n) ∈ {0, ±1}`.

Cette route ne consomme PAS l'exposant de Chebyshev : elle viserait directement le seuil de
résidu, et elle est graduable — c'est le mécanisme classique des régions sans zéro. -/
def P4_CombinedChannelPositivity (θ : ℝ) : Prop :=
  LogDerivResidueBelowOneRightOf θ

end RhGap

end

section Certification

#check @RhGap.residueBelowOne_forces_ne_zero
#check @RhGap.boundedNear_imp_residueBelowOne
#check @RhGap.residueThreshold_strictly_weaker
#check @RhGap.residueBelowOne_forces_re_le
#check @RhGap.boundedRightOf_imp_residueBelowOneRightOf

#print axioms RhGap.residueBelowOne_forces_ne_zero
#print axioms RhGap.boundedNear_imp_residueBelowOne
#print axioms RhGap.residueThreshold_strictly_weaker
#print axioms RhGap.residueBelowOne_forces_re_le
#print axioms RhGap.boundedRightOf_imp_residueBelowOneRightOf

end Certification
