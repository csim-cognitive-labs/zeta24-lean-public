/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26B4VoiceIdentityAnchor
import RhGapCriterion.ZetaNontrivialZeroResidueSeriesP4_5

/-!
# Tour 26-B4 / checkpoint 34 — exhibition arithmétique de la voix sur un bloc premier réel

Ce module relie l'ancrage de voix (`voiceScaleCharacter`, dans
`Round26B4VoiceIdentityAnchor.lean`) à l'objet réellement présent dans la formule explicite
exacte compilée : `nontrivialZeroResidueTerm`, la contribution d'un zéro individuel évaluée
en un point premier réel. On montre :

* (V1) le terme individuel transporte exactement sous changement d'échelle multiplicatif ;
* (V2) le facteur d'échelle normalisé par `1/2` EST le caractère de voix ;
* (V3) la contribution d'un zéro sur un bloc premier réel ordonné se compose exactement par
  concaténation de blocs adjacents (télescopage) ;
* (V4) le terme individuel ne s'annule jamais : aucune amplitude arbitraire ;
* (V5)-(V6) le transport d'échelle sépare deux zéros distincts, y compris un zéro de son
  conjugué, sur cet objet réel de la formule explicite ;
* (V7) la contribution d'un bloc ne dépend que de ses deux bornes premières, pas du chemin
  interne — fait DÉFINITIONNEL dont la portée est DÉGÉNÉRÉE : l'injectivité de la suite des
  premiers force deux blocs canoniques de mêmes bornes à être le MÊME bloc
  (`no_distinct_same_boundary_blocks`, `Round26B4ConstellationRefinementTable.lean`), si bien
  qu'il ne compare jamais deux blocs réels distincts.

Aucun énoncé ici ne prouve RH, ne borne `B4`, ni ne fixe de région sans zéro : c'est un
théorème de portée qui exhibe, sur l'objet réel de la formule explicite compilée, la même
séparation de voix déjà établie abstraitement pour `voiceScaleCharacter`.
-/

noncomputable section

open Complex

namespace RhGap

/-! ## 1. Le bloc premier réel ordonné et sa contribution -/

/-- Contribution d'un zéro individuel au bloc premier réel ordonné : l'incrément de son
terme propre dans la formule explicite exacte, entre les deux premiers de bord du bloc. -/
noncomputable def blockZeroContribution
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n k : ℕ) : ℂ :=
  nontrivialZeroResidueTerm (p (n + k)) ρ - nontrivialZeroResidueTerm (p n) ρ

/-! ## 2. Transport d'échelle exact du terme individuel -/

/-- **(V1)** Le terme individuel d'un zéro transporte exactement sous un changement
d'échelle multiplicatif `lam ≥ 0` : le facteur de sortie est `lam ^ ρ`, sans coefficient
libre. -/
theorem nontrivialZeroResidueTerm_scale
    (lam x : ℝ) (hlam : 0 ≤ lam) (hx : 0 ≤ x)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    nontrivialZeroResidueTerm (lam * x) ρ
      = (lam : ℂ) ^ (ρ : ℂ) * nontrivialZeroResidueTerm x ρ := by
  unfold nontrivialZeroResidueTerm Perron.f
  have hcast : ((lam * x : ℝ) : ℂ) ^ (ρ : ℂ)
      = (lam : ℂ) ^ (ρ : ℂ) * (x : ℂ) ^ (ρ : ℂ) := by
    rw [show ((lam * x : ℝ) : ℂ) = ((lam : ℝ) : ℂ) * ((x : ℝ) : ℂ) by push_cast; ring]
    exact Complex.mul_cpow_ofReal_nonneg hlam hx (ρ : ℂ)
  simp only [hcast]
  ring

/-- **(V2)** Le facteur d'échelle, normalisé par `-1/2`, EST le caractère de voix
`voiceScaleCharacter`, à condition de reparamétrer l'échelle multiplicative `lam` par son
logarithme réel. -/
theorem scale_factor_eq_voiceScaleCharacter
    (lam : ℝ) (hlam : 0 < lam) (ρ : ℂ) :
    (lam : ℂ) ^ (ρ - ((1 / 2 : ℝ) : ℂ)) = voiceScaleCharacter ρ (Real.log lam) := by
  have hlamne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  unfold voiceScaleCharacter
  rw [Complex.cpow_def_of_ne_zero hlamne, Complex.ofReal_log hlam.le, mul_comm]

/-! ## 3. Composition exacte par jointure de blocs adjacents -/

/-- **(V3)** La contribution d'un zéro sur un bloc réel se compose exactement par jointure de
blocs adjacents : télescopage pur, sans reste. -/
theorem blockZeroContribution_join
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n k₁ k₂ : ℕ) :
    blockZeroContribution ρ n (k₁ + k₂)
      = blockZeroContribution ρ n k₁ + blockZeroContribution ρ (n + k₁) k₂ := by
  unfold blockZeroContribution
  have hidx : n + (k₁ + k₂) = (n + k₁) + k₂ := by omega
  rw [hidx]
  ring

/-! ## 4. Aucune amplitude arbitraire : le terme individuel ne s'annule jamais -/

/-- **(V4)** Le terme individuel d'un zéro ne s'annule jamais en un point réel strictement
positif : son amplitude, entièrement déterminée par `ρ`, n'est jamais nulle. -/
theorem nontrivialZeroResidueTerm_ne_zero
    (x : ℝ) (hx : 0 < x) (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    nontrivialZeroResidueTerm x ρ ≠ 0 := by
  unfold nontrivialZeroResidueTerm Perron.f
  have hzero : riemannZeta (ρ : ℂ) = 0 := ρ.2.1
  have hmultpos : 0 < zetaZeroMultiplicity (ρ : ℂ) := zetaZeroMultiplicity_pos hzero
  have hmult : (zetaZeroMultiplicity (ρ : ℂ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hmultpos.ne'
  have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hxpow_ne : (x : ℂ) ^ (ρ : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hxne]
    exact Complex.exp_ne_zero _
  have hre := isNontrivialZetaZero_re_mem_Ioo ρ.2
  have hρne : (ρ : ℂ) ≠ 0 := by
    intro h
    have hre0 : (ρ : ℂ).re = 0 := by rw [h]; simp
    exact hre.1.ne' hre0
  have hρp1ne : (ρ : ℂ) + 1 ≠ 0 := by
    intro h
    have hre1 : (ρ : ℂ).re + 1 = 0 := by
      have := congrArg Complex.re h
      simpa using this
    have hpos := hre.1
    linarith
  have hden : (ρ : ℂ) * ((ρ : ℂ) + 1) ≠ 0 := mul_ne_zero hρne hρp1ne
  exact mul_ne_zero (neg_ne_zero.mpr hmult) (div_ne_zero hxpow_ne hden)

/-! ## 5. Le transport d'échelle sépare les zéros, y compris d'un zéro à son conjugué -/

/-- **(V5)** Si le facteur de transport d'échelle coïncide pour deux zéros à toute échelle
multiplicative positive, ces deux zéros sont égaux. Conséquence directe de l'injectivité du
caractère de voix via la reparamétrisation logarithmique (V2). -/
theorem scale_transport_separates_zeros {ρ₁ ρ₂ : ℂ}
    (h : ∀ lam : ℝ, 0 < lam →
      (lam : ℂ) ^ (ρ₁ - ((1 / 2 : ℝ) : ℂ)) = (lam : ℂ) ^ (ρ₂ - ((1 / 2 : ℝ) : ℂ))) :
    ρ₁ = ρ₂ := by
  apply voiceScaleCharacter_injective
  intro a
  have hexp : (0 : ℝ) < Real.exp a := Real.exp_pos a
  have := h (Real.exp a) hexp
  rw [scale_factor_eq_voiceScaleCharacter (Real.exp a) hexp ρ₁,
      scale_factor_eq_voiceScaleCharacter (Real.exp a) hexp ρ₂, Real.log_exp a] at this
  exact this

/-- **(V6)** Sur l'objet réel du facteur de transport d'échelle, un zéro non trivial se
sépare toujours de son conjugué : il existe une échelle où les deux facteurs de transport
diffèrent. -/
theorem scale_transport_separates_conjugate_zeros {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    ∃ lam : ℝ, 0 < lam ∧
      (lam : ℂ) ^ ((starRingEnd ℂ) ρ - ((1 / 2 : ℝ) : ℂ))
        ≠ (lam : ℂ) ^ (ρ - ((1 / 2 : ℝ) : ℂ)) := by
  by_contra hcon
  push Not at hcon
  have heq : (starRingEnd ℂ) ρ = ρ := scale_transport_separates_zeros hcon
  obtain ⟨_, hne, _⟩ := grammarZeroModeEnergy_cannot_separate_conjugate_zeros hρ
  exact hne heq

/-! ## 6. La contribution d'un bloc ne dépend que de ses bornes -/

/-- **(V7)** La contribution d'un zéro sur un bloc premier réel ne dépend que des deux
premiers de bord du bloc, pas du chemin d'indices interne qui les relie. Fait VRAI mais
DÉFINITIONNEL (différence des deux termes de bord) et de portée DÉGÉNÉRÉE : l'injectivité de la
suite des premiers force deux blocs canoniques de mêmes bornes `(n₁,k₁)` et `(n₂,k₂)` à être
EXACTEMENT LE MÊME bloc — voir `no_distinct_same_boundary_blocks` dans
`Round26B4ConstellationRefinementTable.lean`. Ce théorème ne compare donc jamais deux blocs
réels distincts et n'établit aucun aveuglement à l'ordre intérieur par une telle comparaison. -/
theorem blockZeroContribution_boundary_only
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n₁ k₁ n₂ k₂ : ℕ)
    (hstart : p n₁ = p n₂) (hend : p (n₁ + k₁) = p (n₂ + k₂)) :
    blockZeroContribution ρ n₁ k₁ = blockZeroContribution ρ n₂ k₂ := by
  unfold blockZeroContribution
  rw [hstart, hend]

/-! ## 7. Où vit l'ordre intérieur : la famille de raffinement (ajout d'audit du principal)

(V7) montre qu'un bloc PRIS SEUL ne retient de la voix que ses deux bords — un fait DÉFINITIONNEL
dont la portée est en outre DÉGÉNÉRÉE : ses hypothèses ne peuvent être satisfaites que par le
MÊME bloc canonique (`no_distinct_same_boundary_blocks`), donc (V7) ne compare jamais deux blocs
réels distincts et ne démontre pas, par lui-même, d'aveuglement à l'ordre intérieur. L'ordre
intérieur n'est de toute façon pas porté par une valeur unique, mais par la FAMILLE
`k ↦ blockZeroContribution ρ n k` tout entière. (V8) identifie ses incréments : ce sont
exactement les contributions premier-par-premier. C'est là, et non dans un bloc isolé, que
l'ordre réel devient visible. -/

/-- **(V8)** L'incrément de la famille de raffinement en `k` est exactement la contribution
du zéro entre deux premiers CONSÉCUTIFS. La suite des incréments parcourt donc les vraies
occurrences dans leur vrai ordre. -/
theorem blockZeroContribution_step
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n k : ℕ) :
    blockZeroContribution ρ n (k + 1) - blockZeroContribution ρ n k
      = nontrivialZeroResidueTerm (p (n + k + 1)) ρ
        - nontrivialZeroResidueTerm (p (n + k)) ρ := by
  unfold blockZeroContribution
  have hidx : n + (k + 1) = (n + k) + 1 := by omega
  rw [hidx]
  ring

end RhGap
