/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26EBTrueZeroLoopPowerBounded
import RhGapCriterion.Round26DZChebyshevFamilyClosure
import RhGapCriterion.Round26CUPrimeChannelCompletion
import RhGapCriterion.ZetaPerronResidueInterface

/-!
# Tour 10DI / Round 26-EC — SOCKET TEST : brancher chaque pièce dans la prise terminale

Ce module ne cherche aucun objet nouveau, n'ouvre aucun programme et ne modifie aucun
théorème existant. Il BRANCHE les candidats déjà compilés dans la prise terminale

```text
TrueZeroRightHalfPlane  →  RiemannHypothesis        (Round26EB, inchangé)
```

et demande à Lean leur relation EXACTE avec elle. Chaque classification du tableau final
est adossée à un théorème de ce fichier ou du corpus ; aucune n'est verbale.

## Ce que le test a effectivement décidé

```text
§1  LogDerivResidueBelowOne ρ  ↔  riemannZeta ρ ≠ 0                (ρ ≠ 1)
§2  le fait de bande NontrivialZeroInStrip est PROUVÉ, plus supposé
§3  PrimeChannelRegularityBudget  ↔  NoRightZetaZero
§4  NoRightZetaZero  ↔  RiemannHypothesis
§5  TrueZeroRightHalfPlane  ↔  NoRightZetaZero                     (par réflexion)
§6  les cinq autres pièces, classées par théorème
```

Conséquence directe : le « budget de régularité du canal premier » est **exactement** une
réécriture du demi-plan droit sans zéro, donc exactement RH. Ce n'est pas une découverte
négative — c'est la certification que la prise est bien branchée, et que tout le contenu
scientifique restant est du côté PROVENANCE.

## Classification

```text
logDerivResidueBelowOne_iff_zeta_ne_zero          IFF_COMPILED
nontrivialZeroInStrip_holds                       THEOREM (fait classique, plus supposé)
primeChannelRegularityBudget_iff_noRightZetaZero  IFF_COMPILED
noRightZetaZero_iff_riemannHypothesis             IFF_COMPILED
trueZeroRightHalfPlane_iff_noRightZetaZero        IFF_COMPILED
primeChannelRegularityBudget_iff_riemannHypothesis IFF_COMPILED
rh_claimed = false
```

`RIEMANN_HYPOTHESIS_PROVED = false` : aucune provenance non supposée n'est fournie ici.
-/

open Complex Filter Topology

noncomputable section

namespace RhGap

/-! ## §1 — TEST PRIORITAIRE : que signifie exactement le budget LOCAL ?

Le sens `→` est `residueBelowOne_forces_ne_zero` (Round26DW). Le sens `←` n'utilise rien
de nouveau : `analyticAt_logDeriv_riemannZeta` (ZetaPerronResidueInterface) donne
l'analyticité de `ζ'/ζ` hors pôle et hors zéro, donc la continuité, donc l'annulation du
résidu échelonné à la limite. -/

/-- **La réciproque locale.** Hors du pôle, la non-annulation de `ζ` en `ρ` suffit à faire
descendre le résidu échelonné sous `1/2`, donc sous le seuil `1`.

Aucune hypothèse nouvelle : seule l'analyticité de `logDeriv ζ` en un point régulier
non-nul, déjà compilée. -/
theorem logDerivResidueBelowOne_of_ne_zero {ρ : ℂ} (hρ1 : ρ ≠ 1)
    (hne : riemannZeta ρ ≠ 0) : LogDerivResidueBelowOne ρ := by
  have hana : AnalyticAt ℂ (logDeriv riemannZeta) ρ :=
    analyticAt_logDeriv_riemannZeta hρ1 hne
  have hcont : ContinuousAt (fun w : ℂ => (w - ρ) * (-logDeriv riemannZeta w)) ρ :=
    (continuousAt_id.sub continuousAt_const).mul hana.continuousAt.neg
  have h0 : Tendsto (fun w : ℂ => (w - ρ) * (-logDeriv riemannZeta w)) (𝓝 ρ) (𝓝 0) := by
    have h := hcont
    rw [ContinuousAt] at h
    simpa using h
  refine ⟨1 / 2, by norm_num, ?_⟩
  have hn : Tendsto (fun w : ℂ => ‖(w - ρ) * (-logDeriv riemannZeta w)‖) (𝓝[≠] ρ) (𝓝 0) := by
    simpa using (h0.mono_left nhdsWithin_le_nhds).norm
  have hmem : ∀ᶠ w in 𝓝[≠] ρ, ‖(w - ρ) * (-logDeriv riemannZeta w)‖ < 1 / 2 :=
    hn (Iio_mem_nhds (by norm_num))
  exact hmem.mono fun w hw => hw.le

/-- **Le budget local EST exactement la non-annulation.**

Le seuil de résidu ne porte donc, ponctuellement, aucune information au-delà de
« `ρ` n'est pas un zéro ». Toute la force du programme est dans la QUANTIFICATION
globale, pas dans l'objet local. -/
theorem logDerivResidueBelowOne_iff_zeta_ne_zero {ρ : ℂ} (hρ1 : ρ ≠ 1) :
    LogDerivResidueBelowOne ρ ↔ riemannZeta ρ ≠ 0 :=
  ⟨residueBelowOne_forces_ne_zero, logDerivResidueBelowOne_of_ne_zero hρ1⟩

/-! ## §2 — Le fait de bande, PROUVÉ

`Round26DY` isolait `NontrivialZeroInStrip` comme un fait classique SUPPOSÉ, pour ne pas
le dissimuler dans l'objet de provenance. Il est ici démontré, uniquement depuis
l'équation fonctionnelle `riemannZeta_one_sub`, la non-annulation sur `Re s ≥ 1`, la
non-annulation de `Γ` et le lieu des zéros du cosinus. Il quitte donc la liste des
prémisses. -/

/-- Un zéro trivial a une partie réelle `≤ -2`. -/
theorem re_le_neg_two_of_isTrivialZetaZero {ρ : ℂ} (h : IsTrivialZetaZero ρ) :
    ρ.re ≤ -2 := by
  obtain ⟨n, rfl⟩ := h
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hre : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
  rw [hre]
  linarith

/-- **Le fait de bande.** Un zéro non trivial a une partie réelle strictement positive.

Preuve : si `Re ρ ≤ 0`, alors `s = 1 - ρ` vérifie `Re s ≥ 1`, donc `ζ(s) ≠ 0`, `Γ(s) ≠ 0`
et `(2π)^(-s) ≠ 0` ; l'équation fonctionnelle force `cos(π s / 2) = 0`, donc
`s = 2k + 1` et `ρ = -2k`. Le cas `k = 0` est exclu par `ζ(0) = -1/2 ≠ 0`, et `k ≥ 1`
fait de `ρ` un zéro trivial. -/
theorem re_pos_of_nontrivial_zeta_zero {ρ : ℂ} (hzero : riemannZeta ρ = 0)
    (htriv : ¬ IsTrivialZetaZero ρ) : 0 < ρ.re := by
  by_contra hcon
  push_neg at hcon
  -- `ρ ≠ 0`, car `ζ(0) = -1/2`
  have hρ0 : ρ ≠ 0 := by
    intro h
    rw [h, riemannZeta_zero] at hzero
    norm_num at hzero
  set s : ℂ := 1 - ρ with hs
  have hsre : 1 ≤ s.re := by
    simp only [hs, Complex.sub_re, Complex.one_re]
    linarith
  have hζs : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hsre
  have hsnat : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [this] at hsre
    linarith
  have hs1 : s ≠ 1 := by
    intro h
    apply hρ0
    have : (1 : ℂ) - ρ = 1 := by rw [← hs]; exact h
    linear_combination -this
  have hfun := riemannZeta_one_sub hsnat hs1
  have hone : (1 : ℂ) - s = ρ := by rw [hs]; ring
  rw [hone, hzero] at hfun
  -- les autres facteurs sont non nuls, donc le cosinus s'annule
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hsnat
  have hπne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpow : ((2 : ℂ) * (Real.pi : ℂ)) ^ (-s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero hπne))
  have hcos : Complex.cos (↑Real.pi * s / 2) = 0 := by
    rcases mul_eq_zero.mp hfun.symm with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · rcases mul_eq_zero.mp h'' with h₃ | h₃
          · exact absurd h₃ two_ne_zero
          · exact absurd h₃ hpow
        · exact absurd h'' hΓ
      · exact h'
    · exact absurd h hζs
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
  have hsval : s = 2 * (k : ℂ) + 1 := by
    have h2 : (Real.pi : ℂ) * s = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
      linear_combination 2 * hk
    exact mul_left_cancel₀ hπne h2
  have hρval : ρ = -2 * (k : ℂ) := by
    have : ρ = 1 - s := by rw [hs]; ring
    rw [this, hsval]; ring
  -- `Re ρ = -2k ≤ 0` donne `k ≥ 0`, et `ρ ≠ 0` donne `k ≥ 1`
  have hkre : ρ.re = -2 * (k : ℝ) := by
    rw [hρval]; simp
  have hkpos : 0 < k := by
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · exfalso
      have : (k : ℝ) < 0 := by exact_mod_cast hk0
      rw [hkre] at hcon
      linarith
    · exfalso
      apply hρ0
      rw [hρval, hk0]; simp
    · exact hk0
  -- `ρ = -2 * ((k-1) + 1)` : c'est un zéro trivial
  apply htriv
  refine ⟨(k - 1).toNat, ?_⟩
  have hcast : (((k - 1).toNat : ℕ) : ℂ) = ((k : ℂ) - 1) := by
    have : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) this
  rw [hρval, hcast]; ring

/-- Le fait de bande, sous la forme exacte du prédicat de `Round26DY`. Il n'est donc plus
une prémisse : partout où `NontrivialZeroInStrip` était demandé, on peut passer ce terme. -/
theorem nontrivialZeroInStrip_holds : NontrivialZeroInStrip :=
  fun _ hzero htriv _ => re_pos_of_nontrivial_zeta_zero hzero htriv

/-! ## §3 — TEST GLOBAL : le budget est-il le demi-plan sans zéro ? -/

/-- Alias de test : le demi-plan droit ouvert est sans zéro de `ζ`. Aucun objet nouveau,
aucune structure : c'est le pur énoncé cible. -/
def NoRightZetaZero : Prop :=
  ∀ ρ : ℂ, 1 / 2 < ρ.re → ρ ≠ 1 → riemannZeta ρ ≠ 0

/-- **Le budget global EST le demi-plan droit sans zéro.**

Composition transparente du test local §1. Le budget n'ajoute donc rien à l'énoncé
« pas de zéro à droite de la ligne » : c'est une REFORMULATION EXACTE. -/
theorem primeChannelRegularityBudget_iff_noRightZetaZero :
    PrimeChannelRegularityBudget ↔ NoRightZetaZero := by
  constructor
  · intro B ρ hre h1
    exact residueBelowOne_forces_ne_zero (B.budget ρ hre h1)
  · intro h
    exact ⟨fun ρ hre h1 => logDerivResidueBelowOne_of_ne_zero h1 (h ρ hre h1)⟩

/-! ## §4 — TEST DE LA PRISE : les deux sens -/

/-- Sens `→` : pas de zéro à droite ⟹ RH. Consomme la réflexion et le fait de bande
maintenant prouvé (§2), donc plus aucune prémisse ouverte. -/
theorem riemannHypothesis_of_noRightZetaZero (h : NoRightZetaZero) : RiemannHypothesis := by
  intro ρ hzero htriv hne1
  have hup : ρ.re ≤ 1 / 2 := by
    by_contra hc
    push_neg at hc
    exact h ρ hc hne1 hzero
  have hpos : 0 < ρ.re := re_pos_of_nontrivial_zeta_zero hzero htriv
  have hrefl : riemannZeta (1 - ρ) = 0 := riemannZeta_zetaReflect_eq_zero hzero hpos
  have hne1' : (1 : ℂ) - ρ ≠ 1 := by
    intro hh
    have : ρ = 0 := by linear_combination -hh
    rw [this] at hpos
    simp at hpos
  have hlow : ((1 : ℂ) - ρ).re ≤ 1 / 2 := by
    by_contra hc
    push_neg at hc
    exact h _ hc hne1' hrefl
  simp only [Complex.sub_re, Complex.one_re] at hlow
  linarith

/-- Sens `←` : RH ⟹ pas de zéro à droite. Un zéro de partie réelle `> 1/2` ne peut pas
être trivial (`re ≤ -2`), donc RH lui impose `re = 1/2`. -/
theorem noRightZetaZero_of_riemannHypothesis (h : RiemannHypothesis) : NoRightZetaZero := by
  intro ρ hre h1 hzero
  have htriv : ¬ IsTrivialZetaZero ρ := by
    intro ht
    have := re_le_neg_two_of_isTrivialZetaZero ht
    linarith
  have := h ρ hzero (fun hh => htriv hh) h1
  linarith

/-- **La prise, dans les deux sens.** -/
theorem noRightZetaZero_iff_riemannHypothesis :
    NoRightZetaZero ↔ RiemannHypothesis :=
  ⟨riemannHypothesis_of_noRightZetaZero, noRightZetaZero_of_riemannHypothesis⟩

/-- **Réponse formelle à la question A/B/C/D : c'est A.**

`PrimeChannelRegularityBudget` est exactement RH. Ni plus fort, ni plus faible. -/
theorem primeChannelRegularityBudget_iff_riemannHypothesis :
    PrimeChannelRegularityBudget ↔ RiemannHypothesis :=
  primeChannelRegularityBudget_iff_noRightZetaZero.trans noRightZetaZero_iff_riemannHypothesis

/-! ## §5 — Relation avec le faux objet TDD : les deux orientations coïncident

`Round26EB` oriente la cible dans l'autre sens (`true zero → 1/2 ≤ Re ρ`), le budget
exclut le côté `Re ρ > 1/2`. La réflexion identifie les deux. -/

/-- **Les deux orientations globales sont le MÊME énoncé.**

`→` : un zéro à droite serait, par réflexion, un zéro à gauche, interdit par la cible.
`←` : un zéro à gauche serait, par réflexion, un zéro à droite, interdit par le budget. -/
theorem trueZeroRightHalfPlane_iff_noRightZetaZero :
    TrueZeroRightHalfPlane ↔ NoRightZetaZero := by
  constructor
  · intro h ρ hre h1 hzero
    have htriv : ¬ IsTrivialZetaZero ρ := by
      intro ht
      have := re_le_neg_two_of_isTrivialZetaZero ht
      linarith
    have hZ : IsNontrivialZetaZero ρ := ⟨hzero, htriv, h1⟩
    have hR : IsNontrivialZetaZero (1 - (starRingEnd ℂ) ρ) :=
      (reflectConjZero ⟨ρ, hZ⟩).property
    have h2 : 1 / 2 ≤ (1 - (starRingEnd ℂ) ρ).re := h _ hR.1 hR.2.1 hR.2.2
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at h2
    linarith
  · intro h ρ hzero htriv h1
    by_contra hc
    push_neg at hc
    have hZ : IsNontrivialZetaZero ρ := ⟨hzero, htriv, h1⟩
    have hR : IsNontrivialZetaZero (1 - (starRingEnd ℂ) ρ) :=
      (reflectConjZero ⟨ρ, hZ⟩).property
    have hre : 1 / 2 < (1 - (starRingEnd ℂ) ρ).re := by
      simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
      linarith
    exact h _ hre hR.2.2 hR.1

/-- Et donc, en une ligne, la cible TDD de `Round26EB` est exactement RH — ce que
`trueZeroLoopPowerBounded_iff_rh` disait déjà pour la forme de boucle. -/
theorem trueZeroRightHalfPlane_iff_riemannHypothesis :
    TrueZeroRightHalfPlane ↔ RiemannHypothesis :=
  trueZeroRightHalfPlane_iff_noRightZetaZero.trans noRightZetaZero_iff_riemannHypothesis

/-! ## §6 — Les autres pièces, branchées dans la même prise

Chaque pièce reçoit un `↔` avec `RiemannHypothesis` OU rien. Aucune classification n'est
écrite sans théorème. -/

/-- Version globale de la forme ÉNERGIE : bornée en tout vrai zéro. -/
def TrueZeroPrimeChannelEnergyBounded : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → ¬ IsTrivialZetaZero ρ → ρ ≠ 1 → PrimeChannelEnergyBounded ρ

/-- Version globale de la forme DS (couronne de tour uniforme). -/
def TrueZeroTowerTransportBounded : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → ¬ IsTrivialZetaZero ρ → ρ ≠ 1 →
    TowerTransportBounded (fun n => twistedTowerCharacter n ρ)

/-- La forme ÉNERGIE, globalisée, est exactement RH (via
`primeChannelEnergyBounded_iff_critical`, Round26DX). -/
theorem trueZeroPrimeChannelEnergyBounded_iff_riemannHypothesis :
    TrueZeroPrimeChannelEnergyBounded ↔ RiemannHypothesis := by
  constructor
  · intro h ρ hz ht h1
    exact (primeChannelEnergyBounded_iff_critical ρ).mp (h ρ hz ht h1)
  · intro h ρ hz ht h1
    exact (primeChannelEnergyBounded_iff_critical ρ).mpr (h ρ hz ht h1)

/-- La forme DS, globalisée, est exactement RH (via `towerTransportBounded_iff_critical`,
Round26DX). -/
theorem trueZeroTowerTransportBounded_iff_riemannHypothesis :
    TrueZeroTowerTransportBounded ↔ RiemannHypothesis := by
  constructor
  · intro h ρ hz ht h1
    exact (towerTransportBounded_iff_critical ρ).mp (h ρ hz ht h1)
  · intro h ρ hz ht h1
    exact (towerTransportBounded_iff_critical ρ).mpr (h ρ hz ht h1)

/-- La forme BOUCLE de `Round26EB`, sur le bloc canonique certifié `[2,4)`, est exactement
RH. C'est `trueZeroLoopPowerBounded_iff_rh` instancié — repris ici pour que le tableau du
socket test soit lisible d'un seul tenant. -/
theorem trueZeroLoopPowerBounded_canonicalBlock_iff_riemannHypothesis :
    TrueZeroLoopPowerBounded loopBlockM loopBlockN ↔ RiemannHypothesis :=
  trueZeroLoopPowerBounded_iff_rh loopBlock_lt

/-! ### La régularité analytique du canal grammatical premier -/

/-- Le canal grammatical premier est analytique en tout point du demi-plan droit ouvert,
hors du pôle. -/
def PrimeGrammarChannelAnalyticRightOfHalf : Prop :=
  ∀ ρ : ℂ, 1 / 2 < ρ.re → ρ ≠ 1 → AnalyticAt ℂ primeGrammarChannelContinuation ρ

/-- Réciproque manquante du Tour 26-CU : hors zéro et hors pôle, le canal grammatical EST
analytique — la correction prime-power l'est déjà (`analyticAt_primePowerCorrectionTerm`),
et `-ζ'/ζ` l'est en tout point régulier non-nul. -/
theorem analyticAt_primeGrammarChannelContinuation_of_ne_zero
    {ρ : ℂ} (hre : (1 : ℝ) / 2 < ρ.re) (hρ1 : ρ ≠ 1) (hne : riemannZeta ρ ≠ 0) :
    AnalyticAt ℂ primeGrammarChannelContinuation ρ := by
  have hmain : AnalyticAt ℂ (fun z : ℂ => -logDeriv riemannZeta z) ρ :=
    (analyticAt_logDeriv_riemannZeta hρ1 hne).neg
  have hcorr : AnalyticAt ℂ (fun z : ℂ => z * primePowerCorrectionMellin z) ρ :=
    analyticAt_primePowerCorrectionTerm (s := ρ) hre
  change AnalyticAt ℂ
    ((fun z : ℂ => -logDeriv riemannZeta z)
      - fun z : ℂ => z * primePowerCorrectionMellin z) ρ
  exact hmain.sub hcorr

/-- **L'analyticité du canal grammatical à droite de la ligne est exactement RH.**

`→` : `analytic_primeGrammarChannel_impossible_at_right_zero` (Round26CU).
`←` : la réciproque ci-dessus. Le canal grammatical n'apporte donc, en tant qu'ÉNONCÉ,
rien de plus que le demi-plan sans zéro — son contenu propre est entièrement du côté
provenance (la décomposition en quatre secteurs grammaticaux). -/
theorem primeGrammarChannelAnalyticRightOfHalf_iff_riemannHypothesis :
    PrimeGrammarChannelAnalyticRightOfHalf ↔ RiemannHypothesis := by
  rw [← noRightZetaZero_iff_riemannHypothesis]
  constructor
  · intro h ρ hre h1 hzero
    exact analytic_primeGrammarChannel_impossible_at_right_zero hzero hre (h ρ hre h1)
  · intro h ρ hre h1
    exact analyticAt_primeGrammarChannelContinuation_of_ne_zero hre h1 (h ρ hre h1)

/-! ### Ce qui NE reçoit pas de `↔`

`ChebyshevExponentFamily` : aucune des deux implications n'est compilée sans prémisse.
`budgetFamily_of_chebyshevFamily` (Round26DZ) consomme le pont ouvert
`ChebyshevExponentGivesLogDerivBound θ` ; et rien dans le dépôt ne dérive la famille
depuis RH. Sa classification reste donc `UNKNOWN`, et il est INTERDIT de l'annoncer
RH-équivalente.

Le lemme suivant enregistre exactement ce qui est disponible : la famille ne devient
suffisante qu'AVEC le pont. -/
theorem riemannHypothesis_of_chebyshevFamily_unconditionalStrip
    (hbridge : ∀ θ : ℝ, 1 / 2 < θ → ChebyshevExponentGivesLogDerivBound θ)
    (hsrc : ChebyshevExponentFamily) : RiemannHypothesis :=
  riemannHypothesis_of_chebyshevFamily hbridge hsrc nontrivialZeroInStrip_holds

/-- Et la fermeture du Tour 10DD, débarrassée de sa prémisse de bande. -/
theorem riemannHypothesis_of_budget_unconditionalStrip
    (B : PrimeChannelRegularityBudget) : RiemannHypothesis :=
  riemannHypothesis_of_budget B nontrivialZeroInStrip_holds

end RhGap

end

section Certification

#check @RhGap.logDerivResidueBelowOne_of_ne_zero
#check @RhGap.logDerivResidueBelowOne_iff_zeta_ne_zero
#check @RhGap.re_pos_of_nontrivial_zeta_zero
#check @RhGap.nontrivialZeroInStrip_holds
#check @RhGap.primeChannelRegularityBudget_iff_noRightZetaZero
#check @RhGap.noRightZetaZero_iff_riemannHypothesis
#check @RhGap.primeChannelRegularityBudget_iff_riemannHypothesis
#check @RhGap.trueZeroRightHalfPlane_iff_noRightZetaZero
#check @RhGap.trueZeroRightHalfPlane_iff_riemannHypothesis
#check @RhGap.trueZeroPrimeChannelEnergyBounded_iff_riemannHypothesis
#check @RhGap.trueZeroTowerTransportBounded_iff_riemannHypothesis
#check @RhGap.trueZeroLoopPowerBounded_canonicalBlock_iff_riemannHypothesis
#check @RhGap.primeGrammarChannelAnalyticRightOfHalf_iff_riemannHypothesis
#check @RhGap.riemannHypothesis_of_budget_unconditionalStrip

#print axioms RhGap.logDerivResidueBelowOne_iff_zeta_ne_zero
#print axioms RhGap.nontrivialZeroInStrip_holds
#print axioms RhGap.primeChannelRegularityBudget_iff_noRightZetaZero
#print axioms RhGap.noRightZetaZero_iff_riemannHypothesis
#print axioms RhGap.primeChannelRegularityBudget_iff_riemannHypothesis
#print axioms RhGap.trueZeroRightHalfPlane_iff_riemannHypothesis
#print axioms RhGap.trueZeroPrimeChannelEnergyBounded_iff_riemannHypothesis
#print axioms RhGap.trueZeroTowerTransportBounded_iff_riemannHypothesis
#print axioms RhGap.trueZeroLoopPowerBounded_canonicalBlock_iff_riemannHypothesis
#print axioms RhGap.primeGrammarChannelAnalyticRightOfHalf_iff_riemannHypothesis
#print axioms RhGap.riemannHypothesis_of_budget_unconditionalStrip

end Certification
