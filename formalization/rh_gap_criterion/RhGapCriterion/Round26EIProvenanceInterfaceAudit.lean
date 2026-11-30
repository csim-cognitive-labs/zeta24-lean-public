/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26EHUniformCarrierBoundTest
import RhGapCriterion.Round26EGChebyshevMellinBridge

/-!
# Tour 10DP / Round 26-EI — LABORATOIRE de provenance de l'interface structurée

Ce module n'est PAS une architecture. Il ne crée aucune nouvelle fermeture, ne remplace ni
`TrueZeroRightHalfPlane` (le `CLOSURE_CORE`, fermé au Tour 10DG) ni
`TrueZeroLoopPowerBounded` (l'objet TDD structuré). Il mesure, sur l'interface structurée
déjà compilée

```text
STRUCTURED_PROVENANCE_INTERFACE = ‖Q_N(ρ) / Q_M(ρ)‖ ≤ 1     sur le bloc certifié [2,4)
```

ce que les objets DÉJÀ prouvés du dépôt donnent réellement, et où exactement s'arrête
l'information issue de la zérohood.

## Ce qui est mesuré ici

```text
§1  l'interface, sous forme close et concrète (p 2 = 5, p 4 = 11)
§2  les deux lemmes de transfert : une borne sur Re ρ ↦ une borne sur l'interface
§3  LA BANDE — la seule information radiale INCONDITIONNELLE issue de la zérohood
§4  TEST P1 (zerohood necessity) : la bande ÉCHOUE pour un point arbitraire du plan
§5  TEST P2 (radial collapse)    : la bande N'EST PAS l'interface — écart exhibé
§6  TEST P3 (reflection)         : la bande est exactement symétrique, elle ne choisit
                                   aucun côté ; le ratio se transporte en son inverse
§7  la famille graduée de Chebyshev : chaque exposant θ borne l'interface par r^(θ−1/2)
§8  MESURE DE L'ÉCART : aucun θ > 1/2 ne produit l'interface ; l'interface EST le bord
    θ = 1/2, et le bord entier redonne l'interface
```

## Résultat scientifique du tour

La bande `§3` est le DERNIER énoncé radial du dépôt qui consomme réellement
`IsNontrivialZetaZero` : elle échoue pour un `z : ℂ` arbitraire (§4), donc elle passe le
test P1, et elle n'est pas une reformulation du `CLOSURE_CORE` (§5), donc elle passe le
test P2. Elle est cependant exactement symétrique par réflexion (§6) : elle contraint
`|Re ρ − 1/2| < 1/2` et rien de plus.

La famille de Chebyshev est la seule structure du dépôt qui rétrécit cette bande de manière
graduée, et §8 mesure que le rétrécissement n'atteint jamais l'interface : pour tout
`θ > 1/2` le majorant `r^(θ−1/2)` est STRICTEMENT `> 1`. L'interface est le bord `θ = 1/2`
de cette famille, et ce bord est faux ponctuellement (Littlewood, cf. Round26DZ) : seule la
famille ENTIÈRE le restitue (§8), ce qui est déjà `RiemannHypothesis`.

```text
CLOSURE_CORE                    = TrueZeroRightHalfPlane      (fermé, non rouvert ici)
STRUCTURED_TDD_OBJECT           = TrueZeroLoopPowerBounded    (inchangé)
STRUCTURED_PROVENANCE_INTERFACE = ‖Q_4/Q_2‖ ≤ 1               (inchangée)
UNIFORM_CARRIER_BOUND           = EQUIVALENT_REFORMULATION    (Round26EH)
BEST_UNCONDITIONAL_PROVENANCE   = INTERFACE_BAND (§3)
RIEMANN_HYPOTHESIS_PROVED       = false
```
-/

open Complex

noncomputable section

namespace RhGap

/-! ## §1 — L'interface, sous forme close

Aucun objet nouveau : c'est le module du ratio de tour tordu de `Round26DN`, nommé pour
pouvoir être mesuré. -/

/-- Le module du ratio de bloc — l'observable de l'interface structurée. -/
def interfaceRatio (M N : ℕ) (ρ : ℂ) : ℝ :=
  ‖twistedTowerCharacter N ρ / twistedTowerCharacter M ρ‖

/-- **Forme close.** L'observable ne lit `ρ` que par `Re ρ`, via l'exposant `1/2 − Re ρ`. -/
theorem interfaceRatio_eq (M N : ℕ) (ρ : ℂ) :
    interfaceRatio M N ρ = ((p N : ℝ) / (p M : ℝ)) ^ (1 / 2 - ρ.re) := by
  rw [interfaceRatio, norm_twistedTower_ratio]
  congr 1
  ring

/-- **Forme close CONCRÈTE sur le bloc certifié `[2,4)`** : `p 2 = 5`, `p 4 = 11`. -/
theorem interfaceRatio_canonicalBlock (ρ : ℂ) :
    interfaceRatio loopBlockM loopBlockN ρ = ((11 : ℝ) / 5) ^ (1 / 2 - ρ.re) := by
  rw [interfaceRatio_eq, loopBlockM, loopBlockN, p_two, p_four]
  norm_num

theorem interfaceRatio_pos {M N : ℕ} (ρ : ℂ) : 0 < interfaceRatio M N ρ := by
  rw [interfaceRatio_eq]
  exact Real.rpow_pos_of_pos (div_pos (p_pos_real N) (p_pos_real M)) _

/-- L'interface structurée elle-même, nommée. -/
def InterfaceBoundAt (M N : ℕ) (ρ : ℂ) : Prop := interfaceRatio M N ρ ≤ 1

/-- **Rappel compilé (Round26EB) : l'interface EST le `CLOSURE_CORE` ponctuel.** Elle n'est
pas rouverte ici ; elle est citée pour que l'écart mesuré au §8 soit lisible. -/
theorem interfaceBoundAt_iff_half_le_re {M N : ℕ} (hMN : M < N) (ρ : ℂ) :
    InterfaceBoundAt M N ρ ↔ 1 / 2 ≤ ρ.re :=
  Iff.trans (loopPowerBoundedAt_iff_norm_le_one (M := M) (N := N) (ρ := ρ)).symm
    (loopPowerBoundedAt_iff_half_le_re hMN)

/-! ## §2 — Les deux lemmes de transfert

Toute information radiale sur `ρ` se transporte en une borne sur l'observable, et
réciproquement. C'est le seul canal par lequel une provenance peut atteindre l'interface :
l'observable est un lecteur MONOTONE du rayon, et rien d'autre. -/

/-- Une borne INFÉRIEURE sur `Re ρ` majore l'observable. -/
theorem interfaceRatio_le_of_le_re {M N : ℕ} (hMN : M < N) {ρ : ℂ} {a : ℝ}
    (h : a ≤ ρ.re) : interfaceRatio M N ρ ≤ ((p N : ℝ) / (p M : ℝ)) ^ (1 / 2 - a) := by
  rw [interfaceRatio_eq]
  exact Real.rpow_le_rpow_of_exponent_le (one_lt_p_div_p hMN).le (by linarith)

/-- Une borne SUPÉRIEURE stricte sur `Re ρ` minore strictement l'observable. -/
theorem lt_interfaceRatio_of_re_lt {M N : ℕ} (hMN : M < N) {ρ : ℂ} {b : ℝ}
    (h : ρ.re < b) : ((p N : ℝ) / (p M : ℝ)) ^ (1 / 2 - b) < interfaceRatio M N ρ := by
  rw [interfaceRatio_eq]
  exact Real.rpow_lt_rpow_of_exponent_lt (one_lt_p_div_p hMN) (by linarith)

/-- Une borne INFÉRIEURE stricte sur `Re ρ` majore strictement l'observable. -/
theorem interfaceRatio_lt_of_lt_re {M N : ℕ} (hMN : M < N) {ρ : ℂ} {a : ℝ}
    (h : a < ρ.re) : interfaceRatio M N ρ < ((p N : ℝ) / (p M : ℝ)) ^ (1 / 2 - a) := by
  rw [interfaceRatio_eq]
  exact Real.rpow_lt_rpow_of_exponent_lt (one_lt_p_div_p hMN) (by linarith)

/-! ## §3 — LA BANDE : la seule information radiale inconditionnelle issue de la zérohood

`isNontrivialZetaZero_re_mem_Ioo` (bande critique ouverte) est, dans tout le dépôt, le
DERNIER énoncé radial dont la preuve consomme réellement `riemannZeta ρ = 0` : il est obtenu
du produit eulérien à droite et de l'équation fonctionnelle à gauche. On le transporte ici
sur l'observable de l'interface. -/

/-- **La bande de l'interface.** Encadrement strict à deux côtés de l'observable. -/
def InterfaceBand (M N : ℕ) (z : ℂ) : Prop :=
  ((p N : ℝ) / (p M : ℝ)) ^ (-(1 / 2) : ℝ) < interfaceRatio M N z ∧
    interfaceRatio M N z < ((p N : ℝ) / (p M : ℝ)) ^ ((1 : ℝ) / 2)

/-- **Contenu exact de la bande** : elle EST la bande critique ouverte, lue par la tour. -/
theorem interfaceBand_iff {M N : ℕ} (hMN : M < N) (z : ℂ) :
    InterfaceBand M N z ↔ 0 < z.re ∧ z.re < 1 := by
  have hr := one_lt_p_div_p hMN
  simp only [InterfaceBand, interfaceRatio_eq, Real.rpow_lt_rpow_left_iff hr]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- **Le transport de provenance INCONDITIONNEL.** Tout vrai zéro non trivial satisfait la
bande de l'interface. Aucune hypothèse, aucun budget, aucun exposant : la seule entrée est
`IsNontrivialZetaZero`. -/
theorem interfaceBand_of_trueZero {M N : ℕ} (hMN : M < N) {ρ : ℂ}
    (hρ : IsNontrivialZetaZero ρ) : InterfaceBand M N ρ := by
  have h := isNontrivialZetaZero_re_mem_Ioo hρ
  exact (interfaceBand_iff hMN ρ).mpr ⟨h.1, h.2⟩

/-- Forme concrète sur le bloc certifié `[2,4)` : pour tout vrai zéro,
`(11/5)^(-1/2) < ‖Q₄(ρ)/Q₂(ρ)‖ < (11/5)^(1/2)`. -/
theorem interfaceBand_canonicalBlock_of_trueZero {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    ((11 : ℝ) / 5) ^ (-(1 / 2) : ℝ) < interfaceRatio loopBlockM loopBlockN ρ ∧
      interfaceRatio loopBlockM loopBlockN ρ < ((11 : ℝ) / 5) ^ ((1 : ℝ) / 2) := by
  have hIoo := isNontrivialZetaZero_re_mem_Ioo hρ
  have hr : (1 : ℝ) < 11 / 5 := by norm_num
  rw [interfaceRatio_canonicalBlock]
  exact ⟨Real.rpow_lt_rpow_of_exponent_lt hr (by linarith [hIoo.2]),
    Real.rpow_lt_rpow_of_exponent_lt hr (by linarith [hIoo.1])⟩

/-! ## §4 — TEST P1 : NÉCESSITÉ DE LA ZÉROHOOD

L'énoncé de la bande se généralise-t-il à un `z : ℂ` arbitraire ? Non : c'est exactement ce
qui distingue la bande de `UniformCarrierBound` (Round26EH §4), dont le même énoncé valait
pour tout point du plan. -/

/-- **P1 PASSÉ.** Il existe un point du plan qui viole la bande : la bande n'est donc PAS
`REJECTED_PROVENANCE_FREE`, elle consomme réellement la zérohood. -/
theorem exists_not_interfaceBand {M N : ℕ} (hMN : M < N) :
    ∃ z : ℂ, ¬ InterfaceBand M N z := by
  refine ⟨(0 : ℂ), ?_⟩
  rw [interfaceBand_iff hMN]
  simp

/-- Contre-témoin de l'autre bord, pour que la bande soit vue comme réellement à deux
côtés : `z = 1` viole la bande par la droite. -/
theorem not_interfaceBand_one {M N : ℕ} (hMN : M < N) : ¬ InterfaceBand M N (1 : ℂ) := by
  rw [interfaceBand_iff hMN]
  simp

/-! ## §5 — TEST P2 : PAS D'EFFONDREMENT RADIAL

La bande se réduit-elle à `1/2 ≤ Re ρ` ? Non. C'est ce qui la sépare de toute reformulation
du `CLOSURE_CORE`, et donc ce qui la rend admissible comme candidat de provenance. -/

/-- **P2 PASSÉ.** Un point satisfait la bande sans satisfaire l'interface : la bande est
STRICTEMENT plus faible que le `CLOSURE_CORE` ponctuel, elle n'en est pas un détecteur. -/
theorem interfaceBand_not_interfaceBoundAt {M N : ℕ} (hMN : M < N) :
    ∃ z : ℂ, InterfaceBand M N z ∧ ¬ InterfaceBoundAt M N z := by
  refine ⟨((1 / 4 : ℝ) : ℂ), ?_, ?_⟩
  · rw [interfaceBand_iff hMN]
    norm_num
  · rw [interfaceBoundAt_iff_half_le_re hMN]
    norm_num

/-- Réciproquement l'interface n'implique pas la bande (elle admet `Re ρ ≥ 1`) : les deux
énoncés sont indépendants, aucun n'est une réécriture de l'autre. -/
theorem interfaceBoundAt_not_interfaceBand {M N : ℕ} (hMN : M < N) :
    ∃ z : ℂ, InterfaceBoundAt M N z ∧ ¬ InterfaceBand M N z := by
  refine ⟨(1 : ℂ), ?_, not_interfaceBand_one hMN⟩
  rw [interfaceBoundAt_iff_half_le_re hMN]
  norm_num

/-! ## §6 — TEST P3 : SYMÉTRIE DE RÉFLEXION

Ce que la bande contrôle et ce qu'elle ne contrôle pas, exactement. -/

/-- **L'observable se transporte en son INVERSE sous la réflexion fonctionnelle.** -/
theorem interfaceRatio_reflect (M N : ℕ) (ρ : ℂ) :
    interfaceRatio M N (1 - (starRingEnd ℂ) ρ) = (interfaceRatio M N ρ)⁻¹ := by
  rw [interfaceRatio_eq, interfaceRatio_eq, ← Real.rpow_neg
    (le_of_lt (div_pos (p_pos_real N) (p_pos_real M)))]
  congr 1
  simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
  ring

/-- **P3 : la bande est EXACTEMENT symétrique.** Elle est satisfaite par `ρ` si et seulement
si elle l'est par son réfléchi, donc elle est compatible avec les deux rayons `β` et `1 − β`
simultanément : elle ne peut à elle seule déterminer le côté.

Ce qu'elle contrôle : `|Re ρ − 1/2| < 1/2`, c'est-à-dire l'appartenance à la bande ouverte.
Ce qu'elle ne contrôle pas : le SIGNE de `Re ρ − 1/2`, seul contenu de l'interface. -/
theorem interfaceBand_reflect_iff {M N : ℕ} (hMN : M < N) (z : ℂ) :
    InterfaceBand M N z ↔ InterfaceBand M N (1 - (starRingEnd ℂ) z) := by
  rw [interfaceBand_iff hMN, interfaceBand_iff hMN]
  simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- **La mesure exacte de ce qui manque.** La bande donne `|Re ρ − 1/2| < 1/2` ; l'interface
demande le signe. Le manque est donc exactement une DEMI-bande, jamais une constante. -/
theorem interfaceBand_iff_abs_defect_lt {M N : ℕ} (hMN : M < N) (z : ℂ) :
    InterfaceBand M N z ↔ |z.re - 1 / 2| < 1 / 2 := by
  rw [interfaceBand_iff hMN, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-! ## §7 — LA FAMILLE GRADUÉE : le seul rétrécissement disponible de la bande

`Round26EG.hbridge_proved` établit INCONDITIONNELLEMENT que tout exposant de Chebyshev
`θ > 1/2` produit une borne locale de `−ζ'/ζ` à droite de `θ`, donc l'exclusion des zéros à
droite de `θ`. Par réflexion, cela remonte le bord GAUCHE de la bande de `0` à `1 − θ`. On
transporte ici ce gain sur l'observable de l'interface. -/

/-- **Le gain radial d'un exposant de Chebyshev, côté gauche.** Un seul exposant `θ > 1/2`
suffit : la réflexion fonctionnelle convertit l'exclusion à droite en minoration à gauche. -/
theorem re_ge_of_chebyshevExponent {θ : ℝ} (hθ : 1 / 2 < θ) (hE : ChebyshevErrorExponent θ)
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) : 1 - θ ≤ ρ.re := by
  have hbound : LogDerivBoundedRightOf θ := hbridge_proved θ hθ hE
  have hR : IsNontrivialZetaZero (1 - (starRingEnd ℂ) ρ) :=
    (reflectConjZero ⟨ρ, hρ⟩).property
  have hle : (1 - (starRingEnd ℂ) ρ).re ≤ θ :=
    logDerivBoundedRightOf_forces_re_le hbound hR.1 hR.2.2
  simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at hle
  linarith

/-- **LA BORNE GRADUÉE DE L'INTERFACE.** Chaque exposant de Chebyshev `θ > 1/2` borne
l'observable de l'interface par `r^(θ − 1/2)`, où `r = p N / p M`.

C'est le meilleur transport de provenance conditionnel disponible dans le dépôt, et il est
INDEXÉ : le majorant décroît strictement vers `1` quand `θ ↓ 1/2`. -/
theorem interfaceRatio_le_of_chebyshevExponent {θ : ℝ} (hθ : 1 / 2 < θ)
    (hE : ChebyshevErrorExponent θ) {M N : ℕ} (hMN : M < N) {ρ : ℂ}
    (hρ : IsNontrivialZetaZero ρ) :
    interfaceRatio M N ρ ≤ ((p N : ℝ) / (p M : ℝ)) ^ (θ - 1 / 2) := by
  have h := interfaceRatio_le_of_le_re hMN (re_ge_of_chebyshevExponent hθ hE hρ)
  rwa [show (1 : ℝ) / 2 - (1 - θ) = θ - 1 / 2 by ring] at h

/-- Forme concrète sur le bloc certifié `[2,4)`. -/
theorem interfaceRatio_canonicalBlock_le_of_chebyshevExponent {θ : ℝ} (hθ : 1 / 2 < θ)
    (hE : ChebyshevErrorExponent θ) {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    interfaceRatio loopBlockM loopBlockN ρ ≤ ((11 : ℝ) / 5) ^ (θ - 1 / 2) := by
  have hre := re_ge_of_chebyshevExponent hθ hE hρ
  rw [interfaceRatio_canonicalBlock]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Un exposant unique est formellement PLUS FAIBLE que la famille de `Round26DZ`. -/
theorem chebyshevErrorExponent_of_family {θ : ℝ} (hθ : 1 / 2 < θ)
    (h : ChebyshevExponentFamily) : ChebyshevErrorExponent θ := h θ hθ

/-! ## §8 — MESURE DE L'ÉCART : aucun exposant unique ne produit l'interface

C'est le résultat quantitatif du tour. On ne conclut pas verbalement « la route Chebyshev
échoue » : on CALCULE le majorant obtenu et on le compare à `1`. -/

/-- **Le majorant gradué est STRICTEMENT supérieur à `1` pour tout `θ > 1/2`.** Aucun
exposant unique de Chebyshev ne peut donc fournir l'interface structurée : la borne qu'il
produit laisse toujours une marge multiplicative `r^(θ−1/2) > 1`. -/
theorem one_lt_chebyshevInterfaceBound {θ : ℝ} (hθ : 1 / 2 < θ) {M N : ℕ} (hMN : M < N) :
    1 < ((p N : ℝ) / (p M : ℝ)) ^ (θ - 1 / 2) := by
  have h := Real.rpow_lt_rpow_of_exponent_lt (one_lt_p_div_p hMN)
    (show (0 : ℝ) < θ - 1 / 2 by linarith)
  rwa [Real.rpow_zero] at h

/-- **Le majorant vaut `1` EXACTEMENT au bord `θ = 1/2`.** L'interface structurée est donc
précisément l'endpoint de la famille graduée, jamais l'un de ses membres. -/
theorem chebyshevInterfaceBound_eq_one_iff {M N : ℕ} (hMN : M < N) (θ : ℝ) :
    ((p N : ℝ) / (p M : ℝ)) ^ (θ - 1 / 2) = 1 ↔ θ = 1 / 2 := by
  have hr := one_lt_p_div_p hMN
  constructor
  · intro h
    have h1 : ((p N : ℝ) / (p M : ℝ)) ^ (θ - 1 / 2)
        ≤ ((p N : ℝ) / (p M : ℝ)) ^ (0 : ℝ) := by
      rw [Real.rpow_zero]; exact le_of_eq h
    have h2 : ((p N : ℝ) / (p M : ℝ)) ^ (0 : ℝ)
        ≤ ((p N : ℝ) / (p M : ℝ)) ^ (θ - 1 / 2) := by
      rw [Real.rpow_zero]; exact le_of_eq h.symm
    have hle1 := (Real.rpow_le_rpow_left_iff hr).mp h1
    have hle2 := (Real.rpow_le_rpow_left_iff hr).mp h2
    linarith
  · intro h
    rw [h, show (1 : ℝ) / 2 - 1 / 2 = 0 by ring, Real.rpow_zero]

/-- **Le bord ENTIER restitue l'interface.** L'intersection de toutes les bornes graduées
est exactement l'interface structurée : la famille complète de Chebyshev la produit.

Ce théorème est CONDITIONNEL et, `Round26DZ` l'ayant déjà compilé pour `RiemannHypothesis`,
il ne prouve rien de neuf sur RH : il certifie seulement que la mesure de l'écart du §8 est
serrée — il ne manque à la famille graduée rien d'autre que son propre bord. -/
theorem interfaceBoundAt_of_chebyshevFamily (h : ChebyshevExponentFamily) {M N : ℕ}
    (hMN : M < N) {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) : InterfaceBoundAt M N ρ := by
  rw [interfaceBoundAt_iff_half_le_re hMN]
  by_contra hc
  push_neg at hc
  have hθ : (1 : ℝ) / 2 < 1 - (ρ.re + 1 / 2) / 2 := by linarith
  have := re_ge_of_chebyshevExponent hθ (h _ hθ) hρ
  linarith

/-! ### Conclusion du laboratoire

```text
ZEROHOOD_LAST_REAL_USE       = isNontrivialZetaZero_re_mem_Ioo   (bande critique ouverte)
BEST_UNCONDITIONAL_TRANSPORT = interfaceBand_of_trueZero          (§3)
P1_ZEROHOOD_NECESSITY        = PASSED  (exists_not_interfaceBand)
P2_RADIAL_COLLAPSE           = PASSED  (interfaceBand_not_interfaceBoundAt)
P3_REFLECTION_SYMMETRY       = SYMMETRIC ; contrôle |Re ρ − 1/2| < 1/2, pas le signe
GRADED_TRANSPORT             = interfaceRatio_le_of_chebyshevExponent (§7)
GAP                          = one_lt_chebyshevInterfaceBound : borne > 1 pour tout θ > 1/2
EXACT_MISSING_ARROW          = le bord θ = 1/2 de la famille, faux ponctuellement
                               (Littlewood, Round26DZ) et équivalent à RH en famille
RIEMANN_HYPOTHESIS_PROVED    = false
```
-/

end RhGap

end

section Certification

#check @RhGap.interfaceRatio_eq
#check @RhGap.interfaceRatio_canonicalBlock
#check @RhGap.interfaceBoundAt_iff_half_le_re
#check @RhGap.interfaceRatio_le_of_le_re
#check @RhGap.lt_interfaceRatio_of_re_lt
#check @RhGap.interfaceBand_iff
#check @RhGap.interfaceBand_of_trueZero
#check @RhGap.interfaceBand_canonicalBlock_of_trueZero
#check @RhGap.exists_not_interfaceBand
#check @RhGap.interfaceBand_not_interfaceBoundAt
#check @RhGap.interfaceBoundAt_not_interfaceBand
#check @RhGap.interfaceRatio_reflect
#check @RhGap.interfaceBand_reflect_iff
#check @RhGap.interfaceBand_iff_abs_defect_lt
#check @RhGap.re_ge_of_chebyshevExponent
#check @RhGap.interfaceRatio_le_of_chebyshevExponent
#check @RhGap.interfaceRatio_canonicalBlock_le_of_chebyshevExponent
#check @RhGap.one_lt_chebyshevInterfaceBound
#check @RhGap.chebyshevInterfaceBound_eq_one_iff
#check @RhGap.interfaceBoundAt_of_chebyshevFamily

#print axioms RhGap.interfaceRatio_eq
#print axioms RhGap.interfaceBand_iff
#print axioms RhGap.interfaceBand_of_trueZero
#print axioms RhGap.interfaceBand_canonicalBlock_of_trueZero
#print axioms RhGap.exists_not_interfaceBand
#print axioms RhGap.interfaceBand_not_interfaceBoundAt
#print axioms RhGap.interfaceBand_reflect_iff
#print axioms RhGap.interfaceBand_iff_abs_defect_lt
#print axioms RhGap.re_ge_of_chebyshevExponent
#print axioms RhGap.interfaceRatio_le_of_chebyshevExponent
#print axioms RhGap.one_lt_chebyshevInterfaceBound
#print axioms RhGap.chebyshevInterfaceBound_eq_one_iff
#print axioms RhGap.interfaceBoundAt_of_chebyshevFamily

end Certification
