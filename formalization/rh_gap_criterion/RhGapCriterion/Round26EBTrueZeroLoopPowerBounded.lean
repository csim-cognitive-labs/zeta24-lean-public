/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs
-/
import RhGapCriterion.Round26EATrueZeroGrammarHolonomyTarget
import RhGapCriterion.Round26DUConditionalClosureArchitecture
import RhGapCriterion.Round26DYRegularityBudgetSkeleton

/-!
# Round 26 EB — `TRUE_ZERO_LOOP_POWER_BOUNDED`, l'objet de clôture MINIMAL

Ce module sépare la **cible de clôture** (ce qu'il suffit de supposer sur les vrais zéros
pour que RH tombe) du **mécanisme de provenance** (par où cette propriété pourrait venir).
Round 26 EA confondait les deux : il encodait dans la cible une phase, une
factorisation et une holonomie, alors que la clôture n'en consomme rien
(`trueZeroPrimePowerIntervalRealization_asset_independent`). EA est conservé comme module
historique/expérience TDD, désormais réellement inclus dans le graphe de build.

L'objet ci-dessous n'encode ni phase, ni transport zéro complet, ni factorisation, ni
holonomie, ni Chebyshev, ni Perron, ni Mellin, ni budget. Il ne contient qu'une **borne
unilatérale sur les puissances d'un seul module**, sur un bloc premier FIXE et indépendant
de `ρ`.

**Résultat TDD de ce module (§8).** Le candidat a été réduit jusqu'à son noyau, et ce
noyau ne mentionne plus rien de la tour :

```text
LoopPowerBoundedAt M N ρ  ↔  ‖ratio‖ ≤ 1  ↔  1/2 ≤ ρ.re            (M < N)
TrueZeroLoopPowerBounded  ↔  TrueZeroRightHalfPlane
```

Le bloc premier, sa boucle et le cocycle de tour n'interviennent donc PAS dans la
clôture : `trueZeroRightHalfPlane_forces_rh` ne prend aucun bloc en argument. Ils
appartiennent entièrement au côté PROVENANCE. La forme sous laquelle la cible doit être
écrite est `TrueZeroRightHalfPlane`, et l'effort porte sur la flèche de provenance.

**Rôle de ce module : AVAL uniquement.** Conformément à la règle « composition-first » de
`CLAUDE.md` et à `docs/RH_TOWER_GRAMMAR_COMPLETE_CHAIN.md`, ce module ne construit aucun
nouvel objet de transport. Il certifie que le côté clôture est SATURÉ : aucune réécriture
supplémentaire de la cible ne peut aider. La provenance doit venir de la composition des
soudures déjà compilées (`CX -> DH -> DN`, puis `DF -> DR`).

Aucune cible n'est verrouillée : ce module est un CANDIDAT TDD, révisable dès qu'un objet
plus faible ou plus simplement prouvable est trouvé.

```text
TDD_TARGET_STATUS         = REEVALUATION_IN_PROGRESS
CURRENT_MINIMAL_CANDIDATE = TRUE_ZERO_LOOP_POWER_BOUNDED
RIEMANN_HYPOTHESIS_PROVED = false
```

Tout est réutilisé depuis le corpus compilé : `loopHolonomy_bounded_norm_le_one` et
`reflection_oneSided_norm_forces_critical` (Round26DU), `norm_twistedTower_ratio` et
`norm_twistedTower_ratio_eq_one_iff` (Round26DN), `reflectConjZero`
(Round26B4ConstellationReflectionInvolution), `prod_one_sub_two_cross` (Round26DF).
-/

open Complex Filter

noncomputable section

namespace RhGap

/-! ## §1 — Le bloc premier fixe, avec sa boucle grammaticale certifiée

Le bloc doit être choisi UNE FOIS, indépendamment de tout zéro. On l'exhibe explicitement
et on certifie que son chemin grammatical est FERMÉ (même état mod 6 aux deux bords), donc
que son holonomie d'intervalle vaut exactement `1` — une vraie boucle, pas une transition
ouverte. -/

/-- Bord gauche du bloc de boucle canonique : l'indice du premier `5`. -/
def loopBlockM : ℕ := 2

/-- Bord droit du bloc de boucle canonique : l'indice du premier `11`. -/
def loopBlockN : ℕ := 4

theorem loopBlockM_le : 2 ≤ loopBlockM := le_refl 2

theorem loopBlock_lt : loopBlockM < loopBlockN := by norm_num [loopBlockM, loopBlockN]

/-- **Le chemin grammatical du bloc est FERMÉ.** Les deux bords portent le même état mod 6
(`5 ↦ 5`), donc le bloc est une boucle du graphe de grammaire, pas une transition ouverte. -/
theorem loopBlock_same_state : p loopBlockM % 6 = p loopBlockN % 6 := by
  rw [loopBlockM, loopBlockN, p_two, p_four]

theorem sigma_loopBlockM : sigma loopBlockM = -1 := by
  unfold sigma phi
  rw [loopBlockM, p_two]
  norm_num [grammarPotentialV2]

theorem sigma_loopBlockN : sigma loopBlockN = -1 := by
  unfold sigma phi
  rw [loopBlockN, p_four]
  norm_num [grammarPotentialV2]

/-- **L'holonomie d'intervalle de la boucle vaut exactement `1`.**

C'est `Round26DF.prod_one_sub_two_cross` évalué sur le bloc fixe : le produit de TOUTES les
transitions grammaticales intermédiaires télescope en `σ M · σ N = 1`. La boucle est donc
non triviale en tant que chemin (elle traverse deux transitions) et triviale en holonomie —
exactement ce qu'est une boucle fermée. -/
theorem loopBlock_interval_holonomy :
    (∏ n ∈ Finset.Ico loopBlockM loopBlockN, (1 - 2 * cross n)) = 1 := by
  rw [prod_one_sub_two_cross loopBlockM_le (le_of_lt loopBlock_lt), sigma_loopBlockM,
    sigma_loopBlockN]
  norm_num

/-- Le bloc est spectralement non trivial : le rapport de bases est `> 1`, donc le module du
rapport de tour lit réellement le défaut `d`. -/
theorem loopBlock_spectral_nontrivial :
    1 < (p loopBlockN : ℝ) / (p loopBlockM : ℝ) := one_lt_p_div_p loopBlock_lt

/-! ## §2 — L'objet minimal

Aucun objet zéro n'est construit. On ne demande qu'une majoration des puissances d'un
module, sur un bloc fixe. Pas de borne inférieure : la réflexion fournit l'autre moitié. -/

/-- **La propriété ponctuelle : les puissances du module de boucle sont majorées.**

Une seule direction. Aucune valeur n'est imposée, aucun objet n'est exhibé : la condition
interdit seulement la dilatation cumulative le long de la boucle. -/
def LoopPowerBoundedAt (M N : ℕ) (ρ : ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
    ‖twistedTowerCharacter N ρ / twistedTowerCharacter M ρ‖ ^ k ≤ C

/-- **`TRUE_ZERO_LOOP_POWER_BOUNDED` — l'objet de clôture minimal.** -/
def TrueZeroLoopPowerBounded (M N : ℕ) : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → ¬ IsTrivialZetaZero ρ → ρ ≠ 1 → LoopPowerBoundedAt M N ρ

/-- Réduction supplémentaire : la majoration n'est demandée qu'à des exposants COFINAUX, et
la constante n'a même pas besoin d'être positive. -/
def LoopPowerBoundedCofinalAt (M N : ℕ) (ρ : ℂ) : Prop :=
  ∃ C : ℝ, ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
    ‖twistedTowerCharacter N ρ / twistedTowerCharacter M ρ‖ ^ k ≤ C

/-- La forme cofinale de l'objet minimal — strictement moins demandée que la précédente. -/
def TrueZeroLoopPowerBoundedCofinal (M N : ℕ) : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → ¬ IsTrivialZetaZero ρ → ρ ≠ 1 →
    LoopPowerBoundedCofinalAt M N ρ

theorem loopPowerBoundedCofinalAt_of_loopPowerBoundedAt {M N : ℕ} {ρ : ℂ}
    (h : LoopPowerBoundedAt M N ρ) : LoopPowerBoundedCofinalAt M N ρ := by
  obtain ⟨C, _, hk⟩ := h
  exact ⟨C, fun K => ⟨K, le_refl K, hk K⟩⟩

theorem trueZeroLoopPowerBoundedCofinal_of_trueZeroLoopPowerBounded {M N : ℕ}
    (h : TrueZeroLoopPowerBounded M N) : TrueZeroLoopPowerBoundedCofinal M N :=
  fun ρ hz ht h1 => loopPowerBoundedCofinalAt_of_loopPowerBoundedAt (h ρ hz ht h1)

/-! ## §3 — La contraction, depuis une majoration COFINALE

Généralisation exacte de `Round26DU.loopHolonomy_bounded_norm_le_one` : il suffit que la
majoration soit atteinte à des exposants arbitrairement grands. -/

/-- Si `x ^ k ≤ C` à des exposants cofinaux, alors `x ≤ 1`.

Aucune hypothèse de signe n'est nécessaire : c'est strictement plus général que
`Round26DU.loopHolonomy_bounded_norm_le_one`, qui exige `0 ≤ x` et la majoration à TOUS
les exposants. -/
theorem cofinal_pow_bounded_norm_le_one {x C : ℝ}
    (h : ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ x ^ k ≤ C) : x ≤ 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨K, hK⟩ :=
    Filter.eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt hc).eventually_gt_atTop C)
  obtain ⟨k, hKk, hkC⟩ := h K
  exact absurd hkC (not_le.mpr (hK k hKk))

/-! ## §4 — La clôture conditionnelle jusqu'à `RiemannHypothesis`

La borne est UNILATÉRALE. L'équation fonctionnelle, sous la forme de l'involution
`reflectConjZero`, fournit l'autre moitié : c'est l'amplification A1 de Round26DU. -/

/-- **La clôture, forme cofinale — la plus faible.** -/
theorem trueZeroLoopPowerBoundedCofinal_forces_rh {M N : ℕ} (hMN : M < N)
    (h : TrueZeroLoopPowerBoundedCofinal M N) : RiemannHypothesis := by
  intro ρ hzero htriv hne1
  have hZ : IsNontrivialZetaZero ρ := ⟨hzero, htriv, hne1⟩
  have hR : IsNontrivialZetaZero (1 - (starRingEnd ℂ) ρ) :=
    (reflectConjZero ⟨ρ, hZ⟩).property
  obtain ⟨C, hC⟩ := h ρ hzero htriv hne1
  obtain ⟨C', hC'⟩ := h (1 - (starRingEnd ℂ) ρ) hR.1 hR.2.1 hR.2.2
  exact reflection_oneSided_norm_forces_critical hMN ρ
    (cofinal_pow_bounded_norm_le_one hC)
    (cofinal_pow_bounded_norm_le_one hC')

/-- **La clôture, forme de l'objet minimal.** -/
theorem trueZeroLoopPowerBounded_forces_rh {M N : ℕ} (hMN : M < N)
    (h : TrueZeroLoopPowerBounded M N) : RiemannHypothesis :=
  trueZeroLoopPowerBoundedCofinal_forces_rh hMN
    (trueZeroLoopPowerBoundedCofinal_of_trueZeroLoopPowerBounded h)

/-- **La clôture sur le bloc de boucle canonique certifié `[2, 4)`.** -/
theorem trueZeroLoopPowerBounded_canonicalBlock_forces_rh
    (h : TrueZeroLoopPowerBounded loopBlockM loopBlockN) : RiemannHypothesis :=
  trueZeroLoopPowerBounded_forces_rh loopBlock_lt h

/-! ## §5 — Non-vacuité -/

/-- Sur la ligne critique, la propriété est satisfaite : l'objet n'est pas contradictoire. -/
theorem loopPowerBoundedAt_of_critical {M N : ℕ} {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    LoopPowerBoundedAt M N ρ := by
  refine ⟨1, one_pos, fun k => ?_⟩
  rw [norm_twistedTower_ratio, hρ]
  norm_num

/-! ## §6 — Comparaison formelle de force

L'objet minimal est `≤` en force à TOUTE prémisse qui ferme RH : il découle de RH. -/

/-- Sous RH, l'objet minimal est satisfait sur tout bloc non trivial. -/
theorem trueZeroLoopPowerBounded_of_rh {M N : ℕ} (hrh : RiemannHypothesis) :
    TrueZeroLoopPowerBounded M N :=
  fun ρ hzero htriv hne1 =>
    loopPowerBoundedAt_of_critical (hrh ρ hzero htriv hne1)

/-- **L'objet minimal est EXACTEMENT de la force de RH** — il ne peut donc pas être
davantage affaibli sans cesser de fermer. C'est la borne inférieure de la réduction. -/
theorem trueZeroLoopPowerBounded_iff_rh {M N : ℕ} (hMN : M < N) :
    TrueZeroLoopPowerBounded M N ↔ RiemannHypothesis :=
  ⟨trueZeroLoopPowerBounded_forces_rh hMN, trueZeroLoopPowerBounded_of_rh⟩

/-- Plus faible que `TowerTransportBounded` de la tour zéro. -/
theorem trueZeroLoopPowerBounded_of_towerTransportBounded {M N : ℕ}
    (h : ∀ ρ : ℂ, riemannZeta ρ = 0 → ¬ IsTrivialZetaZero ρ → ρ ≠ 1 →
      TowerTransportBounded (fun n => twistedTowerCharacter n ρ)) :
    TrueZeroLoopPowerBounded M N :=
  fun ρ hzero htriv hne1 =>
    loopPowerBoundedAt_of_critical
      (boundedTransport_forces_critical_line (h ρ hzero htriv hne1))

/-- Plus faible que la cible canonique `TrueZeroPrimePowerIntervalRealization`. -/
theorem trueZeroLoopPowerBounded_of_trueZeroPrimePowerIntervalRealization {M N : ℕ}
    (A : PrimeGrammarHolonomyAsset) (h : TrueZeroPrimePowerIntervalRealization A) :
    TrueZeroLoopPowerBounded M N :=
  trueZeroLoopPowerBounded_of_rh (trueZeroPrimePowerIntervalRealization_forces_rh A h)

/-- Plus faible que le budget de régularité du canal premier, forme symétrique. -/
theorem trueZeroLoopPowerBounded_of_symmetric_budget {M N : ℕ}
    (B : SymmetricPrimeChannelRegularityBudget) : TrueZeroLoopPowerBounded M N :=
  trueZeroLoopPowerBounded_of_rh (riemannHypothesis_of_symmetric_budget B)

/-- Plus faible que le budget unilatéral joint au fait de bande. -/
theorem trueZeroLoopPowerBounded_of_budget {M N : ℕ}
    (B : PrimeChannelRegularityBudget) (hstrip : NontrivialZeroInStrip) :
    TrueZeroLoopPowerBounded M N :=
  trueZeroLoopPowerBounded_of_rh (riemannHypothesis_of_budget B hstrip)

/-! ## §7 — La faiblesse est STRICTE au niveau du prédicat ponctuel

Les implications de §6 passent toutes par RH, donc au niveau `∀ vrais zéros` tout ce qui
ferme RH lui est équivalent — c'est inévitable. La réduction réelle se mesure sur le
prédicat PONCTUEL, où elle est strictement plus faible : il existe un point qui satisfait
la borne de boucle sans satisfaire la bornitude de tour. -/

/-- Bornitude de tour ⟹ borne de boucle, ponctuellement. -/
theorem loopPowerBoundedAt_of_towerTransportBounded {M N : ℕ} {ρ : ℂ}
    (h : TowerTransportBounded (fun n => twistedTowerCharacter n ρ)) :
    LoopPowerBoundedAt M N ρ :=
  loopPowerBoundedAt_of_critical (boundedTransport_forces_critical_line h)

/-- **La réciproque est FAUSSE : la borne de boucle est strictement plus faible.**

Contre-modèle explicite `ρ = 1` : le rapport de boucle est de module `< 1`, donc ses
puissances sont majorées par `1`, alors que la tour zéro quitte toute couronne. Ce théorème
compare les PRÉDICATS ponctuels ; il ne porte sur aucun vrai zéro et ne dit rien de RH. -/
theorem loopPowerBoundedAt_not_towerTransportBounded {M N : ℕ} (hMN : M < N) :
    ∃ ρ : ℂ, LoopPowerBoundedAt M N ρ ∧
      ¬ TowerTransportBounded (fun n => twistedTowerCharacter n ρ) := by
  refine ⟨1, ⟨1, one_pos, fun k => ?_⟩, ?_⟩
  · have hle : ‖twistedTowerCharacter N (1 : ℂ) / twistedTowerCharacter M (1 : ℂ)‖ ≤ 1 := by
      rw [norm_twistedTower_ratio]
      exact Real.rpow_le_one_of_one_le_of_nonpos
        (le_of_lt (one_lt_p_div_p hMN)) (by norm_num)
    exact pow_le_one₀ (norm_nonneg _) hle
  · intro hb
    have := boundedTransport_forces_critical_line hb
    norm_num at this

/-! ## §8 — Réduction maximale : ce que le candidat EST réellement

Le TDD ne s'arrête pas à « ça compile ». Il faut savoir ce que l'énoncé contient. On le
calcule ici, au lieu de l'asserter. -/

/-- **Première réduction : les puissances bornées ≡ une seule inégalité.**

Le quantificateur sur `k` et la constante `C` ne portent aucune information : la condition
équivaut à la non-dilatation du ratio de boucle. -/
theorem loopPowerBoundedAt_iff_norm_le_one {M N : ℕ} {ρ : ℂ} :
    LoopPowerBoundedAt M N ρ
      ↔ ‖twistedTowerCharacter N ρ / twistedTowerCharacter M ρ‖ ≤ 1 := by
  constructor
  · rintro ⟨C, _, hk⟩
    exact cofinal_pow_bounded_norm_le_one (fun K => ⟨K, le_refl K, hk K⟩)
  · intro h
    exact ⟨1, one_pos, fun k => pow_le_one₀ (norm_nonneg _) h⟩

/-- **Réduction maximale : le candidat EST le demi-plan droit.**

Sur un bloc non trivial, la non-dilatation du ratio de boucle équivaut exactement à
`1/2 ≤ Re ρ`. Ni la tour, ni la grammaire, ni la boucle n'apparaissent dans le contenu :
le module radial `(p N / p M) ^ (-d)` ne lit que `d`. -/
theorem loopPowerBoundedAt_iff_half_le_re {M N : ℕ} (hMN : M < N) {ρ : ℂ} :
    LoopPowerBoundedAt M N ρ ↔ 1 / 2 ≤ ρ.re := by
  rw [loopPowerBoundedAt_iff_norm_le_one, norm_twistedTower_ratio]
  rw [show (1 : ℝ) = ((p N : ℝ) / (p M : ℝ)) ^ (0 : ℝ) from
    (Real.rpow_zero _).symm]
  rw [Real.rpow_le_rpow_left_iff (one_lt_p_div_p hMN)]
  constructor <;> intro h <;> linarith

/-! ### L'objet de clôture irréductible

Le candidat se réduit donc à un énoncé qui ne mentionne NI tour, NI grammaire, NI boucle,
NI bloc : la moitié classique de RH. La boucle et le bloc premier ne sont donc nécessaires
qu'à la PROVENANCE, jamais à la clôture. -/

/-- **`TRUE_ZERO_RIGHT_HALF_PLANE` — le candidat, entièrement réduit.** -/
def TrueZeroRightHalfPlane : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → ¬ IsTrivialZetaZero ρ → ρ ≠ 1 → 1 / 2 ≤ ρ.re

/-- Le candidat de boucle et sa réduction sont le MÊME énoncé. -/
theorem trueZeroLoopPowerBounded_iff_rightHalfPlane {M N : ℕ} (hMN : M < N) :
    TrueZeroLoopPowerBounded M N ↔ TrueZeroRightHalfPlane := by
  constructor
  · intro h ρ hz ht h1
    exact (loopPowerBoundedAt_iff_half_le_re hMN).mp (h ρ hz ht h1)
  · intro h ρ hz ht h1
    exact (loopPowerBoundedAt_iff_half_le_re hMN).mpr (h ρ hz ht h1)

/-- **La clôture, sous la forme réduite : la réflexion fournit l'autre moitié.**

Aucune tour, aucune grammaire, aucune boucle n'intervient dans cette preuve. -/
theorem trueZeroRightHalfPlane_forces_rh (h : TrueZeroRightHalfPlane) :
    RiemannHypothesis := by
  intro ρ hzero htriv hne1
  have hZ : IsNontrivialZetaZero ρ := ⟨hzero, htriv, hne1⟩
  have hR : IsNontrivialZetaZero (1 - (starRingEnd ℂ) ρ) :=
    (reflectConjZero ⟨ρ, hZ⟩).property
  have h1 : 1 / 2 ≤ ρ.re := h ρ hzero htriv hne1
  have h2 : 1 / 2 ≤ (1 - (starRingEnd ℂ) ρ).re := h _ hR.1 hR.2.1 hR.2.2
  simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at h2
  linarith

/-! ### Conséquence de méthode

La comparaison honnête est donc : le candidat de boucle n'est pas plus faible que
« les vrais zéros sont dans `Re ≥ 1/2` » — il lui est ÉGAL. Toute la structure de tour et
de grammaire qu'il porte est décorative du point de vue de la clôture, et n'a de valeur
que si elle fournit la PROVENANCE de cette inégalité.

C'est le résultat TDD de ce tour : la cible doit être écrite sous sa forme réduite, et
l'effort doit porter entièrement sur la flèche de provenance. -/

/-! ## §9 — Comparaison exacte avec les fermetures DS / DU / DX

Une fois §8 acquis, la comparaison n'est plus qualitative : les deux prédicats ponctuels
ont chacun une forme close, et on lit la différence directement. -/

/-- **La mesure exacte de la réduction.**

Round26DX compile `TowerTransportBounded ρ ↔ ρ.re = 1/2`. §8 compile
`LoopPowerBoundedAt ρ ↔ 1/2 ≤ ρ.re`. Le candidat de boucle est donc EXACTEMENT la moitié
de la condition de couronne : une inégalité au lieu d'une égalité. C'est toute la
réduction, et il n'y en a pas d'autre. -/
theorem loopPowerBounded_is_exactly_half_of_towerBound {M N : ℕ} (hMN : M < N) (ρ : ℂ) :
    (LoopPowerBoundedAt M N ρ ↔ 1 / 2 ≤ ρ.re) ∧
      (TowerTransportBounded (fun n => twistedTowerCharacter n ρ) ↔ ρ.re = 1 / 2) :=
  ⟨loopPowerBoundedAt_iff_half_le_re hMN, towerTransportBounded_iff_critical ρ⟩

/-! ### Comparaison avec `Round26DU.loopHolonomy_bounded_forces_critical`

DU consomme les DEUX bornes (`z` et `z⁻¹`) sur un `ρ` isolé. Ici une seule suffit, la
réflexion fournissant l'autre — au prix d'une quantification sur TOUS les vrais zéros.
C'est le seul échange effectué.

Noter enfin que `trueZeroRightHalfPlane_forces_rh` ne prend AUCUN bloc en argument : sous
sa forme réduite, la clôture n'a besoin ni de `M`, ni de `N`, ni de `M < N`. Le bloc
premier et sa boucle appartiennent donc entièrement au côté PROVENANCE. -/

end RhGap

end

section Certification



#check @RhGap.loopBlock_same_state
#check @RhGap.loopBlock_interval_holonomy
#check @RhGap.loopBlock_spectral_nontrivial
#check @RhGap.TrueZeroLoopPowerBounded
#check @RhGap.TrueZeroLoopPowerBoundedCofinal
#check @RhGap.cofinal_pow_bounded_norm_le_one
#check @RhGap.trueZeroLoopPowerBoundedCofinal_forces_rh
#check @RhGap.trueZeroLoopPowerBounded_forces_rh
#check @RhGap.trueZeroLoopPowerBounded_canonicalBlock_forces_rh
#check @RhGap.trueZeroLoopPowerBounded_iff_rh
#check @RhGap.loopPowerBoundedAt_not_towerTransportBounded
#check @RhGap.loopPowerBoundedAt_iff_norm_le_one
#check @RhGap.loopPowerBoundedAt_iff_half_le_re
#check @RhGap.TrueZeroRightHalfPlane
#check @RhGap.trueZeroLoopPowerBounded_iff_rightHalfPlane
#check @RhGap.trueZeroRightHalfPlane_forces_rh


#print axioms RhGap.loopBlock_interval_holonomy
#print axioms RhGap.cofinal_pow_bounded_norm_le_one
#print axioms RhGap.trueZeroLoopPowerBoundedCofinal_forces_rh
#print axioms RhGap.trueZeroLoopPowerBounded_forces_rh
#print axioms RhGap.trueZeroLoopPowerBounded_canonicalBlock_forces_rh
#print axioms RhGap.trueZeroLoopPowerBounded_iff_rh
#print axioms RhGap.loopPowerBoundedAt_not_towerTransportBounded
#print axioms RhGap.loopPowerBoundedAt_iff_half_le_re
#print axioms RhGap.trueZeroLoopPowerBounded_iff_rightHalfPlane
#print axioms RhGap.trueZeroRightHalfPlane_forces_rh

end Certification
