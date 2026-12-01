/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26DSIntrinsicTransportHolonomy

/-!
# Round 26 EA — canonical true-zero / prime-holonomy target

This module corrects the target architecture without rewriting the historical Round26DS.
The zero-side carrier contains NO boundedness assumption. The prime-side asset contains the
finite-holonomy rigidity itself (`‖H n‖ = 1`), from which annular boundedness is derived.
The realization permits arbitrary unit phase and the weld to the harmonic tower is
modulus-only.

```text
CANONICAL_TARGET_ID = TRUE_ZERO_PRIME_POWER_INTERVAL_REALIZATION
CANONICAL_TARGET_STATUS = LOCKED
RIEMANN_HYPOTHESIS_PROVED = false
```
-/

open Complex Filter

noncomputable section

namespace RhGap

/-- Canonical zero-side carrier. In contrast with the historical `IntrinsicZeroTransport`,
this object does not contain `TowerTransportBounded`: that property must be derived. -/
structure IntrinsicZeroTransportCore where
  T : ℕ → ℂ
  ne_zero : ∀ n, T n ≠ 0

/-- A prime-side finite-holonomy asset.

The next history audit must instantiate `H` with the concrete pre-existing prime grammar
holonomy and instantiate `unit_norm_from_finite_holonomy` with its already proved grammar
rigidity. No `TowerTransportBounded` hypothesis is stored here. -/
structure PrimeGrammarHolonomyAsset where
  H : ℕ → ℂ
  unit_norm_from_finite_holonomy : ∀ n, ‖H n‖ = 1

/-- Finite unit holonomy gives the two-sided annular bound. This is a DERIVATION from the
prime grammar certificate, not an assumption on either the zero transport or the tower. -/
theorem primeGrammarHolonomyAsset_bounded (A : PrimeGrammarHolonomyAsset) :
    TowerTransportBounded A.H := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro n
  rw [A.unit_norm_from_finite_holonomy n]
  norm_num

/-- The zero transport realizes the prime grammar holonomy modulo an arbitrary unit phase.
No exact complex weld is required. -/
def RealizesPrimeHolonomyUpToUnitPhase
    (Tr : IntrinsicZeroTransportCore) (H : ℕ → ℂ) : Prop :=
  ∃ u : ℕ → ℂ, (∀ n, ‖u n‖ = 1) ∧ ∀ n, Tr.T n = u n * H n

/-- The only weld to the harmonic tower is equality of moduli. -/
def RealizesHarmonicTowerModulus
    (Tr : IntrinsicZeroTransportCore) (ρ : ℂ) : Prop :=
  ∀ n, ‖Tr.T n‖ = ‖twistedTowerCharacter n ρ‖

/-- Unit phase cannot change the prime-side annular bound. Thus boundedness is DERIVED on
the zero side; it is not a field of `IntrinsicZeroTransportCore`. -/
theorem bounded_of_primeHolonomyRealization
    {Tr : IntrinsicZeroTransportCore} {H : ℕ → ℂ}
    (hH : TowerTransportBounded H)
    (hreal : RealizesPrimeHolonomyUpToUnitPhase Tr H) :
    TowerTransportBounded Tr.T := by
  obtain ⟨u, hu, hreal⟩ := hreal
  obtain ⟨C, hC, hbound⟩ := hH
  refine ⟨C, hC, ?_⟩
  intro n
  have hnorm : ‖Tr.T n‖ = ‖H n‖ := by
    rw [hreal n, norm_mul, hu n, one_mul]
  constructor
  · rw [hnorm]
    exact (hbound n).1
  · rw [hnorm]
    exact (hbound n).2

/-- **THE UNIQUE CANONICAL TARGET.**

For every genuine nontrivial zeta zero, construct a zero-side carrier which realizes the
pre-existing finite prime grammar holonomy up to unit phase and whose modulus is the
harmonic-tower modulus. The common arithmetic / prime-power interval specialization is the
single historical member that the next audit must identify and instantiate. -/
def TrueZeroPrimePowerIntervalRealization (A : PrimeGrammarHolonomyAsset) : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → ¬ IsTrivialZetaZero ρ → ρ ≠ 1 →
    ∃ Tr : IntrinsicZeroTransportCore,
      RealizesPrimeHolonomyUpToUnitPhase Tr A.H ∧
      RealizesHarmonicTowerModulus Tr ρ

/-- The canonical target transfers finite prime holonomy to the harmonic tower and
therefore closes each genuine nontrivial zero on the critical line. -/
theorem trueZeroPrimePowerIntervalRealization_forces_rh
    (A : PrimeGrammarHolonomyAsset)
    (hbridge : TrueZeroPrimePowerIntervalRealization A) :
    RiemannHypothesis := by
  intro ρ hzero htriv hne1
  obtain ⟨Tr, hgrammar, htower⟩ := hbridge ρ hzero htriv hne1
  have hTr : TowerTransportBounded Tr.T :=
    bounded_of_primeHolonomyRealization (primeGrammarHolonomyAsset_bounded A) hgrammar
  have htwisted : TowerTransportBounded (fun n => twistedTowerCharacter n ρ) := by
    obtain ⟨C, hC, hbound⟩ := hTr
    refine ⟨C, hC, ?_⟩
    intro n
    constructor
    · calc
        ‖twistedTowerCharacter n ρ‖ = ‖Tr.T n‖ := (htower n).symm
        _ ≤ C := (hbound n).1
    · calc
        C⁻¹ ≤ ‖Tr.T n‖ := (hbound n).2
        _ = ‖twistedTowerCharacter n ρ‖ := htower n
  exact boundedTransport_forces_critical_line htwisted

/-! ## §2 — L'actif premier CONCRET (Étape 1 de l'audit 10DF)

L'interface `PrimeGrammarHolonomyAsset` n'est plus un placeholder. L'objet historique est
le signe de potentiel de la grammaire mod 6 :

```text
grammarPotentialV2 s = if s = 5 then 1 else 0      (ScaleRigidity)
phi n   = grammarPotentialV2 (p n % 6)             (Round26DF:81)
sigma n = 1 - 2 * phi n                            (Round26DF:82)
```

Sa **rigidité d'holonomie finie** est déjà compilée :

```text
Round26DF.sigma_mul_self               sigma n * sigma n = 1
Round26DF.one_sub_two_cross_eq_sigma_mul  1 - 2*cross n = sigma n * sigma (n+1)
Round26DF.prod_one_sub_two_cross       ∏_{Ico M N} (1-2*cross n) = sigma M * sigma N
Round26DF.abs_prod_one_sub_two_cross   |∏_{Ico M N} (1-2*cross n)| = 1
Round26DJ.abs_sigma                    |sigma n| = 1
```

`prod_one_sub_two_cross` est exactement l'énoncé d'holonomie : sur tout intervalle fini le
transport grammatical télescope en ses deux bords, donc le module vaut `1`. -/

/-- **L'actif premier concret.** Instanciation de `PrimeGrammarHolonomyAsset` par le signe
de potentiel de la grammaire mod 6. Le certificat de norme unitaire est
`Round26DJ.abs_sigma`, conséquence ponctuelle de la rigidité d'holonomie finie
`Round26DF.prod_one_sub_two_cross` (cas `N = M + 1` composé avec `sigma_mul_self`). -/
def primeGrammarSigmaAsset : PrimeGrammarHolonomyAsset where
  H := fun n => (sigma n : ℂ)
  unit_norm_from_finite_holonomy := fun n => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sigma n]

@[simp] theorem primeGrammarSigmaAsset_H (n : ℕ) :
    primeGrammarSigmaAsset.H n = (sigma n : ℂ) := rfl

/-- Le facteur grammatical de l'actif est LITTÉRALEMENT celui du cocycle tordu : la tour
harmonique et l'actif premier partagent le même support arithmétique `p n`, sans aucun
appariement par rang `p_n ↔ γ_n`. -/
theorem twistedTowerCharacter_eq_asset_mul (n : ℕ) (ρ : ℂ) :
    twistedTowerCharacter n ρ = primeGrammarSigmaAsset.H n * towerCharacter (p n : ℝ) ρ := rfl

/-! ## §3 — Contenu exact de la cible (certification de provenance)

La `Gate de provenance` de `docs/RH_TARGET_LOCK.md` demande, à chaque étape, si la
propriété est dérivée d'une rigidité indépendante. Le théorème suivant répond
mécaniquement pour la cible actuelle : il calcule ce que la cible consomme réellement de
l'actif premier. La réponse est : **uniquement `‖H n‖ = 1`**.

Conformément au verrou, une équivalence à RH n'est PAS un motif de rejet. Cette section ne
change donc pas `CANONICAL_TARGET_ID`. Elle certifie exactement quelle flèche manque. -/

/-- **Réduction exacte, à `ρ` fixé.**

Pour un actif de module unité, l'existence d'un porteur zéro réalisant simultanément
l'holonomie première à phase unitaire près ET le module de la tour équivaut exactement au
module unité de la tour tordue en `ρ`.

Sens direct : la phase unitaire préserve le module, donc `‖Tr.T n‖ = ‖A.H n‖ = 1`, et la
soudure de module transporte cette valeur sur la tour.
Sens réciproque : la tour elle-même est un porteur admissible. -/
theorem exists_realization_iff_unit_tower (A : PrimeGrammarHolonomyAsset) (ρ : ℂ) :
    (∃ Tr : IntrinsicZeroTransportCore,
        RealizesPrimeHolonomyUpToUnitPhase Tr A.H ∧ RealizesHarmonicTowerModulus Tr ρ)
      ↔ ∀ n, ‖twistedTowerCharacter n ρ‖ = 1 := by
  constructor
  · rintro ⟨Tr, ⟨u, hu, hTr⟩, htow⟩ n
    have hone : ‖Tr.T n‖ = 1 := by
      rw [hTr n, norm_mul, hu n, one_mul, A.unit_norm_from_finite_holonomy n]
    rw [← htow n, hone]
  · intro h
    have hHne : ∀ n, A.H n ≠ 0 := by
      intro n hz
      have := A.unit_norm_from_finite_holonomy n
      rw [hz, norm_zero] at this
      exact zero_ne_one this
    refine ⟨⟨fun n => twistedTowerCharacter n ρ,
      fun n => twistedTowerCharacter_ne_zero n ρ⟩, ⟨fun n => twistedTowerCharacter n ρ / A.H n,
      fun n => ?_, fun n => ?_⟩, fun n => rfl⟩
    · rw [norm_div, A.unit_norm_from_finite_holonomy n, h n, div_one]
    · exact (div_mul_cancel₀ _ (hHne n)).symm

/-- **La cible est indépendante de l'actif premier choisi.**

Deux actifs quelconques de module unité donnent la MÊME proposition. La liberté de phase
unitaire annule donc intégralement le contenu grammatical de l'actif : seule sa norme est
consommée. C'est la mesure exacte de ce qui manque à la formulation courante. -/
theorem trueZeroPrimePowerIntervalRealization_asset_independent
    (A B : PrimeGrammarHolonomyAsset) :
    TrueZeroPrimePowerIntervalRealization A ↔ TrueZeroPrimePowerIntervalRealization B := by
  unfold TrueZeroPrimePowerIntervalRealization
  constructor <;> intro h ρ hzero htriv hne1 <;>
    [ rw [exists_realization_iff_unit_tower B ρ];
      rw [exists_realization_iff_unit_tower A ρ] ] <;>
    exact (exists_realization_iff_unit_tower _ ρ).mp (h ρ hzero htriv hne1)

/-- **Contenu exact de la cible : elle est équivalente à RH.**

CLASSIFICATION : `DETECTOR_EQUIVALENCE` / certification de contenu. Ce n'est PAS une
réfutation — `docs/RH_TARGET_LOCK.md` §« Règle de changement de cible » exclut
explicitement l'équivalence à RH comme motif de rejet, et `CANONICAL_TARGET_ID` reste
`TRUE_ZERO_PRIME_POWER_INTERVAL_REALIZATION`.

Ce que le théorème établit : la formulation courante de la cible n'a pas de contenu
propre au-delà de `∀ n, ‖twistedTowerCharacter n ρ‖ = 1`, qui est précisément l'objet
interdit comme prémisse par la `Gate de provenance`. La flèche manquante est donc la
CONSTRUCTION du porteur, pas une propriété supplémentaire de l'actif premier. -/
theorem trueZeroPrimePowerIntervalRealization_iff_rh (A : PrimeGrammarHolonomyAsset) :
    TrueZeroPrimePowerIntervalRealization A ↔ RiemannHypothesis := by
  constructor
  · exact trueZeroPrimePowerIntervalRealization_forces_rh A
  · intro hrh ρ hzero htriv hne1
    rw [exists_realization_iff_unit_tower A ρ]
    intro n
    exact (norm_twistedTowerCharacter_eq_one_iff (one_lt_p_nat n) ρ).mpr
      (hrh ρ hzero htriv hne1)

end RhGap

end

section Certification

#check @RhGap.IntrinsicZeroTransportCore
#check @RhGap.PrimeGrammarHolonomyAsset
#check @RhGap.primeGrammarHolonomyAsset_bounded
#check @RhGap.RealizesPrimeHolonomyUpToUnitPhase
#check @RhGap.RealizesHarmonicTowerModulus
#check @RhGap.bounded_of_primeHolonomyRealization
#check @RhGap.TrueZeroPrimePowerIntervalRealization
#check @RhGap.trueZeroPrimePowerIntervalRealization_forces_rh

#check @RhGap.primeGrammarSigmaAsset
#check @RhGap.twistedTowerCharacter_eq_asset_mul
#check @RhGap.exists_realization_iff_unit_tower
#check @RhGap.trueZeroPrimePowerIntervalRealization_asset_independent
#check @RhGap.trueZeroPrimePowerIntervalRealization_iff_rh

#print axioms RhGap.primeGrammarHolonomyAsset_bounded
#print axioms RhGap.bounded_of_primeHolonomyRealization
#print axioms RhGap.trueZeroPrimePowerIntervalRealization_forces_rh
#print axioms RhGap.primeGrammarSigmaAsset
#print axioms RhGap.twistedTowerCharacter_eq_asset_mul
#print axioms RhGap.exists_realization_iff_unit_tower
#print axioms RhGap.trueZeroPrimePowerIntervalRealization_asset_independent
#print axioms RhGap.trueZeroPrimePowerIntervalRealization_iff_rh

end Certification
