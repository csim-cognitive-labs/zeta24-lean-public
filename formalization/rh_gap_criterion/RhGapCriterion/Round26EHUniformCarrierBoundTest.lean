/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26EDTrueZeroFullRigidityIntegration
import RhGapCriterion.Round26EBTrueZeroLoopPowerBounded
import RhGapCriterion.Round26B4ReflectedPairLabelledTransport

/-!
# Tour 10DO / Round 26-EH — test du chaînon terminal `borne uniforme du carrier`

Mission : décider si les objets DÉJÀ présents permettent de dériver

```text
IsNontrivialZetaZero ρ → ∃ C, ∀ n, ‖trueZeroCarrier ρ n‖ ≤ C
```

Aucun nouvel objet terminal, aucun budget, aucune hypothèse ad hoc. Ce module ne SUPPOSE
la borne nulle part : il la NOMME pour en calculer le contenu, puis compile la fermeture
qu'elle produirait, puis mesure exactement ce qu'elle est.
-/

open Filter Topology

noncomputable section

namespace RhGap

/-! ## §1 — L'énoncé nommé (jamais supposé) -/

/-- La borne uniforme visée, à `ρ` fixé. Aucune instance n'est construite ici. -/
def UniformCarrierBoundAt (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ‖trueZeroCarrier ρ n‖ ≤ C

/-- La forme globale, quantifiée sur tous les vrais zéros. -/
def UniformCarrierBound : Prop :=
  ∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, UniformCarrierBoundAt ρ

/-! ## §2 — Contenu exact de la borne : elle EST `1/2 ≤ Re ρ` -/

/-- Le module du carrier, sous la forme radiale exacte déjà compilée en 10DJ. -/
theorem norm_trueZeroCarrier (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n : ℕ) :
    ‖trueZeroCarrier ρ n‖ = (p n : ℝ) ^ (-((ρ : ℂ).re - 1 / 2)) := by
  rw [trueZeroCarrier_eq, norm_twistedTowerCharacter]

/-- **Le contenu exact, à `ρ` fixé.** La borne uniforme du carrier équivaut EXACTEMENT à
`1/2 ≤ Re ρ`.

Sens `←` : hors ligne à droite l'exposant est `≤ 0` et `p n ≥ 2 > 1`, donc `C = 1` convient.
Sens `→` : à gauche de la ligne l'exposant est `> 0` et `p n → ∞`, donc aucune constante ne
majore. -/
theorem uniformCarrierBoundAt_iff_half_le_re
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    UniformCarrierBoundAt ρ ↔ 1 / 2 ≤ (ρ : ℂ).re := by
  constructor
  · rintro ⟨C, hC⟩
    by_contra hlt
    push_neg at hlt
    have hd : 0 < 1 / 2 - (ρ : ℂ).re := by linarith
    have htop : Tendsto (fun n : ℕ => (p n : ℝ) ^ (1 / 2 - (ρ : ℂ).re)) atTop atTop :=
      (tendsto_rpow_atTop hd).comp tendsto_prime_cast_atTop
    obtain ⟨n, hn⟩ := (htop.eventually_gt_atTop C).exists
    have := hC n
    rw [norm_trueZeroCarrier] at this
    have heq : -((ρ : ℂ).re - 1 / 2) = 1 / 2 - (ρ : ℂ).re := by ring
    rw [heq] at this
    linarith
  · intro hre
    refine ⟨1, fun n => ?_⟩
    rw [norm_trueZeroCarrier]
    have hp : (1 : ℝ) < (p n : ℝ) := by exact_mod_cast one_lt_p_nat n
    exact Real.rpow_le_one_of_one_le_of_nonpos hp.le (by linarith)

/-- **Contenu exact de la forme globale.** La borne uniforme sur tous les vrais zéros EST
littéralement `TrueZeroRightHalfPlane`, c'est-à-dire la moitié classique de RH — l'objet
que `Round26EB` a déjà réduit et que la mission interdit de supposer. -/
theorem uniformCarrierBound_iff_trueZeroRightHalfPlane :
    UniformCarrierBound ↔ TrueZeroRightHalfPlane := by
  constructor
  · intro h ρ hz ht h1
    exact (uniformCarrierBoundAt_iff_half_le_re ⟨ρ, ⟨hz, ht, h1⟩⟩).mp (h ⟨ρ, ⟨hz, ht, h1⟩⟩)
  · intro h ρ
    exact (uniformCarrierBoundAt_iff_half_le_re ρ).mpr
      (h (ρ : ℂ) ρ.property.1 ρ.property.2.1 ρ.property.2.2)

/-- Et donc, par la réduction déjà compilée de `Round26EB`, elle est équivalente à RH. -/
theorem uniformCarrierBound_iff_rh : UniformCarrierBound ↔ RiemannHypothesis := by
  rw [uniformCarrierBound_iff_trueZeroRightHalfPlane]
  constructor
  · exact trueZeroRightHalfPlane_forces_rh
  · intro hrh ρ hz ht h1
    exact le_of_eq (hrh ρ hz ht h1).symm

/-! ## §3 — La fermeture que la borne produirait (ÉTAPE 5 de la mission) -/

/-- **La chaîne terminale, compilée.** Une borne uniforme SUPÉRIEURE seule suffit : la
réflexion fournit l'autre moitié. C'est la confirmation du point D de l'ÉTAPE 6. -/
theorem uniformCarrierBound_forces_rh (h : UniformCarrierBound) : RiemannHypothesis := by
  intro ρ hzero htriv hne1
  have hZ : IsNontrivialZetaZero ρ := ⟨hzero, htriv, hne1⟩
  have h1 : 1 / 2 ≤ ρ.re := (uniformCarrierBoundAt_iff_half_le_re ⟨ρ, hZ⟩).mp (h ⟨ρ, hZ⟩)
  have hR := (reflectConjZero ⟨ρ, hZ⟩).property
  have h2 : 1 / 2 ≤ (1 - (starRingEnd ℂ) ρ).re :=
    (uniformCarrierBoundAt_iff_half_le_re (reflectConjZero ⟨ρ, hZ⟩)).mp
      (h (reflectConjZero ⟨ρ, hZ⟩))
  simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at h2
  linarith

/-! ## §4 — TEST DE PROVENANCE (ÉTAPE 2 de la mission)

L'énoncé de la borne se transporte-t-il à un paramètre complexe arbitraire ? -/

/-- **Le même énoncé, pour un point ARBITRAIRE du plan.** -/
def UniformTowerBoundAt (z : ℂ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ‖twistedTowerCharacter n z‖ ≤ C

/-- **REJECTED_PROVENANCE_FREE.** Pour tout `z : ℂ` — vrai zéro ou non — la borne uniforme
équivaut à `1/2 ≤ Re z`, par la MÊME preuve. La zérohood n'intervient nulle part : le
prédicat ne lit `z` que par `Re z`.

Une preuve de la borne ne peut donc PAS passer par une propriété du carrier : elle devrait
produire `1/2 ≤ Re ρ` par un autre chemin, c'est-à-dire prouver la moitié de RH. -/
theorem uniformTowerBoundAt_iff_half_le_re (z : ℂ) :
    UniformTowerBoundAt z ↔ 1 / 2 ≤ z.re := by
  constructor
  · rintro ⟨C, hC⟩
    by_contra hlt
    push_neg at hlt
    have hd : 0 < 1 / 2 - z.re := by linarith
    have htop : Tendsto (fun n : ℕ => (p n : ℝ) ^ (1 / 2 - z.re)) atTop atTop :=
      (tendsto_rpow_atTop hd).comp tendsto_prime_cast_atTop
    obtain ⟨n, hn⟩ := (htop.eventually_gt_atTop C).exists
    have hb := hC n
    rw [norm_twistedTowerCharacter] at hb
    have heq : -(z.re - 1 / 2) = 1 / 2 - z.re := by ring
    rw [heq] at hb
    linarith
  · intro hre
    refine ⟨1, fun n => ?_⟩
    rw [norm_twistedTowerCharacter]
    have hp : (1 : ℝ) < (p n : ℝ) := by exact_mod_cast one_lt_p_nat n
    exact Real.rpow_le_one_of_one_le_of_nonpos hp.le (by linarith)

/-- La borne du carrier de vrai zéro et la borne du point arbitraire sont le MÊME énoncé :
le carrier ne transporte aucune information de zérohood dans cette propriété. -/
theorem carrierBound_eq_towerBound (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    UniformCarrierBoundAt ρ ↔ UniformTowerBoundAt (ρ : ℂ) := by
  rw [uniformCarrierBoundAt_iff_half_le_re, uniformTowerBoundAt_iff_half_le_re]

/-- **Contre-témoin explicite (ÉTAPE 6.A).** Il existe des points du plan satisfaisant
tout ce que le carrier utilise et dont le carrier DIVERGE : la structure du carrier seule
n'impose aucune borne. -/
theorem exists_unbounded_tower : ∃ z : ℂ, ¬ UniformTowerBoundAt z := by
  refine ⟨((0 : ℝ) : ℂ), ?_⟩
  rw [uniformTowerBoundAt_iff_half_le_re]
  simp

/-! ## §5 — TEST B : les propriétés compilées du REST admettent DEUX rayons

`REST_WITHOUT_RADIUS_CONTROL`. La seule chose que le dépôt prouve de
`reflectedPairRestPrimitive` est la décomposition exacte `LEFT + RIGHT + REST`, dont la
seule hypothèse est `Re ρ ≠ 1/2`. Elle vaut donc simultanément pour `ρ` (rayon `β`) et pour
son réfléchi (rayon `1 - β`), qui sont DISTINCTS hors ligne. -/

theorem rest_decomposition_permits_two_radii
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) {x : ℝ} (hx : 1 < x) :
    smoothedZeroPrimitive x
        = (reflectedPairLeftPrimitive ρ x + reflectedPairRightPrimitive ρ x)
          + reflectedPairRestPrimitive ρ x
      ∧ smoothedZeroPrimitive x
        = (reflectedPairLeftPrimitive (reflectConjZero ρ) x
            + reflectedPairRightPrimitive (reflectConjZero ρ) x)
          + reflectedPairRestPrimitive (reflectConjZero ρ) x
      ∧ (ρ : ℂ).re
          ≠ ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ).re := by
  have hoff' : ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ).re ≠ 1 / 2 := by
    rw [reflectConjZero_re]
    intro h
    exact hoff (by linarith)
  refine ⟨smoothedZeroPrimitive_eq_left_add_right_add_rest hx hoff,
    smoothedZeroPrimitive_eq_left_add_right_add_rest hx hoff', ?_⟩
  rw [reflectConjZero_re]
  intro h
  exact hoff (by linarith)

end RhGap

end

section Certification

#check @RhGap.UniformCarrierBoundAt
#check @RhGap.norm_trueZeroCarrier
#check @RhGap.uniformCarrierBoundAt_iff_half_le_re
#check @RhGap.uniformCarrierBound_iff_trueZeroRightHalfPlane
#check @RhGap.uniformCarrierBound_iff_rh
#check @RhGap.uniformCarrierBound_forces_rh
#check @RhGap.uniformTowerBoundAt_iff_half_le_re
#check @RhGap.carrierBound_eq_towerBound
#check @RhGap.exists_unbounded_tower

#print axioms RhGap.uniformCarrierBoundAt_iff_half_le_re
#print axioms RhGap.uniformCarrierBound_iff_trueZeroRightHalfPlane
#print axioms RhGap.uniformCarrierBound_iff_rh
#print axioms RhGap.uniformCarrierBound_forces_rh
#print axioms RhGap.uniformTowerBoundAt_iff_half_le_re
#check @RhGap.rest_decomposition_permits_two_radii
#print axioms RhGap.exists_unbounded_tower
#print axioms RhGap.rest_decomposition_permits_two_radii

end Certification
