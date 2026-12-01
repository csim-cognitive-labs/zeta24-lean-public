/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Zeta.TrueOffMirror
import RHV3Lean.Objects.TrueTowerState
import RHV3Lean.Objects.ContactsAndCell

/-!
# RHV4 L1 — Tour analytique complète d'un vrai zéro

La Tour est ici la famille entière des incidences indexées par `ℤ`. Aucun
indice n'est sélectionné et aucun objet premier n'apparaît dans le producteur.

IMPORTANT — fidélité sémantique : L1 ne choisit PAS l'état authentique de
contacts. L'état authentique appartient au vrai événement/Tour propre du membre
(O21--O31) et doit être porté comme tel par la couche suivante. La paire
analytique d'incidences `0,1` reste un contrôle exact des formules, mais elle
n'est plus stockée dans `TRHV4TrueTower` sous le nom trompeur de `state`.
-/

namespace RHV5Fresh

open RHV3Lean

/-- Paire analytique de contrôle à l'origine interne `k=0`. Elle vérifie les
lois T1/T2 mais ne revendique aucune authenticité grammaticale. -/
noncomputable def betaTContactState
    (z : TUpperNonTrivialZetaZero) : TTrueHarmonicTowerState z where
  contactMinus :=
    Real.exp
      (Real.arctan (rZeroHeight z.1 / rZeroRadialPosition z.1) /
        rZeroHeight z.1)
  contactPlus :=
    Real.exp
      ((Real.arctan (rZeroHeight z.1 / rZeroRadialPosition z.1) + Real.pi) /
        rZeroHeight z.1)
  contactMinus_pos := Real.exp_pos _
  contactPlus_pos := Real.exp_pos _
  ordered := by
    apply Real.exp_lt_exp.mpr
    rw [div_lt_div_iff_of_pos_right (thm_trueMember_height_positive z)]
    linarith [Real.pi_pos]
  consecutive_width := by
    rw [Real.log_exp, Real.log_exp]
    have hT : rZeroHeight z.1 ≠ 0 :=
      ne_of_gt (thm_trueMember_height_positive z)
    field_simp
    ring
  tangent_law := by
    rw [Real.log_exp]
    have hT : rZeroHeight z.1 ≠ 0 :=
      ne_of_gt (thm_trueMember_height_positive z)
    have hAngle :
        rZeroHeight z.1 *
            (Real.arctan (rZeroHeight z.1 / rZeroRadialPosition z.1) /
              rZeroHeight z.1) =
          Real.arctan (rZeroHeight z.1 / rZeroRadialPosition z.1) := by
      field_simp
    rw [hAngle, Real.tan_arctan]
    field_simp [ne_of_gt (thm_zeroRadialPosition_positive z.1)]

/-- La Tour RHV4 conserve son membre source et les trois fonctions analytiques
qui sont déterminées par ses seules coordonnées `(beta,T)`.

Elle ne contient volontairement AUCUN champ `state` : l'état propre authentique
est un objet sémantique distinct, porté par le vrai événement de Tour, et ne
doit pas être remplacé par la branche de contrôle `k=0`. -/
structure TRHV4TrueTower (z : TUpperNonTrivialZetaZero) where
  phase : ℝ
  logIncidence : ℤ → ℝ
  incidence : ℤ → ℝ
  phase_eq :
    phase = Real.arctan (rZeroHeight z.1 / rZeroRadialPosition z.1)
  logIncidence_eq : ∀ k : ℤ,
    logIncidence k =
      (phase + (k : ℝ) * Real.pi) / rZeroHeight z.1
  incidence_eq : ∀ k : ℤ, incidence k = Real.exp (logIncidence k)

/-!
SEMANTIC_CONTRACT: L1 / UNIQUE-ZERO-TOWER, comme famille analytique complète.
MATHEMATICAL_PARENT: M1 TOWER-OF-TRUE-ZERO.
LEAN_INPUTS: le seul vrai membre `z`.
LEAN_OUTPUT: phase et incidences à toutes les adresses entières.
SAME_MEMBER_CHECK: le type dépendant `TRHV4TrueTower z` conserve `z`.
SAME_FIBER_CHECK: la hauteur utilisée est définitionnellement celle de `z`.
SAME_PASSAGE_CHECK: aucune occurrence particulière n'est sélectionnée.
SAME_CONTACT_STATE_CHECK: L1 ne sélectionne pas de paire de contacts.
SAME_GAP_CHECK: aucun gap premier.
NO_CIRCULARITY_CHECK: aucun premier, rang, pivot, cellule ou événement.
FORBIDDEN_DEPENDENCIES: sélection d'adresse depuis l'arithmétique.
NEXT_CONSUMER: état propre authentique de Tour puis lecture de ses contacts.
-/
noncomputable def trueTowerOf
    (z : TUpperNonTrivialZetaZero) : TRHV4TrueTower z where
  phase := rTowerPhase z
  logIncidence := rTowerLogIncidence z
  incidence := rTowerIncidence z
  phase_eq := rfl
  logIncidence_eq := fun _ => rfl
  incidence_eq := fun _ => rfl

theorem thm_trueTower_phase (z : TUpperNonTrivialZetaZero) :
    (trueTowerOf z).phase =
      Real.arctan (rZeroHeight z.1 / rZeroRadialPosition z.1) :=
  (trueTowerOf z).phase_eq

theorem thm_trueTower_incidence
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    (trueTowerOf z).incidence k =
      Real.exp
        (((trueTowerOf z).phase + (k : ℝ) * Real.pi) /
          rZeroHeight z.1) := by
  rw [(trueTowerOf z).incidence_eq, (trueTowerOf z).logIncidence_eq]

theorem thm_trueTower_incidence_positive
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    0 < (trueTowerOf z).incidence k := by
  rw [(trueTowerOf z).incidence_eq]
  exact Real.exp_pos _

theorem thm_trueTower_consecutive_width
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    Real.log ((trueTowerOf z).incidence (k + 1)) -
        Real.log ((trueTowerOf z).incidence k) =
      Real.pi / rZeroHeight z.1 := by
  rw [(trueTowerOf z).incidence_eq, (trueTowerOf z).incidence_eq,
    Real.log_exp, Real.log_exp,
    (trueTowerOf z).logIncidence_eq,
    (trueTowerOf z).logIncidence_eq]
  have hT : rZeroHeight z.1 ≠ 0 := ne_of_gt (thm_trueMember_height_positive z)
  push_cast
  field_simp
  ring

theorem thm_trueTower_incidence_strictOrder
    (z : TUpperNonTrivialZetaZero) {k l : ℤ} (hkl : k < l) :
    (trueTowerOf z).incidence k < (trueTowerOf z).incidence l := by
  change rTowerIncidence z k < rTowerIncidence z l
  exact thm_rTowerIncidence_strictOrder z hkl

/-- Ring-to-ring logarithmic displacement in the tower.
    Jumping from ring k₀ to ring k₁ requires exactly (k₁ - k₀) * π/T separation. -/
theorem thm_trueTower_ringJump_logWidth
    (z : TUpperNonTrivialZetaZero) (k₀ k₁ : ℤ) :
    (trueTowerOf z).logIncidence k₁ - (trueTowerOf z).logIncidence k₀ =
      (k₁ - k₀ : ℝ) * (Real.pi / rZeroHeight z.1) := by
  have hT : rZeroHeight z.1 ≠ 0 := ne_of_gt (thm_trueMember_height_positive z)
  rw [(trueTowerOf z).logIncidence_eq, (trueTowerOf z).logIncidence_eq]
  field_simp
  ring

end RHV5Fresh
