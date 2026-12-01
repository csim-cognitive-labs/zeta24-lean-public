/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.GlobalGapSignature
import RHV6Fresh.Terminal.FirstGainPremise

/-!
# E223 — quatre sondes de la propriété globale manquante (module EXPÉRIMENTAL, HORS du graphe de build)

Non importé par `RHV6Fresh.lean`, hors du glob du lakefile. Compilé seul :
`lake env lean experiments/e223_global_gap_invariant/GlobalGapProbes.lean`.
Les buts non fermés sont VOLONTAIRES (aucun `sorry`, `admit`, axiome) : ils affichent l'obligation résiduelle exacte après
composition des théorèmes disponibles. L'ancre `h₁` est démontrée dans `Terminal/DemonstrationChain.lean`
(`anchor_canonical_one`) ; ce module ne peut pas l'importer (le module de la chaîne porte le but ouvert), elle est donc reçue
en hypothèse, sans perte : c'est un théorème du dépôt.
-/

namespace RHV6Fresh
open RHV3Lean

/-- Abscisses des premiers : `q n = p_{n+1}` (`q 0 = 2`). -/
noncomputable def primeAbscissa (n : ℕ) : ℝ := (Nat.nth Nat.Prime n : ℝ)

theorem primeAbscissa_strictMono : StrictMono primeAbscissa := fun a b h => by
  unfold primeAbscissa; exact_mod_cast Nat.nth_strictMono Nat.infinite_setOfPred_prime h

theorem primeAbscissa_pos (n : ℕ) : 0 < primeAbscissa n := by
  unfold primeAbscissa; exact_mod_cast (Nat.prime_nth_prime n).pos

/-- **Sonde 1 — domination globale par la première Tour.** Toute Tour authentique dans le champ du premier zéro (sur
`x ≥ 1`). Composition : membre bas + support ⟹ captif (`lower_member_prisoner`) ; membre haut : croisement exact
(`mirror_pair_crossing_profile`). Buts résiduels : `β_w ≤ 1/2` et le support. -/
theorem probe1_global_domination (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2) (w : TrueZero) :
    InsideField (canonicalZero 1) w := by
  have hCross : ∀ δ, 0 < δ → rZeroRadialPosition w.1 = 1 / 2 + δ → ∀ x : ℝ, 0 < x →
      (‖zeroTerm w x‖ ≤ firstField (canonicalZero 1) x ↔
        x ≤ (‖zeroPoint w‖ / ‖zeroPoint (canonicalZero 1)‖) ^ (1 / δ)) :=
    fun δ hδ hw x hx => upper_member_exact_horizon h₁ hδ hw hx
  refine lower_member_prisoner h₁ ?_ ?_

/-- **Sonde 2 — compatibilité avec tous les écarts premiers.** La signature du zéro ET tout profil décalé `ρ + d` satisfont
les mêmes obligations sur tous les écarts (non-nullité, enveloppe, télescopage) : `gap_signature_constraint_vacuous`. But
résiduel : `β = 1/2`, que ces obligations ne touchent pas. -/
theorem probe2_gap_compatibility (z : TrueZero) : rZeroRadialPosition z.1 = 1 / 2 := by
  have hz := gap_signature_constraint_vacuous (zeroPoint_re_pos z) primeAbscissa (primeAbscissa_pos 0)
    primeAbscissa_strictMono
  have hpos : 0 < (zeroPoint z + (1 / 4 : ℝ)).re := by simp; linarith [zeroPoint_re_pos z]
  have hOff := gap_signature_constraint_vacuous hpos primeAbscissa (primeAbscissa_pos 0)
    primeAbscissa_strictMono
  have hTel := gapVariation_telescope z primeAbscissa

/-- **Sonde 3 — non-compensation.** Reconstruction exacte du canal lissé sur un support fini (`smoothedCanonical_hasSum`),
membre haut supposé : `False`. -/
theorem probe3_noncompensation (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2) {m : ℕ} (xs : Fin m → ℝ)
    (hxs : ∀ i, 1 < xs i) (w : TrueZero) (hUp : 1 / 2 < rZeroRadialPosition w.1) : False := by
  have hRec := smoothedCanonical_hasSum xs hxs
  have hEsc := fun x (hx : 0 < x) => upper_member_exact_horizon h₁ (sub_pos.mpr hUp)
    (show rZeroRadialPosition w.1 = 1 / 2 + (rZeroRadialPosition w.1 - 1 / 2) by ring) hx

/-- **Sonde 4 — rigidité amplitude–fréquence.** La relation `A = x^{β−1/2} ℓ/√(π² + β²ℓ²)` vaut pour toute `β` : but
résiduel `β = 1/2`. -/
theorem probe4_amplitude_frequency (z : TrueZero) : rZeroRadialPosition z.1 = 1 / 2 := by
  have hRel := fun x (hx : (0 : ℝ) < x) => amplitude_frequency_relation_all_beta z hx

end RHV6Fresh
