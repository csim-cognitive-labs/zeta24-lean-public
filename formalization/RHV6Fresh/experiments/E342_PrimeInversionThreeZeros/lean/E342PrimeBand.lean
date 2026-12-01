/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.FirstArrivalsAnchor
import RHV6Fresh.Terminal.ZetaBox30.Final
import RHV6Fresh.Terminal.ReadingArithmetic

/-!
# E342-B — obligations arithmétiques plus petites autour de `DemonstrationChain.lean:484`

Module EXPÉRIMENTAL, hors du graphe de `lake build RHV6Fresh` (compilé par `lake env lean`), sauf le certificat
généré `Terminal/ZetaBox30/*` (même générateur `e196` que pour 22 et 28), compilé séparément par
`lake build RHV6Fresh.Terminal.ZetaBox30.Final`.

1. `zeroCountThirty_eq_three` : `N(30) = 3`, et conséquences : aucun zéro dans `]28, 30]`, tout zéro de hauteur `≤ 30` ON.
2. `primeWindow_mode_enclosure` : données premières + borne du complément + séparation des modes ⟹ encadrement.
3. `primeWindow_noOff_under_margin` : un encadrement en HAUTEUR seule (intervalles à un point chacun) exclut tout OFF,
   sans aucune boîte en `β` : le miroir d'un OFF a la même hauteur.
4. `primeBand_transport` : contrat de propagation d'une bande certifiée à la suivante.

Portée : aucun énoncé ici ne ferme `:484`. Les hypothèses des §2–4 sont des données à certifier, nommées ; leur forme
universelle (à toute hauteur) a la force de RH.
-/

namespace RHV6Fresh.E342

open Complex RHV3Lean

/-! ## 1. `N(30) = 3` -/

/-- **`N(30) = 3`**, par les rectangles `[1/4, 2] × [−1, 30]` et `[3/4, 2] × [−1, 30]` (certificat généré
`ZB.Cert.H30.zeta_box_certificate`) et les rectangles de la première bande. -/
theorem zeroCountThirty_eq_three : upperCountWithMultiplicity 30 = 3 := by
  obtain ⟨hZ₁₀, hZ₂₀, hW₁₀, hW₂₀⟩ := ZB.Cert.zeta_box_certificate
  obtain ⟨hZ₁, hZ₂, hW₁, hW₂⟩ := ZB.Cert.H30.zeta_box_certificate
  exact upperCount_of_zeta_boxes (σ₀ := 1 / 4) (t₁ := 1) (T₀ := 15) (T := 30) (K := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hZ₁₀ hZ₂₀ hW₁₀ hW₂₀ hZ₁ hZ₂
    (by rw [hW₁]; norm_num) hW₂

/-- **Aucun zéro dans `]28, 30]`** : `N(28) = N(30) = 3`. -/
theorem no_zero_between_28_30 : ∀ w : TrueZero, rZeroHeight w.1 ≤ 30 → rZeroHeight w.1 ≤ 28 :=
  upperCount_band_eq (by norm_num) (by rw [arrivals_count_twentyeight, zeroCountThirty_eq_three])

/-- **Aucun membre bas sous 30** : pas de comptage `N(30) < N(28) + 2` depuis `W(28) = 0`. -/
theorem lowCount_thirty_eq_zero : lowCount 30 = 0 :=
  lowCount_eq_zero_of_count_step (by norm_num) lowCount_twentyeight_eq_zero
    (by rw [zeroCountThirty_eq_three, arrivals_count_twentyeight]; norm_num)

/-- **Tout zéro de hauteur `≤ 30` est sur la ligne.** -/
theorem all_onLine_le_thirty : ∀ w : TrueZero, rZeroHeight w.1 ≤ 30 → rZeroRadialPosition w.1 = 1 / 2 :=
  all_onLine_of_lowCount_zero lowCount_thirty_eq_zero

/-- **Usage dans `:484`** : une arrivée sous un demi est au-dessus de 30 (au lieu de 28). -/
theorem low_arrival_above_thirty (w : TrueZero) (hβ : rZeroRadialPosition w.1 < 1 / 2) : 30 < rZeroHeight w.1 := by
  by_contra h
  push Not at h
  have := all_onLine_le_thirty w h
  linarith

/-! ## 2. Encadrement des modes depuis les premiers -/

/-- Ensemble admissible : configurations `θ` dont le modèle `F θ` reste, à chaque sonde `k`, à distance au plus
`B k` de la valeur `P k` calculée depuis les seuls événements premiers. -/
def Admissible {Θ ι : Type*} (F : Θ → ι → ℂ) (P : ι → ℂ) (B : ι → ℝ) : Set Θ :=
  {θ | ∀ k, ‖P k - F θ k‖ ≤ B k}

/-- **Encadrement par séparation** : si la vraie configuration est admissible (borne du complément `B`), si
l'ajustement `θ̂` reproduit les données à `ε` près, et si toute configuration à distance `> r` de `θ̂` s'en
sépare à une sonde de plus que `B + ε`, alors la vraie configuration est à distance `≤ r` de `θ̂`. -/
theorem primeWindow_mode_enclosure {Θ ι : Type*} [PseudoMetricSpace Θ] (F : Θ → ι → ℂ) (P : ι → ℂ)
    (B ε : ι → ℝ) (θstar θhat : Θ) (r : ℝ)
    (hC : θstar ∈ Admissible F P B)
    (hFit : ∀ k, ‖P k - F θhat k‖ ≤ ε k)
    (hSep : ∀ θ, r < dist θ θhat → ∃ k, B k + ε k < ‖F θ k - F θhat k‖) :
    dist θstar θhat ≤ r := by
  by_contra h
  push Not at h
  obtain ⟨k, hk⟩ := hSep θstar h
  have h1 : ‖F θstar k - F θhat k‖ ≤ ‖F θstar k - P k‖ + ‖P k - F θhat k‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [norm_sub_rev (F θstar k) (P k)] at h1
  linarith [hC k, hFit k]

/-- **Exclusion de données** : une configuration (même fabriquée) hors de l'ensemble admissible n'est pas la vraie. -/
theorem not_true_of_not_admissible {Θ ι : Type*} (F : Θ → ι → ℂ) (P : ι → ℂ) (B : ι → ℝ) {θstar θ : Θ}
    (hC : θstar ∈ Admissible F P B) (hθ : θ ∉ Admissible F P B) : θ ≠ θstar := by
  rintro rfl; exact hθ hC

/-! ## 3. Exclusion locale d'un OFF sous une condition de hauteur -/

/-- **Hauteurs distinctes dans une bande ⟹ ON.** Le miroir d'un zéro a la même hauteur ; si dans la bande deux zéros
de même hauteur sont égaux, chaque zéro est son propre miroir, donc sur la ligne. -/
theorem noOff_of_band_distinct_heights {H : ℝ}
    (hDist : ∀ w w' : TrueZero, rZeroHeight w.1 ≤ H → rZeroHeight w.1 = rZeroHeight w'.1 → w = w') :
    ∀ w : TrueZero, rZeroHeight w.1 ≤ H → rZeroRadialPosition w.1 = 1 / 2 := by
  intro w hw
  have hm : rZeroHeight (mirrorMember w).1 = rZeroHeight w.1 := mirrorMember_ordinate w
  exact onLine_of_mirror_eq_self (hDist (mirrorMember w) w (by rw [hm]; exact hw) hm)

/-- **`primeWindow_noOff_under_margin`.** Hypothèses (sorties de la certification côté premiers) :
`hCover` : toute hauteur de zéro `≤ H` tombe dans un des intervalles `[lo j, hi j]` ;
`hOne` : chaque intervalle porte au plus un point zéro.
Conclusion : aucun zéro de hauteur `≤ H` hors de la ligne. Aucune boîte en `β` n'est utilisée : une boîte de largeur non
nulle en `T` suffit, car l'OFF et son miroir partagent la hauteur. -/
theorem primeWindow_noOff_under_margin {n : ℕ} (lo hi : Fin n → ℝ) (H : ℝ)
    (hCover : ∀ w : TrueZero, rZeroHeight w.1 ≤ H → ∃ j, lo j ≤ rZeroHeight w.1 ∧ rZeroHeight w.1 ≤ hi j)
    (hOne : ∀ j, ∀ w w' : TrueZero, lo j ≤ rZeroHeight w.1 → rZeroHeight w.1 ≤ hi j →
      lo j ≤ rZeroHeight w'.1 → rZeroHeight w'.1 ≤ hi j → w = w') :
    ∀ w : TrueZero, rZeroHeight w.1 ≤ H → rZeroRadialPosition w.1 = 1 / 2 := by
  refine noOff_of_band_distinct_heights (fun w w' hw heq => ?_)
  obtain ⟨j, h1, h2⟩ := hCover w hw
  exact hOne j w w' h1 h2 (heq ▸ h1) (heq ▸ h2)

/-! ## 4. Transport entre bandes -/

/-- **Contrat de transport** d'une bande certifiée `[0, H]` à `[0, H']` : bande précédente sur la ligne, et dans la
nouvelle tranche `]H, H']` deux zéros de même hauteur sont égaux (donnée à certifier depuis les premiers, par
`primeWindow_noOff_under_margin`, ou depuis ζ par un pas de comptage `< 2`). -/
structure PrimeBandTransport (H H' : ℝ) : Prop where
  below : ∀ w : TrueZero, rZeroHeight w.1 ≤ H → rZeroRadialPosition w.1 = 1 / 2
  newSlice : ∀ w w' : TrueZero, H < rZeroHeight w.1 → rZeroHeight w.1 ≤ H' →
    rZeroHeight w.1 = rZeroHeight w'.1 → w = w'

/-- **Transport.** -/
theorem primeBand_transport {H H' : ℝ} (h : PrimeBandTransport H H') :
    ∀ w : TrueZero, rZeroHeight w.1 ≤ H' → rZeroRadialPosition w.1 = 1 / 2 := by
  intro w hw
  rcases le_or_gt (rZeroHeight w.1) H with hle | hlt
  · exact h.below w hle
  · have hm : rZeroHeight (mirrorMember w).1 = rZeroHeight w.1 := mirrorMember_ordinate w
    exact onLine_of_mirror_eq_self (h.newSlice (mirrorMember w) w (by rw [hm]; exact hlt) (by rw [hm]; exact hw) hm)

/-- **Première instance** : la bande `[0, 30]` est certifiée (contrat rempli par le comptage). -/
theorem band_thirty_certified : ∀ w : TrueZero, rZeroHeight w.1 ≤ 30 → rZeroRadialPosition w.1 = 1 / 2 :=
  all_onLine_le_thirty

/-- **Itération** : une suite de contrats `H_k → H_{k+1}` partant de `30`, dont les hauteurs ne sont pas bornées, donne
RH. C'est la forme universelle : elle a la force de RH ; chaque contrat isolé est une donnée finie. -/
theorem riemannHypothesis_of_transport_chain (H : ℕ → ℝ) (h0 : H 0 = 30)
    (hStep : ∀ k, ∀ w w' : TrueZero, H k < rZeroHeight w.1 → rZeroHeight w.1 ≤ H (k + 1) →
      rZeroHeight w.1 = rZeroHeight w'.1 → w = w')
    (hUnb : ∀ T : ℝ, ∃ k, T ≤ H k) : RiemannHypothesis := by
  have hband : ∀ k, ∀ w : TrueZero, rZeroHeight w.1 ≤ H k → rZeroRadialPosition w.1 = 1 / 2 := by
    intro k
    induction k with
    | zero => rw [h0]; exact all_onLine_le_thirty
    | succ k ih => exact primeBand_transport ⟨ih, hStep k⟩
  refine riemannHypothesis_iff_noLowerSide.mpr (fun z hz => ?_)
  obtain ⟨k, hk⟩ := hUnb (rZeroHeight z.1)
  have := hband k z hk
  linarith

end RHV6Fresh.E342

#print axioms RHV6Fresh.E342.zeroCountThirty_eq_three
#print axioms RHV6Fresh.E342.no_zero_between_28_30
#print axioms RHV6Fresh.E342.all_onLine_le_thirty
#print axioms RHV6Fresh.E342.low_arrival_above_thirty
#print axioms RHV6Fresh.E342.primeWindow_mode_enclosure
#print axioms RHV6Fresh.E342.not_true_of_not_admissible
#print axioms RHV6Fresh.E342.noOff_of_band_distinct_heights
#print axioms RHV6Fresh.E342.primeWindow_noOff_under_margin
#print axioms RHV6Fresh.E342.primeBand_transport
#print axioms RHV6Fresh.E342.band_thirty_certified
#print axioms RHV6Fresh.E342.riemannHypothesis_of_transport_chain
