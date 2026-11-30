/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.HistoricalCellRecovery

/-!
# Producteur d'étage intrinsèque à la Tour — graduation, règle, cible de monotonie

Vérification (2026-09-19) de la proposition « l'avancée de la Tour est une lecture de la
géométrie intrinsèque produite par `(β, T)` » : porter la graduation complète de la Tour
(origine = branche 0, quantum `π/T`, déplacement miroir mesuré par `β`), en tirer un
producteur d'étage `g`, prouver `g z = canonicalAddress z` comme identification, puis
`g(postérieur) ≤ g(antérieur)` et la fermeture `False`. Tout ce qui est démontrable l'est
ici, sans `Prop`, sans loi, sans terminal conditionnel, sans structure porteuse.

1. **Graduation intrinsèque** (§1). Quantum d'étage `stageQuantum z = π/T` :
   `log C⁺ − log C⁻ = π/T` à tout étage (`thm_stageQuantum_eq_logStep`) ; inversions
   historiques `T = π / log(C⁺/C⁻)` et `β = T / tan(T log C⁻)` (branche entière absorbée
   par la périodicité de `tan`, `thm_tower_inversion_height`, `thm_tower_inversion_beta`).
   La **règle** `towerStageOf z x` lit l'étage d'un point `x > 0` sur la Tour de `z`
   (convention `(C⁻, C⁺]`) ; c'est `countingAddress` mot pour mot
   (`thm_towerStageOf_eq_countingAddress`) ; elle gradue les contacts propres
   (`towerStageOf z (C⁺(z,k)) = k`, origine `0` = `baseContacts`).

2. **Miroir en unités d'étage** (§2). `stageDisplacement z = Δ / (π/T) =
   (arctan(T/(1−β)) − arctan(T/β)) / π` (`thm_stageDisplacement_eq`), `|δ| < 1/(πT)`,
   donc `|δ| < 1` dès `T ≥ 1` : la Tour miroir reste **dans l'étage ou l'étage adjacent**,
   jamais `k+2` ni `k−1` ; précisément, le contact `C⁺(z*, k)` lu sur la règle de `z` est
   `k` pour `β ≤ 1/2` et `k+1` pour `β > 1/2` (`thm_towerStageOf_mirror_contact_*`). Le
   déplacement miroir n'est jamais confondu avec le quantum (`thm_stageDisplacement_ne_one`).

3. **Producteur et identification** (§3). La règle lue au point `Occ z` est
   `canonicalAddress z` **par définition** (`thm_towerStageOf_occurrence`, `rfl`) : ce n'est
   pas une identification entre deux constructions indépendantes, c'est la même
   construction. Pour tout producteur de point `s : Zero → ℝ`, l'étage
   `towerStageOf z (s z)` porte l'occurrence ssi il vaut `canonicalAddress z`
   (`thm_pointProducer_carries_iff`) ; les points intrinsèques disponibles à partir de
   `(β, T)` seuls sont les contacts (étage `k`, `thm_towerStageOf_contactPlus`) et les
   contacts miroir (étage `k` ou `k+1`) : la famille est homogène sous `k ↦ k+1`, aucun
   étage n'est distingué hormis l'origine, qui ne porte pas pour `T ≥ 7`
   (`thm_originSelector_not_carrying`, déjà compilé).

4. **Cible de monotonie** (§4). Pour tout `g` soudé (`R(z, g z) = π(Occ z)`), la cible
   « `g(postérieur) ≤ g(antérieur)` » sur la paire `(z, z*)` est **équivalente à
   `β = 1/2`** (`thm_stage_target_iff_onLine`) : sur toute vraie paire OFF elle est fausse
   (`thm_stage_target_false`, contraposée de `thm_oriented_route_scope`). La démontrer,
   c'est démontrer `¬OFF` : ce n'est pas un lemme de la route, c'est son terminal.
   L'inégalité `R(b, j) ≤ R(a, k)` (valable pour `j ≤ k`) ne se transporte pas aux étages :
   la lecture est un plateau en l'étage (`thm_orientedReading_mono`), non injective.

5. **Numérotation inversée** (§5, revue « la Tour du OFF part dans l'autre sens »). La
   Tour conjuguée (`γ ↦ −γ`) est la même famille de contacts numérotée à rebours
   `k ↦ −k−1` (`thm_conj_cell_eq_swapped_contacts`). La lecture en numérotation inversée
   `reversedReading z k' = orientedReading z (−k'−1)` est décroissante en `k'`, et la
   soudure des deux membres ⇒ `False` sous la relation d'étages `−j'−1 ≤ k`
   (`thm_reversed_numbering_weld_false`) : changer le sens de numérotation du postérieur
   renomme le résidu (`j' ≥ −k−1` au lieu de `j ≤ k`), il ne le supprime pas. Les seuls
   `+1` de la route sont ceux de la Couture (`n(b) = n(a)+1` le long de l'ordre de `Z⁺`,
   `π(Occ z) = n(z)+1`), qui ne dépendent d'aucun sens de Tour.

Aucun `sorry`, aucun `admit`, aucun axiome, aucune `Prop`, aucune structure.
-/

namespace RHV5Fresh

open RHV3Lean

/-! ## 1. Graduation intrinsèque : quantum, inversions, règle -/

/-- **Quantum d'étage** `π/T` : largeur logarithmique exacte d'un étage de la même Tour.
Ce n'est pas une borne inter-membres. -/
noncomputable def stageQuantum (z : TUpperNonTrivialZetaZero) : ℝ :=
  Real.pi / rZeroHeight z.1

theorem thm_stageQuantum_pos (z : TUpperNonTrivialZetaZero) : 0 < stageQuantum z :=
  div_pos Real.pi_pos (thm_trueMember_height_positive z)

/-- `log C⁺ − log C⁻ = π/T` à tout étage. -/
theorem thm_stageQuantum_eq_logStep (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    Real.log (contactPlusAt z k) - Real.log (contactMinusAt z k) = stageQuantum z := by
  rw [thm_log_contactPlusAt, thm_log_contactMinusAt]
  unfold stageQuantum
  have hT := (thm_trueMember_height_positive z).ne'
  field_simp
  ring

/-- Inversion historique `T = π / log(C⁺/C⁻)`. -/
theorem thm_tower_inversion_height (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    rZeroHeight z.1 =
      Real.pi / (Real.log (contactPlusAt z k) - Real.log (contactMinusAt z k)) := by
  rw [thm_stageQuantum_eq_logStep]
  unfold stageQuantum
  have hT := (thm_trueMember_height_positive z).ne'
  field_simp

/-- `T log C⁻(z,k) = φ + kπ`. -/
theorem thm_height_mul_log_contactMinusAt (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    rZeroHeight z.1 * Real.log (contactMinusAt z k) =
      (trueTowerOf z).phase + (k : ℝ) * Real.pi := by
  rw [thm_log_contactMinusAt]
  have hT := (thm_trueMember_height_positive z).ne'
  field_simp

/-- Inversion historique `β = T / tan(T log C⁻)` : la branche entière `k` est absorbée par
la périodicité de `tan`. -/
theorem thm_tower_inversion_beta (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    rZeroRadialPosition z.1 =
      rZeroHeight z.1 / Real.tan (rZeroHeight z.1 * Real.log (contactMinusAt z k)) := by
  rw [thm_height_mul_log_contactMinusAt, Real.tan_add_int_mul_pi, thm_trueTower_phase,
    Real.tan_arctan]
  have hβ := (thm_zeroRadialPosition_positive z.1).ne'
  have hT := (thm_trueMember_height_positive z).ne'
  field_simp

/-- **Règle intrinsèque** : étage du point `x` sur la Tour de `z`, convention `(C⁻, C⁺]`.
Aucune donnée première dans la règle ; le point est un argument. -/
noncomputable def towerStageOf (z : TUpperNonTrivialZetaZero) (x : ℝ) : ℤ :=
  ⌈(rZeroHeight z.1 * Real.log x - (trueTowerOf z).phase) / Real.pi⌉ - 1

/-- La règle est `countingAddress` mot pour mot. -/
theorem thm_towerStageOf_eq_countingAddress (z : TUpperNonTrivialZetaZero) (x : ℝ) :
    towerStageOf z x = countingAddress z x := rfl

/-- Caractérisation par les contacts : le point est dans la cellule de son étage. -/
theorem thm_towerStageOf_cell (z : TUpperNonTrivialZetaZero) {x : ℝ} (hx : 0 < x) :
    contactMinusAt z (towerStageOf z x) < x ∧ x ≤ contactPlusAt z (towerStageOf z x) :=
  thm_countingCell_contains z x hx

/-- Unicité : toute cellule contenant le point est celle de son étage. -/
theorem thm_towerStageOf_unique (z : TUpperNonTrivialZetaZero) {x : ℝ} (hx : 0 < x) (k : ℤ)
    (hlo : contactMinusAt z k < x) (hhi : x ≤ contactPlusAt z k) : k = towerStageOf z x :=
  thm_countingAddress_unique z x hx k hlo hhi

/-- La règle gradue les contacts propres : `C⁺(z,k)` est à l'étage `k`. -/
theorem thm_towerStageOf_contactPlus (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    towerStageOf z (contactPlusAt z k) = k :=
  (thm_towerStageOf_unique z (thm_contactPlusAt_positive z k) k (thm_contactAt_ordered z k)
    le_rfl).symm

/-- `C⁻(z,k)` est la sortie de l'étage `k−1`. -/
theorem thm_towerStageOf_contactMinus (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    towerStageOf z (contactMinusAt z k) = k - 1 := by
  have h := thm_towerStageOf_contactPlus z (k - 1)
  have hc : contactPlusAt z (k - 1) = contactMinusAt z k := by
    unfold contactPlusAt
    congr 1
    omega
  rwa [hc] at h

/-- **Origine intrinsèque** : la sortie de la cellule historique sans premier
(`baseContacts`, branche 0) est l'étage `0`. -/
theorem thm_towerStageOf_origin (z : TUpperNonTrivialZetaZero) :
    towerStageOf z (baseContacts z).contactPlus = 0 := by
  rw [← (thm_historical_origin_cell z).2, thm_historicalContact_eq_contactMinusAt,
    thm_towerStageOf_contactMinus]
  norm_num

/-! ## 2. Le miroir en unités d'étage -/

/-- **Déplacement miroir normalisé par le quantum** `δ = Δ / (π/T)`. -/
noncomputable def stageDisplacement (z : TUpperNonTrivialZetaZero) : ℝ :=
  mirrorPhaseDisplacement z / stageQuantum z

theorem thm_stageDisplacement_eq (z : TUpperNonTrivialZetaZero) :
    stageDisplacement z =
      (Real.arctan (rZeroHeight z.1 / (1 - rZeroRadialPosition z.1)) -
        Real.arctan (rZeroHeight z.1 / rZeroRadialPosition z.1)) / Real.pi := by
  unfold stageDisplacement stageQuantum mirrorPhaseDisplacement
  have hT := (thm_trueMember_height_positive z).ne'
  have hπ := Real.pi_pos.ne'
  field_simp

/-- `|δ| < 1/(πT)`. -/
theorem thm_stageDisplacement_abs_lt (z : TUpperNonTrivialZetaZero) :
    |stageDisplacement z| < 1 / (Real.pi * rZeroHeight z.1) := by
  have hT := thm_trueMember_height_positive z
  have hΔ := thm_mirrorPhaseDisplacement_abs_lt_inv_sq z
  unfold stageDisplacement stageQuantum
  rw [abs_div, abs_of_pos (div_pos Real.pi_pos hT), div_lt_iff₀ (div_pos Real.pi_pos hT)]
  calc |mirrorPhaseDisplacement z| < 1 / rZeroHeight z.1 ^ 2 := hΔ
    _ = 1 / (Real.pi * rZeroHeight z.1) * (Real.pi / rZeroHeight z.1) := by
        field_simp

/-- Pour `T ≥ 1`, `|δ| < 1` : la Tour miroir ne franchit jamais un étage entier. -/
theorem thm_stageDisplacement_abs_lt_one (z : TUpperNonTrivialZetaZero)
    (hT : 1 ≤ rZeroHeight z.1) : |stageDisplacement z| < 1 := by
  have h := thm_stageDisplacement_abs_lt z
  have hπ : 1 < Real.pi := by linarith [Real.pi_gt_three]
  have hden : 1 < Real.pi * rZeroHeight z.1 := by nlinarith
  calc |stageDisplacement z| < 1 / (Real.pi * rZeroHeight z.1) := h
    _ < 1 := by rw [div_lt_one (by linarith)]; exact hden

/-- Le déplacement miroir n'est jamais le quantum d'étage (`T ≥ 1`). -/
theorem thm_stageDisplacement_ne_one (z : TUpperNonTrivialZetaZero)
    (hT : 1 ≤ rZeroHeight z.1) : stageDisplacement z ≠ 1 := by
  intro h
  have := thm_stageDisplacement_abs_lt_one z hT
  rw [h] at this
  simp at this

/-- Décalage logarithmique du contact `C⁺` au miroir : `log C⁺(z*,k) − log C⁺(z,k) = Δ`. -/
theorem thm_mirror_contactPlus_shift (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    Real.log (contactPlusAt (zUpperMirrorZero z) k) - Real.log (contactPlusAt z k) =
      mirrorPhaseDisplacement z :=
  thm_mirrorPhaseDisplacement_eq_contactShift z (k + 1)

/-- Le contact miroir `C⁺(z*,k)` lu sur la règle de `z` : étage `k` pour `β ≤ 1/2`
(`Δ ≤ 0`, `T ≥ 1`). -/
theorem thm_towerStageOf_mirror_contact_le (z : TUpperNonTrivialZetaZero)
    (hT : 1 ≤ rZeroHeight z.1) (hβ : rZeroRadialPosition z.1 ≤ 1 / 2) (k : ℤ) :
    towerStageOf z (contactPlusAt (zUpperMirrorZero z) k) = k := by
  have hΔle : mirrorPhaseDisplacement z ≤ 0 := by
    rcases lt_or_eq_of_le hβ with h | h
    · exact le_of_lt ((thm_mirrorPhaseDisplacement_neg_iff z).mpr h)
    · unfold mirrorPhaseDisplacement
      rw [h]
      norm_num
  have hΔabs := thm_mirrorPhaseDisplacement_abs_lt_inv_sq z
  have hTpos := thm_trueMember_height_positive z
  have hq : 1 / rZeroHeight z.1 ^ 2 ≤ stageQuantum z := by
    unfold stageQuantum
    rw [div_le_div_iff₀ (by positivity) hTpos]
    nlinarith [Real.pi_gt_three]
  have hshift := thm_mirror_contactPlus_shift z k
  have hstep := thm_stageQuantum_eq_logStep z k
  have hpos := thm_contactPlusAt_positive (zUpperMirrorZero z) k
  refine (thm_towerStageOf_unique z hpos k ?_ ?_).symm
  · rw [← Real.log_lt_log_iff (thm_contactMinusAt_positive z k) hpos]
    have := abs_lt.mp hΔabs
    linarith
  · rw [← Real.log_le_log_iff hpos (thm_contactPlusAt_positive z k)]
    linarith

/-- Le contact miroir `C⁺(z*,k)` lu sur la règle de `z` : étage `k+1` pour `β > 1/2`
(`Δ > 0`, `T ≥ 1`). Jamais `k+2`. -/
theorem thm_towerStageOf_mirror_contact_gt (z : TUpperNonTrivialZetaZero)
    (hT : 1 ≤ rZeroHeight z.1) (hβ : 1 / 2 < rZeroRadialPosition z.1) (k : ℤ) :
    towerStageOf z (contactPlusAt (zUpperMirrorZero z) k) = k + 1 := by
  have hΔpos : 0 < mirrorPhaseDisplacement z := (thm_mirrorPhaseDisplacement_pos_iff z).mpr hβ
  have hΔabs := thm_mirrorPhaseDisplacement_abs_lt_inv_sq z
  have hTpos := thm_trueMember_height_positive z
  have hq : 1 / rZeroHeight z.1 ^ 2 ≤ stageQuantum z := by
    unfold stageQuantum
    rw [div_le_div_iff₀ (by positivity) hTpos]
    nlinarith [Real.pi_gt_three]
  have hshift := thm_mirror_contactPlus_shift z k
  have hstep := thm_stageQuantum_eq_logStep z (k + 1)
  have hpos := thm_contactPlusAt_positive (zUpperMirrorZero z) k
  have hc : contactMinusAt z (k + 1) = contactPlusAt z k := rfl
  refine (thm_towerStageOf_unique z hpos (k + 1) ?_ ?_).symm
  · rw [hc, ← Real.log_lt_log_iff (thm_contactPlusAt_positive z k) hpos]
    linarith
  · rw [← Real.log_le_log_iff hpos (thm_contactPlusAt_positive z (k + 1))]
    rw [hc] at hstep
    have := abs_lt.mp hΔabs
    linarith

/-! ## 3. Producteur d'étage et identification -/

/-- **La règle lue au point `Occ z` est l'adresse canonique par définition.** Ce n'est pas
une identification entre une lecture géométrique et une adresse historique : c'est la même
construction. Le seul apport de `(β, T)` est la règle ; le point est l'occurrence. -/
theorem thm_towerStageOf_occurrence (z : TUpperNonTrivialZetaZero) :
    towerStageOf z (memberMZOccurrence z) = canonicalAddress z := rfl

/-- **Portée de tout producteur de point.** Pour tout `s : Zero → ℝ` (point produit par la
géométrie, un contact, un contact miroir, ou n'importe quoi d'autre), l'étage
`towerStageOf z (s z)` porte l'occurrence ssi il vaut `canonicalAddress z`. -/
theorem thm_pointProducer_carries_iff (s : TUpperNonTrivialZetaZero → ℝ)
    (z : TUpperNonTrivialZetaZero) :
    (contactMinusAt z (towerStageOf z (s z)) < memberMZOccurrence z ∧
        (memberMZOccurrence z : ℝ) ≤ contactPlusAt z (towerStageOf z (s z))) ↔
      towerStageOf z (s z) = canonicalAddress z :=
  thm_selector_carries_occurrence_iff (fun w => towerStageOf w (s w)) z

/-- Les points intrinsèques de la Tour propre : le contact `C⁺(z,k)` produit l'étage `k`,
donc **porte ssi `k = canonicalAddress z`** — la famille des contacts est homogène sous
`k ↦ k+1`, aucun étage n'est distingué par `(β, T)`. -/
theorem thm_contactProducer_carries_iff (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    (contactMinusAt z k < memberMZOccurrence z ∧
        (memberMZOccurrence z : ℝ) ≤ contactPlusAt z k) ↔ k = canonicalAddress z :=
  thm_selector_carries_occurrence_iff (fun _ => k) z

/-! ## 4. La cible de monotonie `g(postérieur) ≤ g(antérieur)` -/

/-- **La cible §9 est fausse sur toute vraie paire OFF** pour tout producteur soudé `g`
(contraposée de `thm_oriented_route_scope`). -/
theorem thm_stage_target_false (g : TUpperNonTrivialZetaZero → ℤ)
    (hweld : ∀ z, orientedReading z (g z) = nEdgePrimeRank (memberMZOccurrence z : ℝ))
    (z : TUpperNonTrivialZetaZero) (hOff : PIsOffCriticalLine z.1) :
    (rZeroRadialPosition z.1 < 1 / 2 → g (zUpperMirrorZero z) ≤ g z → False) ∧
      (1 / 2 < rZeroRadialPosition z.1 → g z ≤ g (zUpperMirrorZero z) → False) := by
  obtain ⟨h1, h2⟩ := thm_oriented_route_scope g hweld z hOff
  exact ⟨fun hβ hle => absurd (h1 hβ) (not_lt.mpr hle),
    fun hβ hle => absurd (h2 hβ) (not_lt.mpr hle)⟩

/-- **La cible §9 est équivalente à `β = 1/2`** pour tout producteur soudé `g` : la
démontrer, c'est démontrer que le zéro est sur la ligne critique. Ce n'est pas un lemme de
la route, c'est son terminal. -/
theorem thm_stage_target_iff_onLine (g : TUpperNonTrivialZetaZero → ℤ)
    (hweld : ∀ z, orientedReading z (g z) = nEdgePrimeRank (memberMZOccurrence z : ℝ))
    (z : TUpperNonTrivialZetaZero) :
    ((rZeroRadialPosition z.1 < 1 / 2 → g (zUpperMirrorZero z) ≤ g z) ∧
        (1 / 2 < rZeroRadialPosition z.1 → g z ≤ g (zUpperMirrorZero z))) ↔
      rZeroRadialPosition z.1 = 1 / 2 := by
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hOff
    obtain ⟨f1, f2⟩ := thm_stage_target_false g hweld z hOff
    rcases lt_or_gt_of_ne hOff with hβ | hβ
    · exact f1 hβ (h1 hβ)
    · exact f2 hβ (h2 hβ)
  · intro h
    exact ⟨fun hβ => absurd h (ne_of_lt hβ), fun hβ => absurd h (ne_of_gt hβ)⟩

/-! ## 5. Numérotation inversée du postérieur -/

/-- Lecture en numérotation inversée `k' ↦ −k'−1` (la Tour conjuguée, même famille de
contacts numérotée à rebours). -/
noncomputable def reversedReading (z : TUpperNonTrivialZetaZero) (k' : ℤ) : ℕ :=
  orientedReading z (-k' - 1)

/-- En numérotation inversée la lecture est décroissante en l'étage. -/
theorem thm_reversedReading_antitone (z : TUpperNonTrivialZetaZero) {k' l' : ℤ}
    (h : k' ≤ l') : reversedReading z l' ≤ reversedReading z k' :=
  thm_orientedReading_mono z (by omega)

/-- **Soudure avec le postérieur numéroté à rebours** : `False` sous la relation d'étages
`−j'−1 ≤ k`. Le sens de numérotation renomme le résidu (`j' ≥ −k−1` au lieu de `j ≤ k`),
il ne le supprime pas. -/
theorem thm_reversed_numbering_weld_false (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1) {j' k : ℤ} (hjk : -j' - 1 ≤ k)
    (hwz : rZeroRadialPosition z.1 < 1 / 2 →
      orientedReading z k = nEdgePrimeRank (memberMZOccurrence z : ℝ) ∧
      reversedReading (zUpperMirrorZero z) j' =
        nEdgePrimeRank (memberMZOccurrence (zUpperMirrorZero z) : ℝ))
    (hwz' : 1 / 2 < rZeroRadialPosition z.1 →
      reversedReading z j' = nEdgePrimeRank (memberMZOccurrence z : ℝ) ∧
      orientedReading (zUpperMirrorZero z) k =
        nEdgePrimeRank (memberMZOccurrence (zUpperMirrorZero z) : ℝ)) : False :=
  thm_off_mirror_weld_false z hOff hjk hwz hwz'

/-- Portée en numérotation inversée : pour tout `g` soudé, OFF force `−g'(postérieur) − 1`
strictement au-delà de `g(antérieur)`, où `g'` est la numérotation à rebours. -/
theorem thm_reversed_numbering_route_scope (g : TUpperNonTrivialZetaZero → ℤ)
    (hweld : ∀ z, orientedReading z (g z) = nEdgePrimeRank (memberMZOccurrence z : ℝ))
    (z : TUpperNonTrivialZetaZero) (hOff : PIsOffCriticalLine z.1) :
    (rZeroRadialPosition z.1 < 1 / 2 → g z < -(-g (zUpperMirrorZero z) - 1) - 1) ∧
      (1 / 2 < rZeroRadialPosition z.1 → g (zUpperMirrorZero z) < -(-g z - 1) - 1) := by
  obtain ⟨h1, h2⟩ := thm_oriented_route_scope g hweld z hOff
  exact ⟨fun hβ => by have := h1 hβ; omega, fun hβ => by have := h2 hβ; omega⟩

end RHV5Fresh
