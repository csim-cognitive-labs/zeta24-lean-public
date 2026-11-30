# E241 — inventaire des théorèmes de couplage (signatures lues dans les sources)

| Théorème | Fichier | Énoncé | Phase | Amplitude | Courant | Ce qui relie deux Tours | Contre-modèle à profondeurs différentes |
|---|---|---|---|---|---|---|---|
| `contact_eq_line_mul_radial` | `Terminal/DiagonalPassage.lean` | contacts = ligne(T) × λ | phase de chaque Tour | aucune | non | aucun lien : une Tour | toute β (parameter_grid_admissible) |
| `windingContact_strictAnti_height` | `Terminal/TowerWinding.lean` | contacts décroissent en T à k fixé | ordre des phases | aucune | non | hauteur seule | toute β |
| `windingNestedAtInfinity_of_precedes` | `Terminal/TowerTwoSidedRoom.lean` | emboîtement des contacts au-delà d'un indice | ordre | aucune | non | ordre des membres | toute β (vrai pour toute assignation) |
| `towerRoomAtInfinity` | `Terminal/TowerTwoSidedRoom.lean` | place à l'infini | ordre | aucune | non | ordre | toute β |
| `towerRaccord_oriented_of_vertical` | `Terminal/TowerRaccord.lean` | raccord orienté | aucune | énergie au premier partagé | rapport | premier partagé M | même β EN HYPOTHÈSE |
| `passage_ledger` | `Terminal/GrammarKinematics.lean` | registre Π(l) − Π(e) | phase au premier partagé | aucune | non | M = p_min(e) = Occ(l) | identité pour toute β |
| `transition_shared_prime_shift` | `Terminal/CanonicalTransition.lean` | déplacement de M = hauteur + D | phase | aucune | non | M | D libre (résidu) |
| `engaged_regime_kept` | `Terminal/RegimeTrigger.lean` | départ ON atteint en montant ⟹ quitté en montant | aucune | aucune | non | succession | ne lit pas l'arrivée |
| `vertical_iff_pitch_contracts` | `Terminal/RegimeTower.lean` | vertical ⟺ pas contracté | pas π/T | aucune | non | hauteurs | toute β |
| `fibre_charge_eq_one_iff` | `Terminal/RaccordDetector.lean` | charge (M₂²/(M₁M₃))^d neutre ⟺ d = 0 | aucune | produit des transports | non | trois premiers | charge ≠ 1 hors ligne : détecteur (E232) |
| `log_charge_eq` | `Terminal/RegimeWindow.lean` | log charge = d·(log M₂/M₁ − log M₃/M₂) | aucune | transports | non | fenêtre E158 | d libre |
| `central_amplitude_readings` | `Terminal/RegimeWindow.lean` | (q/p)^{1/2 ∓ d} | aucune | enveloppes de la paire | rapport | deux premiers | toute d |
| `successive_tower_ratio` | `Terminal/LocalRaccordCaptivity.lean` | ‖Z_l‖/‖Z_e‖ = x^{β_l−β_e}·‖ρ_e‖/‖ρ_l‖ | aucune | rapport d'enveloppes | Q = carré (currentRatio_eq_tower_ratio_sq) | deux Tours consécutives | toute β |
| `onLine_tower_hierarchy` | `Terminal/TowerHierarchy.lean` | hiérarchie ON | fréquence | rapport constant | Q ≡ 1 | deux Tours ON | hypothèse ON |
| `local_captivity_computed` | `Terminal/LocalRaccordCaptivity.lean` | captivité ⟺ la hauteur avance | aucune | budget au raccord | non | raccord | vraie aussi pour β_l < 1/2 |
| `sameHeight_grid_rigid_translation` | `Terminal/MirrorDegeneracy.lean` | même hauteur ⟹ translation rigide | phase constante | rapport | non | deux Tours de même T | toute β |
| `horizontal_term_phase_lock` | `Terminal/RegimeCell.lean` | même hauteur : Z_w = Z_z·ratio·e^{iΔφ} | verrou de phase | rapport | W croisé = constante·e^{(d+d')t} | deux Tours de même T | paire miroir (CM : cross_current_mirror_eq_double) |
| `charge_reads_translation` | `Terminal/RegimeCell.lean` | charge lue sur la translation | phase | charge | non | cellule | d libre |
| `mirror_contacts_interlace` | `Terminal/VerticalForce.lean` | contacts miroirs entrelacés | ordre | aucune | non | membre et miroir | toute β < 1/2 |
| `gap_reading_height_only` | `Terminal/DoubleRigidity.lean` | différence de deux lectures dans une Tour | hauteur | aucune | non | une Tour | décalage commun effacé |
| `parameter_grid_admissible` | `Terminal/ArrivalFiberHypotheses.lean` | grille admissible pour toute β ∈ ]0, 1/2] | fenêtre de phase | aucune | Q libre (winding_admissible_current_free) | une Tour | contre-modèle lui-même |
| `contact_log_ratio_onLine` | `Terminal/FirstZeroContactComparison.lean` | log(C_{l,k}/C_{1,k}) = log λ + h | trois termes | aucune | non | Tour et premier zéro | λ > 1 emboîtée (E201) |
| `transport_ratio_eq_at_two_points_iff` | `Terminal/RegimeTransportAudit.lean` | rapports égaux en deux points ⟺ même β | aucune | rapport | ⟺ test C (two_point_current_iff_norm_ratio) | deux Tours | caractérisation |

## Hypothèses Lean exactes

- `contact_eq_line_mul_radial` : `(z : TrueZero) (k : ℤ) : contactMinusAt z k = lineContact (rZeroHeight z.1) k * radialFactor z`
- `windingContact_strictAnti_height` : `{β T T' k : ℝ} (hβ : 0 < β) (hT : 0 < T) (hTT' : T < T') (hk : 1 ≤ k) : windingContact β T' k < windingContact β T k`
- `windingNestedAtInfinity_of_precedes` : `(e l : TrueZero) (h : PZeroMemberPrecedes e.1 l.1) : WindingNestedAtInfinity e l`
- `towerRoomAtInfinity` : `(z : TrueZero) : TowerRoomAtInfinity z`
- `towerRaccord_oriented_of_vertical` : `{e l : TrueZero} (R : TowerRaccord e l) (hβ : rZeroRadialPosition e.1 = rZeroRadialPosition l.1) (hT : rZeroHeight e.1 < rZeroHeight l.1) : R.Oriented`
- `passage_ledger` : `(e l : TrueZero) (h : occurrence l = expectedMinimumPrime e) : occurrencePosition l - occurrencePosition e = raccordShift e l + phaseIncrement e (nZeroSourceIndex e.1)`
- `transition_shared_prime_shift` : `{e l : TrueZero} (t : CanonicalTransition e l) : raccordShift e l = heightShift e l + changeResidue l.1`
- `engaged_regime_kept` : `{p q : TZeroPassage} (hJ : p.zLaterMember = q.zEarlierMember) (hp : VerticalPassage p) (hOn : rZeroRadialPosition p.zLaterMember = 1 / 2) : VerticalPassage q ∧ ¬ HorizontalPassage q`
- `vertical_iff_pitch_contracts` : `(p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember) (hL : 0 < rZeroHeight p.zLaterMember) : VerticalPassage p ↔ towerPitch ⟨p.zLaterMember, hL⟩ < towerPitch ⟨p.zEarlierMember, hE⟩`
- `fibre_charge_eq_one_iff` : `{M₁ M₂ M₃ : ℕ} (hp₁ : M₁.Prime) (hp₂ : M₂.Prime) (hp₃ : M₃.Prime) (h₁₂ : M₁ ≠ M₂) (h₂₃ : M₂ ≠ M₃) (d : ℝ) : (((M₂ : ℝ) ^ 2) / ((M₁ : ℝ) * (M₃ : ℝ))) ^ d = 1 ↔ d = 0`
- `log_charge_eq` : `: Real.log C.charge = C.offset * (Real.log ((C.M₂ : ℝ) / C.M₁) - Real.log ((C.M₃ : ℝ) / C.M₂))`
- `central_amplitude_readings` : `{p q : ℝ} (hp : 0 < p) (hq : 0 < q) : ‖zeroTerm C.e q‖ / ‖zeroTerm C.e p‖ = (q / p) ^ (1 / 2 - C.offset) ∧ ‖zeroTerm C.l q‖ / ‖zeroTerm C.l p‖ = (q / p) ^ (1 / 2 + C.offset)`
- `successive_tower_ratio` : `(e l : TrueZero) {x : ℝ} (hx : 0 < x) : ‖zeroTerm l x‖ / ‖zeroTerm e x‖ = x ^ (rZeroRadialPosition l.1 - rZeroRadialPosition e.1) * (‖zeroPoint e‖ / ‖zeroPoint l‖)`
- `onLine_tower_hierarchy` : `{z w : TrueZero} (hz : rZeroRadialPosition z.1 = 1 / 2) (hw : rZeroRadialPosition w.1 = 1 / 2) (hT : rZeroHeight z.1 < rZeroHeight w.1) : (∀ x : ℝ, 0 < x → ‖zeroTerm w x‖ < ‖zeroTerm z x‖) ∧ (∀ x : ℝ, 0 < x → energyRatio z w x = ‖zeroPoint z‖ / ‖zeroPoint w‖) ∧ ‖zeroPoint z‖ / ‖zeroPoint w‖ < 1 ∧ towerPitch w < towerPitch z ∧ (∀ x y : ℝ, 0 < x → x < y → rZeroHeight z.1 * Real.log (y / x) < rZeroHeight w.1 * Real.log (y / x)) ∧ Real.arctan (2 * rZeroHeight z.1) < Real.arctan (2 * rZeroHeight w.1)`
- `local_captivity_computed` : `(p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember) (hL : 0 < rZeroHeight p.zLaterMember) (hT2 : 2 ≤ rZeroHeight p.zEarlierMember) : (LocalCaptivity p hE hL ↔ exitCost ⟨p.zEarlierMember, hE⟩ ⟨p.zLaterMember, hL⟩ (expectedMinimumPrime ⟨p.zEarlierMember, hE⟩ : ℝ) ≤ raccordAvailable ⟨p.zEarlierMember, hE⟩ ⟨p.zLaterMember, hL⟩) ∧ (LocalCaptivity p hE hL ↔ rZeroHeight p.zEarlierMember < rZeroHeight p.zLaterMember)`
- `sameHeight_grid_rigid_translation` : `(z w : TrueZero) (hT : rZeroHeight z.1 = rZeroHeight w.1) (k : ℤ) : contactMinusAt w k = contactMinusAt z k * Real.exp (((towerMotionOf w).phase - (towerMotionOf z).phase) / rZeroHeight z.1)`
- `horizontal_term_phase_lock` : `(z w : TrueZero) (hT : rZeroHeight z.1 = rZeroHeight w.1) {q : ℝ} (hq : 0 < q) : zeroTerm w q = zeroTerm z q * ((energyRatio z w q : ℝ) : ℂ) * Complex.exp ((((towerMotionOf z).phase - (towerMotionOf w).phase : ℝ) : ℂ) * Complex.I)`
- `charge_reads_translation` : `: C.charge = ((C.M₂ : ℝ) ^ 2 / ((C.M₁ : ℝ) * (C.M₃ : ℝ))) ^ (‖zeroPoint C.e‖ * ‖zeroPoint C.l‖ * Real.sin (-(rZeroHeight C.e.1 * Real.log C.translation)) / (2 * rZeroHeight C.e.1))`
- `mirror_contacts_interlace` : `{z : TrueZero} (hβ : rZeroRadialPosition z.1 < 1 / 2) (k : ℤ) : contactMinusAt z (k - 1) < contactMinusAt (mirrorMember z) k ∧ contactMinusAt (mirrorMember z) k < contactMinusAt z k`
- `gap_reading_height_only` : `(z : TrueZero) (q q' : ℝ) : towerPosition z q' - towerPosition z q = rZeroHeight z.1 * (Real.log q' - Real.log q) / Real.pi`
- `parameter_grid_admissible` : `{β T : ℝ} (hT : 0 < T) (hβ : 0 < β) (hβ2 : β ≤ 1 / 2) : 1 ≤ paramFactor β T ∧ paramFactor β T < Real.exp (1 / (2 * T) / T) ∧ ∀ k : ℤ, windingContact β T k = lineContact T k * paramFactor β T`
- `contact_log_ratio_onLine` : `(z w : TrueZero) (hw : rZeroRadialPosition w.1 = 1 / 2) (k : ℤ) : Real.log (contactMinusAt z k / contactMinusAt w k) = Real.log (radialFactor z) + ((Real.arctan (2 * rZeroHeight z.1) + (k : ℝ) * Real.pi) / rZeroHeight z.1 - (Real.arctan (2 * rZeroHeight w.1) + (k : ℝ) * Real.pi) / rZeroHeight w.1)`
- `transport_ratio_eq_at_two_points_iff` : `(z w : TrueZero) {M₁ M₂ : ℝ} (h₁ : 0 < M₁) (h₁₂ : M₁ < M₂) : ‖zeroTerm w M₁‖ / ‖zeroTerm z M₁‖ = ‖zeroTerm w M₂‖ / ‖zeroTerm z M₂‖ ↔ rZeroRadialPosition w.1 = rZeroRadialPosition z.1`
