/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.CompleteStateCirculation

/-!
# Tour 22 — entrelacement premiers↔zéros sur les fenêtres du programme

Ce module promeut le pont bidirectionnel premiers↔zéros du statut de MESURE
certifiée (corr 0.93 deux sens, γ₁…γ₁₀ à l'aveugle, amplitudes `2/|ρ|` < 1 %,
phases ≤ 0.05 rad, Rounds 5/6/9) au statut d'IDENTITÉS prouvées sur les
fenêtres du programme (`docs/Strategie_Fondatrice_Recherche_RH.md`, §32).

Leçon du Round 9A respectée : l'entrelacement est prouvé MODE PAR MODE sur les
fenêtres (chaque mode de zéro porte sa propre valeur propre d'échelle) ; la
somme spectrale n'est PAS un vecteur propre de l'action d'échelle et AUCUN
théorème « plein opérateur » n'est déclaré.

Contenu :

1. **Fenêtres du programme et identité fenêtrée exacte.** L'appariement
   fenêtré discret `W(w,c,v,F,U) = Σ_{i∈w} c_i·F(U+v_i)` (les instruments
   numériques des Rounds 5/6 sont exactement de cette forme). Théorèmes réels :
   additivité en `F` (`windowedPairing_add`), additivité de fenêtre
   (`windowedPairing_window_union`), et le RESTE DÉFINI PAR L'ÉGALITÉ
   (`windowRemainder`, `windowed_identity_exact`) — la décomposition
   `W_T = Σ_ρ c_ρ e^{(ρ−½)U} + 𝓡` est une définition honnête de `𝓡`, et tout
   le contenu est dans la borne de `𝓡` (formule explicite quantitative,
   l'unique `EXTERNAL_INPUT` admis, JAMAIS un axiome).

2. **Entrelacement mode par mode sur les fenêtres.**
   `windowed_mode_scale_intertwining` : pour tout mode de zéro
   `f_ρ(u) = A·e^{(ρ−½)u}` et TOUTE fenêtre du programme,
   `W(f_ρ)(U+a) = e^{(ρ−½)a}·W(f_ρ)(U)` — généralise
   `zero_mode_scale_eigenvalue` aux fenêtres. La somme spectrale finie suit
   mode par mode (`spectral_sum_scale_action_modewise`), SANS valeur propre
   commune.

3. **Chaîne de transport machine-vérifiée (conditionnelle, hypothèses
   EXPLICITES).** `subexponential_mode_forces_re_le_half` : un mode de zéro
   sous-exponentiel force `Re ρ ≤ ½`. Puis
   `RH_from_windowed_identity_and_remainder_bound` : si pour chaque zéro la
   composante fenêtrée se décompose en mode + reste (`hdecomp`, l'extraction
   certifiée numériquement), si le canal fenêtré est sous-exponentiel
   (`hWT` = LEMMA-T-SPECTRAL-RIGIDITY, OUVERTE, force RH) et le reste aussi
   (`hR` = formule explicite quantitative, `EXTERNAL_INPUT`), alors avec la
   symétrie fonctionnelle tout zéro vérifie `Re ρ = ½`. CHAQUE hypothèse est
   un paramètre ; RIEN ici ne prouve RH.

4. **Entrelacement avec les quatre transformations.**
   `classed_path_sum_partition` : sur TOUTE fenêtre de chemin `[a, b)`, la
   décomposition par classes du Tour 19 recompose exactement la variation de
   `T` — la partition par transformations commute avec toute translation de
   fenêtre (`classed_path_sum_translation_commute`).

`rh_claimed = false`. Aucun drapeau RH ne bouge.
-/

open Finset BigOperators

namespace RhGap

/-! ## 1. Fenêtres du programme : appariement discret exact -/

/-- Appariement fenêtré discret : `W(w,c,v,F,U) = Σ_{i∈w} c_i · F(U + v_i)`.
Les instruments des Rounds 5/6 (fenêtre de Hann échantillonnée, phase
`e^{−iτv}` absorbée dans `c`) sont exactement de cette forme. -/
noncomputable def windowedPairing {ι : Type*} (w : Finset ι) (c : ι → ℂ)
    (v : ι → ℝ) (F : ℝ → ℂ) (U : ℝ) : ℂ :=
  ∑ i ∈ w, c i * F (U + v i)

/-- Mode de zéro d'amplitude `A` : `f_ρ(u) = A·e^{(ρ−½)u}`. -/
noncomputable def zeroMode (ρ A : ℂ) (u : ℝ) : ℂ :=
  A * Complex.exp ((ρ - ((1 / 2 : ℝ) : ℂ)) * (u : ℂ))

/-- **Linéarité exacte du mode en l'amplitude, additivité (Round 25-G2, M.44).**
`zeroMode` est additif en son amplitude : dépliage direct de la définition. -/
theorem zeroMode_add (ρ A B : ℂ) (U : ℝ) :
    zeroMode ρ (A + B) U = zeroMode ρ A U + zeroMode ρ B U := by
  unfold zeroMode; ring

/-- **Linéarité exacte du mode en l'amplitude, homogénéité (Round 25-G2, M.44).**
`zeroMode` commute avec la multiplication scalaire de son amplitude : dépliage direct
de la définition. -/
theorem zeroMode_smul_amplitude (ρ c A : ℂ) (U : ℝ) :
    zeroMode ρ (c * A) U = c * zeroMode ρ A U := by
  unfold zeroMode; ring

/-- **Additivité exacte en le signal (vérifié machine).** L'appariement fenêtré
est linéaire : `W(F + G) = W(F) + W(G)` sur toute fenêtre. -/
theorem windowedPairing_add {ι : Type*} (w : Finset ι) (c : ι → ℂ)
    (v : ι → ℝ) (F G : ℝ → ℂ) (U : ℝ) :
    windowedPairing w c v (fun u => F u + G u) U
      = windowedPairing w c v F U + windowedPairing w c v G U := by
  unfold windowedPairing
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Additivité exacte de fenêtre (vérifié machine).** Deux fenêtres disjointes
se recomposent sans omission ni double compte : `W_{w₁∪w₂} = W_{w₁} + W_{w₂}`. -/
theorem windowedPairing_window_union {ι : Type*} [DecidableEq ι]
    (w₁ w₂ : Finset ι) (hdisj : Disjoint w₁ w₂) (c : ι → ℂ)
    (v : ι → ℝ) (F : ℝ → ℂ) (U : ℝ) :
    windowedPairing (w₁ ∪ w₂) c v F U
      = windowedPairing w₁ c v F U + windowedPairing w₂ c v F U := by
  unfold windowedPairing
  exact Finset.sum_union hdisj

/-- Reste fenêtré : DÉFINI par l'égalité `𝓡 = W_T − S`. Toute la profondeur
analytique vit dans la BORNE de `𝓡` (formule explicite quantitative,
`EXTERNAL_INPUT`), jamais dans cette définition. -/
noncomputable def windowRemainder (WT S : ℝ → ℂ) (U : ℝ) : ℂ :=
  WT U - S U

/-- **Identité fenêtrée exacte (vérifié machine, DÉFINITIONNELLE — déclarée
comme telle).** `W_T(U) = S(U) + 𝓡(U)` où `𝓡` est défini par cette égalité.
Ce théorème n'a AUCUN contenu analytique : il fixe honnêtement l'objet dont la
borne est l'unique entrée externe admise au Tour 22. -/
theorem windowed_identity_exact (WT S : ℝ → ℂ) (U : ℝ) :
    WT U = S U + windowRemainder WT S U := by
  unfold windowRemainder; ring

/-! ## 2. Entrelacement mode par mode sur les fenêtres -/

/-- **Entrelacement mode par mode sur les fenêtres du programme (Tour 22,
vérifié machine).** Pour tout mode de zéro et TOUTE fenêtre `(w, c, v)`,
l'action d'échelle `U ↦ U + a` sort de l'appariement avec la valeur propre
EXACTE du mode : `W(f_ρ)(U+a) = e^{(ρ−½)a}·W(f_ρ)(U)`. C'est la
généralisation de `zero_mode_scale_eigenvalue` (mode nu) aux fenêtres
log-translatées de l'instrument certifié. -/
theorem windowed_mode_scale_intertwining {ι : Type*} (w : Finset ι)
    (c : ι → ℂ) (v : ι → ℝ) (ρ A : ℂ) (U a : ℝ) :
    windowedPairing w c v (zeroMode ρ A) (U + a)
      = Complex.exp ((ρ - ((1 / 2 : ℝ) : ℂ)) * (a : ℂ))
        * windowedPairing w c v (zeroMode ρ A) U := by
  unfold windowedPairing zeroMode
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcast : (((U + a + v i : ℝ)) : ℂ) = ((a : ℝ) : ℂ) + (((U + v i : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hcast, mul_add, Complex.exp_add]
  ring

/-- **Action d'échelle sur la somme spectrale finie : MODE PAR MODE UNIQUEMENT
(Tour 22, vérifié machine).** Pour un ensemble fini de zéros `Z` d'amplitudes
`A ρ`, `S(U+a) = Σ_{ρ∈Z} e^{(ρ−½)a}·W(f_ρ)(U)` : chaque mode porte SA valeur
propre. AUCUNE valeur propre commune n'existe ni n'est déclarée pour la somme
(leçon Round 9A : pas de théorème « plein opérateur »). -/
theorem spectral_sum_scale_action_modewise {ι : Type*} (w : Finset ι)
    (c : ι → ℂ) (v : ι → ℝ) (Z : Finset ℂ) (A : ℂ → ℂ) (U a : ℝ) :
    ∑ ρ ∈ Z, windowedPairing w c v (zeroMode ρ (A ρ)) (U + a)
      = ∑ ρ ∈ Z, Complex.exp ((ρ - ((1 / 2 : ℝ) : ℂ)) * (a : ℂ))
          * windowedPairing w c v (zeroMode ρ (A ρ)) U :=
  Finset.sum_congr rfl fun ρ _ => windowed_mode_scale_intertwining w c v ρ (A ρ) U a

/-! ## 3. Chaîne de transport machine-vérifiée (hypothèses explicites) -/

/-- **Norme exacte d'un mode de zéro (vérifié machine).**
`‖f_ρ(U)‖ = ‖A‖·e^{(Re ρ − ½)U}`. -/
theorem zeroMode_norm (ρ A : ℂ) (U : ℝ) :
    ‖zeroMode ρ A U‖ = ‖A‖ * Real.exp ((ρ.re - 1 / 2) * U) := by
  unfold zeroMode
  rw [norm_mul, Complex.norm_exp]
  congr 2
  rw [Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
  ring

/-- **Un mode de zéro sous-exponentiel force `Re ρ ≤ ½` (Tour 22, vérifié
machine).** Si `A ≠ 0` et `U ↦ ‖f_ρ(U)‖` est sous-exponentielle, alors
`Re ρ ≤ ½`. C'est le maillon quantitatif : toute borne sous-exponentielle
transportée sur un mode individuel exclut `|λ_ρ(a)| > 1`. -/
theorem subexponential_mode_forces_re_le_half (ρ A : ℂ) (hA : A ≠ 0)
    (hsub : Subexponential (fun U => ‖zeroMode ρ A U‖)) :
    ρ.re ≤ 1 / 2 := by
  by_contra hgt
  push_neg at hgt
  set b : ℝ := ρ.re - 1 / 2 with hb
  have hbpos : 0 < b := by rw [hb]; linarith
  have hAn : 0 < ‖A‖ := norm_pos_iff.mpr hA
  obtain ⟨C, hC, hbound⟩ := hsub (b / 2) (by linarith)
  -- choisir U assez grand pour contredire la borne
  set U : ℝ := max 0 ((Real.log (C / ‖A‖) + 1) / (b / 2)) with hU
  have hU0 : 0 ≤ U := le_max_left _ _
  have hUb : (Real.log (C / ‖A‖) + 1) / (b / 2) ≤ U := le_max_right _ _
  have hkey' := hbound U hU0
  have hkey : ‖A‖ * Real.exp (b * U) ≤ C * Real.exp (b / 2 * U) := by
    have hnorm := zeroMode_norm ρ A U
    rw [← hb] at hnorm
    simpa [hnorm] using hkey'
  -- ‖A‖ e^{bU} ≤ C e^{(b/2)U}  ⟹  ‖A‖ e^{(b/2)U} ≤ C
  have hsplit : Real.exp (b * U) = Real.exp ((b / 2) * U) * Real.exp ((b / 2) * U) := by
    rw [← Real.exp_add]; congr 1; ring
  have hb2exp : 0 < Real.exp ((b / 2) * U) := Real.exp_pos _
  have hle : ‖A‖ * Real.exp ((b / 2) * U) ≤ C := by
    have h1 : ‖A‖ * (Real.exp ((b / 2) * U) * Real.exp ((b / 2) * U))
        ≤ C * Real.exp ((b / 2) * U) := by
      calc ‖A‖ * (Real.exp ((b / 2) * U) * Real.exp ((b / 2) * U))
          = ‖A‖ * Real.exp (b * U) := by rw [hsplit]
        _ ≤ C * Real.exp (b / 2 * U) := hkey
        _ = C * Real.exp ((b / 2) * U) := by ring_nf
    have h2 : ‖A‖ * Real.exp ((b / 2) * U) * Real.exp ((b / 2) * U)
        ≤ C * Real.exp ((b / 2) * U) := by
      calc ‖A‖ * Real.exp ((b / 2) * U) * Real.exp ((b / 2) * U)
          = ‖A‖ * (Real.exp ((b / 2) * U) * Real.exp ((b / 2) * U)) := by ring
        _ ≤ C * Real.exp ((b / 2) * U) := h1
    exact le_of_mul_le_mul_right h2 hb2exp
  -- mais (b/2)·U ≥ log(C/‖A‖) + 1  ⟹  ‖A‖ e^{(b/2)U} ≥ e·C > C
  have hb2 : 0 < b / 2 := by linarith
  have hgeU : Real.log (C / ‖A‖) + 1 ≤ (b / 2) * U := by
    have := (div_le_iff₀ hb2).mp hUb
    linarith [this]
  have hCA : 0 < C / ‖A‖ := div_pos hC hAn
  have hexp_ge : Real.exp (Real.log (C / ‖A‖) + 1) ≤ Real.exp ((b / 2) * U) :=
    Real.exp_le_exp.mpr hgeU
  rw [Real.exp_add, Real.exp_log hCA] at hexp_ge
  have hgt2 : C < ‖A‖ * Real.exp ((b / 2) * U) := by
    have he1 : (1 : ℝ) < Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have hCApos : 0 < C / ‖A‖ * Real.exp 1 := by positivity
    have hCe : C < C * Real.exp 1 := by nlinarith
    calc C < C * Real.exp 1 := hCe
      _ = ‖A‖ * (C / ‖A‖ * Real.exp 1) := by field_simp
      _ ≤ ‖A‖ * Real.exp ((b / 2) * U) := by
          exact mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hAn)
  linarith

/-- **CHAÎNE DE TRANSPORT COMPLÈTE (Tour 22, vérifié machine, CONDITIONNELLE —
chaque hypothèse est un PARAMÈTRE explicite).** Soit `Z` un ensemble de zéros
stable par symétrie fonctionnelle. Si pour chaque `ρ ∈ Z` : (`hdecomp`) la
composante fenêtrée `WT ρ` se décompose en mode + reste — l'extraction
certifiée numériquement par l'instrument des Rounds 5/6 ; (`hA`) l'amplitude
du mode est non nulle — mesurée `2/|ρ|` à < 1 % ; (`hWT`) le canal fenêtré est
sous-exponentiel — c'est LEMMA-T-SPECTRAL-RIGIDITY, OUVERTE, de force RH ;
(`hR`) le reste est sous-exponentiel — c'est la formule explicite quantitative,
l'unique `EXTERNAL_INPUT` admis au Tour 22 ; ALORS tout zéro de `Z` vérifie
`Re ρ = ½`. RIEN ici ne prouve RH : le théorème IDENTIFIE la frontière et
transporte toute borne future de `W_T` jusqu'à la ligne critique. -/
theorem RH_from_windowed_identity_and_remainder_bound
    (Z : Set ℂ) (WT : ℂ → ℝ → ℂ) (A : ℂ → ℂ) (R : ℂ → ℝ → ℂ)
    (hsym : ∀ ρ ∈ Z, (1 - ρ) ∈ Z)
    (hA : ∀ ρ ∈ Z, A ρ ≠ 0)
    (hdecomp : ∀ ρ ∈ Z, ∀ U : ℝ, WT ρ U = zeroMode ρ (A ρ) U + R ρ U)
    (hWT : ∀ ρ ∈ Z, Subexponential (fun U => ‖WT ρ U‖))
    (hR : ∀ ρ ∈ Z, Subexponential (fun U => ‖R ρ U‖)) :
    ∀ ρ ∈ Z, ρ.re = 1 / 2 := by
  apply functional_symmetry_forces_exact_half Z hsym
  intro ρ hρ
  have hmode_sub : Subexponential (fun U => ‖zeroMode ρ (A ρ) U‖) := by
    apply subexponential_of_subexponential_additive_correction
      (fun U => ‖zeroMode ρ (A ρ) U‖)
      (fun U => ‖WT ρ U‖) (fun U => ‖R ρ U‖) (hWT ρ hρ) (hR ρ hρ)
    intro U _
    have hdec := hdecomp ρ hρ U
    have hzm : zeroMode ρ (A ρ) U = WT ρ U - R ρ U := by rw [hdec]; ring
    calc ‖zeroMode ρ (A ρ) U‖ = ‖WT ρ U - R ρ U‖ := by rw [hzm]
      _ ≤ ‖WT ρ U‖ + ‖R ρ U‖ := norm_sub_le _ _
  exact subexponential_mode_forces_re_le_half ρ (A ρ) (hA ρ hρ) hmode_sub

/-! ## 4. Entrelacement avec les quatre transformations -/

/-- **La décomposition par classes commute avec toute fenêtre de chemin
(Tour 22, vérifié machine).** Sur toute fenêtre `[a, b)` (`1 ≤ a ≤ b`), les
sommes partielles classées par les trois classes primitives `{0, 2, 4}` —
projections exactes des quatre transformations (`class_projection_complete`) —
recomposent EXACTEMENT la variation du canal T :
`Σ_c Σ_{n∈[a,b), classe(n)=c} (g_n − log p_n) = T_b − T_a`.
L'action d'échelle côté premiers (translation de la fenêtre d'indices) commute
donc avec la décomposition par transformations du Tour 19. -/
theorem classed_path_sum_partition {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ c ∈ ({0, 2, 4} : Finset ℕ),
        ∑ n ∈ (Finset.Ico a b).filter (fun n => gnat n % 6 = c),
          ((g n : ℝ) - Real.log (p n))
      = Tmode b - Tmode a := by
  rw [T_path_sum ha hab]
  apply Finset.sum_fiberwise_of_maps_to
  intro n hn
  have hn1 : 1 ≤ n := le_trans ha (Finset.mem_Ico.mp hn).1
  rcases gap_mod6_exhaustive hn1 with h | h | h <;> simp [h]

/-- **Commutation avec la translation de fenêtre (Tour 22, vérifié machine).**
La même identité vaut sur la fenêtre translatée `[a+k, b+k)` : la partition par
transformations est équivariante sous l'action d'échelle discrète côté
premiers — instance directe de `classed_path_sum_partition`, énoncée pour
rendre la commutation explicite. -/
theorem classed_path_sum_translation_commute {a b : ℕ} (k : ℕ)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ c ∈ ({0, 2, 4} : Finset ℕ),
        ∑ n ∈ (Finset.Ico (a + k) (b + k)).filter (fun n => gnat n % 6 = c),
          ((g n : ℝ) - Real.log (p n))
      = Tmode (b + k) - Tmode (a + k) :=
  classed_path_sum_partition (le_trans ha (Nat.le_add_right a k))
    (Nat.add_le_add_right hab k)

end RhGap

/-!
## Audit d'axiomes (Tour 22, Round 25-G2)
-/

#print axioms RhGap.zeroMode_add
#print axioms RhGap.zeroMode_smul_amplitude
#print axioms RhGap.windowedPairing_add
#print axioms RhGap.windowedPairing_window_union
#print axioms RhGap.windowed_identity_exact
#print axioms RhGap.windowed_mode_scale_intertwining
#print axioms RhGap.spectral_sum_scale_action_modewise
#print axioms RhGap.zeroMode_norm
#print axioms RhGap.subexponential_mode_forces_re_le_half
#print axioms RhGap.RH_from_windowed_identity_and_remainder_bound
#print axioms RhGap.classed_path_sum_partition
#print axioms RhGap.classed_path_sum_translation_commute
