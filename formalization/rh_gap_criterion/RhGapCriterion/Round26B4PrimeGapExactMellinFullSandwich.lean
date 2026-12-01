/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26B4PrimeGapExactMellinCancellation

/-!
# Tour 10AC — FULL SANDWICH : la réduction 10AB est SANS PERTE

## Étape sémantique réalisée

`SEMANTIC_PARENT = S-A` (contrôle collectif de taille, `docs/RH_STRATEGIE_SEMANTIQUE.md`
§13.2 / §14.1).

Le Tour 10AB a majoré la mesure collective par une somme finie purement arithmétique
construite sur l'histoire première seule (écarts successifs + déviation de l'histoire au
milieu de chaque écart). Cette majoration était SUFFISANTE mais non démontrée FIDÈLE :
rien n'interdisait qu'elle ait jeté l'information même que le contrôle de taille demande.

Ce module démontre qu'elle ne jette rien. La borne inférieure est relevée au numérateur
COMPLET (le terme cubique positif que la preuve 10AB calculait déjà avant de le relâcher),
puis la loi d'ordre déjà acquise sur les premiers successifs (Bertrand, `p_succ_le_two_mul`)
transporte le facteur de position en une constante UNIVERSELLE. La mesure collective et la
somme arithmétique sont alors comparables dans les DEUX sens, à facteur `4` près.

Conséquence sémantique : le contrôle de taille recherché sur la constellation entière et le
contrôle de taille de la somme arithmétique sont le MÊME problème, pas deux problèmes reliés
par une implication. Aucune information de l'histoire première n'a été perdue par la
réduction 10AB.

## Ce que ce module ne prouve PAS

Aucune des deux propriétés de sous-exponentialité n'est démontrée. L'équivalence compilée
ici est une équivalence entre deux énoncés ouverts. Elle NE FERME PAS le verrou
`PrimeGapExactMellinSubexponential` : elle certifie que l'attaquer sur la somme arithmétique
est exactement équivalent à l'attaquer sur la mesure collective (garde `CLAUDE.md` §14.5 :
accepter une hypothèse dans un contexte ne démontre l'existence d'aucun témoin).

## Résultats

* `primeGapExactMellinTerm_full_lower_bound` — minoration à numérateur COMPLET.
* `primeGapExactMellinTerm_full_sandwich` — même numérateur des deux côtés, seul le
  dénominateur change (`p (m+1)²` contre `p m²`).
* `p_succ_le_two_mul_real` — Bertrand transporté aux réels.
* `midpoint_majorant_term_le_four_mul_primeGapExactMellinTerm` — comparaison à constante
  universelle, terme à terme.
* `midpoint_majorant_le_four_mul_primeGapExactMellinEnergy` — version collective.
* `primeGapExactMellinSubexponential_iff_midpoint_majorant` — l'ÉQUIVALENCE.
* `primeGapMidpointError_eq_residual` — (Route A2) la déviation au milieu EST le résidu
  cumulatif de l'histoire première, recentré, plus la demi-longueur de l'écart.
* `riemann_hypothesis_from_midpoint_majorant_subexponential` — recomposition terminale
  depuis la somme arithmétique seule.

`0 sorry`, `0 admit`, aucun nouvel axiome, aucune nouvelle définition.
-/

noncomputable section

namespace RhGap

open MeasureTheory

/-! ## 1. Route A1 — minoration à numérateur complet -/

/-- **MINORATION EXACTE À NUMÉRATEUR COMPLET.** Miroir strict de
`primeGapExactMellinTerm_upper_bound` : la preuve de `primeGapExactMellinTerm_lower_bound`
calculait déjà le terme cubique positif `(p(m+1) − p m)³/12` via
`cube_difference_midpoint_identity` avant de le relâcher pour obtenir une borne plus faible.
On le conserve.

Le numérateur est désormais LE MÊME des deux côtés de l'encadrement ; seul le dénominateur
diffère (`p (m+1)²` ici, `p m²` dans la majoration). Aucune hypothèse, aucun objet
nouveau. -/
theorem primeGapExactMellinTerm_full_lower_bound (m : ℕ) :
    (((p (m + 1) : ℝ) - (p m : ℝ)) * (primeGapMidpointError m) ^ 2
        + ((p (m + 1) : ℝ) - (p m : ℝ)) ^ 3 / 12) / (p (m + 1) : ℝ) ^ 2
      ≤ primeGapExactMellinTerm m := by
  set a : ℝ := (p m : ℝ) with ha
  set b : ℝ := (p (m + 1) : ℝ) with hb
  set c : ℝ := chebyshevθ (p m) with hc
  have hapos : (0 : ℝ) < a := p_pos_real m
  have hab : a < b := p_lt_p_succ_real m
  have hbpos : (0 : ℝ) < b := lt_trans hapos hab
  -- minorer l'intégrande en remplaçant `t²` par `b²` (borne supérieure de l'intervalle)
  have hmono : (∫ t in a..b, (t - c) ^ 2 / b ^ 2)
      ≤ ∫ t in a..b, (t - c) ^ 2 / t ^ 2 := by
    refine intervalIntegral.integral_mono_on hab.le ?_
      (exact_gap_integrand_intervalIntegrable m c) ?_
    · exact (((continuous_id.sub continuous_const).pow 2).div_const _).intervalIntegrable _ _
    · intro t ht
      have htpos : (0 : ℝ) < t := lt_of_lt_of_le hapos ht.1
      have ht2 : t ^ 2 ≤ b ^ 2 := by nlinarith [ht.2, htpos.le]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) ht2
  -- calcul exact de l'intégrale minorante
  have hconst : (∫ t in a..b, (t - c) ^ 2 / b ^ 2)
      = ((b - c) ^ 3 - (a - c) ^ 3) / 3 / b ^ 2 := by
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const]
    congr 1
    rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ 2) c]
    rw [integral_pow]
    ring
  rw [hconst, cube_difference_midpoint_identity] at hmono
  have hmid : ((a + b) / 2 - c) = primeGapMidpointError m := by
    unfold primeGapMidpointError
    rw [← ha, ← hb, ← hc]
  rw [hmid] at hmono
  have hbridge : (∫ t in a..b, (thetaErrorReal t) ^ 2 / t ^ 2)
      = ∫ t in a..b, (t - c) ^ 2 / t ^ 2 := thetaLocalEnergy_prime_gap_integrand_eq m
  rw [← thetaLocalEnergy_prime_gap_exact m, ← ha, ← hb, hbridge]
  exact hmono

/-- **ENCADREMENT À NUMÉRATEUR UNIQUE.** Le terme d'écart premier est encadré par la MÊME
quantité arithmétique des deux côtés ; seul le facteur de position change. -/
theorem primeGapExactMellinTerm_full_sandwich (m : ℕ) :
    (((p (m + 1) : ℝ) - (p m : ℝ)) * (primeGapMidpointError m) ^ 2
          + ((p (m + 1) : ℝ) - (p m : ℝ)) ^ 3 / 12) / (p (m + 1) : ℝ) ^ 2
        ≤ primeGapExactMellinTerm m
      ∧ primeGapExactMellinTerm m
        ≤ (((p (m + 1) : ℝ) - (p m : ℝ)) * (primeGapMidpointError m) ^ 2
            + ((p (m + 1) : ℝ) - (p m : ℝ)) ^ 3 / 12) / (p m : ℝ) ^ 2 :=
  ⟨primeGapExactMellinTerm_full_lower_bound m, primeGapExactMellinTerm_upper_bound m⟩

/-! ## 2. Route A1 — la loi d'ordre des premiers successifs universalise la constante -/

/-- Postulat de Bertrand (`p_succ_le_two_mul`, déjà acquis) transporté aux réels. -/
theorem p_succ_le_two_mul_real (m : ℕ) : (p (m + 1) : ℝ) ≤ 2 * (p m : ℝ) := by
  exact_mod_cast p_succ_le_two_mul m

/-- **COMPARAISON UNIFORME TERME À TERME.** Le majorant arithmétique 10AB est dominé par
`4 ×` le terme exact, avec une constante UNIVERSELLE — indépendante de `m`.

Mécanisme : les deux bornes de `primeGapExactMellinTerm_full_sandwich` ont le même
numérateur `N ≥ 0` ; le rapport des deux dénominateurs est `(p (m+1) / p m)²`, que la loi
d'ordre déjà démontrée sur l'histoire première (Bertrand) borne par `4`.

La constante `4` est DÉRIVÉE de `p_succ_le_two_mul`, jamais ajustée sur des données. -/
theorem midpoint_majorant_term_le_four_mul_primeGapExactMellinTerm (m : ℕ) :
    (((p (m + 1) : ℝ) - (p m : ℝ)) * (primeGapMidpointError m) ^ 2
        + ((p (m + 1) : ℝ) - (p m : ℝ)) ^ 3 / 12) / (p m : ℝ) ^ 2
      ≤ 4 * primeGapExactMellinTerm m := by
  set a : ℝ := (p m : ℝ) with ha
  set b : ℝ := (p (m + 1) : ℝ) with hb
  set N : ℝ := (b - a) * (primeGapMidpointError m) ^ 2 + (b - a) ^ 3 / 12 with hNdef
  have hapos : (0 : ℝ) < a := p_pos_real m
  have hab : a < b := p_lt_p_succ_real m
  have hbpos : (0 : ℝ) < b := lt_trans hapos hab
  have hbert : b ≤ 2 * a := p_succ_le_two_mul_real m
  have hNnonneg : (0 : ℝ) ≤ N := by
    have hg : (0 : ℝ) ≤ b - a := by linarith
    rw [hNdef]; positivity
  have hfull : N / b ^ 2 ≤ primeGapExactMellinTerm m :=
    primeGapExactMellinTerm_full_lower_bound m
  have h4 : b ^ 2 ≤ 4 * a ^ 2 := by nlinarith
  have hkey : 4 * (N / b ^ 2) - N / a ^ 2
      = N * (4 * a ^ 2 - b ^ 2) / (a ^ 2 * b ^ 2) := by
    field_simp
  have hpos : (0 : ℝ) ≤ N * (4 * a ^ 2 - b ^ 2) / (a ^ 2 * b ^ 2) :=
    div_nonneg (mul_nonneg hNnonneg (by linarith)) (by positivity)
  linarith [hkey, hpos, hfull]

/-! ## 3. Route A1 — recomposition collective : la constellation d'écarts entière -/

/-- **COMPARAISON UNIFORME COLLECTIVE.** Sur toute plage `[p m₀, p m₁]`, la somme
arithmétique majorante 10AB est elle-même dominée par `4 ×` l'énergie exacte.

Avec `primeGapExactMellinEnergy_le_midpoint_majorant` (10AB), on obtient l'encadrement
collectif complet :

```text
primeGapExactMellinEnergy m₀ m₁  ≤  majorant m₀ m₁  ≤  4 · primeGapExactMellinEnergy m₀ m₁
```

Le porteur est la plage ENTIÈRE, jamais un écart isolé. -/
theorem midpoint_majorant_le_four_mul_primeGapExactMellinEnergy (m₀ m₁ : ℕ) :
    ∑ k ∈ Finset.Ico m₀ m₁,
        ((((p (k + 1) : ℝ) - (p k : ℝ)) * (primeGapMidpointError k) ^ 2
          + ((p (k + 1) : ℝ) - (p k : ℝ)) ^ 3 / 12) / (p k : ℝ) ^ 2)
      ≤ 4 * primeGapExactMellinEnergy m₀ m₁ := by
  unfold primeGapExactMellinEnergy
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ =>
    midpoint_majorant_term_le_four_mul_primeGapExactMellinTerm k

/-- **ENCADREMENT COLLECTIF BIDIRECTIONNEL.** Réunion explicite des deux sens. -/
theorem primeGapExactMellinEnergy_midpoint_majorant_two_sided (m₀ m₁ : ℕ) :
    primeGapExactMellinEnergy m₀ m₁
        ≤ ∑ k ∈ Finset.Ico m₀ m₁,
            ((((p (k + 1) : ℝ) - (p k : ℝ)) * (primeGapMidpointError k) ^ 2
              + ((p (k + 1) : ℝ) - (p k : ℝ)) ^ 3 / 12) / (p k : ℝ) ^ 2)
      ∧ ∑ k ∈ Finset.Ico m₀ m₁,
            ((((p (k + 1) : ℝ) - (p k : ℝ)) * (primeGapMidpointError k) ^ 2
              + ((p (k + 1) : ℝ) - (p k : ℝ)) ^ 3 / 12) / (p k : ℝ) ^ 2)
        ≤ 4 * primeGapExactMellinEnergy m₀ m₁ :=
  ⟨primeGapExactMellinEnergy_le_midpoint_majorant m₀ m₁,
    midpoint_majorant_le_four_mul_primeGapExactMellinEnergy m₀ m₁⟩

/-! ## 4. Route A1 — l'équivalence de sous-exponentialité -/

/-- **LA RÉDUCTION 10AB EST SANS PERTE.** `PrimeGapExactMellinSubexponential` — le seul
énoncé ouvert des routes Lean déjà terminalisées vers `RiemannHypothesis` — est ÉQUIVALENT
à la sous-exponentialité de la somme finie purement arithmétique du Tour 10AB.

Sens `←` : c'est `primeGapExactMellinSubexponential_of_midpoint_majorant` (10AB).
Sens `→` : c'est `midpoint_majorant_le_four_mul_primeGapExactMellinEnergy`, la comparaison
uniforme obtenue ci-dessus depuis la loi d'ordre de l'histoire première.

PORTÉE — À NE PAS SUR-LIRE. Les deux membres de cette équivalence sont OUVERTS. Ce théorème
ne prouve ni l'un ni l'autre, et n'établit l'existence d'aucun témoin (garde §14.5). Il
établit exactement ceci : le passage de la mesure collective continue à la somme
arithmétique finie ne perd AUCUNE information ; attaquer l'une ou l'autre est le même
problème. -/
theorem primeGapExactMellinSubexponential_iff_midpoint_majorant :
    PrimeGapExactMellinSubexponential ↔
      (∀ ε > 0, ∃ C > 0, ∀ U ≥ 0,
        ∑ k ∈ Finset.Ico 1 ⌈2 * Real.exp U⌉₊,
            ((((p (k + 1) : ℝ) - (p k : ℝ)) * (primeGapMidpointError k) ^ 2
              + ((p (k + 1) : ℝ) - (p k : ℝ)) ^ 3 / 12) / (p k : ℝ) ^ 2)
          ≤ C * Real.exp (ε * U)) := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hb⟩ := h ε hε
    refine ⟨4 * C, by linarith, fun U hU => ?_⟩
    have h1 := midpoint_majorant_le_four_mul_primeGapExactMellinEnergy 1 ⌈2 * Real.exp U⌉₊
    have h2 := hb U hU
    nlinarith [Real.exp_pos (ε * U)]
  · exact primeGapExactMellinSubexponential_of_midpoint_majorant

/-- **RECOMPOSITION TERMINALE DEPUIS LA SOMME ARITHMÉTIQUE SEULE.** La chaîne vers
`RiemannHypothesis` part désormais d'un énoncé qui ne contient plus aucune intégrale,
aucun zéro et aucun objet spectral : uniquement les écarts de l'histoire première et la
déviation de cette histoire au milieu de chaque écart.

Théorème CONDITIONNEL. Son hypothèse n'est pas prouvée. -/
theorem riemann_hypothesis_from_midpoint_majorant_subexponential
    (h : ∀ ε > 0, ∃ C > 0, ∀ U ≥ 0,
      ∑ k ∈ Finset.Ico 1 ⌈2 * Real.exp U⌉₊,
          ((((p (k + 1) : ℝ) - (p k : ℝ)) * (primeGapMidpointError k) ^ 2
            + ((p (k + 1) : ℝ) - (p k : ℝ)) ^ 3 / 12) / (p k : ℝ) ^ 2)
        ≤ C * Real.exp (ε * U)) :
    RiemannHypothesis :=
  riemann_hypothesis_from_prime_gap_exact_mellin_subexponential
    (primeGapExactMellinSubexponential_iff_midpoint_majorant.mpr h)

/-! ## 5. Route A2 — la déviation au milieu EST le résidu cumulatif de l'histoire première

`SEMANTIC_PARENT = S-A + S-B`. La quantité isolée par 10AB (`primeGapMidpointError`) est
définie via `chebyshevθ`. Le pont exact déjà acquis (`bridge`, sous la comptabilité
d'énumération `enumeration_bookkeeping`, elle-même THÉORÈME) réécrit cette déviation dans
l'objet grammatical de l'histoire première : le résidu cumulatif `R m` sur les écarts, qui
possède déjà la décomposition exacte par familles d'écarts (`theoremC`).

C'est le raccordement que le FRONT A réclamait pour être alimenté par la grammaire. -/

/-- **IDENTITÉ MIDPOINT ↔ RÉSIDU CUMULATIF.** Sans hypothèse : `enumeration_bookkeeping`
est un théorème du dépôt.

```text
primeGapMidpointError m = R m + p 0 − log (p m) + (p (m+1) − p m)/2
```

La déviation au milieu de l'écart est donc EXACTEMENT le résidu cumulatif de gaps recentré,
augmenté de la demi-longueur de l'écart courant. Aucun objet nouveau. -/
theorem primeGapMidpointError_eq_residual (m : ℕ) :
    primeGapMidpointError m
      = R m + (p 0 : ℝ) - Real.log (p m) + ((p (m + 1) : ℝ) - (p m : ℝ)) / 2 := by
  have hb := bridge enumeration_bookkeeping m
  unfold primeGapMidpointError
  linarith

/-- Version « famille d'écarts » : en composant avec `theoremC`, la déviation au milieu
s'écrit entièrement dans la grammaire des écarts premiers — somme sur les familles `F_d`
des résidus `g n − log (p n)` — plus deux termes de bord explicites. Aucun objet nouveau ;
c'est la réécriture grammaticale du contenu du majorant 10AB. -/
theorem primeGapMidpointError_eq_gap_family_sum (m : ℕ) :
    primeGapMidpointError m
      = (∑ d ∈ (Finset.range m).image gnat,
            ∑ n ∈ (Finset.range m).filter (fun n => gnat n = d),
              ((g n : ℝ) - Real.log (p n)))
        + (p 0 : ℝ) - Real.log (p m) + ((p (m + 1) : ℝ) - (p m : ℝ)) / 2 := by
  rw [primeGapMidpointError_eq_residual m, theoremC m]

/-! ## 6. Route B2 — raccordement du verrou FRONT A au porteur collectif `Tmode`

`SEMANTIC_PARENT = S-B`. L'audit de signatures du Tour 10AC établit un fait qui n'avait
jamais été composé : l'amplitude canonique du FRONT B,

```text
aT n = (g n : ℝ) − log (p n)
```

est LITTÉRALEMENT le sommand du résidu cumulatif `R`. Or §5 vient de montrer que le contenu
arithmétique entier du verrou FRONT A est une fonction affine de `R`. Les deux fronts
portent donc sur la MÊME suite d'amplitudes.

On compile ici le raccordement explicite. Il rend le verrou FRONT A énonçable dans l'objet
`Tmode` — celui dont les incréments possèdent la décomposition conditionnée par les
transformations de la grammaire (`transformation_conditioned_increment_decomposition`), dont
l'énergie bilinéaire se partitionne par classes grammaticales
(`canonicalTEnergy_eq_sum_grammar_pair_classes`), et que le côté zéro reconstruit
(`zero_reconstructed_canonical_T_energy_eq_canonicalTEnergy`).

PORTÉE : c'est un raccordement de PORTEUR, pas une borne. Aucune majoration n'en découle. -/

/-- Le résidu cumulatif et le mode canonique diffèrent exactement du gap initial `aT 0`. -/
theorem R_eq_Tmode_add_aT_zero {m : ℕ} (hm : 1 ≤ m) : R m = Tmode m + aT 0 := by
  rw [Tmode_as_sum_from_one hm]
  have hR : R m = ∑ n ∈ Finset.range m, aT n := rfl
  rw [hR, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
  ring

/-- **RACCORDEMENT B → A.** Le contenu arithmétique du verrou FRONT A — la déviation de
l'histoire première au milieu de chaque écart — s'écrit exactement dans le porteur collectif
`Tmode` du FRONT B, à trois termes de bord explicites près.

Aucun objet nouveau. Aucune borne : c'est une identité de porteur. -/
theorem primeGapMidpointError_eq_Tmode_affine {m : ℕ} (hm : 1 ≤ m) :
    primeGapMidpointError m
      = Tmode m + aT 0 + (p 0 : ℝ) - Real.log (p m)
        + ((p (m + 1) : ℝ) - (p m : ℝ)) / 2 := by
  rw [primeGapMidpointError_eq_residual m, R_eq_Tmode_add_aT_zero hm]

end RhGap

/-!
## Audit d'axiomes — Tour 10AC
-/

#print axioms RhGap.primeGapExactMellinTerm_full_lower_bound
#print axioms RhGap.primeGapExactMellinTerm_full_sandwich
#print axioms RhGap.p_succ_le_two_mul_real
#print axioms RhGap.midpoint_majorant_term_le_four_mul_primeGapExactMellinTerm
#print axioms RhGap.midpoint_majorant_le_four_mul_primeGapExactMellinEnergy
#print axioms RhGap.primeGapExactMellinEnergy_midpoint_majorant_two_sided
#print axioms RhGap.primeGapExactMellinSubexponential_iff_midpoint_majorant
#print axioms RhGap.riemann_hypothesis_from_midpoint_majorant_subexponential
#print axioms RhGap.primeGapMidpointError_eq_residual
#print axioms RhGap.primeGapMidpointError_eq_gap_family_sum
#print axioms RhGap.R_eq_Tmode_add_aT_zero
#print axioms RhGap.primeGapMidpointError_eq_Tmode_affine
