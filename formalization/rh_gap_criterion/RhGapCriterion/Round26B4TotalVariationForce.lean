/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26B4TrueAbelVariation

/-!
# Tour 26-B4 — étape 9c : la FORCE de la variation totale, bornée PAR EN DESSOUS

## Objet sémantique réalisé (niveau 1)

Ce module réalise un seul objet du modèle de description : **la qualité de la compensation
obtenue par la ligne grammaire–voix sur un segment de l'histoire réelle** — au sens exact de
`RH_MASTER_SEMANTIQUE_SOLUTION.md` §8quater.6, qui distingue

```text
COMPENSATION FAIBLE : la ligne cesse de croître au rythme du NOMBRE de transitions,
                      mais reste au niveau de la plus forte voix du segment ;
COMPENSATION FORTE  : la ligne descend EN DESSOUS de ce niveau.
```

Seule la compensation forte peut fermer le verrou. Ce module montre que **l'opération de
sommation d'Abel de l'étape 9b ne peut, à elle seule, jamais produire une compensation forte** :
son majorant est minoré par le niveau de la voix la plus tardive du segment, à une constante
absolue près. C'est un NÉGATIF de portée exacte, pas une impossibilité de la stratégie B4.

## Contenu (niveau 2)

* (§1) `norm_nontrivialZeroResidueTerm_eq` — la norme EXACTE du terme individuel de Perron sur
  `x > 0`, sans majoration : `m(ρ)·x^(Re ρ) / (‖ρ‖·‖ρ+1‖)` ;
* (§2) `zeroPrimeStepContribution_telescope` — le télescopage exact de la suite des incréments
  sur un segment de transitions premières consécutives ;
* (§3) `totalVariation_ge_boundary` — la MINORATION de la variation totale `TV` par l'écart des
  niveaux aux deux bords du segment, puis sa forme d'échelle explicite
  `totalVariation_ge_scale_gap` ;
* (§4) `grammarVoiceRow_true_abel_majorant_lower_bound` — la conséquence : le majorant d'Abel
  compilé à l'étape 9b (`grammarVoiceRow_norm_le_true_abel`) est minoré par
  `4‖T(q_r)‖ − 2‖T(q_0)‖`, donc porte encore l'exposant `Re ρ`.

## Ce que ce module NE prouve PAS

Il ne borne PAS `TV` par en haut : la majoration analytique
`TV ≤ (‖ρ‖/Re ρ)·(1 − (q_0/q_r)^(Re ρ))·‖T(q_r)‖`, qui passerait par le théorème fondamental de
l'analyse, reste une CIBLE non compilée. Il ne prouve aucune borne `B4`, ne fixe aucune région
sans zéro, ne suppose ni `Re ρ = 1/2` ni la simplicité des zéros, et n'introduit aucun paramètre
libre ni aucune définition nouvelle : tous les objets employés sont canoniques.
-/

noncomputable section

open Complex Finset

namespace RhGap

/-! ## 1. La norme exacte du terme individuel -/

/-- **(§1)** Norme EXACTE — et non majorée — du terme individuel de Perron attaché au zéro `ρ`
en un point `x > 0`. C'est la seule écriture qui rende visible l'exposant `Re ρ` porté par la
voix ; toutes les majorations antérieures (`norm_nontrivialZeroResidueTerm_le_weighted`) le
perdent en remplaçant `x^(Re ρ)` par `x`. -/
theorem norm_nontrivialZeroResidueTerm_eq
    {x : ℝ} (hx : 0 < x) (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    ‖nontrivialZeroResidueTerm x ρ‖
      = (zetaZeroMultiplicity (ρ : ℂ) : ℝ) * x ^ (ρ : ℂ).re
          / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖) := by
  unfold nontrivialZeroResidueTerm
  rw [norm_mul, norm_neg, Complex.norm_natCast, Perron.f, norm_div, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  ring

/-- Positivité du `n`-ième premier, vue dans `ℝ` : hypothèse de base des énoncés d'échelle. -/
private theorem prime_cast_pos (k : ℕ) : (0 : ℝ) < (p k : ℝ) := by
  exact_mod_cast (p_prime k).pos

/-! ## 2. Le télescopage exact de la suite des incréments -/

/-- **(§2)** La suite des incréments `zeroPrimeStepContribution ρ n (i+1)`, `i < J`, télescope
exactement : sa somme est l'écart de la voix entre les deux bords du segment de transitions
premières. Aucune nouvelle définition ; c'est la loi de bord des checkpoints 34–35 relue sur la
plage d'indices que la sommation d'Abel de l'étape 9b fait apparaître. -/
theorem zeroPrimeStepContribution_telescope
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n J : ℕ) :
    ∑ i ∈ Finset.range J, zeroPrimeStepContribution ρ n (i + 1)
      = nontrivialZeroResidueTerm (p (n + J + 1)) ρ
        - nontrivialZeroResidueTerm (p (n + 1)) ρ := by
  have h : ∀ i : ℕ, zeroPrimeStepContribution ρ n (i + 1)
      = (fun j : ℕ => nontrivialZeroResidueTerm (p (n + j + 1)) ρ) (i + 1)
        - (fun j : ℕ => nontrivialZeroResidueTerm (p (n + j + 1)) ρ) i := by
    intro i
    unfold zeroPrimeStepContribution
    rfl
  calc ∑ i ∈ Finset.range J, zeroPrimeStepContribution ρ n (i + 1)
      = ∑ i ∈ Finset.range J,
          ((fun j : ℕ => nontrivialZeroResidueTerm (p (n + j + 1)) ρ) (i + 1)
            - (fun j : ℕ => nontrivialZeroResidueTerm (p (n + j + 1)) ρ) i) :=
        Finset.sum_congr rfl (fun i _ => h i)
    _ = nontrivialZeroResidueTerm (p (n + J + 1)) ρ
          - nontrivialZeroResidueTerm (p (n + 0 + 1)) ρ :=
        Finset.sum_range_sub (fun j : ℕ => nontrivialZeroResidueTerm (p (n + j + 1)) ρ) J
    _ = nontrivialZeroResidueTerm (p (n + J + 1)) ρ
          - nontrivialZeroResidueTerm (p (n + 1)) ρ := by norm_num

/-! ## 3. La variation totale est MINORÉE par l'écart des bords -/

/-- **(§3a)** MINORATION de la variation totale `TV` par l'écart des niveaux aux deux bords du
segment. C'est l'énoncé qui interdit à `TV` d'être négligeable devant la plus forte voix du
segment : quelle que soit l'organisation interne des phases, `TV` paie au moins la montée du
niveau entre `p(n+1)` et `p(n+J+1)`. -/
theorem totalVariation_ge_boundary
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n J : ℕ) :
    ‖nontrivialZeroResidueTerm (p (n + J + 1)) ρ‖
        - ‖nontrivialZeroResidueTerm (p (n + 1)) ρ‖
      ≤ ∑ i ∈ Finset.range J, ‖zeroPrimeStepContribution ρ n (i + 1)‖ := by
  have h1 : ‖∑ i ∈ Finset.range J, zeroPrimeStepContribution ρ n (i + 1)‖
      ≤ ∑ i ∈ Finset.range J, ‖zeroPrimeStepContribution ρ n (i + 1)‖ :=
    norm_sum_le _ _
  rw [zeroPrimeStepContribution_telescope] at h1
  have h2 := norm_sub_norm_le (nontrivialZeroResidueTerm (p (n + J + 1)) ρ)
    (nontrivialZeroResidueTerm (p (n + 1)) ρ)
  linarith

/-- **(§3b)** La même minoration, écrite EXPLICITEMENT à l'échelle : la variation totale est au
moins proportionnelle à `q_r^(Re ρ) − q_0^(Re ρ)`. L'exposant `Re ρ` de la voix apparaît donc en
MINORATION de `TV`, ce qui exclut définitivement que la seule variation totale l'abaisse. -/
theorem totalVariation_ge_scale_gap
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n J : ℕ) :
    (zetaZeroMultiplicity (ρ : ℂ) : ℝ) / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖)
        * ((p (n + J + 1) : ℝ) ^ (ρ : ℂ).re - (p (n + 1) : ℝ) ^ (ρ : ℂ).re)
      ≤ ∑ i ∈ Finset.range J, ‖zeroPrimeStepContribution ρ n (i + 1)‖ := by
  have hbd := totalVariation_ge_boundary ρ n J
  rw [norm_nontrivialZeroResidueTerm_eq (prime_cast_pos (n + J + 1)) ρ,
    norm_nontrivialZeroResidueTerm_eq (prime_cast_pos (n + 1)) ρ] at hbd
  have hEq : (zetaZeroMultiplicity (ρ : ℂ) : ℝ) / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖)
        * ((p (n + J + 1) : ℝ) ^ (ρ : ℂ).re - (p (n + 1) : ℝ) ^ (ρ : ℂ).re)
      = (zetaZeroMultiplicity (ρ : ℂ) : ℝ) * (p (n + J + 1) : ℝ) ^ (ρ : ℂ).re
            / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖)
        - (zetaZeroMultiplicity (ρ : ℂ) : ℝ) * (p (n + 1) : ℝ) ^ (ρ : ℂ).re
            / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖) := by
    ring
  rw [hEq]
  exact hbd

/-! ## 4. Conséquence : le majorant d'Abel ne descend pas sous le niveau de la voix -/

/-- **(§4) — NÉGATIF DE PORTÉE EXACTE.** Le membre de droite de
`grammarVoiceRow_norm_le_true_abel` (le majorant produit par la sommation d'Abel véritable de
l'étape 9b) est MINORÉ par `4‖T(q_r)‖ − 2‖T(q_0)‖`, où `q_r = p (n + (K-1-1) + 1)` est la
transition la plus tardive du segment et `q_0 = p (n+1)` la plus précoce.

Conséquence au niveau 1 : ce majorant reste au niveau de la voix la plus tardive du segment. Il
peut donc au mieux réaliser une **compensation faible** au sens de §8quater.6 — supprimer la
croissance en nombre de colonnes — et ne peut EN AUCUN CAS réaliser une compensation forte.

Portée exacte, à ne pas dépasser : cet énoncé porte sur le MAJORANT d'Abel, pas sur
`‖grammarVoiceRow ρ n K‖` lui-même, qui peut parfaitement être plus petit. Il ne réfute donc pas
la stratégie B4 ; il réfute uniquement l'espoir que cette sommation par parties, à elle seule,
abaisse l'exposant. -/
theorem grammarVoiceRow_true_abel_majorant_lower_bound
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) :
    4 * ‖nontrivialZeroResidueTerm (p (n + (K - 1 - 1) + 1)) ρ‖
        - 2 * ‖nontrivialZeroResidueTerm (p (n + 1)) ρ‖
      ≤ ‖nontrivialZeroResidueTerm (p (n + K)) ρ‖
        + (2 * ‖nontrivialZeroResidueTerm (p (n + (K - 1 - 1) + 1)) ρ‖
            + 2 * ∑ i ∈ Finset.range (K - 1 - 1), ‖zeroPrimeStepContribution ρ n (i + 1)‖)
        + ‖nontrivialZeroResidueTerm (p n) ρ‖ := by
  have htv := totalVariation_ge_boundary ρ n (K - 1 - 1)
  have h1 : (0 : ℝ) ≤ ‖nontrivialZeroResidueTerm (p (n + K)) ρ‖ := norm_nonneg _
  have h2 : (0 : ℝ) ≤ ‖nontrivialZeroResidueTerm (p n) ρ‖ := norm_nonneg _
  linarith

/-- **(§4bis)** La forme d'échelle du même négatif : le majorant d'Abel est minoré par une
quantité qui porte encore l'exposant `Re ρ`. Aucune constante libre : la constante est le
quotient canonique de multiplicité de `ρ`. -/
theorem grammarVoiceRow_true_abel_majorant_scale_lower_bound
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) :
    (zetaZeroMultiplicity (ρ : ℂ) : ℝ) / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖)
        * (4 * (p (n + (K - 1 - 1) + 1) : ℝ) ^ (ρ : ℂ).re
            - 2 * (p (n + 1) : ℝ) ^ (ρ : ℂ).re)
      ≤ ‖nontrivialZeroResidueTerm (p (n + K)) ρ‖
        + (2 * ‖nontrivialZeroResidueTerm (p (n + (K - 1 - 1) + 1)) ρ‖
            + 2 * ∑ i ∈ Finset.range (K - 1 - 1), ‖zeroPrimeStepContribution ρ n (i + 1)‖)
        + ‖nontrivialZeroResidueTerm (p n) ρ‖ := by
  have hmaj := grammarVoiceRow_true_abel_majorant_lower_bound ρ n K
  have hA := norm_nontrivialZeroResidueTerm_eq (prime_cast_pos (n + (K - 1 - 1) + 1)) ρ
  have hB := norm_nontrivialZeroResidueTerm_eq (prime_cast_pos (n + 1)) ρ
  have hEq : (zetaZeroMultiplicity (ρ : ℂ) : ℝ) / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖)
        * (4 * (p (n + (K - 1 - 1) + 1) : ℝ) ^ (ρ : ℂ).re
            - 2 * (p (n + 1) : ℝ) ^ (ρ : ℂ).re)
      = 4 * ((zetaZeroMultiplicity (ρ : ℂ) : ℝ)
              * (p (n + (K - 1 - 1) + 1) : ℝ) ^ (ρ : ℂ).re
              / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖))
        - 2 * ((zetaZeroMultiplicity (ρ : ℂ) : ℝ) * (p (n + 1) : ℝ) ^ (ρ : ℂ).re
              / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖)) := by
    ring
  rw [hEq, ← hA, ← hB]
  exact hmaj

end RhGap
