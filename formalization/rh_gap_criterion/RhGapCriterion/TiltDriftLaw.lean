/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.TransformDecomposition

/-!
# Tour 20 — loi de dérive par conservation (partie exacte et partie conditionnelle)

Ce module réalise les objectifs (a) du Tour 20
(`docs/Strategie_Fondatrice_Recherche_RH.md`, §30) en élevant au rang d'identités
Lean le mécanisme DÉCOUVERT par le programme (Round 4, validé hors échantillon à
2e9) : la conservation du mode total transfère toute asymétrie dans les deux
degrés de liberté internes B et O, et le tilt de conservation `E[g] = log t`
donne la forme close de la dérive de premier ordre.

Contenu :

1. **Identité linéaire exacte des dérives (inconditionnelle).** Le triplet des
   dérives de classes `(D_0, D_2, D_4)` est relié à `(D_T, D_B, D_O)` par les
   mêmes formules inverses que `mode_inverse` ; sous la contrainte de
   conservation `D_T = 0`, il a EXACTEMENT deux degrés de liberté `(D_B, D_O)`,
   et la correspondance est une bijection (injectivité prouvée).

2. **Identité du tilt (théorème conditionnel, hypothèses EXPLICITES).** Si les
   poids `P` sont normalisés (`hnorm`) et si l'espérance des gaps vaut `L`
   (`htilt` — le tilt de conservation, hypothèse nommée en paramètre, JAMAIS
   cachée), alors : la dérive de tout poids constant est NULLE (⇒ `D_T ≡ 0` au
   niveau du modèle, car le poids du mode T est constant = 1), et la dérive
   d'un poids quelconque `β` a la forme close de covariance
   `φ_β = Σ β(d)·d·P(d) − L·Σ β(d)·P(d) = Σ (β(d) − β̄)(d − L)P(d)`.
   L'instance visée (loi stationnaire HL/σ₃/σ₄) est une ENTRÉE EXTERNE marquée
   dans les artefacts ; ici `P` est un paramètre abstrait.

3. **Transport.** Le recentrage `(T, B − D_B, O − D_O)` laisse le canal T
   EXACTEMENT inchangé (identité, aucune hypothèse) ; et une correction
   additive elle-même sous-exponentielle ne change pas la classe
   sous-exponentielle de la cible (généralisation de
   `subexponential_of_bounded_additive_correction` au cas non borné).

Ce que ce module NE prouve PAS (honnêteté) : l'expansion asymptotique complète
`D_c(x) = A_c·x/log x + o(x/log x)` — elle requiert la loi de clusters
Hardy–Littlewood (non formalisée, `EXTERNAL_INPUT`) et l'asymptotique
intégrale de type Li ; c'est le contenu restant de LEMMA-TILT-ASYMPTOTIC,
documenté dans l'artefact stage27. `rh_claimed = false` partout.
-/

open Finset BigOperators

namespace RhGap

/-! ## 1. Identité linéaire exacte : les dérives de classes ont deux degrés de
liberté sous conservation -/

/-- **Dérives de classes depuis les dérives de modes (identité exacte, vérifiée
machine).** Pour tout triplet de dérives de classes `(d0, d2, d4)`, en posant
`dT = d0+d2+d4`, `dB = 2d0−d2−d4`, `dO = d2−d4` (mêmes contrastes que
`Tmode`/`Bmode`/`Omode`), les formules inverses de `mode_inverse` valent au
niveau des dérives. -/
theorem drift_mode_inverse (d0 d2 d4 : ℝ) :
    d0 = ((d0 + d2 + d4) + (2 * d0 - d2 - d4)) / 3 ∧
    d2 = (2 * (d0 + d2 + d4) - (2 * d0 - d2 - d4) + 3 * (d2 - d4)) / 6 ∧
    d4 = (2 * (d0 + d2 + d4) - (2 * d0 - d2 - d4) - 3 * (d2 - d4)) / 6 := by
  refine ⟨by ring, by ring, by ring⟩

/-- **Conservation ⇒ deux degrés de liberté (identité exacte, vérifiée
machine).** Sous la contrainte de conservation `d0 + d2 + d4 = 0` (c'est
`D_T ≡ 0`), les trois dérives de classes sont EXACTEMENT déterminées par les
deux dérives internes `(dB, dO)` :
`d0 = dB/3`, `d2 = (−dB + 3dO)/6`, `d4 = (−dB − 3dO)/6`. -/
theorem conservation_reduces_drift_to_two_dof
    (d0 d2 d4 : ℝ) (hT : d0 + d2 + d4 = 0) :
    d0 = (2 * d0 - d2 - d4) / 3 ∧
    d2 = (-(2 * d0 - d2 - d4) + 3 * (d2 - d4)) / 6 ∧
    d4 = (-(2 * d0 - d2 - d4) - 3 * (d2 - d4)) / 6 := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **La correspondance (dB, dO) ↔ (d0, d2, d4) conservée est une bijection
(injectivité, vérifiée machine).** Deux paires de dérives internes qui
produisent le même triplet conservé sont égales : aucun degré de liberté caché
au-delà de B et O. -/
theorem internal_drift_pair_injective
    (dB dO dB' dO' : ℝ)
    (h0 : dB / 3 = dB' / 3)
    (h2 : (-dB + 3 * dO) / 6 = (-dB' + 3 * dO') / 6) :
    dB = dB' ∧ dO = dO' := by
  constructor <;> linarith

/-- **Le triplet conservé reconstruit depuis (dB, dO) satisfait la conservation
(identité exacte).** `dB/3 + (−dB+3dO)/6 + (−dB−3dO)/6 = 0` : la paramétrisation
à deux degrés de liberté reste toujours dans l'hyperplan de conservation. -/
theorem reconstructed_drift_triple_conserved (dB dO : ℝ) :
    dB / 3 + (-dB + 3 * dO) / 6 + (-dB - 3 * dO) / 6 = 0 := by
  ring

/-! ## 2. Identité du tilt — théorème conditionnel à hypothèses explicites -/

/-- **Le tilt de conservation annule la dérive moyenne (théorème conditionnel,
hypothèses EXPLICITES `hnorm`, `htilt`, vérifié machine).** Si `Σ P = 1` et si
l'espérance des gaps vaut `L` (`Σ d·P = L` — le tilt de conservation
`E[g] = log t`, hypothèse en paramètre), alors `Σ (d − L)·P = 0`. -/
theorem tilt_zero_mean {ι : Type*} (D : Finset ι) (d P : ι → ℝ) (L : ℝ)
    (hnorm : ∑ i ∈ D, P i = 1)
    (htilt : ∑ i ∈ D, d i * P i = L) :
    ∑ i ∈ D, (d i - L) * P i = 0 := by
  have hexp : ∑ i ∈ D, (d i - L) * P i
      = (∑ i ∈ D, d i * P i) - L * ∑ i ∈ D, P i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, hnorm, htilt]; ring

/-- **La dérive d'un poids constant est NULLE sous le tilt (théorème
conditionnel, vérifié machine).** Le poids du mode total T est constant (= 1
sur les trois classes) : c'est EXACTEMENT le mécanisme par lequel la
conservation force `D_T ≡ 0` au niveau du modèle et transfère toute asymétrie
dans les poids non constants B et O. -/
theorem constant_weight_drift_vanishes {ι : Type*} (D : Finset ι)
    (d P : ι → ℝ) (L c : ℝ)
    (hnorm : ∑ i ∈ D, P i = 1)
    (htilt : ∑ i ∈ D, d i * P i = L) :
    ∑ i ∈ D, c * ((d i - L) * P i) = 0 := by
  rw [← Finset.mul_sum, tilt_zero_mean D d P L hnorm htilt, mul_zero]

/-- **Forme close de la dérive de premier ordre (théorème conditionnel,
hypothèses EXPLICITES, vérifié machine).** Sous le tilt de conservation, la
dérive d'un poids quelconque `β` vaut EXACTEMENT
`φ_β = Σ β(d)·d·P(d) − L·Σ β(d)·P(d)` — et, de manière équivalente, la forme de
covariance centrée `φ_β = Σ (β(d) − β̄)·(d − L)·P(d)` avec `β̄ = Σ β·P` : seule
la partie NON CONSTANTE du poids porte une dérive. C'est la forme close promise
par §30 ; l'instance `P = loi stationnaire HL/σ₃/σ₄` est une entrée externe
marquée dans les artefacts, jamais un axiome. -/
theorem tilt_drift_closed_form {ι : Type*} (D : Finset ι)
    (d P beta : ι → ℝ) (L : ℝ)
    (hnorm : ∑ i ∈ D, P i = 1)
    (htilt : ∑ i ∈ D, d i * P i = L) :
    (∑ i ∈ D, beta i * ((d i - L) * P i)
        = (∑ i ∈ D, beta i * (d i * P i)) - L * ∑ i ∈ D, beta i * P i) ∧
    (∑ i ∈ D, beta i * ((d i - L) * P i)
        = ∑ i ∈ D, (beta i - ∑ j ∈ D, beta j * P j) * ((d i - L) * P i)) := by
  constructor
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have hzero := tilt_zero_mean D d P L hnorm htilt
    have hsplit : ∑ i ∈ D, (beta i - ∑ j ∈ D, beta j * P j) * ((d i - L) * P i)
        = (∑ i ∈ D, beta i * ((d i - L) * P i))
          - (∑ j ∈ D, beta j * P j) * ∑ i ∈ D, (d i - L) * P i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, hzero, mul_zero, sub_zero]

/-- **Dérives de classes sous le tilt : conservation + deux degrés de liberté
(théorème conditionnel composé, vérifié machine).** Si chaque gap appartient à
une des trois classes `{0,2,4}` (hypothèse `hcls`, prouvée pour les vrais gaps
par `gap_mod6_exhaustive`), alors sous le tilt les trois dérives de classes
`φ_c = Σ_{cls i = c} (d i − L)·P i` somment à ZÉRO — l'image modèle exacte de
`D_T ≡ 0` — et sont donc déterminées par les deux dérives internes
`(φ_B, φ_O) = (2φ_0 − φ_2 − φ_4, φ_2 − φ_4)` via
`conservation_reduces_drift_to_two_dof`. -/
theorem class_drift_conservation_under_tilt {ι : Type*} [DecidableEq ι]
    (D : Finset ι) (d P : ι → ℝ) (cls : ι → ℕ) (L : ℝ)
    (hnorm : ∑ i ∈ D, P i = 1)
    (htilt : ∑ i ∈ D, d i * P i = L)
    (hcls : ∀ i ∈ D, cls i = 0 ∨ cls i = 2 ∨ cls i = 4) :
    (∑ i ∈ D.filter (fun i => cls i = 0), (d i - L) * P i)
      + (∑ i ∈ D.filter (fun i => cls i = 2), (d i - L) * P i)
      + (∑ i ∈ D.filter (fun i => cls i = 4), (d i - L) * P i) = 0 := by
  classical
  have hunion :
      (∑ i ∈ D.filter (fun i => cls i = 0), (d i - L) * P i)
        + (∑ i ∈ D.filter (fun i => cls i = 2), (d i - L) * P i)
        + (∑ i ∈ D.filter (fun i => cls i = 4), (d i - L) * P i)
      = ∑ i ∈ D, (d i - L) * P i := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases hcls i hi with h | h | h <;> simp [h]
  rw [hunion]
  exact tilt_zero_mean D d P L hnorm htilt

/-! ## 3. Transport : le recentrage laisse T exactement inchangé, et une
correction sous-exponentielle préserve la classe sous-exponentielle -/

/-- **Le recentrage interne laisse le canal T EXACTEMENT inchangé (identité,
vérifiée machine, aucune hypothèse).** Soustraire les dérives dérivées
`(dB, dO)` des classes selon la paramétrisation conservée
(`d0 = dB/3`, `d2 = (−dB+3dO)/6`, `d4 = (−dB−3dO)/6`) donne des classes
recentrées dont le mode total est `Tmode m` À L'IDENTIQUE, tandis que les
modes internes deviennent `Bmode m − dB` et `Omode m − dO` : le recentrage
n'agit que sur les deux degrés de liberté internes, le canal RH est intact.
C'est l'énoncé exact de « `(T, B − D_B, O − D_O)` isole le résidu spectral
dans T ». -/
theorem recentering_preserves_total_mode (m : ℕ) (dB dO : ℝ) :
    ((S6 0 m - dB / 3) + (S6 2 m - (-dB + 3 * dO) / 6)
        + (S6 4 m - (-dB - 3 * dO) / 6) = Tmode m) ∧
    (2 * (S6 0 m - dB / 3) - (S6 2 m - (-dB + 3 * dO) / 6)
        - (S6 4 m - (-dB - 3 * dO) / 6) = Bmode m - dB) ∧
    ((S6 2 m - (-dB + 3 * dO) / 6) - (S6 4 m - (-dB - 3 * dO) / 6)
        = Omode m - dO) := by
  unfold Tmode Bmode Omode
  refine ⟨by ring, by ring, by ring⟩

/-- **Une correction additive sous-exponentielle préserve la
sous-exponentialité (transport, vérifié machine).** Généralisation de
`subexponential_of_bounded_additive_correction` au cas où la correction n'est
pas bornée mais elle-même sous-exponentielle : si `F ≤ G + H` avec `G` et `H`
sous-exponentielles, alors `F` est sous-exponentielle. Ce lemme transporte la
cible de rigidité à travers la soustraction de dérives DÉRIVÉES dont l'énergie
est sous-exponentielle ; il ne borne AUCUNE dérive par lui-même. -/
theorem subexponential_of_subexponential_additive_correction
    (F G H : ℝ → ℝ)
    (hG : Subexponential G) (hH : Subexponential H)
    (hFGH : ∀ u ≥ 0, F u ≤ G u + H u) :
    Subexponential F := by
  intro ε hε
  obtain ⟨C, hC, hGb⟩ := hG ε hε
  obtain ⟨C', hC', hHb⟩ := hH ε hε
  refine ⟨C + C', by positivity, ?_⟩
  intro u hu
  have h1 := hGb u hu
  have h2 := hHb u hu
  have h3 := hFGH u hu
  calc F u ≤ G u + H u := h3
    _ ≤ C * Real.exp (ε * u) + C' * Real.exp (ε * u) := by linarith
    _ = (C + C') * Real.exp (ε * u) := by ring

end RhGap

/-!
## Audit d'axiomes (Tour 20)
-/

#print axioms RhGap.drift_mode_inverse
#print axioms RhGap.conservation_reduces_drift_to_two_dof
#print axioms RhGap.internal_drift_pair_injective
#print axioms RhGap.reconstructed_drift_triple_conserved
#print axioms RhGap.tilt_zero_mean
#print axioms RhGap.constant_weight_drift_vanishes
#print axioms RhGap.tilt_drift_closed_form
#print axioms RhGap.class_drift_conservation_under_tilt
#print axioms RhGap.recentering_preserves_total_mode
#print axioms RhGap.subexponential_of_subexponential_additive_correction
