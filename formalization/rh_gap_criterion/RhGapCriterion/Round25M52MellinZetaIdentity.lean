/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude
-/
import RhGapCriterion.Round25M52MellinHolomorphy
import RhGapCriterion.ZetaLogDerivVonMangoldt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Mission M.52 §10 — identité arithmétique avec `ζ'/ζ` (EN COURS, non terminé)

Cible du fichier (mission M.52 §10) :

`psiErrorMellin_eq_zeta_logDeriv (hsub) {s} (hs : 1 < s.re) :
  psiErrorMellin s = 1 / (s - 1) + logDeriv riemannZeta s / s`

Statut honnête à la fin de cette session : **NON ATTEINT**. Ce fichier contient uniquement le
premier maillon compilé et documente le reste de la chaîne de preuve requise (voir le rapport de
mission pour le détail exact des blocages).
-/

open MeasureTheory Real Finset Complex Set
open scoped Interval

namespace RhGap

/-! ## 10.0. Premier maillon compilé : valeur de l'intégrale impropre `∫_1^∞ x^{-s} dx` -/

/-- **Valeur classique de l'intégrale impropre `∫_1^∞ x^{-s} dx = 1/(s-1)`** pour `Re s > 1`.
Wrapper exact de `integral_Ioi_cpow_of_lt` (Mathlib,
`Mathlib.Analysis.SpecialFunctions.ImproperIntegrals`), instancié en `a = -s`, `c = 1`. -/
theorem integral_Ioi_one_cpow_neg (s : ℂ) (hs : 1 < s.re) :
    (∫ x in Set.Ioi (1:ℝ), (x : ℂ) ^ (-s)) = 1 / (s - 1) := by
  have ha : (-s).re < -1 := by simp; linarith
  have hkey := integral_Ioi_cpow_of_lt ha (show (0:ℝ) < 1 by norm_num)
  rw [hkey]
  have h1 : ((1:ℝ) : ℂ) ^ (-s + 1) = 1 := by
    rw [Complex.ofReal_one, Complex.one_cpow]
  rw [h1, show (-s + 1 : ℂ) = -(s - 1) by ring, neg_div_neg_eq]

end RhGap
