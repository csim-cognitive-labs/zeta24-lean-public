/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
E331 — sonde de diagnostic HORS du graphe de build (`lake env lean`, jamais importée).
Lois candidates issues de la résultante, soumises au compilateur contre le noyau du but terminal
`arrival_low_contradiction` (noyau établi par la sonde E329 : `l`, `hZone`). Les `skip` laissent volontairement
le but ouvert : les erreurs du compilateur SONT le diagnostic.
-/
import RHV6Fresh.Terminal.OscillationResultant
import RHV6Fresh.Terminal.PrimeGrammarQuantitative

namespace RHV6Fresh
open Real RHV3Lean

/-! ### K1 — « l'arrivée oscille comme un mode unité de la résultante » (poids `e^{(β−1/2)u} = 1` en une abscisse
`u ≠ 0`). Le compilateur ferme : c'est une CARACTÉRISATION de la ligne (le but sous une autre écriture), pas une loi. -/
example (l : TrueZero) (hZone : rZeroRadialPosition l.1 < 1 / 2) (u : ℝ) (hu : u ≠ 0)
    (hK1 : weightedResultant {l} (fun z => rZeroRadialPosition z.1) (fun z => rZeroHeight z.1) u =
      unitResultant {l} (fun z => rZeroHeight z.1) u) : False := by
  simp only [weightedResultant, unitResultant, Finset.sum_singleton] at hK1
  have h1 := mul_right_cancel₀ (Complex.exp_ne_zero _) (hK1.trans (one_mul _).symm)
  have h2 : Real.exp ((rZeroRadialPosition l.1 - 1 / 2) * u) = 1 := by exact_mod_cast h1
  rcases mul_eq_zero.mp (Real.exp_eq_one_iff _ |>.mp h2) with h | h
  · linarith
  · exact hu h

/-! ### K2 — « le complément de la résultante tronquée est borné à l'échelle commune, uniformément en N ».
Le canal `J` n'a pas de formule explicite dans le dépôt : la forme formalisable est la loi des premiers seuls au poids
`p^{−α}` (E329). But résiduel : la borne uniforme, force demi-plan sans zéro. -/
example (l : TrueZero) (hZone : rZeroRadialPosition l.1 < 1 / 2) : False := by
  set α₀ : ℝ := (3 / 2 - rZeroRadialPosition l.1) / 2 with hα₀
  suffices h : ∃ B : ℝ, ∀ m, |weightedResidual α₀ m| ≤ B by
    obtain ⟨B, hB⟩ := h
    exact weighted_law_excludes_low (by rw [hα₀]; linarith) hB l (by rw [hα₀]; linarith)
  skip

/-! ### K3 — ce que la résultante finie donne sans hypothèse : `‖Q_N‖ ≤ N` (borne d'amplitude pour TOUTE famille,
toute position radiale sur la ligne). En contexte, le but reste `False`. -/
example (l : TrueZero) (hZone : rZeroRadialPosition l.1 < 1 / 2) (s : Finset TrueZero) : False := by
  have hK3 : ∀ u, ‖unitResultant s (fun z => rZeroHeight z.1) u‖ ≤ s.card := norm_unitResultant_le s _
  have hK3w : ∀ u, ‖weightedResultant s (fun z => rZeroRadialPosition z.1) (fun z => rZeroHeight z.1) u‖ ≤
      ∑ z ∈ s, Real.exp ((rZeroRadialPosition z.1 - 1 / 2) * u) := norm_weightedResultant_le s _ _
  skip

/-! ### Complément (auteur, 2026-10-17) — identités 1–4, vraies pour TOUT ensemble de fréquences, puis PREMIÈRE implication
qui exige une propriété indépendante des premiers.
(1) `normSq_unitResultant_split`, (2) `resultant_amplitude_phase`, (3) `countingSum_hasDerivAt`,
(4) `countingSum_eq_resultant_integral` : aucune ne lit l'arrivée. Dans la résultante pondérée, la position radiale n'entre
que par le poids `e^{(β−1/2)u}` du mode de l'arrivée (`norm_weightedResultant_singleton`). La première implication qui ne
découle d'aucune identité est : « la variation de comptage exigée par les premiers, fenêtre par fenêtre, impose au mode de
l'arrivée un poids qui ne décroît pas entre deux fenêtres ». Ci-dessous : la fermeture à partir de cette obligation est
compilée ; l'obligation elle-même est AFFICHÉE par le compilateur (but non fermé), jamais posée en hypothèse. -/
example (l : TrueZero) (hZone : rZeroRadialPosition l.1 < 1 / 2) : False := by
  suffices hO : ∃ u₁ u₂ : ℝ, u₁ < u₂ ∧
      ‖weightedResultant {l} (fun z => rZeroRadialPosition z.1) (fun z => rZeroHeight z.1) u₁‖ ≤
        ‖weightedResultant {l} (fun z => rZeroRadialPosition z.1) (fun z => rZeroHeight z.1) u₂‖ by
    obtain ⟨u₁, u₂, h12, hle⟩ := hO
    rw [norm_weightedResultant_singleton, norm_weightedResultant_singleton] at hle
    have := (mode_weight_nondecreasing_iff h12).mp hle
    linarith
  skip

end RHV6Fresh
