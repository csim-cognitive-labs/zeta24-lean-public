/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
E329 — sonde de diagnostic HORS du graphe de build (`lake env lean`, jamais importée).
Itérations A–D du protocole sur le but terminal `arrival_low_contradiction` (DemonstrationChain.lean:479).
Le module de la chaîne est rouge et ne peut pas être importé : la signature exacte est recopiée sur les modules fermés.
Chaque `example` laisse volontairement son but ouvert : les erreurs du compilateur SONT le diagnostic.
-/
import RHV6Fresh.Terminal.GeneratedFrequency
import RHV6Fresh.Terminal.CountingDeficit

namespace RHV6Fresh
open Real RHV3Lean

/-! ### Itération A — isoler : signature exacte ; aucune hypothèse autre que `l` et `hBelow` n'est nécessaire au noyau. -/
example (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2)
    (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hV : VerticalPassage p) (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2)
    (hL : 0 < rZeroHeight p.zLaterMember) (hBelow : rZeroRadialPosition p.zLaterMember < 1 / 2) : False := by
  obtain ⟨l, hl⟩ : ∃ l : TrueZero, l.1 = p.zLaterMember := ⟨⟨p.zLaterMember, hL⟩, rfl⟩
  have hZone : rZeroRadialPosition l.1 < 1 / 2 := hl ▸ hBelow
  clear h₁ hE hV hOn hHist hBelow
  trace_state
  skip

/-! ### Itérations B–C — décomposer par la loi intermédiaire au poids `p^{−α}` (premiers seuls, §8 de
`PrimeGrammarQuantitative`) : la fermeture est compilée (`weighted_law_excludes_low`) ; le but résiduel est sa prémisse. -/
example (l : TrueZero) (hZone : rZeroRadialPosition l.1 < 1 / 2) : False := by
  suffices h : ∃ α B : ℝ, 1 / 2 < α ∧ α < 1 - rZeroRadialPosition l.1 ∧ ∀ m, |weightedResidual α m| ≤ B by
    obtain ⟨α, B, hα, hαl, hB⟩ := h
    exact weighted_law_excludes_low hα hB l hαl
  skip

/-! ### Itération D — affiner : l'exposant est fixé au milieu de `]1/2, 1 − β_l[` (aucun choix caché) ; il reste une
borne UNIFORME en `m` d'une somme écrite avec les seuls premiers. -/
example (l : TrueZero) (hZone : rZeroRadialPosition l.1 < 1 / 2) : False := by
  set α₀ : ℝ := (3 / 2 - rZeroRadialPosition l.1) / 2 with hα₀
  suffices h : ∃ B : ℝ, ∀ m, |weightedResidual α₀ m| ≤ B by
    obtain ⟨B, hB⟩ := h
    exact weighted_law_excludes_low (by rw [hα₀]; linarith) hB l (by rw [hα₀]; linarith)
  skip

/-! ### Itération E — falsifier les bornes extrêmes : à `α = 1` la borne ne donne que `β ≤ 1` (aucune information) ;
la loi n'exclut le zéro bas que si `α < 1 − β_l`, c'est-à-dire un demi-plan sans zéro strictement à gauche de `Re s = 1`. -/
example (B : ℝ) (hB : ∀ m, |weightedResidual 1 m| ≤ B) (w : TrueZero) : rZeroRadialPosition w.1 ≤ 1 :=
  zero_free_of_weighted_residual (by norm_num) le_rfl hB w

end RHV6Fresh
