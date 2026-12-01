/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26B4OrderedConstellationView
import RhGapCriterion.ZetaHeightReflection

/-!
# Les ÉCARTS de la constellation — construction d'abord, raisonnement ensuite

Règle du programme : toute tentative part d'une CONSTELLATION canonique par hauteur `C_T`
contenant au moins cinq paires conjuguées ; c'est un pattern, ou un bout de pattern, et il
possède des ÉCARTS auxquels se raccrocher. On construit la constellation, PUIS on raisonne.

Le checkpoint 36 a livré la table étiquetée et la vue ordonnée
(`Round26B4ConstellationRefinementTable.lean`, `Round26B4OrderedConstellationView.lean`).
Ce qui manquait, et que ce fichier construit, c'est **la suite des écarts de la constellation**
et la **fenêtre** (bout de pattern) qui la porte.

## Partie 1 — construction : hauteurs, écarts, loi de bord

`constellationHeights T` = les hauteurs des représentants positifs, dans l'ordre canonique.
`constellationGaps T` = les différences successives — les ÉCARTS.

Acquis : longueurs exactes, hauteurs triées, écarts positifs ou nuls, et la **loi de bord**
(le télescopage) : la somme des écarts est la portée en hauteur de la constellation.

## Partie 2 — la fenêtre : le bout de pattern

`constellationWindow T i L` = `L` entrées consécutives de la vue ordonnée à partir du rang `i`,
avec ses propres hauteurs et ses propres écarts, et la même loi de bord localement.

Le seuil `5` n'est JAMAIS imposé dans un théorème universel : `L` est un paramètre, et le seuil
expérimental n'apparaît que dans un corollaire explicitement étiqueté comme tel.

## Partie 3 — raisonnement SUR la constellation

Le pattern d'écarts est DISCRIMINANT, et il l'est au niveau collectif, jamais au niveau d'un
zéro isolé :

* si tous les zéros de la constellation sont sur la droite critique, les hauteurs sont
  STRICTEMENT croissantes, donc **tous les écarts sont strictement positifs** ;
* réciproquement, un zéro hors de la droite critique produit, par la réflexion `1 - conj ρ`,
  un second représentant positif DISTINCT à la MÊME hauteur, donc un **écart nul**.

Autrement dit : *un écart nul dans la constellation ⟺ un zéro hors droite critique de hauteur
`< T`.* C'est une **ÉQUIVALENCE**, donc une reformulation exacte de RH tronquée à la hauteur `T`,
et à ce titre elle ne fournit AUCUNE borne — au même titre que
`projected_annular_accumulation_iff_re_le_half`. Elle est consignée pour ce qu'elle est : le
premier énoncé que la constellation, une fois munie de ses écarts, permet d'écrire ; elle
n'est ni un pont B4, ni un progrès vers `Subexponential thetaScaleFourMellinEnergy`, et elle
ne doit jamais servir de prémisse.
-/

noncomputable section

namespace RhGap

/-! ## Partie 1 — hauteurs et écarts de la constellation -/

/-- Hauteur d'un zéro : sa partie imaginaire. Simple projection nommée, pour que `List.map`
porte sur le sous-type et non sur une liste coercée en `ℂ`. -/
def zeroHeight (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℝ := (ρ : ℂ).im

@[simp] theorem zeroHeight_def (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    zeroHeight ρ = (ρ : ℂ).im := rfl

/-- Hauteurs des représentants positifs de la constellation, dans l'ordre canonique dérivé. -/
noncomputable def constellationHeights (T : ℝ) : List ℝ :=
  (orderedPositiveRepresentatives T).map zeroHeight

/-- **Les ÉCARTS de la constellation** : les différences successives des hauteurs ordonnées.
C'est l'objet auquel se raccrocher ; il n'existe qu'à partir de deux zéros, jamais sur un zéro
isolé. -/
noncomputable def constellationGaps (T : ℝ) : List ℝ :=
  List.zipWith (fun a b => b - a) (constellationHeights T) (constellationHeights T).tail

theorem constellationHeights_length (T : ℝ) :
    (constellationHeights T).length = (positiveRepresentatives T).card := by
  simp [constellationHeights, orderedPositiveRepresentatives]

theorem constellationGaps_length (T : ℝ) :
    (constellationGaps T).length = (positiveRepresentatives T).card - 1 := by
  unfold constellationGaps
  rw [List.length_zipWith, List.length_tail, constellationHeights_length]
  omega

/-- Les hauteurs ordonnées sont croissantes au sens large. Deux zéros distincts PEUVENT
partager une hauteur : le départage par `Re` de la clé d'ordre ne l'interdit pas, et c'est
précisément ce que la partie 3 exploite. -/
theorem constellationHeights_pairwise_le (T : ℝ) :
    (constellationHeights T).Pairwise (· ≤ ·) := by
  unfold constellationHeights
  rw [List.pairwise_map]
  refine (orderedPositiveRepresentatives_pairwise_lt_human T).imp ?_
  rintro ρ σ (hlt | ⟨heq, _⟩)
  · exact hlt.le
  · exact heq.le

/-- Schéma générique : une propriété porte sur chaque écart si et seulement si elle porte sur
chaque marche de la chaîne des hauteurs. -/
private theorem gaps_forall_iff_chain' (P : ℝ → Prop) :
    ∀ l : List ℝ, ((∀ g ∈ List.zipWith (fun x y => y - x) l l.tail, P g)
      ↔ List.IsChain (fun x y => P (y - x)) l) := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b u =>
      rw [List.isChain_cons_cons, ← ih]
      simp only [List.tail_cons, List.zipWith_cons_cons, List.mem_cons]
      constructor
      · intro h
        exact ⟨h _ (Or.inl rfl), fun g hg => h g (Or.inr (by simpa using hg))⟩
      · rintro ⟨h1, h2⟩ g (rfl | hg)
        · exact h1
        · exact h2 g (by simpa using hg)

private theorem gaps_forall_of_chain' (P : ℝ → Prop) (l : List ℝ)
    (h : List.IsChain (fun x y => P (y - x)) l) :
    ∀ g ∈ List.zipWith (fun x y => y - x) l l.tail, P g :=
  (gaps_forall_iff_chain' P l).mpr h

/-- **Les écarts de la constellation sont positifs ou nuls.** -/
theorem constellationGaps_nonneg (T : ℝ) : ∀ g ∈ constellationGaps T, 0 ≤ g := by
  refine gaps_forall_of_chain' (fun g => 0 ≤ g) (constellationHeights T) ?_
  exact (List.isChain_iff_pairwise.mpr (constellationHeights_pairwise_le T)).imp (fun {_ _} h => by linarith)

/-- Télescopage générique des différences successives. -/
private theorem sum_gaps_telescope (a : ℝ) :
    ∀ l : List ℝ, (List.zipWith (fun x y => y - x) (a :: l) l).sum = l.getLastD a - a := by
  intro l
  induction l generalizing a with
  | nil => simp
  | cons b t ih =>
    rw [List.zipWith_cons_cons, List.sum_cons, ih b, List.getLastD_cons]
    ring

/-- **Loi de bord des écarts (télescopage).** La somme des écarts est EXACTEMENT la portée en
hauteur de la constellation : de la première hauteur à la dernière. L'intérieur n'accumule
rien. -/
theorem constellationGaps_sum (T : ℝ) (a : ℝ) (l : List ℝ)
    (h : constellationHeights T = a :: l) :
    (constellationGaps T).sum = l.getLastD a - a := by
  unfold constellationGaps
  rw [h, List.tail_cons]
  exact sum_gaps_telescope a l

/-! ## Partie 2 — la fenêtre : le bout de pattern -/

/-- **Fenêtre de la constellation** : `L` zéros consécutifs de la vue ordonnée à partir du rang
`i`. C'est le bout de pattern sur lequel on raisonne. -/
noncomputable def constellationWindow (T : ℝ) (i L : ℕ) :
    List {ρ : ℂ // IsNontrivialZetaZero ρ} :=
  ((orderedPositiveRepresentatives T).drop i).take L

/-- Hauteurs de la fenêtre. -/
noncomputable def constellationWindowHeights (T : ℝ) (i L : ℕ) : List ℝ :=
  ((constellationHeights T).drop i).take L

/-- **Écarts de la fenêtre** : les écarts internes du bout de pattern. -/
noncomputable def constellationWindowGaps (T : ℝ) (i L : ℕ) : List ℝ :=
  List.zipWith (fun a b => b - a) (constellationWindowHeights T i L)
    (constellationWindowHeights T i L).tail

/-- Les hauteurs de la fenêtre sont bien celles de ses zéros. -/
theorem constellationWindowHeights_eq (T : ℝ) (i L : ℕ) :
    constellationWindowHeights T i L
      = (constellationWindow T i L).map zeroHeight := by
  unfold constellationWindowHeights constellationWindow constellationHeights
  rw [List.map_take, List.map_drop]

/-- Une fenêtre entièrement contenue dans la constellation a exactement la longueur demandée.
`L` reste un PARAMÈTRE : aucun seuil n'est imposé ici. -/
theorem constellationWindow_length (T : ℝ) (i L : ℕ)
    (h : i + L ≤ (positiveRepresentatives T).card) :
    (constellationWindow T i L).length = L := by
  unfold constellationWindow
  rw [List.length_take, List.length_drop, orderedPositiveRepresentatives,
    Finset.length_sort]
  omega

theorem constellationWindowHeights_length (T : ℝ) (i L : ℕ)
    (h : i + L ≤ (positiveRepresentatives T).card) :
    (constellationWindowHeights T i L).length = L := by
  rw [constellationWindowHeights_eq, List.length_map]
  exact constellationWindow_length T i L h

theorem constellationWindowGaps_length (T : ℝ) (i L : ℕ)
    (h : i + L ≤ (positiveRepresentatives T).card) :
    (constellationWindowGaps T i L).length = L - 1 := by
  unfold constellationWindowGaps
  rw [List.length_zipWith, List.length_tail, constellationWindowHeights_length T i L h]
  omega

theorem constellationWindowHeights_pairwise_le (T : ℝ) (i L : ℕ) :
    (constellationWindowHeights T i L).Pairwise (· ≤ ·) :=
  ((constellationHeights_pairwise_le T).drop).take

/-- **Les écarts de la fenêtre sont positifs ou nuls.** -/
theorem constellationWindowGaps_nonneg (T : ℝ) (i L : ℕ) :
    ∀ g ∈ constellationWindowGaps T i L, 0 ≤ g := by
  refine gaps_forall_of_chain' (fun g => 0 ≤ g) (constellationWindowHeights T i L) ?_
  exact (List.isChain_iff_pairwise.mpr (constellationWindowHeights_pairwise_le T i L)).imp
    (fun {_ _} h => by linarith)

/-- **Loi de bord locale.** Les écarts de la fenêtre télescopent sur sa propre portée en
hauteur. -/
theorem constellationWindowGaps_sum (T : ℝ) (i L : ℕ) (a : ℝ) (l : List ℝ)
    (h : constellationWindowHeights T i L = a :: l) :
    (constellationWindowGaps T i L).sum = l.getLastD a - a := by
  unfold constellationWindowGaps
  rw [h, List.tail_cons]
  exact sum_gaps_telescope a l

/-- **Seuil expérimental (corollaire étiqueté, NON universel).** Dès que la constellation
contient au moins cinq représentants positifs, la fenêtre de cinq zéros à partir du rang `0`
est un bout de pattern complet, portant quatre écarts. `5` n'apparaît QUE dans cet énoncé
d'instanciation, jamais dans les théorèmes de la partie 1 ou 2. -/
theorem five_zero_window_is_complete (T : ℝ)
    (hcard : 5 ≤ (positiveRepresentatives T).card) :
    (constellationWindow T 0 5).length = 5 ∧
      (constellationWindowGaps T 0 5).length = 4 :=
  ⟨constellationWindow_length T 0 5 (by omega),
    constellationWindowGaps_length T 0 5 (by omega)⟩

/-! ## Partie 3 — raisonnement SUR la constellation -/

/-- Deux zéros DISTINCTS de même hauteur ne peuvent pas être tous deux sur la droite critique :
mêmes parties réelle et imaginaire forceraient leur égalité. Aucun zéro isolé ne porte cet
énoncé — il faut deux entrées de la constellation. -/
theorem distinct_same_height_off_critical_line
    {ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hne : ρ ≠ σ)
    (him : (ρ : ℂ).im = (σ : ℂ).im) :
    (ρ : ℂ).re ≠ 1 / 2 ∨ (σ : ℂ).re ≠ 1 / 2 := by
  by_contra hcon
  push_neg at hcon
  exact hne (Subtype.ext (Complex.ext (hcon.1.trans hcon.2.symm) him))

/-- **Si toute la constellation est sur la droite critique, ses hauteurs sont STRICTEMENT
croissantes.** Le départage par `Re` de la clé d'ordre devient inopérant : il n'y a plus
d'égalité de hauteur possible. -/
theorem constellationHeights_pairwise_lt_of_critical_line (T : ℝ)
    (hline : ∀ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re = 1 / 2) :
    (constellationHeights T).Pairwise (· < ·) := by
  unfold constellationHeights
  rw [List.pairwise_map]
  have hmem : ∀ ρ ∈ orderedPositiveRepresentatives T, (ρ : ℂ).re = 1 / 2 := by
    intro ρ hρ
    refine hline ρ ?_
    rw [← orderedPositiveRepresentatives_toFinset T]
    exact List.mem_toFinset.mpr hρ
  have hpair := (orderedPositiveRepresentatives_pairwise_lt_human T)
  refine List.Pairwise.imp_of_mem ?_ hpair
  rintro ρ σ hρ hσ (hlt | ⟨_, hre⟩)
  · exact hlt
  · rw [hmem ρ hρ, hmem σ hσ] at hre
    exact absurd hre (lt_irrefl _)

/-- **Tous les écarts de la constellation sont STRICTEMENT positifs si tous ses zéros sont sur
la droite critique.** -/
theorem constellationGaps_pos_of_critical_line (T : ℝ)
    (hline : ∀ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re = 1 / 2) :
    ∀ g ∈ constellationGaps T, 0 < g := by
  refine gaps_forall_of_chain' (fun g => 0 < g) (constellationHeights T) ?_
  exact (List.isChain_iff_pairwise.mpr (constellationHeights_pairwise_lt_of_critical_line T hline)).imp
    (fun {_ _} h => by linarith)

/-- Le zéro réfléchi-conjugué `1 - conj ρ` est un zéro non trivial dès que `ρ` est un zéro non
trivial strictement intérieur à la bande. Composition de la clôture par conjugaison
(`isNontrivialZetaZero_conj_iff`) et de l'équation fonctionnelle
(`riemannZeta_zetaReflect_eq_zero`). -/
theorem isNontrivialZetaZero_reflectConj {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ)
    (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) :
    IsNontrivialZetaZero (1 - (starRingEnd ℂ) ρ) := by
  have hconj : IsNontrivialZetaZero ((starRingEnd ℂ) ρ) :=
    (isNontrivialZetaZero_conj_iff ρ).mpr hρ
  have hconj_re : ((starRingEnd ℂ) ρ).re = ρ.re := Complex.conj_re ρ
  have hzero : riemannZeta (1 - (starRingEnd ℂ) ρ) = 0 := by
    have := riemannZeta_zetaReflect_eq_zero hconj.1 (by rw [hconj_re]; exact hre0)
    simpa [zetaReflect] using this
  have hre : (1 - (starRingEnd ℂ) ρ).re = 1 - ρ.re := by
    simp [hconj_re]
  refine ⟨hzero, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    have := congrArg Complex.re hn
    rw [hre] at this
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    simp at this
    linarith
  · intro h
    have := congrArg Complex.re h
    rw [hre] at this
    simp at this
    linarith

/-- **Réciproque : un zéro hors de la droite critique produit un écart nul.** Sa réflexion
conjuguée `1 - conj ρ` est un second représentant positif, DISTINCT, de la MÊME hauteur : la
constellation contient donc deux entrées à hauteur égale, c'est-à-dire un écart nul. -/
theorem off_critical_line_gives_height_collision (T : ℝ)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hmem : ρ ∈ positiveRepresentatives T)
    (hre0 : 0 < (ρ : ℂ).re) (hre1 : (ρ : ℂ).re < 1) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ σ ∈ positiveRepresentatives T, σ ≠ ρ ∧ (σ : ℂ).im = (ρ : ℂ).im := by
  have hmem' := hmem
  unfold positiveRepresentatives at hmem'
  rw [Finset.mem_filter, mem_heightConstellation] at hmem'
  obtain ⟨hheight, hpos⟩ := hmem'
  refine ⟨⟨1 - (starRingEnd ℂ) (ρ : ℂ), isNontrivialZetaZero_reflectConj ρ.property hre0 hre1⟩,
    ?_, ?_, ?_⟩
  · unfold positiveRepresentatives
    rw [Finset.mem_filter, mem_heightConstellation]
    refine ⟨?_, ?_⟩ <;> simp [Complex.conj_im] <;> [exact hheight; exact hpos]
  · intro heq
    have hval : (1 : ℂ) - (starRingEnd ℂ) (ρ : ℂ) = (ρ : ℂ) :=
      congrArg (fun z : {ρ : ℂ // IsNontrivialZetaZero ρ} => (z : ℂ)) heq
    have hre := congrArg Complex.re hval
    simp [Complex.conj_re] at hre
    exact hoff (by linarith)
  · simp [Complex.conj_im]

/-- **Énoncé de constellation (ÉQUIVALENCE, donc PAS une borne).** Si la constellation `C_T`
est intégralement dans la bande ouverte, alors : *tous ses écarts sont strictement positifs*
si et seulement si *tous ses zéros sont sur la droite critique*.

À classer exactement comme `projected_annular_accumulation_iff_re_le_half` : c'est une
reformulation exacte de RH tronquée à la hauteur `T`. Elle ne produit AUCUNE borne, n'est PAS
un pont B4, et ne doit JAMAIS servir de prémisse. Sa valeur est de nommer, au niveau
collectif, l'objet discriminant de la constellation : le pattern d'écarts. -/
theorem constellation_gaps_pos_iff_critical_line (T : ℝ)
    (hstrip : ∀ ρ ∈ positiveRepresentatives T, 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1) :
    (∀ g ∈ constellationGaps T, 0 < g) ↔
      (∀ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re = 1 / 2) := by
  constructor
  · intro hpos ρ hρ
    by_contra hoff
    obtain ⟨σ, hσmem, hσne, hσim⟩ :=
      off_critical_line_gives_height_collision T hρ (hstrip ρ hρ).1 (hstrip ρ hρ).2 hoff
    -- les écarts strictement positifs forcent des hauteurs deux à deux distinctes
    have hchain : List.IsChain (· < ·) (constellationHeights T) :=
      ((gaps_forall_iff_chain' (fun g => 0 < g) (constellationHeights T)).mp hpos).imp
        (fun {_ _} h => by linarith)
    have hlt : (constellationHeights T).Pairwise (· < ·) :=
      List.isChain_iff_pairwise.mp hchain
    have hnodup : ((orderedPositiveRepresentatives T).map zeroHeight).Nodup :=
      hlt.imp (fun {_ _} h => ne_of_lt h)
    have hinj := List.inj_on_of_nodup_map hnodup
    have hmem_ord : ∀ τ : {ρ : ℂ // IsNontrivialZetaZero ρ},
        τ ∈ positiveRepresentatives T → τ ∈ orderedPositiveRepresentatives T := by
      intro τ hτ
      exact List.mem_toFinset.mp (by rw [orderedPositiveRepresentatives_toFinset T]; exact hτ)
    exact hσne (hinj (hmem_ord σ hσmem) (hmem_ord ρ hρ) hσim)
  · intro hline
    exact constellationGaps_pos_of_critical_line T hline

end RhGap

/-!
## Audit d'axiomes — écarts de la constellation
-/

#print axioms RhGap.constellationHeights_length
#print axioms RhGap.constellationGaps_length
#print axioms RhGap.constellationHeights_pairwise_le
#print axioms RhGap.constellationGaps_nonneg
#print axioms RhGap.constellationGaps_sum
#print axioms RhGap.constellationWindowHeights_eq
#print axioms RhGap.constellationWindow_length
#print axioms RhGap.constellationWindowHeights_length
#print axioms RhGap.constellationWindowGaps_length
#print axioms RhGap.constellationWindowHeights_pairwise_le
#print axioms RhGap.constellationWindowGaps_nonneg
#print axioms RhGap.constellationWindowGaps_sum
#print axioms RhGap.five_zero_window_is_complete
#print axioms RhGap.distinct_same_height_off_critical_line
#print axioms RhGap.constellationHeights_pairwise_lt_of_critical_line
#print axioms RhGap.constellationGaps_pos_of_critical_line
#print axioms RhGap.isNontrivialZetaZero_reflectConj
#print axioms RhGap.off_critical_line_gives_height_collision
#print axioms RhGap.constellation_gaps_pos_iff_critical_line
