/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26B4CompleteGrammarOfflineBlindness
import RhGapCriterion.PrimeDeterminedZeroCompleteGrammar

/-!
# Correctif F4b — restauration des rigidités grammaticales sur les objets actuels

## Diagnostic exact que ce module compile

L'audit des neuf niveaux (écarts → transitions → patterns → familles → successions →
ordre → entrée/sortie → occurrences → méta-pattern) établit que les LOIS de la
grammaire canonique existent et sont fidèles côté premier (`prime_mod6_state`,
`gap_mod6_exhaustive`, `class_projection_complete`, `pattern_is_grammar_path`,
`pattern_family_closure`, `meta_pattern_grammar_finite`,
`real_block_change_imbalance_boundary`) et côté reconstruit
(`zero_reconstructed_relations_eq`, `zero_reconstructed_patterns_eq_of_object`,
`zero_reconstructed_families_eq`).

Deux amputations sont pourtant réelles, et ce module les corrige ou les certifie.

### Amputation 1 — `CompleteGrammarBlock` est un enregistrement SANS loi

`CompleteGrammarBlock` (Tour 10S) ne possède que des champs de DONNÉES. Son
constructeur `completeGrammarBlockOf` accepte un triplet `(count, pos, gap)`
ARBITRAIRE. Aucune loi ne relie les champs `gaps`, `transitions`, `family`,
`entry`, `exitState` entre eux à l'intérieur de l'objet : la loi de projection
mutuelle `class_projection_complete` — le cœur de la rigidité — vit à côté de
l'objet, jamais dedans. Un théorème énoncé sur l'objet seul ne voit donc que des
données libres.

§1 restaure la loi DANS l'objet, sans créer une seconde grammaire : `GrammarRigid`
est un prédicat sur `CompleteGrammarBlock` dont chaque clause est EXACTEMENT une loi
déjà prouvée du programme, réutilisée verbatim. §2 prouve que le bloc premier
canonique et le bloc reconstruit depuis les zéros la satisfont tous les deux. §3
prouve que le prédicat n'est PAS automatique : un triplet arbitraire le viole. La
rigidité est donc du contenu, pas une tautologie de typage.

### Amputation 2 — `G^Z` n'a JAMAIS reçu la loi de projection

La grammaire interne des zéros (Tour 10T) a été construite ex nihilo. Son état de
membre `zeroMemberState` vaut `1` exactement sur la droite critique
(`zeroMemberState_eq_one_iff_critical_line`, garde du Tour 10X) ; sa famille
`zeroFamilyOf P := P.relations` est la liste des transitions ELLE-MÊME ; et il
n'existe AUCUN analogue de `class_projection_complete` reliant l'écart de hauteur
interne à la transition. Recherche historique `git log --all -S` sur
`zeroClassProjection`, `zeroGapClass`, `zeroGapFamily`, `zero_class_projection` :
aucun résultat. Recherche sur `zeroMemberState` / `zeroFamilyOf` : première
apparition `2528aabb` (Tour 10T), sous la forme actuelle. La rigidité n'a donc pas
été PERDUE ici : elle n'a jamais été présente. Il n'existe pas de commit de
régression à restaurer.

§4 certifie cette amputation par des théorèmes, plutôt que par une prose de rapport :
la famille de `G^Z` est littéralement ses transitions (dégénérescence), la transition
de `G^Z` est aveugle à la hauteur, et les DEUX directions de la loi de projection
mutuelle sont réfutées sur `G^Z` par témoins explicites.

### Reclassification du Tour 10Z

§5 compile la classification correcte : sur le bloc reconstruit, l'aveuglement
hors ligne du Tour 10Z et la rigidité grammaticale restaurée sont VRAIS
SIMULTANÉMENT. L'aveuglement est un corollaire de `M^Z = M` (MATH-F2, CLOSED) ; il
ne mesure aucune faiblesse de la grammaire. `PROOF_OF_BLINDNESS_OF_THE_TESTED_OBJECTS`,
jamais `REFUTATION_OF_THE_SEMANTIC_GRAMMAR`.

`0 sorry`, `0 admit`, aucun nouvel axiome. `rh_claimed = false`.
-/

open Finset BigOperators

noncomputable section

namespace RhGap

/-! ## §1 — La loi restaurée DANS l'objet de grammaire complet

Aucune seconde grammaire n'est créée : `GrammarRigid` est un `Prop` sur l'objet
`CompleteGrammarBlock` déjà existant, et chacune de ses clauses est la forme
bloc-locale d'une loi déjà compilée dans `Basic.lean`, `TransformDecomposition.lean`
ou `Round26B4RealOrderedBlockCarrier.lean`. -/

/-- État de la grammaire à l'indice interne `i` d'un bloc, `0 ≤ i ≤ k`. Pour `i < k`
c'est la classe mod 6 de la position portée par le bloc ; pour `i = k` c'est l'état
de sortie déjà porté par le champ `exitState`. Aucun état nouveau n'est introduit :
les `k + 1` états d'un bloc de longueur `k` sont exactement ses `k` positions et son
bord de sortie. -/
def blockState {n k : ℕ} (B : CompleteGrammarBlock n k) (i : ℕ) : ℕ :=
  if h : i < k then B.positions ⟨i, h⟩ % 6 else B.exitState

/-- Nombre de pas de famille `c` à l'intérieur du bloc, lu sur le champ `gaps` de
l'objet lui-même (et non sur une suite externe). -/
def blockFamilyCount {n k : ℕ} (B : CompleteGrammarBlock n k) (c : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter (fun i => B.gaps i % 6 = c)).card

/-- **La loi grammaticale, restaurée comme propriété de l'objet.** Les cinq clauses
sont, dans l'ordre : les états sont dans le graphe fini `Q = {1, 5}` ; chaque écart
appartient à exactement une famille primitive de `{0, 2, 4}` ; l'écart et la
transition d'états se DÉTERMINENT MUTUELLEMENT (c'est la clause qui portait la
rigidité et qui manquait à l'objet) ; le champ `transitions` est exactement l'arête
du graphe fini lue sur les deux états ; et le déséquilibre des familles `4` et `2`
est une pure quantité de bord.

Aucune clause n'est un axiome ni une hypothèse de recherche : chacune est une loi
déjà prouvée du programme, ici seulement ATTACHÉE à l'objet. -/
structure GrammarRigid {n k : ℕ} (B : CompleteGrammarBlock n k) : Prop where
  /-- Les états du bloc vivent dans le graphe fini `Q = {1, 5}` (`prime_mod6_state`). -/
  state_binary : ∀ i ≤ k, blockState B i = 1 ∨ blockState B i = 5
  /-- Chaque écart appartient à EXACTEMENT une famille primitive
  (`pattern_family_closure`). -/
  family_closure : ∀ i : Fin k, ∃! c, c ∈ ({0, 2, 4} : Finset ℕ) ∧ B.gaps i % 6 = c
  /-- **La clause de rigidité.** Écart et transition d'états se déterminent
  mutuellement, dans les deux sens (`class_projection_complete`). -/
  class_projection : ∀ i : Fin k,
    (B.gaps i % 6 = 0 ↔ blockState B (i.1 + 1) = blockState B i.1) ∧
    (B.gaps i % 6 = 2 ↔ (blockState B i.1 = 5 ∧ blockState B (i.1 + 1) = 1)) ∧
    (B.gaps i % 6 = 4 ↔ (blockState B i.1 = 1 ∧ blockState B (i.1 + 1) = 5))
  /-- Le champ `transitions` est exactement l'arête du graphe fini
  (`transformOf_edge_correspondence`). -/
  transition_edge : ∀ i : Fin k,
    (B.transitions i = Transform6.tau11 ↔
      (blockState B i.1 = 1 ∧ blockState B (i.1 + 1) = 1)) ∧
    (B.transitions i = Transform6.tau15 ↔
      (blockState B i.1 = 1 ∧ blockState B (i.1 + 1) = 5)) ∧
    (B.transitions i = Transform6.tau51 ↔
      (blockState B i.1 = 5 ∧ blockState B (i.1 + 1) = 1)) ∧
    (B.transitions i = Transform6.tau55 ↔
      (blockState B i.1 = 5 ∧ blockState B (i.1 + 1) = 5))
  /-- Le déséquilibre des familles `4` et `2` est une quantité de bord
  (`real_block_change_imbalance_boundary`). -/
  boundary_law :
    (blockFamilyCount B 4 : ℤ) - (blockFamilyCount B 2 : ℤ)
      = stateWeight (blockState B k) - stateWeight (blockState B 0)

/-! ## §2 — Le bloc premier canonique et le bloc reconstruit portent la loi -/

/-- Les `k + 1` états du bloc premier canonique sont exactement les classes mod 6
des `k + 1` premiers de la fenêtre. -/
theorem prime_blockState_eq (n k i : ℕ) (hik : i ≤ k) :
    blockState (completeGrammarBlockOf piCount p gnat n k) i = p (n + i) % 6 := by
  unfold blockState
  by_cases h : i < k
  · rw [dif_pos h]; rfl
  · have hi : i = k := le_antisymm hik (Nat.le_of_not_lt h)
    subst hi
    rw [dif_neg h]
    rfl

/-- L'état initial du bloc premier EST le bord d'entrée `blockEntryState`. -/
theorem prime_blockState_zero (n k : ℕ) :
    blockState (completeGrammarBlockOf piCount p gnat n k) 0 = blockEntryState n := by
  rw [prime_blockState_eq n k 0 (Nat.zero_le k)]
  rfl

/-- L'état terminal du bloc premier EST le bord de sortie `blockExitState`. -/
theorem prime_blockState_last (n k : ℕ) :
    blockState (completeGrammarBlockOf piCount p gnat n k) k = blockExitState n k := by
  rw [prime_blockState_eq n k k (le_refl k)]
  rfl

/-- Le comptage de famille lu sur l'objet EST le comptage `changeCount` déjà
compilé sur le porteur réel — pas un second compteur. -/
theorem prime_blockFamilyCount_eq_changeCount (n k c : ℕ) :
    blockFamilyCount (completeGrammarBlockOf piCount p gnat n k) c = changeCount c n k := by
  unfold blockFamilyCount changeCount
  rw [Finset.card_filter, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if gnat (n + i) % 6 = c then 1 else 0) k

/-- **Le bloc de grammaire complet premier canonique porte la loi (vérifié
machine).** Chaque clause est déchargée par la loi canonique correspondante déjà
compilée ; aucune n'est reprouvée depuis zéro et aucune n'est supposée. -/
theorem prime_completeGrammarBlock_rigid (n k : ℕ) (hn : 2 ≤ n) :
    GrammarRigid (completeGrammarBlockOf piCount p gnat n k) where
  state_binary := by
    intro i _
    rw [prime_blockState_eq n k i ‹i ≤ k›]
    exact prime_mod6_state (by omega)
  family_closure := by
    intro i
    have h : (completeGrammarBlockOf piCount p gnat n k).gaps i = gnat (n + i.1) := rfl
    rw [h]
    exact pattern_family_closure (by omega)
  class_projection := by
    intro i
    have hgap : (completeGrammarBlockOf piCount p gnat n k).gaps i = gnat (n + i.1) := rfl
    have hi : blockState (completeGrammarBlockOf piCount p gnat n k) i.1 = p (n + i.1) % 6 :=
      prime_blockState_eq n k i.1 (le_of_lt i.2)
    have hi1 : blockState (completeGrammarBlockOf piCount p gnat n k) (i.1 + 1)
        = p (n + (i.1 + 1)) % 6 := prime_blockState_eq n k (i.1 + 1) i.2
    have hshift : n + (i.1 + 1) = n + i.1 + 1 := by omega
    rw [hgap, hi, hi1, hshift]
    exact class_projection_complete (by omega)
  transition_edge := by
    intro i
    have htr : (completeGrammarBlockOf piCount p gnat n k).transitions i
        = transformOf (p (n + i.1) % 6) (p (n + i.1 + 1) % 6) := rfl
    have hi : blockState (completeGrammarBlockOf piCount p gnat n k) i.1 = p (n + i.1) % 6 :=
      prime_blockState_eq n k i.1 (le_of_lt i.2)
    have hi1 : blockState (completeGrammarBlockOf piCount p gnat n k) (i.1 + 1)
        = p (n + (i.1 + 1)) % 6 := prime_blockState_eq n k (i.1 + 1) i.2
    have hshift : n + (i.1 + 1) = n + i.1 + 1 := by omega
    rw [htr, hi, hi1, hshift]
    exact transformOf_edge_correspondence (prime_mod6_state (by omega))
      (prime_mod6_state (by omega))
  boundary_law := by
    rw [prime_blockFamilyCount_eq_changeCount, prime_blockFamilyCount_eq_changeCount,
      prime_blockState_last, prime_blockState_zero]
    exact real_block_change_imbalance_boundary n k hn

/-- **Le bloc de grammaire complet reconstruit depuis les zéros porte la MÊME loi
(vérifié machine).** Obtenu par transport le long de MATH-F2
(`zero_completeGrammarBlock_eq_prime_completeGrammarBlock`), jamais par une seconde
preuve. La grammaire reconstruite n'est donc pas un enregistrement libre : elle est
rigide, exactement au même titre que la grammaire première canonique. -/
theorem zero_completeGrammarBlock_rigid (n k : ℕ) (hn : 2 ≤ n) :
    GrammarRigid
      (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k) := by
  rw [zero_completeGrammarBlock_eq_prime_completeGrammarBlock n k]
  exact prime_completeGrammarBlock_rigid n k hn

/-! ## §3 — La loi n'est pas automatique : elle est du contenu -/

/-- **La rigidité restaurée est du CONTENU, pas une tautologie de typage (vérifié
machine).** Il existe un triplet `(count, pos, gap)` dont le bloc de grammaire
complet viole la loi. `completeGrammarBlockOf` accepte donc strictement plus
d'objets que la grammaire rigide : tout théorème énoncé sur l'objet nu — dont le
Tour 10Z — ne voit qu'un enregistrement libre, jamais la grammaire rigide. -/
theorem grammarRigid_not_automatic (n : ℕ) :
    ¬ GrammarRigid (completeGrammarBlockOf (fun _ => 0) (fun _ => 0) (fun _ => 0) n 1) := by
  intro h
  have h0 := h.state_binary 0 (by norm_num)
  simp [blockState, completeGrammarBlockOf] at h0

/-! ## §4 — Certification de l'amputation réelle : `G^Z` n'a pas la loi

Ces théorèmes ne dégradent aucun acquis du Tour 10T. Ils localisent EXACTEMENT ce
qui manque à la grammaire interne des zéros pour porter la rigidité première. -/

/-- **Dégénérescence du niveau FAMILLE dans `G^Z` (vérifié machine).** La famille
d'une fenêtre de la constellation EST la liste de ses transitions. Côté premier la
famille est la classe `gnat n % 6 ∈ {0, 2, 4}`, une projection DIFFÉRENTE des
transitions et reliée à elles par `class_projection_complete`. Côté zéros, la
famille ne porte aucune information au-delà des transitions : le niveau FAMILLE de
`G^Z` est dégénéré, pas seulement incomplet. -/
theorem zeroGrammar_family_eq_transitions (S : ZeroSource) (T : ℝ) (n k : ℕ) :
    (zeroConstellationGrammarBlockOf S T n k).family
      = (zeroConstellationGrammarBlockOf S T n k).transitions := rfl

/-- **La transition de `G^Z` est aveugle à la hauteur (vérifié machine).** Elle ne
dépend que du statut des deux membres vis-à-vis de la droite critique. Deux couples
de membres ayant le même statut ont la même transition, QUELLES QUE SOIENT leurs
hauteurs — donc quel que soit leur écart de hauteur interne. C'est la raison exacte
pour laquelle aucun analogue de `class_projection_complete` ne peut exister sur
`G^Z` tel que défini. -/
theorem zeroMemberTransition_height_blind {ρ σ ρ' σ' : ℂ}
    (hρ : ρ.re = 1 / 2 ↔ ρ'.re = 1 / 2) (hσ : σ.re = 1 / 2 ↔ σ'.re = 1 / 2) :
    zeroMemberTransition ρ σ = zeroMemberTransition ρ' σ' := by
  have hst : ∀ z w : ℂ, (z.re = 1 / 2 ↔ w.re = 1 / 2) →
      zeroMemberState z = zeroMemberState w := by
    intro z w hzw
    by_cases hz : z.re = 1 / 2
    · rw [(zeroMemberState_eq_one_iff_critical_line z).mpr hz,
        (zeroMemberState_eq_one_iff_critical_line w).mpr (hzw.mp hz)]
    · rw [(zeroMemberState_eq_five_iff_off_critical_line z).mpr hz,
        (zeroMemberState_eq_five_iff_off_critical_line w).mpr (fun hc => hz (hzw.mpr hc))]
  unfold zeroMemberTransition
  rw [hst ρ ρ' hρ, hst σ σ' hσ]

/-- **Première direction réfutée : sur `G^Z`, la transition NE DÉTERMINE PAS
l'écart interne (vérifié machine).** Deux couples de membres réalisent la même
transition avec des écarts de hauteur internes différents. Côté premier, l'énoncé
correspondant est FAUX : `class_projection_complete` détermine la classe de l'écart
depuis la transition. -/
theorem GZ_transition_does_not_determine_internal_gap :
    ∃ ρ σ ρ' σ' : ℂ,
      zeroMemberTransition ρ σ = zeroMemberTransition ρ' σ' ∧
      σ.im - ρ.im ≠ σ'.im - ρ'.im := by
  refine ⟨⟨1 / 2, 0⟩, ⟨1 / 2, 1⟩, ⟨1 / 2, 0⟩, ⟨1 / 2, 2⟩, ?_, by norm_num⟩
  exact zeroMemberTransition_height_blind (by simp) (by simp)

/-- **Seconde direction réfutée : sur `G^Z`, l'écart interne NE DÉTERMINE PAS la
transition (vérifié machine).** Deux couples de membres ont le même écart de hauteur
interne et des transitions différentes. Côté premier, l'énoncé correspondant est
FAUX : `class_projection_complete` détermine la transition depuis la classe de
l'écart.

Avec le théorème précédent, la loi de projection mutuelle — le cœur de la rigidité
grammaticale — est réfutée dans LES DEUX SENS sur `G^Z`. C'est la localisation
exacte de l'amputation. -/
theorem GZ_internal_gap_does_not_determine_transition :
    ∃ ρ σ ρ' σ' : ℂ,
      σ.im - ρ.im = σ'.im - ρ'.im ∧
      zeroMemberTransition ρ σ ≠ zeroMemberTransition ρ' σ' := by
  refine ⟨⟨1 / 2, 0⟩, ⟨1 / 2, 1⟩, ⟨1 / 2, 0⟩, ⟨1 / 3, 1⟩, by norm_num, ?_⟩
  have h1 : zeroMemberState (⟨1 / 2, 0⟩ : ℂ) = 1 :=
    (zeroMemberState_eq_one_iff_critical_line _).mpr (by simp)
  have h2 : zeroMemberState (⟨1 / 2, 1⟩ : ℂ) = 1 :=
    (zeroMemberState_eq_one_iff_critical_line _).mpr (by simp)
  have h3 : zeroMemberState (⟨1 / 3, 1⟩ : ℂ) = 5 :=
    (zeroMemberState_eq_five_iff_off_critical_line _).mpr (by norm_num)
  unfold zeroMemberTransition
  rw [h1, h2, h3]
  decide

/-! ## §5 — Reclassification exacte du Tour 10Z -/

/-- **Classification correcte du Tour 10Z (vérifié machine).** Sur le bloc de
grammaire complet reconstruit, l'aveuglement hors ligne du Tour 10Z et la rigidité
grammaticale restaurée sont VRAIS SIMULTANÉMENT.

L'aveuglement n'est donc pas une faiblesse de la grammaire : c'est un corollaire de
`M^Z = M` (MATH-F2, CLOSED), qui identifie le triplet reconstruit au triplet premier
AVANT que la grammaire ne soit formée, et efface à ce moment l'identité des membres.
Le Tour 10Z est `PROOF_OF_BLINDNESS_OF_THE_TESTED_OBJECTS` ; il n'est ni
`REFUTATION_OF_THE_SEMANTIC_GRAMMAR`, ni une réfutation de A, B ou C. -/
theorem offline_blindness_coexists_with_restored_rigidity
    (T : ℝ) (n k : ℕ) (hn : 2 ≤ n)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hmem : ρ ∈ positiveRepresentatives T)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k
        = completeGrammarBlockOf piCount p gnat n k) ∧
      GrammarRigid
        (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k) :=
  ⟨offline_member_leaves_complete_grammar_unchanged T n k hmem hoff,
    zero_completeGrammarBlock_rigid n k hn⟩

end RhGap

/-!
## Audit d'axiomes — correctif F4b
-/

#print axioms RhGap.prime_blockState_eq
#print axioms RhGap.prime_blockFamilyCount_eq_changeCount
#print axioms RhGap.prime_completeGrammarBlock_rigid
#print axioms RhGap.zero_completeGrammarBlock_rigid
#print axioms RhGap.grammarRigid_not_automatic
#print axioms RhGap.zeroGrammar_family_eq_transitions
#print axioms RhGap.zeroMemberTransition_height_blind
#print axioms RhGap.GZ_transition_does_not_determine_internal_gap
#print axioms RhGap.GZ_internal_gap_does_not_determine_transition
#print axioms RhGap.offline_blindness_coexists_with_restored_rigidity
