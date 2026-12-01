/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZeroReconstructedMetaPattern

/-!
# Round 26-B4 — le porteur (carrier) réel du bloc ordonné

Ce module fournit le PORTEUR arithmétique du bloc ordonné de pattern : le bloc réel
`patternBlockOf p gnat n k` (positions premières véritables, gaps véritables), muni de
deux ÉTATS DE BORD explicites (entrée / sortie), et démontre que le déséquilibre entre
les familles de gaps `2` (`5→1`) et `4` (`1→5`) à l'intérieur d'un bloc est une pure
QUANTITÉ DE BORD, invariante par jonction de blocs adjacents. C'est un fait de
comptabilité de chemin dans le graphe fini `{1,5}` : rien ici ne concerne une amplitude,
un poids complexe ou une "voix" — uniquement le porteur combinatoire.

`rh_claimed = false` partout ; aucune borne sur B4 n'est établie ici.
-/

open Finset

namespace RhGap

noncomputable section

/-- État de bord d'ENTRÉE du bloc réel commençant à l'indice `n` : la classe mod 6 du
premier `p n`. -/
def blockEntryState (n : ℕ) : ℕ := p n % 6

/-- État de bord de SORTIE du bloc réel de longueur `k` commençant à `n` : la classe
mod 6 du premier `p (n + k)`, c'est-à-dire l'état juste APRÈS le bloc. -/
def blockExitState (n k : ℕ) : ℕ := p (n + k) % 6

/-- Poids numérique d'un état de la grammaire : le côté `5` compte `1`, le côté `1`
compte `0`. Sert uniquement à exprimer le déséquilibre `4 − 2` comme une différence de
poids de bord. -/
def stateWeight (s : ℕ) : ℤ := if s = 5 then 1 else 0

/-- Nombre de pas de famille `c` (classe de gap mod 6) à l'intérieur du bloc réel de
longueur `k` commençant à `n`. -/
def changeCount (c n k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => gnat (n + i) % 6 = c)).card

/-! ## Réalité et ordre du bloc -/

/-- **(T1) Réalité des occurrences.** Chaque position du bloc réel est un nombre
premier véritable. -/
theorem realOrderedBlock_occurrences_prime (n k : ℕ) (i : Fin k) :
    Nat.Prime ((patternBlockOf p gnat n k).position i) := by
  simpa [patternBlockOf] using p_prime (n + i.1)

/-- **(T2) L'ordre interne du bloc est le véritable ordre premier.** -/
theorem realOrderedBlock_order_strictMono (n k : ℕ) (i j : Fin k) (hij : i.1 < j.1) :
    (patternBlockOf p gnat n k).position i < (patternBlockOf p gnat n k).position j := by
  simp only [patternBlockOf]
  exact p_strictMono (by omega)

/-- **(T3) Adjacence des bords.** Le bord de sortie d'un bloc EST le bord d'entrée du
bloc suivant — égalité définitionnelle. -/
theorem real_blocks_adjacent_boundary (n k₁ : ℕ) :
    blockExitState n k₁ = blockEntryState (n + k₁) := rfl

/-! ## Le lemme clé : changement signé ponctuel -/

/-- **(T4) Changement signé ponctuel — LEMME CLÉ.** Le pas de poids `weight(p_{m+1}) −
weight(p_m)` est exactement `[famille 4] − [famille 2]` au pas `m`. -/
theorem signed_change_eq (m : ℕ) (hm : 2 ≤ m) :
    stateWeight (p (m + 1) % 6) - stateWeight (p m % 6)
      = (if gnat m % 6 = 4 then (1 : ℤ) else 0)
        - (if gnat m % 6 = 2 then (1 : ℤ) else 0) := by
  have hstate := prime_mod6_state hm
  have hstate1 := prime_mod6_state (show 2 ≤ m + 1 by omega)
  have hproj := class_projection_complete hm
  have hclass := gnat_class_even (show 1 ≤ m by omega)
  obtain ⟨h0, h2, h4⟩ := hproj
  unfold stateWeight
  rcases hclass with hc | hc | hc
  · -- famille 0 : état conservé
    have heq : p (m + 1) % 6 = p m % 6 := h0.mp hc
    rw [heq]
    simp [hc]
  · -- famille 2 : 5 → 1
    have h51 := h2.mp hc
    rw [h51.1, h51.2]
    simp [hc]
  · -- famille 4 : 1 → 5
    have h15 := h4.mp hc
    rw [h15.1, h15.2]
    simp [hc]

/-! ## Recursion pour `changeCount` -/

/-- **(T5) Récursion de `changeCount`.** -/
theorem changeCount_succ (c n k : ℕ) :
    changeCount c n (k + 1)
      = changeCount c n k + (if gnat (n + k) % 6 = c then 1 else 0) := by
  unfold changeCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

/-! ## La loi de bord -/

/-- **(T6) Loi de bord — l'imbalance de familles dépend UNIQUEMENT des deux états de
bord.** -/
theorem real_block_change_imbalance_boundary (n k : ℕ) (hn : 2 ≤ n) :
    (changeCount 4 n k : ℤ) - (changeCount 2 n k : ℤ)
      = stateWeight (blockExitState n k) - stateWeight (blockEntryState n) := by
  induction k with
  | zero =>
      unfold changeCount blockExitState blockEntryState
      simp
  | succ k ih =>
      have hstep := signed_change_eq (n + k) (by omega)
      rw [changeCount_succ 4 n k, changeCount_succ 2 n k]
      push_cast
      have hexit : blockExitState n (k + 1) = p (n + k + 1) % 6 := rfl
      have hexit0 : blockExitState n k = p (n + k) % 6 := rfl
      rw [hexit]
      rw [hexit0] at ih
      have : p (n + k + 1) = p (n + k) + gnat (n + k) := by
        unfold gnat
        have hlt : p (n + k) ≤ p (n + k + 1) := (p_strictMono.monotone (Nat.le_succ (n+k)))
        omega
      -- combine using hstep, ih
      have hstep' := hstep
      omega

/-! ## Corollaire de borne -/

/-- **(T7) Corollaire de borne.** L'imbalance de familles à l'intérieur de tout bloc
réel est bornée par `1` en valeur absolue. -/
theorem real_block_change_imbalance_le_one (n k : ℕ) (hn : 2 ≤ n) :
    |(changeCount 4 n k : ℤ) - (changeCount 2 n k : ℤ)| ≤ 1 := by
  rw [real_block_change_imbalance_boundary n k hn]
  unfold stateWeight
  split_ifs <;> norm_num

/-! ## Runs de maintenance -/

/-- **(T8) Les runs de maintenance (famille 0) préservent l'état.** -/
theorem state_preserved_of_maintenance_run
    {n : ℕ} (hn : 2 ≤ n) (a b : ℕ) (hab : a ≤ b)
    (h : ∀ t, a ≤ t → t < b → gnat (n + t) % 6 = 0) :
    p (n + b) % 6 = p (n + a) % 6 := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
      have ht0 : gnat (n + b) % 6 = 0 := h b hab (Nat.lt_succ_self b)
      have hprev : p (n + b) % 6 = p (n + a) % 6 :=
        ih (fun t hat htb => h t hat (by omega))
      have hn' : 2 ≤ n + b := by omega
      have heq : p (n + b + 1) % 6 = p (n + b) % 6 :=
        (class_projection_complete hn').1.mp ht0
      have hshift : n + (b + 1) = n + b + 1 := by omega
      rw [hshift, heq, hprev]

/-! ## Le théorème d'alternance -/

/-- **(T9) Théorème d'alternance — le squelette des changements alterne.** Entre deux
pas non-maintenance consécutifs (séparés uniquement par des pas de maintenance), l'un
est de famille `2` et l'autre de famille `4`, jamais deux fois la même. -/
theorem real_block_change_skeleton_alternates
    {n : ℕ} (hn : 2 ≤ n) {i j : ℕ} (hij : i < j)
    (hi : gnat (n + i) % 6 ≠ 0) (hj : gnat (n + j) % 6 ≠ 0)
    (hbetween : ∀ t, i < t → t < j → gnat (n + t) % 6 = 0) :
    (gnat (n + i) % 6 = 2 ∧ gnat (n + j) % 6 = 4)
      ∨ (gnat (n + i) % 6 = 4 ∧ gnat (n + j) % 6 = 2) := by
  have hmaint : p (n + j) % 6 = p (n + (i + 1)) % 6 := by
    apply state_preserved_of_maintenance_run hn (i + 1) j (by omega)
    intro t hat htb
    exact hbetween t (by omega) htb
  have hni : 2 ≤ n + i := by omega
  have hci := gnat_class_even (show 1 ≤ n + i by omega)
  have hcj := gnat_class_even (show 1 ≤ n + j by omega)
  have hproji := class_projection_complete hni
  have hshift : n + (i + 1) = n + i + 1 := by omega
  rw [hshift] at hmaint
  rcases hci with hci0 | hci2 | hci4
  · exact absurd hci0 hi
  · -- famille 2 en i : p(n+i)=5, p(n+i+1)=1
    left
    refine ⟨hci2, ?_⟩
    have h51 := hproji.2.1.mp hci2
    have hpj1 : p (n + i + 1) % 6 = 1 := h51.2
    have hpj : p (n + j) % 6 = 1 := by rw [hmaint, hpj1]
    have hnj : 2 ≤ n + j := by omega
    have hprojj := class_projection_complete hnj
    rcases hcj with hcj0 | hcj2 | hcj4
    · exact absurd hcj0 hj
    · exact absurd (hprojj.2.1.mp hcj2).1 (by omega)
    · exact hcj4
  · -- famille 4 en i : p(n+i)=1, p(n+i+1)=5
    right
    refine ⟨hci4, ?_⟩
    have h15 := hproji.2.2.mp hci4
    have hpj1 : p (n + i + 1) % 6 = 5 := h15.2
    have hpj : p (n + j) % 6 = 5 := by rw [hmaint, hpj1]
    have hnj : 2 ≤ n + j := by omega
    have hprojj := class_projection_complete hnj
    rcases hcj with hcj0 | hcj2 | hcj4
    · exact absurd hcj0 hj
    · exact hcj2
    · exact absurd (hprojj.2.2.mp hcj4).1 (by omega)

/-! ## Jonction des blocs -/

/-- **(T10) Jonction — les comptages s'additionnent.** -/
theorem changeCount_join (c n k₁ k₂ : ℕ) :
    changeCount c n (k₁ + k₂) = changeCount c n k₁ + changeCount c (n + k₁) k₂ := by
  induction k₂ with
  | zero => simp [changeCount]
  | succ k₂ ih =>
      have hidx : k₁ + (k₂ + 1) = (k₁ + k₂) + 1 := by omega
      rw [hidx, changeCount_succ c n (k₁ + k₂), ih, changeCount_succ c (n + k₁) k₂]
      have hidx2 : n + (k₁ + k₂) = n + k₁ + k₂ := by omega
      rw [hidx2]
      ring

/-- **(T11) Jonction reconstruit le bloc plus grand, au niveau des champs.** -/
theorem real_blocks_join_eq (n k₁ k₂ : ℕ) :
    (∀ i : Fin k₁, ∀ h : i.1 < k₁ + k₂,
        (patternBlockOf p gnat n (k₁ + k₂)).position ⟨i.1, h⟩
          = (patternBlockOf p gnat n k₁).position i
      ∧ (patternBlockOf p gnat n (k₁ + k₂)).gap ⟨i.1, h⟩
          = (patternBlockOf p gnat n k₁).gap i
      ∧ (patternBlockOf p gnat n (k₁ + k₂)).relation ⟨i.1, h⟩
          = (patternBlockOf p gnat n k₁).relation i)
  ∧ (∀ i : Fin k₂, ∀ h : k₁ + i.1 < k₁ + k₂,
        (patternBlockOf p gnat n (k₁ + k₂)).position ⟨k₁ + i.1, h⟩
          = (patternBlockOf p gnat (n + k₁) k₂).position i
      ∧ (patternBlockOf p gnat n (k₁ + k₂)).gap ⟨k₁ + i.1, h⟩
          = (patternBlockOf p gnat (n + k₁) k₂).gap i
      ∧ (patternBlockOf p gnat n (k₁ + k₂)).relation ⟨k₁ + i.1, h⟩
          = (patternBlockOf p gnat (n + k₁) k₂).relation i) := by
  constructor
  · intro i h
    simp only [patternBlockOf]
    trivial
  · intro i h
    have heq : n + (k₁ + i.1) = n + k₁ + i.1 := by omega
    simp only [patternBlockOf, heq]
    trivial

/-! ## L'alternance est indifférente à la position de la frontière de bloc -/

/-- **(T12) La jonction préserve l'ordre des changements.** L'alternance des familles
`2`/`4` ne dépend pas de l'endroit où l'on trace la frontière entre deux blocs joints —
instance directe de (T9). -/
theorem real_blocks_join_preserves_change_order
    {n : ℕ} (hn : 2 ≤ n) (k₁ : ℕ) {i j : ℕ} (hi1 : i < k₁) (hj1 : k₁ ≤ j)
    (hij : i < j)
    (hi : gnat (n + i) % 6 ≠ 0) (hj : gnat (n + j) % 6 ≠ 0)
    (hbetween : ∀ t, i < t → t < j → gnat (n + t) % 6 = 0) :
    (gnat (n + i) % 6 = 2 ∧ gnat (n + j) % 6 = 4)
      ∨ (gnat (n + i) % 6 = 4 ∧ gnat (n + j) % 6 = 2) :=
  real_block_change_skeleton_alternates hn hij hi hj hbetween

/-! ## Recollement effectif de la loi de bord (ajout d'audit du principal)

(T12) est une INSTANCE directe de (T9) : ses hypothèses `hi1`/`hj1` ne sont pas consommées.
Elle documente que l'alternance ne dépend pas de l'endroit où l'on trace la frontière, mais
n'apporte aucun contenu mathématique nouveau. Le vrai énoncé de recollement est (T13). -/

/-- **(T13) Recollement exact de l'imbalance.** L'imbalance d'un bloc joint est la SOMME
des imbalances de ses deux moitiés : les contributions intérieures se télescopent au
raccord et seules les frontières survivent. C'est le passage local → global effectif. -/
theorem real_block_imbalance_join (n k₁ k₂ : ℕ) :
    ((changeCount 4 n (k₁ + k₂) : ℤ) - (changeCount 2 n (k₁ + k₂) : ℤ))
      = ((changeCount 4 n k₁ : ℤ) - (changeCount 2 n k₁ : ℤ))
        + ((changeCount 4 (n + k₁) k₂ : ℤ) - (changeCount 2 (n + k₁) k₂ : ℤ)) := by
  rw [changeCount_join 4 n k₁ k₂, changeCount_join 2 n k₁ k₂]
  push_cast
  ring

/-! ## Portée exacte : le comptage est aveugle à l'ordre intérieur -/

/-- **(T14) NÉGATIF — l'imbalance ne sépare pas les intérieurs.** Deux blocs réels ayant
les mêmes états de bord ont la MÊME imbalance, quelles que soient leurs histoires
intérieures : longueurs et positions des runs de maintenance, ordre des changements,
longueur du bloc. Le comptage de familles est donc une donnée de FRÉQUENCE, aveugle à
l'ordre réel ; seuls les champs `position`/`gap`/`relation` du bloc séparent ces cas.

C'est la limite de portée exacte de (T6) : elle interdit d'utiliser l'imbalance seule
comme marque distinctive d'un bloc, et rejoue au niveau du porteur la leçon du
checkpoint 33 sur les descriptions réduites à des intensités. -/
theorem imbalance_cannot_separate_block_interiors
    (n₁ k₁ n₂ k₂ : ℕ) (h₁ : 2 ≤ n₁) (h₂ : 2 ≤ n₂)
    (hentry : blockEntryState n₁ = blockEntryState n₂)
    (hexit : blockExitState n₁ k₁ = blockExitState n₂ k₂) :
    (changeCount 4 n₁ k₁ : ℤ) - (changeCount 2 n₁ k₁ : ℤ)
      = (changeCount 4 n₂ k₂ : ℤ) - (changeCount 2 n₂ k₂ : ℤ) := by
  rw [real_block_change_imbalance_boundary n₁ k₁ h₁,
    real_block_change_imbalance_boundary n₂ k₂ h₂, hentry, hexit]

end

end RhGap
