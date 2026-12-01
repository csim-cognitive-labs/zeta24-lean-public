/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.TiltDriftLaw

/-!
# Tour 21 — circulation signée sur l'état complet : décision

Ce module exécute la décision du Tour 21 (`docs/Strategie_Fondatrice_Recherche_RH.md`,
§24 + §31) : l'innovation signée `J` (équivalente à `ΔT_n` modulo le cobord
grammatical borné, Tour 19) admet-elle un potentiel `Φ` sur l'état complet avec
circulation nulle, SANS supposer ce qu'on veut borner ?

Résultat en deux théorèmes, chacun de portée EXACTE (leçon du Round 9A —
aucune généralisation au-delà des witnesses) :

1. **OBSTRUCTION (négatif, witnesses réels).**
   `circulation_obstruction_quantized_complete_state` : pour TOUTE quantisation
   `q` de la coordonnée de densité qui ne sépare pas les paires de witnesses
   `(31,37,41)` / `(61,67,71)` — en particulier la cellule décimale
   `⌊log₁₀ p⌋`, instance `circulation_obstruction_decade_cells` — il n'existe
   AUCUN couple potentiel + reste `(Φ, ρ)` DÉTERMINÉS PAR LE PROFIL QUANTISÉ
   (états grammaticaux, gap, gap précédent, cellules de densité) qui porte
   `ΔT_n` exactement. Witnesses : `n = 10` (29,31,37 : chemin 5→1→1, motif de
   gaps (2,6), décade 1) et `n = 17` (59,61,67 : MÊME chemin, MÊME motif,
   MÊME décade), avec `ΔT_10 = 6 − log 31 ≠ 6 − log 61 = ΔT_17`, et les
   profils successeurs (n = 11 vs n = 18) également égaux. La classe fermée
   est EXACTEMENT : « potentiels et restes fonctions du profil quantisé
   (fenêtre ≤ 2, classes mod 6, valeurs de gaps, cellules de densité qui
   confondent les witnesses) ». Rien de plus n'est fermé.

2. **EFFONDREMENT DE LA CLASSE CONTINUE (transfert exact).**
   `exact_circulation_transfers_potential_bound_to_T` : si un potentiel exact
   à circulation nulle existe sur l'état complet CONTINU (`ΔT_n = Φ(n+1) − Φ(n)`,
   ce que l'état fidèle permet toujours TAUTOLOGIQUEMENT via `Φ = T`), alors
   `T_b − T_a = Φ(b) − Φ(a)` télescope EXACTEMENT, et toute borne sur `Φ` se
   transfère à `T` : `|T_b − T_a| ≤ 2·sup|Φ|`. Conséquence lue dans les deux
   sens : un `Φ` NON TAUTOLOGIQUE (borné par les canaux de densité,
   sous-exponentiellement) fournirait immédiatement la borne du canal T —
   c'est-à-dire LEMMA-T-SPECTRAL-RIGIDITY lui-même (force RH via Théorème E).
   La circulation nulle continue non tautologique N'EST PAS une route plus
   faible que RH : elle est la cible.

Décision du Tour : `CIRCULATION_OBSTRUCTION_PROVED` pour la classe quantisée
nommée ; la classe continue est prouvée équivalente à la cible ouverte (aucune
route intermédiaire). Aucun nombre fini de cycles n'est utilisé pour fermer
quoi que ce soit : les deux théorèmes sont des énoncés à tout périmètre.
`rh_claimed = false`.
-/

open Finset BigOperators

namespace RhGap

/-! ## 0. Valeurs de premiers nécessaires aux witnesses (p₆ … p₁₉) -/

/-- Pas élémentaire : si `p k = a`, `b` premier, `a < b`, et aucun premier
strictement entre `a` et `b`, alors `p (k+1) = b`. -/
theorem p_step {k a b : ℕ} (ha : p k = a) (hb : Nat.Prime b) (hab : a < b)
    (hcomp : ∀ m, a < m → m < b → ¬ Nat.Prime m) : p (k + 1) = b := by
  have h1 : p k < p (k + 1) := p_strictMono (Nat.lt_succ_self k)
  have h2 : p (k + 1) ≤ b := p_succ_le_of_prime_gt hb (by rw [ha]; exact hab)
  rw [ha] at h1
  rcases lt_or_eq_of_le h2 with hlt | heq
  · exact absurd (p_prime (k + 1)) (hcomp _ h1 hlt)
  · exact heq

/-- Le septième nombre premier est 17. -/
theorem p_six : p 6 = 17 :=
  p_step p_five (by norm_num) (by norm_num)
    (by intro m h1 h2; interval_cases m <;> norm_num)

/-- Le huitième nombre premier est 19. -/
theorem p_seven : p 7 = 19 :=
  p_step p_six (by norm_num) (by norm_num)
    (by intro m h1 h2; interval_cases m <;> norm_num)

/-- Le neuvième nombre premier est 23. -/
theorem p_eight : p 8 = 23 :=
  p_step p_seven (by norm_num) (by norm_num)
    (by intro m h1 h2; interval_cases m <;> norm_num)

/-- Le dixième nombre premier est 29. -/
theorem p_nine : p 9 = 29 :=
  p_step p_eight (by norm_num) (by norm_num)
    (by intro m h1 h2; interval_cases m <;> norm_num)

/-- Le onzième nombre premier est 31. -/
theorem p_ten : p 10 = 31 :=
  p_step p_nine (by norm_num) (by norm_num)
    (by intro m h1 h2; interval_cases m <;> norm_num)

/-- Le douzième nombre premier est 37. -/
theorem p_eleven : p 11 = 37 :=
  p_step p_ten (by norm_num) (by norm_num)
    (by intro m h1 h2; interval_cases m <;> norm_num)

/-- Le treizième nombre premier est 41. -/
theorem p_twelve : p 12 = 41 :=
  p_step p_eleven (by norm_num) (by norm_num)
    (by intro m h1 h2; interval_cases m <;> norm_num)

/-- Le quatorzième nombre premier est 43. -/
theorem p_thirteen : p 13 = 43 :=
  p_step p_twelve (by norm_num) (by norm_num)
    (by intro m h1 h2; interval_cases m <;> norm_num)

/-- Le quinzième nombre premier est 47. -/
theorem p_fourteen : p 14 = 47 :=
  p_step p_thirteen (by norm_num) (by norm_num)
    (by intro m h1 h2; interval_cases m <;> norm_num)

/-- Le seizième nombre premier est 53. -/
theorem p_fifteen : p 15 = 53 :=
  p_step p_fourteen (by norm_num) (by norm_num)
    (by intro m h1 h2; interval_cases m <;> norm_num)

/-- Le dix-septième nombre premier est 59. -/
theorem p_sixteen : p 16 = 59 :=
  p_step p_fifteen (by norm_num) (by norm_num)
    (by intro m h1 h2; interval_cases m <;> norm_num)

/-- Le dix-huitième nombre premier est 61. -/
theorem p_seventeen : p 17 = 61 :=
  p_step p_sixteen (by norm_num) (by norm_num)
    (by intro m h1 h2; interval_cases m <;> norm_num)

/-- Le dix-neuvième nombre premier est 67. -/
theorem p_eighteen : p 18 = 67 :=
  p_step p_seventeen (by norm_num) (by norm_num)
    (by intro m h1 h2; interval_cases m <;> norm_num)

/-- Le vingtième nombre premier est 71. -/
theorem p_nineteen : p 19 = 71 :=
  p_step p_eighteen (by norm_num) (by norm_num)
    (by intro m h1 h2; interval_cases m <;> norm_num)

/-! ## 1. Structure : tout potentiel + reste télescope le long des chemins -/

/-- **Théorème de structure (identité exacte, généralise
`path_coboundary_identity_v2`).** Pour TOUT potentiel `Φ` et TOUT reste `r`,
si `J n = Φ(n+1) − Φ(n) + r n`, alors la somme de `J` le long de tout chemin
vaut la différence de bord de `Φ` plus la somme des restes : aucun terme
n'échappe, aucun n'est compté deux fois. -/
theorem path_potential_remainder_identity
    (J Phi r : ℕ → ℝ)
    (hJ : ∀ n, J n = Phi (n + 1) - Phi n + r n) :
    ∀ a b : ℕ, a ≤ b →
      ∑ n ∈ Finset.Ico a b, J n
        = Phi b - Phi a + ∑ n ∈ Finset.Ico a b, r n := by
  intro a b hab
  induction b with
  | zero =>
      have : a = 0 := Nat.le_zero.mp hab
      subst this; simp
  | succ b ih =>
      rcases Nat.lt_or_ge a (b + 1) with hlt | hge
      · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
        rw [Finset.sum_Ico_succ_top hab', Finset.sum_Ico_succ_top hab',
            ih hab', hJ b]
        ring
      · have : a = b + 1 := le_antisymm hab hge
        subst this; simp

/-! ## 2. Le profil quantisé de l'état complet et ses witnesses réels -/

/-- Profil quantisé de l'état complet à la position `n` : états grammaticaux
`(p_n, p_{n+1}) mod 6`, gap courant, gap précédent (fenêtre d'ordre local),
cellules de densité quantisées `q(p_n)`, `q(p_{n+1})`. La quantisation `q`
est un PARAMÈTRE : le théorème d'obstruction vaut pour toute `q` qui confond
les witnesses. -/
noncomputable def circulationProfile (q : ℕ → ℕ) (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (p n % 6, p (n + 1) % 6, gnat n, gnat (n - 1), q (p n), q (p (n + 1)))

/-- **Witnesses : les profils de `n = 10` et `n = 17` coïncident** pour toute
quantisation qui confond `(31, 61)` et `(37, 67)` : même chemin grammatical
5→1→1, même motif de gaps (2, 6), mêmes cellules. -/
theorem witness_profiles_equal_10_17 (q : ℕ → ℕ)
    (hq1 : q (p 10) = q (p 17)) (hq2 : q (p 11) = q (p 18)) :
    circulationProfile q 10 = circulationProfile q 17 := by
  unfold circulationProfile
  have e1 : p 10 % 6 = p 17 % 6 := by rw [p_ten, p_seventeen]
  have e2 : p 11 % 6 = p 18 % 6 := by rw [p_eleven, p_eighteen]
  have e3 : gnat 10 = gnat 17 := by
    unfold gnat; rw [p_ten, p_eleven, p_seventeen, p_eighteen]
  have e4 : gnat 9 = gnat 16 := by
    unfold gnat; rw [p_nine, p_ten, p_sixteen, p_seventeen]
  simp only [show (10 : ℕ) - 1 = 9 from rfl, show (17 : ℕ) - 1 = 16 from rfl,
    show (10 : ℕ) + 1 = 11 from rfl, show (17 : ℕ) + 1 = 18 from rfl]
  rw [e1, e2, e3, e4, hq1, hq2]

/-- **Witnesses successeurs : les profils de `n = 11` et `n = 18` coïncident
aussi** (chemin 1→5, gap 4, gap précédent 6, mêmes cellules) : le PAS ENTIER
`n → n+1` des deux witnesses vit dans les mêmes classes de profil. -/
theorem witness_profiles_equal_11_18 (q : ℕ → ℕ)
    (hq2 : q (p 11) = q (p 18)) (hq3 : q (p 12) = q (p 19)) :
    circulationProfile q 11 = circulationProfile q 18 := by
  unfold circulationProfile
  have e1 : p 11 % 6 = p 18 % 6 := by rw [p_eleven, p_eighteen]
  have e2 : p 12 % 6 = p 19 % 6 := by rw [p_twelve, p_nineteen]
  have e3 : gnat 11 = gnat 18 := by
    unfold gnat; rw [p_eleven, p_twelve, p_eighteen, p_nineteen]
  have e4 : gnat 10 = gnat 17 := by
    unfold gnat; rw [p_ten, p_eleven, p_seventeen, p_eighteen]
  simp only [show (11 : ℕ) - 1 = 10 from rfl, show (18 : ℕ) - 1 = 17 from rfl,
    show (11 : ℕ) + 1 = 12 from rfl, show (18 : ℕ) + 1 = 19 from rfl]
  rw [e1, e2, e3, e4, hq2, hq3]

/-- **Les incréments des witnesses diffèrent** : `ΔT_10 = 6 − log 31` et
`ΔT_17 = 6 − log 61` (par `T_increment_eq_gap_residual`), et `log` est
injectif sur les premiers. -/
theorem witness_increments_differ :
    Tmode 11 - Tmode 10 ≠ Tmode 18 - Tmode 17 := by
  rw [show (11 : ℕ) = 10 + 1 from rfl, show (18 : ℕ) = 17 + 1 from rfl,
      T_increment_eq_gap_residual (by norm_num : (1 : ℕ) ≤ 10),
      T_increment_eq_gap_residual (by norm_num : (1 : ℕ) ≤ 17)]
  have g10 : (g 10 : ℝ) = 6 := by
    have h : g 10 = 6 := by
      have hh : (p 11 : ℤ) - (p 10 : ℤ) = 6 := by rw [p_ten, p_eleven]; norm_num
      exact hh
    rw [h]; norm_num
  have g17 : (g 17 : ℝ) = 6 := by
    have h : g 17 = 6 := by
      have hh : (p 18 : ℤ) - (p 17 : ℤ) = 6 := by
        rw [p_seventeen, p_eighteen]; norm_num
      exact hh
    rw [h]; norm_num
  rw [g10, g17, p_ten, p_seventeen]
  intro hcontra
  have hlog : Real.log 31 = Real.log 61 := by
    have := hcontra
    push_cast at this ⊢
    linarith
  have h31 : (31 : ℝ) = 61 := by
    have hpos : (0 : ℝ) < 31 := by norm_num
    exact Real.log_injOn_pos (by norm_num) (by norm_num) hlog
  norm_num at h31

/-! ## 3. Décision (négatif) : obstruction de la classe quantisée -/

/-- **THÉORÈME D'OBSTRUCTION (Tour 21, format `T_increment_not_grammar_function`,
vérifié machine).** Pour TOUTE quantisation `q` de la densité qui confond les
witnesses (`q(31)=q(61)`, `q(37)=q(67)`, `q(41)=q(71)`), il n'existe AUCUN
couple `(Φ, ρ)` de potentiel et reste DÉTERMINÉS PAR LE PROFIL QUANTISÉ tel que
`ΔT_n = Φ(profil(n+1)) − Φ(profil(n)) + ρ(profil(n))` pour tout `n ≥ 2`.
La classe fermée est EXACTEMENT celle-là : potentiels à information finie par
échelle (profil : états mod 6, gap, gap précédent, cellules de densité
confondant les witnesses), reste inclus. Toute quantisation qui échappe à
l'obstruction DOIT séparer chaque paire de répétitions de motifs — c'est-à-dire
porter la coordonnée de densité exacte : voir le théorème de transfert. -/
theorem circulation_obstruction_quantized_complete_state (q : ℕ → ℕ)
    (hq1 : q (p 10) = q (p 17)) (hq2 : q (p 11) = q (p 18))
    (hq3 : q (p 12) = q (p 19)) :
    ¬ ∃ (Phi rho : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℝ),
        ∀ n, 2 ≤ n →
          Tmode (n + 1) - Tmode n
            = Phi (circulationProfile q (n + 1)) - Phi (circulationProfile q n)
              + rho (circulationProfile q n) := by
  rintro ⟨Phi, rho, h⟩
  have h10 := h 10 (by norm_num)
  have h17 := h 17 (by norm_num)
  have e1 : circulationProfile q (10 + 1) = circulationProfile q (17 + 1) :=
    witness_profiles_equal_11_18 q hq2 hq3
  have e0 : circulationProfile q 10 = circulationProfile q 17 :=
    witness_profiles_equal_10_17 q hq1 hq2
  rw [e0, e1] at h10
  exact witness_increments_differ (h10.trans h17.symm)

/-- **Instance décimale concrète (vérifiée machine).** La cellule de densité
décimale `q = ⌊log₁₀ ·⌋ = Nat.log 10` confond les witnesses (31, 37, 41, 61,
67, 71 sont tous dans la décade 1) : l'obstruction s'applique. C'est la
quantisation effectivement utilisée par la partition en classes du programme
(cellules de densité du Round 10 / Tour 19). -/
theorem circulation_obstruction_decade_cells :
    ¬ ∃ (Phi rho : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℝ),
        ∀ n, 2 ≤ n →
          Tmode (n + 1) - Tmode n
            = Phi (circulationProfile (Nat.log 10) (n + 1))
              - Phi (circulationProfile (Nat.log 10) n)
              + rho (circulationProfile (Nat.log 10) n) := by
  apply circulation_obstruction_quantized_complete_state
  · rw [p_ten, p_seventeen]; decide
  · rw [p_eleven, p_eighteen]; decide
  · rw [p_twelve, p_nineteen]; decide

/-! ## 4. Décision (transfert) : la classe continue s'effondre sur la cible -/

/-- **THÉORÈME DE TRANSFERT (Tour 21, vérifié machine).** Si un potentiel exact
à circulation nulle existe (`ΔT_n = Φ(n+1) − Φ(n)`, `r ≡ 0`) — ce que l'état
complet fidèle permet toujours TAUTOLOGIQUEMENT (`Φ = Tmode` convient,
`tautological_potential_exists`) — alors `T` télescope contre `Φ` EXACTEMENT et
toute borne de `Φ` se transfère à `T` : `|T_b − T_a| ≤ 2·K` dès que `|Φ| ≤ K`
sur le chemin. Lecture imposée par la doctrine : un `Φ` NON TAUTOLOGIQUE
(borné par les canaux de densité, sous-exponentiellement en l'échelle) rendrait
le canal T borné de la même façon — c'est LEMMA-T-SPECTRAL-RIGIDITY (force RH
via Théorème E). La circulation nulle continue non tautologique N'EST PAS une
route intermédiaire : elle EST la cible ouverte. -/
theorem exact_circulation_transfers_potential_bound_to_T
    (Phi : ℕ → ℝ) (K : ℝ)
    (hpot : ∀ n, 1 ≤ n → Tmode (n + 1) - Tmode n = Phi (n + 1) - Phi n)
    (hbound : ∀ n, 1 ≤ n → |Phi n| ≤ K) :
    ∀ a b : ℕ, 1 ≤ a → a ≤ b → |Tmode b - Tmode a| ≤ 2 * K := by
  intro a b ha hab
  have htel : Tmode b - Tmode a = Phi b - Phi a := by
    have hsum : ∀ m, a ≤ m → Tmode m - Tmode a = Phi m - Phi a := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m ham ih =>
          have h1 : 1 ≤ m := le_trans ha ham
          have hstep := hpot m h1
          linarith
    exact hsum b hab
  rw [htel]
  have h1 := hbound a ha
  have h2 := hbound b (le_trans ha hab)
  have h3 : |Phi b - Phi a| ≤ |Phi b| + |Phi a| := by
    have := abs_add_le (Phi b) (-Phi a)
    simpa [sub_eq_add_neg] using this
  calc |Phi b - Phi a| ≤ |Phi b| + |Phi a| := h3
    _ ≤ K + K := by linarith
    _ = 2 * K := by ring

/-- **Le potentiel tautologique existe toujours (vérifié machine).** `Φ = Tmode`
réalise la circulation nulle avec reste identiquement nul — c'est la raison
pour laquelle l'existence SEULE d'un potentiel exact sur l'état complet fidèle
n'a AUCUN contenu : tout le contenu est dans la borne non tautologique de `Φ`
(critère de non-tautologie du Tour 21). -/
theorem tautological_potential_exists :
    ∃ Phi : ℕ → ℝ, ∀ n, 1 ≤ n →
      Tmode (n + 1) - Tmode n = Phi (n + 1) - Phi n :=
  ⟨Tmode, fun _ _ => rfl⟩

end RhGap

/-!
## Audit d'axiomes (Tour 21)
-/

#print axioms RhGap.p_step
#print axioms RhGap.p_six
#print axioms RhGap.p_seven
#print axioms RhGap.p_eight
#print axioms RhGap.p_nine
#print axioms RhGap.p_ten
#print axioms RhGap.p_eleven
#print axioms RhGap.p_twelve
#print axioms RhGap.p_thirteen
#print axioms RhGap.p_fourteen
#print axioms RhGap.p_fifteen
#print axioms RhGap.p_sixteen
#print axioms RhGap.p_seventeen
#print axioms RhGap.p_eighteen
#print axioms RhGap.p_nineteen
#print axioms RhGap.path_potential_remainder_identity
#print axioms RhGap.witness_profiles_equal_10_17
#print axioms RhGap.witness_profiles_equal_11_18
#print axioms RhGap.witness_increments_differ
#print axioms RhGap.circulation_obstruction_quantized_complete_state
#print axioms RhGap.circulation_obstruction_decade_cells
#print axioms RhGap.exact_circulation_transfers_potential_bound_to_T
#print axioms RhGap.tautological_potential_exists
