/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.Round23TerminalClosure
import RhGapCriterion.TransformDecomposition
import RhGapCriterion.InvariantTransport
import RhGapCriterion.ZetaSmoothedUnsmoothingP5

/-!
# Round 24 — transport exact du méta-pattern complet depuis les positions et gaps zéros

Ce module clôt le Tour 24 : `𝒵 → Π_𝒵 → π_𝒵 → p_n^𝒵 → g_n^𝒵` (Tour 23) est prolongé aux
objets structurels complets — relations, patterns, familles, ordre réel, champs
arithmétiques (`π`, `θ`, `ψ`), innovation exacte de gap, modes `T/B/O`, et partition
d'énergie.

Chaque objet `zeroReconstructed*` est défini en appliquant le CONSTRUCTEUR canonique
déjà prouvé (`prime_mod6_state`, `class_projection_complete`, `transformOf`,
`pattern_family_closure`, `θm`, `piReal`, `S6`/`Tmode`/`Bmode`/`Omode`, `aT`,
`energyTerm`/`VTkernel`) à la suite reconstruite du Tour 23
(`zerosPrimePosition`, `zerosPrimeGap`, `zerosPrimeCount`) — jamais comme alias direct
de sa cible. L'égalité avec l'objet canonique premier se déduit à chaque fois par
réécriture le long de `zeros_prime_positions_eq_prime_positions`,
`zeros_prime_gaps_eq_prime_gaps`, `zeros_prime_count_eq_prime_count` (Tour 23) et de
`g_eq_gnat_cast` (Tour 19, `TransformDecomposition.lean`).

Claim boundary : rien ici ne prouve RH. Ce sont des théorèmes de TRANSPORT/ÉGALITÉ —
les objets reconstruits depuis le Tour 23 coïncident EXACTEMENT avec les objets
premiers canoniques déjà prouvés ailleurs dans le programme. Aucun résultat existant
n'est modifié ; aucune seconde classification n'est introduite. `rh_claimed = false`.
-/

open Finset BigOperators

noncomputable section

namespace RhGap

/-! ## 5.0 — Théorème universel de transport extensionnel (correctif Round 24)

Le Tour 24 initial transportait huit objets NOMMÉS un par un. Ce correctif ajoute un
théorème de portée universelle : toute construction déterministe `F` appliquée aux
suites reconstruites du Tour 23 (positions, gaps, éventuellement comptage) coïncide
EXACTEMENT avec la même construction appliquée aux suites premières canoniques. Ce
théorème ne remplace aucune instance explicite déjà prouvée (5.1–5.8 restent valides
et inchangées) ; il garantit que TOUTE définition canonique actuelle OU FUTURE
construite depuis les mêmes données est transportée sans perte — y compris des
objets qui ne portent pas encore de nom dans ce fichier (classificateur de pattern,
de famille, d'ordre, de paire ou de cycle plus riche que ceux déjà nommés). La
preuve n'utilise que `zeros_prime_positions_eq_prime_positions`,
`zeros_prime_gaps_eq_prime_gaps`, `funext` — jamais une hypothèse d'égalité cible.
-/

/-- **Round 24 correctif — transport universel (vérifié machine).** Toute
construction déterministe `F` des DEUX suites reconstruites du Tour 23 (positions,
gaps) coïncide avec la même construction appliquée aux suites premières
canoniques. -/
theorem zero_reconstructed_any_derived_object_eq
    {α : Type} (F : (ℕ → ℕ) → (ℕ → ℕ) → α) :
    F zerosPrimePosition zerosPrimeGap = F p gnat := by
  have hpos : zerosPrimePosition = p := funext zeros_prime_positions_eq_prime_positions
  have hgap : zerosPrimeGap = gnat := funext zeros_prime_gaps_eq_prime_gaps
  rw [hpos, hgap]

/-- **Round 24 correctif — transport universel avec comptage (vérifié machine).**
Variante pour les constructions dépendant EN PLUS du comptage reconstruit
(`zerosPrimeCount`/`piCount`) — par exemple les densités et les classificateurs
indexés par le comptage. -/
theorem zero_reconstructed_any_count_position_gap_object_eq
    {α : Type} (F : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → α) :
    F zerosPrimeCount zerosPrimePosition zerosPrimeGap = F piCount p gnat := by
  have hcount : zerosPrimeCount = piCount := funext zeros_prime_count_eq_prime_count
  have hpos : zerosPrimePosition = p := funext zeros_prime_positions_eq_prime_positions
  have hgap : zerosPrimeGap = gnat := funext zeros_prime_gaps_eq_prime_gaps
  rw [hcount, hpos, hgap]

/-! ## 5.1 — Relations -/

/-- Relation primitive `Transform6` obtenue depuis les positions reconstruites du
Tour 23 (constructeur canonique `transformOf` appliqué à `zerosPrimePosition`, PAS un
alias direct de `transformOf (p n % 6) (p (n+1) % 6)`). -/
noncomputable def zeroReconstructedRelationOf (n : ℕ) : Transform6 :=
  transformOf (zerosPrimePosition n % 6) (zerosPrimePosition (n + 1) % 6)

/-- **Round 24 — relations (vérifié machine).** Les états mod 6 et les quatre
relations primitives obtenues à partir des positions reconstruites du Tour 23 sont
EXACTEMENT ceux de la suite première canonique. Consomme
`zeros_prime_positions_eq_prime_positions`, `zeros_prime_gaps_eq_prime_gaps` et les
constructeurs canoniques `prime_mod6_state` / `class_projection_complete` /
`transformOf`. -/
theorem zero_reconstructed_relations_eq (n : ℕ) (hn : 2 ≤ n) :
    (zerosPrimePosition n % 6 = 1 ∨ zerosPrimePosition n % 6 = 5) ∧
    (zerosPrimeGap n % 6 = 0 ↔
        zerosPrimePosition (n + 1) % 6 = zerosPrimePosition n % 6) ∧
    (zerosPrimeGap n % 6 = 2 ↔
        (zerosPrimePosition n % 6 = 5 ∧ zerosPrimePosition (n + 1) % 6 = 1)) ∧
    (zerosPrimeGap n % 6 = 4 ↔
        (zerosPrimePosition n % 6 = 1 ∧ zerosPrimePosition (n + 1) % 6 = 5)) ∧
    zeroReconstructedRelationOf n = transformOf (p n % 6) (p (n + 1) % 6) := by
  have hpos : zerosPrimePosition n = p n := zeros_prime_positions_eq_prime_positions n
  have hpos1 : zerosPrimePosition (n + 1) = p (n + 1) :=
    zeros_prime_positions_eq_prime_positions (n + 1)
  have hgap : zerosPrimeGap n = gnat n := zeros_prime_gaps_eq_prime_gaps n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpos]; exact prime_mod6_state hn
  · rw [hpos, hpos1, hgap]; exact (class_projection_complete hn).1
  · rw [hpos, hpos1, hgap]; exact (class_projection_complete hn).2.1
  · rw [hpos, hpos1, hgap]; exact (class_projection_complete hn).2.2
  · unfold zeroReconstructedRelationOf; rw [hpos, hpos1]

/-! ## 5.2 — Patterns -/

/-- **Round 24 — patterns (vérifié machine).** Tout bloc ordonné d'écarts, sur
`k` positions consécutives à partir de `n ≥ 2`, construit depuis les positions et
gaps reconstruits du Tour 23 a les MÊMES indices, longueurs, positions, transitions
et gaps que le bloc canonique premier. Consomme `zero_reconstructed_relations_eq`
et `zeros_prime_gaps_eq_prime_gaps`. -/
theorem zero_reconstructed_patterns_eq (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    ∀ i < k,
      (zerosPrimePosition (n + i) % 6 = 1 ∨ zerosPrimePosition (n + i) % 6 = 5) ∧
      (zerosPrimeGap (n + i) % 6 = 0 ↔
          zerosPrimePosition (n + i + 1) % 6 = zerosPrimePosition (n + i) % 6) ∧
      (zerosPrimeGap (n + i) % 6 = 2 ↔
          (zerosPrimePosition (n + i) % 6 = 5 ∧
            zerosPrimePosition (n + i + 1) % 6 = 1)) ∧
      (zerosPrimeGap (n + i) % 6 = 4 ↔
          (zerosPrimePosition (n + i) % 6 = 1 ∧
            zerosPrimePosition (n + i + 1) % 6 = 5)) ∧
      zerosPrimePosition (n + i) = p (n + i) ∧
      zerosPrimeGap (n + i) = gnat (n + i) := by
  intro i hik
  have hn' : 2 ≤ n + i := by omega
  have hrel := zero_reconstructed_relations_eq (n + i) hn'
  exact ⟨hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1,
    zeros_prime_positions_eq_prime_positions (n + i),
    zeros_prime_gaps_eq_prime_gaps (n + i)⟩

/-! ## 5.2′ — Objet de pattern canonique (correctif Round 24)

`zero_reconstructed_patterns_eq` (5.2) n'établissait que des FAITS composant par
composant. Aucun objet Lean « pattern » n'existait encore dans le programme
(diagnostic préalable : recherche `structure.*[Pp]attern` négative hors de ce
fichier). `PatternBlock` est la représentation canonique neutre — indices,
positions, gaps, relations — d'un bloc ordonné d'écarts ; `patternBlockOf` est son
constructeur depuis une paire de suites `(pos, gap)` quelconque. -/

/-- Représentation canonique neutre d'un bloc ordonné de pattern sur `k` positions
consécutives à partir de `n` : indices, positions, gaps, relations `Transform6`. -/
structure PatternBlock (n k : ℕ) where
  index : Fin k → ℕ
  position : Fin k → ℕ
  gap : Fin k → ℕ
  relation : Fin k → Transform6

/-- Constructeur canonique du bloc de pattern à partir d'une paire de suites
`(pos, gap)` quelconque — jamais un alias direct de `p`/`gnat`. -/
noncomputable def patternBlockOf (pos gap : ℕ → ℕ) (n k : ℕ) : PatternBlock n k where
  index := fun i => n + i.1
  position := fun i => pos (n + i.1)
  gap := fun i => gap (n + i.1)
  relation := fun i => transformOf (pos (n + i.1) % 6) (pos (n + i.1 + 1) % 6)

/-- **Round 24 correctif — égalité d'OBJET pattern (vérifié machine).** Le bloc de
pattern construit depuis les suites reconstruites du Tour 23 EST (égalité de
structure, pas seulement composant par composant) le bloc construit depuis les
suites premières canoniques. Instance directe du théorème universel 5.0 : couvre
en particulier le champ `relation` (transitions `Transform6` sur tout le bloc),
qui n'était pas transporté par `zero_reconstructed_patterns_eq`. -/
theorem zero_reconstructed_pattern_object_eq (n k : ℕ) :
    patternBlockOf zerosPrimePosition zerosPrimeGap n k = patternBlockOf p gnat n k :=
  zero_reconstructed_any_derived_object_eq (fun pos gap => patternBlockOf pos gap n k)

/-- **Round 24 correctif — `zero_reconstructed_patterns_eq` redémontré comme
CONSÉQUENCE de l'égalité d'objet (vérifié machine).** Preuve indépendante,
n'utilisant QUE `zero_reconstructed_pattern_object_eq` (au lieu de
`zero_reconstructed_relations_eq` point par point) plus les constructeurs
canoniques `prime_mod6_state`/`class_projection_complete` côté premier : la
responsabilité « patterns » repose désormais sur une égalité d'objet unique, au
moins aussi forte que l'énoncé original (conservé séparément, inchangé). -/
theorem zero_reconstructed_patterns_eq_of_object (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    ∀ i < k,
      (zerosPrimePosition (n + i) % 6 = 1 ∨ zerosPrimePosition (n + i) % 6 = 5) ∧
      (zerosPrimeGap (n + i) % 6 = 0 ↔
          zerosPrimePosition (n + i + 1) % 6 = zerosPrimePosition (n + i) % 6) ∧
      (zerosPrimeGap (n + i) % 6 = 2 ↔
          (zerosPrimePosition (n + i) % 6 = 5 ∧
            zerosPrimePosition (n + i + 1) % 6 = 1)) ∧
      (zerosPrimeGap (n + i) % 6 = 4 ↔
          (zerosPrimePosition (n + i) % 6 = 1 ∧
            zerosPrimePosition (n + i + 1) % 6 = 5)) ∧
      zerosPrimePosition (n + i) = p (n + i) ∧
      zerosPrimeGap (n + i) = gnat (n + i) := by
  have hposk : (fun i : Fin (k + 1) => zerosPrimePosition (n + i.1)) =
      (fun i : Fin (k + 1) => p (n + i.1)) := by
    have h := congrArg (fun blk => blk.position) (zero_reconstructed_pattern_object_eq n (k + 1))
    simpa [patternBlockOf] using h
  have hgapk : (fun i : Fin (k + 1) => zerosPrimeGap (n + i.1)) =
      (fun i : Fin (k + 1) => gnat (n + i.1)) := by
    have h := congrArg (fun blk => blk.gap) (zero_reconstructed_pattern_object_eq n (k + 1))
    simpa [patternBlockOf] using h
  intro i hik
  have hi : i < k + 1 := by omega
  have hi1 : i + 1 < k + 1 := by omega
  have heqpos : zerosPrimePosition (n + i) = p (n + i) := congrFun hposk ⟨i, hi⟩
  have heqpos1 : zerosPrimePosition (n + i + 1) = p (n + i + 1) := by
    have h := congrFun hposk ⟨i + 1, hi1⟩
    simpa [add_assoc] using h
  have heqgap : zerosPrimeGap (n + i) = gnat (n + i) := congrFun hgapk ⟨i, hi⟩
  have hn' : 2 ≤ n + i := by omega
  refine ⟨?_, ?_, ?_, ?_, heqpos, heqgap⟩
  · rw [heqpos]; exact prime_mod6_state hn'
  · rw [heqpos, heqpos1, heqgap]; exact (class_projection_complete hn').1
  · rw [heqpos, heqpos1, heqgap]; exact (class_projection_complete hn').2.1
  · rw [heqpos, heqpos1, heqgap]; exact (class_projection_complete hn').2.2

/-! ## 5.3 — Familles -/

/-- **Round 24 — familles (vérifié machine).** Le classificateur canonique
`pattern_family_closure` appliqué aux gaps reconstruits du Tour 23 donne la MÊME
famille primitive unique que sur la suite canonique — aucune seconde classification
n'est introduite. -/
theorem zero_reconstructed_families_eq (n : ℕ) (hn : 1 ≤ n) :
    ∃! c, c ∈ ({0, 2, 4} : Finset ℕ) ∧ zerosPrimeGap n % 6 = c := by
  rw [zeros_prime_gaps_eq_prime_gaps]
  exact pattern_family_closure hn

/-! ## 5.3′ — Classificateur de famille universel (correctif Round 24)

Diagnostic préalable : `pattern_family_closure` (Basic.lean) est le SEUL
classificateur de famille formalisé en Lean dans le programme ; il ne définit que
la taxonomie primitive `{0, 2, 4} mod 6`. Aucun classificateur plus riche n'existe
— ce théorème ne prétend PAS que `pattern_family_closure` en soit un. Il garantit
au contraire que TOUT classificateur déterministe `C` (actuel ou futur, fini ou
non) appliqué aux suites de positions et de gaps reconstruites coïncide
exactement avec le même classificateur appliqué aux suites premières
canoniques. -/

/-- **Round 24 correctif — transport universel de tout classificateur de famille
(vérifié machine).** Instance directe du théorème universel 5.0. -/
theorem zero_reconstructed_family_classifier_eq
    {K : Type} (C : (ℕ → ℕ) → (ℕ → ℕ) → K) :
    C zerosPrimePosition zerosPrimeGap = C p gnat :=
  zero_reconstructed_any_derived_object_eq C

/-! ## 5.4 — Ordre réel -/

/-- **Round 24 — ordre réel (vérifié machine).** La suite de positions
reconstruites du Tour 23 EST (extensionnellement) la suite première canonique, donc
partage exactement son ordre strict total ; la suite de gaps reconstruite est
également ponctuellement identique. Aucune statistique de fréquence, de rang, de
distribution empirique ni de densité par famille n'intervient. -/
theorem zero_reconstructed_order_eq :
    zerosPrimePosition = p ∧
    StrictMono zerosPrimePosition ∧
    (∀ n : ℕ, zerosPrimeGap n = gnat n) := by
  have hfun : zerosPrimePosition = p := funext zeros_prime_positions_eq_prime_positions
  refine ⟨hfun, ?_, zeros_prime_gaps_eq_prime_gaps⟩
  rw [hfun]
  exact p_strictMono

/-! ## 5.4′ — Constructeur d'ordre universel (correctif Round 24)

`zero_reconstructed_order_eq` (5.4) établit UNE fonction d'ordre : la monotonie
stricte de la suite de positions. Ce n'est pas la seule responsabilité « ordre
réel » possible (rang, comparaison, tri, extraction de records dérivés). Ce
théorème garantit que TOUTE fonction d'ordre canonique `O` dérivée des positions
et des gaps produit exactement la même valeur sur la suite reconstruite du Tour
23 et sur la suite première canonique. -/

/-- **Round 24 correctif — transport universel de tout constructeur d'ordre
(vérifié machine).** Instance directe du théorème universel 5.0 ; la stricte
monotonie déjà établie (`zero_reconstructed_order_eq`) est conservée séparément,
inchangée, comme UN cas particulier de `O`. -/
theorem zero_reconstructed_order_constructor_eq
    {β : Type} (O : (ℕ → ℕ) → (ℕ → ℕ) → β) :
    O zerosPrimePosition zerosPrimeGap = O p gnat :=
  zero_reconstructed_any_derived_object_eq O

/-! ## 5.5 — Champs arithmétiques -/

/-- Version réelle du comptage reconstruit du Tour 23, construite EXACTEMENT comme
`piReal` mais depuis `zerosPrimeCount`. -/
noncomputable def zeroReconstructedPiReal (x : ℝ) : ℝ :=
  (zerosPrimeCount ⌊x⌋₊ : ℝ)

/-- `θ` reconstruit, construit EXACTEMENT comme `θm` mais depuis
`zerosPrimePosition`. -/
noncomputable def zeroReconstructedTheta (m : ℕ) : ℝ :=
  ∑ n ∈ range m, Real.log (zerosPrimePosition n)

/-- `ψ` reconstruit depuis les zéros (Tour 23-B, `psiRecoveredFromZeros`) — même
pipeline de reconstruction que `zerosWeightedCount` (`ZeroPrimeTerminalReconstruction`),
partie réelle. -/
noncomputable def zeroReconstructedPsi (x : ℝ) : ℝ :=
  (psiRecoveredFromZeros x).re

/-- **Round 24 — champs arithmétiques (vérifié machine).** Les quatre champs de
densité reconstruits depuis le Tour 23 coïncident EXACTEMENT avec leurs cibles
canoniques : comptage (`zerosPrimeCount = piCount`, Tour 23), `π` réel, `θ`, `ψ`.
Chaque égalité est dérivée de la MÊME suite première reconstruite, jamais d'une
hypothèse d'égalité de champs. Aucune densité par famille n'intervient. -/
theorem zero_reconstructed_density_fields_eq :
    (∀ n : ℕ, zerosPrimeCount n = piCount n) ∧
    (∀ x : ℝ, zeroReconstructedPiReal x = piReal x) ∧
    (∀ m : ℕ, zeroReconstructedTheta m = θm m) ∧
    (∀ x : ℝ, 2 ≤ x → zeroReconstructedPsi x = Chebyshev.psi x) := by
  refine ⟨zeros_prime_count_eq_prime_count, ?_, ?_, ?_⟩
  · intro x
    unfold zeroReconstructedPiReal piReal
    rw [zeros_prime_count_eq_prime_count]
  · intro m
    unfold zeroReconstructedTheta θm
    exact Finset.sum_congr rfl (fun n _ => by
      rw [zeros_prime_positions_eq_prime_positions])
  · intro x hx
    unfold zeroReconstructedPsi
    rw [psiRecoveredFromZeros_eq_psi hx]
    simp

/-! ## 5.6 — Innovation exacte de gap -/

/-- **Round 24 — innovation exacte (vérifié machine).** L'innovation de gap
reconstruite `zerosPrimeGap n − log (zerosPrimePosition n)` est EXACTEMENT
l'innovation canonique `gnat n − log (p n)` : la coordonnée exacte `p n` et le terme
`−log p n` restent visibles dans l'énoncé. -/
theorem zero_reconstructed_gap_innovation_eq (n : ℕ) :
    (zerosPrimeGap n : ℝ) - Real.log (zerosPrimePosition n) =
      (gnat n : ℝ) - Real.log (p n) := by
  rw [zeros_prime_gaps_eq_prime_gaps, zeros_prime_positions_eq_prime_positions]

/-- Contribution signée reconstruite (Tour 24), construite EXACTEMENT comme `aT`
mais depuis `zerosPrimeGap`/`zerosPrimePosition`. -/
noncomputable def zeroReconstructedSignedContribution (n : ℕ) : ℝ :=
  (zerosPrimeGap n : ℝ) - Real.log (zerosPrimePosition n)

/-- La contribution signée reconstruite coïncide avec la contribution canonique
`aT` (Tour 6/9A). Consomme `zero_reconstructed_gap_innovation_eq` et
`g_eq_gnat_cast` (Tour 19). -/
theorem zero_reconstructed_signed_contribution_eq_aT (n : ℕ) :
    zeroReconstructedSignedContribution n = aT n := by
  unfold zeroReconstructedSignedContribution aT
  rw [zero_reconstructed_gap_innovation_eq]
  have hcast : (gnat n : ℝ) = (g n : ℝ) := by exact_mod_cast (g_eq_gnat_cast n).symm
  rw [hcast]

/-! ## 5.7 — Modes -/

/-- Somme de classe mod 6 reconstruite, construite EXACTEMENT comme `S6` mais
depuis les gaps/positions/contributions reconstruits du Tour 24. -/
noncomputable def zeroReconstructedS6 (c m : ℕ) : ℝ :=
  ∑ n ∈ (range m).filter (fun n => zerosPrimeGap n % 6 = c),
    zeroReconstructedSignedContribution n

/-- Mode total reconstruit. -/
noncomputable def zeroReconstructedTmode (m : ℕ) : ℝ :=
  zeroReconstructedS6 0 m + zeroReconstructedS6 2 m + zeroReconstructedS6 4 m

/-- Mode répétition/changement reconstruit. -/
noncomputable def zeroReconstructedBmode (m : ℕ) : ℝ :=
  2 * zeroReconstructedS6 0 m - zeroReconstructedS6 2 m - zeroReconstructedS6 4 m

/-- Mode orientation reconstruit. -/
noncomputable def zeroReconstructedOmode (m : ℕ) : ℝ :=
  zeroReconstructedS6 2 m - zeroReconstructedS6 4 m

theorem zero_reconstructed_S6_eq (c m : ℕ) : zeroReconstructedS6 c m = S6 c m := by
  unfold zeroReconstructedS6 S6
  have hfilter :
      (range m).filter (fun n => zerosPrimeGap n % 6 = c) =
        (range m).filter (fun n => gnat n % 6 = c) := by
    apply Finset.filter_congr
    intro n _
    rw [zeros_prime_gaps_eq_prime_gaps]
  rw [hfilter]
  exact Finset.sum_congr rfl (fun n _ =>
    zero_reconstructed_signed_contribution_eq_aT n)

/-- **Round 24 — modes (vérifié machine).** Les modes `T`, `B`, `O` reconstruits
depuis les contributions signées, relations, patterns et familles du Tour 24
coïncident EXACTEMENT avec les modes canoniques (`Tmode`/`Bmode`/`Omode`, Round 4).
Réutilise `zero_reconstructed_signed_contribution_eq_aT` (qui consomme
`zero_reconstructed_gap_innovation_eq`), l'appartenance de classe étant celle
établie par `zero_reconstructed_relations_eq` / `zero_reconstructed_families_eq`
via `zeros_prime_gaps_eq_prime_gaps`. -/
theorem zero_reconstructed_modes_eq (m : ℕ) :
    zeroReconstructedTmode m = Tmode m ∧
    zeroReconstructedBmode m = Bmode m ∧
    zeroReconstructedOmode m = Omode m := by
  unfold zeroReconstructedTmode Tmode zeroReconstructedBmode Bmode
    zeroReconstructedOmode Omode
  rw [zero_reconstructed_S6_eq, zero_reconstructed_S6_eq, zero_reconstructed_S6_eq]
  exact ⟨rfl, rfl, rfl⟩

/-! ## 5.8 — Partition d'énergie -/

/-- Terme élémentaire du noyau d'énergie reconstruit, construit EXACTEMENT comme
`energyTerm` mais depuis la contribution signée et les positions reconstruites du
Tour 24 (PAS un alias direct de `energyTerm aT`). -/
noncomputable def zeroReconstructedEnergyTerm (X : ℝ) (m n : ℕ) : ℝ :=
  zeroReconstructedSignedContribution m * zeroReconstructedSignedContribution n *
    max (X - max ((zerosPrimePosition (m + 1) : ℝ)) ((zerosPrimePosition (n + 1) : ℝ))) 0

/-- Noyau d'énergie reconstruit, tronqué au périmètre `N`. -/
noncomputable def zeroReconstructedVTkernel (X : ℝ) (N : ℕ) : ℝ :=
  ∑ m ∈ range N, ∑ n ∈ range N, zeroReconstructedEnergyTerm X m n

theorem zero_reconstructed_energy_term_eq (X : ℝ) (m n : ℕ) :
    zeroReconstructedEnergyTerm X m n = energyTerm aT X m n := by
  unfold zeroReconstructedEnergyTerm energyTerm
  rw [zero_reconstructed_signed_contribution_eq_aT,
    zero_reconstructed_signed_contribution_eq_aT,
    zeros_prime_positions_eq_prime_positions, zeros_prime_positions_eq_prime_positions]

/-- **Round 24 — partition d'énergie (vérifié machine).** Le noyau d'énergie
reconstruit, SA partition par toute classification finie `κ` (couvrant en
particulier les classes de paires et de cycles, Round 9A/10), ses termes
diagonaux ET tous ses termes croisés coïncident EXACTEMENT avec ceux du noyau
canonique (`energyTerm aT` / `VTkernel aT`, Tour 19). Aucun terme croisé n'est
omis ni supposé nul : l'égalité est prouvée pour TOUTE paire `(m, n)`, diagonale ou
non. Réutilise `energy_kernel_class_partition` (Tour 19). -/
theorem zero_reconstructed_energy_partition_eq
    (X : ℝ) (N : ℕ) {K : Type} [DecidableEq K] [Fintype K] (κ : ℕ × ℕ → K) :
    (∀ m n : ℕ, zeroReconstructedEnergyTerm X m n = energyTerm aT X m n) ∧
    zeroReconstructedVTkernel X N = VTkernel aT X N ∧
    (∀ k : K,
        ∑ mn ∈ (range N ×ˢ range N).filter (fun mn => κ mn = k),
            zeroReconstructedEnergyTerm X mn.1 mn.2
          = ∑ mn ∈ (range N ×ˢ range N).filter (fun mn => κ mn = k),
              energyTerm aT X mn.1 mn.2) ∧
    (∑ k : K, ∑ mn ∈ (range N ×ˢ range N).filter (fun mn => κ mn = k),
        zeroReconstructedEnergyTerm X mn.1 mn.2)
      = zeroReconstructedVTkernel X N ∧
    (∀ n : ℕ, zeroReconstructedEnergyTerm X n n = energyTerm aT X n n) ∧
    (∀ m n : ℕ, m ≠ n → zeroReconstructedEnergyTerm X m n = energyTerm aT X m n) := by
  have hterm : ∀ m n : ℕ, zeroReconstructedEnergyTerm X m n = energyTerm aT X m n :=
    fun m n => zero_reconstructed_energy_term_eq X m n
  have hkernel : zeroReconstructedVTkernel X N = VTkernel aT X N := by
    unfold zeroReconstructedVTkernel VTkernel
    exact Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => hterm m n))
  have hclass : ∀ k : K,
      ∑ mn ∈ (range N ×ˢ range N).filter (fun mn => κ mn = k),
          zeroReconstructedEnergyTerm X mn.1 mn.2
        = ∑ mn ∈ (range N ×ˢ range N).filter (fun mn => κ mn = k),
            energyTerm aT X mn.1 mn.2 :=
    fun k => Finset.sum_congr rfl (fun mn _ => hterm mn.1 mn.2)
  have hpartition :
      (∑ k : K, ∑ mn ∈ (range N ×ˢ range N).filter (fun mn => κ mn = k),
          zeroReconstructedEnergyTerm X mn.1 mn.2)
        = zeroReconstructedVTkernel X N := by
    rw [Finset.sum_congr rfl (fun k _ => hclass k), hkernel]
    exact energy_kernel_class_partition aT X N κ
  exact ⟨hterm, hkernel, hclass, hpartition, fun n => hterm n n,
    fun m n _ => hterm m n⟩

/-! ## 5.10 — Classes de paires (correctif Round 24)

Diagnostic préalable : le SEUL classificateur de paires formalisé en Lean dans le
programme est le classificateur générique `κ : ℕ × ℕ → K` déjà consommé par
`energy_kernel_class_partition` (Tour 19) / `zero_reconstructed_energy_partition_eq`
(5.8). Round 9A/10 (mémoire du programme) a explicitement INVALIDÉ toute
prétention à un classificateur de paires Lean plus riche (les « 17 258 classes »
étaient un objet Python, jamais un théorème). Ce théorème couvre donc TOUTE
fonction déterministe `Fpair` construisant un classificateur de paires à partir
des positions et des gaps aux deux indices `(m, n)`. -/

/-- **Round 24 correctif — transport universel de tout classificateur de paires
(vérifié machine).** Instance directe du théorème universel 5.0, appliquée à un
couple d'indices fixé `(m, n)`. -/
theorem zero_reconstructed_pair_classes_eq
    {K : Type} (Fpair : ℕ → ℕ → ℕ → ℕ → K) (m n : ℕ) :
    Fpair (zerosPrimePosition m) (zerosPrimeGap m)
        (zerosPrimePosition n) (zerosPrimeGap n) =
      Fpair (p m) (gnat m) (p n) (gnat n) :=
  zero_reconstructed_any_derived_object_eq
    (fun pos gap => Fpair (pos m) (gap m) (pos n) (gap n))

/-- **Round 24 correctif — lien explicite entre l'égalité du classificateur de
paires ET l'égalité de la somme d'énergie une fois le MÊME `κ` fourni (vérifié
machine).** Les deux notions ne sont PAS confondues : l'égalité ponctuelle du
classificateur (`zero_reconstructed_pair_classes_eq`) et l'égalité GLOBALE de la
somme d'énergie sur la classe `κ⁻¹(k)` tout entière
(`zero_reconstructed_energy_partition_eq`, 5.8) sont ici explicitement composées
pour le MÊME `κ` construit depuis `Fpair`. -/
theorem zero_reconstructed_pair_classes_and_energy_eq
    {K : Type} [DecidableEq K] [Fintype K]
    (Fpair : ℕ → ℕ → ℕ → ℕ → K) (X : ℝ) (N : ℕ) :
    (∀ m n : ℕ,
        Fpair (zerosPrimePosition m) (zerosPrimeGap m)
            (zerosPrimePosition n) (zerosPrimeGap n) =
          Fpair (p m) (gnat m) (p n) (gnat n)) ∧
    (∀ k : K,
        ∑ mn ∈ (range N ×ˢ range N).filter
            (fun mn => Fpair (zerosPrimePosition mn.1) (zerosPrimeGap mn.1)
              (zerosPrimePosition mn.2) (zerosPrimeGap mn.2) = k),
            zeroReconstructedEnergyTerm X mn.1 mn.2
          = ∑ mn ∈ (range N ×ˢ range N).filter
              (fun mn => Fpair (p mn.1) (gnat mn.1) (p mn.2) (gnat mn.2) = k),
              energyTerm aT X mn.1 mn.2) := by
  have hpt : ∀ m n : ℕ,
      Fpair (zerosPrimePosition m) (zerosPrimeGap m)
          (zerosPrimePosition n) (zerosPrimeGap n) =
        Fpair (p m) (gnat m) (p n) (gnat n) :=
    fun m n => zero_reconstructed_pair_classes_eq Fpair m n
  refine ⟨hpt, ?_⟩
  intro k
  have hclass := (zero_reconstructed_energy_partition_eq X N
    (fun mn => Fpair (p mn.1) (gnat mn.1) (p mn.2) (gnat mn.2))).2.2.1 k
  have hfilter :
      (range N ×ˢ range N).filter
          (fun mn => Fpair (zerosPrimePosition mn.1) (zerosPrimeGap mn.1)
            (zerosPrimePosition mn.2) (zerosPrimeGap mn.2) = k) =
        (range N ×ˢ range N).filter
          (fun mn => Fpair (p mn.1) (gnat mn.1) (p mn.2) (gnat mn.2) = k) := by
    apply Finset.filter_congr
    intro mn _
    rw [hpt mn.1 mn.2]
  rw [hfilter]
  exact hclass

/-! ## 5.11 — Relations de cycles (correctif Round 24)

Diagnostic préalable : AUCUNE relation de cycle canonique n'est formalisée en
Lean dans le programme. La mémoire du programme (Round 9A/10) enregistre
explicitement `CYCLE_SEARCH_FINITE_NO_PROOF` puis
`INVALIDATED_BY_ROUND10_CORRECTION` pour toute prétention Python à une recherche
de cycle : il n'existe donc pas de « classificateur canonique plus riche » à
réutiliser. Ce théorème couvre TOUTE relation déterministe `Rcyc` (retour
cyclique, période, fermeture d'orbite) construite depuis les positions et les
gaps reconstruits, avec une période `d` explicite. -/

/-- **Round 24 correctif — transport universel de toute relation de cycle,
version classificatrice (vérifié machine).** Instance directe du théorème
universel 5.0. -/
theorem zero_reconstructed_cycle_relations_eq
    {K : Type} (Rcyc : ℕ → ℕ → ℕ → ℕ → ℕ → K) (m n period : ℕ) :
    Rcyc (zerosPrimePosition m) (zerosPrimeGap m)
        (zerosPrimePosition n) (zerosPrimeGap n) period =
      Rcyc (p m) (gnat m) (p n) (gnat n) period :=
  zero_reconstructed_any_derived_object_eq
    (fun pos gap => Rcyc (pos m) (gap m) (pos n) (gap n) period)

/-- **Round 24 correctif — transport universel de toute relation de cycle,
version propositionnelle (vérifié machine).** Couvre directement une relation de
retour cyclique/fermeture d'orbite énoncée comme `Prop` (et non comme
classificateur à valeurs dans un type fini `K`), par le même argument
d'extensionnalité que 5.0. -/
theorem zero_reconstructed_cycle_relation_prop_eq
    (Rcyc : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) (m n period : ℕ) :
    Rcyc (zerosPrimePosition m) (zerosPrimeGap m)
        (zerosPrimePosition n) (zerosPrimeGap n) period ↔
      Rcyc (p m) (gnat m) (p n) (gnat n) period := by
  have hpos : zerosPrimePosition = p := funext zeros_prime_positions_eq_prime_positions
  have hgap : zerosPrimeGap = gnat := funext zeros_prime_gaps_eq_prime_gaps
  rw [hpos, hgap]

/-! ## 5.9 — Théorème terminal (renforcé, correctif Round 24)

M.35 : le théorème terminal initial ne composait que les huit théorèmes NOMMÉS
5.1–5.8. Ce correctif de force lui ajoute les sept théorèmes de portée universelle
5.0/5.2′/5.3′/5.4′/5.10/5.11, qui garantissent la portée « méta-pattern complet »
exigée par I.2 (24-F : classes de paires, relations de cycles) au-delà des seuls
objets déjà nommés. -/

/-- **Round 24 correctif — clôture RENFORCÉE du transport complet du méta-pattern
(vérifié machine).** Composition GENUINE des huit théorèmes de transport nommés
5.1–5.8 (relations, patterns, familles, ordre réel, champs arithmétiques,
innovation exacte de gap, modes `T/B/O`, partition d'énergie) ET des sept
théorèmes de portée universelle 5.0/5.2′/5.3′/5.4′/5.10/5.11 (transport de toute
construction déterministe, de tout objet de pattern, de tout classificateur de
famille, de tout constructeur d'ordre, de tout classificateur de paires, de toute
relation de cycle). Ne reçoit AUCUNE égalité cible en hypothèse — chaque conjoint
est établi par appel direct au théorème correspondant. `rh_claimed = false`. -/
theorem zero_reconstructed_complete_metapattern_eq :
    (∀ n : ℕ, 2 ≤ n →
      (zerosPrimePosition n % 6 = 1 ∨ zerosPrimePosition n % 6 = 5) ∧
      (zerosPrimeGap n % 6 = 0 ↔
          zerosPrimePosition (n + 1) % 6 = zerosPrimePosition n % 6) ∧
      (zerosPrimeGap n % 6 = 2 ↔
          (zerosPrimePosition n % 6 = 5 ∧ zerosPrimePosition (n + 1) % 6 = 1)) ∧
      (zerosPrimeGap n % 6 = 4 ↔
          (zerosPrimePosition n % 6 = 1 ∧ zerosPrimePosition (n + 1) % 6 = 5)) ∧
      zeroReconstructedRelationOf n = transformOf (p n % 6) (p (n + 1) % 6))
    ∧
    (∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, ∀ i < k,
      (zerosPrimePosition (n + i) % 6 = 1 ∨ zerosPrimePosition (n + i) % 6 = 5) ∧
      (zerosPrimeGap (n + i) % 6 = 0 ↔
          zerosPrimePosition (n + i + 1) % 6 = zerosPrimePosition (n + i) % 6) ∧
      (zerosPrimeGap (n + i) % 6 = 2 ↔
          (zerosPrimePosition (n + i) % 6 = 5 ∧
            zerosPrimePosition (n + i + 1) % 6 = 1)) ∧
      (zerosPrimeGap (n + i) % 6 = 4 ↔
          (zerosPrimePosition (n + i) % 6 = 1 ∧
            zerosPrimePosition (n + i + 1) % 6 = 5)) ∧
      zerosPrimePosition (n + i) = p (n + i) ∧
      zerosPrimeGap (n + i) = gnat (n + i))
    ∧
    (∀ n : ℕ, 1 ≤ n → ∃! c, c ∈ ({0, 2, 4} : Finset ℕ) ∧ zerosPrimeGap n % 6 = c)
    ∧
    (zerosPrimePosition = p ∧ StrictMono zerosPrimePosition ∧
      (∀ n : ℕ, zerosPrimeGap n = gnat n))
    ∧
    ((∀ n : ℕ, zerosPrimeCount n = piCount n) ∧
      (∀ x : ℝ, zeroReconstructedPiReal x = piReal x) ∧
      (∀ m : ℕ, zeroReconstructedTheta m = θm m) ∧
      (∀ x : ℝ, 2 ≤ x → zeroReconstructedPsi x = Chebyshev.psi x))
    ∧
    (∀ n : ℕ,
      (zerosPrimeGap n : ℝ) - Real.log (zerosPrimePosition n) =
        (gnat n : ℝ) - Real.log (p n))
    ∧
    (∀ m : ℕ,
      zeroReconstructedTmode m = Tmode m ∧
      zeroReconstructedBmode m = Bmode m ∧
      zeroReconstructedOmode m = Omode m)
    ∧
    (∀ (X : ℝ) (N : ℕ) {K : Type} [DecidableEq K] [Fintype K] (κ : ℕ × ℕ → K),
      (∀ m n : ℕ, zeroReconstructedEnergyTerm X m n = energyTerm aT X m n) ∧
      zeroReconstructedVTkernel X N = VTkernel aT X N ∧
      (∀ k : K,
          ∑ mn ∈ (range N ×ˢ range N).filter (fun mn => κ mn = k),
              zeroReconstructedEnergyTerm X mn.1 mn.2
            = ∑ mn ∈ (range N ×ˢ range N).filter (fun mn => κ mn = k),
                energyTerm aT X mn.1 mn.2) ∧
      (∑ k : K, ∑ mn ∈ (range N ×ˢ range N).filter (fun mn => κ mn = k),
          zeroReconstructedEnergyTerm X mn.1 mn.2)
        = zeroReconstructedVTkernel X N ∧
      (∀ n : ℕ, zeroReconstructedEnergyTerm X n n = energyTerm aT X n n) ∧
      (∀ m n : ℕ, m ≠ n → zeroReconstructedEnergyTerm X m n = energyTerm aT X m n))
    ∧
    (∀ {α : Type} (F : (ℕ → ℕ) → (ℕ → ℕ) → α),
      F zerosPrimePosition zerosPrimeGap = F p gnat)
    ∧
    (∀ {α : Type} (F : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → α),
      F zerosPrimeCount zerosPrimePosition zerosPrimeGap = F piCount p gnat)
    ∧
    (∀ n k : ℕ,
      patternBlockOf zerosPrimePosition zerosPrimeGap n k = patternBlockOf p gnat n k)
    ∧
    (∀ {K : Type} (C : (ℕ → ℕ) → (ℕ → ℕ) → K),
      C zerosPrimePosition zerosPrimeGap = C p gnat)
    ∧
    (∀ {β : Type} (O : (ℕ → ℕ) → (ℕ → ℕ) → β),
      O zerosPrimePosition zerosPrimeGap = O p gnat)
    ∧
    (∀ {K : Type} (Fpair : ℕ → ℕ → ℕ → ℕ → K) (m n : ℕ),
      Fpair (zerosPrimePosition m) (zerosPrimeGap m)
          (zerosPrimePosition n) (zerosPrimeGap n) =
        Fpair (p m) (gnat m) (p n) (gnat n))
    ∧
    (∀ {K : Type} (Rcyc : ℕ → ℕ → ℕ → ℕ → ℕ → K) (m n period : ℕ),
      Rcyc (zerosPrimePosition m) (zerosPrimeGap m)
          (zerosPrimePosition n) (zerosPrimeGap n) period =
        Rcyc (p m) (gnat m) (p n) (gnat n) period) := by
  refine ⟨zero_reconstructed_relations_eq, zero_reconstructed_patterns_eq,
    zero_reconstructed_families_eq, zero_reconstructed_order_eq,
    zero_reconstructed_density_fields_eq, zero_reconstructed_gap_innovation_eq,
    zero_reconstructed_modes_eq, ?_,
    zero_reconstructed_any_derived_object_eq,
    zero_reconstructed_any_count_position_gap_object_eq,
    zero_reconstructed_pattern_object_eq,
    zero_reconstructed_family_classifier_eq,
    zero_reconstructed_order_constructor_eq,
    zero_reconstructed_pair_classes_eq,
    zero_reconstructed_cycle_relations_eq⟩
  intro X N K _ _ κ
  exact zero_reconstructed_energy_partition_eq X N κ

end RhGap
