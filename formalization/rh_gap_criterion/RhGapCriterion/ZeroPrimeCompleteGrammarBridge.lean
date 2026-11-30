/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZeroReconstructedMetaPattern
import RhGapCriterion.Round26B4RealOrderedBlockCarrier
import RhGapCriterion.Round26B4GrammaticalInsensitivityClosure

/-!
# Tour 10S — le pont de grammaire complète entre les zéros reconstruits et les premiers

Ce module construit UN SEUL objet, `CompleteGrammarBlock`, qui rassemble dans une
même structure tous les objets grammaticaux déjà prouvés séparément dans le
programme : les positions, les gaps, les transitions `Transform6`, le
`PatternBlock` canonique (Tour 24), la forme de pattern indépendante de la position
(`PatternShape`), la famille de gap mod 6 (`pattern_family_closure`), les états de
bord d'entrée/sortie (Tour 26-B4), les trois successions ordonnées finies
(transitions, patterns, familles) et une densité globale via le comptage canonique.
Chaque champ de `CompleteGrammarBlock` est construit en appliquant EXACTEMENT le
même constructeur déjà prouvé du programme (`transformOf`, `patternBlockOf`,
`pattern_family_closure`, `blockEntryState`/`blockExitState`) à l'une des deux
histoires disponibles : la suite première canonique `(piCount, p, gnat)`, ou la suite
reconstruite depuis les zéros du Tour 23 `(zerosPrimeCount, zerosPrimePosition,
zerosPrimeGap)`.

Le théorème central `zero_completeGrammarBlock_eq_prime_completeGrammarBlock` établit
que l'objet complet construit depuis la suite reconstruite EST (égalité de structure)
l'objet complet construit depuis la suite première canonique. Cette égalité n'est
JAMAIS obtenue par `rfl` sur des définitions identiques et JAMAIS à partir d'une
hypothèse d'égalité supposée : elle est obtenue par TRANSPORT le long des trois
égalités fonctionnelles universelles et déjà prouvées ailleurs dans le programme —
`zeros_prime_count_eq_prime_count`, `zeros_prime_positions_eq_prime_positions`,
`zeros_prime_gaps_eq_prime_gaps` — via le théorème de transport universel
`zero_reconstructed_any_count_position_gap_object_eq` (Tour 24, §5.0). Toutes les
projections (positions, gaps, transitions, pattern, forme, famille, bord, successions,
densité) sont ensuite dérivées de cette égalité unique, jamais reprouvées depuis zéro.

Claim boundary : rien ici ne prouve RH. Ce sont des théorèmes de TRANSPORT/ÉGALITÉ —
l'objet de grammaire complet reconstruit depuis le Tour 23 coïncide EXACTEMENT, champ
par champ, avec l'objet de grammaire complet premier canonique déjà prouvé ailleurs
dans le programme. Aucun résultat existant n'est modifié ; aucune seconde
classification n'est introduite. Le champ `exitState` porte ce nom (et non `exit`)
uniquement pour éviter une collision de nom avec un mot réservé/identifiant Lean, pas
pour désigner un objet différent de l'état de sortie de bloc déjà nommé
`blockExitState`/`zeroReconstructedBlockExitState`. `rh_claimed = false`.
-/

open Finset BigOperators

noncomputable section

namespace RhGap

/-! ## §1 — Forme de pattern indépendante de la position -/

/-- Identité d'un pattern indépendante de la position : les gaps et les transitions
`Transform6` ordonnés, sans l'indice absolu de départ. C'est la projection du
`PatternBlock` canonique qui oublie où le bloc commence ; c'est ce que signifie « le
même pattern » lorsqu'on dit qu'un pattern apparaît à plusieurs positions. Aucune
nouvelle classification n'est introduite : les deux champs sont exactement les
champs `gap` et `relation` du `PatternBlock` canonique (Tour 24). -/
structure PatternShape (k : ℕ) where
  gap : Fin k → ℕ
  relation : Fin k → Transform6

/-- Projection d'un `PatternBlock` canonique vers sa forme indépendante de la
position. -/
def PatternBlock.toShape {n k : ℕ} (B : PatternBlock n k) : PatternShape k :=
  ⟨B.gap, B.relation⟩

/-- Constructeur direct de la forme de pattern depuis une paire de suites
`(pos, gap)` quelconque, à partir de l'indice `n`, sur `k` positions. -/
def patternShapeOf (pos gap : ℕ → ℕ) (n k : ℕ) : PatternShape k where
  gap := fun i => gap (n + i.1)
  relation := fun i => transformOf (pos (n + i.1) % 6) (pos (n + i.1 + 1) % 6)

/-- La forme de pattern d'un `PatternBlock` construit par `patternBlockOf` EST la
forme construite directement par `patternShapeOf` (égalité de structure). -/
theorem patternBlockOf_toShape (pos gap : ℕ → ℕ) (n k : ℕ) :
    (patternBlockOf pos gap n k).toShape = patternShapeOf pos gap n k := rfl

/-! ## §2 — Les trois successions ordonnées finies canoniques

Ce sont les SEULES définitions du programme pour « l'ordre des transitions / des
patterns / des familles » ; une `List` est utilisée pour que l'ordre soit intrinsèque
à l'objet (et non reconstitué a posteriori depuis un ensemble non ordonné). -/

/-- Succession ordonnée des `k` transitions `Transform6` à partir de l'indice `n`,
calculée depuis une suite de positions `pos` quelconque. -/
def transitionSuccession (pos : ℕ → ℕ) (n k : ℕ) : List Transform6 :=
  (List.range k).map (fun i => transformOf (pos (n + i) % 6) (pos (n + i + 1) % 6))

/-- Succession ordonnée des `k` classes de famille mod 6 à partir de l'indice `n`,
calculée depuis une suite de gaps `gap` quelconque. -/
def familySuccession (gap : ℕ → ℕ) (n k : ℕ) : List ℕ :=
  (List.range k).map (fun i => gap (n + i) % 6)

/-- Succession ordonnée des `k` formes de pattern (chacune de largeur `w`) à partir de
l'indice `n`, calculée depuis une paire de suites `(pos, gap)` quelconque. -/
def patternSuccession (pos gap : ℕ → ℕ) (n k w : ℕ) : List (PatternShape w) :=
  (List.range k).map (fun i => patternShapeOf pos gap (n + i) w)

/-! ## §3 — L'objet de grammaire complet unique -/

/-- L'objet de grammaire complet sur `k` positions consécutives à partir de `n` :
positions, gaps, transitions, le `PatternBlock` canonique, sa forme indépendante de
la position, la famille de gap mod 6, les états de bord d'entrée/sortie, les trois
successions ordonnées (transitions, patterns, familles) et une densité globale via un
comptage. Chaque champ réutilise un constructeur déjà prouvé du programme ; aucun
n'introduit de nouvelle classification. Le champ `exitState` porte ce nom (et non
`exit`) uniquement pour éviter une collision de nom. -/
structure CompleteGrammarBlock (n k : ℕ) where
  positions       : Fin k → ℕ
  gaps            : Fin k → ℕ
  transitions     : Fin k → Transform6
  pattern         : PatternBlock n k
  shape           : PatternShape k
  family          : Fin k → ℕ
  entry           : ℕ
  exitState       : ℕ
  transitionOrder : List Transform6
  patternOrder    : List (PatternShape 1)
  familyOrder     : List ℕ
  globalDensity   : Fin k → ℕ
  globalDensityTheta : Fin k → ℝ

/-- Constructeur canonique de l'objet de grammaire complet depuis un triplet de
suites `(count, pos, gap)` quelconque. -/
def completeGrammarBlockOf (count pos gap : ℕ → ℕ) (n k : ℕ) : CompleteGrammarBlock n k where
  positions       := fun i => pos (n + i.1)
  gaps            := fun i => gap (n + i.1)
  transitions     := fun i => transformOf (pos (n + i.1) % 6) (pos (n + i.1 + 1) % 6)
  pattern         := patternBlockOf pos gap n k
  shape           := patternShapeOf pos gap n k
  family          := fun i => gap (n + i.1) % 6
  entry           := pos n % 6
  exitState       := pos (n + k) % 6
  transitionOrder := transitionSuccession pos n k
  patternOrder    := patternSuccession pos gap n k 1
  familyOrder     := familySuccession gap n k
  globalDensity   := fun i => count (pos (n + i.1))
  globalDensityTheta := fun i => ∑ m ∈ Finset.range (n + i.1), Real.log (pos m)

/-! ## §4 — Lemmes de réutilisation canonique

Ces lemmes établissent que `CompleteGrammarBlock` ne duplique aucune classification
existante : chaque champ EST (par `rfl` ou quasi-`rfl`) l'objet canonique déjà
prouvé ailleurs. -/

/-- Le champ `pattern` EST le `PatternBlock` canonique du Tour 24. -/
theorem completeGrammarBlock_pattern_eq_canonical (count pos gap : ℕ → ℕ) (n k : ℕ) :
    (completeGrammarBlockOf count pos gap n k).pattern = patternBlockOf pos gap n k := rfl

/-- Le champ `transitions` EST le champ `relation` du `PatternBlock` canonique — il
n'existe pas de cinquième relation de transition distincte. -/
theorem completeGrammarBlock_transitions_eq_pattern_relation
    (count pos gap : ℕ → ℕ) (n k : ℕ) (i : Fin k) :
    (completeGrammarBlockOf count pos gap n k).transitions i
      = (patternBlockOf pos gap n k).relation i := rfl

/-- Le champ `shape` EST la projection `toShape` du champ `pattern`. -/
theorem completeGrammarBlock_shape_eq_pattern_shape (count pos gap : ℕ → ℕ) (n k : ℕ) :
    (completeGrammarBlockOf count pos gap n k).shape
      = (completeGrammarBlockOf count pos gap n k).pattern.toShape := rfl

/-- L'entrée de l'objet de grammaire complet premier EST `blockEntryState` (Tour
26-B4). -/
theorem prime_completeGrammarBlock_entry_eq_blockEntryState (count : ℕ → ℕ) (n k : ℕ) :
    (completeGrammarBlockOf count p gnat n k).entry = blockEntryState n := rfl

/-- La sortie de l'objet de grammaire complet premier EST `blockExitState` (Tour
26-B4). -/
theorem prime_completeGrammarBlock_exit_eq_blockExitState (count : ℕ → ℕ) (n k : ℕ) :
    (completeGrammarBlockOf count p gnat n k).exitState = blockExitState n k := rfl

/-- L'entrée de l'objet de grammaire complet reconstruit EST
`zeroReconstructedBlockEntryState`. -/
theorem zero_completeGrammarBlock_entry_eq_zeroReconstructedBlockEntryState
    (count gap : ℕ → ℕ) (n k : ℕ) :
    (completeGrammarBlockOf count zerosPrimePosition gap n k).entry
      = zeroReconstructedBlockEntryState n := rfl

/-- La sortie de l'objet de grammaire complet reconstruit EST
`zeroReconstructedBlockExitState`. -/
theorem zero_completeGrammarBlock_exit_eq_zeroReconstructedBlockExitState
    (count gap : ℕ → ℕ) (n k : ℕ) :
    (completeGrammarBlockOf count zerosPrimePosition gap n k).exitState
      = zeroReconstructedBlockExitState n k := rfl

/-- Le champ `family` de l'objet de grammaire complet premier EST exactement la
classe unique déjà prouvée par `pattern_family_closure` — pas une seconde
classification. -/
theorem completeGrammarBlock_family_is_the_canonical_family
    (count : ℕ → ℕ) (n k : ℕ) (i : Fin k) (hni : 1 ≤ n + i.1) :
    ((completeGrammarBlockOf count p gnat n k).family i ∈ ({0, 2, 4} : Finset ℕ)) ∧
      (∀ c, (c ∈ ({0, 2, 4} : Finset ℕ) ∧ gnat (n + i.1) % 6 = c)
        → c = (completeGrammarBlockOf count p gnat n k).family i) := by
  obtain ⟨c, ⟨hc_mem, hc_eq⟩, hc_uniq⟩ := pattern_family_closure hni
  have hfam : (completeGrammarBlockOf count p gnat n k).family i = c := hc_eq
  refine ⟨?_, ?_⟩
  · rw [hfam]; exact hc_mem
  · intro c' hc'
    rw [hfam]; exact hc_uniq c' hc'

/-! ## §4′ — Portée exacte des deux champs de densité globale

Avertissement de portée, à ne pas contourner. Le dépôt ne contient AUCUN objet de
densité asymptotique : ni rapport `π(x)/x`, ni limite, ni moyenne, ni `x / log x`.
Les seuls champs de densité formalisés sont des VALEURS EN UN POINT (`piCount`,
`piReal`, `θm`, `ψ`), et c'est exactement ce que les deux champs ci-dessous
réutilisent.

Le champ `globalDensity` est le comptage canonique évalué à la position, ce qui
situe chaque transition, chaque pattern et chaque famille dans l'ordre réel de
l'histoire des nombres premiers. Du côté premier il se réduit EXACTEMENT au rang
`n + i + 1` (`piCount_p`), et cette réduction est énoncée explicitement ci-dessous
plutôt que laissée implicite : il ne faut pas lire ce champ comme une densité
asymptotique.

Le champ `globalDensityTheta` est le champ de densité canonique `θ` du programme,
non dégénéré, réutilisé verbatim : il s'instancie EXACTEMENT en `θm` du côté premier
et en `zeroReconstructedTheta` du côté reconstruit. -/

/-- Du côté premier, le champ `globalDensity` se réduit exactement au rang dans
l'ordre réel de l'histoire des nombres premiers. Énoncé explicitement pour que ce
champ ne soit jamais lu comme une densité asymptotique. -/
theorem prime_completeGrammarBlock_globalDensity_eq_rank (n k : ℕ) (i : Fin k) :
    (completeGrammarBlockOf piCount p gnat n k).globalDensity i = n + i.1 + 1 :=
  piCount_p (n + i.1)

/-- Le champ `globalDensityTheta` de l'objet premier EST le champ canonique `θm`. -/
theorem prime_completeGrammarBlock_globalDensityTheta_eq_thetaM
    (count : ℕ → ℕ) (n k : ℕ) (i : Fin k) :
    (completeGrammarBlockOf count p gnat n k).globalDensityTheta i = θm (n + i.1) := rfl

/-- Le champ `globalDensityTheta` de l'objet reconstruit EST le champ canonique
`zeroReconstructedTheta`. -/
theorem zero_completeGrammarBlock_globalDensityTheta_eq_zeroReconstructedTheta
    (count gap : ℕ → ℕ) (n k : ℕ) (i : Fin k) :
    (completeGrammarBlockOf count zerosPrimePosition gap n k).globalDensityTheta i
      = zeroReconstructedTheta (n + i.1) := rfl

/-! ## §5 — Le théorème central : transport de l'objet de grammaire complet -/

/-- **Théorème central (vérifié machine).** L'objet de grammaire complet construit
depuis les suites reconstruites du Tour 23 EST (égalité de structure) l'objet de
grammaire complet construit depuis les suites premières canoniques. Universel en
`n` et `k`, sans hypothèse. Obtenu par transport le long de
`zero_reconstructed_any_count_position_gap_object_eq` (Tour 24, §5.0), jamais par
`rfl` ni depuis une hypothèse d'égalité supposée. -/
theorem zero_completeGrammarBlock_eq_prime_completeGrammarBlock (n k : ℕ) :
    completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k
      = completeGrammarBlockOf piCount p gnat n k :=
  zero_reconstructed_any_count_position_gap_object_eq
    (fun c pos gap => completeGrammarBlockOf c pos gap n k)

/-! ## §6 — Projections dérivées du théorème central -/

/-- Les positions de l'objet complet reconstruit et de l'objet complet premier
coïncident. -/
theorem zero_prime_positions_eq_all_positions (n k : ℕ) (i : Fin k) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).positions i
      = (completeGrammarBlockOf piCount p gnat n k).positions i := by
  have h := congrArg (fun B => B.positions)
    (zero_completeGrammarBlock_eq_prime_completeGrammarBlock n k)
  exact congrFun h i

/-- Les gaps de l'objet complet reconstruit et de l'objet complet premier
coïncident. -/
theorem zero_prime_gaps_eq_all_positions (n k : ℕ) (i : Fin k) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).gaps i
      = (completeGrammarBlockOf piCount p gnat n k).gaps i := by
  have h := congrArg (fun B => B.gaps)
    (zero_completeGrammarBlock_eq_prime_completeGrammarBlock n k)
  exact congrFun h i

/-- Les transitions de l'objet complet reconstruit et de l'objet complet premier
coïncident. -/
theorem zero_prime_transitions_eq_all_positions (n k : ℕ) (i : Fin k) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).transitions i
      = (completeGrammarBlockOf piCount p gnat n k).transitions i := by
  have h := congrArg (fun B => B.transitions)
    (zero_completeGrammarBlock_eq_prime_completeGrammarBlock n k)
  exact congrFun h i

/-- Le `PatternBlock` de l'objet complet reconstruit et de l'objet complet premier
coïncident (égalité de structure). -/
theorem zero_prime_pattern_object_eq_all_positions_all_lengths (n k : ℕ) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).pattern
      = (completeGrammarBlockOf piCount p gnat n k).pattern :=
  congrArg (fun B => B.pattern) (zero_completeGrammarBlock_eq_prime_completeGrammarBlock n k)

/-- La forme de pattern de l'objet complet reconstruit et de l'objet complet premier
coïncident (égalité de structure). -/
theorem zero_prime_shape_eq_all_positions_all_lengths (n k : ℕ) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).shape
      = (completeGrammarBlockOf piCount p gnat n k).shape :=
  congrArg (fun B => B.shape) (zero_completeGrammarBlock_eq_prime_completeGrammarBlock n k)

/-- La famille de l'objet complet reconstruit et de l'objet complet premier
coïncident. -/
theorem zero_prime_family_eq_all_positions_all_lengths (n k : ℕ) (i : Fin k) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).family i
      = (completeGrammarBlockOf piCount p gnat n k).family i := by
  have h := congrArg (fun B => B.family)
    (zero_completeGrammarBlock_eq_prime_completeGrammarBlock n k)
  exact congrFun h i

/-- L'entrée de bord de l'objet complet reconstruit et de l'objet complet premier
coïncident. -/
theorem zero_prime_entry_eq (n k : ℕ) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).entry
      = (completeGrammarBlockOf piCount p gnat n k).entry :=
  congrArg (fun B => B.entry) (zero_completeGrammarBlock_eq_prime_completeGrammarBlock n k)

/-- La sortie de bord de l'objet complet reconstruit et de l'objet complet premier
coïncident. -/
theorem zero_prime_exit_eq (n k : ℕ) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).exitState
      = (completeGrammarBlockOf piCount p gnat n k).exitState :=
  congrArg (fun B => B.exitState) (zero_completeGrammarBlock_eq_prime_completeGrammarBlock n k)

/-- La succession ordonnée des transitions de l'objet complet reconstruit et de
l'objet complet premier coïncident. -/
theorem zero_prime_transition_order_eq (n k : ℕ) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).transitionOrder
      = (completeGrammarBlockOf piCount p gnat n k).transitionOrder :=
  congrArg (fun B => B.transitionOrder)
    (zero_completeGrammarBlock_eq_prime_completeGrammarBlock n k)

/-- La succession ordonnée des formes de pattern de l'objet complet reconstruit et
de l'objet complet premier coïncident. -/
theorem zero_prime_pattern_order_eq (n k : ℕ) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).patternOrder
      = (completeGrammarBlockOf piCount p gnat n k).patternOrder :=
  congrArg (fun B => B.patternOrder)
    (zero_completeGrammarBlock_eq_prime_completeGrammarBlock n k)

/-- La succession ordonnée des familles de l'objet complet reconstruit et de
l'objet complet premier coïncident. -/
theorem zero_prime_family_order_eq (n k : ℕ) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).familyOrder
      = (completeGrammarBlockOf piCount p gnat n k).familyOrder :=
  congrArg (fun B => B.familyOrder)
    (zero_completeGrammarBlock_eq_prime_completeGrammarBlock n k)

/-- La densité globale de l'objet complet reconstruit et de l'objet complet premier
coïncident. -/
theorem zero_prime_global_density_eq (n k : ℕ) (i : Fin k) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).globalDensity i
      = (completeGrammarBlockOf piCount p gnat n k).globalDensity i := by
  have h := congrArg (fun B => B.globalDensity)
    (zero_completeGrammarBlock_eq_prime_completeGrammarBlock n k)
  exact congrFun h i

/-- Le champ de densité globale `θ` de l'objet complet reconstruit et de l'objet
complet premier coïncident. -/
theorem zero_prime_global_density_theta_eq (n k : ℕ) (i : Fin k) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).globalDensityTheta i
      = (completeGrammarBlockOf piCount p gnat n k).globalDensityTheta i := by
  have h := congrArg (fun B => B.globalDensityTheta)
    (zero_completeGrammarBlock_eq_prime_completeGrammarBlock n k)
  exact congrFun h i

/-! ## §7 — Théorèmes énoncés directement sur les successions -/

/-- La succession de transitions reconstruite coïncide avec la succession de
transitions première. -/
theorem zero_prime_transitionSuccession_eq (n k : ℕ) :
    transitionSuccession zerosPrimePosition n k = transitionSuccession p n k :=
  zero_reconstructed_any_derived_object_eq (fun pos _ => transitionSuccession pos n k)

/-- La succession de familles reconstruite coïncide avec la succession de familles
première. -/
theorem zero_prime_familySuccession_eq (n k : ℕ) :
    familySuccession zerosPrimeGap n k = familySuccession gnat n k :=
  zero_reconstructed_any_derived_object_eq (fun _ gap => familySuccession gap n k)

/-- La succession de formes de pattern reconstruite coïncide avec la succession de
formes de pattern première. -/
theorem zero_prime_patternSuccession_eq (n k w : ℕ) :
    patternSuccession zerosPrimePosition zerosPrimeGap n k w
      = patternSuccession p gnat n k w :=
  zero_reconstructed_any_derived_object_eq (fun pos gap => patternSuccession pos gap n k w)

/-- La forme de pattern reconstruite coïncide avec la forme de pattern première. -/
theorem zero_prime_patternShape_eq (n k : ℕ) :
    patternShapeOf zerosPrimePosition zerosPrimeGap n k = patternShapeOf p gnat n k :=
  zero_reconstructed_any_derived_object_eq (fun pos gap => patternShapeOf pos gap n k)

/-! ## §8 — Ordre -/

/-- La suite de positions reconstruite et la suite de positions première sont
toutes deux strictement croissantes (et égales, par le Tour 24). -/
theorem zero_prime_completeGrammar_positions_strictMono :
    StrictMono zerosPrimePosition ∧ StrictMono p := by
  have h := zero_reconstructed_order_eq
  exact ⟨h.2.1, p_strictMono⟩

/-- Les positions du bloc de grammaire complet premier sont strictement croissantes
en l'indice interne du bloc. -/
theorem zero_prime_block_positions_strictMono (n k : ℕ) {i j : Fin k} (hij : i < j) :
    (completeGrammarBlockOf piCount p gnat n k).positions i
      < (completeGrammarBlockOf piCount p gnat n k).positions j := by
  have hlt : n + i.1 < n + j.1 := by
    have : i.1 < j.1 := hij
    omega
  exact p_strictMono hlt

/-! ## §9 — Le paquet terminal -/

/-- **Paquet terminal du Tour 10S (vérifié machine).** Rassemble en une seule
conjonction : le théorème central de transport de l'objet de grammaire complet, les
douze projections dérivées, et les quatre théorèmes de transport énoncés directement
sur les successions ordonnées. Universel en `n`, `k` (et `w` pour les patterns),
sans aucune hypothèse. -/
theorem zero_prime_complete_grammar_bridge :
    (∀ n k : ℕ,
      completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k
        = completeGrammarBlockOf piCount p gnat n k) ∧
    (∀ n k : ℕ, ∀ i : Fin k,
      (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).positions i
        = (completeGrammarBlockOf piCount p gnat n k).positions i) ∧
    (∀ n k : ℕ, ∀ i : Fin k,
      (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).gaps i
        = (completeGrammarBlockOf piCount p gnat n k).gaps i) ∧
    (∀ n k : ℕ, ∀ i : Fin k,
      (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).transitions i
        = (completeGrammarBlockOf piCount p gnat n k).transitions i) ∧
    (∀ n k : ℕ,
      (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).pattern
        = (completeGrammarBlockOf piCount p gnat n k).pattern) ∧
    (∀ n k : ℕ,
      (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).shape
        = (completeGrammarBlockOf piCount p gnat n k).shape) ∧
    (∀ n k : ℕ, ∀ i : Fin k,
      (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).family i
        = (completeGrammarBlockOf piCount p gnat n k).family i) ∧
    (∀ n k : ℕ,
      (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).entry
        = (completeGrammarBlockOf piCount p gnat n k).entry) ∧
    (∀ n k : ℕ,
      (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).exitState
        = (completeGrammarBlockOf piCount p gnat n k).exitState) ∧
    (∀ n k : ℕ,
      (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).transitionOrder
        = (completeGrammarBlockOf piCount p gnat n k).transitionOrder) ∧
    (∀ n k : ℕ,
      (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).patternOrder
        = (completeGrammarBlockOf piCount p gnat n k).patternOrder) ∧
    (∀ n k : ℕ,
      (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).familyOrder
        = (completeGrammarBlockOf piCount p gnat n k).familyOrder) ∧
    (∀ n k : ℕ, ∀ i : Fin k,
      (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).globalDensity i
        = (completeGrammarBlockOf piCount p gnat n k).globalDensity i) ∧
    (∀ n k : ℕ, ∀ i : Fin k,
      (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).globalDensityTheta i
        = (completeGrammarBlockOf piCount p gnat n k).globalDensityTheta i) ∧
    (∀ n k : ℕ, transitionSuccession zerosPrimePosition n k = transitionSuccession p n k) ∧
    (∀ n k : ℕ, familySuccession zerosPrimeGap n k = familySuccession gnat n k) ∧
    (∀ n k w : ℕ,
      patternSuccession zerosPrimePosition zerosPrimeGap n k w = patternSuccession p gnat n k w) ∧
    (∀ n k : ℕ,
      patternShapeOf zerosPrimePosition zerosPrimeGap n k = patternShapeOf p gnat n k) := by
  refine ⟨zero_completeGrammarBlock_eq_prime_completeGrammarBlock,
    zero_prime_positions_eq_all_positions,
    zero_prime_gaps_eq_all_positions,
    zero_prime_transitions_eq_all_positions,
    zero_prime_pattern_object_eq_all_positions_all_lengths,
    zero_prime_shape_eq_all_positions_all_lengths,
    zero_prime_family_eq_all_positions_all_lengths,
    zero_prime_entry_eq,
    zero_prime_exit_eq,
    zero_prime_transition_order_eq,
    zero_prime_pattern_order_eq,
    zero_prime_family_order_eq,
    zero_prime_global_density_eq,
    zero_prime_global_density_theta_eq,
    zero_prime_transitionSuccession_eq,
    zero_prime_familySuccession_eq,
    zero_prime_patternSuccession_eq,
    zero_prime_patternShape_eq⟩

end RhGap
