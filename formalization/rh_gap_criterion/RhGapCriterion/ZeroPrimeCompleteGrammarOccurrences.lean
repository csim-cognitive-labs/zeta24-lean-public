/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZeroPrimeCompleteGrammarBridge

/-!
# Tour — les occurrences de pattern, de famille et de grammaire complète

Ce module fixe l'UNIQUE notion d'« apparition » utilisée dans le programme pour un
pattern (`patternShapeOf`), pour une famille de gap mod 6, et pour n'importe quelle
propriété de l'objet de grammaire complet `CompleteGrammarBlock` : c'est l'ensemble
des positions de départ `n` où l'objet local (forme de pattern, classe de famille,
bloc de grammaire complet) est exactement l'objet demandé. Aucune seconde notion
d'apparition n'est introduite.

Chaque théorème ci-dessous établit que cet ensemble d'apparitions — en tant qu'ENSEMBLE,
en tant que sous-ensemble d'un segment initial, en tant que CARDINAL sur un segment
initial, en tant que LISTE ORDONNÉE d'occurrences sur un segment initial, et en tant
que propriété d'être INFINI — coïncide EXACTEMENT entre la suite reconstruite depuis
les zéros (Tour 23) et la suite première canonique. Chaque preuve est un TRANSPORT le
long de l'égalité fonctionnelle universelle déjà établie dans
`ZeroPrimeCompleteGrammarBridge` (elle-même transportée depuis
`zero_reconstructed_any_derived_object_eq` / `zero_reconstructed_any_count_position_gap_object_eq`,
Tour 24, §5.0) — jamais par une preuve refaite depuis zéro, et jamais depuis une
hypothèse d'égalité supposée.

Claim boundary, à lire attentivement : les théorèmes d'ÉQUIVALENCE D'INFINITUDE
(§5) affirment seulement que « le pattern (ou la famille, ou la propriété de
grammaire complète) apparaît une infinité de fois dans l'histoire reconstruite si et
seulement si il apparaît une infinité de fois dans l'histoire première » — PAS que
l'un ou l'autre apparaît effectivement une infinité de fois. Aucun théorème de ce
fichier n'affirme qu'un pattern, une famille ou une propriété de grammaire complète
donnée se produit réellement une infinité de fois : cette question reste entièrement
ouverte et n'est pas even posée ici. `rh_claimed = false` partout.
-/

open Finset BigOperators

noncomputable section

namespace RhGap

/-! ## §1 — L'unique notion d'apparition -/

/-- Un pattern de forme `S` (largeur `k`) apparaît à la position `n` lorsque la forme
de pattern qui commence en `n`, calculée depuis la paire de suites `(pos, gap)`, est
exactement `S`. C'est l'UNIQUE notion d'apparition d'un pattern dans le programme. -/
def patternOccurrenceSet (pos gap : ℕ → ℕ) (k : ℕ) (S : PatternShape k) : Set ℕ :=
  {n | patternShapeOf pos gap n k = S}

/-- Une famille de classes mod 6, `f : Fin k → ℕ`, apparaît à la position `n`
lorsque les `k` classes de gap mod 6 à partir de `n`, calculées depuis la suite
`gap`, sont exactement `f`. C'est l'UNIQUE notion d'apparition d'une famille. -/
def familyOccurrenceSet (gap : ℕ → ℕ) (k : ℕ) (f : Fin k → ℕ) : Set ℕ :=
  {n | (fun i : Fin k => gap (n + i.1) % 6) = f}

/-- Une succession ordonnée de transitions `L` apparaît à la position `n` lorsque la
succession des `k` transitions `Transform6` à partir de `n`, calculée depuis la
suite `pos`, est exactement `L`. -/
def transitionOccurrenceSet (pos : ℕ → ℕ) (k : ℕ) (L : List Transform6) : Set ℕ :=
  {n | transitionSuccession pos n k = L}

/-- Apparition au sens le plus général : pour TOUTE propriété `P` de l'objet de
grammaire complet, l'ensemble des positions `n` où l'objet de grammaire complet
construit depuis `(count, pos, gap)` à partir de `n` (sur `k` positions) satisfait
`P`. Toutes les notions d'apparition ci-dessus sont des cas particuliers de cette
notion générale. -/
def grammarOccurrenceSet (count pos gap : ℕ → ℕ) (k : ℕ)
    (P : (n : ℕ) → CompleteGrammarBlock n k → Prop) : Set ℕ :=
  {n | P n (completeGrammarBlockOf count pos gap n k)}

/-! ## §2 — Égalité des ensembles de positions d'apparition -/

/-- L'ensemble d'apparition d'un pattern est identique entre l'histoire reconstruite
et l'histoire première. -/
theorem zero_prime_pattern_occurrence_set_eq (k : ℕ) (S : PatternShape k) :
    patternOccurrenceSet zerosPrimePosition zerosPrimeGap k S
      = patternOccurrenceSet p gnat k S :=
  zero_reconstructed_any_derived_object_eq
    (fun pos gap => patternOccurrenceSet pos gap k S)

/-- Une position est une apparition du pattern `S` dans l'histoire reconstruite si
et seulement si elle l'est dans l'histoire première. -/
theorem zero_prime_pattern_occurrence_iff (k : ℕ) (S : PatternShape k) (n : ℕ) :
    n ∈ patternOccurrenceSet zerosPrimePosition zerosPrimeGap k S
      ↔ n ∈ patternOccurrenceSet p gnat k S := by
  rw [zero_prime_pattern_occurrence_set_eq]

/-- L'ensemble d'apparition d'une famille est identique entre l'histoire reconstruite
et l'histoire première. -/
theorem zero_prime_family_occurrence_set_eq (k : ℕ) (f : Fin k → ℕ) :
    familyOccurrenceSet zerosPrimeGap k f = familyOccurrenceSet gnat k f :=
  zero_reconstructed_any_derived_object_eq
    (fun _ gap => familyOccurrenceSet gap k f)

/-- Une position est une apparition de la famille `f` dans l'histoire reconstruite si
et seulement si elle l'est dans l'histoire première. -/
theorem zero_prime_family_occurrence_iff (k : ℕ) (f : Fin k → ℕ) (n : ℕ) :
    n ∈ familyOccurrenceSet zerosPrimeGap k f ↔ n ∈ familyOccurrenceSet gnat k f := by
  rw [zero_prime_family_occurrence_set_eq]

/-- L'ensemble d'apparition d'une succession de transitions est identique entre
l'histoire reconstruite et l'histoire première. -/
theorem zero_prime_transition_occurrence_set_eq (k : ℕ) (L : List Transform6) :
    transitionOccurrenceSet zerosPrimePosition k L = transitionOccurrenceSet p k L :=
  zero_reconstructed_any_derived_object_eq
    (fun pos _ => transitionOccurrenceSet pos k L)

/-- L'ensemble d'apparition d'une propriété quelconque de l'objet de grammaire
complet est identique entre l'histoire reconstruite et l'histoire première. -/
theorem zero_prime_grammar_occurrence_set_eq (k : ℕ)
    (P : (n : ℕ) → CompleteGrammarBlock n k → Prop) :
    grammarOccurrenceSet zerosPrimeCount zerosPrimePosition zerosPrimeGap k P
      = grammarOccurrenceSet piCount p gnat k P :=
  zero_reconstructed_any_count_position_gap_object_eq
    (fun count pos gap => grammarOccurrenceSet count pos gap k P)

/-! ## §3 — Ordre et nombre des apparitions sur chaque segment initial -/

open scoped Classical in
/-- Le sous-ensemble des apparitions du pattern `S` dans le segment initial `[0, N)`
est identique entre l'histoire reconstruite et l'histoire première. -/
theorem zero_prime_pattern_occurrence_initial_segment_eq (k N : ℕ) (S : PatternShape k) :
    (Finset.range N).filter (fun n => patternShapeOf zerosPrimePosition zerosPrimeGap n k = S)
      = (Finset.range N).filter (fun n => patternShapeOf p gnat n k = S) :=
  zero_reconstructed_any_derived_object_eq
    (fun pos gap => (Finset.range N).filter (fun n => patternShapeOf pos gap n k = S))

open scoped Classical in
/-- Le nombre d'apparitions du pattern `S` dans le segment initial `[0, N)` est
identique entre l'histoire reconstruite et l'histoire première. -/
theorem zero_prime_pattern_occurrence_count_eq (k N : ℕ) (S : PatternShape k) :
    ((Finset.range N).filter (fun n => patternShapeOf zerosPrimePosition zerosPrimeGap n k = S)).card
      = ((Finset.range N).filter (fun n => patternShapeOf p gnat n k = S)).card := by
  rw [zero_prime_pattern_occurrence_initial_segment_eq]

open scoped Classical in
/-- La liste ORDONNÉE des positions d'apparition du pattern `S` dans le segment
initial `[0, N)` est identique entre l'histoire reconstruite et l'histoire première :
même ordre d'apparition, pas seulement même nombre. -/
theorem zero_prime_pattern_occurrence_order_eq (k N : ℕ) (S : PatternShape k) :
    ((Finset.range N).filter (fun n => patternShapeOf zerosPrimePosition zerosPrimeGap n k = S)).sort (· ≤ ·)
      = ((Finset.range N).filter (fun n => patternShapeOf p gnat n k = S)).sort (· ≤ ·) := by
  rw [zero_prime_pattern_occurrence_initial_segment_eq]

open scoped Classical in
/-- Le sous-ensemble des apparitions de la famille `f` dans le segment initial
`[0, N)` est identique entre l'histoire reconstruite et l'histoire première. -/
theorem zero_prime_family_occurrence_initial_segment_eq (k N : ℕ) (f : Fin k → ℕ) :
    (Finset.range N).filter (fun n => (fun i : Fin k => zerosPrimeGap (n + i.1) % 6) = f)
      = (Finset.range N).filter (fun n => (fun i : Fin k => gnat (n + i.1) % 6) = f) :=
  zero_reconstructed_any_derived_object_eq
    (fun _ gap => (Finset.range N).filter (fun n => (fun i : Fin k => gap (n + i.1) % 6) = f))

open scoped Classical in
/-- Le nombre d'apparitions de la famille `f` dans le segment initial `[0, N)` est
identique entre l'histoire reconstruite et l'histoire première. -/
theorem zero_prime_family_occurrence_count_eq (k N : ℕ) (f : Fin k → ℕ) :
    ((Finset.range N).filter (fun n => (fun i : Fin k => zerosPrimeGap (n + i.1) % 6) = f)).card
      = ((Finset.range N).filter (fun n => (fun i : Fin k => gnat (n + i.1) % 6) = f)).card := by
  rw [zero_prime_family_occurrence_initial_segment_eq]

open scoped Classical in
/-- La liste ORDONNÉE des positions d'apparition de la famille `f` dans le segment
initial `[0, N)` est identique entre l'histoire reconstruite et l'histoire première. -/
theorem zero_prime_family_occurrence_order_eq (k N : ℕ) (f : Fin k → ℕ) :
    ((Finset.range N).filter (fun n => (fun i : Fin k => zerosPrimeGap (n + i.1) % 6) = f)).sort (· ≤ ·)
      = ((Finset.range N).filter (fun n => (fun i : Fin k => gnat (n + i.1) % 6) = f)).sort (· ≤ ·) := by
  rw [zero_prime_family_occurrence_initial_segment_eq]

/-! ## §4 — Entrée et sortie de bord à chaque occurrence

Les théorèmes `zero_prime_entry_eq` / `zero_prime_exit_eq` (module
`ZeroPrimeCompleteGrammarBridge`) valent à TOUT indice `n`, donc en particulier à
chaque position `n` qui est une occurrence du pattern `S` : l'argument `S` ci-dessous
ne sert qu'à documenter ce cas particulier, l'énoncé ne dépendant pas de `S`. -/

/-- L'entrée et la sortie de bord de l'objet de grammaire complet reconstruit et de
l'objet de grammaire complet premier coïncident à toute position `n`, en particulier
à chaque occurrence d'un pattern de forme `S`. -/
theorem zero_prime_entry_exit_eq_at_every_occurrence (k : ℕ) (_S : PatternShape k) (n : ℕ) :
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).entry
      = (completeGrammarBlockOf piCount p gnat n k).entry ∧
    (completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k).exitState
      = (completeGrammarBlockOf piCount p gnat n k).exitState :=
  ⟨zero_prime_entry_eq n k, zero_prime_exit_eq n k⟩

/-! ## §5 — Équivalence d'apparition infinie

Ces théorèmes sont des ÉQUIVALENCES d'infinitude entre les deux histoires. Ils
n'affirment PAS que le pattern, la famille ou la propriété de grammaire complète
considérée apparaît réellement une infinité de fois : cette question reste ouverte et
n'est pas posée ici. -/

/-- Le pattern de forme `S` apparaît une infinité de fois dans l'histoire
reconstruite si et seulement si il apparaît une infinité de fois dans l'histoire
première. -/
theorem zero_prime_pattern_infinite_occurrence_iff (k : ℕ) (S : PatternShape k) :
    (patternOccurrenceSet zerosPrimePosition zerosPrimeGap k S).Infinite
      ↔ (patternOccurrenceSet p gnat k S).Infinite := by
  rw [zero_prime_pattern_occurrence_set_eq]

/-- La famille `f` apparaît une infinité de fois dans l'histoire reconstruite si et
seulement si elle apparaît une infinité de fois dans l'histoire première. -/
theorem zero_prime_family_infinite_occurrence_iff (k : ℕ) (f : Fin k → ℕ) :
    (familyOccurrenceSet zerosPrimeGap k f).Infinite
      ↔ (familyOccurrenceSet gnat k f).Infinite := by
  rw [zero_prime_family_occurrence_set_eq]

/-- La propriété `P` de l'objet de grammaire complet se produit une infinité de fois
dans l'histoire reconstruite si et seulement si elle se produit une infinité de fois
dans l'histoire première. -/
theorem zero_prime_grammar_infinite_occurrence_iff (k : ℕ)
    (P : (n : ℕ) → CompleteGrammarBlock n k → Prop) :
    (grammarOccurrenceSet zerosPrimeCount zerosPrimePosition zerosPrimeGap k P).Infinite
      ↔ (grammarOccurrenceSet piCount p gnat k P).Infinite := by
  rw [zero_prime_grammar_occurrence_set_eq]

/-! ## §6 — Succession ordonnée finie, portée universelle -/

/-- Les trois successions ordonnées finies (transitions, familles, formes de
pattern) coïncident entre l'histoire reconstruite et l'histoire première, pour tout
indice de départ `n`, toute longueur `k` (et toute largeur `w` pour les patterns). -/
theorem zero_prime_finite_ordered_succession_eq :
    (∀ n k : ℕ, transitionSuccession zerosPrimePosition n k = transitionSuccession p n k) ∧
    (∀ n k : ℕ, familySuccession zerosPrimeGap n k = familySuccession gnat n k) ∧
    (∀ n k w : ℕ,
      patternSuccession zerosPrimePosition zerosPrimeGap n k w = patternSuccession p gnat n k w) :=
  ⟨fun n k => zero_prime_transitionSuccession_eq n k,
    fun n k => zero_prime_familySuccession_eq n k,
    fun n k w => zero_prime_patternSuccession_eq n k w⟩

/-! ## §7 — Le paquet terminal -/

open scoped Classical in
/-- **Paquet terminal (vérifié machine).** Rassemble en une seule conjonction, sans
aucune hypothèse : l'égalité des ensembles d'apparition (pattern, famille,
transition, propriété de grammaire complète générale) ; l'égalité des sous-ensembles
d'apparition sur tout segment initial, de leur cardinal, et de leur liste ordonnée
(pattern et famille) ; les équivalences d'infinitude (pattern, famille, propriété de
grammaire complète générale) ; et l'égalité des trois successions ordonnées finies.
Universel en `n`, `k`, `N`, `S`, `f`, `L`, `P` (et `w` pour les patterns). -/
theorem zero_prime_complete_grammar_occurrence_bridge :
    (∀ (k : ℕ) (S : PatternShape k),
      patternOccurrenceSet zerosPrimePosition zerosPrimeGap k S = patternOccurrenceSet p gnat k S) ∧
    (∀ (k : ℕ) (f : Fin k → ℕ),
      familyOccurrenceSet zerosPrimeGap k f = familyOccurrenceSet gnat k f) ∧
    (∀ (k : ℕ) (L : List Transform6),
      transitionOccurrenceSet zerosPrimePosition k L = transitionOccurrenceSet p k L) ∧
    (∀ (k : ℕ) (P : (n : ℕ) → CompleteGrammarBlock n k → Prop),
      grammarOccurrenceSet zerosPrimeCount zerosPrimePosition zerosPrimeGap k P
        = grammarOccurrenceSet piCount p gnat k P) ∧
    (∀ (k N : ℕ) (S : PatternShape k),
      (Finset.range N).filter (fun n => patternShapeOf zerosPrimePosition zerosPrimeGap n k = S)
        = (Finset.range N).filter (fun n => patternShapeOf p gnat n k = S)) ∧
    (∀ (k N : ℕ) (S : PatternShape k),
      ((Finset.range N).filter (fun n => patternShapeOf zerosPrimePosition zerosPrimeGap n k = S)).card
        = ((Finset.range N).filter (fun n => patternShapeOf p gnat n k = S)).card) ∧
    (∀ (k N : ℕ) (S : PatternShape k),
      ((Finset.range N).filter (fun n => patternShapeOf zerosPrimePosition zerosPrimeGap n k = S)).sort (· ≤ ·)
        = ((Finset.range N).filter (fun n => patternShapeOf p gnat n k = S)).sort (· ≤ ·)) ∧
    (∀ (k N : ℕ) (f : Fin k → ℕ),
      (Finset.range N).filter (fun n => (fun i : Fin k => zerosPrimeGap (n + i.1) % 6) = f)
        = (Finset.range N).filter (fun n => (fun i : Fin k => gnat (n + i.1) % 6) = f)) ∧
    (∀ (k N : ℕ) (f : Fin k → ℕ),
      ((Finset.range N).filter (fun n => (fun i : Fin k => zerosPrimeGap (n + i.1) % 6) = f)).card
        = ((Finset.range N).filter (fun n => (fun i : Fin k => gnat (n + i.1) % 6) = f)).card) ∧
    (∀ (k N : ℕ) (f : Fin k → ℕ),
      ((Finset.range N).filter (fun n => (fun i : Fin k => zerosPrimeGap (n + i.1) % 6) = f)).sort (· ≤ ·)
        = ((Finset.range N).filter (fun n => (fun i : Fin k => gnat (n + i.1) % 6) = f)).sort (· ≤ ·)) ∧
    (∀ (k : ℕ) (S : PatternShape k),
      (patternOccurrenceSet zerosPrimePosition zerosPrimeGap k S).Infinite
        ↔ (patternOccurrenceSet p gnat k S).Infinite) ∧
    (∀ (k : ℕ) (f : Fin k → ℕ),
      (familyOccurrenceSet zerosPrimeGap k f).Infinite ↔ (familyOccurrenceSet gnat k f).Infinite) ∧
    (∀ (k : ℕ) (P : (n : ℕ) → CompleteGrammarBlock n k → Prop),
      (grammarOccurrenceSet zerosPrimeCount zerosPrimePosition zerosPrimeGap k P).Infinite
        ↔ (grammarOccurrenceSet piCount p gnat k P).Infinite) ∧
    (∀ n k : ℕ, transitionSuccession zerosPrimePosition n k = transitionSuccession p n k) ∧
    (∀ n k : ℕ, familySuccession zerosPrimeGap n k = familySuccession gnat n k) ∧
    (∀ n k w : ℕ,
      patternSuccession zerosPrimePosition zerosPrimeGap n k w = patternSuccession p gnat n k w) := by
  refine ⟨zero_prime_pattern_occurrence_set_eq,
    zero_prime_family_occurrence_set_eq,
    zero_prime_transition_occurrence_set_eq,
    zero_prime_grammar_occurrence_set_eq,
    zero_prime_pattern_occurrence_initial_segment_eq,
    zero_prime_pattern_occurrence_count_eq,
    zero_prime_pattern_occurrence_order_eq,
    zero_prime_family_occurrence_initial_segment_eq,
    zero_prime_family_occurrence_count_eq,
    zero_prime_family_occurrence_order_eq,
    zero_prime_pattern_infinite_occurrence_iff,
    zero_prime_family_infinite_occurrence_iff,
    zero_prime_grammar_infinite_occurrence_iff,
    zero_prime_transitionSuccession_eq,
    zero_prime_familySuccession_eq,
    zero_prime_patternSuccession_eq⟩

end RhGap
