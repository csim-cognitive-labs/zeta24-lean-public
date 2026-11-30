# Round 24 — correctif de force sémantique — diagnostic préalable

Inventaire des objets Lean réellement existants dans le programme, pour les six
responsabilités listées par le correctif : pattern structuré, famille de
pattern, ordre de patterns/familles, classe de paire, relation de cycle,
classificateur de paire/cycle. Recherche exhaustive : `grep -rn` sur
`formalization/rh_gap_criterion/RhGapCriterion/*.lean` (hors `.lake/`), motifs
`structure.*[Pp]attern`, `def.*[Pp]attern`, `class.*[Pp]air`, `[Cc]ycle`,
`[Oo]rder`.

## Verdict global

Avant ce correctif, **aucune** structure Lean dédiée « pattern », « famille
riche », « ordre » (au-delà de la monotonie stricte), « classe de paire » ou
« relation de cycle » n'existait dans le programme, à l'exception du
classificateur générique `κ : ℕ × ℕ → K` déjà consommé par
`energy_kernel_class_partition` (Tour 19). Le correctif ajoute donc des
théorèmes de PORTÉE UNIVERSELLE plutôt que de réutiliser un objet plus riche
qui n'existe pas — conformément à la contrainte « ne pas inventer une seconde
taxonomie ».

| OBJECT_NAME | FILE | EXACT_TYPE | CANONICAL_CONSTRUCTOR | DEPENDS_ON_POSITIONS | DEPENDS_ON_GAPS | ALREADY_FORMALIZED |
|---|---|---|---|---|---|---|
| `PrimeState16` | `InvariantTransport.lean:19` | `inductive ... : Type` (2 constructeurs `one`/`five`) | constructeurs `one`/`five` | non (état abstrait) | non | OUI — mais n'est pas un objet "pattern", seulement un état mod 6 |
| `PrimeRelation16` | `InvariantTransport.lean:26` | `inductive ... : Type` (4 constructeurs `r11/r15/r51/r55`) | constructeurs directs | non | non | OUI — relation ABSTRAITE, jamais appliquée à `p`/`gnat` reconstruits |
| `Transform6` | `TransformDecomposition.lean:41` | `inductive ... : Type` (`tau11/tau15/tau51/tau55`) | `transformOf (s t : ℕ) : Transform6` | oui (via `s = pos % 6`) | non directement | OUI — c'est le SEUL classificateur de relation réellement transporté au Tour 24 (`zeroReconstructedRelationOf`) |
| `transformOf` | `TransformDecomposition.lean:46` | `ℕ → ℕ → Transform6` | lui-même (`if/else` sur résidus mod 6) | oui | non | OUI |
| `prime_mod6_state` | `Basic.lean:686` | `theorem` (∨ des deux résidus) | — | oui | non | OUI |
| `class_projection_complete` | `Basic.lean:722` | `theorem` (3 `↔` exhaustifs) | — | oui | oui | OUI |
| `pattern_is_grammar_path` | `Basic.lean:757` | `theorem` (bloc de `k` positions consécutives) | — | oui | oui | OUI — c'est un ÉNONCÉ (conjonction de faits), PAS un objet Lean structuré ; aucun type `Pattern` ou `structure` ne le porte |
| `pattern_family_closure` | `Basic.lean:753` | `theorem` (`∃! c, c ∈ {0,2,4} ∧ gnat n % 6 = c`) | — | non | oui | OUI — SEUL classificateur de famille formalisé ; taxonomie **primitive à 3 classes uniquement**, aucune extension plus riche nulle part dans le programme |
| `meta_pattern_grammar_finite` | `Basic.lean:793` | `theorem` (fermeture de grammaire) | — | oui | oui | OUI — énoncé de fermeture, toujours pas un objet structuré réutilisable comme "pattern" |
| ordre / monotonie | `Basic.lean` (`p_strictMono`) + `ZeroReconstructedMetaPattern.lean` (`zero_reconstructed_order_eq`) | `theorem` (`StrictMono p`) | — | oui | non | OUI — **UNE SEULE** fonction d'ordre (monotonie stricte) ; aucun rang, tri, comparateur ou extracteur de records formalisé |
| classe de paire | `TransformDecomposition.lean:177` (`energy_kernel_class_partition`) | `theorem`, générique `{K : Type*} (κ : ℕ × ℕ → K)` | `κ` fourni par l'appelant (paramétrique, pas de classificateur canonique concret) | oui (indirectement, via `κ` fourni par l'appelant) | oui (idem) | PARTIEL — le MÉCANISME de partition par classe de paire existe et est déjà transporté (`zero_reconstructed_energy_partition_eq`), mais aucun classificateur de paire CONCRET (au-delà de `κ` arbitraire) n'est nommé nulle part dans le programme |
| relation de cycle | — (recherche négative) | — | — | — | — | **NON FORMALISÉ EN LEAN.** Mémoire du programme (Round 9A/10) : `CYCLE_SEARCH_FINITE_NO_PROOF` puis `INVALIDATED_BY_ROUND10_CORRECTION` — la recherche de cycles est restée un objet Python fini, jamais un théorème Lean |

## Conséquence pour le correctif

1. **Pattern structuré** : aucun objet Lean dédié n'existait → le correctif introduit
   `PatternBlock`/`patternBlockOf` (représentation neutre : indices, positions,
   gaps, relations) et prouve une véritable égalité d'OBJET
   `zero_reconstructed_pattern_object_eq`, dont `zero_reconstructed_patterns_eq`
   (conservé inchangé) est redémontré comme conséquence
   (`zero_reconstructed_patterns_eq_of_object`).
2. **Famille** : `pattern_family_closure` reste le SEUL classificateur réel (3
   classes primitives, conservé séparément, inchangé) → le correctif ajoute
   `zero_reconstructed_family_classifier_eq`, transport UNIVERSEL pour tout
   classificateur déterministe futur, sans prétendre que `pattern_family_closure`
   en soit un.
3. **Ordre** : la monotonie stricte reste UN cas particulier → le correctif
   ajoute `zero_reconstructed_order_constructor_eq`, transport universel pour
   toute fonction d'ordre dérivée des positions et des gaps.
4. **Classe de paire** : le mécanisme paramétrique `κ` existe déjà et est
   transporté (5.8) → le correctif ajoute `zero_reconstructed_pair_classes_eq`
   (transport de tout classificateur `Fpair` concret construit depuis les
   positions/gaps aux deux indices) ET relie EXPLICITEMENT cette égalité
   ponctuelle à l'égalité globale de somme d'énergie déjà prouvée
   (`zero_reconstructed_pair_classes_and_energy_eq`), sans les confondre.
5. **Relation de cycle** : aucun objet Lean n'existe → le correctif ajoute
   `zero_reconstructed_cycle_relations_eq` (version classificatrice à valeurs
   dans un type fini `K`) et `zero_reconstructed_cycle_relation_prop_eq`
   (version propositionnelle directe), toutes deux de portée universelle,
   sans fabriquer une taxonomie de cycle qui n'existe pas.

Tous les cinq théorèmes ci-dessus sont des instances directes du théorème
universel `zero_reconstructed_any_derived_object_eq` (§5.0 de
`ZeroReconstructedMetaPattern.lean`), lui-même prouvé uniquement par `funext`
sur `zeros_prime_positions_eq_prime_positions` /
`zeros_prime_gaps_eq_prime_gaps` (Tour 23) — jamais par une hypothèse d'égalité
cible.
