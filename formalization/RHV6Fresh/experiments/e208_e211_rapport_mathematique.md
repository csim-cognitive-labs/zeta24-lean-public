# Rapport mathématique E208–E211 — loi de permanence du régime ON (2026-10-13)

Mission : expliquer positivement pourquoi le premier zéro est ON, pourquoi le deuxième l'est, et quelle propriété imposerait la
permanence ON à chaque événement spectral ; isoler la propriété manquante, la confronter aux théorèmes existants, la tester par le
compilateur. Règles respectées : RH jamais supposée, prochain zéro jamais supposé ON, simplicité jamais supposée, fibre jamais
supposée réduite à un point, miroir jamais supposé consécutif, aucune vérification finie transformée en induction, aucune loi
inventée, aucun axiome, `N₀` jamais confondu avec les changements de signe de `Z`, `M^Z = M` et `EV + 1` dans leur domaine.

Journaux : scientifique = ce rapport et les `README.md` d'E208, E209, E210 ; compilateur = `e211_on_regime_induction_probe/e211_journal_compilateur.md`.

## 1. Audit initial

HEAD de départ `76865690` (= communiqué, vérifié par `git log`), arbre propre. `lake build RHV6Fresh` : EXIT=1, une erreur,
`Terminal/DemonstrationChain.lean:398`, `radial_conservation_anchored`, but `⊢ radialFactor ⟨p.zLaterMember, hL⟩ = 1`,
signature 1402b737cf7b. E207 : 33 PASS. Après cette livraison : même unique erreur, ligne `:399` (import ajouté), signature 643740d74406.

## 2. Matrice des théorèmes existants (rien d'inventé ; chaque nom vérifié dans les sources)

| Objet | Théorème existant | Hypothèses | Conclusion | Statut |
|---|---|---|---|---|
| Premier zéro ON | `anchor_canonical_one` (`DemonstrationChain`), via `upperCountWithMultiplicity_fifteen`, `anchor_of_count_one` | aucune (rectangles de ζ certifiés dans Lean : `zeta_box_certificate_fifteen`, `no_zero_at_height_fifteen`) | `β(canonicalZero 1) = 1/2` | FERMÉ, axiomes standard |
| Trois premiers ON | `first_three_zeros_control`, `first_three_members_geometry`, `first_three_canonical_onLine` (`CountingDeficit` §7) | `N(15) = 1, N(22) = 2, N(28) = 3` démontrés (`_twentytwo`, `_twentyeight`) | rangs 1–3 ON, simples, miroir annulé, passages qui montent, grilles non translatées | FERMÉ |
| Symétrie miroir | `mirror_fixed_iff_onLine` (`AuthenticPassageProfile`), `mirrorMember_eq_self_iff` (nouveau), `zetaZeroMultiplicity_mirrorPoint`, `lowCount_eq_highCount` | zéro non trivial | `ρ = 1 − ρ̄ ⟺ β = 1/2` ; miroir de même hauteur et multiplicité ; bas = hauts | FERMÉ |
| Passage vertical | `exists_verticalPassage`, `bottom_exit_vertical`, `engaged_regime_kept`, `canonical_vertical_of_history` | membre ON de hauteur positive / historique ON | le passage sortant monte | FERMÉ (ne localise pas l'arrivée) |
| Comptage total | `upperCountWithMultiplicity`, `completedEntire_argument_principle`, `box_order_sum`, `passage_count_step_eq_fiber` | rectangle / passage qui monte | `N(T_l) = N(T_e) + fibre(T_l)` | FERMÉ (aveugle au côté) |
| Comptage ON | `onCount`, `onFiberCount_eq`, `passage_onCount_step_eq_fiber`, `upperCount_mod_two` | hauteur positive | `N₀(T_l) = N₀(T_e) + m_ζ(1/2 + iT_l)` ; `N ≡ N₀ (mod 2)` | FERMÉ (lecture ponctuelle, pas un détecteur) |
| Conservation radiale | `radial_conservation_anchored` (`DemonstrationChain:394`) | ancre, départ ON, monte, historique ON | `β_l = β_e` | OUVERT : but `λ_l = 1` |

## 3. Reconstruction du premier zéro (E208)

Propriétés démontrées qui suffisent (Lean) : (i) `completedEntire = s(1 − s)Λ(s)` entière, zéros = zéros non triviaux avec les
mêmes multiplicités ; (ii) principe de l'argument sur le rectangle `[−1, 2] × [0, 15]` (`completedEntire_argument_principle`) ;
(iii) intégrale de bord certifiée par rectangles de ζ (`zeta_box_certificate_fifteen`) et absence de zéro à hauteur 15
(Euler–Maclaurin fin, `no_zero_at_height_fifteen`) ⟹ `N(15) = 1` ; (iv) `N = 1 ⟹` unique membre de la bande, égal à son miroir
(`unique_band_of_count_one`, `mirror_eq_self_of_unique_band`) ⟹ ON et simple. Rien n'y lit la ligne : c'est la PARITÉ du comptage
(`N = N₀ + 2W`) qui force `W = 0`. La fonction de Hardy n'intervient pas dans la certification Lean ; son changement de signe sur
`[14.1, 14.2]` (E185, numérique) est un détecteur d'existence d'un zéro ON d'ordre impair, jamais un comptage.
Données certifiées : `N(15), N(22), N(28)` (Lean) ; `N(14, 17, 23, 28)` (Arb, E176) ; liste exhaustive sous 543,09 (Arb, E174).
Données numériques seules (E208) : `N` par Turing (mpmath) aux milieux, changements de signe de `Z`, points de Gram, `S(T)`.

## 4. Miroir du premier zéro (E208, Lean)

`ρ* = 1 − β + iT` ; `β = 1/2 ⟹ ρ* = ρ` (`mirror_fixed_iff_onLine`). Séparés : coïncidence géométrique (`mirrorMember_eq_self_iff`),
multiplicité analytique (`zetaZeroMultiplicity_mirrorPoint` : conservée, jamais déduite égale à 1 par la symétrie), nombre de
points de la fibre (`fiberPoints`, `fiber_card_ge_two_of_low`), comptage de la fibre avec multiplicité
(`fiberCountWithMultiplicity`, `fiberCount_eq_on_add_low_add_high`). L'unicité d'une fibre n'est jamais déduite de la symétrie :
`count_step_iff_on_unique_simple` la caractérise, `onLine_double_breaks_count_step` montre qu'un ON double la viole.

## 5. Deuxième zéro, premier test de transmission (E209)

Pourquoi `N` et `N₀` restent égaux entre `T₁` et `T₂` : parce que `N(22) − N(15) = 1` (Lean) et qu'une rupture coûterait deux
unités (`lowCount_eq_zero_of_count_step`). Ce n'est PAS un mécanisme de transmission : c'est un comptage certifié de plus. Sur les
299 passages suivants, les invariants calculés (hauteurs, écarts, `ΔN`, `ΔN₀` par signes, points de la fibre, multiplicité
numérique, structure miroir, `Δθ/π`, `ΔS`, intervalle de Gram, classe mod 6, contacts `C_k`, extrema `D_k`, pas) sont tous soit des
théorèmes aveugles à `β` (R4, R5), soit des observations (R1–R3, R6) qui ne sont pas des lois (voir §9, résultats numériques).

## 6. Défaut de régime (Lean, `CountingDeficit`, `LineCountingDefect`, `OnRegimeInduction`)

`D(T) = N(T) − N₀(T) = 2W(T) ≥ 0`, croissant (`zeroCountDeficit_eq`, `_nonneg`, `_mono`) ; `D(T) = 0 ⟺` tout membre sous `T` ON
(`zeroDefect_eq_zero_iff_noOffBelow`) ; `ΔD(a, b) = ΔN − ΔN₀ = 2(W(b) − W(a))` (`lineDefect_eq`) ; `ΔD(a, b) = 0 ⟺` aucun membre
hors ligne dans `]a, b]` (`counting_increment_eq_iff_noOffInInterval`). `D(a) = 0 ⟹̸ D(b) = 0` : la contrainte manquante est
exactement l'interdiction du premier accroissement strict. RH ⟺ `D ≡ 0` (`riemannHypothesis_of_counting`,
`extension_of_riemannHypothesis`).

## 7. Les quatre hypothèses scientifiques

| Hypothèse | Ce qui est démontré | Ce qui manque | Verdict |
|---|---|---|---|
| H1 conservation de la fibre miroir | le miroir commute avec hauteur et multiplicité ; sous l'historique ON, « arrivée fixée par le miroir » ⟺ « arrivée ON » ⟺ `ΔD = 0` (`regime_probes_equivalent`) ; aucun opérateur de passage agissant sur les zéros n'existe (le successeur est un classement, `passage_successor_unique`) | l'hypothèse supplémentaire exhibée : « le passage envoie un point fixe sur un point fixe » = la loi `hLaw` elle-même | REFORMULATION de la cible ; commuter avec l'involution ne conserve pas les points fixes |
| H2 transmission par Hardy `Z` et comptage total | `ΔN = fibre(T_l)` (argument), `ΔN₀ = m_ζ(1/2 + iT_l)` (lecture ponctuelle) ; `ΔN = ΔN₀ ⟺ fibre_BASSE(T_l) = 0` ; `ΔN < 2` suffit mais exige la simplicité | une loi produisant `ΔN = ΔN₀` : le principe de l'argument, Riemann–von Mangoldt, Turing comptent `N`, aveugles au côté ; `Z` détecte, ne compte pas ; `S(T)` non bornée | NON DÉMONTRÉE ; quantifiée, ÉQUIVALENTE à RH |
| H3 rigidité des fibres | `F(T) − F₀(T) = 2·F_BASSE(T) ∈ 2ℕ` (`offLine_fiber_contribution_even`) ; saut 1 ∧ ON présent ⟹ aucun OFF (`count_step_iff_on_unique_simple`) | « tous les sauts valent 1 » = ON ∧ simple ∧ unique partout : plus fort que RH (un ON double y échappe), faux comme cible | PORTÉE RÉELLE : parité seule ; ne sépare pas « ON double » de « paire OFF » |
| H4 conservation spectrale | aucun opérateur auto-adjoint construit dans le dépôt ; critères de Li / Weil absents de Mathlib et de rhv3_lean ; positivité disponible : `Λ ≥ 0` (exposant 1 seulement, E153) | une implication vérifiable formalisable sans RH : aucune identifiée ; les critères connus sont des équivalences à RH | NON EXPLORABLE dans le périmètre (aucune affirmation d'existence) |

## 8. Compilateur comme instrument (E211)

Trois sondes, buts résiduels (journal) : (1) `False` sous `β_l < 1/2` avec tout le contexte ; (2) `∀ z, T_z = T_l → β_z = 1/2` ;
(3) `ρ_l = 1 − ρ̄_l`. Démontré équivalents sous `hHist` (`regime_probes_equivalent`). Plus faible proposition suffisante : `ΔD(T_e, T_l) = 0`
(`lineDefect_invariant_suffices`) ; quantifiée sur les passages d'historique ON : ÉQUIVALENTE à RH
(`lineDefect_invariant_iff_riemannHypothesis`) ; contre-modèle du système réduit : `β = 1/4` satisfait toutes les obligations de
contact (`reducedContactSystem_not_identifying`), et une paire miroir hypothétique satisfait toutes les identités du miroir.

## 9. Recherche d'une loi plus faible que RH

Candidats `P` examinés et leur statut (chacun : suffisance démontrée ou non ; indépendance ; équivalence) :
- `ΔD = 0` : suffisant (Lean) ; indépendant : NON ; quantifié ⟺ RH (Lean).
- `N(T_l) < N(T_e) + 2` : suffisant (Lean) ; plus fort que RH (simplicité) ; non dérivé.
- `|S(T)| < 1` ou `|ΔS| < 1` : non suffisant tel quel (il faudrait l'intégrer à un comptage de la ligne) ; faux à l'infini (Selberg).
- parité `N ≡ N₀` : démontrée, mais aveugle (une paire est paire).
- orientation / variation d'argument / enroulement de rectangles de droite `σ' → 1/2⁺` : suffisant (`lineDefect_zero_of_right_boxes`) ;
  c'est la lecture exacte de l'absence de membre haut, non dérivée.
- transport d'un événement analytique (grammaire mod 6, `M^Z = M`, contacts, pas) : démontrés, aveugles à `β`.
Aucun candidat n'est à la fois suffisant, indépendant et plus faible que RH.

## 10. Graphe de dépendances vers RH

```
N(15)=1 (Lean) ─► anchor_canonical_one ─► h₁ ─┐
                                                ├─► radial_conservation_anchored (OUVERT : λ_l = 1)
hHist (fourni par la récurrence forte) ────────┘        │
                                                         ▼
                              conservation_law ─► canonical_onLine_of_history_conservation ─► all_upper_onLine
                                                         │
                     universal_captivity_anchored ◄──────┘ (conséquence)
                                                         ▼
                              riemannHypothesis_terminal : RiemannHypothesis (CONDITIONNEL au but ouvert)
Sondes : β_l = 1/2 ⟺ ΔD(T_e,T_l) = 0 ⟺ mirror(l) = l ⟺ fibre_BASSE(T_l) = 0   (regime_probes_equivalent)
Invariant : (∀ passage d'historique ON, ΔD = 0) ⟺ RH   (lineDefect_invariant_iff_riemannHypothesis)
```

## 11. Verdict

```
FIRST_ZERO_ANCHOR = PROVED
MIRROR_FIXED_POINT = PROVED
ON_REGIME_INDUCTION = NOT_PROVED
INDEPENDENT_INVARIANT = NOT_PROVED
FIRST_UNSOLVED_LEAN_GOAL = Terminal/DemonstrationChain.lean:399, radial_conservation_anchored, ⊢ radialFactor ⟨p.zLaterMember, hL⟩ = 1
  (forme la plus faible atteinte par les sondes : ∀ z : TrueZero, rZeroHeight z = T_l → rZeroRadialPosition z = 1/2)
MISSING_MATHEMATICAL_PROPERTY = une lecture de N₀ (la ligne) indépendante de la position des zéros : sous l'historique ON,
  ΔD(T_e, T_l) = 0, c'est-à-dire la fibre d'arrivée sans membre bas ; aucune borne sur S(T), aucun invariant d'argument, de
  parité, de Gram ou de grammaire ne la porte.
PROPERTY_EQUIVALENT_TO_RH = TRUE
LAKE_BUILD = FAIL
RH_FOUND = FALSE
```

Question finale : quelle propriété globale de ζ empêche un premier défaut `D(T) > 0` après `D ≡ 0` ? Réponse établie : aucune
propriété DÉMONTRÉE dans le dépôt, dans rhv3_lean ou dans Mathlib ; la propriété requise est l'absence de membre bas dans chaque
fibre d'arrivée, qui, quantifiée, est RH ; la seule contrainte démontrée est la parité (un premier défaut vaut au moins deux).
