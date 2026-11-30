# Audit — sélection de cellule par comptage au contact C⁺ (chaîne, lecture B)

Date : 2026-09-17. Remplace, pour la sélection de cellule, l'audit
`RHV5_AUDIT_PROGRESSION_CANONIQUE.md` (sélection « p_n ∈ cellule », rejetée par
l'auteur : la règle est un comptage des premiers au plus grand contact C⁺).

## 1. Règle implémentée (validée par l'auteur : lecture B)

* q₁ = 2 ;
* cellule de z(n) = unique barreau k de sa Tour avec C⁻_k < q_n ≤ C⁺_k ;
* place comptée y(n) = π(C⁺(n)) ;
* q_{n+1} = premier de rang y(n) = premier premier strictement > C⁺(n)
  (le comptage du suivant repart du C⁺ du précédent).

Lecture A (cellule où le comptage cumulé atteint n, i.e. cellule contenant p_n)
a été mesurée aussi ; elle n'est pas retenue.

## 2. Mesures (`counting_select.py`, mpmath `zetazero`, sympy, β = 1/2, n = 1..200)

| | Lecture A | Lecture B (retenue) |
|---|---|---|
| y(n) ≥ n | 0/200 échecs | 0/200 échecs |
| y strictement croissante | 39/199 échecs | 0/199 échecs |
| non-chevauchement `C⁺(n) < C⁻(n+1)` (= `PCellExit` compilée) | 106/199 échecs | 94/199 échecs |
| sortie de l'ancre `C⁺(n) < q_{n+1}` | — | 0/199 (par construction) |

Premiers échecs du non-chevauchement en B : n = 18 (T = 72.07, C⁺ = 61.52),
25, 26, 35, 38, 39.

## 3. Lean (`Tower/CountingChain.lean`, 0 sorry, axiomes `[propext, Classical.choice, Quot.sound]`)

Sans hypothèse :

* `zeroPredecessor z h` — prédécesseur consécutif (max de `sUpperZerosBelow`),
  unique (`thm_zeroPredecessor_of_consecutive`) ;
* `countingAddress z q = ⌈(T·log q − φ)/π⌉ − 1`, `thm_countingCell_contains : C⁻ < q ≤ C⁺` ;
* `countedPlace S = contactBlockRightRank S = π(C⁺)` ;
  `nextCountedAnchor S = fnPrimeAtRank (countedPlace S)`,
  `thm_contactPlus_lt_nextCountedAnchor : C⁺ < nextCountedAnchor S`,
  `thm_nextCountedAnchor_minimal` (premier premier au-delà de C⁺) ;
* `countingAnchor z` par récurrence bien fondée sur `nZeroSourceIndex z.1`
  (base 2) ; `chainState z`, `chainAddress z` ;
* `thm_chain_anchor_in_cell`, `thm_chain_exit : C⁺(z) < q(w)` sur tout passage
  consécutif, `thm_chain_rank_strictMono`,
  `thm_chain_rank_ge_index : nZeroSourceIndex z ≤ count Prime (countingAnchor z)`
  (**z(n) = p(y), y ≥ n**), `thm_chain_countedPlace_strictMono` ;
* `thm_sameHeight_chain_addressAdvance : même hauteur → chainAddress z < chainAddress w` ;
  `thm_sameHeight_chain_notSameRung : ¬ PSameRung (chainState z) (chainState w)`.

## 4. Conséquence exacte pour le terminal

Le terminal `riemannHypothesis_of_cellExitLaw : PCellExitLaw → RiemannHypothesis`
est inchangé. `PCellExitLaw` demande, pour tout passage consécutif, un couple
d'états avec (i) non-chevauchement des cellules et (ii) même barreau si même
hauteur — **existentiellement** (∃ Sz Sw). Sur les états de chaîne : (ii) ne
peut pas être satisfaite (`thm_sameHeight_chain_notSameRung`), et (i) échoue sur
94/199 passages sur la ligne. Correction (2026-09-17) : ceci établit que **les
états de chaîne ne sont pas les témoins** de `PCellExitLaw`, et rien de plus ;
aucune des deux expériences ne réfute la loi, qui n'a jamais été testée sur tous
les couples d'états. La relation démontrée sur la chaîne est la sortie de
l'ancre (`thm_chain_exit`), qui à même hauteur donne l'avance stricte de
l'adresse. L'ancienne formulation « (ii) démontrée fausse, (i) mesurée fausse »
était une erreur de portée : elle identifiait la sélection à la loi.

## 5. Grammaire d'écarts et saut minimal (ajout, `Tower/GrammarJump.lean`)

Définition de l'écart dans le code (`rhv3_lean/RHV3Lean/Objects/PrimeGapGrammar.lean`) :
0-basé, `fnPrimeAtRank 0 = 2`, `nPrimeGap r = p(r+1) − p(r)` (écart **avant**),
premier écart `nPrimeGap 0 = 1`.

* Écart engagé par `C⁺` : `engagedEvent S = ⟨y − 1⟩`, `y = π(C⁺)`, avec
  `p(y−1) ≤ C⁺ < p(y)` (`thm_engagedEvent_leftPrime_le`, `thm_engagedEvent_rightPrime`).
* Saut minimal `J(S) = p(y) − C⁺ > 0`, `J ≤ nPrimeGap (y−1)` (`thm_minimalJump_le_engagedGap`).
* Sur tout passage consécutif : `J(z) = q(w) − C⁺(z)` et **`C⁺(z) + J(z) ≤ C⁺(w)`**
  (`thm_chain_contactPlus_advance`).
* `q(z) = 2 + Σ_{i<rang(q(z))} nPrimeGap i` ; `q(w) = 2 + Σ_{i<y(z)} nPrimeGap i`.

Mesures (`minimal_jump.py`, n = 1..200) : `0 < J ≤ g` 200/200 ;
`C⁺(n+1) − C⁺(n) ≥ J(n)` 0/199 échecs (min du rapport 1.03, médiane 1.72) ;
`C⁻(n+1) > C⁺(n)` toujours 94/199 échecs. L'écart engagé est celui du plus grand
premier ≤ C⁺, distinct de l'ancre quand la cellule contient deux premiers
(n = 20 : q = 71, C⁺ = 73.42, écart engagé 73 → 79).

## 6. Même hauteur, même barreau (`Off/SameRungCounting.lean`, `same_height_twin.py`)

Jumeau w = (β_w, T) de z = (1/2, T) pour les 200 premiers zéros, β_w ∈ {0.1, 0.25, 0.4, 0.6, 0.75, 0.9} :

| lecture de la cellule de w | y = π(C⁺) égal | p(y−1) égal | ancre suivante égale |
|---|---|---|---|
| (a) même barreau k_z | 200/200 (tout β_w) | 200/200 | 200/200 |
| (b) chaîne (q_w > C⁺(z)) | 0/200 ; k_w = k_z+1 (152), > k_z+1 (48), = k_z (0) | 0/200 | 0/200 |

Fenêtre |C⁺(z) − C⁺(w)| ≤ 0.0054 en (a). Lean : `log C⁺(z) − log C⁺(w) ≤ (β_w−β_z)/T²` ;
`π(C⁺(w)) ≤ π(C⁺(z))` ; égalité ⟺ aucun premier dans `(C⁺(w), C⁺(z)]` (critère exact,
pas un théorème universel) ; `chainAddress w = chainAddress z → False` à même hauteur.

## 7. Raccord hauteur ↔ adresse (`Diagnostics/HeightAddressIndependence.lean`, `rank_vs_index.py`)

Recherche dans la Tour, la fibre, `M^Z=M`, les incidences et les lois de passage
d'un théorème liant `ΔT` à `Δk` : aucun. Faits compilés (sans hypothèse) :
tout `d : ℤ` est un déplacement d'adresse réalisable à même hauteur ; sur un
passage consécutif de même hauteur, `nZeroSourceIndex` avance de 1 et
`nZeroHeightEventIndex` reste égal ; le premier `M^Z=M` du nœud de hauteur est
commun, l'ancre de chaîne avance strictement. Mesuré : `rank(q_n) = n−1` pour
20/200 seulement (premier écart n = 21, q = 79, rang 21) — l'ancre de chaîne
n'est pas le premier du nœud de hauteur. Le raccord manquant est exactement
« à même hauteur, le comptage ne bouge pas » (adresse, ancre ou place) ; composé
avec la chaîne il donne le terminal ; il n'est posé nulle part.

## 8. Correctif de portée et transformation de la prémisse (2026-09-18)

Aucun résultat de ce document ne réfute le recouvrement des Tours OFF, le même
premier pointé, ni l'accessibilité du premier suivant : tous sont maintenus. Seul
acquis : le cran minimal est `J`, pas `π/T`. La prémisse terminale est transformée en
`PFibreOccurrenceLaw` (`Bridge/FibreOccurrence.lean`, terminal
`riemannHypothesis_of_fibreOccurrenceLaw`), équivalente compilée à « chaque fibre de
hauteur est un singleton ». Port RHV2 : `Off/SameHeightJunction.lean`.

Ce document ne prétend pas que RH est démontrée, ni qu'aucune route n'existe.
