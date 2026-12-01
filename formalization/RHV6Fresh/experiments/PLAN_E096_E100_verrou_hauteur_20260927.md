# Plan E096–E100 — isoler le dernier verrou avec les théorèmes DÉJÀ compilés (2026-09-27)

Plan exécutable par un agent (Sonnet) sans décision nouvelle. Aucune remise en cause de la structure
compilée : elle est le piège dans lequel un zéro hors ligne doit être pris, pas l'objet à corriger.
Hiérarchie d'autorité `CLAUDE.md` §2. Données : 300 zéros publiés d'Odlyzko
(`experiments/data/odlyzko_zeros1_first300.txt`). Discipline `CLAUDE.md` §5 : E075–E095 sont citées,
jamais rejouées ; chaque nouvelle expérience a son script `eNNN_*_published.py` et sa sortie
`eNNN_*_published_output.md` ; aucune fonction n'est importée d'un script existant (ils s'exécutent à
l'import), les fonctions canoniques sont RECOPIÉES (§0.3).

---

## 0. La piste, localisée dans le code compilé

### 0.1 Le signal « écart de constellation nul » est déjà dans RHV6Fresh

Le corpus historique `formalization/rh_gap_criterion/` (hors hiérarchie) prouve : un membre hors
ligne force deux membres distincts à la même hauteur `T`, donc un écart de constellation exactement
nul (`off_critical_line_gives_zero_constellation_gap`). Dans RHV6Fresh, ce fait EST déjà compilé,
sous un autre nom, dans `Terminal/EventHeightProgression.lean` :

- `off_event_increment_without_height` : hors ligne, il existe un passage consécutif `p` de même
  hauteur (`T(earlier) = T(later)`), avec `n(later) = n(earlier) + 1`, `Occ(later) = p_min(earlier)`.
- `nullPassage_offLine` : réciproque, un passage nul a une extrémité hors ligne.
- `off_mirror_two_grammars` : le miroir d'un zéro hors ligne a le MÊME premier par hauteurs
  (`nHeightEventMZOccurrence`) et une occurrence par membres DIFFÉRENTE.
- `thm_offMirror_cannot_consume_primeGap` (RHV3Lean) : la paire miroir n'est jamais les deux bouts
  d'un écart de hauteur.

Les deux grammaires (membres / hauteurs) lisent le MÊME canal premier (`primeAt = fnPrimeAtRank`,
`thm_M9a_M9b_components_unconditional`) avec deux fonctions de rang :
`n = nZeroSourceIndex` (ordre lexicographique `(T, β)`) et `h = nZeroHeightEventIndex` (hauteurs
distinctes). Compilé : `h ≤ n` (`heightEventIndex_le_sourceIndex`) ; `n = h` partout ⟺ RH
(`grammarsAgree_iff_riemannHypothesis`) ; `Occ = premier par hauteurs` partout ⟺ RH
(`occurrences_agree_iff_riemannHypothesis`).

### 0.2 Où β entre, exactement, dans tout le code compilé (relecture des définitions)

**Correction (2026-09-27, objection de l'auteur sur une version antérieure de ce plan)** : « deux points
d'entrée, et deux seulement » est FAUX littéralement. `zeroTerm z q := q^ρ/ρ` (`ExplicitFormulaLink.lean`
ligne 67) utilise directement `ρ = β + iT` dans l'EXPOSANT ; `zeroTerm_norm` donne `‖q^ρ/ρ‖ = q^β/‖ρ‖` —
`β` y entre comme exposant réel de `q`, un mécanisme distinct de la phase `arctan(T/β)` de la Tour (qui
est un objet différent, `(towerMotionOf z).phase`, utilisé seulement pour réécrire la partie
IMAGINAIRE du terme, `phase_identity`). Ce n'est donc pas une conséquence en aval du point « phase » :
c'est un troisième mécanisme direct, indépendant dans sa définition. Trois points d'entrée :

| # | Point d'entrée | Définition | Ce qui en dépend |
|---|---|---|---|
| 1 | Phase de la Tour | `rTowerPhase = arctan(T/β)` (`HarmonicTower.lean`) ; `C_k = exp((φ + kπ)/T)` | rayons, cellules, `pivotCoordinate`, contacts des deux Tours, `reflectedIncidence`, partie imaginaire du terme (`phase_identity`, `zeroTerm_im_eq_sin_towerPosition`) |
| 2 | Départage lexicographique | `PZeroMemberPrecedes` : `T < T'` ou (`T = T'` et `β < β'`) | `nZeroSourceIndex`, donc `Occ`, `p_min`, `n(z) < n(z*)` (`sourceIndex_lt_mirror`) |
| 3 | Amplitude du terme explicite | `zeroTerm z q := q^ρ/ρ`, `ρ = β + iT` (`ExplicitFormulaLink.lean`) ; `‖zeroTerm z q‖ = q^β/‖ρ‖` (`zeroTerm_norm`) | l'exposant réel `q^β` lui-même — DIRECT, pas via la phase ; côté miroir `q^{1−β}/‖ρ*‖` (`mirror_zeroTerm_norm`), l'exposant qui domine hors ligne (`mirror_amplitude_exponent_dominates`) |

Cette correction NE détruit PAS le plan — elle renforce R5 : R5 était déjà fondée sur ce troisième
mécanisme (`zeroTerm_norm`), qui est maintenant identifié comme un point d'entrée direct et non comme
une simple conséquence du point « phase ». Tout le reste (pas `π/T`, `towerPosition_sub`, grammaire par
hauteurs, `fnPrimeAtRank`, injectivité, progression) demeure fonction de `T` seul ou du rang seul —
aveugle au côté `β` (grammaire première complète, mod 6 compris, `CLAUDE.md` §4).

### 0.3 Fonctions numériques canoniques (à recopier, jamais importer)

```python
import math, os
HERE = os.path.dirname(os.path.abspath(__file__))
pub = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]
def phi(b, T):   return math.atan(T / b)                                   # rTowerPhase
def ray(b, T, k): return math.exp((phi(b, T) + k * math.pi) / T)            # C_k = contactMinusAt
def coord(b, T, q): return math.ceil((T * math.log(q) - phi(b, T)) / math.pi) - 1   # pivotCoordinate
# premiers : crible jusqu'à 60000 ; PR[j] = p_j (0-based, p_0 = 2, convention fnPrimeAtRank)
# rang du zéro Z_j (j = 0..299) : Occ(Z_j) = PR[j], p_min(Z_j) = PR[j+1]  (E081/E082/E085)
# paire hors ligne synthétique au modèle E095 : z = (β, T_j) rang n = j, z* = (1−β, T_j) rang n+1 :
#   Occ(z*) = p_min(z) = PR[j+1], p_min(z*) = PR[j+2]  (consecutivePairArithmeticChain)
```

Rappel : aucun zéro hors ligne réel n'existe ; tout `β ≠ 1/2` est une formule évaluée à une hauteur
ON publiée, jamais un zéro (`CLAUDE.md` §4). Toute conclusion « OFF » est une conclusion sur le MODÈLE
(règle « rang → premier suivant », E094/E095), pas sur un zéro.

---

## 1. Contradictions potentielles évaluées (toutes contre le code compilé)

| # | Route candidate | Objets compilés | Verdict avant expérience |
|---|---|---|---|
| R1 | Grammaire première (écarts, mod 6, transitions, familles) changée par une insertion OFF | `expectedMinimumPrime_injective`, `expectedMinimumPrime_succ_of_passage`, `Mod6Rigidity.lean` ; corpus : `offline_member_leaves_complete_grammar_unchanged` | **MORTE** : fonction du rang seul, aveugle à β (théorème). Ne pas rouvrir. |
| R2 | C_lecture forcée (ou V forcée) sans condition pour une paire OFF | `secondTower_reads_occurrence_iff_coordinate_lt`, `secondTower_reads_of_gap_ge_pi`, `pivotCoordinate_mirror_mem` | **MORTE comme universel** : verdict = « `Occ(z*)` et `p_min(z*)` dans deux anneaux différents de la grille de `z*` » ; sur les 300 hauteurs, 212/300 lecture, 88/300 V, et le verdict est INVARIANT en β de 0,49 à 0,01 (pré-calcul §3, à publier comme E096). Une lecture qui ne voit pas β ne peut pas détecter OFF. |
| R3 | Décalage de phase entre les grilles de `z` et `z*` | `mirror_phase_lt`, `towerPosition_mirror_sub`, `pivotCoordinate_mirror_mem` | **BORNÉE** : décalage `(φ − φ*)/π ∈ (0,1)` demi-anneau, en pratique `≈ (1−2β)/(πT)` ; ne déplace une référence que d'au plus une coordonnée. Seul résidu β-sensible de la géométrie des cellules ; à quantifier (E096), pas une contradiction. |
| R4 | Décalage `n − h` (membres contre hauteurs) confronté à un objet analytique | `heightEventIndex_le_sourceIndex`, `off_heightEventIndex_lt_sourceIndex`, `grammarsAgree_iff_riemannHypothesis` | **OUVERTE, honnête** : le décalage est réel (`+1` par membre OFF, `+2` par paire, E095) et croît de façon monotone (cible Lean L2). Aucun théorème compilé ne relie `h` ou `n` à une fonction de comptage analytique `N(T)` ; le pont serait « hauteurs distinctes » = prémisse interdite (corpus : `DistinctZerosHaveDistinctHeights`). |
| R5 | Amplitude : `q^β` contre `q^{1−β}` dans la formule explicite | `zeroTerm_norm`, `mirror_amplitude_exponent_dominates`, `ray_zeroTerm_real`, `zeroTerm_im_eq_sin_towerPosition`, `psiRecoveredFromZeros_eq_psi`, `explicit_term_derivative` | **SEULE ROUTE β-VISIBLE non tautologique — RENFORCÉE (§0.2, correction 2026-09-27)** : `zeroTerm_norm` n'est pas une conséquence en aval de la phase, c'est le troisième point d'entrée DIRECT de β dans le code (`ρ = β + iT` dans l'exposant `q^ρ`). La formule compilée ne contraint que la somme ; isoler le terme de la paire (énoncé sur `ψ(x) − x`) manque à la base et à Mathlib (`Terminal/ExplicitFormulaLink.lean`). Corpus : même verrou, `WindowRemainderNonCancellation` (Round 25), conditionnel. C'est LE verrou ; E097 le mesure sans le prouver. |
| R6 | Application `Φ` à la fois déterminée par la hauteur ET inversible à gauche (corpus : `no_offline_of_heightDetermined_leftInverse`) | RHV6Fresh : `occurrence` (injective : `thm_zeroSourceIndex_injective`, PAS déterminée par la hauteur) ; `nHeightEventMZOccurrence` (déterminée par la hauteur, PAS injective) ; contacts `(C⁻, C⁺)` (inversibles en `(β, T)` : E079, `recovers_T`/`recovers_beta` ; PAS déterminés par la hauteur : la phase dépend de β) | **OUVERTE, précisément formulée** : aucune application compilée n'a les deux propriétés ; la contradiction n'exige qu'UNE application qui les ait. E099 dresse la table exhaustive. Cible Lean L5 compile la forme RHV6Fresh de ce lemme (trivial, mais il nomme exactement le verrou). |
| R7 | Loi de fidélité « entrée nulle côté zéro ⟺ entrée nulle côté premier » (`FiberedMZEqM`) | corpus : `false_of_fiberedGapNullityFidelity`, `SamePassageGrammaticalRelationIsPreserved_iff_RiemannHypothesis` | **INTERDITE comme prémisse** : prouvée ⟺ RH. Même statut que `heightProgression_iff_riemannHypothesis` dans RHV6Fresh. Ne jamais l'introduire, même sous un autre nom (progression de `T`, hauteurs distinctes, positivité des écarts de constellation). |

Synthèse : les routes R1, R2 sont fermées par théorème (piège solide, pas une case vide) ; R3, R4, R6
sont des mesures du verrou ; R5 EST le verrou ; R7 est son énoncé équivalent, interdit.

---

## 2. Hypothèses (falsifiables, énoncées avant exécution)

- **H1 (loi d'échelle de la cellule).** Le pas logarithmique `π/T_n` croît par rapport à l'écart
  logarithmique moyen des premiers consécutifs `log(p_{n+2}/p_{n+1})` : le rapport
  `T·log(p_{n+2}/p_{n+1})/π` décroît en moyenne comme `c/log n` (heuristique : `T_n ≈ 2πn/log n`,
  `log(p_{n+2}/p_{n+1}) ≈ 1/n` en moyenne). Conséquence : la lecture C_lecture (deux anneaux
  différents) tend vers 0 % et V (même anneau) vers 100 % quand `n → ∞` ; ni l'une ni l'autre n'est
  universelle à aucune échelle (le maximum du rapport reste `> 1` dans chaque bloc). Prédiction sur
  300 zéros : 212/300 lecture ; rapport moyen par bloc de 50 décroissant de ≈ 1,65 à ≈ 0,72 ; condition
  suffisante `π ≤ T log(p_min(z*)/Occ(z*))` ≈ 109/300.
- **H2 (invariance en β de la lecture).** Le verdict de C_lecture est identique pour tout
  `β ∈ {0,49; 0,4; 0,3; 0,2; 0,1; 0,01}` sur les 300 hauteurs (0 verdict changé) ; le décalage de
  phase `(φ − φ*)/π` ne franchit jamais un rayon entre `Occ(z*)` et `p_min(z*)`. Si H2 tient, la
  lecture ne peut être un détecteur de côté ; si elle échoue sur `m` hauteurs, ces `m` cas sont la seule
  β-sensibilité géométrique disponible et doivent être listés.
- **H3 (démodulation aux rayons propres).** Aux rayons `C_k(z)` de la Tour d'un zéro `z = (β, T)`,
  son terme dans `ψ` vaut exactement `−2·(−1)^k·C_k^β/‖ρ‖` (cible Lean L1, déduite de
  `zeroTerm_im_eq_sin_towerPosition`, `cpow_zeroPoint_re`). L'échantillonnage de `ψ(x) − x` aux rayons
  propres de `z`, multiplié par `(−1)^k`, extrait ce terme de façon cohérente et fait des autres zéros
  un bruit de moyenne nulle. Prédiction ON (300 zéros réels) : l'exposant estimé `β̂` par régression de
  `log|moyenne fenêtrée de (−1)^k(ψ(C_k) − C_k)|` sur `log C_k` vaut `1/2 ± ε` avec `ε` mesurable.
  Prédiction OFF (modèle, formule évaluée) : le même estimateur sur la paire `(β, 1−β)` rendrait
  `max(β, 1−β)`. Ce que H3 ne prouve pas et ne prétend pas prouver : que le reste de la démodulation
  est `o(x^{1/2})` — c'est exactement le verrou R5, ici mesuré, jamais franchi.
- **H4 (décalage monotone des grammaires).** Sur la séquence fusionnée du modèle E095, `n − h` est
  non décroissant, vaut 0 avant la première paire, `+2` après chaque paire, et jamais `+1` seul (une
  paire ne s'insère que par deux, `thm_offMirror_sameHeightEvent`). Le premier par hauteurs `P_h` et
  le premier par membres `p_n` vérifient `P_h ≤ Occ(z) < Occ(z*) < p_min(z*)` sur la même hauteur.
- **H5 (table des applications).** Aucune application compilée de RHV6Fresh n'est à la fois
  déterminée par la hauteur et inversible à gauche (R6). Les contacts `(C⁻, C⁺)` de `firstTowerOf`
  distinguent `z` de `z*` d'une quantité relative `≈ (1−2β)/(πT)` en log, jamais nulle pour `β ≠ 1/2`,
  et redonnent `(β, T)` (E079) : inversibles, pas déterminés par la hauteur.

---

## 3. Expériences (énoncés exécutables)

Format commun de chaque sortie : en-tête (script, date, données, β synthétiques déclarés comme
formules évaluées), tableau des chiffres, verdict `STATUS = VERIFICATION`, aucune prétention de
preuve, `RH_FOUND = FALSE`.

### E096 — Loi d'échelle de la cellule et invariance en β de la lecture (H1, H2, R2, R3)
Script : `e096_cell_scale_law_reading_invariance_published.py`.
Pour chaque `j = 0..299`, `T = pub[j]`, `Occ = PR[j+1]`, `pm = PR[j+2]`, pour chaque
`β ∈ {0,49; 0,4; 0,3; 0,2; 0,1; 0,01}`, grille de `z* = (1−β, T)` :
1. `lecture(β, j) := coord(1−β, T, Occ) < coord(1−β, T, pm)` ; compter par β et par bloc de 50.
2. `suff(j) := π ≤ T·log(pm/Occ)` (aveugle à β par théorème `secondTower_reads_of_gap_ge_pi`).
3. `ratio(j) := T·log(pm/Occ)/π` : moyenne, médiane, max, fraction `≥ 1` par bloc ; ajustement
   `moyenne_bloc ≈ c / log(n_milieu)` (rapporter `c` et le résidu).
4. Décalage de phase `δ(β, j) := (phi(β,T) − phi(1−β,T))/π` ; compter les `j` où ce décalage change
   `coord` de `Occ` ou de `pm` (`pivotCoordinate_mirror_mem` borne à +1) et les `j` où le verdict de
   lecture diffère entre deux β.
Pré-calcul d'orientation (non publié, ce jour, à confirmer par le script) : lecture 212/300 pour les
six β, 0 verdict changé ; `suff` 109/300 ; ratio moyen par bloc 1,654 / 1,017 / 0,833 / 0,768 /
0,722 / 0,717 ; max par bloc 4,38 / 2,52 / 1,70 / 2,33 / 3,40 / 2,23.
Décision : H1 et H2 confirmées ⟹ R2 fermée définitivement (à inscrire dans `CLAUDE.md` §4) ; la
question C_lecture cesse d'être « la seule question ouverte » : elle est une question aveugle à β.

### E097 — Démodulation de `ψ(x) − x` aux rayons propres et estimation de l'exposant (H3, R5)
Script : `e097_ray_demodulation_exponent_published.py`.
1. Calculer `ψ(x)` exact (crible de von Mangoldt) jusqu'à `X = 2·10^6` (ou `10^6` si trop long ;
   déclarer la borne).
2. Pour chaque zéro `z_j` (β = 1/2, `T = pub[j]`) : rayons `C_k = ray(1/2, T, k)` pour tous `k` tels que
   `10^3 ≤ C_k ≤ X` ; suite `S_k := (−1)^k·(ψ(C_k) − C_k)·‖ρ‖/(2·C_k^{1/2})` où `‖ρ‖ = sqrt(1/4 + T²)`.
   Prédiction du terme propre (L1) : contribution exactement `−1` à `S_k` (signe à vérifier sur la
   convention `ψ(x) = x − Σ x^ρ/ρ − …` de `psiRecoveredFromZeros`).
3. Moyennes glissantes de `S_k` sur des fenêtres de `W = 50` rayons ; rapporter moyenne globale,
   écart-type, et la fraction des zéros où la moyenne est de signe conforme.
4. Estimation d'exposant : régression de `log|moyenne fenêtrée de (−1)^k(ψ(C_k) − C_k)|` sur
   `log C_k` ; rapporter `β̂_j`, la médiane et l'intervalle des `β̂` sur les 300 zéros, par bloc.
5. Contrôle négatif : même procédure aux rayons d'une hauteur `T'` qui n'est PAS un zéro
   (milieu entre `pub[j]` et `pub[j+1]`) — la moyenne doit être compatible avec 0 et `β̂` instable.
6. Prédiction OFF (formule évaluée, pas un zéro) : ajouter au `ψ` reconstruit tronqué (300 zéros,
   E091) le quadruplet `(β, 1−β)` à `T = pub[j]` pour `β = 0,4` et refaire 3–4 : `β̂ ≈ 0,6` attendu.
   Ceci n'est PAS une observation ; c'est la sortie de la formule sous insertion.
Décision : si `β̂ ≈ 1/2` est stable ON et le contrôle négatif est plat, le verrou R5 est mesuré
comme « borne sur le reste de démodulation aux rayons propres », énoncé analytique précis à
transmettre au maître mathématique (section nouvelle, sans prémisse). Si `β̂` est instable ON,
H3 est réfutée et R5 reste un verrou sans handle numérique.

### E098 — Décalage `n − h` des deux grammaires sous insertion (H4, R4)
Script : `e098_member_height_index_offset_published.py`.
Modèle E095 (paire forcée `(β, T)`, `(1−β, T)`, tri par `(T, β)`), `N = 300` zéros ON réels + paires
insérées à `K ∈ {1, 3, 10}` hauteurs intermédiaires distinctes (milieux de hauteurs consécutives).
Pour chaque membre de la séquence fusionnée : `n` (rang membres), `h` (rang hauteurs distinctes),
`Occ = PR[n]`, `P_h = PR[h]`, `p_min = PR[n+1]`. Vérifier : `n − h` non décroissant (théorème cible
L2), saut de `+2` exactement à chaque paire, `P_h ≤ Occ(z) < Occ(z*) < p_min(z*)` sur chaque hauteur
de paire, et que sur les 300 ON réels `n = h` (300/300, hauteurs distinctes d'Odlyzko).
Décision : documente la forme exacte du « triplet lu sur les membres » que le corpus historique
déclare manquant (`constellationOwn{Count,Position,Gap}`, §22.5 de l'ancien maître) : dans RHV6Fresh
ce triplet EST `(n, Occ, p_min)` et il est déjà compilé ; ce qui manque n'est pas l'objet, c'est un
théorème le liant à `h` autrement que par `h ≤ n`.

### E099 — Table « déterminée par la hauteur / inversible à gauche » des applications compilées (H5, R6)
Script : `e099_height_determined_vs_left_inverse_table_published.py`.
Applications testées, chacune évaluée pour `(β, T)` et `(1−β, T)`, `β ∈ {0,4; 0,3; 0,1}`, 300 `T` :
`occurrence` (= `PR[n]`), `expectedMinimumPrime`, `nHeightEventMZOccurrence` (= `PR[h]`),
`pivotCoordinate(z, p_min z)`, contacts `(C⁻, C⁺)` de `firstTowerOf`, contacts de `secondTowerOf`,
`canonicalOrigin = C_0`, `‖zeroTerm z q‖` à `q = p_min`.
Pour chaque application : (a) « déterminée par la hauteur » := valeur identique pour `z` et `z*`
sur 300/300 ; (b) « inversible à gauche » := `(β, T)` récupérable depuis la valeur (numériquement :
E079 pour les contacts, `recovers_T`/`recovers_beta` ; pour les entiers : injectivité sur les 600
membres). Rapporter la table `application × (a) × (b)` avec l'écart relatif `log(C_k(z)/C_k(z*))`
(prédit `≈ (1−2β)/(πT)` en anneaux ; max, min).
Décision : attendu = aucune ligne avec (a) et (b) simultanément. La table localise le verrou R6 sur
chaque objet compilé et interdit d'en fabriquer une par assignation (`forcing_shared_expectedMinimum_is_collage`).

### E100 — Comptage analytique `N(T)` contre les deux rangs (R4, prérequis Lean)
Prérequis : `grep -rn "vonMangoldt\|N(T)\|zeroCounting\|argument" formalization/rhv3_lean/RHV3Lean/`
pour établir si une fonction de comptage des zéros existe dans la base. Si aucune : le script se
limite à la mesure et la sortie le déclare.
Script : `e100_analytic_count_vs_ranks_published.py`. Sur les 300 zéros : `N_RvM(T) = (T/2π)·log(T/(2πe)) + 7/8`
contre `n = j + 1` ; rapporter `S(T) = n − N_RvM(T)` (min/max/moyenne). Sous le modèle E095 avec `K`
paires : `n` (membres) suit `N_RvM + 2K` ; `h` (hauteurs) reste `≈ N_RvM` — le comptage analytique compte
les MEMBRES (multiplicité par hauteur), pas les hauteurs.
Décision : si la base ne compile aucun `N(T)`, R4 est classée « pont absent de la base et de
Mathlib » (même statut que l'isolement du terme, R5) ; la seule prémisse qui la fermerait (hauteurs
distinctes) est ⟺ RH et interdite.

---

## 4. Cibles Lean (RHV6Fresh, sans prémisse, sans sorry)

- **L1** `zeroTerm_re_at_ray (z) (k) : (zeroTerm z (contactMinusAt z k)).re = (−1)^k · (contactMinusAt z k)^β / ‖zeroPoint z‖`
  (`Terminal/ExplicitFormulaLink.lean`). Preuve : `cpow_zeroPoint_re`, `Complex.div_re`, identité
  `β cos θ + T sin θ = ‖ρ‖ cos(θ − φ)` (jumelle de `phase_identity`), `towerPosition_contactMinusAt`,
  `Real.cos_int_mul_pi`. Fait β-visible, inconditionnel : le fondement de E097.
- **L2** `heightEventIndex_succ_le (p : TZeroPassage) … : h(later) ≤ h(earlier) + 1` et
  `sourceIndex_sub_heightIndex_mono : n − h non décroissant sur tout passage`
  (`Terminal/EventHeightProgression.lean`). Corollaire : `n − h = 0` partout ⟺ RH (déjà
  `grammarsAgree_iff_riemannHypothesis`). Fondement de E098.
- **L3** `mirror_ray_ratio (hβ : β < 1/2) (k) : contactMinusAt (mirrorMember z) k = contactMinusAt z k · exp((φ* − φ)/T)` avec
  `exp(−π/T) < exp((φ* − φ)/T) < 1` (`Terminal/ReadingArithmetic.lean`, depuis `mirror_phase_lt`,
  `towerMotion_phase_lt_pi_div_two`). Fondement de E096 point 4 et E099.
- **L4** `reads_beta_blind_of_gap_ge_pi` : la condition suffisante de lecture est la même pour `z` et
  pour tout `w` de même hauteur — déjà `secondTower_reads_of_gap_ge_pi` ne dépend que de
  `rZeroHeight z.1` ; l'énoncer explicitement comme corollaire (`∀ w, T(w) = T(z) → …`).
- **L5** `no_off_of_heightDetermined_injective {α} (Φ : TrueZero → α) (hH : ∀ z, Φ (mirrorMember z) = Φ z) (hI : Function.Injective Φ) : ∀ z, ¬ PIsOffCriticalLine z.1`
  (nouveau fichier `Terminal/HeightDeterminedInjective.lean`). Preuve : `mirrorMember_ne` + `hI`.
  Puis trois instances NÉGATIVES compilées : `occurrence` n'est pas déterminée par la hauteur
  (`off_mirror_two_grammars`), `nHeightEventMZOccurrence ∘ tZeroHeightEvent` n'est pas injective
  hors ligne (`thm_offMirror_sameHeightEvent_samePrime`), et aucune hypothèse n'est ajoutée. Ce fichier
  ne ferme rien : il nomme le verrou dans le vocabulaire RHV6Fresh (R6) et rend impossible de le
  franchir par un champ ajouté.

Chaque cible : `lake build`, `#print axioms`, aucun `sorry`/`admit`, commit + push `main`, puis
cascade dans les trois maîtres (sémantique : la piste et son verdict ; mathématique : formules L1–L3 ;
Lean : identifiants et ligne de statut).

---

## 5. Pièges explicitement interdits pour l'exécutant

1. Ne pas chercher une C_lecture (ni une V) universelle : réfuté par E085/E096 et aveugle à β.
2. Ne pas réintroduire « V » comme quantité de clôture (destruction 2026-09-26).
3. Ne pas poser comme prémisse : progression de `T` sur tout passage, hauteurs distinctes, positivité
   des écarts de constellation, `FiberedMZEqM`, injectivité membre → pivot, « la cellule ne contient
   qu'un premier », égalité différence d'ordonnées = différence de premiers. Toutes ⟺ RH ou fausses.
4. Ne pas rejouer E075–E095 ; ne pas importer leurs scripts ; recopier §0.3.
5. Ne pas présenter un `β ≠ 1/2` comme un zéro ; dire « formule évaluée à une hauteur ON publiée ».
6. Ne pas assigner `p_min`, `k` ou une hauteur ; tout est calculé (`forcing_shared_expectedMinimum_is_collage`).
7. Ne pas confondre les étiquettes : E085 nomme « V » l'événement qui est la LECTURE compilée
   (réaligné 2026-09-27) ; toujours citer par le prédicat Lean (`reads` / `lastRayContact < p_min(z)`).
8. Ne pas déclarer `RH_FOUND=TRUE` sur une mesure : seule une preuve compilée aux axiomes standard compte.

---

## 6. Ordre d'exécution recommandé

E096 (une heure, ferme R2 par mesure) → L1, L3 (Lean, une session) → E097 (calcul lourd, le seul qui
touche R5) → E099 + L5 (table du verrou) → E098 + L2 → E100 (prérequis grep). Cascade documentaire à
chaque étape. Le résultat honnête attendu de l'ensemble : R1, R2 fermées ; R3, R4, R6 quantifiées ;
R5 mesuré et énoncé comme borne analytique précise — aucune contradiction inconditionnelle, `RH_FOUND=FALSE`
tant qu'aucune borne du reste de démodulation n'est prouvée.
