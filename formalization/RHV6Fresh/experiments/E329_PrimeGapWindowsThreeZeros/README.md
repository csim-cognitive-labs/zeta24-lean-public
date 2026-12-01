# E329 — fenêtres d'écarts premiers, trois premiers zéros, loi intermédiaire au poids p^−α

Date : 2026-10-17. Point de départ : HEAD `0ea63bf1` (E328 publié). Aucun zéro fabriqué. Seuls les zéros publiés d'Odlyzko sont utilisés.

## Fichiers

| Fichier | Contenu |
|---|---|
| `e328_verification.py`, `e328_verification.json` | Vérification indépendante d'E328 (mpmath, 30 chiffres) |
| `e329_prime_gap_windows.py` | Expérience complète, environ 13 s |
| `E329_resultats.json`, `E329_journal.txt` | Valeurs et journal d'exécution |
| `E329_fenetres_300_ecarts.png/.svg` | Canaux J et π, demande J par écart |
| `E329_sommes_ponderees.png/.svg` | Oscillation résiduelle de S_α, premiers contre Cramér |
| `lean/ProbeE329_TerminalGoal.lean`, `lean/ProbeE329_compiler_output.txt` | Sonde de diagnostic hors build : itérations A à E, sortie intégrale du compilateur |

## 0. Vérification d'E328

- **Contributions des trois zéros.** Les b_j à x = 10,25 sont reproduites par mpmath (Ei en branche principale) à 10⁻¹¹ près. L'écart vient de la précision des hauteurs.
- **Complément du canal J à x = 10,25, selon le nombre de zéros** :

  | Zéros | Complément |
  |---:|---:|
  | 3 | −0,0729 |
  | 10 | +0,102 |
  | 100 | +0,0026 |
  | 1000 | −0,0035 |
  | 5000 | −0,0006 |

  La formule explicite, la branche de Ei et le fond F sont donc confirmés. Le complément d'E328 est bien la contribution des autres zéros.
- **Écart de publication.** La clé `prime_count_300` (valeur 62) du JSON publié n'est pas écrite par le script. Les fichiers régénérés diffèrent seulement au 16e chiffre. Les versions publiées sont conservées. Les PNG et SVG ont été régénérés et le journal `E328_journal_execution.txt` est ajouté.

## 1. Fenêtres de 50, 300 et 2000 écarts (bornes aux milieux m_n = (p_n + p_{n+1})/2)

| Écarts | corr(ΔS₃, demande J) | signe concordant | part expliquée | corr canal π | termes croisés < 0 |
|---:|---:|---:|---:|---:|---:|
| 50 | 0,614 | 0,680 | 0,371 | 0,663 | 0,700 |
| 300 | 0,309 | 0,610 | 0,096 | 0,326 | 0,623 |
| 2000 | 0,110 | 0,545 | 0,012 | 0,113 | 0,598 |

**Troncature (300 écarts, canal J) :**

| Zéros | RMS du complément | corr des incréments |
|---:|---:|---:|
| 3 | 0,618 | 0,31 |
| 10 | 0,506 | 0,45 |
| 100 | 0,168 | 0,86 |
| 1000 | 0,037 | 0,990 |
| 5000 | 0,010 | 0,9994 |

La demande par écart est reconstruite collectivement. Trois zéros n'en portent qu'une part qui décroît avec l'horizon : c'est un effet de résolution (π/T), non une propriété de ces trois zéros.

**Bornes aux points de saut.** Avec les bornes p⁻, p (demi-saut) ou p⁺, la corrélation des incréments est identique (0,270). Le RMS du complément vaut 0,85, 0,68 et 0,84 : la convention de demi-saut est la seule cohérente, comme dans E322. 33 des 300 fenêtres contiennent une puissance première.

**Lien exact demande J ↔ résidu d'écart.** Entre deux milieux, la demande vaut les sauts moins ΔF. L'identité est exacte (erreur 0). La demande est corrélée à 0,959 avec −r/log p : le résidu d'écart d'E327, au poids 1/log p, est le premier ordre de la demande du canal J par écart.

**Témoins synthétiques d'E327** (ce ne sont pas des suites de premiers ; 60 tirages chacun ; corrélation de ΔS₃ avec leur demande J) :

| Témoin | Médiane | q95 | Maximum |
|---|---:|---:|---:|
| Cramér 2/log n | 0,00 | 0,14 | 0,20 |
| Cramér mod 6 | 0,02 | 0,13 | 0,18 |
| Écarts permutés par classe | 0,01 | 0,12 | 0,22 |

La valeur réelle, 0,309, dépasse les 180 tirages : les trois zéros portent une information propre aux vrais premiers.

**Trois familles de points, tenues séparées** (extrema de b_j, contacts propres de x^ρ/ρ, intersections de b_j avec 0) contre les événements premiers. La distance logarithmique médiane au premier le plus proche est comparée au même réseau translaté d'une phase uniforme (400 tirages). Les neuf valeurs sont dans la bande 5–95 % ou sur son bord. Seule exception : Z3, intersections avec le fond (0,0217 contre q95 0,0203). Aucune attraction des contacts par les premiers n'est établie. Les extrema et les contacts propres diffèrent exactement de arctan(1/(2T))/T en log x.

**Déphasages par écart.** L'incrément moyen de phase T_j log(p_{n+1}/p_n) vaut 0,31, 0,46 et 0,54 rad. Au maximum, sur les premiers écarts, il vaut 7,2, 10,7 et 12,8 rad.

## 2. Loi candidate : sommes pondérées S_α(m) = Σ_{n<m} (g_n − log p_n) p_n^{−α} (premiers jusqu'à 10⁸)

| α | max \|S_α\| | exposant d'oscillation par décade | prédiction sous RH (1/2 − α) | Cramér (synthétique) |
|---:|---:|---:|---:|---:|
| 0,50 | 11,97 (croît) | +0,049 | 0 | +0,130 |
| 0,55 | 7,96 | −0,004 | −0,05 | +0,079 |
| 0,60 | 5,66 | −0,058 | −0,10 | +0,028 |
| 0,75 | 2,72 | −0,217 | −0,25 | −0,125 |
| 0,90 | 1,66 | −0,374 | −0,40 | −0,278 |
| 1,00 | 1,28 | −0,479 | −0,50 | −0,380 |

Ce sont des observations finies. À α > 1/2, elles sont compatibles avec la convergence. À α = 1/2, S croît, ce qui est conforme à la théorie : ψ − ϑ ≈ √x, et Littlewood donne ψ(x) − x = Ω±(√x log log log x). **La loi à α = 1/2 est donc fausse** (contre-exemple classique, non formalisé ici). Le modèle de Cramér satisfait aussi la loi pour α ≳ 0,6 : elle n'est pas propre à ζ (même constat qu'E327).

## 3. Lean — `PrimeGrammarQuantitative` §8 (dans le build, axiomes standard)

- `weightedResidual α m` : la somme S_α, écrite avec les seuls premiers.
- `windowResidual_bound_of_weighted` : si |S_α| ≤ B partout, alors |R_{0,m}| ≤ 2B p_m^α. La preuve est une sommation d'Abel (`abel_partial`).
- `zero_free_of_weighted_residual` : pour 1/2 < α ≤ 1, |S_α| ≤ B entraîne β ≤ α pour tout vrai zéro.
- `weighted_law_excludes_low` : une loi au poids α, avec 1/2 < α < 1 − β_l, exclut un zéro l de partie réelle < 1/2.
- `riemannHypothesis_of_weighted_residual` : la loi pour tout α > 1/2 entraîne RH.

Dans la chaîne, `hWeightedCloses` est ajouté en contexte (aucun import ajouté). Le but `⊢ False` est inchangé (`DemonstrationChain.lean:484`), et l'obligation ne consomme aucun fait.

## 4. Diagnostic Lean (sonde hors build)

| Élément | Résultat |
|---|---|
| But initial | `arrival_low_contradiction (h₁ p hE hV hOn hHist hL) (hBelow : rZeroRadialPosition p.zLaterMember < 1/2) : False` |
| Itération A, noyau | `clear h₁ hE hV hOn hHist hBelow` après extraction de `l`. Le but reste `⊢ False` avec seulement `l` et `hZone`. Aucune autre hypothèse n'est nécessaire au noyau. |
| Itérations B–C | `suffices` par `weighted_law_excludes_low`. But affiché : `∃ α B, 1/2 < α ∧ α < 1 − rZeroRadialPosition ↑l ∧ ∀ m, \|weightedResidual α m\| ≤ B` |
| Itération D | α₀ = (3/2 − β_l)/2 fixé. But affiché : `∃ B, ∀ m, \|weightedResidual α₀ m\| ≤ B` |
| Hypothèses nécessaires | `l`, `hZone` |
| Hypothèses consommées | `hZone` (pour α₀ < 1 − β_l et α₀ > 1/2) |
| Nouveau lemme | `zero_free_of_weighted_residual {α B : ℝ} (hα : 1/2 < α) (hα1 : α ≤ 1) (hB : ∀ m, \|weightedResidual α m\| ≤ B) (w : TrueZero) : rZeroRadialPosition w.1 ≤ α` |
| Statut | Lemme prouvé. Réduction prouvée. Proposition résiduelle ouverte. |
| Force logique | Demi-plan sans zéro Re s > α₀. Ce n'est pas RH pour un l fixé ; c'est RH pour tous les α > 1/2. Inconnu de la littérature pour α₀ < 1. |
| Itération E, falsification | À α = 1, la loi ne donne que β ≤ 1 (sonde : compile). À α = 1/2, la loi est fausse (Littlewood). Sous `hZone`, la proposition résiduelle est fausse dans le contexte : c'est la forme normale d'une preuve par l'absurde. Elle n'est donc pas posée comme but de la chaîne. |
| Compilateur | Sonde : trois `unsolved goals` intégraux dans `lean/ProbeE329_compiler_output.txt`, l'itération E compile. Build principal : FAIL, une erreur, `:484`. |
| Gain réel | Classification exacte de toute la famille des lois intermédiaires de la grammaire quantitative : le poids p^−α équivaut au demi-plan sans zéro Re s > α (sens direct compilé ; sens réciproque classique, à ε près, sous la forme intégrée seulement). Ce n'est PAS une nouvelle implication vers la fermeture : c'est la même obstruction que `hAbsurdCloses`, écrite sur les résidus d'écarts. |

## 5. Réponses aux sept questions

1. **Propriété nouvelle des premiers réellement démontrée.**
   - Aucune propriété des premiers plus forte que la loi au poids logarithmique du §7 (Mertens).
   - Démontré ici : une implication. Une borne de la grammaire quantitative au poids p^−α force un demi-plan sans zéro au-dessus de α. C'est un théorème sur les premiers, conditionnel.
2. **Transport jusqu'aux contributions des zéros.**
   - Par sommation d'Abel : |R_{0,m}| ≤ 2B p_m^α.
   - Puis cellules (Bertrand), blocs premiers, et lecture du pôle (`prime_blocks_zero_free_strip`).
   - Le transport passe par la somme sur tous les zéros (unicité spectrale), jamais par une contribution isolée.
   - Numériquement, la demande J par écart est le résidu d'écart au poids 1/log p (corrélation 0,959, identité exacte). Elle est reconstruite collectivement : sa corrélation avec la somme des zéros vaut 0,31 avec 3 zéros et 0,9994 avec 5000.
3. **Pourquoi elle n'exclut pas encore un zéro OFF.**
   - Le seul poids démontré est le poids 1/p (forme logarithmique). Il ne donne que β ≤ 1.
   - Exclure l'arrivée exige un poids p^−α avec α < 1 − β_l < 1, donc un demi-plan sans zéro à gauche de Re s = 1.
   - Aucun demi-plan de ce type n'est connu. Même la région classique 1 − c/log T (non portée ici : le port s'arrête avant `ZeroInequality`) ne donne aucun α < 1.
4. **Plus petite proposition Lean ouverte.** `∃ B, ∀ m, |weightedResidual ((3/2 − rZeroRadialPosition l.1)/2) m| ≤ B`, sous `hZone`.
5. **Statut.**
   - Indépendante des zéros dans son énoncé (premiers seuls) et non circulaire.
   - Pour un l fixé, de la force d'un demi-plan sans zéro, strictement plus faible que RH.
   - Quantifiée sur tous les l possibles, équivalente à RH à ε près.
   - Fausse dans le contexte du but : c'est la forme de toute preuve par l'absurde.
6. **Ce qui pourrait la résoudre.** Une borne inconditionnelle de l'oscillation de S_α pour un α < 1, c'est-à-dire un exposant d'erreur ponctuel de ϑ(x) − x strictement inférieur à 1. Aucune expérience ne peut la fournir ; il faudrait un raisonnement analytique nouveau, au-delà de Vinogradov–Korobov. L'expérience sert seulement à falsifier : les exposants d'oscillation suivent 1/2 − α à ±0,05 sur 10³–10⁸.
7. **Build et commit.** `lake build RHV6Fresh` : FAIL, une erreur, `DemonstrationChain.lean:484:30`, `⊢ False`, signature 6c42eef7ac40, 38 faits en contexte, 0 consommé. Le commit est celui qui contient ce dossier.

**Obstruction précise.**
- Toute loi de la grammaire quantitative qui exclut l'arrivée a la force d'un demi-plan sans zéro Re s > α avec α < 1.
- Le seul poids démontré, 1/p, correspond à α = 1. L'intervalle ]1/2, 1[ est vide de résultats démontrés, ici comme dans la littérature.
