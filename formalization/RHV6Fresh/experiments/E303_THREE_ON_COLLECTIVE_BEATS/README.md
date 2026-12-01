# E303 — Synchronisation collective des trois premières Tours ON et écarts premiers

Date : 2026-10-14. Base : `a0096256` (mandat), travail sur `60f326b1` qui le contient. Phase ON seulement : aucun zéro hors ligne
n'est simulé. Le but `:399` n'est ni modifié ni utilisé comme critère. `DemonstrationChain.lean` n'est pas touché.

## 0. Correction de l'auteur, intégrée partout (version reconstruite)

> **Synchronisation = superposition des trois contributions + interférences de phase.**
> Ce n'est pas l'alignement des contacts des trois Tours : c'est la construction d'un signal résultant unique par leurs
> contributions constructives et destructives.

Et, sur les zéros conjugués : chaque zéro `ρ_j = 1/2 + iT_j` a pour partenaire `ρ̄_j = 1/2 − iT_j`. La paire donne une
oscillation RÉELLE ; les conjugués ne sont pas des Tours supplémentaires et ne doivent pas être ajoutés une seconde fois.

Une première version de l'expérience (non publiée) a été arrêtée et reconstruite entièrement, car elle contredisait ces deux
points : elle comptait parmi les événements les « contacts » `Im Q_N = 0` de la somme complexe `Q_N = Σ x^ρ/ρ` (sans conjugués :
propriété annulée dès qu'on ajoute les conjugués, et lecture de type alignement de contacts) et elle traitait `|Q_N|²` comme le
signal de battement. Ce second objet n'est que la PARTIE LENTE de l'énergie du vrai signal réel (contrôle E6). Les scripts,
tables, figures et conclusions ci-dessous sont tous régénérés.

## 1. Objets exacts (aucune normalisation dans les calculs de référence ; `u = log x`)

| Objet | Formule | Rôle |
|---|---|---|
| Tour d'un zéro | `q_j(x) = x^{ρ_j}/ρ_j` (coefficient `1/ρ` conservé) | rotation complexe |
| Tour du conjugué | `q̄_j(x) = x^{ρ̄_j}/ρ̄_j = conj q_j(x)` | rotation opposée |
| Contribution d'une paire (canal brut) | `q_j + q̄_j = 2 Re q_j = 2√x/√(T_j² + 1/4)·cos(T_j log x − arctan 2T_j)` | oscillation réelle |
| Signal collectif | `S_N = Σ_{j≤N} 2 Re q_j` | superposition |
| Contribution d'une paire (canal de comptage) | `−li(x^{ρ_j}) − li(x^{ρ̄_j}) = −2 Re Ei(ρ_j log x)` (branche `li(x^ρ) := Ei(ρ log x)`) | correction réelle du comptage |
| Comptage | `J_N = li + C + Σ_{j≤N} −2 Re Ei(ρ_j log x)`, `π_N = Σ μ(n)/n J_N(x^{1/n})` | reconstruction successive |

Contrôles (tous PASS) : E1 `q̄ = conj q`, E2 forme sur la ligne (écart 7,6e−15), E3 identité de comptage par paire et
branche imposée (la branche naïve `li(puissance principale)` donne un autre nombre, écart ≥ 1), E4 chaque paire comptée une
seule fois (ajouter encore les conjugués doublerait `S₃`).

## 2. Deux échelles d'interférence (section 5 du mandat)

Identité exacte (E5, Lean `real_pair_product`, `real_two_pair_energy`) : pour deux paires,
`(2 Re q₁)(2 Re q₂) = 2·B₁₂ + 2·B⁺₁₂`, où
`B₁₂ = x^{β₁+β₂}/(|ρ₁||ρ₂|)·cos((T₂ − T₁) log x + θ₁ − θ₂)` (battement LENT, différence) et
`B⁺₁₂ = x^{β₁+β₂}/(|ρ₁||ρ₂|)·cos((T₁ + T₂) log x − θ₁ − θ₂)` (oscillation RAPIDE, somme), `θ = arctan(T/β)`.

Donc `S₃²/x = partie lente + partie rapide` :

| Échelle | Fréquences (en log x) | Période en log x | Facteur en x par période | Amplitude dans `S₃²/x` |
|---|---|---|---|---|
| lente Z1–Z2 | 6,887 | 0,912 | × 2,49 | 0,01345 |
| lente Z2–Z3 | 3,989 | 1,575 | × 4,83 | 0,00760 |
| lente Z1–Z3 | 10,876 | 0,578 | × 1,78 | 0,01131 |
| rapide Z1+Z2 / Z2+Z3 / Z1+Z3 | 35,16 / 46,03 / 39,15 | 0,179 / 0,136 / 0,161 | × 1,20 / 1,15 / 1,17 | mêmes |
| rapide 2T₁ / 2T₂ / 2T₃ | 28,27 / 42,04 / 50,02 | 0,222 / 0,149 / 0,126 | × 1,25 / 1,16 / 1,13 | 0,0100 / 0,0045 / 0,0032 |

Moyenne exacte `2Σ1/|ρ|² = 0,01772` ; variance lente `1,83e−4`, rapide `2,49e−4` (E7). La partie lente est exactement
`2|Q₃|²/x` (E6). Fréquences constantes en `log x`, espacement variable en `x` (E8 ; Lean `pairBeat_period` : période exacte
`2π/(T₂ − T₁)`, facteur de croissance `e^{(β₁+β₂)P}` par période, égal à `e^P` ⟺ `β₁ + β₂ = 1`, caractérisation sans contrainte).
Points constructifs et destructifs de chaque paire et de chaque échelle : `interference_points.csv` ; figure 2.

## 3. Événements du signal collectif et construction hiérarchique (section 6)

Six définitions, calculées sans aucun premier, jamais mélangées : `S_N = 0` ; extrema de `S_N` ; `S_N/√x = ±c` avec
`c = Σ_{j≤N} 1/|ρ_j|` (fixé par les zéros seuls) ; extrema de l'énergie lente ; `C_N = 0` ; extrema de `C_N`. Les extrema de
`S_N` et de `C_N` ont les MÊMES abscisses (`dC_N/dx = −(1/log x)·dS_N/dx`, E9–E10). Pour `N = 1`, les extrema sont en
`T₁ log x = π/2 + kπ`, aveugles à `β` (E11 ; Lean `exactSignal_deriv_re`) ; les zéros de `S₁` définissent les FENÊTRES DE LA
PREMIÈRE TOUR, de longueur exacte `π/T₁` en `log x` (37 fenêtres complètes sur `[2, 10⁴]`).

Hiérarchie (appariement mutuel au plus proche ; `hierarchy_summary.csv`, figure 4) :

| Canal | 1 → 2 (déplacés / créés / supprimés, déplacement médian) | 2 → 3 |
|---|---|---|
| `S_N = 0` | 38 / 1 / 0, 0,15 intervalle | 38 / 12 / 1, 0,09 |
| extrema de `S_N` (= de `C_N`) | 38 / 19 / 0, 0,17 | 48 / 6 / 9, 0,14 |
| seuil ±c | 49 / 14 / 28, 0,18 | 46 / 11 / 17, 0,13 |
| énergie lente | — / 19 / — (n'existe qu'à partir de deux paires) | 18 / 11 / 1, 0,15 |
| `C_N = 0` | 38 / 1 / 0, 0,15 | 38 / 12 / 1, 0,09 |

Lecture : la première paire impose une grille régulière en `log x` ; la deuxième la DÉPLACE (≈ 15 % d'un intervalle) et crée des
extrema ; la troisième l'AFFINE (≈ 9–14 %) et crée surtout des passages par zéro supplémentaires (12). C'est une construction
hiérarchique par superposition, pas par alignement de contacts.

## 4. Comparaison aux écarts premiers (section 7)

Table complète, un écart par ligne et par canal : `prime_gaps_vs_events.csv` (premier gauche et droit, écart, écart
logarithmique, avance de phase `T_j log(p_{n+1}/p_n)/π`, événements de `S₁`, `S₂`, `S₃` dans l'écart, déplacements signés
`S₁ → S₂ → S₃` de l'événement le plus proche, événement final, intervalle prédit, erreur). Les événements sont calculés sans
premiers ; les premiers ne servent qu'à lire l'intervalle déjà construit.

**Obstruction démontrée (Jensen, E12).** Chaque canal du signal brut est une somme finie de cosinus (fréquences ≤ ω_max), qui se
prolonge en fonction entière de type ω_max. Sur une fenêtre de longueur `L` en `log x`, la formule de Jensen (disque de rayon
`3L/4` centré au maximum de `|f|` sur la moitié centrale, rayon extérieur `e` fois plus grand) donne au plus
`e·ω_max·3L/4 + log(Σ|a_j|/max|f|)` zéros. Sur `[2, 10⁴]` : `S₃ = 0` 50 événements ≤ 437 ; extrema 54 ≤ 438 ; seuil 57 ≤ 874 ;
énergie lente 29 ≤ 192 ; toutes bornes < π(10⁴) = 1229. Plus généralement le nombre d'événements dans `[2, X]` est `O(log X)`,
quand le nombre de premiers est `≥ X/(log X + 2)` (Rosser, cité) : **aucune famille d'événements de trois Tours ne peut marquer
chaque écart premier** au-delà d'un `X` explicite. Le canal `C_N = 0` (non trigonométrique) compte 50 événements (mesure).

**Mesures contre témoins** (200 triplets de hauteurs uniformes dans [10, 30] et deux témoins déterministes ; `witness_events.csv`) :
distance moyenne d'un événement au premier le plus proche, rapportée à `log x` : aucun canal n'est plus proche des premiers que
les témoins après correction pour 12 tests (le seul rang brut < 5 % est `C_N = 0` en validation, 0,045, non significatif à
0,05/12). Erreur relative médiane de l'intervalle : 0,8 en calibration (x ≤ 100), 114 en validation : l'intervalle intrinsèque
croît comme `x` (fréquences constantes en `log x`), l'écart premier comme `log x`.

## 5. Canal de comptage : contrôle indépendant (section 8)

Trois questions distinctes, jamais déduites l'une de l'autre.

1. **Contribution à la variation du comptage** (`counting_contributions.csv`, figure 6). Chaque paire contribue, non nulle, sur
   chacun des 1229 écarts (E14) ; constructive (même signe que la somme des deux autres) sur 45 / 47 / 46 % des écarts. À
   l'échelle d'UN écart, la superposition des trois paires suit le signe de la demande `Δ(J₀ − li − C)` sur 52 % des écarts
   seulement (hasard) : trois paires ne résolvent pas un écart. Au saut en `p` (fenêtre ±1/2) la réponse lisse est de médiane
   0,003 (max 0,69 près de 2) contre une demande ≈ 1 : le saut n'est pas fourni par trois paires.
2. **Synchronisation dans les fenêtres de la première Tour** (`first_tower_windows.csv`, figure 9). Sur les 37 fenêtres
   (demi-périodes `π/T₁`), la superposition des trois paires suit le signe de la demande sur **73 %** des fenêtres, corrélation
   **0,62** ; témoins (mêmes fenêtres, autres hauteurs) : 50 % et −0,01 en moyenne, rang de l'authentique 0 / 200. Mécanisme
   exact : les zéros de `S₁` sont asymptotiquement des zéros de `C₁` (`Ei(ρ log x) ≈ x^ρ/(ρ log x)`), donc la contribution
   propre de la première paire sur SA fenêtre est presque nulle (|ΔC_Z1| ≤ 0,034, contre jusqu'à 1,01 pour la deuxième paire) ; ce sont les paires 2 et 3, superposées et
   en interférence, qui portent la demande à l'intérieur des fenêtres de la première. C'est la synchronisation au sens de
   l'auteur, mesurée, à l'échelle de la première Tour.
3. **Prédiction d'un événement premier et du premier suivant** (`counting_predictions.csv`, figures 7–8). Prédicteur
   intrinsèque : `p̂_n` = première montée de `π_N` au-dessus de `n − 1/2` (aucun paramètre ajusté).

| Mesure | R seul (N = 0) | N = 1 | N = 2 | N = 3 | témoins (moy.) | témoins aussi bons |
|---|---|---|---|---|---|---|
| `|p̂_n − p_n|` moyen, x ≤ 100 | 0,889 | 0,623 | 0,476 | **0,411** | 1,268 | 0 % |
| `|p̂_n − p_n|` moyen, 100 < x ≤ 10⁴ | 10,73 | 9,02 | 8,51 | **8,04** | 13,06 | 0 % |
| identification de `p_n`, x ≤ 100 | 100 % | 100 % | 100 % | 100 % | 87 % | 8,5 % |
| identification de `p_n`, validation | 30,5 % | 33,6 % | 37,0 % | **37,5 %** | 23,0 % | 0 % |
| AUC densité `π_N'` premiers / composés impairs, x ≤ 100 | 0,638 | 0,725 | 0,785 | **0,815** | 0,486 | 0 % |
| idem, validation | 0,538 | 0,540 | 0,540 | 0,542 | 0,535 | 0 % |
| écart suivant `|ĝ_n − g_n|` (connaissant `p_n`), validation | 4,466 | 4,458 | 4,456 | 4,456 | 4,486 | 0 % |

## 6. Préservation de `β` (section 9 ; `normalization_audit.csv`)

Aucune simulation hors ligne : seules des dérivées en `β = 1/2` sont calculées. Conservent `β` : l'amplitude `2x^β/|ρ|` de
chaque paire, la phase `arctan(T/β)`, les zéros et seuils de `S_N`, l'énergie lente (facteur `e^{(β_j+β_k)P}` par période,
Lean), le canal de comptage (`∂_β ≠ 0`, E16). Effacent `β` : les abscisses d'extrema de `S₁` et de `C₁` (`T log x = π/2 + kπ`) ;
pour `N ≥ 2` les extrema ne lisent `β` qu'à travers les poids relatifs. La normalisation par `√x` (figures) conserve le facteur
`x^{β−1/2}` ; seule une division par `x^β` l'effacerait (jamais utilisée). Le signal exact accompagne chaque vue normalisée.

## 7. Module Lean expérimental (hors build)

`lean/BeatsE303.lean`, compilé seul (`lake env lean experiments/E303_THREE_ON_COLLECTIVE_BEATS/lean/BeatsE303.lean`, sortie
`lean/BeatsE303.out.txt`, EXIT=0) ; neuf théorèmes, axiomes standard seulement, aucun `sorry`/`admit` :
`exact_three_interference_normSq`, `pairBeat_period`, `beat_growth_eq_exp_iff`, `pairBeat_abs_le`, `exactSignal_deriv_re`,
`conjSignal_eval` (`E_ρ̄ = conj E_ρ`), `pair_eval_eq_two_re` (`E_ρ + E_ρ̄ = 2 Re E_ρ`), `real_pair_product` (différence + somme),
`real_two_pair_energy`. Ce sont des identités vraies pour toute partie réelle `β > 0` ; aucune ne contraint `β`.

## 8. Verdict

| | Définition | Formule / preuve / mesure | Témoin contradictoire | Résultat | Statut |
|---|---|---|---|---|---|
| **A** | battements collectifs identifiables | `S₃²/x` = lente (différences) + rapide (sommes) ; périodes exactes en `log x` | hauteurs témoins : mêmes identités avec leurs fréquences | OUI | démontré (Lean, E5–E8) |
| **B** | intervalles intrinsèques sans premiers | six canaux ; fenêtres `π/T₁` ; hiérarchie déplace / crée / supprime | — | OUI | démontré (définitions) et mesuré |
| **C** | correspondance aux écarts premiers | exacte : impossible (`O(log X)` événements, Jensen) ; approchée : distance aux premiers non meilleure que les témoins | 200 triplets de hauteurs | exacte NON ; approchée NON au niveau de l'écart individuel | démontré (exacte) ; mesuré (approchée) |
| **D** | apport du canal de comptage | superposition des trois paires suit la demande dans les fenêtres de la première Tour (73 %, corr. 0,62, témoins 50 %, −0,01) ; `p̂_n` amélioré de R seul à N = 3 (0,89 → 0,41 ; 10,7 → 8,0), mieux que 100 % des témoins | 200 triplets, deux témoins déterministes | OUI pour la position moyenne et la densité à l'échelle de la première Tour ; NON pour l'écart suivant individuel au-delà de 100 (`ĝ` inchangé) et pour le saut en `p` | mesuré |

Le mécanisme exact : les trois paires conjuguées produisent trois oscillations réelles dont la superposition (constructive ou
destructive) corrige le fond `li` ; à l'échelle des fenêtres de la première Tour cette superposition reproduit le signe et la
forme de la demande arithmétique ; à l'échelle d'un écart premier, trois fréquences ne suffisent pas (borne de Jensen,
résolution `π/T₃` en `log x`). Aucune conclusion sur RH ; aucun zéro hors ligne.

## 9. Fichiers et reproduction

`python3 e303_collective_beats.py` (depuis `experiments/`, ≈ 3 min, 8 processus) : 19 contrôles PASS (`run.log`,
`run_stdout.log`, `e303_results.json`). Tables : `collective_events.csv`, `interference_scales.csv`, `interference_points.csv`,
`hierarchy_events.csv`, `hierarchy_summary.csv`, `counting_obstruction.csv`, `first_tower_windows.csv`,
`prime_gaps_vs_events.csv`, `counting_contributions.csv`, `counting_predictions.csv`, `counting_predictions_per_prime.csv`,
`witness_events.csv`, `normalization_audit.csv`. Figures (PNG, SVG, HTML ; 3D pour 1, 3, 6) : 1 paires conjuguées et
superposition, 2 deux échelles d'interférence, 3 événements du signal collectif, 4 hiérarchie, 5 écarts contre intervalles,
6 contributions par écart, 7 comptage, 8 erreurs et témoins, 9 fenêtres de la première Tour.
