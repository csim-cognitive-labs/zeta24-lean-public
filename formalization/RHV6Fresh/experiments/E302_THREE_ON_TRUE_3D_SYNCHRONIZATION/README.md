# E302 — Trois Tours ON : géométrie 3D, contacts, fond li, écarts premiers, synchronisation

Expérience du 2026-10-14 (mandat « reconstruction intégrale des trois Tours ON, synchronisation première et validation géométrique
3D »). **Phase ON uniquement** : trois premiers zéros, aucun zéro OFF, aucun quartet, aucune comparaison ON/OFF, aucune conclusion
sur RH. Nom proposé par le mandat : `E207_THREE_ON_TRUE_3D_SYNCHRONIZATION` ; le numéro E207 étant déjà pris
(`e207_collective_contact_geometry`), l'expérience est publiée sous E302, sans écraser E204, E205 ni E207.

Script unique : `three_on_3d.py` (≈ 5 min ; numpy, scipy, mpmath, matplotlib, plotly). **82 contrôles exécutés, 82 PASS, 0 FAIL**
(`checks.json`, journal `run.log`). Aucun fichier Lean modifié.

| Fichier | Contenu |
|---|---|
| `zeros_provenance.csv` | les trois hauteurs (mpmath 40 chiffres, mandat, Odlyzko, boules Arb E176, `|ζ(ρ)|`) |
| `tower_definitions.csv` | les douze définitions de Tour du dépôt, lues dans les sources Lean (fichier, ligne, texte) |
| `contacts.csv` | 1 235 contacts, 14 types distincts, avec x, coordonnées 3D, phase, amplitude, rayon, étage, premiers voisins, écart, résidu, précision |
| `contact_inversion.csv` | inversion `(T, β)` par famille de points |
| `prime_gaps.csv` | 168 écarts `p ≤ 1000` : `g = 6a + r`, état mod 6, avance de phase et demi-tours de chaque Tour |
| `reconstruction_metrics.csv` | erreurs RMS canaux J et π pour 0, 1, 2, 3, 300, 5000 zéros |
| `synchronizations.csv` | dix synchronisations candidates (S1–S9, S3a/S3b), définition, équation, mesure, résidu, robustesse, verdict |
| `prime_resonance.csv`, `prime_resonance_scan.csv` | résonance des premiers aux hauteurs (S3b) |
| `rigidities_136_audit.csv` | R1–R136 : énoncé exact (SEM §12, ligne), objet, applicabilité, test, résultat, porteurs Lean localisés, statut |
| `contacts_audit_old_vs_new.csv` | contacts d'E204, E205, E207 contre les contacts recalculés |
| `figures/` | figures 1 à 7 et 5b : HTML 3D interactif (plotly, `plotly.min.js` local), PNG 200 dpi, SVG, JSON des traces |

## 1. Les trois zéros

`ρ_j = 1/2 + iT_j`, `T = 14,134725141734693790…`, `21,022039638771554993…`, `25,010857580145688763…` : recalculés par
`mpmath.zetazero` à 40 chiffres (écart au mandat < 5·10⁻¹⁹), contenus dans les boules Arb d'E176, conformes au fichier Odlyzko du dépôt
(9 décimales, écart ≤ 2,7·10⁻¹⁰), `|ζ(ρ)| < 3·10⁻⁴⁰`. Le statut ON des trois n'est **pas** une hypothèse numérique : il est démontré dans
Lean (`first_three_zeros_control`, `DemonstrationChain.lean:361` : `N(15) = 1`, `N(22) = 2`, `N(28) = 3`, membres ON, miroir confondu).
Contrôles indépendants : trois changements de signe de `Z(t)` sur `]0,5 ; 28]`, `mpmath.nzeros` = 1, 2, 3.

## 2. Quelle Tour ? (définition retenue)

Les sources Lean donnent une seule Tour : `zeroTerm z q = q^ρ/ρ` (`ExplicitFormulaLink.lean:67`) ; les autres objets en dérivent
(`pairContribution = −2 Re`, `normalizedRadius = ‖·‖/√x`, `rescaledTower(u) = e^{−u/2}·zeroTerm(e^u)`, `pointCurve`, `towerPosition`,
`windingContact = exp((arctan(T/β) + kπ)/T)`, `lineContact`, `radialFactor`, liste complète dans `tower_definitions.csv`).
**Retenue : `q_ρ(x) = x^ρ/ρ`, repère `(log x, Re q, Im q)`.** Elle tourne réellement : vitesse angulaire `T` par unité de `log x`,
rayon `√x/|ρ|` croissant, départ `q(1) = 1/ρ`, pôle de rotation = l'axe `Re = Im = 0`. Elle ne part pas du zéro.
La forme d'E205 `Γ_ρ = ρ + q_ρ − q_ρ(1)` (départ en `ρ`) est une **translation de représentation** : elle n'existe dans aucun énoncé
Lean, elle place la courbe de valeurs dans le plan des zéros ; elle est montrée (figure 1, panneau droit) et étiquetée comme convention.

## 3. Contacts (cinq familles, jamais confondues)

| Type | Équation | Résultat sur x ≤ 1000 |
|---|---|---|
| A, phase | `Im(x^ρ/ρ) = 0` | 31 / 46 / 55 contacts ; racines numériques indépendantes = forme close `exp((arctan(T/β) + kπ)/T)` à 3·10⁻¹⁵ ; couverture exacte (phase strictement croissante) ; un contact par demi-tour, côté alterné, `|Re q| = rayon` ; raffinement mpmath ≤ 10⁻¹⁵ |
| A2, extrema de la contribution de comptage | `cos(T log x) = 0` | 31 / 46 / 55 ; ne dépendent que de `T` |
| B, intersections géométriques entre Tours | `q_a(x) = q_b(x)` | **aucune, démontré** : `|q_a|/|q_b| = |ρ_b|/|ρ_a|` constant ≠ 1 ; ancrées `Γ` : aucune sur x ≤ 1000 (borne inférieure démontrée de la distance 1,13 à 7,27) ; 21 croisements de **projection** (à des `x` différents), listés comme tels |
| C, contact avec li (individuel) | `Re Ei(ρ log x) = 0` | 32 / 47 / 55 ; couverture exacte par morceaux monotones (les points critiques sont connus exactement) ; ce ne sont pas des contacts de phase |
| C, contact avec li (collectif) | `J_N = li` (avec `C(x)`) | 1, 3, 5 intersections pour N = 1, 2, 3 (la correction `C ≈ −log 2` décale le fond) |
| D, comptage premier (canal π) | `Π_N = π₀` hors sauts ; traversée des sauts | N = 1, 2, 3 : 118 / 124 / 146 intersections (stables entre densités ×2 et ×4 ; la densité ×1 manque des racines quasi tangentes) ; 115 / 119 / 136 des 168 sauts premiers traversés |
| E, entre Tours | phase : `(T_b − T_a) log x − (φ_b − φ_a) ∈ πℤ` | 49 instants d'alignement de phase (progression arithmétique en `log x`), aucun n'est une intersection spatiale ; aucune quasi-coïncidence triple (attendu par hasard 0,13) |

**Inversion.** `T = π/log(C_{k+1}/C_k)`, `β = T cot(T log C_k)` exige deux contacts de PHASE consécutifs du même signal ; elle restitue
`(T, 1/2)` à 4·10⁻¹¹ près — c'est-à-dire la donnée d'entrée, ce qui ne certifie rien. Appliquée aux intersections avec li, elle donne
`|β − 1/2|` médian ≈ 10³ ; appliquée aux extrema, `β = 0` exactement : formule non applicable hors des contacts de phase.

## 4. Fond, canaux, reconstruction

`li(x) = Ei(log x)` (courbe, pas droite) ; canal `J` : `J₀ = Σ_{p^k ≤ x} 1/k` (milieu des sauts) ; `J_N = li + C − 2Σ_{j≤N} Re Ei(ρ_j log x)`,
`C(x) = −log 2 + ∫_x^∞ dt/(t(t²−1) log t)` ; canal π par Möbius (`Σ μ(m)/m J₀(x^{1/m}) = π₀` vérifié exactement). Crible vérifié par
une seconde méthode jusqu'à 10⁵ (et 10⁶). Erreur RMS sur x ≤ 1000 :

| N zéros | 0 | 1 | 2 | 3 | 300 | 5000 |
|---|---|---|---|---|---|---|
| canal J | 0,687 | 0,619 | 0,549 | 0,522 | 0,188 | 0,031 |
| canal π | 0,715 | 0,638 | 0,558 | 0,530 | 0,189 | 0,032 |

Aucune somme finie n'est la reconstruction exacte ; le résidu `E₅₀₀₀` est mesuré par différence et `E₃ = A₄:₅₀₀₀ + E₅₀₀₀` est vérifié.

## 5. Synchronisations mesurées (`synchronizations.csv`)

- **S4 — contributions et événements premiers (VÉRIFIÉE, sélective en hauteur).** La correction exacte demandée au spectre,
  `J₀ − li − C`, passe de RMS 0,545 (aucun zéro) à 0,358 avec les trois vraies Tours, corrélation des incréments 0,45. Témoins : 400
  triplets de Tours ON à hauteurs aléatoires dans [10, 30] : RMS médian 0,708 (pire que sans zéro), corrélation médiane −0,005,
  **aucun** n'atteint 0,358 ; hauteurs ×(1 ± 0,5 %) : 0,42–0,44 ; ×(1 ± 2 %) : 0,81–0,83. La synchronisation collective des trois Tours
  avec le comptage est réelle et propre aux vraies hauteurs ; c'est la formule explicite, connue.
- **S3b — les premiers résonnent aux hauteurs (VÉRIFIÉE, classique).** `Σ_{p≤x} p^{−iT_j} − ∫_2^x t^{−iT_j}/log t dt ≈ −li(√x)` :
  rapports 1,18 / 1,03 / 0,96 en x = 10⁶ ; balayage de t ∈ [10, 32] : les quatre plus hauts pics sont 14,12 / 20,98 / 25,06 / 30,56,
  c'est-à-dire les quatre zéros de l'intervalle (le 4ᵉ, hors périmètre, apparaît aussi). Lecture de `T`, pas de `β`.
- **S3a — premiers et contacts (NON TROUVÉE).** La position des premiers dans les cellules des trois Tours suit la loi du fond
  `1/log t` (KS p = 0,88 / 0,90 / 0,99) ; contre l'uniforme, l'écart apparent (p = 0,003 pour Z1) vient de la seule densité du fond.
- **S5 — intersections avec li (VÉRIFIÉE, asymptotique).** `X_k` suit le contact de phase d'un quart de tour :
  `T log X_k = φ + π/2 + kπ − arg(1 + 1/(ρ log X_k)) + O(1/(T log x)²)` ; écart décroissant (Z1 : 4,5·10⁻² → 7,3·10⁻⁴).
- **S2 — entre Tours (IDENTITÉ).** Alignements de phase exactement aux instants `(φ_b − φ_a + mπ)/(T_b − T_a)` ; aucun verrouillage,
  aucun lien avec les premiers.
- **S1, S7, S8 (IDENTITÉS).** Avance de phase sur un écart `T_j log(p_{n+1}/p_n)` (résidu 1,6·10⁻¹⁴) ; Tour plus haute plus rapide, à
  l'intérieur (contacts emboîtés, 77 indices), `T_j/T_{j+1} < A_{j+1}/A_j < 1` ; raccords `M = 3` (Z1→Z2) et `M = 5` (Z2→Z3), transport
  `0,672607`, `0,840586` = `|ρ_e|/|ρ_l|` à 2·10⁻¹⁶.
- **S6 (MESURÉE).** Les intersections collectives de `J_N` avec li ne sont pas la réunion des intersections individuelles.
- **S9 (CONSTATÉE, NON DÉRIVÉE).** Facteur radial `λ = 1` pour les trois (grilles non translatées) : conséquence de `β = 1/2`, donnée
  certifiée ; aucune synchronisation mesurée ne le produit.

## 6. Rigidités R1–R136 (`rigidities_136_audit.csv`)

Énoncés exacts lus dans `RHV6final_STRATEGIE_SEMANTIQUE.md` lignes 1177–1330 ; porteurs Lean de l'inventaire E301 localisés dans les
sources. **89 PASS, 0 FAIL, 26 non applicables** (énoncés sur un zéro hors ligne, une paire, un double, une cellule VHV, un monde témoin :
hors de la phase ON), **21 non vérifiables ici** (observations d'autres expériences non rejouées, caractérisations ⟺ cible, énoncés
d'exposant `θ*`, énoncés Lean non reproductibles numériquement). Les 89 PASS ne sont pas 89 preuves indépendantes : la plupart sont des
identités vraies pour tout zéro ON (E301 : 217 identités sur 336 porteurs) et plusieurs se ramènent au même test.

## Bilan (phase ON)

1. **Géométrie.** Les trois Tours sont reconstruites depuis la définition Lean `x^ρ/ρ` : hélices réelles autour de l'axe de rotation,
   fréquences `T_j`, rayons `√x/|ρ_j|`, départ `1/ρ_j`. L'ancrage en `ρ` (E205) est une convention de représentation, signalée. Aucune
   intersection spatiale entre Tours n'existe (démontré) ; les croisements visibles en projection sont à des `x` différents.
2. **Contacts.** Calculés et couverts : contacts de phase (forme close démontrée, vérifiée numériquement), extrema, intersections avec
   li (couverture exacte), intersections collectives, intersections et traversées du comptage π, alignements de phase entre Tours.
   L'inversion `(T, β)` ne vaut que pour les contacts de phase et ne fait que restituer l'entrée. Les contacts d'E204, E205, E207 sont
   confirmés à ≤ 1,3·10⁻¹⁰ en `log x` (écart dû aux hauteurs Odlyzko à 9 décimales) : aucune erreur de contact détectée.
3. **Synchronisation.** Relation vérifiée : la formule explicite. Les trois Tours, et elles seules parmi des Tours ON de hauteurs voisines
   ou aléatoires, réduisent l'écart au comptage (S4) ; les premiers résonnent exactement aux hauteurs (S3b) ; l'intersection avec li suit
   le contact de phase d'un quart de tour (S5). **Aucune synchronisation géométrique supplémentaire n'est trouvée** : pas d'attraction des
   premiers aux contacts (S3a), pas de verrouillage de phase entre Tours (S2), pas de coïncidence triple. [CORRIGÉ, §7] La phrase
   « aucune ne lit la partie réelle » était fausse : la contribution exacte de chaque Tour sur chaque écart lit `β` (facteur `t^{β−1}`) ;
   aucune relation ne FIXE `β = 1/2` pour un membre authentique.
4. **Rigidités.** 89 satisfaites, 0 invalidée, 26 non applicables à la phase ON, 21 ouvertes ou non vérifiables ici.

## 7. Correction de l'auteur : synchronisation écart par écart (`per_gap_synchronization.py`, 11 PASS, 3 s)

Défaut corrigé : S4 mesurait un écart GLOBAL (RMS sur toute la plage) ; la synchronisation doit être présente sur CHAQUE écart premier,
puis redémarrer au premier suivant (saut du comptage), et suivre ainsi tous les écarts. Signal exact du canal J
`b_ρ(x) = −2 Re Ei(ρ log x)`, sans aucune normalisation : sa dérivée est la forme de l'auteur `−2 t^{β−1} cos(T log t)/log t`
(quadrature, `β = 1/4, 1/2, 3/4`, écart 8·10⁻¹⁵) ; `∂Δb/∂β ≠ 0` sur 168/168 écarts. Aucune étape ne normalise le facteur radial.

| Mesure (x ≤ 1000, 168 écarts, 168 sauts) | Résultat |
|---|---|
| chaque Tour ON présente sur chaque écart | 168/168 contributions non nulles par Tour |
| intérieurs d'écart, 5000 zéros | signe de la demande suivi sur 100 % ; résidu sous l'échelle de troncature (Gibbs) sur 168/168, rapport max 0,70 |
| redémarrage à chaque premier (saut 1) | résidu sous l'échelle de troncature sur 168/168 |
| résidu par bande, N = 1000 / 2000 / 5000 | décroît dans chaque bande (ex. [2,30[ : 5,3·10⁻³ → 2,8·10⁻³ → 5,1·10⁻⁴) : limite 0 |
| ρ₁ remplacé par la paire 1/2 ± d (poids ½, hypothétique) | défaut non nul sur 168/168 écarts et 168/168 sauts, ordre `d²` (rapport 4,09) ; résidu limite = −défaut ≠ 0 ; déjà au-dessus de la troncature ON à 5000 zéros sur 10 / 20 / 49 % des écarts (d = 0,05 / 0,1 / 0,25), croissant avec x |

Lecture : la famille authentique (ON) suit chaque écart et redémarre à chaque premier, le résidu tendant vers zéro avec le nombre de zéros ;
un remplacement OFF dans cette famille ne suit aucun écart exactement et ne se rétablit jamais. Portée exacte : le contrôle remplace un
membre de la famille authentique (théorème compilé `replacement_not_reconstruct`, E244) ; il n'est pas un zéro hors ligne authentique,
dont la présence modifierait la famille entière que la formule explicite égale aux mêmes premiers. Figure 8 (HTML 3D, PNG, SVG),
`per_gap_synchronization.csv`, `per_gap_checks.json`. Aucun fichier Lean modifié.
