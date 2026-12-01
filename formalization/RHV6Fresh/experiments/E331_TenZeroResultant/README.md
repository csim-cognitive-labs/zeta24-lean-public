# E331 — Dix zéros : même construction, comparaison 3 → 10, lois candidates, obligations Lean

Date : 2026-10-17. Le protocole est celui d'E330, dont il réutilise `../E330_ThreeZeroResultant/run_resultant.py`. Hauteurs : `mpmath.zetazero` à 30 chiffres pour N ≤ 10, puis Odlyzko pour l'extension.

```bash
python3 formalization/RHV6Fresh/experiments/E331_TenZeroResultant/e331_ten_zero_resultant.py   # 94 s
```

Sorties :
- données : `E331_resultats.json`, `E331_parametres_initiaux.csv`, `E331_ecarts.csv`, `E331_journal.txt` ;
- figures : `E331_six_vues`, `E331_comparaison_3_10`, `E331_ecarts_canal_pi` (PNG et SVG) ;
- sonde Lean : `lean/ProbeE331_ResultantCandidates.lean` et `lean/ProbeE331_compiler_output.txt`.

## 1. Construction à dix zéros

On pose `Q_10(u) = Σ_{j≤10} e^{iT_j u}`, avec :

```
T = 14.1347, 21.0220, 25.0109, 30.4249, 32.9351, 37.5862, 40.9187, 43.3271, 48.0052, 49.7738
```

Les valeurs complètes à quinze chiffres sont dans le CSV.

| Contrôle | Valeur |
|---|---|
| `Re Q = A cos Φ` | 6,2·10⁻¹³ |
| ⟨A²⟩ | 9,42 (Parseval : 10) |
| A_max | 6,00 |
| A_min | 0,0104 en x = 5,94 |
| Constante `S_10(2)`, par Ei (mpmath) | −0,020575216705610 |
| Méthode 2 contre méthode 1, GL 8 | 2,4·10⁻¹⁴ |
| Méthode 2 contre méthode 1, GL 16 h/4 | 2,1·10⁻¹⁴ |
| Méthode 2 contre méthode 1, GL 4 h | 1,2·10⁻¹² |
| Méthode 2 contre méthode 1, GL 4 4h | 7,4·10⁻⁸ |
| mpmath, 30 chiffres | 2,8·10⁻¹⁷ |
| Égalité à N = 100 | 1,2·10⁻¹³ |

La fréquence instantanée parcourt `[−1086, 410]` et sort de `[T_1, T_10]` sur **14,0 %** de la grille. Sa moyenne pondérée par `A²` vaut `33,93` ; la moyenne des `T_j` est `34,31`. Il n'y a pas de fréquence unique.

## 2. Comparaison 3 → 10, canal J, sur [2, 1000]

| Mesure | N = 3 | N = 10 |
|---|---|---|
| RMS du complément (grille) | 0,525 | 0,437 |
| max \|E\| (grille) | 2,03 | 1,65 |
| RMS aux milieux d'écarts | 0,354 | 0,240 |
| max aux milieux | 1,32 | 0,82 |
| corrélation par écart ΔS contre Δ(J0 − F) | 0,422 | 0,619 |
| concordance des signes par écart | 0,645 | 0,681 |
| canal π : RMS aux milieux | 0,352 | 0,267 |

**Dégradations locales.** Elles ne sont pas masquées par l'amélioration globale.
- Aux milieux d'écarts, `|E_10| > |E_3|` sur **34,1 %** des points, dans le canal J comme dans le canal π.
- Sur les fenêtres de 20 écarts consécutifs, l'ajout dégrade **2,7 %** des fenêtres. Le pire rapport, 1,11, est atteint sur `x ∈ [501, 625]`.
- Le rapport local est tracé dans `E331_comparaison_3_10` (vue 3).

## 3. Liaison résultante → premiers (test, témoin à la densité du fond)

| Statistique | N = 3 | N = 10 |
|---|---|---|
| ⟨Re Q_N(log p)⟩, 168 premiers | −0,245 (z = −2,7) | −0,740 (z = −4,5) |
| distance relative aux extrema de S_N | z = −0,2 | z = +0,9 |

Les dix moyennes `⟨cos T_j log p⟩` sont toutes négatives, de −0,044 à −0,104.

Lecture :
- Les premiers sont **statistiquement** placés là où la correction croît. C'est le contenu de la formule explicite : les sauts de `J0` sont ce que les modes reproduisent.
- Ils ne sont **pas** attirés par les extrema ni par les contacts.
- Aucune liaison « extremum ou contact → premier » n'est établie ; elle n'est donc pas démontrable sous cette forme.

## 4. Extension (secondaire) : N = 30 … 5000, aux milieux d'écarts

| X | N | RMS du complément | max \|E\|·log x/√x | max \|E\|·T_N/(x log²x) | exposant de l'enveloppe par décade |
|---|---|---|---|---|---|
| 10³ | 3 / 100 / 5000 | 0,354 / 0,085 / 0,006 | 0,30 / 0,07 / 0,006 | 0,10 / 0,32 / 0,63 | — |
| 10⁴ | 3 / 100 / 5000 | 1,19 / 0,48 / 0,041 | 0,53 / 0,18 / 0,021 | — | 0,73 / 0,80 / 0,82 |
| 10⁵ | 3 / 100 / 5000 | 3,17 / 1,44 / 0,254 | 0,53 / 0,27 / 0,061 | ≤ 2,1 pour tout N | 0,62 / 0,73 / 0,85 |

Lecture :
- Le complément décroît avec N sur une fenêtre fixée. C'est une troncature : la convergence n'est pas démontrée.
- **À N fixé**, l'enveloppe du complément croît plus vite que `√x` (exposant 0,6 à 0,85 par décade). Une loi « complément d'une troncature fixée en `O(√x/log x)` » est donc **contredite par les données**, et rejetée.
- Une borne à l'échelle `√x` ne peut porter que sur la limite `N → ∞`, c'est-à-dire sur la queue entière.
- La forme inconditionnelle de Perron tronquée, `x log²x/T_N` (exposant 1), est respectée : rapport ≤ 2,1. Elle ne sépare rien.

## 5. Lean

**Module fermé** `RHV6Fresh/Terminal/OscillationResultant.lean`. Il est importé par la racine, non composé dans la chaîne. Axiomes standard.
- **§1** :
  - `unitResultant`, `weightedResultant` ;
  - `_re` (partie réelle) ;
  - `resultant_amplitude_phase` (`‖Q‖ cos arg Q = Re Q`) ;
  - `_insert` (N → N + 1) ;
  - `weightedResultant_eq_unit` (sur la ligne) ;
  - `norm_unitResultant_le` (`‖Q_N‖ ≤ N`), `norm_weightedResultant_le` ;
  - `unitResultant_hasDerivAt`.
- **§2** `counting_density_sum_eq` : `Σ b_z' = −2/(√x log x)·Re Q_s(log x)`, résultante pondérée, toute position radiale ; et `_unit`.
- **§3** `countingSum_hasDerivAt`, `countingSum_eq_resultant_integral` (égalité centrale avec constante initiale), `countingSum_eq_unit_resultant_integral`.
  - `Ei` est absent de Mathlib : la primitive locale de `e^w/w` est une hypothèse explicite, comme dans `BackgroundModulation`.
  - Aucun axiome n'affirme une conclusion.
- **§4** `countingSum_insert`, `complement_insert` : ajouter un zéro retire exactement sa contribution, sans aucune borne.

**Lois candidates soumises au compilateur** (sonde hors build, noyau `l`, `hZone` de la sonde E329) :

| Candidat | Énoncé | Compilateur | Statut |
|---|---|---|---|
| K1 | le poids de l'arrivée dans la résultante est celui d'un mode unité, `e^{(β−1/2)u} = 1` en un `u ≠ 0` | **ferme** `False` | caractérisation de la ligne : le but réécrit, pas une loi |
| K2 | complément borné à l'échelle commune, uniformément en N ; forme formalisable par les premiers seuls : `∃ B, ∀ m, \|S_{α₀}(m)\| ≤ B` (E329) | but résiduel affiché | force d'un demi-plan sans zéro ; non démontré ; la forme à N fixé est contredite (§4) |
| K3 | ce que la résultante finie donne sans hypothèse : `‖Q_N‖ ≤ N`, `‖Q_s‖ ≤ Σ e^{(β−1/2)u}` | `⊢ False` reste | vrai pour toute famille, ne lit pas l'arrivée |

**Build.** `lake build RHV6Fresh` donne une seule erreur, inchangée : `DemonstrationChain.lean:484`, `⊢ False`. Aucun fait n'est consommé et aucune implication n'est raccordée à `arrival_low_contradiction`, car aucune implication indépendante n'est démontrée.

## 6. Réponse à la question scientifique

La résultante rend visible **où** la position radiale entre : uniquement par le poids `e^{(β−1/2)u}` de chaque mode (`counting_density_sum_eq`).

L'identité complète, sur tous les zéros, s'écrit au sens des distributions :

```
Σ_ρ e^{(β−1/2)u} e^{iTu} = −(u/2) e^{−u/2} (dJ0 − dF)/du
```

Le côté premier est le peigne `Λ(n) n^{−1/2} δ_{log n}` moins le fond. L'ordre exact des premiers impose ce peigne. Il impose donc le **besoin** collectif, mais la répartition de ce besoin en amplitudes `e^{(β−1/2)u}` reste une conséquence de l'identité, non une contrainte qui la précède.

Les lois quantitatives examinées se répartissent ainsi :
- **vrai pour toute famille, ne sépare rien** : `‖Q_N‖ ≤ N` et Perron tronqué ;
- **contredit par les données** : complément d'une troncature fixée à l'échelle `√x` ;
- **force d'un demi-plan sans zéro, ou de RH** : borne uniforme en N du complément, et amplitude unité de l'arrivée.

**Aucune loi de compensation indépendante de RH n'est identifiée.** La construction reste utile : elle ramène toute candidate future à un énoncé sur la queue `S_∞ − S_N`, uniforme en N, lisible sur le peigne des premiers seuls.

## 7. Complément prioritaire : espace commun u = log x, canal J, N = 3 et N = 10

Script `e330_e331_espace_commun.py`, durée 524 s. Sorties :
- `E330_E331_espace_commun.json` et `_journal.txt` ;
- `E330_E331_tableau_commun_fenetres.csv` et `E330_E331_tableau_commun_modes.csv` ;
- figure `E330_E331_espace_commun.png/.svg`.

### 7.1 Les quatre identités, vérifiées séparément par Ei et par intégration (x ≤ 10⁵)

| Identité | N = 3 | N = 10 | Lean |
|---|---|---|---|
| (1) `‖Q‖² = N + 2Σ_{i<j} cos((T_i − T_j)u)` | 1,6·10⁻¹³ | 1,6·10⁻¹² | `normSq_unitResultant_split` |
| (2) `Re Q = ‖Q‖ cos arg Q` | 1,1·10⁻¹⁵ | 2,2·10⁻¹⁵ | `resultant_amplitude_phase` |
| (3) `dS/dx = −2 Re Q(log x)/(√x log x)` : dérivée analytique des Ei, relatif | 3,0·10⁻¹⁶ | 2,6·10⁻¹⁶ | `countingSum_hasDerivAt` |
| (3) même identité par différences finies, absolu | 2,6·10⁻¹⁰ | 1,2·10⁻⁹ | |
| (4) `ΔS` sur chaque fenêtre : Ei contre intégrale de Q | 1,5·10⁻¹³ | 3,0·10⁻¹³ | `countingSum_eq_resultant_integral` |

Les quatre identités valent **pour tout ensemble de fréquences et toute position radiale**. Aucune n'est une contrainte.

### 7.2 Variation exigée contre variation produite, fenêtres intégrées

Bornes communes : les milieux d'écarts, sans saut sur aucune borne. Le fond `F` est le même des deux côtés. Aucune dérivée de `J0` n'est prise.

Tableau commun pour x ≤ 10⁵ :
- `ΔC = Δ(J0 − F)` est la variation exigée ;
- `ΔS_N` est la variation produite ;
- la compensation est mesurée par `Σ_j |ΔS_j| / |ΔS_N|` (médiane) ;
- les croisés sont `⟨2Σ_{i<j} cos⟩` sur la fenêtre, en forme fermée.

| N | fenêtres | nombre | ⟨‖Q‖²⟩ | croisés | vitesse de phase (T̄) | compensation | RMS exigé | RMS produit | RMS erreur | corr. | signes |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 3 | écart | 9590 | 3,105 | +0,105 | 22,06 (20,06) | 2,07 | 0,508 | 0,029 | 0,507 | 0,045 | 0,513 |
| 3 | 12 écarts | 799 | 3,104 | +0,104 | 22,05 | 2,05 | 2,048 | 0,233 | 2,036 | 0,109 | 0,533 |
| 3 | 24 | 399 | 3,106 | +0,106 | 22,05 | 2,08 | 2,712 | 0,413 | 2,686 | 0,139 | 0,546 |
| 3 | 36 | 266 | 3,104 | +0,104 | 22,06 | 1,97 | 2,955 | 0,569 | 2,905 | 0,182 | 0,549 |
| 3 | décade | 5 | 3,090 | +0,090 | 19,92 | 1,66 | 1,673 | 1,619 | 0,782 | 0,839 | 1,000 |
| 10 | écart | 9590 | 10,956 | +0,956 | 33,00 (34,31) | 3,66 | 0,508 | 0,051 | 0,506 | 0,092 | 0,522 |
| 10 | 12 | 799 | 10,956 | +0,956 | 33,14 | 3,66 | 2,048 | 0,391 | 2,012 | 0,188 | 0,556 |
| 10 | 24 | 399 | 10,968 | +0,968 | 33,16 | 3,74 | 2,712 | 0,710 | 2,614 | 0,266 | 0,586 |
| 10 | 36 | 266 | 10,960 | +0,960 | 33,11 | 3,65 | 2,955 | 0,934 | 2,821 | 0,298 | 0,605 |
| 10 | décade | 5 | 9,828 | −0,172 | 32,32 | 2,88 | 1,673 | 1,558 | 0,418 | 0,957 | 1,000 |

Les moyennes sur les écarts sont pondérées par écart, donc dominées par les grands x. Les croisés n'y tendent pas vers 0, ce qui est un effet de pondération. Sur les décades, pondérées en u, ils sont proches de 0, comme le prévoit Parseval.

Lecture :
- Avec 3 ou 10 fréquences, la variation produite par écart est **dix fois plus petite** que la variation exigée. L'écart premier est porté par les fréquences hautes absentes.
- Sur les décades, 10 zéros expliquent 91 % de la variation exigée.
- La compensation entre fréquences est substantielle : la somme des modules vaut 2 à 3,7 fois le module de la somme.

### 7.3 Fréquences : lissage explicite identique des deux côtés

Le même noyau est appliqué aux deux côtés : une fenêtre de Hann `H` sur un intervalle de u, et la transformée `X(T) = ∫ H e^{−iTu} dμ`.
- Côté premiers seuls : `dμ_P = −(u/2)e^{−u/2}(dJ0 − dF)`. C'est une intégrale de Stieltjes, donc une somme exacte sur les sauts `p^m` de poids `−½ log p · p^{−m/2}`, plus le fond `F` en quadrature.
- Côté zéros : `dμ_N = Re Q_N du`, par l'identité (3).

Un mode unité donne une amplitude lue `a(T) = |X(T)|/(∫H/2) ≈ 1` et une phase lue nulle.

Résultats :
- **Pics lus sur les premiers seuls**, u ∈ [log 2, log 10⁶], résolution 0,96 : 14,135 ; 21,02 ; 25,01 ; 30,425 ; 32,935 ; 37,585 ; 40,92 ; 43,33 ; 48,01 ; 49,77 ; 52,97. Ce sont les onze premières hauteurs.
- Le même noyau appliqué aux 5000 zéros publiés donne `X_5000`. On a `RMS |X_P − X_5000|/(∫H/2) = 6,5·10⁻¹⁰` sur T ∈ [8, 56] (4,9·10⁻¹⁰ en fenêtre basse, 1,2·10⁻⁹ en haute). **C'est la formule explicite de Weil, avec un noyau de Hann, vérifiée à 10⁻⁹.** C'est une identité, pas une loi.
- Les écarts à `X_10` et `X_3` (0,13 et 0,35) mesurent seulement les modes manquants.

Amplitude et phase de chaque fréquence, lues sur les premiers seuls :

| j | T_j | amplitude (fenêtre entière) | phase | basse [2, 10³] / haute [10³, 10⁶] | (β̂ − 1/2) premiers | contrôle (5000 zéros ON, même noyau) |
|---|---|---|---|---|---|---|
| 1 | 14.1347 | 1,000 | +0,000 | 1,000 / 1,000 | −0,0001 | −0,0001 |
| 2 | 21.0220 | 1,000 | +0,000 | 0,999 / 1,003 | +0,0006 | +0,0006 |
| 3 | 25.0109 | 1,000 | −0,000 | 0,999 / 1,003 | +0,0006 | +0,0006 |
| 4 | 30.4249 | 1,001 | −0,001 | 1,024 / 0,993 | −0,0047 | −0,0047 |
| 5 | 32.9351 | 1,001 | +0,001 | 1,024 / 0,992 | −0,0049 | −0,0049 |
| 6 | 37.5862 | 1,000 | −0,000 | 1,005 / 0,995 | −0,0016 | −0,0016 |
| 7 | 40.9187 | 1,000 | −0,000 | 1,034 / 0,976 | −0,0088 | −0,0088 |
| 8 | 43.3271 | 1,000 | +0,000 | 1,022 / 0,983 | −0,0059 | −0,0059 |
| 9 | 48.0052 | 1,005 | +0,002 | 1,054 / 1,010 | −0,0066 | −0,0066 |
| 10 | 49.7738 | 1,006 | −0,001 | 1,060 / 1,008 | −0,0077 | −0,0077 |

Pour chaque mode, l'écart entre les premiers et le contrôle reste sous 2·10⁻¹¹ (amplitude, phase et β̂). Le déplacement apparent de β̂, jusqu'à 0,009, est donc **entièrement** une fuite du noyau entre fréquences voisines.

### 7.4 Ce qui est nouveau, et ce qui ne l'est pas

**Identités, vraies pour tout ensemble de fréquences et toute position radiale :**
- (1) à (4) ;
- l'égalité des deux côtés de la fenêtre ;
- l'égalité des transformées lissées, c'est-à-dire la formule de Weil.

**Mesure finie, lue sur les premiers seuls**, avec un noyau explicite et sur deux fenêtres :
- chaque fréquence a une amplitude **constante entre fenêtres**, égale à celle d'un mode unité, et une phase nulle ;
- la précision est celle du contrôle, avec un résidu < 2·10⁻¹¹.

Portée de cette mesure :
- C'est la contrainte quantitative que l'ordre exact des premiers impose aux amplitudes. Elle est **mesurée**, non démontrée.
- Elle ne vaut qu'aux fréquences lues et sur un horizon fini.
- Les fréquences sont celles des zéros connus sur la ligne. **On ne conclut à aucune impossibilité OFF** de leur présence.

**Lean.** Les identités (1) à (4) sont compilées. La première implication qui exige une propriété indépendante des premiers est isolée et affichée par le compilateur (sonde `lean/ProbeE331_ResultantCandidates.lean`, but non fermé) :

```
⊢ ∃ u₁ u₂, u₁ < u₂ ∧ ‖weightedResultant {l} β T u₁‖ ≤ ‖weightedResultant {l} β T u₂‖
```

Elle se lit : « le poids du mode de l'arrivée ne décroît pas entre deux fenêtres ». La fermeture à partir de cette obligation est compilée (`norm_weightedResultant_singleton`, `mode_weight_nondecreasing_iff`). L'obligation n'est jamais posée en hypothèse.

Pour un `l` donné, elle est la caractérisation de `β_l ≥ 1/2`. Quantifiée sur tous les zéros, elle a la force de RH.

Le pas « variation exigée par fenêtre ⟹ poids du mode de l'arrivée » demanderait deux éléments absents :
- la formule explicite du canal J, absente du dépôt ;
- l'isolement d'un mode dans une somme infinie à horizon fini, que l'unicité n'opère qu'avec l'horizon entier.
