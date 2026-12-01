# E341 — Qualification arithmétique et grammaticale avant l'inversion premiers → zéros

18 octobre 2026. Branche `experiments/e337-counting-plane-20261018`.

**Statut.** Ce document est une qualification, pas une inversion définitive, et pas une preuve de RH. Aucune donnée de zéro n'entre dans le producteur. Aucun zéro OFF n'est fabriqué : les configurations OFF de §V sont des contre-modèles paramétriques, étiquetés comme tels.

Reproduction : `bash run_all.sh`. Le script exécute, dans l'ordre, le producteur (grammaire, puis fonctionnelle), le contrôle de non-circularité, le validateur, puis le module Lean.

---

## I. Audit initial

Le détail est dans `LEAN_CORRESPONDENCE_MATRIX.md` : 99 théorèmes, chacun vérifié par `grep` et lu dans la source. Aucun nom n'est introuvable. Ce que retient E341 :

| Propriété utilisée | Lean | Grandeur comparée | Nature | Usage dans E341 |
|---|---|---|---|---|
| Unicité spectrale | `cpow_series_fibre_sum_zero`, `recovers_member`, `no_intruder` | représentation complète, infinie, exacte, du canal lissé | identité / identifiabilité | ne qualifie aucun modèle tronqué (§V.1) |
| Exclusion d'insertion | `insertTwo_not_reconstruct`, `replacement_not_reconstruct` | famille complète moins un remplacement | conséquence indépendante, aveugle à β | n'exclut pas un OFF authentique |
| Famille authentique | `authentic_family_reconstructs_any_radial` | reconstruction | identité, vraie pour toute β | aucune contrainte radiale |
| Hiérarchie du premier zéro | `onLine_amplitude_hierarchy`, `inside_field_of_onLine` | ‖x^ρ/ρ‖ entre deux zéros **tous deux ON** | conséquence sous hypothèse ON | vérifiée dans son sens exact (G3) |
| Enveloppe de comptage par écart | `gapCountingEnvelope_eq_of_radial` | 2 p^{β−1} g / log p | identité, fonction de β seul | aucune hiérarchie par hauteur dans un écart |
| Besoin constant, amplitude stable, rencontre, champ, rupture | `*_law_iff_riemannHypothesis`, `first_rupture_forbidden_iff` | quantifiées sur tous les zéros | **équivalentes à RH** | jamais utilisées comme prémisse |
| Matrice locale–globale | `gap_matrix_identity`, `transitions_no_constraint_beyond_telescoping` | D_n = S + R ; transitions | identités pour toute β | aucune contrainte |
| Comptage | `arrivals_count_twentyeight` (N(28) = 3) | nombre de zéros, avec multiplicité | certificat fini | entrée (E3) **déclarée** du producteur |
| Densité locale | `zeta_local_zero_count` | N(t, t+1] ≤ A₀ log(\|t\|+3) | **A₀ existentielle** | inutilisable numériquement : on lui substitue Trudgian (externe) |

La hiérarchie du premier zéro n'est jamais confondue avec une domination :
- des contributions signées par écart ;
- des intégrales sur un intervalle ;
- de la somme ;
- sur un OFF authentique.

Dans le canal de comptage, tous les zéros ON ont la même enveloppe par écart. La hiérarchie n'apparaît que sur la contribution entière c_ρ(x) ~ x^{1/2}/(|ρ| log x), voir §IV.

---

## II. Fenêtre grammaticale (Livrable A)

### II.1 Ce que disent les définitions du projet

Les définitions canoniques sont `ZeroPrimeCompleteGrammarBridge.lean` et `SemanticGrammarHierarchy.lean` (rh_gap_criterion, hors du périmètre d'import de RHV6Fresh). Elles fixent la chaîne :

`état s = p mod 6 → transformation τ ∈ {τ11, τ15, τ51, τ55} → classe g mod 6 → pattern (g, τ) → famille de patterns (signature des classes) → MetaPatternView (successions ordonnées, entrée, sortie)`

`completeGrammarBlockOf count pos gap n k` est défini **pour tout (n, k)**. Le mot « complet » y signifie « tous les champs présents », non « fermé ». **La grammaire ne possède pas de notion canonique de fenêtre finie fermée** : c'est un fait établi sur les sources, pas une lacune d'E341.

### II.2 Définition proposée (E341, non canonique)

Une fenêtre (n, k), avec n ≥ 2 (p_n ≥ 5), est **fermée** si :
- **(F1)** son entrée égale sa sortie (retour d'état) ;
- **(F2)** les quatre transformations y figurent.

Une **fenêtre fermée minimale (FFM)** n'a aucun préfixe propre fermé. Le **pavage canonique** est la suite des FFM successives depuis p = 5.

Les gaps 2→3 et 3→5 (n = 0, 1) sont hors grammaire (`meta_pattern_grammar_finite` exige n ≥ 2). Ils sont traités comme bloc initial.

Le module Lean compile (F1) ⟺ équilibre des canaux #AB = #BA (`windowClosed_iff_balanced`), par le verrou déjà compilé `ab_ba_channel_lock`.

### II.3 Résultats

Fichiers : `producer_out/minimal_closed_windows.csv`, `candidate_windows.csv`, `gaps.csv`.

Contrôles :
- 0 violation classe ↔ transition jusqu'à 1,1·10⁶ ;
- 9395 FFM, contiguës, toutes équilibrées, avance ≡ 0 (mod 6) ;
- longueurs de 4 à 40 écarts ; toutes les FFM entrent et sortent dans l'état 5, car le pavage part de 5 ;
- premières FFM : [5,41] (10), [41,71] (7), [71,89] (4), [89,167] (15), [167,227] (10), [227,281] (11).

| Fenêtre | Écarts | Entrée/sortie | Fermée | #τ15 − #τ51 | Puissances internes |
|---|---:|---|---|---:|---:|
| E340-12 [2,41] | 12 (2 init.) | 5/5 | **oui** (= init + FFM₁) | 0 | 7 (4, 8, 9, 16, 25, 27, 32) |
| E340-24 [2,97] | 24 | 5/1 | non | −1 | 10 |
| E340-36 [2,157] | 36 | 5/1 | **non** | −1 | 13 |
| init + FFM₁..₄ [2,167] | 38 | 5/5 | oui | 0 | 13 |
| init + FFM₁..₁₂ [2,617] | 112 | 5/5 | oui | 0 | 21 |
| init + FFM₁..₃₂ [2,1997] | 301 | 5/5 | oui | 0 | 30 |

**Critère de réussite atteint** : la fermeture de [2,41], [2,167], [2,617], … est démontrée à partir des définitions (états, transformations), non présumée. La fenêtre de 36 écarts d'E340 **n'est pas fermée**.

**Constat majeur (G1).** La fermeture grammaticale n'a **aucun rôle spectral** :
- l'identité de §IV–V vaut pour toute fenêtre ;
- les estimations sur fenêtres fermées et non fermées de même taille ne diffèrent que par la longueur : [2,157] contre [2,167], |ΔT₁| = 1,8·10⁻⁶ contre 6,2·10⁻⁸ ; [2,601] contre [2,617], 1,6·10⁻⁸ contre 1,8·10⁻⁸.

Cela est conforme à `transitions_no_constraint_beyond_telescoping`. Le choix final des fenêtres (bornes = fins de FFM) est donc une **convention grammaticale**. Le critère qui compte pour les zéros est la **longueur logarithmique** L = log(x_b/x_a).

Frontières : avec le poids lisse de §V, qui s'annule à l'ordre 2K aux bornes, les atomes situés **sur** une frontière ont un poids nul. La convention du demi-poids de J₀ n'intervient donc pas. Pour les tables par écart, le télescopage Σ D_n = Δ(J₀ − F) est vérifié à 3·10⁻¹⁵.

---

## III–IV. Plan unique du comptage et contributions

Objets exacts :
- J₀ (demi-poids aux sauts) ;
- F = li − log 2 + ∫_x^∞ dt / (t(t²−1) log t) ;
- c_ρ = −2 Re Ei(ρ log x) ;
- d_{ρ,n} = Δc_ρ.

Re Ei est calculé par −Re E₁(−z), contrôlé contre mpmath à 0. La constante de branche ±iπ n'affecte pas la partie réelle. Aucune courbe ne passe par (0,0) : x > 1 partout.

Fichiers : tables par écart `validator_out/gap_table_*.csv` (D_n, d₁, d₂, d₃, R₃, R₁₀, R₁₀₀, R₁₀₀₀, R₅₀₀₀, Σ|d_j|) ; figures `figures/counting_plane_617.png` et `figures/gap_contributions_167.png`.

| Fenêtre | RMS R_n, N = 3 | N = 10 | N = 100 | N = 1000 | N = 5000 | \|d₁\| > \|d₂\| |
|---|---:|---:|---:|---:|---:|---:|
| E340-36 [2,157] | 0,3464 (= E340) | 0,259 | 0,070 | 0,010 | 0,0035 | 0,56 |
| [2,167] fermée | 0,338 | 0,253 | 0,074 | 0,010 | 0,0037 | 0,55 |
| [2,617] fermée | 0,451 | 0,396 | 0,186 | 0,033 | 0,010 | 0,47 |

Observations :
- **Le complément par écart n'est pas absolument contrôlable.** La moyenne de Σ_{j≤N} |d_{j,n}| croît comme log² N (10,1 pour N = 1000, 16,1 pour N = 5000). La convergence de R_n est seulement conditionnelle : la transformée d'une indicatrice d'écart décroît en 1/T, la densité des zéros croît en log T.
- **Hiérarchie (G3)** : aucune domination signée par écart (|d₁| > |d₂| sur 47–56 % des écarts). Sur la contribution entière, les enveloppes sur [10⁵, 10⁶] sont dans les rapports 0,709 et 0,586, contre |ρ₁|/|ρ_j| = 0,673 et 0,565 : c'est le sens compilé (‖x^ρ/ρ‖, ON).
- **Contacts** : trois familles distinctes dans le plan du comptage, pour Z₁ :

| Famille | Définition | Premières valeurs (Z₁) | Remarque |
|---|---|---|---|
| Z | zéros de c_ρ (rencontres avec le fond) | 1,572 ; 1,957 ; 2,440 ; 3,044 ; 3,799 | = E337 |
| D | extrema de c_ρ, exp((π/2 + kπ)/T) | 1,118 ; 1,396 ; 1,743 | |
| C | contacts tangentiels canoniques, exp((arctan(T/β) + kπ)/T) | 1,115 ; 1,392 ; 1,739 | écart D–C = arctan(β/T)/T, compilé `extremum_contact_offset` |

  L'écart logarithmique minimal entre Z et C est 0,10. Les intersections c = 0 ne sont pas les C_k.

---

## V. Identifiabilité (Livrable B)

### V.1 Quatre notions distinctes

1. **Unicité de la représentation exacte complète** : compilée (`recovers_member`), infinie, ne qualifie aucun modèle fini.
2. **Identifiabilité de trois modes sur une fenêtre** : étudiée ici.
3. **Stabilité numérique** : conditionnement du jacobien.
4. **Certification** : intervalles sous une borne démontrée du complément. Atteinte ici seulement en partie (voir G4, G5).

### V.2 La donnée : fonctionnelle lisse du plan du comptage

Pour g_ω(x) = x^{−1/2} w(log x) e^{−iω log x} log x, avec w = sin^{2K}(π(u−a)/L) sur [a, b] = [log x_a, log x_b] :

  P(ω) = ∫ g_ω d(J₀ − F) = Σ_{p^k ∈ (x_a, x_b)} log p · n^{−1/2} w e^{−iω log n} − ∫ w e^{−iωu} [e^{u/2} − e^{−u/2}/(e^{2u}−1)] du
       = − Σ_ρ m_ρ Ŵ(ρ − 1/2 − iω),   Ŵ(z) = ∫_a^b w(u) e^{zu} du.

- Le côté gauche est calculé **depuis les seuls premiers** : poids canoniques 1/k convertis par le facteur log x de g_ω, sans poids libre.
- Le côté droit est la formule explicite de Riemann sous forme distributionnelle (classique, Ingham/Weil ; non compilée dans RHV6Fresh pour un g général).
- Contrôle : avec 5000 zéros, |P − modèle| ≤ 10⁻⁸ sur toutes les fenêtres.
- P est une fonctionnelle de la courbe de comptage J₀ − F : le résultat se ramène au plan du comptage (§V.5).

### V.3 Résultats du producteur

Le producteur n'a reçu aucune hauteur. Il détecte les pics à l'aveugle, puis ajuste trois modes à coefficient canonique −1, conjugué compris, sans amplitude libre.

| Fenêtre | K | T̂₁ | β̂₁ | T̂₂ | β̂₂ | T̂₃ | β̂₃ | cond(J) | cond(J), amplitude libre |
|---|---|---|---|---|---|---|---|---|---|
| [2,41] (12 écarts, 18 atomes) | 2 | 14,13358 | 0,5021 | 21,0034 | 0,522 | 24,983 | 0,559 | 1,56 | 474 |
| [2,167] | 3 | 14,13459 | 0,50002 | 21,0200 | 0,506 | 25,0057 | 0,478 | 1,21 | 176 |
| [2,617] | 4 | 14,134727 | 0,499987 | 21,02134 | 0,5017 | 25,0161 | 0,507 | 1,08 | 174 |
| [2,10067] | 6 | 14,134725 | 0,5000000 | 21,02207 | 0,50012 | 25,01211 | 0,49947 | 1,01 | 216 |
| [2,999959] | 6 | 14,134725 | 0,5000000 | 21,022040 | 0,500000 | 25,010858 | 0,500000 | 1,000 | 162 |

Lecture du tableau :
- Ŵ est analytique en z = d + i(T − ω), donc ∂_β = ∂_z et ∂_T = i ∂_z. Les sensibilités en T et en β ont même module et sont en quadrature : le jacobien à coefficient canonique est presque orthogonal (cond ≈ 1).
- **À coefficient libre, le conditionnement monte à 160–470** : c'est la cause exacte de l'échec d'E338. Le module Lean le compile : `free_coefficient_not_identified` (contre-modèle), et `modeValue_strictMono` / `modeValue_identifies_radial` (à coefficient canonique, la valeur identifie d).

**Historique des critères.** La première version choisissait K sans exiger trois pics résolus. Elle a fusionné T₂ et T₃ sur [2,167] et rendu une hauteur parasite de 3,22 (FAIL). Journaux conservés : `producer_out/inverse_log_v1_K_criterion_without_resolution.txt` et `validator_out/validation_stdout_v1.txt`. Les critères v2 (trois pics séparés) et v3 (T̂ dans la bande, β̂ intérieur) n'utilisent aucune donnée de zéro.

### V.4 Intervalles sous la borne du complément

B, borne démontrée sous (E1)–(E3), est définie en §VI. Demi-largeurs linéarisées, B rapporté au quantum ∫w :

| Fenêtre | B/∫w (modes 1, 2, 3) | demi-largeur β₁ (= T₁) | demi-largeur β₂ | Linéarisation (terme d'ordre 2 / B) |
|---|---|---|---|---|
| [2,41] | 0,052 / 0,68 / 12 | 0,033 | 1,7 | mode 1 : 0,11 cohérent ; mode 2 : **non** |
| [2,167] | 0,003 / 0,17 / 15 | 1,3·10⁻³ | 0,67 | mode 1 : oui ; mode 2 : **non** |
| [2,617] | 2·10⁻⁴ / 0,045 / 19 | 6,3·10⁻⁵ | 0,30 | mode 1 : oui ; mode 2 : **non** |
| [2,10067] | 8·10⁻⁷ / 0,003 / 29 | 1,7·10⁻⁷ | 0,040 | mode 1 : oui ; mode 2 : **non** |
| [2,100019] | 1,5·10⁻⁷ / 5·10⁻⁴ / 13 | 2,4·10⁻⁸ | 2,3·10⁻⁴ | les deux : oui |
| [2,999959] | 4,5·10⁻⁸ / 1,6·10⁻⁴ / 4,2 | 6,3·10⁻⁹ | 2,3·10⁻⁵ | les deux : oui |

La vérité tombe dans chaque boîte pour les modes 1 et 2, sur toutes les fenêtres (validateur, 7/7).

**Mode 3 : non identifiable rigoureusement avec la coupure 28**, car B/∫w ≥ 4. Le 3ᵉ pic (≈ 25) n'est qu'à 3 de la coupure. La borne doit admettre un zéro inconnu juste au-dessus de 28, de partie réelle jusqu'à 1, avec un facteur e^{b/2} = √x_b. Le complément **réel** y est petit (≤ 3·10⁻²), mais rien de démontré ne le dit.

Avec un certificat de comptage **N(30) = 3** (vrai d'après la liste externe d'E174, **non compilé**), la demi-largeur de β₃ tombe à 0,038 sur [2,10067], 5,5·10⁻³ sur [2,10⁵] et 1,4·10⁻³ sur [2,10⁶].

### V.5 Retour au plan du comptage

Les contributions ĉ_j(x) recalculées avec (T̂_j, β̂_j) sur [2,617] se superposent aux contributions certifiées : `figures/counting_plane_617.png`, courbes en pointillé.

### V.6 Contre-modèles paramétriques

Ce sont des configurations hypothétiques, jamais des zéros de ζ. On mesure le déplacement de P(T₁) en unités de B (`validator_out/countermodels_smoothed.json`).

| Fenêtre | double ON | paire OFF d = 0,01 | paire d = 0,1 | « simple OFF » β = 0,45 (non physique) | paire d = 0,1 − double |
|---|---:|---:|---:|---:|---:|
| [2,41] | 19 B | 19 B | 20 B | 2 B | 0,97 B |
| [2,617] | 5·10³ B | 5·10³ B | 5,7·10³ B | 8·10² B | 6,6·10² B |
| [2,10⁶] | 2·10⁷ B | 2·10⁷ B | 3·10⁷ B | 7·10⁶ B | 1,2·10⁷ B |

- **Quantum d'amplitude.** Le mode isolé mesure A_iso/∫w = 1,000 (à 10⁻⁴ près dès [2,167] ; 0,9999 sur [2,41]). Une paire pèse au moins deux quanta (`pair_value_ge_two_quanta`, compilé), un double exactement deux. Dès [2,41], la donnée des premiers à T₁ exclut double et paire de même hauteur à 19 B.
- **Paire contre double ON** : la séparation est d'ordre d² (rapport 25,3 entre d = 0,05 et d = 0,01 ; `pair_minus_double_ge_sq`, compilé). Elle est indécidable sur [2,41] pour d ≤ 0,1. Elle est décidée sur [2,617] dès d ≳ 0,004.
- **Par écart**, le même remplacement simple → paire (d = 0,1) donne un RMS de Δd_n de 0,16. Le complément de troncature R₃ vaut 0,45 : la lecture par écart **ne voit pas** ce que la lecture lisse voit à 5·10³ B.

### Verdict B : **IDENTIFIABLE SOUS CONDITIONS**

- **(T₁, β₁)** : identifiable dès la première fenêtre fermée [2,41], avec un intervalle linéarisé cohérent. Conditions : (E1) bande, (E2) Trudgian, (E3) N(28) = 3 ; sans (E3), B ×1,7 et la conclusion tient.
- **(T₂, β₂)** : identifiable avec intervalle cohérent seulement à partir de [2,10⁵]. En deçà, les estimations sont justes mais l'intervalle n'est pas qualifié.
- **(T₃, β₃)** : **non identifiable rigoureusement** avec les certificats compilés. Il faut un certificat de comptage à une coupure éloignée de T₃ (N(30) = 3), ou modéliser le 4ᵉ mode avec un certificat plus haut.
- Le paramètre β « libre » d'un mode simple est **paramétrique** : un zéro simple de ζ est son propre miroir, donc en ligne (`mirror_fixed_iff_onLine`). La lecture physique est donc **discrète** — simple, double ou paire — et le quantum d'amplitude la tranche dès [2,41] pour T₁.

---

## VI. Complément spectral (Livrable C : contrat)

| Élément | Statut |
|---|---|
| Données | atomes p^k ≤ x_b, poids 1/k (ou Λ), fond F (pôle et zéros triviaux) |
| Hypothèses (externes, déclarées, sans position de zéro) | (E1) 0 < β < 1 ; (E2) Trudgian 2014 : \|N(T) − (T/2π) log(T/2πe) − 7/8\| ≤ 0,112 log T + 0,278 log log T + 2,510 + 0,2/T ; (E3) N(28) = 3 (Lean `arrivals_count_twentyeight`) |
| Borne B(ω) | \|Ŵ(d + iΔ)\| ≤ min_{m ≤ 2K} e^{b/2} ‖w^{(m)}‖₁ / \|Δ\|^m (intégrations par parties ; w s'annule à l'ordre 2K aux bornes), puis sommation par parties contre N_up sur γ > 28 et sur tous les conjugués |
| Démontré | la majoration de Ŵ et la sommation, en mathématiques classiques. **Non compilé dans Lean**. Constantes de Trudgian transcrites de la littérature : une erreur de transcription invaliderait B |
| Estimé seulement | le complément réel (validateur, 5000 zéros + queue), qui vaut 10⁻³ à 10⁻⁷ fois B |
| Contrôle | B ≥ complément réel en tout point testé (7 fenêtres × 3 sondes + bande [5, 27,5] : max complément/B = 1,5·10⁻³) |
| Erreur de reconstruction | identité à 10⁻⁸ (5000 zéros) ; termes d'ordre 2 de la linéarisation rapportés en §V.4 |
| Circularité | aucune position, aucun β. (E3) est un comptage par rectangles de ζ, déclaré. B **ne** suppose **pas** les zéros du complément en ligne : il prend d ≤ 1/2, d'où le facteur √x_b |
| Interdit respecté | aucune absorption du complément par trois modes : les trois modes sont ajustés sur la bande où B est connu, et le reste est borné, jamais ajusté |

**Pourquoi ce contrat ne s'étend pas.** Le facteur e^{b/2} = √x_b vient de la seule information radiale inconditionnelle sur les zéros inconnus (d ≤ 1/2). Il croît avec la fenêtre. La résolution exige L ≳ 2π(K+1)/Δγ. Pour des zéros de hauteur T, l'écart moyen est 2π/log T. La certification hauteur par hauteur demande donc des certificats de comptage locaux de part et d'autre de chaque zéro (méthode de Turing). C'est une certification **finie**, de même nature que N(15), N(22), N(28). Elle ne donne pas de loi : la remplacer par « d = 0 pour le complément » serait supposer RH (`first_rupture_forbidden_iff`).

---

## VII. Non-circularité (G6)

Le contrôle est `noncircularity_check.py`, journal dans `producer_out/noncircularity_log.json`, avec 4 PASS :
- balayage statique de `producer/` (motifs zetazero, Odlyzko, data/, E176, E185, hauteurs écrites en dur) ;
- relance sous garde : `open` refuse tout chemin hors du producteur, et `mpmath.zetazero`, `zeta` et `siegelz` lèvent une erreur ;
- sorties identiques à l'octet (SHA-256) ;
- le producteur n'importe pas mpmath.

Les entrées analytiques non premières sont **déclarées** : le fond F, (E1), (E2), (E3).

Les empreintes sont dans `producer_out/*manifest.json`.

---

## VIII. Lean (G8)

`lean/E341Qualification.lean` est un module séparé, hors du graphe de `lake build RHV6Fresh`. Il est compilé par `lake env lean` : EXIT = 0, 0 `sorry`, axiomes standard pour les 9 théorèmes. Journal : `lean/build_log.txt`.

| Théorème | Contenu | Nature |
|---|---|---|
| `windowClosed_iff_balanced`, `prime_windowClosed_iff_balanced` | fenêtre fermée ⟺ #AB = #BA | réécriture du verrou compilé |
| `modeValue_strictMono`, `modeValue_identifies_radial`, `modeValue_pos` | à coefficient canonique, ∫ w e^{du} identifie d | identifiabilité d'un MODÈLE |
| `free_coefficient_not_identified` | à coefficient libre, une valeur n'identifie pas d | contre-modèle (E338) |
| `pair_ge_two_units`, `pair_value_ge_two_quanta` | une paire pèse au moins deux quanta | quantum d'amplitude |
| `pair_minus_double_ge_sq` | paire − double ≥ (du)², via `radialCurvature_ge_sq` | séparation d'ordre 2 |

Aucun de ces énoncés n'affirme qu'un zéro de ζ est en ligne. Aucun n'est une loi β = 1/2. Aucune caractérisation équivalente à RH n'est utilisée comme prémisse.

---

## IX. Critères de passage

| Critère | Statut | Détail |
|---|---|---|
| G1 fenêtre complète démontrée | **PASS, avec réserve** | fermeture démontrée depuis les définitions ; définition proposée, non canonique ; rôle spectral nul |
| G2 contributions exactes | PASS | tables D_n, d_{j,n}, R_n ; télescopage 3·10⁻¹⁵ ; régressions E337 et E340 |
| G3 hiérarchie dans son sens compilé | PASS | enveloppes entières 0,709 / 0,586 contre 0,673 / 0,565 ; aucune domination par écart revendiquée |
| G4 identifiabilité | **CONDITIONNEL** | modes 1 et 2 oui (2 dès [2,10⁵]) ; mode 3 non sans N(30) = 3 |
| G5 complément contrôlé | **CONDITIONNEL** | borne démontrée hors Lean, sous (E1)–(E3) ; inefficace près de la coupure ; non compilée |
| G6 producteur / validateur séparés | PASS | 4/4 |
| G7 géométrie dans le plan du comptage | PASS | familles Z, D, C distinctes et définies |
| G8 Lean | PASS | 9 théorèmes, EXIT = 0 ; contrat du complément non formalisé |

Journal complet : `JOURNAL_PASS_FAIL.md`.

---

## X. Bilan pour la revue

### A. Démontré

- **Exact** :
  - identité P(ω) = −Σ_ρ Ŵ(ρ − 1/2 − iω) dans le plan du comptage (formule explicite classique) ;
  - Ŵ analytique, donc sensibilités en T et en β égales en module ;
  - majoration du complément sous (E1)–(E3).
- **Compilé** :
  - les 9 théorèmes E341 ;
  - les certificats N(15), N(22), N(28) ;
  - `mirror_fixed_iff_onLine` ;
  - les hiérarchies ON ;
  - les identités de matrice.
- **Numérique** :
  - (T, β) des trois premiers zéros retrouvés depuis les premiers seuls, de [2,41] (T₁ à 10⁻³) à [2,10⁶] (10⁻¹⁴) ;
  - B ≥ complément réel partout ;
  - quantum d'amplitude 1,000.

### B. Conditionnel

| Condition | Rôle | Impact sur l'inversion |
|---|---|---|
| (E2) Trudgian, externe | densité des zéros inconnus | sans elle, aucune borne explicite |
| (E3) N(28) = 3 | ordre du modèle et terme de bord | sans elle, l'ordre du modèle n'est pas fixé par les premiers seuls |
| Certificat N(30) = 3 (absent) | mode 3 | sans lui, le mode 3 n'est pas qualifié |
| Linéarisation | boîtes | à remplacer par une arithmétique d'intervalles (Arb) pour certifier |
| Formule explicite pour g lisse | toute la §V | non compilée dans RHV6Fresh |

### C. Plan d'inversion proposé

1. **Fenêtres** : préfixes init + FFM₁..ₘ, avec m choisi par la longueur L (cible L ≥ 8) : [2,617], [2,10067], [2,100019], [2,999959].
2. **Producteur** : P(ω) depuis les seuls atomes ; pics aveugles ; trois modes à coefficient canonique ; le K est choisi parmi ceux qui résolvent trois pics dans ]5, 28[.
3. **Certification** : intervalles en arithmétique d'intervalles sur la région non linéaire complète {θ : |P − M(θ)| ≤ B}, avec B recalculé en Arb.
4. **Décision physique** : quantum d'amplitude (simple, double ou paire) pour chaque mode qualifié.
5. **Retour au plan du comptage** : ĉ_j(x), familles de contacts Z, D, C à partir de (T̂, β̂), comparées au validateur.

Préalables :
- générer N(30) = 3 par rectangles de ζ (générateur e196), pour qualifier le mode 3 ;
- ou étendre le modèle au mode 4 avec un certificat plus haut.

Garanties : celles du contrat C, sur des hauteurs finies.

Risques :
- erreur de transcription des constantes de Trudgian ;
- non-linéarité pour le mode 2 sur les petites fenêtres.

Critères d'échec :
- B < complément réel en un point ;
- vérité hors boîte ;
- quantum ≠ 1 hors tolérance ;
- résolution insuffisante.

Portée : l'inversion certifie au mieux des zéros **individuellement**, sur une hauteur finie. Elle **n'identifie pas** de propriété arithmétique indépendante qui sélectionne β = 1/2. La seule information radiale inconditionnelle sur les zéros inconnus (d ≤ 1/2) produit le facteur √x qui empêche l'extension.

### D. Décision à valider

**PLAN D'INVERSION E342 — EN ATTENTE DE VALIDATION.**
