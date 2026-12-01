# E342 — Rétro-ingénierie premiers → trois zéros (A) et buts arithmétiques réduits (B)

Date : 2026-10-18. Branche : `experiments/e337-counting-plane-20261018`. Toutes les valeurs numériques sont générées dans
`TABLES.md` et `JOURNAL_PASS_FAIL.md` (scripts `make_tables.py`), jamais recopiées à la main.

## A. Rétro-ingénierie (exécutée)

### A1. Chaîne de reconstruction (producteur, premiers seuls)

1. **Atomes** : puissances premières `p^k <= x_b`, poids `Λ = log p` (`spectral_core.prime_power_atoms`).
2. **Fenêtre grammaticale** : préfixe `[2, x_b]`, borne prise sur le pavage canonique des fenêtres fermées
   (`grammar_windows.py` ; 41, 167, 617, 10067, 100019, 999959). La fermeture ne joue aucun rôle spectral ; elle fixe
   seulement les bornes.
3. **Fonctionnelle lisse du plan du comptage** :
   `P(ω) = Σ_{p^k ∈ (2, x_b)} log p · n^{−1/2} w(log n) e^{−iω log n} − ∫ w(u) e^{−iωu}[e^{u/2} − e^{−u/2}/(e^{2u} − 1)] du`,
   avec `w = sin^{2K}` sur `[log 2, log x_b]`.
   Par la formule explicite, `P(ω) = −Σ_ρ m_ρ Ŵ(ρ − 1/2 − iω)`.
   Chaque zéro y entre avec le coefficient CANONIQUE `m = 1`, sans amplitude libre.
4. **Fréquences** : les pics aveugles de `|P|` dans `]5, coupure[`.
5. **Modèle à trois modes** : `M_θ(ω) = −Σ_j [Ŵ(d_j + i(T_j − ω)) + Ŵ(d_j − i(T_j + ω))]`, avec `d = β − 1/2`.
   Le paramètre `β` est libre dans `[0, 1]` ; la valeur 1/2 n'est jamais imposée.
6. **Borne du complément** `B(ω)` : elle majore la contribution de tous les zéros au-dessus de la coupure. Elle repose sur
   trois entrées déclarées :
   - la bande `0 < β < 1` ;
   - la majoration de N(T) de Trudgian ;
   - un comptage Lean, `N(28) = 3` ou `N(30) = 3`.
7. **Règle retenue : moindres carrés PONDÉRÉS par `1/B(ω)`**. Ce poids est fixé par la seule borne, sans aucune donnée de
   zéro. Il exprime ceci : on fait confiance aux sondes ω à proportion de la petitesse du complément qui les contamine.
8. **Ensemble admissible** `{θ : |P − M_θ| <= B en toute sonde}`. On en donne :
   - une boîte conjointe linéarisée (programme linéaire), avec contrôle du terme non linéaire aux sommets ;
   - des tranches 2D conditionnelles, sur grille.

Le validateur, exécuté après gel des sorties, lit les zéros certifiés (Arb, E176) et la table publiée. La non-circularité
est vérifiée par une analyse statique et par une réexécution sous garde, avec des sorties identiques octet pour octet
(`noncircularity_check.py`).

### A2. Résultats (détail : `TABLES.md` §1–3)

Ajustement pondéré, coupure 30 (`N(30) = 3`, Lean) :

| fenêtre | écarts | ρ1 : err T / err β | ρ2 : err T / err β | ρ3 : err T / err β | boîte conjointe valide |
|---|---|---|---|---|---|
| [2,41] | 12 | −4e−7 / +9e−7 | −5e−5 / +6e−5 | −5e−4 / +9e−4 | non (non-linéarité 3,4·B) |
| [2,167] | 38 | −5e−10 / +9e−11 | −1e−7 / +4e−7 | −4e−6 / −2e−5 | oui (0,51·B) |
| [2,617] | 112 | +4e−13 / −7e−13 | −3e−9 / +4e−9 | +5e−7 / +1e−6 | oui (0,08·B) |
| [2,10067] | 1 234 | 2e−15 | 2e−13 / 4e−13 | +9e−10 / −4e−10 | oui ; β3 ∈ [0,49817, 0,50183] |
| [2,100019] | 9 593 | 5e−15 | 7e−15 | +4e−12 / −5e−13 | oui ; β3 ∈ [0,49938, 0,50062] |
| [2,999959] | 78 494 | 9e−15 | 7e−15 | +1e−11 / +4e−12 | oui ; β3 ∈ [0,49971, 0,50029], β1 ∈ 1/2 ± 1,3e−9 |

À la coupure 30, toutes les boîtes conjointes valides contiennent la vérité, et leurs intervalles en T sont disjoints.

**Taille minimale utile.**
- Le préfixe `[2,41]` (12 écarts, 18 atomes) suffit à retrouver ρ1 à 1e−6, ρ2 à 1e−4 et ρ3 à 1e−3.
- À partir de `[2,167]`, la boîte conjointe est valide pour les trois zéros.
- La stabilité est monotone en `x_b`, sauf pour ρ3 à 1e6 en coupure 28 (§A5).

**Mécanisme, règle mode par mode** (`single_mode_rule.py`) :
- la FRÉQUENCE est la position du pic de `|P|` ;
- la POSITION RADIALE se lit sur la hauteur du pic à coefficient canonique : `|Ŵ(d)| = ∫ w e^{du}` est strictement
  croissant en `d` (théorème `modeValue_strictMono`, E341), donc la hauteur détermine `d` ;
- la PHASE au pic doit valoir la phase canonique `arg(−Ŵ(d̂))`, et elle sert de contrôle.

Sur `[2,999959]`, après retrait des deux autres modes, cette règle donne les trois couples à 1e−11 près :
`A/quantum = 1,000000` et écart de phase ≤ 6e−9 rad.

Sur les fenêtres courtes, elle échoue (écarts de phase de 1 à 3 rad à `[2,41]`). La cause est l'interférence des modes
voisins, car les lobes de la fenêtre se recouvrent. Elle est corrigée par l'ajustement conjoint pondéré, qui traite les
trois modes ensemble.

### A3. Contacts dans le plan du comptage (`TABLES.md` §4)

Trois familles sont calculées séparément pour chaque zéro, sur `]1, 10⁶]` :
- **Z** : zéros de `c_ρ = −2 Re Ei(ρ log x)`, c'est-à-dire les rencontres avec le fond ;
- **D** : extrema, `x = exp((π/2 + kπ)/T)`, qui sont une fonction de `T` SEUL ;
- **C** : contacts de la Tour, `C_k = exp((arctan(T/β) + kπ)/T)`.

Vérifié : `log D_k − log C_k = arctan(β/T)/T` exactement, donc D ≠ C. Les points Z sont distincts des deux autres familles.

Contacts reconstruits depuis `[2,999959]` contre contacts certifiés :
- même nombre de points (62/62, 92/92, 110/110) ;
- `max |Δ log x|` de 9e−15 pour ρ1, 1e−14 pour ρ2 et 6e−12 pour ρ3 (ajustement pondéré, coupure 30).

Depuis `[2,41]` (12 écarts), l'écart vaut 4e−7, 3e−5 et 3e−4.

Inversion tangentielle `T = π / log(C_{k+1}/C_k)`, `β = T / tan(T log C_k)` :
- la branche est `T log C_k − kπ ∈ ]0, π/2[`, imposée par `β > 0` ;
- la formule restitue exactement l'entrée. C'est une identité, et non une information supplémentaire.

### A4. Contributions par écart (`TABLES.md` §5, `validator_out/A4_gap_table_*.csv`)

On calcule, pour chaque écart premier, `d_{j,n} = c_{ρ_j}(p_{n+1}) − c_{ρ_j}(p_n)`, le champ `D_n = ΔJ0 − ΔF` et le
complément `R_n`.

- **Télescopage** : exact à 1e−15.
- **Couples reconstruits contre couples certifiés** : écart maximal sur `d_jn` ≤ 2e−11 (couples de `[2,999959]`).
- **Complément** : le RMS de `R3` vaut 0,17 à `[2,41]` et 0,45 à `[2,617]`, contre 0,0008 et 0,010 pour `R5000`. Chaque
  écart est porté collectivement : trois zéros ne le referment pas.
- **Hiérarchie, dans le seul sens compilé** : tout `|d_jn|` reste sous l'enveloppe de comptage `2 p^{−1/2} g / log p`
  (`gapCountingEnvelope`).
- **Pas de domination signée** : `|d_1n| >= |d_2n|` ne vaut que sur 47 à 67 % des écarts. Aucune domination signée par
  écart n'est prétendue.

### A5. Diagnostics et corrections, sans aucun FAIL non expliqué

1. **Ajustement non pondéré (E341).**
   - Constat : erreurs de 1e−3 à 1e−2 aux petites fenêtres. À `[2,10067]` en coupure 28, l'ajustement n'est pas
     admissible, et ses tranches conditionnelles sont vides (les 2 FAIL du journal).
   - Cause identifiée : poids uniforme sur des sondes où `B` varie de plusieurs ordres de grandeur. La contamination des
     zéros au-dessus de la coupure tire alors θ̂.
   - Test : admissibilité `max |P − M|/B`, qui vaut 1,43 en non pondéré contre 4e−4 en pondéré.
   - Correction : pondération par `1/B`. Résultat : erreurs divisées par 10² à 10⁵.
2. **Coupure 28 contre 30, mode 3.**
   - Constat : `B/quantum` vaut 4,19 à `[2,999959]` avec la coupure 28.
   - Cause : la coupure 28 est trop proche de `T3`, et le zéro à 30,42 n'est pas exclu.
   - Correction : certificat Lean `N(30) = 3`.
   - Résultat : `B/quantum = 0,0104` ; la boîte conjointe pour ρ3 se resserre de ±0,02 à ±3e−4.
3. **ρ3 à `[2,999959]` en coupure 28** : l'erreur sur T3 remonte à 4e−8.
   - Hypothèse de fuite des zéros au-dessus de la coupure : RÉFUTÉE (retirer 1000 zéros publiés ne change rien).
   - Cause confirmée : arrêt prématuré de l'optimiseur, le coût pondéré valant ~1e−12. Gauss–Newton explicite ramène
     l'erreur à 2e−9, puis bute sur un plancher numérique.
4. **Extrémisation locale SLSQP.** Les boîtes obtenues sont asymétriques, signe d'un échec de l'optimiseur. Elles sont
   remplacées par les tranches 2D et la boîte conjointe linéarisée ; les sorties SLSQP sont conservées comme DIAG.
5. **Fantômes.**
   - Dans la bande, tous les pics de `|P|` sont expliqués par les trois modes (résidu ≤ 0,02·B).
   - Le 4e pic, au-dessus de 28, est la fuite des zéros 4 et 5. Ce n'est pas un fantôme.
   - Un 4e mode, ON isolé ou paire miroir, est exclu par les seuls premiers sur 73 à 86 % de `]5, 28[`. La zone non exclue
     est `[~24,6, 28]`, où `B` grandit à l'approche de la coupure.
   - Aucun processus fantôme ne reste.

**Statut de certification.**
- Les boîtes sont numériques : linéarisées, vérifiées par grille, en double précision, sans Arb.
- La borne `B` repose sur Trudgian, externe et non compilé.
- Une concordance à 1e−14 n'est pas une preuve de `β = 1/2`. Pour ces trois zéros, `β = 1/2` est déjà démontré dans Lean
  par le comptage, et sert ici de référence.

## B. Buts Lean (module `lean/E342PrimeBand.lean`, journal `lean/build_log.txt`)

Le module compile sous `lake env lean` avec EXIT=0, sans sorry ni admit, et avec les seuls axiomes standard. Le
certificat `Terminal/ZetaBox30/*` est compilé par `lake build RHV6Fresh.Terminal.ZetaBox30.Final` (EXIT=0). Ni l'un ni
l'autre n'est importé par la chaîne. La toolchain du dépôt est Lean v4.33.0-rc2, et non 4.31.0.

| objectif | statut | énoncé exact / obligation |
|---|---|---|
| `zeroCountThirty_eq_three` | **PASS** | `upperCountWithMultiplicity 30 = 3` ; corollaires : aucun zéro dans `]28, 30]`, tout zéro de hauteur `<= 30` ON, `low_arrival_above_thirty` |
| `primeWindow_mode_enclosure` | **CONDITIONNEL** (lemme compilé) | vraie configuration admissible (`‖P − F θ*‖ <= B`) ∧ ajustement à `ε` ∧ séparation (`dist > r ⟹ ∃ sonde, B + ε < ‖F θ − F θ̂‖`) ⟹ `dist θ* θ̂ <= r`. Restent hors Lean : la formule explicite pour la fonction test (décomposition `P = F θ* + complément`), la borne `B` (Trudgian), et la séparation (vérifiée numériquement en A) |
| `primeWindow_noOff_under_margin` | **CONDITIONNEL** (lemme compilé) | intervalles de HAUTEUR couvrants avec au plus un point chacun ⟹ aucun OFF dans la bande. Aucune boîte en `β` : l'OFF et son miroir ont la même hauteur. Entrée fournie en A (boîtes T disjointes), numérique |
| `primeBand_transport` | **CONDITIONNEL** (contrat compilé) | bande `[0, H]` ON ∧ (deux zéros de même hauteur dans `]H, H']` égaux) ⟹ bande `[0, H']` ON ; instance `[0, 30]` fermée ; `riemannHypothesis_of_transport_chain` : une suite non bornée de contrats ⟹ RH (forme universelle : force de RH) |
| `arrival_low_contradiction` (`:484`) | **OUVERT** | inchangé, `⊢ False` |

**Audit des voies de fermeture en contexte de `:484`.**
- `hMeetingCloses`, `hFrequencyCloses`, `hAmplitudeCloses`, `hMirrorCloses` sont LOCALES. Ce sont des caractérisations de
  `β_l = 1/2` ou `β_l >= 1/2`, donc des réécritures du but.
- `hAbsurdCloses` (croissance `x^θ`, `θ < 1 − β_l`) et `hWeightedCloses` (loi pondérée `α < 1 − β_l`) donnent des
  demi-plans sans zéro. Elles sont plus FAIBLES que RH, mais vont au-delà de tout résultat connu. De plus, elles sont
  fausses dans le contexte, car elles contiennent le miroir de `l`.
- `hResidualCloses` (borne `√p log² p`) a la force de RH.
- Aucune n'est indépendante et dérivable.

**Contre-modèles.** Les hypothèses `hCover`/`hOne` et `newSlice` sont fausses dans le monde témoin
`Λ(s − δ)Λ(s + δ)`, puisque des paires hors ligne y partagent la même hauteur. Le contrat sépare donc bien ζ du monde
témoin, mais seulement par une donnée locale à certifier.

## Bilan

1. **Retrouvé.** Les trois couples `(T, β)` et leurs contacts Z/D/C sont retrouvés depuis les seuls premiers :
   - dès 12 écarts à 1e−3 près ;
   - à 1e−9 près dès `[2,10067]` ;
   - avec une concordance directe/inverse des contributions par écart ≤ 2e−11.
2. **Règle la plus précise.** Fonctionnelle lisse du plan du comptage, coefficients canoniques, moindres carrés pondérés par
   l'inverse de la borne du complément, puis ensemble admissible pour l'incertitude. Version mode par mode : pic → T,
   hauteur au coefficient canonique → β, phase → contrôle.
3. **Ce que la règle explique.** Un zéro est une composante lisse de la densité des événements premiers. Sa fréquence et sa
   position radiale se lisent ensemble, car `∂_β` et `∂_T` de `Ŵ` ne diffèrent que d'un facteur `i` ; d'où un jacobien
   proche de l'orthogonal. Aucune amplitude libre n'intervient.
4. **Ce qu'elle ne démontre pas.**
   - Elle ne démontre ni `β = 1/2` hors de la bande certifiée, ni aucune loi universelle.
   - La borne `B` contient `e^{b/2} = √x_b`, parce que les zéros inconnus sont seulement dans `0 < β < 1`.
   - Chaque bande exige donc un comptage à sa coupure et une fenêtre qui grandit avec la hauteur.
5. **Extension aux zéros suivants.**
   - Monter la coupure par de nouveaux certificats Lean, `N(H) = n`, avec le même générateur e196.
   - Retrouver les modes `4..n` par la même règle pondérée.
   - Fournir les intervalles de hauteur disjoints à `primeBand_transport`.
   - Chaque bande est finie et doit être certifiée séparément.
6. **Plus petit but nouveau.** Une majoration du complément fenêtré au-dessus de `H` qui ne perde pas le facteur `√x_b`.
   Forme : `|Σ_{γ > H} Ŵ(ρ − 1/2 − iω)| <= B'_H(ω)`, avec `B'/quantum < 1/2` à la résolution nécessaire près de `H`.
   - Elle serait obtenue par une estimation de densité explicite des zéros de grande partie réelle (de type
     Kadiri–Lumley–Ng), à la place de la seule bande `β < 1`.
   - Cette majoration n'est pas équivalente à RH bande par bande. Elle rendrait automatique la production de `newSlice`
     depuis les premiers.
   - Usage dans `:484` :
     - `low_arrival_above_thirty`, puis les certificats de bande, remplacent `hAbove28` par `hAbove H` ;
     - une arrivée basse dans une bande certifiée est contredite par `primeBand_transport`.
   - La fermeture universelle demanderait ce contrat à toute hauteur, ce qui a la force de RH. Aucune avancée vers RH n'est
     annoncée.
