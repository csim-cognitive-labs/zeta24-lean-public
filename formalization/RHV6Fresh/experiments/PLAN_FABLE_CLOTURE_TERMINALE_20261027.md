# Plan Fable — direction scientifique de la clôture terminale (27 octobre 2026)

Réponse au prompt maître « Consolidation intégrale des découvertes, des quatre études de causalité, de TimesFM et de
*Securing the Sub-Linear Bound* ». Dépôt `zeta24-lean`, base `main` = `8a57190d` (avance rapide depuis `f1379595` ;
les huit commits intermédiaires publient uniquement `experiments/E-XXX-TimeFMPatternMatching/`). Aucune modification Lean
n'a été faite. Le prompt reçu est tronqué à la section 11 (« E371 … N₁₁ − N₅₅ ») ; les sections 0 à 10 sont traitées.

## 0. Verdict en une page

1. **État reproduit.** `lake build RHV6Fresh` : une seule erreur, `Terminal/DemonstrationChain.lean:797:39` (ex-`:857`, voir §1.1), théorème
   `authentic_engaged_cascade_forbids_insertion`, but `False` ; aucun `sorry`/`admit` dans les sources ; `sorryAx` n'apparaît
   que par ce but ouvert (§1). RH non démontrée.
2. **Les objets du terminal sont fixés et vérifiés dans le code** (§2) : à la première rupture `z = canonicalMember n`,
   l'ancrage est `S = Occ(z) = p_n` (n-ième premier), l'événement est `P = p_min(z) = p_{n+1}`, la cellule est celle du pivot
   de `S` dans la Tour de `z`, `P_counted ≥ p_min ⟺ p_{n+1} ≤ C⁺ ⟺ log(P/S) ≤ d` avec `d = (⌈x⌉ − x)·π/T`
   (`pivot_reading_iff_residual`). Le pas sortant gelé est le passage `z → canonicalMember (n+1)` à la même hauteur `T_n`.
3. **Résultat structurel 1 — la cellule ne lit pas β** (§3). `C⁺`, `d` et donc les deux inégalités `P ≤ C⁺` et `C⁺ < P` ne
   dépendent de la position radiale que par `φ = arctan(T/β)`, dont la variation totale est `< 1/(πT)` en coordonnée de
   cellule. Mesuré sur les 5 000 premiers zéros d'Odlyzko : le verdict de lecture change pour 1 rang sur 5 000 entre
   `β = 1/2` et `β = 0,1`. **Conséquence : aucune des deux inégalités ne peut être déduite des hypothèses de première rupture**
   (qui n'entrent que par β), car la même déduction vaudrait pour le zéro ON de mêmes `(T, p_n, p_{n+1})`.
4. **La marge Δ(z) ≥ 0 est fausse en général** (§3.3) : vraie pour 466/5 000 rangs, 57 % des 100 premiers, 17 % de 101 à
   1 000, 6 % de 1 001 à 5 000, proportion décroissante (`Δ ≥ 0 ⟺ g_n ≳ (log n)²/2`, écart de type Cramér). La lecture
   `P ≤ C⁺` est vraie pour 2 770/5 000 et croissante. Le certificat de la route 4 n'est donc **ni démontrable ni vrai** comme
   énoncé portant sur un rang arbitraire ; il reste une implication géométrique conditionnelle compilée (`ConstraintCorrelation`).
5. **Résultat structurel 2 — la seule contrainte séparante disponible est l'exposant du reste** (§4). La chaîne compilée
   `mirror_pair_exponent_le` + `smoothedRemainder_growth_bounds_zero` consomme une borne `‖smoothedRemainder x‖ ≤ C x^θ`
   et donne `1 − β_n ≤ θ`. Le terminal se ferme donc dès que `∃ θ < 1 − β_n` (réduction démontrée, §4.1). Mais `θ < 1 − β_n`
   pour une rupture quelconque exige, dans le pire cas (`β_n → 1/2`), `θ → 1/2`, c'est-à-dire RH (von Koch, compilé :
   `riemannHypothesis_iff_remainder_sqrt_growth`) ; et pour les seules ruptures `β_n < η` elle exige une bande sans zéro de
   largeur fixe `η`, problème ouvert depuis 1896 (les régions connues, dont `ZetaZeroFree` compilée, ont une largeur
   `→ 0`). **Il n'existe pas de « borne plus faible, locale ou conditionnée » qui suffise** : une borne sur une fenêtre finie
   ne contraint aucun exposant de Mellin ; une borne « conditionnée aux paramètres de la rupture » est, par le pont compilé,
   exactement la non-existence du miroir.
6. **Routes Luna** (§5). Le document *Securing the Sub-Linear Bound* n'est ni dans `zeta24-lean`, ni dans
   `neuro-symbolic-consensus`, ni sur cette machine ; il est évalué d'après l'énoncé du prompt. Luna 2 (demi-échelle) :
   `E(x) − 4E(x/2)` multiplie chaque pôle spectral par `1 − 2^{1−ρ}`, de module dans `[2^{1−β} − 1, 2^{1−β} + 1] ⊂ [0,41 ; 2,52]`,
   jamais nul : **même exposant, aucune contraction possible** (preuve §5.2, vérifiée numériquement). Luna 1 (Abel) : identité
   exacte, transporte une décroissance mais n'en crée pas. Luna 4 (exposant itératif 1 → 3/4) : une telle récurrence
   démontrerait une bande sans zéro `Re s > 3/4` ; à vérifier sur le document, test imposé : chaque étape doit être fausse dans
   le monde témoin `ζ(s−δ)ζ(s+δ)`. Gram/S(t) et forme de Weil : conditionnelles, pas de certificat pour la première rupture.
7. **Grammaire, rigidité spectrale, transport** (§6) : la grammaire modulo 6 se réduit au canal `χ₃` plus une somme d'Abel et ne
   porte ni β ni T ; la rigidité spectrale est déjà consommée (anti-compensation) et ne peut rien de plus sans la borne ;
   « conservation ON au seul premier passage » EST le théorème terminal (réduction déjà faite par `exists_first_regime_break`).
8. **TimesFM** (§8). Sur `main` : 3 zéros, 853 échantillons, `x_max = 10⁴`, aucune donnée massive. Le fichier des
   2 001 052 zéros est absent de la machine (SHA-256 publié) ; 5 000 zéros d'Odlyzko disponibles ; 2 000 000 premiers
   générables (`p₂ ₀₀₀ ₀₀₀ = 32 452 843`). Environnement : `timesfm` installé dans `/opt/internal-app/.venv`, poids
   `google/timesfm-3.0-pytorch` (1,3 Go) en cache, CPU seul (8 cœurs, 31 Go). Les vues A, B, C sont **déjà tranchées
   exactement** (points 3–7) : aucune prévision ne peut les rouvrir. Je recommande de **ne pas lancer** la campagne
   2 M × 2 M comme recherche du certificat ; une campagne bornée de découverte reste possible (§8.4) sous un critère
   d'élimination strict : tout candidat doit être sensible à β, faux dans le monde témoin et énoncé sur le même `(z, S, P)`.
9. **Ce qui est soumis à validation** (§9) : (a) une livraison Lean additive hors chaîne terminale qui formalise les deux
   résultats structurels et réécrit la dernière obligation sous sa forme minimale démontrée ; (b) la décision de direction :
   la clôture du terminal n'est pas une affaire de composition des faits existants, c'est un théorème nouveau d'analyse
   (au minimum une bande sans zéro de largeur fixe) ; (c) le périmètre TimesFM.

## 1. État reproduit (HEAD `8a57190d`)

Commandes exécutées depuis `formalization/RHV6Fresh` : `lake build RHV6Fresh` (journal complet dans
`experiments/PLAN_FABLE_20261027_build.log`) puis `scripts/status.sh`.

Résultat (après la restructuration du build décrite en §1.1) :

```text
HEAD=8a57190d (= origin/main)
BUILD_DU=2026-10-27 09:57 (sources Lean modifiées depuis : rebuild requis)
BUILD=FAIL (lake build RHV6Fresh, EXIT=1, 1 erreur(s) : buts non fermés de la chaîne unique)
SORRY=0  ADMIT=0
AXIOMS=Classical.choice, Quot.sound, propext, sorryAx

ERREURS DU COMPILATEUR (lake build RHV6Fresh)
  [1] RHV6Fresh/Terminal/DemonstrationChain.lean:797:39: unsolved goals
      signature du théorème :
        theorem authentic_engaged_cascade_forbids_insertion (p : TZeroPassage) :
            ¬ HorizontalMirrorRealization p := by
      contexte complet et but :
        p : TZeroPassage
        hHMR : HorizontalMirrorRealization p
        hNot : ¬RiemannHypothesis
        n : ℕ
        hLow : rZeroRadialPosition ↑(canonicalMember n) < 1 / 2
        hHist : ∀ k < n, rZeroRadialPosition ↑(canonicalMember k) = 1 / 2
        _hn1 : 1 ≤ n
        _hE0 : 0 < rZeroHeight (canonicalPassage (n - 1)).zEarlierMember
        _hOn0 : rZeroRadialPosition (canonicalPassage (n - 1)).zEarlierMember = 1 / 2
        hLater : (canonicalPassage (n - 1)).zLaterMember = ↑(canonicalMember n)
        hV0 : VerticalPassage (canonicalPassage (n - 1))
        _hHistW : ∀ (w : TrueZero), PZeroMemberPrecedes ↑w ↑(canonicalMember n) → rZeroRadialPosition ↑w = 1 / 2
        right✝ :
          (∀ T < rZeroHeight ↑(canonicalMember n), lowCount T = 0 ∧ upperCountWithMultiplicity T = onCount T) ∧
            1 ≤ lowCount (rZeroHeight ↑(canonicalMember n)) ∧
              PZeroMemberPrecedes ↑(canonicalMember n) ↑(mirrorMember (canonicalMember n))
        hJ : (canonicalPassage (n - 1)).zLaterMember = (canonicalPassage n).zEarlierMember
        hβ : rZeroRadialPosition (canonicalPassage (n - 1)).zLaterMember < 1 / 2
        hEq : 0 < rZeroHeight (canonicalPassage n).zEarlierMember
        hLq : 0 < rZeroHeight (canonicalPassage n).zLaterMember
        hFreeze :
          HorizontalPassage (canonicalPassage n) ∧
            ∀ (k : ℤ),
              interlacingOffset ⟨(canonicalPassage n).zEarlierMember, hEq⟩ ⟨(canonicalPassage n).zLaterMember, hLq⟩ (k + 1) =
                interlacingOffset ⟨(canonicalPassage n).zEarlierMember, hEq⟩ ⟨(canonicalPassage n).zLaterMember, hLq⟩ k
        hStepReading :
          interlacingOffset ⟨(canonicalPassage n).zEarlierMember, hEq⟩ ⟨(canonicalPassage n).zLaterMember, hLq⟩ (0 + 1) -
              interlacingOffset ⟨(canonicalPassage n).zEarlierMember, hEq⟩ ⟨(canonicalPassage n).zLaterMember, hLq⟩ 0 =
        … (contexte complet : `scripts/status.sh`)
  signature : c779ba960ff0
```

But minimal : `authentic_engaged_cascade_forbids_insertion`, but `False`, 27 faits en contexte, 0 consommé
(`scripts/goal_dependencies.py`). `SORRY=0 ADMIT=0` ; `sorryAx` ne provient que de ce but. RH non démontrée.

### 1.1 Build par défaut allégé (exécuté le 27 octobre, à la demande de l'auteur)

Les certificats de rectangles `ZetaBox22` et `ZetaBox28` (100 fichiers, 125 000 lignes) coûtaient 600 à 820 s et jusqu'à
6,5 Go de mémoire par fichier (3,8 h de CPU mesurées sur 25 fichiers ; un seul build froid saturait les 31 Go de la machine).
Ils ne servaient qu'aux contrôles `N(22) = 2`, `N(28) = 3` et `28 < T`, consommés par aucun théorème de la chaîne. Ils sont
sortis du build par défaut (cible optionnelle `RHV6FreshCertificates`, module `Terminal/FirstThreeZerosCertified.lean`,
théorèmes déplacés sans modification) ; `ZetaBox30` (jamais importé) est supprimé ; la base `ZetaBox` (N(15) = 1, l'ancre)
reste. `low_member_above_28` devient `low_member_above_15` (première bande seule) ; dans le but ouvert `hT3` est inchangé et
`hProfile` affiche `15 < T`. Le but passe de `:857` à `:797` sans autre changement. Mesure : `scripts/status.sh --build`
incrémental en 21,5 s.


Points d'écart avec la documentation :
- `horizontalExclusion_iff_riemannHypothesis` n'existe pas comme théorème (cité seulement en commentaires de
  `HorizontalExclusion.lean`, `DemonstrationChain.lean:851` et des audits). La caractérisation « ⟺ RH » compilée est
  `mirror_domination_premise_iff_riemannHypothesis`.
- Les modules `StrictRaccordHierarchy.lean`, `InversionClosure.lean`, `ReflectedTransition.lean` listés dans le prompt
  n'existent plus dans les sources (seuls des `.olean` périmés subsistent) ; `InversionClosure` a été détruit le 2026-09-26
  (`lakefile.toml`).
- Les maîtres `RHV6final_STRATEGIE_*.md` (mis à jour 2026-10-15/20) décrivent le but ouvert comme
  `off_signal_amplitude_incompatible` ; le code compilé a pour but ouvert `authentic_engaged_cascade_forbids_insertion`.
  Le code fait foi.

## 2. Les objets exacts de la contradiction terminale

| Objet du prompt | Déclaration Lean (vérifiée) | Valeur à la première rupture `z = canonicalMember n` |
|---|---|---|
| index zéro-source | `nZeroSourceIndex z` = nombre de membres supérieurs qui précèdent `z` (`MemberZeroSourceOccurrence.lean:116`) | `n − 1` (le n-ième zéro de l'énumération lexicographique hauteur puis β) |
| `Occ(z)` | `occurrence z = nMemberMZOccurrence z = fnPrimeAtRank (nZeroSourceIndex z)` = `Nat.nth Nat.Prime (n−1)` | `p_n`, le n-ième premier |
| `p_min(z)` | `expectedMinimumPrime z = fnPrimeSuccessor (nZeroSourceIndex z)` | `p_{n+1}` |
| `P_counted` | dernier premier `≤ C⁺` de la cellule du pivot (`pivot_le_counted`, `PivotCell.lean`) | `≥ p_{n+1}` ⟺ `p_{n+1} ≤ C⁺` |
| phase, contacts | `φ = arctan(T/β)` (`rTowerPhase`), `C_k = exp((φ + kπ)/T)` | pas logarithmique `π/T_n`, indépendant de β |
| cellule du pivot | `pivotCoordinate z q = ⌈(T log q − φ)/π⌉ − 1`, `pivotPair`, `C⁺ = lastRayContact` | `C⁻ < p_n ≤ C⁺` |
| résidu | `pivotResidual z s = (⌈x⌉ − x)·π/T`, `log(C⁺/S) = d` (`pivot_log_contact_ratio`) | `0 ≤ d < π/T_n` |
| lecture | `P ≤ C⁺ ↔ log(P/S) ≤ d` (`pivot_reading_iff_residual`) | `M ≤ P_counted` |
| certificat | `d < log(P/S) → ¬ P ≤ C⁺` (`pivot_reading_excluded_of_residual_gap`) ; cas particulier `S e^{π/T} ≤ P` (`pivot_upper_below_expected_of_exp_margin`) | `P_counted < M` |
| miroir | `mirrorMember z` (`β* = 1 − β`, `T* = T`), `expectedMinimum_le_mirror_occurrence : p_min(z) ≤ Occ(z*)` | le miroir consomme le rang suivant ou un rang ultérieur à la même hauteur |
| pas sortant gelé | `canonicalPassage n : z → canonicalMember (n+1)`, `low_arrival_freezes_cascade`, `hFrozen : δ₁ = δ₀` | `T_{n+1} = T_n` ; par `second_zero_mirror_or_le_half`, le membre `n+1` est le miroir ou a `β ≤ 1/2` |

Les deux conclusions incompatibles visées par le prompt (`M ≤ P_counted` et `P_counted < M`) portent bien, dans le code,
sur le même état `(z, S = Occ z, P = p_min z)` : ce sont `P ≤ C⁺` et `C⁺ < P` sur la cellule du pivot de `S`. Elles sont
exactement complémentaires (`pivot_reading_iff_residual`) : sur un état donné, une et une seule est vraie. La contradiction
exige donc de DÉDUIRE l'une d'elles des hypothèses de rupture, et c'est ce que le §3 montre impossible.

## 3. Résultat structurel 1 : la cellule du pivot est insensible à la position radiale

### 3.1 Énoncé

Pour `z` de hauteur `T` et de position `β ∈ (0, 1)`, et `S > 0` fixé, posons `x(β) = (T log S − arctan(T/β))/π`.
Comme `arctan(T/β) ∈ (arctan T, π/2)`, on a `|x(β) − x(β')| < (π/2 − arctan T)/π < 1/(πT)` pour tous `β, β'`.
Donc `pivotCoordinate`, `C⁺` (à un facteur `exp(1/T²)` près) et le verdict `P ≤ C⁺` ne changent avec β que si `x` est
à moins de `1/(πT)` d'un entier. Sous les hypothèses de rupture (`T > 28`), cela concerne une proportion `< 2/(πT) < 2,3 %`
des positions, et cette proportion tend vers 0.

### 3.2 Mesure (5 000 premiers zéros d'Odlyzko, `experiments/data/odlyzko_zeros1_first5000.txt`, primes exacts)

Script : `experiments/PLAN_FABLE_20261027_delta_margin_check.py` (définitions Lean reprises mot pour mot).

| Quantité | `β = 1/2` | `β = 0,4` | `β = 0,1` |
|---|---|---|---|
| `Δ(z) = log(p_{n+1}/p_n) − π/T_n ≥ 0` | 466/5 000 | 466/5 000 | 466/5 000 |
| lecture `p_{n+1} ≤ C⁺` | 2 770/5 000 | 2 770/5 000 | 2 769/5 000 |
| verdicts de lecture différents de `β = 1/2` | — | 0 | 1 |

Par tranches (`β = 1/2`) : `n ∈ [1,100]` : Δ ≥ 0 pour 57/100, lecture 21/100 ; `[101, 1000]` : 154/900 et 401/900 ;
`[1001, 5000]` : 255/4 000 et 2 348/4 000. Exemples : `n = 1000`, `T = 1419,42`, `7919 → 7927`, `π/T = 0,00221`,
`log(P/S) = 0,00101`, `d = 0,00119`, lu ; `n = 5000`, `T = 5447,86`, `48611 → 48619`, `π/T = 0,00058`, `log(P/S) = 0,00016`,
`d = 0,00040`, lu. Ces chiffres recoupent les résultats publiés antérieurs : cellule contenant `p_{n+1}` 88/300
(`AUDIT_COMPTAGE_DIRECT_MIROIR_20260922.md`), `ΔΘ = T log(p_{n+1}/p_n) < π` pour 191/300 (E112), « cell wider than gap
for m ≥ 13 » (`scripts/raccord_check_first300.txt`).

### 3.3 Statut de la marge géométrique (réponses aux sept points du §4 du prompt)

1. *Statut mathématique* : `pivot_upper_below_expected_of_exp_margin` est une implication géométrique compilée, vraie pour
   tout vrai zéro, toute β. Elle ne contient aucune information arithmétique.
2. *Domaine de validité de l'hypothèse `Δ ≥ 0`* : rangs à écart premier exceptionnellement grand ; heuristiquement
   `Δ ≥ 0 ⟺ g_n ≥ π p_n / T_n (1 + o(1)) ≈ (log n)²/2` (avec `p_n ~ n log n`, `T_n ~ 2πn/log n`), contre un écart moyen
   `log n` : la proportion de rangs vérifiant la marge tend vers 0 (mesure : 57 % → 17 % → 6 %).
3. *Hypothèses de première rupture nécessaires* : aucune n'intervient ; `Occ`, `p_min`, `T` et (à `1/(πT)` près) la cellule
   sont les mêmes pour le zéro OFF et pour un zéro ON de même hauteur et de même rang.
4. *Preuve indépendante* : impossible comme énoncé universel sur la rupture, puisque faux pour la majorité des rangs et que
   le rang de la première rupture est arbitraire dans le théorème.
5. *Raccord au contact authentique* : exact et compilé (`pivot_reading_iff_residual`, `pivot_log_contact_ratio`), c'est le
   résidu `d`, pas la largeur `π/T`, qui décide.
6. *Relation au déficit premier* : nulle ; le déficit de comptage `≥ 2` porte sur la fibre de hauteur, pas sur la cellule.
7. *Contradiction Lean si démontrée* : `pivot_reading_excluded_of_residual_gap hCert hRead` ; mais `hRead` (obligation de
   lecture) est l'autre moitié du même verdict sur les mêmes données, également insensible à β, donc également non
   déductible des hypothèses de rupture.

Conclusion : la route 4 est fermée en tant que route vers `False`. Elle est conservée comme outil géométrique exact.

## 4. Résultat structurel 2 : la seule contrainte séparante est l'exposant du reste, et son seuil est un problème ouvert

### 4.1 Réduction démontrée (tout est compilé, axiomes standard)

- `smoothedRemainder x = smoothedVonMangoldtSum x − smoothedZeroBackground x` (`ArithmeticReading.lean:452`), avec
  `smoothedVonMangoldtSum x = Σ_{n<x} Λ(n)(1 − n/x) = A(x)/x` ; donc `E(x) = A(x) − x²/2` du prompt vérifie
  `E(x)/x = smoothedRemainder x + O(1)` (le fond contient `x/2`, deux constantes, `c/x` et les zéros triviaux).
- `smoothedRemainder_growth_bounds_zero` : `(∀ x > 1, ‖smoothedRemainder x‖ ≤ C x^θ) → ∀ ρ, Re ρ ≤ θ` ;
  `mirror_pair_exponent_le` : même hypothèse `→ max(β, 1 − β) ≤ θ` pour tout membre.
- À la première rupture, `β_n < 1/2`, donc `1 − β_n > 1/2`, et `hBand` donne `1 − β_n < 1 − A/log⁹ T_n`.
- **Énoncé minimal qui ferme le but :** `∃ θ < 1 − β_n, ∃ C, ∀ x > 1, ‖smoothedRemainder x‖ ≤ C x^θ`. Avec
  `mirror_pair_exponent_le` on obtient `1 − β_n ≤ θ < 1 − β_n`, soit `False`. C'est une réduction sans perte, consignée
  dans l'analyse du statut (sondes P3, P4, P5 de E372) ; je propose de l'écrire comme théorème conditionnel dans la chaîne
  (§9, L3), ce qui ne ferme rien mais fixe la dernière obligation sous sa forme exacte.
- En termes de `primeMass` : `remainder_growth_of_blocks` transporte `|primeMass N − N²/2| ≤ C N^{1+θ}` (pour tout `N ≥ 2`)
  vers l'exposant `max θ 0` du reste lissé. La cible `E(x) = O(x^{3/2+ε})` du document correspond à `θ = 1/2 + ε`.

### 4.2 Pourquoi aucune version « locale » ou « plus faible » ne suffit

- Une borne valable seulement pour `x` dans une fenêtre finie n'implique rien sur un exposant : les théorèmes de Mellin
  (`cpow_series_growth_fibre_zero`) lisent la croissance à l'infini.
- Une borne « conditionnée aux paramètres `(T_n, β_n)` » est, par `mirror_pair_exponent_le`, équivalente à l'absence de zéro
  de partie réelle `≥ 1 − β_n` ; or le miroir en est un. Elle n'est donc pas une donnée indépendante : c'est la conclusion.
- Pour couvrir toutes les ruptures `β_n < η` à `η` fixé, il faut `θ = 1 − η`, c'est-à-dire `ζ(s) ≠ 0` sur `Re s > 1 − η` :
  la « quasi-hypothèse de Riemann », ouverte. Les régions sans zéro démontrées (de la Vallée Poussin, Vinogradov–Korobov, et
  la bande `A/log⁹ T` compilée dans `ZeroFreeRegionBand`) ont une largeur qui tend vers 0 et ne donnent aucun gain en
  puissance : `remainderExponent` reste à 1 (`smoothedRemainder_linear_growth`), et `RH ⟺ remainderExponent = 1/2`
  (`riemannHypothesis_iff_remainderExponent_eq_half`).
- Pour couvrir la rupture quelconque (`β_n` arbitrairement proche de `1/2`), il faut `θ → 1/2` : c'est RH par von Koch,
  compilé sous la forme `riemannHypothesis_iff_remainder_sqrt_growth`.

Réponse à la question imposée C4 : oui, la route reste arithmétique (Mellin + rigidité) produit DIRECTEMENT la contradiction
terminale, sans loi locale de transport, et elle est déjà compilée jusqu'à la dernière hypothèse. Cette hypothèse est le
théorème lui-même. Il n'y a pas de seuil intermédiaire exploitable entre « exposant 1 » (acquis) et « exposant `< 1 − β_n` »
(ouvert), parce que tout exposant fixe `< 1` est déjà hors de portée des méthodes connues.

### 4.3 Test du monde témoin, réécrit pour cette route

Toute étape candidate vers la borne doit être FAUSSE pour `L(s) = ζ(s − δ)ζ(s + δ)`, dont les poids
`Λ(n)(n^δ + n^{−δ})` sont positifs, de Chebyshev, et dont le reste a l'exposant `1/2 + δ` exactement. Les faits compilés
suivants passent ce test et ne peuvent donc pas participer au gain : positivité de `Λ` (`smoothedVonMangoldtSum_norm_le_psi`),
Chebyshev, identités de diviseurs (`TDD_AstraDivisorMass`), télescopages grammaticaux, G4, bande sans zéro, profil OFF,
rigidité finie Z1 (`FiniteRadialRigidity`, qui ne borne pas la queue infinie).

## 5. Routes du document « Securing the Sub-Linear Bound »

Le document (15 pages) n'a été trouvé nulle part : ni `zeta24-lean`, ni `neuro-symbolic-consensus`, ni `/opt`, `/home`
(recherche par nom et par contenu). L'évaluation ci-dessous porte sur les routes telles que le prompt les décrit ; elle doit être
confrontée au texte dès qu'il est fourni.

### 5.1 La borne `E(x) = O_ε(x^{3/2+ε})`
Équivalente à RH (von Koch 1901, compilé dans le projet). Le prompt demande de ne pas en faire une tâche séparée du terminal :
c'est satisfait par §4.1, qui montre que le terminal n'a besoin que de `θ < 1 − β_n` ; mais §4.2 montre que ce besoin n'est
pas plus faible en pratique.

### 5.2 Luna 2 — demi-échelle `D₄(x) = E(x) − 4E(x/2)`
Algèbre exacte : `A(x) − 4A(x/2) = Σ_{x/2 ≤ n < x} Λ(n)(x − n) + Σ_{n < x/2} Λ(n)(3n − x)` ; le fond `x²/2` s'annule, c'est
exact. Spectralement, chaque terme `x^{ρ+1}/(ρ(ρ+1))` de `A` devient `(1 − 2^{1−ρ}) x^{ρ+1}/(ρ(ρ+1))`, et par Mellin
`∫₁^∞ D₄(x) x^{−s−2} dx = (1 − 2^{1−s})·∫₁^∞ E(x) x^{−s−2} dx − 2^{1−s}∫_{1/2}^{1} E(y) y^{−s−2} dy` (le second terme est
entier). Les singularités de `D₄` sont donc exactement celles de `E`, avec résidus multipliés par `1 − 2^{1−ρ}`, dont le module
est dans `[2^{1−β} − 1, 2^{1−β} + 1]` : jamais nul (`2^{1−ρ} = 1 ⟺ ρ = 1 + 2πik/log 2`, jamais un zéro). Valeurs vérifiées :
`|1 − 2^{1−ρ}| = 2,374 ; 2,047 ; 1,685` pour les trois premiers zéros (`β = 1/2`), `2,042` à `γ = 1000`.
**Conclusion : `D₄` a le même exposant que `E` ; aucune normalisation ni coefficient de récurrence ne peut produire une
contraction.** La variante « défaut énergétique entre `X` et `X/2` » relève du même calcul : toute combinaison finie
`Σ a_j E(x/2^j)` multiplie les résidus par `Σ a_j 2^{−j(ρ+1)}`, polynôme en `2^{−ρ}` dont les zéros sont des droites
verticales `Re ρ = c` à fréquences `2πk/log 2`, qui ne contiennent aucun zéro de ζ. Même conclusion pour toute échelle `λ`
à la place de 2.

### 5.3 Luna 1 — sommation d'Abel
Identité exacte (compilée pour la grammaire : `weighted_orientation_eq_abel`, `weighted_orientation_abs_le`). Elle transfère une
décroissance connue des poids vers la somme ; elle n'en crée pas. Le « reste de Mertens exact » du projet est
`smoothedRemainder` (ou `primeMass N − N²/2`) ; le `W_abel_proxy` de TimesFM ne l'est pas (déclaré tel par son README).

### 5.4 Luna 4 — exposant itératif `1 → 3/4 → …`
Une loi de récurrence `θ_{k+1} = f(θ_k)` avec `f(θ) < θ` démontrée depuis `Λ` établirait une bande sans zéro `Re s > lim θ_k`.
Il faut lire la preuve ; contrôles imposés avant toute formalisation : (i) la récurrence doit échouer dans le monde témoin
(§4.3) ; (ii) les termes de bord et le « coefficient de transport » doivent être explicités comme des quantités arithmétiques
nommées et non comme des différences définies par soustraction ; (iii) la condition stricte de contraction doit être prouvée
pour tout `N`, pas sur une fenêtre. Sans le texte, aucune hypothèse de contraction n'est admise.

### 5.5 Gram et `S(t)`
`N(T) = (T/2π) log(T/2πe) + 7/8 + S(T) + O(1/T)` inconditionnel, `S(T) = O(log T)`. Une paire OFF à la hauteur `T` ajoute 2 à
`N` et à `S` en `T` ; rien d'inconditionnel ne l'interdit (la loi de Gram est heuristique et échoue infiniment souvent même sous
RH). Le projet indexe les occurrences par le rang, c'est-à-dire par `N(T)` ; le décalage de comptage se transporte aux
occurrences sous la forme déjà compilée `low_member_deficit_ge_two`, sans contradiction (sonde P2 d'E372, résidu
`fiberCountWithMultiplicity < 2`, plus fort que RH).

### 5.6 Forme de Weil et inertie localisée
La positivité de la forme de Weil pour toutes les fonctions test admissibles ⟺ RH ; la positivité pour une famille
localisée autour de `T` est un critère de type Li : une condition nécessaire, dont la preuve depuis les premiers est le même
problème. Une « obstruction de signature non diluable » exigerait de contrôler le complément spectral, c'est-à-dire la
somme sur tous les autres zéros : la rigidité finie Z1 ne couvre pas la queue. Statut : conditionnel, pas de certificat.

## 6. Les quatre études de causalité et les questions imposées

- **C1 — grammaire.** `GrammarDwellDecomposition` : `G₁₁ − G₅₅ = (W₁ − W₅) − (G₁₅ − G₅₁)`, `W₁ − W₅ = Σ χ₃(p_n) w_n`, somme
  d'Abel bornée par la variation ; E373 : asymétrie OFF répartie au prorata des masses dans les quatre familles. Les états de
  `p_n, p_{n+1}` modulo 6 n'entrent dans aucune quantité de la cellule (qui ne lit que `log p`, `T`, `φ`). Réponse : la
  structure grammaticale ne peut rien apporter au budget du premier attendu ; le canal de caractère relève de `L(s, χ₃)`, pas de
  ζ. Route close, résultats conservés comme outils de comptage.
- **C2 — rigidité spectrale.** Elle est déjà consommée : par `SpectralUniqueness` et `cpow_series_growth_fibre_zero`, le
  coefficient au miroir est fixé (`−m/(ρ(ρ+1))`) et aucun autre zéro ne peut l'annuler ; c'est exactement
  `mirror_pair_exponent_le` (anti-compensation). Réponse : elle empêche toute compensation collective du déficit de
  lecture OFF, mais elle ne produit l'exclusion qu'en présence d'une borne du signal infini ; la version finie (Z1) ne
  contrôle pas la queue, et « sans supposer une borne infinie encore inconnue » il ne reste rien à extraire.
- **C3 — transport authentique.** La réduction « conservation ON au seul premier passage de rupture » est déjà celle de la
  chaîne (`exists_first_regime_break`, `first_regime_break_profile`). Le passage à étudier est l'ENTRANT `n−1 → n` (ON → OFF) ;
  `F(Q, 0) = 0` pour le producteur authentique équivaut à ON de l'arrivée (`mirrored_successor_iff_on`, sonde hors build `TDD_RootCauseMirrorTransport.lean`). Réponse : non, la
  version locale n'est pas plus faible que le théorème terminal, c'est le théorème terminal.
- **C4 — reste et rigidité radiale.** Réponse en §4 : oui, directement, et c'est la seule route ; son seuil est la bande sans
  zéro.

## 7. Rôle exact des résultats antérieurs dans la contradiction

| Famille | Résultats (compilés sauf mention) | Rôle |
|---|---|---|
| Première rupture et gel | `exists_first_regime_break`, `first_regime_break_profile`, `canonicalPassage`, `low_arrival_freezes_cascade`, `cascade_step_rises_iff`, `second_zero_mirror_or_le_half` | fixent l'état : `β_n < 1/2`, historique ON, `T_{n+1} = T_n` ; vrais dans le monde témoin |
| Profil OFF, bande, comptage | `off_disturbance_profile`, `low_member_band_of_height`, `low_member_deficit_ge_two`, `low_member_above_28` | contraintes inconditionnelles, non séparantes |
| Contacts, miroir, cellule | `mirror_contacts_never_coincide`, `pivotCoordinate_unique`, `pivot_reading_iff_residual`, `expectedMinimum_le_mirror_occurrence`, `mirror_occurrence_reading_contradicts_expected_deficit` | géométrie exacte ; insensible à β (§3) ; ne sépare pas |
| Reconstruction exacte | `imposed_contribution_eq`, `localSynchronization`, `channel_eq_arithmetic`, `active_support_iff_zero` (TDD) | lient le reste des vrais premiers à TOUS les vrais zéros ; c'est l'unique entrée des premiers dans le contexte |
| Pont Mellin | `cpow_series_growth_fibre_zero`, `smoothedRemainder_growth_bounds_zero`, `mirror_pair_exponent_le`, `radial_strip_of_remainder_growth`, `remainder_growth_of_blocks` | consomment une borne du reste et excluent le miroir : **seule route qui sépare** |
| Borne acquise | `smoothedRemainder_linear_growth` (exposant 1), `ZetaZeroFree` (bande `A/log⁹T`) | insuffisantes par construction (§4.2) |
| Caractérisations ⟺ RH | `riemannHypothesis_iff_remainderExponent_eq_half`, `riemannHypothesis_iff_remainder_sqrt_growth`, `mirror_domination_premise_iff_riemannHypothesis`, `strict_frequency_cascade_iff_riemannHypothesis`, `local_on_law_iff_riemannHypothesis` | reformulations exactes, jamais des dérivations |
| Grammaire | `GrammarDwellDecomposition`, `GrammarWeightedG4`, `ConstraintCorrelation` (18 th.) | identités et bornes `X log X` ; aucun porteur radial |
| Rigidité finie | `finite_exponential_sum_bounded_imp_nonpos` | conditionnel à une borne du signal fini ; la queue infinie n'est pas contrôlée |
| Expériences E44–E376 | reconstruction `(β, T)` depuis contacts (E44, E207 : 48 contacts à 10⁻³ ne contraignent β que dans `[0,275 ; 0,725]`), fréquences, synchronisation (E264–E300), Tours (E301–E313), li(x) et inversion (E321–E344), grammaire (E353–E376), quartet OFF (E375 : séparation finie ON/OFF ∝ δ²), E376 (« aucune borne arithmétique indépendante ») | observations ; toutes compatibles avec §3 et §4 |

## 8. TimesFM

### 8.1 État réel sur `main` (vérifié après avance rapide)
`README.md`, `generate.py` (159 l.), `generate_large.py` (132 l.), `test_zeros.csv` (3 zéros, `β = 0,5`),
`sample_output/{metadata.json, splits.json, timesfm_long.csv (6 816 l., 8 séries × 852), timesfm_multichannel.csv (852 l.)}`.
Métadonnées : `x_max = 10⁴`, `du = 0,01`, 1 204 premiers, 3 zéros « illustratifs, non certifiés », `delta_off = 0,1`,
découpage 0–597 / 597–725 / 725–853. Aucune sortie `output_2m`. `W_abel` retenu par le générateur grand volume tant que le reste
de Mertens canonique n'est pas fourni ; `delta_E_halfscale_diagnostic` déclaré non démontré (confirmé par §5.2 : il ne peut pas
l'être).

### 8.2 Données
- Premiers : aucun catalogue stocké ; 2 000 000 premiers se génèrent par crible en quelques secondes (`p₂ ₀₀₀ ₀₀₀ = 32 452 843`),
  `E(x)` exact par crible de `Λ` jusqu'à `3,3·10⁷` et sommes préfixes : minutes.
- Zéros : 5 000 ordonnées d'Odlyzko (`experiments/data/odlyzko_zeros1_first5000.txt`, recoupées mpmath à `5·10⁻¹⁰` dans
  les audits) ; le fichier des 2 001 052 zéros (35 Mo, SHA-256 `2ef7b752…e7c6`, E2M du 24 octobre) est ABSENT de cette
  machine et du dépôt. Toute campagne « 2 M » exige qu'il soit refourni et vérifié par empreinte. Les ordonnées d'Odlyzko/LMFDB
  sont des hauteurs de zéros ON vérifiés ; elles ne certifient rien sur d'éventuels zéros OFF.
- Somme spectrale : `17 300` points de grille (`du = 0,001`, `u ≤ log 3,3·10⁷`) × 2 M zéros = `3,5·10¹⁰` termes complexes :
  heures sur 8 cœurs par blocs numpy (`spectral_block` du générateur), ou NUFFT. Vérification obligatoire : la somme finie
  reproduit `E(x)` à la précision attendue du reste tronqué (`localResidual_eq_tail`), avant tout usage.

### 8.3 Environnement
`timesfm` importable dans `/opt/internal-app/.venv` (attribut `__version__` absent ; documentation internal-app : 3.0.2,
`TimesFM3Forecaster`), poids `google/timesfm-3.0-pytorch` dans `~/.cache/huggingface/hub` (1,3 Go, `config.json`,
`model.safetensors`), PyTorch CPU ; aucun GPU ; 8 cœurs, 31 Go. L'adaptateur RH doit être un module nouveau dans
`zeta24-lean` (pas d'import d'internal-app) qui reprend `_load_timesfm_model` et `_predict` sans `make_positive` ni le `max(0, ·)` :
les séries sont signées.

### 8.4 Ce que la campagne peut et ne peut pas faire
- Vue A (marge) : tranchée exactement (§3) ; la mesure sur 2 M zéros ne ferait que confirmer la décroissance de la proportion.
- Vue B (demi-échelle) : tranchée exactement (§5.2) ; une vérification numérique du multiplicateur suffit.
- Vue C (grammaire) : tranchée par théorème (§6, C1) et par E373.
- Vue D (signature OFF) : un quartet synthétique à `1/2 ± δ` produit une enveloppe `x^{±δ}` ; sa détection est triviale à
  grand `x` et ne dit rien d'un zéro authentique (E375 l'a déjà mesuré, ordre `δ²`).
- Vue E (raccord) : par §3, aucune inégalité sur le signal ne peut impliquer `C⁺ < p_min` autrement que par un énoncé
  insensible à β ; aucune promotion vers la preuve n'est possible.
Recommandation : ne pas engager la campagne 2 M × 2 M au titre du certificat. Si une campagne de découverte est voulue
malgré tout, périmètre borné : 5 000 zéros, premiers jusqu'à `10⁷`, grille `du = 10⁻³`, un seul objectif (chercher une
observable des premiers DÉPENDANTE de β et fausse dans le monde témoin), avec témoins (séries permutées, monde témoin
`Λ(n)(n^δ + n^{−δ})`), métriques MAE/RMSE/MASE et erreurs de phase, protocole borné (`nohup`, pas de sondage), budget ≤ 1
journée CPU. Critère d'arrêt : tout candidat qui survit aux témoins doit s'énoncer comme inégalité sur `smoothedRemainder`
ou sur `(z, S, P)` ; sinon il est rejeté.

## 9. Plan d'exécution soumis à validation (rien n'est lancé)

**L1 (Lean, hors chaîne, additif) — insensibilité radiale de la cellule.** Module `Terminal/PivotRadialInsensitivity.lean` :
`|towerPosition z S − (T log S − π/2)/π| < 1/(πT)` et, pour deux membres de même hauteur `T` et même `S`, égalité des
coordonnées de pivot hors d'une marge de `1/(πT)` ; corollaire : `P ≤ C⁺` a le même verdict pour `z` et son miroir hors
marge. Preuve élémentaire (`Real.arctan` borné). Rôle : rendre le §3 vérifiable par le compilateur et interdire
définitivement l'attente d'un certificat géométrique.

**L2 (Lean, hors chaîne, additif) — demi-échelle sans gain.** Module `Terminal/HalfScaleNoGain.lean` : identité
`primeMass`-à-demi-échelle exacte et lemme `|1 − 2^{1−ρ}| ≥ 2^{1−β} − 1 > 0` pour `β < 1` ; si le temps le permet,
l'identité de Mellin `∫ D₄ = (1 − 2^{1−s})∫E + entier` via `cpow_series_*`.

**L3 (Lean, dans la chaîne, SANS toucher au but) — dernière obligation sous forme minimale.** Théorème conditionnel
`first_break_excluded_of_remainder_exponent (n) (hLow) … (hθ : ∃ θ < 1 − β_n, ∃ C, ∀ x > 1, ‖smoothedRemainder x‖ ≤ C x^θ) :
False`, preuve par `mirror_pair_exponent_le`. Il est placé AVANT `authentic_engaged_cascade_forbids_insertion` et cité dans
son contexte ; le but reste `False`. `scripts/goal_dependencies.py`, `main_build_state.md` et
`main_build_error_analysis.md` sont mis à jour : « dernière obligation = exposant du reste `< 1 − β_n` ; équivalente à une
bande sans zéro ; ouverte ».

**N1 (numérique, borné, déjà exécutable)** : publier le script et les chiffres du §3.2 sous `experiments/E377_PivotRadialInsensitivity/`,
étendre à 5 000 zéros × `β ∈ {0,5 ; 0,4 ; 0,3 ; 0,1}` et au miroir, plus le multiplicateur de demi-échelle sur les 5 000 zéros.
Coût : < 1 minute.

**D1 (direction)** : décision sur la suite. Les faits compilés et les données ne contiennent pas la contradiction ; le
théorème manquant est une borne de puissance sur le reste des premiers, hors de portée des outils du dépôt et de
l'état de l'art. Trois options : (a) poursuivre la route arithmétique comme objectif de recherche explicite, en commençant par
l'audit ligne à ligne du document Luna (à fournir) sous le test du monde témoin ; (b) consigner l'état « réduit à une bande
sans zéro, ouvert » et suspendre les campagnes ; (c) TimesFM borné (§8.4) comme instrument de découverte, sans attente de
promotion.

**Prérequis demandés au directeur** : (1) le PDF *Securing the Sub-Linear Bound* ; (2) le fichier des 2 001 052 zéros si
une campagne est validée ; (3) la validation de L1–L3 et N1 (aucune ne modifie le but terminal ni n'ajoute de prémisse).

## 10. Preuves d'exécution
- `experiments/PLAN_FABLE_20261027_build.log` : journal complet de `lake build RHV6Fresh`.
- `experiments/PLAN_FABLE_20261027_delta_margin_check.py` et `…_delta_margin_results.txt` : contrôle §3.2.
- Sorties de `scripts/status.sh` reproduites en §1.
