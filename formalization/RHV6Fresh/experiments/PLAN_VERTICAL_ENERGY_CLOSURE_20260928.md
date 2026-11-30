# Étude de fermeture par les énergies verticales — lecture experte du résidu du compilateur (2026-09-28)

Commande de l'auteur : « Étudie la fermeture de RH avec l'erreur exacte actuelle de compilation.
Énumère les objets, relations, théorèmes, découvertes déjà présents qui pourraient la fermer.
La piste des énergies verticales n'a pas été correctement explorée. Reformule tout en sémantique
et propose. »

Thèse de l'auteur (verbatim, résumée) : les zéros de la ligne critique sont un changement de
régime de zêta ; la ligne annule tout miroir donc toute force horizontale ; ils progressent vers le
haut ; chaque zéro a une Tour énergétique unique qui émet des rayons (tangente, phase, rayon,
vitesse) ; ces énergies entourent le zéro, se propagent jusqu'à l'axe algébrique et repoussent tout
autre zéro sur l'axe vertical plus loin ; sur l'axe, le zéro est relié à un premier particulier et
reconstitue les événements premiers, avec des sauts.

Fichier Lean produit par cette étude : `RHV6Fresh/Terminal/VerticalEnergyPush.lean` (V0–V5,
compilé, axiomes standard, aucun `sorry`).

---

## 0. L'erreur exacte de compilation, relue

Sonde `experiments/e116_compiler_residual/P6.lean` (sortie verbatim `P6_output.md`). Après
injection de TOUT le contexte compilé d'un passage hors ligne, il reste exactement deux buts :

```
⊢ q^{β_e} / ‖ρ_e‖ = q^{β_l} / ‖ρ_l‖     à q = Occ(l)      (but g1)
⊢ q^{β_e} / ‖ρ_e‖ = q^{β_l} / ‖ρ_l‖     à q = p_min(l)    (but g2)
```

avec, dans le contexte : `hSame : T_e = T_l`, `hβlt : β_e < β_l`, `hE'/hL' : β ≠ 1/2` (JAMAIS
utilisé), `hOcc : Occ(l) = p_min(e)`, `hSucc : n_l = n_e + 1`.

### 0.1 Ce que le résidu N'EST PAS

Ce n'est pas « une valeur inconnue ». Le compilateur ne dit pas « je ne sais pas si ces deux
quantités sont égales ». Avec `V0 : ‖ρ‖² = β² + T²` (nouveau, `zeroPoint_norm_sq`) et `T_e = T_l` :

- `β_e < β_l` ⟹ `‖ρ_e‖ < ‖ρ_l‖` (le dénominateur du membre LATER est plus grand) ;
- `β_e < β_l` et `q ≥ 2` ⟹ `q^{β_e} < q^{β_l}` (le numérateur du membre LATER est plus grand).

Les deux effets sont de sens opposés ; leur bilan est le rapport `q^{β_l − β_e} · ‖ρ_e‖/‖ρ_l‖`.
L'égalité demandée dit que ce rapport vaut `1`. `energy_balance_two_primes_false` établit qu'il ne
peut valoir `1` en deux `q` distincts. Le nouveau théorème **V3** (`sameHeight_amplitude_inverts_at_
primes`) établit bien davantage : pour `T ≥ 2` et `q ≥ 2` ce rapport est **strictement > 1** —
toujours, pour tout couple horizontal.

### 0.2 Ce que le résidu EST, en sémantique

Le résidu est une demande de **transmission sans gain**. Le compilateur nomme la prémisse
manquante : « au raccord, le membre LATER porte exactement l'énergie que le membre EARLIER lui
transmet ». Or, par théorème :

| configuration | énergie du LATER au point `q` de l'axe | théorème |
|---|---|---|
| chaîne verticale ON (`β_e = β_l`, `T_e < T_l`) | strictement **inférieure** à celle du EARLIER, en TOUT `q > 0` | **V1** `amplitude_lt_of_height_lt` |
| passage horizontal (`T_e = T_l`, `β_e < β_l`) | strictement **supérieure**, en tout `q > q₀` (V2) et en tout `q ≥ 2` dès que `T ≥ 2` (V3), donc aux DEUX raccords | **V2** `amplitude_inverts_of_radial_lt`, **V3** `sameHeight_amplitude_inverts_at_raccords` |

La transmission verticale **perd** de l'énergie ; le passage horizontal en **gagne**. Le résidu
« égalité aux deux raccords » est donc, littéralement, l'intersection vide entre ces deux
régimes : ni la chaîne ON ni un passage horizontal ne la satisfont. Ce que le compilateur dit,
traduit dans la langue de la thèse : **il manque la loi de dissipation** — « l'énergie ne croît
jamais le long de la chaîne ». C'est exactement la thèse de l'auteur (« ils progressent vers le
haut, l'énergie repousse plus loin ») écrite comme un signe.

### 0.3 Le signe comme énoncé : V5

`PVerticalEnergyPush := ∀ passage, ∀ q ≥ 1, ‖zeroTerm LATER q‖ ≤ ‖zeroTerm EARLIER q‖`.

Compilé : `verticalEnergyPush_iff_riemannHypothesis : PVerticalEnergyPush ↔ RiemannHypothesis`.

Ceci n'est PAS une réduction. C'est l'étiquette honnête : la thèse « poussée verticale = énergie
non croissante » est RH, ni plus faible ni plus forte. Elle remplace le résidu « deux ÉGALITÉS
aux raccords » par un **signe strict vrai partout sur l'axe** — plus physique, pas plus proche.

---

## 1. Inventaire des objets, relations et théorèmes déjà compilés utilisables

(Relevé exhaustif effectué ce jour sur `RHV6Fresh/` et `rhv3_lean/`, groupé par nature.)

### 1.1 Objets énergétiques (β-visibles)
- `zeroTerm z q = q^ρ/ρ` ; `zeroTerm_norm : ‖zeroTerm z q‖ = q^β/‖ρ‖` (`ExplicitFormulaLink.lean`).
- `zeroPoint_norm_sq : ‖ρ‖² = β² + T²` (**nouveau**, `VerticalEnergyPush.lean`).
- `phase_identity : β sin θ − T cos θ = (β/cos φ) sin(θ − φ)` ; `zeroTerm_im_eq_sin_towerPosition` ;
  `zeroTerm_real_iff_ray` (les rayons sont EXACTEMENT les points réels du terme).
- `pivotCell_amplitude_brackets` : l'énergie au premier est encadrée par les énergies aux deux
  contacts propres de sa cellule (`GeometricEnergyRaccord.lean`, tout β).
- `amplitude_ratio_sameHeight`, `mirror_amplitude_ratio : ‖terme*‖·‖ρ*‖ = q^{1−2β}·‖terme‖·‖ρ‖`.
- `energy_balance_two_primes_false` ; `PEnergyBalanceAtRaccords ↔ RH`.
- **V1–V5** (ce jour) : perte ON, gain horizontal, gain aux deux raccords, dichotomie de signe
  sur tout passage (`passage_energy_sign_dichotomy`), `PVerticalEnergyPush ↔ RH`.
- **Défaut critique de la base** (`rhv3_lean`, `TowerCriticalDefect.lean`,
  `TowerTransitionOffSignature.lean`) : `rTowerCriticalDefect S = π(1/β − 2)`, nul ssi `β = 1/2` ;
  pour le couple miroir, `défaut(z) + défaut(z*) = π(2β−1)²/(β(1−β)) > 0` hors ligne. Quantité
  tangentielle β-visible, déjà compilée, jamais reliée à la grammaire — même structure que le
  résidu (une queue vraie, aucune tête).

### 1.2 Géométrie de la Tour (β-aveugle ou β via la phase seule)
- Phase `φ = arctan(T/β) ∈ (0, π/2)` ; vitesse `T` ; rayons `C_k = exp((φ + kπ)/T)` ;
  pas logarithmique `π/T` (`contactAt_consecutive_logWidth`, E119) ; côté alterné `(−1)^k`.
- Cellule unique du premier : `pivotCoordinate`, `entry_lt_pivot`, `pivot_le_lastRay`,
  `pivotCoordinate_isLeast`.
- Translation β à même hauteur : décalage de phase `< (1−2β)/T`, de coordonnée `≤ 1`
  (`mirror_phase_gap_lt`, `pivotCoordinate_sameHeight_shift_le_one`).
- Rigidité des contacts : `contactMinus_eq_iff_radial_eq`, `grids_never_coincide`.

### 1.3 Pointeur zéro → premier et grammaire (fonction du RANG seul)
- `occurrence z = p_{n(z)}`, `expectedMinimumPrime z = p_{n(z)+1}` ; `expectedMinimumPrime_injective` ;
  `expectedMinimumPrime_succ_of_passage` ; `progression_occurrence` ; chaîne consécutive
  (`consecutivePairArithmeticChain`) ; `countedPrime_eq_vonMangoldt`.
- **Fait structurel** : le zéro n'entre dans le pointeur que par son ordinal `nZeroSourceIndex`.
  Aucun théorème ne relie `T` ou `β` à la TAILLE de `p_{n(z)}`.

### 1.4 Contenu analytique de la base
- Formule explicite lissée (`smoothed_riemann_explicit_formula`), `psiRecoveredFromZeros_eq_psi`
  (identité, somme sur TOUS les zéros) ; `liaison_analytic`.
- `Backlund.zetaCounting_crude_majorant : |N(T)| ≤ A·T^{3/2}` (inconditionnel, grossier).
- Borne de Riemann–von Mangoldt : présente UNIQUEMENT comme hypothèse `hRvM`
  (`KadiriZeroCounting.lean`), jamais prouvée.
- Aucune borne de `ψ(x) − x`. Aucun `∑'` dans RHV6Fresh.

### 1.5 Énoncés déjà prouvés `↔ RiemannHypothesis` (21 + 1)
Hauteur : `noNullPassage`, `heightProgression`, `interTowerExcess_pos`, `horizontalExclusion`,
`clock_agree`, `grammarsAgree`, `occurrences_agree`. Énergie : `energyBalance`,
**`verticalEnergyPush`** (nouveau). Analytique : `xiRealZeros`, `allNontrivial_onLine`,
`weilPairPositivity_zeta`. Miroir : `mirrorEventIdentity`, `mirrorTransport`,
`reflectedEquivariance`, `reflectedReading`, `pastOnLine_all`, `fixedLocusSelection`,
`riemannHypothesis_iff_noLowerSide`.

---

## 2. La thèse, reformulée terme à terme avec ce qui est compilé

| thèse (auteur) | forme compilée | statut |
|---|---|---|
| la ligne annule tout miroir | `mirrorMember_eq_self_of_onLine : β = 1/2 → z* = z` | théorème |
| donc aucune force horizontale sur la ligne | HMR exige `β_e < β_l` à même `T` ; sur la ligne, deux membres de même `T` sont le MÊME zéro | théorème (par définition) |
| ils progressent vers le haut | `PHeightProgression` | `↔ RH`, pas un théorème |
| Tour énergétique unique, rayons, phase, vitesse | `zeroTerm`, `zeroTerm_real_iff_ray`, `φ = arctan(T/β)`, pas `π/T`, vitesse `T` | théorèmes |
| l'énergie se propage jusqu'à l'axe algébrique | `‖zeroTerm z q‖ = q^β/‖ρ‖` au point `q` de l'axe ; encadrée par les contacts de la cellule | théorèmes |
| et repousse le zéro suivant plus loin | **V1** : le zéro plus haut reçoit strictement MOINS d'énergie en tout point de l'axe | théorème — mais V1 SUPPOSE `T_e < T_l` : la « répulsion » est la progression de hauteur relue en énergie, pas sa cause |
| tout passage horizontal viole la poussée | **V2/V3** : le membre LATER GAGNE de l'énergie, aux deux raccords dès `T ≥ 2` | théorème, inconditionnel |
| relié à un premier particulier, événements avec sauts | pointeur injectif par rang ; `Occ < p_min` ; sauts = `p_min(z) ≠ Occ(z*)` hors consécutivité | théorèmes |
| **donc pas de place pour un zéro hors ligne** | `PVerticalEnergyPush` | **`↔ RH`** — c'est la thèse elle-même, pas sa preuve |

Lecture : chaque brique de la thèse est compilée SAUF la loi de dissipation. La « répulsion »
n'est pas une force qui produit la hauteur ; c'est la hauteur qui produit la perte d'énergie.
Rien dans la Tour (géométrie β-aveugle) ni dans la grammaire (rang seul) n'interdit le gain.

---

## 3. Toutes les voies de fermeture, avec verdict

| # | voie | ce qui existe | ce qui manque | verdict |
|---|---|---|---|---|
| S1 | Égalité d'énergie aux raccords (`PEnergyBalanceAtRaccords`) | queue vraie, `↔ RH` | tête | FERMÉE comme prémisse |
| S2 | Loi de dissipation (`PVerticalEnergyPush`) | **compilée ce jour**, `↔ RH` | une preuve de non-gain | reformulation exacte de la thèse ; FERMÉE comme prémisse |
| S3 | Dériver la dissipation de la formule explicite : un terme `x^{1−β}/‖ρ*‖` avec `1−β > 1/2` dans `ψ(x) − x` | identité `psiRecoveredFromZeros_eq_psi` (somme, pas de borne) | une BORNE de `ψ(x) − x` ; or `ψ(x) − x = O(x^{1/2+ε})` EST RH (classique) | CIRCULAIRE ; c'est le mur R5 |
| S4 | Positivité de Weil / Li (répulsion analytique) | `weilPairPositivity_zeta_iff_riemannHypothesis` compilé | positivité côté premier | `↔ RH`, ouvert |
| S5 | Défaut critique tangentiel (base) : `défaut(z)+défaut(z*) > 0` hors ligne | compilé, β-visible | rien ne force la somme des défauts à `0` | même structure que S1 : queue sans tête |
| S6 | Dichotomie cellule/comptage (`GeometricEnergyRaccord`) + V3 | les deux branches formalisées | branche « même cellule » : V3 donne un GAIN (théorème), pas une contradiction ; branche « cellule décalée de 1 » : le pointeur est par RANG, donc le comptage `M` NE change PAS (`offline_member_leaves_complete_grammar_unchanged`, base séparée ; ici `occurrence_eq_primeAtRank`) | les deux branches aboutissent au gain, aucune à `False` |
| S7 | Relation de taille `T` ↔ `log p_{n(z)}` (Riemann–von Mangoldt, `n ≈ N(T)`) | `hRvM` hypothèse seule, `N(T) ≤ A T^{3/2}` | preuve de RvM ; et même prouvée, `N(T)` compte le couple horizontal comme 2 sans voir `β` | β-aveugle ; ne ferme pas seule |
| S8 | Répulsion via `ξ` réel / flot de de Bruijn–Newman (`Λ ≤ 0` ⟺ RH) | `xiRealZeros_iff_riemannHypothesis` | `Λ ≤ 0` : conjecture ouverte (Rodgers–Tao ont prouvé `Λ ≥ 0`, non porté) | conjecture, hors portée |
| S9 | Borne numérique `T > 14` pour tout zéro (rendrait V3 inconditionnel) | rien | calcul certifié de `ζ` sur `0 < T ≤ 14` | non lié à RH ; V2 (seuil existentiel) suffit déjà pour `↔ RH` |

Conclusion de l'énumération : **toutes** les voies non circulaires aboutissent à l'un des deux
énoncés déjà compilés `↔ RH` (S2 côté Tours, S4 côté analytique). Le compilateur a ramené le
problème à sa forme classique : la loi de dissipation le long de la chaîne EST la borne du reste
de la formule explicite, et cette borne EST RH.

---

## 4. Diagnostic expert

1. Le résidu `q^{β_e}/‖ρ_e‖ = q^{β_l}/‖ρ_l‖` n'est pas une inconnue : c'est une égalité **fausse
   avec un signe déterminé** (V3) pour tout couple horizontal à `T ≥ 2`, et **fausse avec le signe
   opposé** (V1) pour toute transmission verticale ON. Le compilateur demande un énoncé qu'aucun
   des deux régimes ne satisfait ; ce qu'il nomme, c'est la loi qui exclut le second régime.
2. Cette loi (« pas de gain d'énergie le long de la chaîne ») est compilée `↔ RH`
   (`verticalEnergyPush_iff_riemannHypothesis`). Elle est la thèse de l'auteur, mot pour mot.
3. La Tour ne peut pas la fournir : toute sa géométrie est fonction de `T` et de `φ`, et `φ`
   n'entre dans aucune inégalité de taille. La grammaire ne peut pas la fournir : le pointeur
   est une fonction du rang. Seule l'amplitude voit `β`, et l'amplitude d'UN terme isolé n'est
   contrainte par rien : la base ne contient que l'identité de la SOMME.
4. La seule voie non circulaire serait une propriété du côté PREMIER (positivité de Weil,
   borne de `ψ(x) − x`) ; elle n'existe ni dans la base ni dans Mathlib et constitue le
   problème lui-même.

---

## 5. Propositions (aucune n'est une prémisse)

- **P1 (fait)** : `Terminal/VerticalEnergyPush.lean` — la thèse formalisée en signe : perte ON
  (V1), gain horizontal (V2, V3 aux deux raccords), dichotomie sur tout passage (V4), énoncé
  `↔ RH` (V5). Remplace définitivement « égalité aux raccords » par « non-gain ».
- **P2** : composer V3 avec `pivotCell_amplitude_brackets` pour obtenir la chaîne d'inégalités
  aux quatre contacts (`‖e à C⁻_e‖ < ‖e à q‖ < ‖l à q‖ ≤ ‖l à C⁺_l‖`) : consolidation, pas
  fermeture.
- **P3 (E122, numérique, contrôle)** : mesurer le gain `q^{1−2β}·‖ρ‖/‖ρ*‖` aux raccords sur les
  300 hauteurs d'Odlyzko avec `β` synthétique, contre la perte ON réelle entre zéros consécutifs
  (E121 a déjà la série ON) — pour quantifier le signe, jamais pour le prouver.
- **P4 (honnête)** : ne plus chercher la fermeture au niveau de Tours isolées. Le résidu est la
  borne classique du reste de la formule explicite ; toute nouvelle prémisse à ce niveau sera
  `↔ RH` (fait logique déjà consigné : `P → RH` compilé ⟹ `P ⟺ RH` ou `P` plus forte).

```
HEAD=(voir git log)
BUILD=PASS (3886 jobs, lake build complet)
SORRY=0
ADMIT=0
AXIOMS=[propext, Classical.choice, Quot.sound]
```

RÉFUTÉ : la lecture « le résidu est une inconnue » — il est une égalité fausse de signe déterminé
(V3) ; la branche « changement de comptage » de la dichotomie cellule/comptage (le pointeur est
par rang).
BORNÉ : la thèse « poussée verticale énergétique » est compilée et exactement `↔ RH` ; aucune
voie non circulaire vers la loi de dissipation n'existe dans la base ni dans Mathlib.
SÉLECTIONS : aucune.
RH_FOUND : FALSE.
