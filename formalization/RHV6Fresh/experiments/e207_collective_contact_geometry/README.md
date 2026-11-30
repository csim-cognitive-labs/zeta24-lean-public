# E207 — Géométrie des contacts dans le champ de comptage collectif, sensibilité radiale, identifiabilité

Script : `../e207_collective_contact_geometry.py` (6 min ; 5000 zéros d'Odlyzko ; premiers jusqu'à `10⁵`). Contrôles :
`e207_output.md` (33 PASS, 0 FAIL). Données : `e207_contacts_zeros_1_3.csv` (207 étages), `e207_residus_grille.csv`, `e207_metrics.json`.
Lean : `RHV6Fresh/Terminal/ContactSensitivity.lean` (17 théorèmes, composé). Rapport : `e207_rapport_mathematique.md`. Journal :
`e207_journal_compilation.md`. Figures en PNG (ci-dessous) et SVG (même nom).

**Question.** La géométrie des contacts, lue dans le champ collectif, fournit-elle une contrainte indépendante qui force `β = 1/2` au
zéro qui suit un zéro engagé ? **Réponse : non.** Le déplacement radial ne bouge les contacts que de `d/T²` en logarithme (démontré).
Les contacts individuels ne sont pas lisibles à cette précision dans le champ collectif. Le complément laissé libre absorbe toute paire
substituée. La quantité qui fermerait exige une borne du complément de même nature que RH.

Conventions :
- canal `J` : `J₀` (milieu des sauts), fond `F = li + C`, `C(x) = −log 2 + ∫_x^∞ dt/(t(t²−1) log t)` ;
- contribution d'un zéro et de son conjugué : `b_ρ = −2 Re Ei(ρ log x)` ;
- canal `π` : `π₀`, inversion de Möbius `B_M`, `a_j`, `Π_N`. Les deux canaux ne sont jamais confondus ;
- les vrais zéros sont pris en `β = 1/2`, `m = 1` (les trois premiers sont démontrés ON dans Lean) ;
- tout autre `β` est **synthétique**.

## Figure A — champ absolu, deux canaux

![champ absolu](e207_figA_champ_absolu.png)

- En haut, le canal `J` : `li`, le fond `F`, `F + b₁`, `F + b₁ + b₂`, `F + b₁ + b₂ + b₃` et `J₀` exact.
- En bas, le canal `π` : le fond de Möbius `B_M`, `Π₃`, `Π₃₀₀` et `π₀` exact.
- Colonnes : tout l'intervalle, puis deux gros plans (`[2, 60]` et `[9·10⁴, 10⁵]`).
- Identité de Möbius vérifiée sur l'arithmétique exacte : `Σ μ(m)/m · J₀(x^{1/m}) = π₀`, écart `1,8·10⁻¹²`.
- Écart RMS au comptage, observé pour 3, 300 et 5000 zéros : 1,54 → 0,50 → 0,19 dans le canal `J`, et 1,55 → 0,51 → 0,19 dans le
  canal `π`.

## Figure B — contacts individuels des zéros 1, 2, 3

![contacts individuels](e207_figB_contacts_individuels.png)

Pour chaque zéro :
- `b_n(x)`, avec son amplitude signée et l'enveloppe `±2√x/(|ρ| log x)` ;
- les contacts de phase `C_k` (triangles) ;
- les extrema `D_k` (points pleins), aveugles à `β` ;
- les intersections `X_k` avec l'axe `li` (carrés blancs) ;
- le numéro d'étage `k`.

Gauche : premiers étages. Droite : grande abscisse. Zéros 1, 2, 3 : 49, 72 et 86 étages.
- `C_k` et `D_k` sont presque confondus : leur écart vaut `arctan(1/(2T))/T`.
- `X_k` est à environ un demi-pas de `C_k`. Il n'est jamais `C_k` (écart minimum 0,104, 0,072 et 0,061 en logarithme).

## Figure C — origine analytique

![origine analytique](e207_figC_origine_analytique.png)

- Gauche : les points sources `ρ_n = 1/2 ± i·14,134725142 ; 21,022039639 ; 25,010857580`.
- Milieu : `Γ_ρ(x) = ρ + q_ρ(x) − q_ρ(1)`, avec `q_ρ = x^ρ/ρ`. C'est une **translation graphique déclarée**, pas une trajectoire du
  zéro.
- Droite : le passage du terme complexe à la contribution de comptage. Le terme principal `−2 Re(x^ρ/(ρ log x))` diffère de `b_ρ` de
  moins de `1,4·10⁻²`, à l'échelle `√x/log x`.

## Figure D — champ collectif et masquage

![champ collectif](e207_figD_champ_collectif_masquage.png)

Pour chaque zéro `n`, quatre panneaux séparés, tous à l'échelle `log x/√x` (renormalisation déclarée, pas un lissage) :
- la contribution propre ;
- le reste propagé `r = R_J − S_{n−1}` (escalier exact) ;
- le complément `S_5000 − S_n` ;
- la troncature `R_J − S_5000`.

Les traits verticaux marquent les `X_k` individuels. Un contact individuel est compté comme **retrouvé** si le reste propagé change
de signe à moins de `0,1·π/T` en logarithme. Le témoin est le même test, décalé d'un demi-étage :

| zéro | retrouvés | témoin (demi-étage) | changements de signe | non appariés |
|---|---|---|---|---|
| 1 | 40/49 | 29/49 | 400 | 311 |
| 2 | 50/72 | 44/72 | 450 | 362 |
| 3 | 66/86 | 56/86 | 470 | 361 |

La superposition masque l'essentiel :
- le champ collectif a 8 à 9 fois plus de changements de signe que le zéro n'a de contacts ;
- un contact individuel n'est retrouvé guère plus souvent qu'au hasard ;
- aucun contact collectif n'est identifié à un contact individuel sans ce critère externe.

## Figure E — déplacement radial à `T = T₁` fixé (`β = 0,3` et `0,7` synthétiques)

![déplacement radial](e207_figE_deplacement_radial.png)

Ce que bouge le déplacement :
- **contacts** : `log C_k` se déplace de `±1,000·10⁻³` à tout étage. C'est `−log λ`, dans l'encadrement Lean
  `[|β − 1/2|/(T² + B²), |β − 1/2|/T²]` ;
- **intersections** : `log X_k` se déplace de `0,97` à `1,00·10⁻³` ;
- **amplitude** : elle change d'un facteur `x^{β−1/2}`, soit ×0,1 ou ×10 en `10⁵`. C'est là que le régime se lit, pas dans la
  position des contacts.

Configurations comparées séparément (canal `J`, RMS normalisé) :

| `d` | paire `1/2 ± d` − double ON | paire − simple ON | Δ complément / complément réel (paire à la place de `ρ₁`) |
|---|---|---|---|
| 0,05 | 0,016 | 0,113 | 0,61 |
| 0,1 | 0,067 | 0,157 | 0,85 |
| 0,2 | 0,337 | 0,416 | 2,26 |

- L'écart au double ON est la courbure paire en `d`.
- L'écart au simple ON est d'abord le comptage +1.
- Dans le canal `π` (Möbius), les variations sont du même ordre.

## Figure F — identifiabilité sur `(β, T)`

![identifiabilité](e207_figF_identifiabilite.png)

**Mesure.** Le misfit pondéré entre le reste `R_J` exact et `b(β, T)`, rapporté à `τ_obs = 0,1845`. `τ_obs` est le complément réel
sous les paramètres publiés : c'est une **observation**, pas une borne démontrée.

**Régions compatibles** (grille finie ; aucune région n'est déclarée impossible) :

| tolérance | `β` compatible |
|---|---|
| 1 % | `[0,45 ; 0,53]` |
| 5 % | `[0,35 ; 0,56]` |
| 25 % | `[0,05 ; 0,61]` |

Le minimum est `0,999 92·τ_obs`, en `(0,496 ; 14,136)`. Dans le canal `J`, aucune borne démontrée du complément n'existe. Avec la seule
borne d'exposant 1 du canal `ψ`, toute la carte est compatible.

**Panneau droit.** Les sensibilités locales près des `X_k` du zéro 1 : `|∂b/∂β|·0,1` est noyé sous le complément exact.

## Tests 1–7

1. **Restitution directe.** Deux contacts consécutifs restituent `(β, T)` exactement (identité). En revanche, une erreur `ε` (relative
   au pas) sur un contact donne une erreur `|Δβ|/ε` ≈ 1177, 2675 et 3811 pour les zéros 1–3 : la restitution de `β` est mal
   conditionnée, et de plus en plus quand `T` croît.
2. **Restitution aveugle.** Ajustement séquentiel sur le seul comptage, aucune hauteur publiée injectée :
   - `T̂` = 14,1360 ; 21,0256 ; 25,0116 (erreurs 1,3·10⁻³ ; 3,6·10⁻³ ; 7,7·10⁻⁴) ;
   - `β̂` = 0,497 ; 0,504 ; 0,501.

   C'est une observation numérique, sans intervalle certifié.
3. **Stabilité sous complément.** Pour le zéro 1, l'erreur sur `β̂` vaut 3,2·10⁻³, 1,4·10⁻³, 1,5·10⁻³ et 7·10⁻⁵ quand on retire 0, 2,
   299 et 4999 zéros. Résultat numérique : la queue infinie n'est pas bornée.
4. **Unicité.**
   - L'indice d'étage n'est lu que par un ancrage : le changement `k → k+1` donne le même ensemble de contacts.
   - Deux contacts non consécutifs, pris pour consécutifs, donnent `T/2`.
   - Avec les 48 contacts du zéro 1 à `10⁻³` près en logarithme, `β ∈ [0,275 ; 0,725]` reste compatible ; à `10⁻²` près, tout
     `]0, 1[`. C'est la borne `d/T²` de Lean.
5. **Paires OFF complètes.**
   - Les transitions grammaticales ne changent pas (elles ne lisent que les premiers).
   - Les premiers qui changent de cellule dans la Tour du membre bas : 9, 20 et 37 sur 9592.
   - Les différences en `J` et en `π` sont exactement celles de la substitution.
   - Aucune obligation acquise n'est violée.
6. **Écarts premiers (9591).**
   - Le facteur `|cos(T log p_n)|` est non corrélé à l'écart (corrélation −0,007 ; +0,006 ; −0,013) et à sa classe (moyennes
     0,624, 0,626 et 0,626). C'est une information de position, pas d'écart ; elle ne lit pas `β`.
   - Passer de `β = 1/2` à `0,3` change le statut « contient un `X_k` » de 26, 32 et 28 écarts sur 9591.
7. **Identifiabilité globale.**
   - Contre-modèle numérique : une paire `1/2 ± d` remplace `ρ₁`, et le complément est redéfini. Le comptage `J₀` est reproduit à
     `10⁻¹²` près.
   - Ce complément redéfini (RMS 0,243 pour `d = 0,1`, 0,728 pour `d = 0,25`, contre 0,184 pour le complément réel) respecte la seule
     borne d'exposant 1.
   - Contre-modèle Lean du système réduit : `reducedContactSystem_not_identifying`.

## Théorèmes réutilisés et créés

| Lean | Statut | Rôle |
|---|---|---|
| `counting_pair_hasDerivAt`, `countingModulation_over_background` (BackgroundModulation) | réutilisés | `b' = −2x^{β−1}cos(T log x)/log x`, rapport au fond `li'` |
| `modulationExtremum_log_step`, `height_of_consecutive_extrema` (CountingFieldContacts) | réutilisés | `T` par deux extrema, sans `β` |
| `radial_of_extremum_offset`, `log_radialFactor_eq_offset`, `radialFactor_eq_one_iff_offset` | réutilisés | `β = T tan(Tδ)`, `log λ = δ_ligne − δ`, caractérisation |
| `stageModulation_abs_le` (StageCell), `gap_envelope_le_onLine_of_low` (PrimeGapLedger) | réutilisés | bornes individuelles par étage et par écart |
| `arctan_sub_bounds`, `arctan_le_self_of_nonneg` | **créés** | accroissements finis de `arctan` |
| `contactOffset`, `contactOffset_eq_reading`, `lineExtremumOffset_eq` | **créés** | décalage `δ(β, T)` comme fonction des paramètres |
| `contactOffset_sub_bounds`, `contactOffset_strictMonoOn`, `contactOffset_injOn` | **créés** | sensibilité et identifiabilité exacte à `T` donné |
| `log_radialFactor_eq_contactOffset`, `log_radialFactor_bounds_of_low`, `_of_high`, `abs_log_radialFactor_le` | **créés** | taille du facteur radial : `|log λ| ≤ |β − 1/2|/T²` |
| `offset_reading_separates`, `offset_reading_blind` | **créés** | conditions de séparation et d'aveuglement à précision `ε` |
| `ReducedContactSystem`, `reducedContactSystem_of_low`, `_onLine`, `_not_identifying` | **créés** | contre-modèle : toute `β ∈ ]0, 1/2]` satisfait le système réduit |
| `arrival_contact_geometry` | **créé, composé** | `hContactGeometry` dans `radial_conservation_anchored` |

Non formalisé : `Ei` (absente de Mathlib), la formule explicite du canal `J`, les intersections `X_k`.

## Obligations encore ouvertes

| Obligation | Statut |
|---|---|
| `⊢ radialFactor ⟨p.zLaterMember, hL⟩ = 1` sous `hBelow` (`DemonstrationChain.lean:398`) | ouverte ; le contexte donne `log λ_l ≥ (1/2 − β_l)/(T_l² + 1/4) > 0` et aucune borne supérieure nulle |
| Lecture du décalage de l'arrivée tirée du champ collectif, à précision `< (1/2 − β_l)/(2(T_l² + 1/4))` | non démontrée ; exige une borne du complément d'exposant `< 1 − β_l` (miroir), équivalente à une bande sans zéro au-dessus de `T_l` |
| Formule explicite du canal `J` dans Lean | absente (`Ei` absente de Mathlib) |
| `fiber(T_l) = m_ζ(1/2 + iT_l)` (`δ = 0`) | ouverte, caractérisation de l'arrivée ON |

**Verdict : `RH_FOUND=FALSE`.** La première implication non prouvée est « historique ON ∧ passage qui monte ⟹ `λ_l = 1` ». Aucune
contrainte de contact, de comptage collectif ou d'écart examinée ici ne la donne. La seule quantité qui la donnerait est une borne du
complément de même nature que RH.
