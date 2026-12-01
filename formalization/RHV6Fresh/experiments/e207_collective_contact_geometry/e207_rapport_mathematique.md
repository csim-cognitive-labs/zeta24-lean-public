# E207 — Rapport mathématique

## 1. Objets

Pour `ρ = β + iT`, `0 < β < 1`, `T > 0`.

**Formules du terme isolé**
- `q_ρ(x) = x^ρ/ρ`
- `b_ρ(x) = −2 Re Ei(ρ log x)`
- `b_ρ'(x) = −2x^{β−1}cos(T log x)/log x`, et donc `b_ρ'/li' = −2x^{β−1}cos(T log x)`

Lean : `counting_pair_hasDerivAt` et `countingModulation_over_background`. La primitive `F` de `e^w/w` y est une hypothèse explicite, car
`Ei` est absente de Mathlib.

**Points remarquables**
- Contacts de phase : `C_k = exp((φ + kπ)/T)`, avec `φ = arctan(T/β)`. On en tire `T = π/log(C_{k+1}/C_k)` et
  `β = T cot(T log C_k − kπ)`.
- Extrema : `D_k = exp((π/2 + kπ)/T)`. Ils sont aveugles à `β` (`modulationExtremum_eq_of_height`).
- Décalage entre extremum et contact : `δ = log D_k − log C_k = arctan(β/T)/T`. On en tire `β = T tan(Tδ)`
  (`radial_of_extremum_offset`).
- Intersections avec l'axe `li` : `Re Ei(ρ log X_k) = 0`. Elles ne sont lues que numériquement et se distinguent de `C_k` d'environ un
  demi-pas.

**Facteur radial**
- `log λ = δ_ON − δ`, avec `δ_ON = arctan(1/(2T))/T` (`log_radialFactor_eq_offset`).
- `λ = 1 ⟺ β = 1/2` : c'est une caractérisation.

## 2. Résultats nouveaux (Lean, `Terminal/ContactSensitivity.lean`, axiomes standard)

1. **Accroissements de `arctan`.** Pour `0 ≤ a ≤ b ≤ B` : `(b − a)/(1 + B²) ≤ arctan b − arctan a ≤ b − a`.
2. **Sensibilité du décalage.** Pour `0 ≤ β ≤ β' ≤ B` : `(β' − β)/(T² + B²) ≤ δ(β') − δ(β) ≤ (β' − β)/T²`. Le décalage `δ(·, T)` est
   strictement croissant, donc `β` est identifiable à `T` donné, **à précision infinie**.
3. **Taille du facteur radial.**
   - Sous la ligne : `(1/2 − β)/(T² + 1/4) ≤ log λ ≤ (1/2 − β)/T²`.
   - Au-dessus : `(β − 1/2)/(T² + 1) ≤ −log λ ≤ (β − 1/2)/T²`.
   - Dans tous les cas : `|log λ| ≤ |β − 1/2|/T²`.
4. **Identifiabilité à précision `ε`.**
   - Une lecture du décalage sépare `β < 1/2` de la ligne dès que `2ε < (1/2 − β)/(T² + 1/4)` (`offset_reading_separates`).
   - Elle ne la sépare pas dès que `(1/2 − β)/T² ≤ 2ε` : une même lecture est alors compatible avec les deux (`offset_reading_blind`).
   - La précision nécessaire est donc d'ordre `d/T²`, et elle décroît comme `T⁻²`.
5. **Contre-modèle du système réduit.**
   - Le système réduit réunit :
     - la fenêtre de phase `arctan 2T ≤ φ < arctan 2T + 1/(2T)` ;
     - `0 ≤ log λ < 1/(2T²)` ;
     - le décalage au plus égal à celui de la ligne ;
     - l'enveloppe `x^{β−1/2} ≤ 1` sur `x ≥ 1`.
   - Ce système est satisfait par toute `β ∈ ]0, 1/2]` (`reducedContactSystem_of_low`). Il ne fixe donc pas `λ`
     (`reducedContactSystem_not_identifying`).
   - Ces obligations sont celles que le contexte du but fournit sur l'arrivée.

## 3. Ce que montre le champ collectif (numérique, E207)

**Le collectif rend les contacts illisibles à la précision utile.**
- La précision nécessaire pour séparer `d = 0,1` au premier zéro est `≈ 5·10⁻⁴` en logarithme. Elle décroît comme `T⁻²`.
- La localisation des contacts individuels dans le champ collectif est de l'ordre du dixième de pas (`0,1·π/T ≈ 2·10⁻²`), et même là le
  taux de détection (40/49) n'est que modestement au-dessus du témoin (29/49).
- La restitution aveugle donne `β̂ = 0,497`, `0,504`, `0,501`. C'est compatible avec `1/2`, et aussi avec tout `β` dans `[0,45 ; 0,53]`
  dès que l'on tolère un complément 1 % plus grand que celui observé.
- Le complément n'a aucune borne démontrée dans le canal `J`. Dans le canal `ψ`, il n'est borné qu'à l'exposant 1.

**Les paires substituées sont absorbées.**
- Un double ON et une paire `1/2 ± d` ont le même comptage. Ils ne diffèrent que par la courbure paire en `d`.
- La substitution d'une paire à un zéro simple est absorbée par un complément redéfini. Ce complément reproduit `J₀` exactement et ne
  viole aucune borne disponible.
- Seule une borne d'exposant `< 1/2 + d` l'exclurait. C'est la bande sans zéro du miroir.

## 4. Tentative de clôture (phase 7)

**But.** `⊢ radialFactor ⟨p.zLaterMember, hL⟩ = 1` (`DemonstrationChain.lean:398`), avec en contexte `hBelow : β_l < 1/2`.

**Dépendances.**
- La conclusion `riemannHypothesis_terminal` passe par `canonical_all_onLine`, puis `conservation_law`, puis
  `radial_conservation_anchored` ; ce dernier n'est pas fermé.
- `hLambda : 1 < λ_l` est dérivé de `hBelow` par `radialFactor_gt_one_iff`.
- `hContactGeometry` donne `log λ_l ≥ (1/2 − β_l)/(T_l² + 1/4) > 0`, ce qui est compatible avec `hLambda`.

**Quantité indépendante nécessaire.** Une borne supérieure `log λ_l ≤ 0`, c'est-à-dire une lecture du décalage de l'arrivée tirée d'un
objet qui ne contient pas l'arrivée, à précision `< (1/2 − β_l)/(2(T_l² + 1/4))`.

**Borne manquante.** Pour lire ce décalage dans le champ collectif, il faut que le complément (tous les autres zéros) soit plus petit
que la contribution de l'arrivée dans la bande de fréquence `T_l`, sur une longueur `≳ T_l²/d` en logarithme. Une contribution
hors-ligne a une amplitude `x^{1−β_l}` (son miroir). L'exclure exige une borne du complément d'exposant `< 1 − β_l`. Par
`prime_blocks_iff_future_zero_free` (compilé), c'est une bande sans zéro au-dessus de `T_l` : de même nature que RH.

**Transport manquant.** Il n'existe dans Lean aucune formule explicite du canal `J`, et `Ei` est absente. Les identités de contact sont
démontrées terme par terme ; elles ne passent pas à la somme.

**Pourquoi E202–E207 ne suffisent pas.**
- Toutes les obligations de contact, d'écart, de cellule et de grammaire acquises sont vraies pour toute `β ∈ ]0, 1/2]`. Le contre-modèle
  Lean le démontre pour le système des contacts.
- Les lectures collectives ne restituent `β` qu'à la précision que le complément permet. Cette précision n'est bornée par aucun
  théorème.

**Statut de la condition manquante.** Elle est équivalente à une bande sans zéro au-dessus de la hauteur d'arrivée. Elle suppose donc
une propriété non démontrée de ζ, de la nature de RH.

**Verdict : `RH_FOUND=FALSE`.** Première implication non prouvée : historique ON ∧ passage qui monte ⟹ `λ_l = 1`.
