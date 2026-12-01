# E209 — Invariants du passage entre zéros ON consécutifs

Script : `../e209_regime_transport.py` (≈ 2,5 min ; lit la grille de Hardy d'E208 `e208_zgrid.npz` ; 300 zéros publiés d'Odlyzko,
4999 passages pour les invariants de hauteur seule). Résultats : `e209_output.md` (8 PASS, 0 FAIL), `e209_passages_1_300.csv`
(une ligne par passage : hauteurs, écart, ΔN, ΔN₀ par signes, points de la fibre, multiplicité numérique, miroir, Δθ/π, ΔS, intervalle
de Gram, premiers `p_e`, `p_l`, écart et classe mod 6, pas, phases, contacts `C₁`, extrema `D₁`, emboîtement, décalage
extremum–contact), `e209_metrics.json`. Lean : `RHV6Fresh/Terminal/OnRegimeInduction.lean` (voir `../e208_e211_rapport_mathematique.md`).

Trois statuts, jamais mélangés : THÉORÈME (Lean, toute position radiale), OBSERVATION (mesure sur 299 ou 999 passages), FAUX EN
GÉNÉRAL (connu ou mesuré).

## Figure A — phase, argument, grammaire par passage

![phase, argument, grammaire](e209_figA_phase_argument_grammaire.png)

- Haut gauche : `Δθ/π` entre deux zéros consécutifs (moyenne 0,9985, écart-type 0,367) ; `|Δθ/π − 1| > 1/2` sur 48/299 passages.
- Haut droite : gros plan sur les passages vers les rangs 2–12 avec l'écart de premiers `g` de l'événement.
- Bas gauche : `ΔS = ΔN − Δθ/π` ; `|ΔS| < 1` sur 299/299 (observation).
- Bas droite : `ΔS` par classe mod 6 de l'événement premier : corrélation −0,12 (classe / `Δθ/π` : 0,12). La grammaire n'ordonne pas
  le passage.

## Figure B — géométrie des Tours (toute position radiale)

![contacts des Tours](e209_figB_contacts_tours.png)

- Gauche : contacts de ligne `C_k = exp((arctan 2T + kπ)/T)` et extrema `D_k = exp((π/2 + kπ)/T)` (aveugles à `β`) par rang, `k = 0..3`,
  décroissants et emboîtés : THÉORÈME (`windingContact_strictAnti_height`, `authentic_contacts`).
- Droite : rapport des pas `(π/T_{n+1})/(π/T_n) < 1` sur 299/299 : THÉORÈME (contraction du pas, `vertical_iff_pitch_contracts`).

## Figure C — comptage, signes, écarts

![comptage et écarts](e209_figC_comptage_ecarts.png)

- Gauche : `ΔN₀` lu par les changements de signe de `Z` dans `]T_n, T_{n+1}]` : 1 sur 299/299 ; `ΔN = 1` partout (hauteurs distinctes).
- Milieu : écarts `T_{n+1} − T_n` (minimum 0,043 sur 4999 passages : un point par hauteur, numériquement).
- Droite : `Δθ/π` contre l'écart.

## Relations testées (définies sans `β = 1/2`)

| Relation | Résultat | Statut |
|---|---|---|
| R1 `ΔN = ΔN₀(signes) = 1` | 299/299 | OBSERVATION ; ⟺ « arrivée ON, simple, seule à sa hauteur » (`count_step_iff_on_unique_simple`) : quantifiée, c'est RH et plus |
| R2 `Δθ/π ∈ ]0, 2[` | 299/299, mais violée sur 999 passages (min 0,138, max 2,202) | FAUX EN GÉNÉRAL (irrégularités de Gram) |
| R3 `|ΔS| < 1` | 299/299 (max 0,993) | OBSERVATION ; `S` non bornée (Selberg) : pas une loi |
| R4 pas contracté, contacts emboîtés `k ≥ 1` | 299/299 | THÉORÈME, aveugle à `β` |
| R5 rang + 1, premier partagé | par construction | THÉORÈME (`M^Z = M`, `EV + 1`), aveugle à `β` |
| R6 classe mod 6 contre `Δθ/π`, `ΔS` | corrélations 0,12 / −0,12 | OBSERVATION : décorrélé |

Décalage extremum–contact `log(D₁/C₁) = (π/2 − arctan 2T)/T` : 2,5e−3 à `T₁`, 2e−6 à `T₃₀₀` ; pour `β ≠ 1/2` il vaut `arctan(β/T)/T`
et sa lecture exige une précision `ε < (1/2 − β)/(2(T² + 1/4))` (E207, `offset_reading_separates`) : aucune lecture indépendante des
zéros ne l'atteint.

## Ce qui est établi

- Les relations démontrées (R4, R5) sont vraies pour toute position radiale : elles ne peuvent pas porter la conservation.
- Les relations définies sans `β` et vraies sur la plage (R1, R2, R3) ne sont pas des lois : R1 est la conclusion elle-même
  (avec simplicité), R2 est violée dès 999 passages, R3 est fausse à l'infini.
- Aucune relation candidate n'est à la fois définie sans la conclusion ON et globalement démontrable indépendamment de RH.
- Pourquoi `N` et `N₀` restent égaux entre `T₁` et `T₂` : `N(22) − N(15) = 1` (Lean) et une rupture coûterait deux
  (`lowCount_eq_zero_of_count_step`) : un comptage certifié de plus, pas un mécanisme de transport.
