# E344 — l'opérateur grammatical 𝓛_G et la borne B_G, premiers seuls (2026-10-19)

Objet (fermeture proposée en 30 lignes, lignes 15–27) : construire `𝓛_G` depuis les transitions et les raccords,
sans `β_l`, `T_l` ni RH ; poser `D_G = 𝓛_G(Q)` ; chercher la borne `B_G` de `D_G` le long des translations.

- `e344_grammar_operator.py X_MAX` (premiers seuls dans le producteur ; `python3 -E`) ; sorties `out/` :
  `results.json` (PASS / FAIL / MESURE), `d_g_summary.json` (`D_G` par signal × fréquence × fenêtre × poids, pentes
  par bloc), `validation.json` (zéros certifiés E176 et table publiée, validation seulement), `stdout_1e7.txt`.
- Définitions = celles de `RHV6Fresh/Terminal/GrammarOperator.lean` : `s(u) = smoothedRemainder(e^u)/e^{u/2}` ;
  `Q(a, L, T) = ∫_a^{a+L} s e^{−iTu}` ; `𝓛_G[f](a) = Σ_{j<m} w(classe_j) [f(a + L_j) − 2f(a) + f(a − L_j)]`,
  `L_j = log(p_{r₀+j+1}/p_{r₀+j})`, classe = écart mod 6 ; poids « uniforme », « maintien », « changements ».
- Fenêtres d'E343 : 36 écarts consécutifs depuis 11, 29, 53, 101, 211 ; `L = 3` en `u` ; fréquences = les six
  premières engendrées par E343 (`lt_1e5`, premiers seuls) ; `X_MAX = 10⁷`, `a ∈ [2,9 ; 12,6]`.
- Témoin étiqueté `W_δ = ζ(s−δ)ζ(s+δ)` (`δ = 0,1 ; 0,25`) : contrôle de sensibilité de l'opérateur, jamais un énoncé
  sur zêta ; paire synthétique à la première hauteur certifiée : contrôle de sensibilité seulement.

## Résultats (X = 10⁷, 6 PASS, 0 FAIL, 19 mesures)

| Mesure | Valeur |
|---|---|
| Symbole `σ_G(δ)` (fenêtre 11, uniforme) | `3,5·10⁻⁵` (δ = 0,01), `3,5·10⁻³` (0,1), `2,2·10⁻²` (0,25) ; nul en δ = 0 ; ≥ plancher par classes sur toutes fenêtres |
| `a^{(A)}` = pente de `log RMS D_G` en `a`, ζ (24 combinaisons) | min −0,0046, max 0,0057, médiane 0,0010 |
| même pente, témoin δ = 0,1 / 0,25 | médianes 0,033 / 0,229 (paire synthétique δ = 0,1 : 0,070 ; horizon fini) |
| `a^{(B)}` = `β̂ − 1/2` d'E343 (six fréquences) | entre −0,0057 et +0,0049 |
| `RMS D_G` ζ (fenêtre 11, uniforme) | 0,023 à 0,028 ; max 0,061 ; RMS de Q 0,003 à 0,015 |
| pente de `log RMS Q` ζ | 0,0005 (borne acquise de l'exposant 1 : 0,5) |
| identité `D_G = 𝓛_G(modes) + 𝓛_G(complément)` | `≤ 1,5·10⁻¹⁴` (N = 3, 300, 5000 zéros publiés) |
| annulation d'un mode ON à sa fréquence | `1,8·10⁻¹⁵` |
| part du complément de `D_G` après 300 / 5000 modes ON | RMS `1,5·10⁻⁴` contre `D_G` `2,7·10⁻²` ; pente −0,3 / −1,0 |

Lecture : sur ζ, `D_G` est porté par les modes ON aux AUTRES fréquences (fuite de fenêtre, bornée par théorème,
`onLine_finset_projection_norm_le`) ; la paire à la fréquence propre est annulée exactement ; le complément après les
zéros publiés est deux cents fois plus petit et décroît. `B_G` est OBSERVÉE (`|D_G| ≤ 0,07` sur quatre décades) ; les
deux estimations non circulaires de `β − 1/2` sont nulles à `6·10⁻³` près ; le témoin est séparé (pente ≈ δ).

Portée : mesure finie. `B_G` n'est pas dérivée des écarts (la pente nulle de `D_G` est ce que la grammaire devrait
imposer, elle n'est que constatée) ; la partie du complément hors de toute famille finie (zéros au-dessus de l'arrivée)
n'est bornée par aucun théorème ; une borne uniforme de `D_G` sur tout `a` équivaut, par le découpage, à la borne
de la paire plus celle du complément infini.

## Suite (2026-10-19) : la borne du complément infini, `Terminal/GrammarTailBound.lean`

Borne démontrée (exposant 1, toute position radiale) : `‖𝓛_G(queue)(a)‖ ≤ 4 Σ|w| · budget(H) · e^{(a+Λ+L)/2} · L` ; borne uniforme
⟺ tout zéro au-dessus de `H` en ligne (caractérisation). Le complément mesuré ici après 5000 zéros est la queue au-dessus de
`T_5000`, conforme à `budget(H)` décroissant ; aucune borne uniforme en `a` n'en découle.
