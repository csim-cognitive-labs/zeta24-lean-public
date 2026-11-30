# E219 — signature d'un zéro sur tous les écarts de premiers

Script : `../e219_prime_gap_zero_dna.py` (8 s). Sorties :
- `e219_output.md` : 19 PASS, 0 FAIL ;
- `e219_valeurs_signees_zeros_1_3.csv` : toutes les valeurs signées sur les 9591 écarts `≤ 10⁵`. Colonnes : Re, Im, module et
  phase, pour ON zéros 1–3 et pour les profils hyp `1/2 ± 0,1` et `1/2 ± 0,01` à la hauteur `T_1`, plus le rapport à la première
  Tour et le rapport à l'écart voisin ;
- `e219_matrice_on_300x_ecarts_2e4.npz` : matrice brute, 300 zéros ON × écarts `≤ 2·10⁴`. Le script régénère la matrice
  complète sous `10⁵` ;
- `e219_familles_patterns.csv`, `e219_erreur_approximation.csv`, `e219_decalage_radial.csv`, `e219_metrics.json`.

## Objet et identités (Lean, `Terminal/GlobalGapSignature.lean`)

`Δ_{ρ,n} = u_ρ(p_{n+1}) − u_ρ(p_n) = (p_{n+1}^ρ − p_n^ρ)/ρ = ∫_{p_n}^{p_{n+1}} t^{ρ−1} dt`, et pour tout exposant `s` de
partie réelle `> 0` (vrai zéro ou profil hypothétique) :

| Identité | Énoncé | Théorème | Vérification |
|---|---|---|---|
| Intégrale | `Δ = ∫ t^{s−1}` | `signatureGap_eq_integral` | quadrature 40 chiffres, écart `3·10⁻³⁸` |
| Non-nullité | `Δ ≠ 0` pour tout écart | `signatureGap_ne_zero` | 324 signatures × 9591 écarts |
| Enveloppe | `‖Δ‖ ≤ (b^σ − a^σ)/σ` | `signatureGap_norm_le` | partout |
| Télescopage | `Σ_n Δ_n = u(p_N) − u(p_1)` | `gapVariation_telescope` | écart `10⁻¹¹` |
| Décalage radial | intégrande `× t^d`, `‖Δ_{s+d}‖ ≤ b^d·(enveloppe)` | `radial_shift_integrand`, `signatureGap_shift_norm_le` | partout |
| Vacuité | les trois obligations tiennent pour tout `s` | `gap_signature_constraint_vacuous` | — |

Approximation locale : `|Δ − g p^{ρ−1}| ≤ |ρ−1|·p^{β−2}·g²/2`, soit une erreur relative `≤ |ρ−1|·g/(2p)` (vérifiée sur tous
les écarts). Elle n'est pas uniforme en `T` : `|ρ|g/p < 0,1` sur 98 % des écarts pour le zéro 1, mais sur 45 % seulement pour le
zéro 300. Sur un écart où `T g/p` est petit, toutes les Tours ont la même enveloppe `g p^{β−1}`. La hiérarchie `1/|ρ|` ne
paraît que par le facteur sinc `|sin(y/2)/(y/2)|`, avec `y = T log(1 + g/p)`.

## Figures

![variations sur les écarts](e219_fig_ecarts_zero1.png)

![erreur de l'approximation](e219_fig_approximation.png)

![matrice zéros × écarts](e219_fig_matrice.png)

## Mesures (familles, patterns, méta-patterns)

- **Sommes signées par famille** (valeur de l'écart) et **par pattern** (`AA`, `AB`, `BA`, `BB`) : voir
  `e219_familles_patterns.csv`. Ce sont des sommes, sans aucune densité.
- **Profil décalé à hauteur identique.** Le rapport `|Δ_hyp|/|Δ_ON|` est compris dans `[p_n^d, p_{n+1}^d]` sur 99,8 à 100 % des
  écarts. Son écart médian à `p_n^d` vaut `1,07·10⁻⁵` pour `d = 0,1`. C'est une repondération, pas une incompatibilité.
- **Méta-patterns** (deux transitions) : la fraction de signes positifs de `Re(Δ_hyp − Δ_ON)` va de 0,47 à 0,51 selon le
  méta-pattern. Aucun ne fixe le signe.
- **Changement d'ordre.** Le membre hyp `+0,1` du zéro `n` dépasse, sur un écart, la variation de la première Tour dès l'écart
  d'indice 0, 3, 34 et 63 pour `n = 1, 10, 100, 300`. C'est une lecture d'enveloppe.

## Conclusions

- **Signature sur les écarts : identités DÉMONTRÉES.** Aucune ne contraint `β`.
- **Aucune incompatibilité exacte** entre un décalage radial et une transition de la grammaire :
  - chaque écart accepte toute partie réelle `> 0` ;
  - la lecture sur tous les écarts télescope : elle ne voit que les extrémités ;
  - le décalage repondère chaque écart par `t^d`.
- Une différence mesurée n'est pas une contradiction.

Limites : premiers `≤ 10⁵` ; profils hypothétiques ; la matrice publiée est tronquée à `2·10⁴` pour sa taille.
