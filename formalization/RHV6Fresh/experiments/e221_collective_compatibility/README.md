# E221 — responsabilité individuelle et compensation collective

Script : `../e221_collective_compatibility.py` (6 s ; lit `e220_contributions_par_ecart.csv` pour le niveau de troncature).

Sorties :
- `e221_output.md` (5 PASS, 0 FAIL) ;
- `e221_defauts.csv`, `e221_compensation_libre.csv`, `e221_horizons.csv` ;
- `e221_annulation_par_ecart.csv`, `e221_metrics.json`.

## Cadre

- Canal `J` d'E220, avec les mêmes données arithmétiques.
- Profils OFF **hypothétiques**, toujours en quartet : `1/2 ± d + iT` et leurs conjugués. Un quartet n'est jamais remplacé par un
  seul zéro.

Trois configurations :

| Configuration | Défaut |
|---|---|
| (I) insertion d'un quartet en `T* = (T_10 + T_11)/2` | `Δ_I = b_{+d} + b_{−d}` |
| (P) paire contre double ON en `T_10` (même comptage) | `Δ_P = b_{+d} + b_{−d} − 2b_ON` |
| (R) remplacement du zéro 10 par le quartet | `Δ_R = b_{+d} + b_{−d} − b_ON` |

## Résultats

**Parité.** `Δ_P` est d'ordre `d²` : le rapport entre `2d` et `d` vaut 4,005 en `x = 10³` et 4,013 en `x = 10⁵`. C'est la
parité d'E158 et d'E159 : le champ collectif perd le terme linéaire.

**Horizon de visibilité de (P).** C'est le point où l'enveloppe du défaut dépasse le RMS de troncature à 5000 zéros (0,357) :
`10^{7,7}` pour `d = 0,01`, `10^{5,2}` pour `0,05`, `10^{4,2}` pour `0,1`, `10^{2,8}` pour `0,25`.

**Compensation la plus généreuse.** On ajuste 300 coefficients réels libres par moindres carrés sur `[10³, 2·10⁴]`. Ces
coefficients sont des multiplicités non entières, donc plus de liberté que ζ n'en a.

| config | d | résidu relatif dans la fenêtre | hors fenêtre |
|---|---|---|---|
| I | 0,01 … 0,25 | 0,57 – 0,65 | 1,33 – 1,55 |
| R | 0,01 | 0,001 | 0,004 |
| R | 0,1 | 0,045 | 0,202 |
| R | 0,25 | 0,103 | 0,411 |

- L'insertion n'est pas compensée hors de la fenêtre.
- Le remplacement est presque entièrement absorbé, parce que la paire à la même hauteur est, à l'ordre `d²` près, un double ON.
  Sa partie d'ordre `d²` n'est pas transportée hors de la fenêtre et croît comme `x^{1/2}(d log x)²`.

**Annulations par écart.** Sur 300 zéros et 2999 écarts, `|Σ Δb_j| / Σ|Δb_j|` a pour médiane 0,043 (quantiles 10 % et 90 % :
0,009 et 0,111). La fraction de signes positifs a pour médiane 0,507. La somme collective se compense donc presque entièrement,
écart par écart.

![défauts et compensation](e221_fig_defauts_compensation.png)

## H1 / H2

- **H1** (défaut non compensable) **n'est démontré que relativement à la famille AUTHENTIQUE**. L'unicité de la limite, compilée
  (`insertTwo_not_reconstruct`, `no_representation_carries_intruder`), exclut une insertion dans une représentation complète. Elle
  n'exclut pas un membre OFF de ζ elle-même, car la famille authentique serait alors différente. La croissance de l'enveloppe seule
  ne démontre pas H1.
- **H2** (masquage) **reste possible sur toute fenêtre finie** :
  - par la parité `d²` ;
  - par l'horizon de visibilité ;
  - par la compensation libre, presque complète en configuration (R) sur la fenêtre.
- **Ce qui manque pour exclure la compensation** : une borne du complément `C_m`, indépendante des zéros, d'exposant `< β` du
  membre. C'est une bande sans zéro (`prime_blocks_iff_zero_free`), ⟺ RH quand elle est quantifiée sur tous les membres.

Limites : fenêtres finies ; coefficients libres plus généreux que ζ ; profils hypothétiques.
