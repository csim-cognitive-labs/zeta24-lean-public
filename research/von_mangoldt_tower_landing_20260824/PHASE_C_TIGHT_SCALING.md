# Phase C — paire OFF et contrôle double-ON

Avec le facteur commun `K=log(p) p^(-m/2) exp(-i m γ log p)` et `x=m d log p`,

```text
A_direct    = K exp(-x)
A_reflected = K exp(+x)
A_OFF       = 2 K cosh(x)
A_ON,double = 2 K
A_OFF/A_ON  = cosh(x).
```

La comparaison conserve les deux supports distincts dans le cas OFF. Les 1 512 évaluations brutes
sont dans `PHASE_C_TIGHT_SCALING.csv`.

| Régime | ratio centré réfléchi/direct | excès relatif | différence absolue |
|---|---:|---:|---:|
| C1, `d` fixé, `m→∞` | `p^(2md)` | `cosh(md log p)-1` | facteur `p^(-m/2)` présent; le comportement dépend de `1/2-|d|` |
| C2, `m` fixé, `d→0` | `1` | `0` quadratiquement | `0` |
| C3, `d=c/m` | `p^(2c)` | `cosh(c log p)-1` | tend vers `0` comme `p^(-m/2)` |
| C4, `d=c/(m log p)` | `exp(2c)` | `cosh(c)-1` | tend vers `0` comme `p^(-m/2)` |

Pour toute bande `0<Re(ρ)<1`, les deux modules complets décroissent exponentiellement en `m` :
`|A_ρ|=log(p)p^{-m Re(ρ)}`. Les régimes C3/C4 montrent donc exactement qu'une signature OFF
peut rester non triviale relativement tandis que toute différence absolue disparaît.

Verdict : `TIGHT_SCALING_SURVIVES_RELATIVELY=true`; ce fait n'est pas une contradiction.
