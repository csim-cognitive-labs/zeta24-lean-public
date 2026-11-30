# E289 — du résultat numérique à l'énoncé analytique : formulation définitive de C126

## Formulation définitive (démontrée, canal lissé, toute position radiale)
Pour tout écart de deux premiers consécutifs `I_n = [p_n, p_{n+1}]`, avec `a = log p_n`, `b = log p_{n+1}` :

    R(p_{n+1}) − R(p_n) = Σ_{ρ ∈ zéros non triviaux} (−m_ρ/(ρ+1)) · ∫_a^b e^{ρt} dt,

`R(x) = Σ_{m<x} Λ(m)(1 − m/x) − fond`, somme absolument convergente sur tous les zéros (`localSynchronization`). Chaque terme est
isolable sans les autres (`smoothedLocalContribution`), additif sur les écarts adjacents (`countingGapTerm_add`,
`localArithmeticTarget_window`), et le résidu de toute troncature finie est la queue infinie (`localResidual_eq_tail`).
Rigidité : les contributions locales d'un point sur tous les écarts `[a, b]`, `b > a`, déterminent le point
(`local_contribution_rigidity`).

## Canal de comptage J (numérique)
La même loi, lue sur `J₀`, s'écrit `ΔJ₀_n = Δli_n + Σ_j C_{j,n} + R_n`, `C_{j,n} = −2 Re[Ei(ρ_j b) − Ei(ρ_j a)]`
(= `−2 Re countingGapTerm ρ_j a b`), `R_n = −∫_{p_n}^{p_{n+1}} dt/(t(t²−1) log t)`, convergence conditionnelle ordonnée par hauteur. La
formule explicite de `J` n'est PAS formalisée dans Lean ni dans Mathlib : E264–E267 la vérifient numériquement (300 puis 5000 zéros) ;
ce qui est démontré en Lean sur ce canal est la structure des contributions (définition, télescopage, enveloppe, dérivée, signe
marginal, facteur hyperbolique, rigidité), pas la loi de reconstruction elle-même.

## Ce qui passe du numérique à l'analytique
| Observation (E264–E288) | Énoncé analytique | Statut |
|---|---|---|
| somme sur les zéros = cible par écart, résidu décroissant en N | `localSynchronization`, `localResidual_eq_tail` | démontré (canal lissé) ; numérique (canal J) |
| additivité des contributions sur une fenêtre | `countingGapTerm_add`, `localArithmeticTarget_window` | démontré |
| enveloppe `∝ e^{βb}/a·(b−a)` | `countingGapTerm_norm_le` | démontré |
| signe de la contribution marginale = `cos(T log p)` | `marginal_contribution_re` | démontré |
| défaut d'une paire miroir hypothétique `∝ 2(cosh(dt)−1)` | `countingGapTerm_mirror_pair` | démontré |
| `(β, T)` restitué depuis les contributions d'un point | `local_contribution_rigidity` | démontré ; aveugle à `β` (`rigidity_identifies_any_radial`) |
| `(β, T)` restitué depuis le signal total à famille connue | `recovers_member` (unicité spectrale, déjà compilée) | démontré ; identifie, ne contraint pas |
| `(β, T)` depuis le signal total à famille inconnue sur fenêtre finie | aucune | FAUX en général (E244 T3, E269c) |
| lecture ON des contributions de l'arrivée | `LocalOnScale`, `localOnScale_iff` | caractérisation du but ; quantifiée ⟺ RH |

## Ce qui ne passe pas
Aucune observation ne devient un énoncé du type « contributions locales + reconstruction ⟹ β = 1/2 » : les trois maillons
démontrés valent pour toute partie réelle, le monde témoin `W_δ` satisfait la loi locale avec ses poids (E284), et la forme fermante
est équivalente au but.
