# Pré-enregistrement E519 : la limite locale à nous, échelon L2 (2026-12-05)

Écrit avant compilation. Dépôt privé, `main` `6cf5f36a`. Suite d'E518 (L0 et L1 obtenus, L2 non obtenu).
Mêmes règles : aucun théorème du paquet externe (Levent Alpöge avec Claude), ses définitions seulement ;
Mathlib et nos modules ; pas de `sorry`, d'axiome, de sortie fabriquée ; essais libres.

## Constat nouveau

Notre port `RHV6Fresh/PNTPort` contient, sans `sorry` : `WienerIkeharaTheorem'` (`Wiener.lean:2130`),
`WeakPNT''`, et le théorème des nombres premiers en progression arithmétique `chebyshev_asymptotic_pnt`
(`Consequences.lean:2247`). E518 n'a utilisé que `WeakPNT''`.

## Cibles

| Module | Cible |
|---|---|
| `Bridge/StepBT1.lean` | (c) pour `M` général : `lambdaSum d M 1 x → 1/φ(M)`, par le théorème en progression de notre port (classes modulo `M·d`, le caractère non principal se moyenne à zéro), ou par Wiener–Ikehara sur le poids `λ ≥ 0` |
| `Bridge/StepBT2.lean` | (a) : `Σ_{k ≤ x} Λ(k)/k − log x` converge (limite non identifiée), à partir de `ψ(x) ~ x` de notre port ; voie libre (Axer / `Σ μ(n)/n`, ou taubérien sur une série adaptée) |
| `Bridge/StepBT3.lean` | (b) : `Σ_{a ≤ N} ψ(a)Λ(a)/a` converge pour tout caractère de Dirichlet non principal `ψ` (d'abord `χ_K`), limite non identifiée |
| `Bridge/StepBT4.lean` | Assemblage et constante : sous (a), (b), (c), `primeError d M x` a une limite finie `ℓ` ; énoncé au raccord `Tendsto (fun n ↦ primeError … (meetingScale n)) atTop (𝓝 ℓ)` ; puis identification `ℓ = 0` si la constante `Re logDerivMean d M 1` est redémontrée à partir de `entireL` |

## Règles de lecture

* L2 = existence d'une limite finie de `primeError` le long des raccords (et `ℓ = 0` si l'identification
  aboutit). C'est plus fort que L1 et toujours plus faible que le plafond d'Alpöge : aucune vitesse, aucun
  exposant négatif, aucun porteur OFF exclu.
* Chaque module rend ce qu'il obtient et, sinon, l'énoncé Lean exact qui manque. BT4 peut rester conditionnel :
  il le dit alors dans son énoncé (hypothèses explicites), jamais par `sorry`.
* L'hypothèse de Riemann n'est pas démontrée par ce travail. La preuve est de Levent Alpöge avec Claude.
