# Pré-enregistrement E518 : une limite locale à nous, plus faible, sans le code d'Alpöge (2026-12-05)

Écrit avant compilation. Dépôt privé, `main` `271446f0`. Même paquet, même Lean, même Mathlib.

## Motif

Ordre de l'auteur : « Cela doit être notre démonstration indépendante que le local possède une limite. Elle
n'est pas forcément la même que celle du global mais elle existe forcément. » E509–E517 ont cherché la **même**
limite que celle d'Alpöge (exposant `8ε − 1/2`) en redescendant sa preuve : après cinq couches la fermeture
porte encore 30 069 de ses théorèmes. E518 cherche une limite **différente**, démontrée sans aucun de ses
théorèmes, sur la même quantité et au même endroit.

Quantité (définition du paquet externe, gardée) :
`primeError d M x = Σ_{ν ≤ x} λ(ν)(1/ν − 1/x) − log x / φ(M) − Re logDerivMean d M 1`, avec
`λ(ν) = Λ(ν)(1 − χ_K(ν))` si `ν ≡ 1 mod M`, `0` sinon.
Lieu : `x = p_{K.n+1}`, premier du raccord sortant d'un porteur OFF `K : RHV6Fresh.OffCarrier`, paramètres
`classParameters q d hd`.

## Échelle, écrite d'avance

| Échelon | Énoncé au raccord | Moyens permis | Module |
|---|---|---|---|
| L0 | `∃ C > 0, ∀ K, primeError … p ≤ C · (1 + log p)` ; corollaire : pour tout `θ > 0`, `∃ C > 0, ∀ K, primeError … p ≤ C · p ^ θ` | Mathlib, Tchebychev / Mertens élémentaire | `Bridge/StepBS1.lean` |
| L1 | `∃ C > 0, ∀ K, primeError … p ≤ C` (exposant 0) | Mathlib ; Mertens dans la classe avec caractère (non-annulation de `L(1,χ)`) | `Bridge/StepBS2.lean` |
| L2 | `primeError … p_{K.n+1}` tend vers une limite finie le long des raccords, ou borne `o(1)` après identification de la constante | Mathlib, notre port du théorème des nombres premiers (`RHV6Fresh/PNTPort`), progression arithmétique | `Bridge/StepBS3.lean` |

Contrôles pour chaque échelon obtenu : `assert_avoids` contre `star_inequality`, `exists_data`,
`eventually_primeError_le_rpow`, `New.grh`, `riemannHypothesis` ; `audit_external` (cible : uniquement les
théorèmes engendrés par les définitions `primeError`, `lambdaClass`, `lambdaSum`, `logDerivMean`, `entireL`,
`chiK`, `quadTwist`, `classParameters`, liste rendue) ; `#print axioms`.

## Règles de lecture

* L0, L1, L2 sont **plus faibles** que le plafond d'Alpöge (exposant `8ε − 1/2 < 0`). Aucun ne donne
  l'hypothèse de Riemann ni n'exclut un porteur OFF. Ils établissent seulement que la quantité au raccord est
  plafonnée, par une démonstration à nous.
* Le plafond d'exposant strictement inférieur à `1/2 − 1`… jusqu'à `8ε − 1/2` reste celui d'Alpöge ; sa
  redémonstration indépendante équivaut à redémontrer son théorème.
* Un échelon non obtenu est rendu « non obtenu » avec ce qui bloque. Pas de `sorry`, pas d'axiome, pas de
  sortie fabriquée. Essais libres (ordre de l'auteur).
* L'hypothèse de Riemann n'est pas démontrée par ce travail. La preuve est de Levent Alpöge avec Claude.
