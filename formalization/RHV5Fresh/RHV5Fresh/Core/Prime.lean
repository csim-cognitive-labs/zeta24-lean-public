/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV3Lean.Objects.PrimeGapGrammar
import RHV3Lean.Objects.CountingRigidity
import RHV3Lean.Objects.VonMangoldtChebyshev

/-!
# Core/Prime — API normative de l'histoire première

Définitions et théorèmes sur les premiers, leur écart, leur comptage, et les fonctions
analytiques classiques (ψ de Chebyshev, poids de von Mangoldt).

Aucun zéro, aucune Tour. Les premiers constituent l'alphabet des barreaux de calcul.

Noms exports de RHV3Lean :

- `Nat.Prime` : prédicat primaire de Lean standard
- `Nat.primeCounting` : fonction π(x), compte les premiers ≤ x
- `fnPrimeAtRank` : n-ème premier (1-indexé)
- `fnPrimeSuccessor` : successeur premier du premier à rang donné
- `nPrimeGap` : écart entre premiers consécutifs
- `nEdgePrimeRank` : rang du premier ≤ x (floor de π)
- `Chebyshev.psi` : fonction ψ(x) = Σ_{n≤x} Λ(n)
- `rVonMangoldtWeight` : poids λ de von Mangoldt
-/

namespace RHV5Fresh
open RHV3Lean

end RHV5Fresh
