/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV3Lean.Objects.TrueZero
import RHV3Lean.Objects.Passage
import RHV3Lean.Objects.FunctionalMirror
import RHV3Lean.Objects.MemberZeroSourceOccurrence
import RHV5Fresh.Zeta.TrueOffMirror

/-!
# Core/Zeta — API normative des zéros

Définitions et théorèmes sur les zéros triviaux, la hauteur, la position radiale,
les passages consécutifs, et l'occurrence première de chaque membre.

Aucun premier, aucune Tour. Les zéros constituent l'alphabet des passages OFF.

Noms exports de RHV3Lean :

- `TNonTrivialZetaZero` : zéro non trivial (β, T)
- `TUpperNonTrivialZetaZero` : zéro non trivial de hauteur positive
- `rZeroHeight` : hauteur T du zéro
- `rZeroRadialPosition` : position radiale β du zéro
- `PZeroMemberPrecedes` : précédence entre deux zéros (ordre lexicographique hauteur/radiale)
- `PZeroMembersConsecutive` : deux zéros consécutifs (précédence + unicité)
- `nZeroSourceIndex` : ordinal unique du zéro (compte les zéros supérieurs strictement en dessous)
- `PIsOffCriticalLine` : zéro en position OFF (toute hauteur positive, radiale quelconque)
- `trueOffMirror` : miroir OFF (transposition β ↦ −β conservant T)
-/

namespace RHV5Fresh
open RHV3Lean

end RHV5Fresh
