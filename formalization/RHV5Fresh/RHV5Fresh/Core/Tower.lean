/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.StateAddress
import RHV5Fresh.Tower.TowerTravel
import RHV5Fresh.Tower.SelectedState

/-!
# Core/Tower — Tour intrinsèque : phase, incidences, contacts, états à adresse explicite, voyage

Module de façade donnant accès à l'API prime-libre de la Tour d'un zéro non trivial.

Importations :
- `RHV5Fresh.Tower.StateAddress` — adresse interne d'un état authentique
- `RHV5Fresh.Tower.TowerTravel` — voyage logarithmique entre barreaux
- `RHV5Fresh.Tower.SelectedState` — sélection canonique de cellule par l'ancre M9

**Note sur historique importation** : SelectedState.lean importe `RHV5Fresh.Global.M9Port`
pour le premier, mais seules les déclarations de l'API Tower (trueTowerOf, towerStateAt,
stateAddress, contactMinusAt, contactPlusAt) sont visibles ici et sont indépendantes du premier.

Aucun premier. Les Tours constituent la géométrie intrinsèque de tout vrai zéro.
Deux Tours de même hauteur ont un décalage de phase borné par π/2 (géométrie OFF).
-/

namespace RHV5Fresh
open RHV3Lean

end RHV5Fresh
