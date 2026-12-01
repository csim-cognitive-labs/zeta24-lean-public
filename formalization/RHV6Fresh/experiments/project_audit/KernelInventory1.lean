/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.GapDemandStability
import RHV6Fresh.Terminal.SpectralWindowProjection
import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Lean in
run_cmd do
  let env ← getEnv
  for idx in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[idx]!
    if mod.toString.startsWith "RHV6Fresh." then
      for info in env.header.moduleData[idx]!.constants do
        if let .thmInfo _ := info then
          let name := info.name
          let axs ← Lean.collectAxioms name
          IO.println s!"AUDIT|{mod}|{name}|{axs}"
