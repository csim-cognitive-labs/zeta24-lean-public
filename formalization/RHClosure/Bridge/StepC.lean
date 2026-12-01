import Main
import RHV6Fresh.Terminal.ClosureFromExternalRH

/-!
# H4c : tous les corollaires, sans l'argument `RiemannHypothesis`

`riemannHypothesis` est le théorème de **Levent Alpöge, avec Claude** (paquet externe `GRH`, Apache 2.0).
`ClosureFromExternalRH` ajoute `RHClosure.<nom> : RiemannHypothesis → …` pour chacune de nos équivalences.
Cette commande applique la preuve externe à chacun et ajoute au noyau `RHFermeture.<nom>`.
Les autres hypothèses d'une équivalence restent des arguments : ces énoncés-là demeurent conditionnels.
-/

open Lean Meta Elab Command

/-- Décharge l'argument `RiemannHypothesis` de chaque corollaire par la preuve externe. -/
elab "discharge_with_external_proof" : command => liftTermElabM do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let .thmInfo _ := ci then
      if (`RHClosure).isPrefixOf n && !n.isInternalDetail then
        if let .forallE _ d _ _ := ci.type then
          if d == mkConst ``RiemannHypothesis then names := names.push n
  names := names.qsort (fun a b => a.toString < b.toString)
  let mut closed : Nat := 0
  for n in names do
    let ci ← getConstInfo n
    let lvls := ci.levelParams.map mkLevelParam
    let value := mkApp (mkConst n lvls) (mkConst ``_root_.riemannHypothesis)
    let type ← instantiateForall ci.type #[mkConst ``_root_.riemannHypothesis]
    let new := n.replacePrefix `RHClosure `RHFermeture
    addDecl <| .thmDecl { name := new, levelParams := ci.levelParams, type, value }
    closed := closed + 1
    let axs ← collectAxioms new
    logInfo m!"{new} : {type}\n  axiomes : {axs}"
  logInfo m!"TOTAL : {closed} énoncés déchargés de l'argument RiemannHypothesis"

discharge_with_external_proof
