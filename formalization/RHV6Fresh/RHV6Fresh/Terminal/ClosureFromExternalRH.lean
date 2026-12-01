import RHV6Fresh.Terminal.AmplitudeContact
import RHV6Fresh.Terminal.AmplitudeStableSynchronization
import RHV6Fresh.Terminal.ArithmeticReading
import RHV6Fresh.Terminal.ArithmeticRealization
import RHV6Fresh.Terminal.AstraSeparation
import RHV6Fresh.Terminal.AuthenticPassageProfile
import RHV6Fresh.Terminal.CarrierLocalReading
import RHV6Fresh.Terminal.CarrierSelection
import RHV6Fresh.Terminal.ClosureRoutes
import RHV6Fresh.Terminal.CollectiveContactRigidity
import RHV6Fresh.Terminal.ConstantAmplitudeNeed
import RHV6Fresh.Terminal.ConstraintPacket
import RHV6Fresh.Terminal.CoupleLock
import RHV6Fresh.Terminal.DemonstrationChain
import RHV6Fresh.Terminal.DoubleRigidity
import RHV6Fresh.Terminal.EngagedAllConstraints
import RHV6Fresh.Terminal.EngagedClosureVerdict
import RHV6Fresh.Terminal.EngagedNoTranslation
import RHV6Fresh.Terminal.EntryPositionArrow
import RHV6Fresh.Terminal.EscapeFinancing
import RHV6Fresh.Terminal.ExactMeetingAudit
import RHV6Fresh.Terminal.FirstArrivalsAnchor
import RHV6Fresh.Terminal.FirstGainPremise
import RHV6Fresh.Terminal.FirstZeroField
import RHV6Fresh.Terminal.FixedExponentField
import RHV6Fresh.Terminal.FrequencyCascadeStability
import RHV6Fresh.Terminal.GapDemandStability
import RHV6Fresh.Terminal.GapTranslationInvariance
import RHV6Fresh.Terminal.GeneratedFrequency
import RHV6Fresh.Terminal.InversePrimeSpectral
import RHV6Fresh.Terminal.LocalPrimeGapSynchronization
import RHV6Fresh.Terminal.MirrorStrip
import RHV6Fresh.Terminal.NoRegimeChange
import RHV6Fresh.Terminal.OccupiedFrequency
import RHV6Fresh.Terminal.OccurrenceHeightComposition
import RHV6Fresh.Terminal.OffAmplificationAudit
import RHV6Fresh.Terminal.OffCarrier
import RHV6Fresh.Terminal.OnRegimeInduction
import RHV6Fresh.Terminal.PrimeCapsContactsBridge
import RHV6Fresh.Terminal.PrimeOnlyRadialRigidity
import RHV6Fresh.Terminal.ReadingArithmetic
import RHV6Fresh.Terminal.RegimeChange
import RHV6Fresh.Terminal.RegimeTrigger
import RHV6Fresh.Terminal.RemainderExponent
import RHV6Fresh.Terminal.RiemannHypothesisDefinition
import RHV6Fresh.Terminal.SpectralUniqueness
import RHV6Fresh.Terminal.SummitVertical
import RHV6Fresh.Terminal.SymmetricWinding
import RHV6Fresh.Terminal.SynchronizationMatrix
import RHV6Fresh.Terminal.TowerHierarchy
import RHV6Fresh.Terminal.TwoRaccordReadingTransport
import RHV6Fresh.Terminal.UniformVariationBridge
import RHV6Fresh.Terminal.WholeWindingObligation
import Lean.Elab.Command

/-!
# Corollaires de nos équivalences sous l'argument `RiemannHypothesis` (E478, H3), module ISOLÉ

La preuve de RH utilisée en aval (H4) est celle de **Levent Alpöge, avec Claude** (20 novembre 2026,
version courte https://github.com/lsernau/grh-lean, Apache 2.0). Elle n'est pas notre travail et n'est
pas importée ici. Chaque corollaire prend `h : RiemannHypothesis` en argument explicite.

La commande `close_equivalences` parcourt l'environnement : pour chaque théorème de `RHV6Fresh`
dont la conclusion est `A ↔ RiemannHypothesis` ou `RiemannHypothesis ↔ A`, elle ajoute au noyau
`RHClosure.<nom> : RiemannHypothesis → ∀ paramètres, A`.
-/

open Lean Meta Elab Command

namespace RHClosureTool

/-- Ajoute et vérifie par le noyau un corollaire pour chaque équivalence avec RH. -/
elab "close_equivalences" : command => liftTermElabM do
  let env ← getEnv
  let rh := mkConst ``RiemannHypothesis
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    let .thmInfo _ := ci | continue
    let some idx := env.getModuleIdxFor? n | continue
    unless (`RHV6Fresh).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    if n.isInternalDetail then continue
    let found ← forallTelescope ci.type fun _ body =>
      pure <| match body.iff? with
        | some (a, b) => a == rh || b == rh
        | none => false
    if found then names := names.push n
  names := names.qsort (fun a b => a.toString < b.toString)
  for n in names do
    let ci ← getConstInfo n
    let lvls := ci.levelParams.map mkLevelParam
    let proof ← withLocalDeclD `h rh fun h =>
      forallTelescope ci.type fun xs body => do
        let some (_, b) := body.iff? | throwError "pas une équivalence : {n}"
        let iffProof := mkAppN (mkConst n lvls) xs
        let p ← if b == rh then mkAppM ``Iff.mpr #[iffProof, h]
                else mkAppM ``Iff.mp #[iffProof, h]
        mkLambdaFVars (#[h] ++ xs) p
    let type ← inferType proof
    let new := `RHClosure ++ n
    addDecl <| .thmDecl { name := new, levelParams := ci.levelParams, type, value := proof }
    let axs ← collectAxioms new
    logInfo m!"{new} : {type}\n  axiomes : {axs}"
  logInfo m!"TOTAL : {names.size} corollaires ajoutés"

end RHClosureTool

close_equivalences
