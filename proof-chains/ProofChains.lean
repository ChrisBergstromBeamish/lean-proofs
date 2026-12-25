import Chains.FrameGravity
import Chains.ParticleExterior
import Chains.ClosedSurface
import Chains.SourceInduction
import Chains.TaggedPosition
import Chains.LocalExchange
import Chains.Regional
import Chains.DarkMatter
import Chains.NavierStokesRadius
import Chains.PacketSupport
import Checks.Overlap
import Checks.Prediction
import Chains.Foundations
import Lean

/-!
Public entry points. Check the reviewed statements and the transitive axioms
of the main results, helper steps and separate normalization and prediction checks.

My original thought was, why are we trying to prove Navier–Stokes?
Why don't we just prove r?

So, why don't we make the radius itself the unit of measurement?

The simple idea and how we debugged it
https://github.com/ChrisBergstromBeamish/lean-proofs/blob/navier-stokes-radius-audit/proof-chains/Chains/NavierStokesRadius.md#the-simple-idea
-/

example : CombinedRequest.request := FrameGravity.updatedOverlap
example : TransportRequest.request := FrameTransport.update
example : VolumeRequest.request := FrameVolume.overlap
example : Probe.angularRequest := Probe.angular
example : Probe.exteriorRequest := Probe.exterior

example : Division.partitionRequest := Division.partition
example : Division.sourceRequest := Division.sources
example : ClosedSurface.regroupRequest := ClosedSurface.regroup
example : ClosedSurface.exchangeRequest := ClosedSurface.exchanges

example : Tagged.isolateRequest := Tagged.isolate
example : Tagged.positionRequest := Tagged.position
example : LocalReadout.recoveryRequest := LocalReadout.recover
example : LocalReadout.exchangeRequest := LocalReadout.exchange

example : UnitsClaim.request := UnitsCore.units_and_search
example : AuditClaim.request := AuditCore.full_reduction

example : RegionalWave.densityRequest := RegionalWave.localEnergy
example : RegionalWave.regionalRequest := RegionalWave.regionalAmount
example : PacketPlacement.supportRequest := PacketPlacement.energySupport

example : Foundations.dimensionRequest := Foundations.dimensions
example : Foundations.conjugateRequest := Foundations.conjugate
example : Foundations.balanceRequest := Foundations.balance
example : Foundations.readingRequest := Foundations.reading
example : Foundations.impulseRequest := Foundations.impulse
example : Foundations.pathsRequest := Foundations.paths
example : Foundations.harmonicRequest := Foundations.harmonic
example : Foundations.survivalRequest := Foundations.survival
example : Foundations.nodesRequest := Foundations.nodes
example : Foundations.exchangeRequest := Foundations.exchange

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for name in [``Foundations.dimensions, ``Foundations.conjugate, ``Foundations.balance,
               ``Foundations.reading, ``Foundations.impulse, ``Foundations.paths,
               ``Foundations.harmonic, ``Foundations.survival, ``Foundations.nodes,
               ``Foundations.exchange,
               ``UnitsCore.units_and_search, ``AuditCore.full_reduction,
               ``DM.source_required, ``DarkMatter.noObservation, ``DarkMatter.candidate,
               ``RegionalWave.localEnergy, ``RegionalWave.regionalAmount, ``PacketPlacement.energySupport,
               ``FrameGravity.updatedOverlap, ``FrameTransport.update, ``FrameVolume.overlap,
               ``Probe.angular, ``Probe.exterior, ``Division.partition, ``Division.sources,
               ``Premise.Conservation.N12a_i, ``ClosedSurface.regroup,
               ``ClosedSurface.exchanges, ``Tagged.isolate, ``Tagged.position,
               ``LocalReadout.recover, ``LocalReadout.exchange, ``Overlap.commonFactor_odds,
               ``Overlap.commonFactor_centre, ``Prediction.untested] do
    let axs ← Lean.collectAxioms name
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"{name} uses {axs}"
