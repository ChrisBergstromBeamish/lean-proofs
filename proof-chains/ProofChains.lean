import Chains.FrameGravity
import Chains.ParticleExterior
import Checks.Overlap
import Lean

/-!
Public entry points. Check the reviewed statements and the transitive axioms
of the main results, helper steps and separate common-scale regression.
-/

example : CombinedRequest.request := FrameGravity.updatedOverlap
example : TransportRequest.request := FrameTransport.update
example : VolumeRequest.request := FrameVolume.overlap
example : Probe.angularRequest := Probe.angular
example : Probe.exteriorRequest := Probe.exterior

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for name in [``FrameGravity.updatedOverlap, ``FrameTransport.update, ``FrameVolume.overlap,
               ``Probe.angular, ``Probe.exterior, ``Overlap.commonFactor_odds,
               ``Overlap.commonFactor_centre] do
    let axs ← Lean.collectAxioms name
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"{name} uses {axs}"
