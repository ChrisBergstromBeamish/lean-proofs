# Helper chains

[Proof map](../README.md) · [Requirements](../../REQUIREMENTS.md)

| Export | Claim | Caller |
|---|---|---|
| [UnitsCore.units_and_search](RadiusConversion.lean) · preserve the reading and the search under unit changes | [RadiusUnits](../Claims/RadiusUnits.lean) | [AuditCore.full_reduction](../Chains/NavierStokesRadius.lean) |
| [RegionalWave.localEnergy](Density.lean) · characterize positive local energy for the external lift | [DensityRequest](../Claims/DensityRequest.lean) | [RegionalWave.regionalAmount](../Chains/Regional.lean) |
| [Tagged.isolate](Isolate.lean) · normalize the outstanding contribution for one draw | [IsolateRequest](../Claims/IsolateRequest.lean) | [Tagged.position](../Chains/TaggedPosition.lean) |
| [LocalReadout.recover](Recovery.lean) · prove exactly when complete energy profiles identify the marked position | [RecoveryRequest](../Claims/RecoveryRequest.lean) | [LocalReadout.exchange](../Chains/LocalExchange.lean) |
| [ClosedSurface.regroup](Regroup.lean) · general finite allocations using A3 N12a_i | [RegroupRequest](../Claims/RegroupRequest.lean) | [ClosedSurface.exchanges](../Chains/ClosedSurface.lean) |
| [Division.partition](Division.lean) · general subdivisions of the same finite outcome law | [DivisionRequest](../Claims/DivisionRequest.lean) | [Division.sources](../Chains/SourceInduction.lean) |
| [FrameTransport.update](FrameTransport.lean) | [TransportRequest](../Claims/TransportRequest.lean) | [FrameGravity.updatedOverlap](../Chains/FrameGravity.lean) |
| [FrameVolume.overlap](FrameVolume.lean) | [VolumeRequest](../Claims/VolumeRequest.lean) | [FrameGravity.updatedOverlap](../Chains/FrameGravity.lean) |
| [Probe.angular](ParticleAngular.lean) | [ParticleRequest](../Claims/ParticleRequest.lean) | [Probe.exterior](../Chains/ParticleExterior.lean) |

Check the actual hypotheses before reuse. Small lemmas used by one argument, such as the shell integral, can live with the main theorem.
