# Helper chains

[Proof map](../README.md) · [Requirements](../../REQUIREMENTS.md)

| Export | Claim | Caller |
|---|---|---|
| [FrameTransport.update](FrameTransport.lean) | [TransportRequest](../Claims/TransportRequest.lean) | [FrameGravity.updatedOverlap](../Chains/FrameGravity.lean) |
| [FrameVolume.overlap](FrameVolume.lean) | [VolumeRequest](../Claims/VolumeRequest.lean) | [FrameGravity.updatedOverlap](../Chains/FrameGravity.lean) |
| [Probe.angular](ParticleAngular.lean) | [ParticleRequest](../Claims/ParticleRequest.lean) | [Probe.exterior](../Chains/ParticleExterior.lean) |

Check the actual hypotheses before reuse. Small lemmas used by one argument, such as the shell integral, can live with the main theorem.
