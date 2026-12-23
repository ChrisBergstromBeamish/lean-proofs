# Independent claims

[Proof map](../README.md) · [Requirements](../../REQUIREMENTS.md)

| Claim | Inputs | Implementation |
|---|---|---|
| [TransportRequest](TransportRequest.lean) | Positive clock, clock step, integrable scaled work and calibration | [FrameTransport](../Helpers/FrameTransport.lean) |
| [VolumeRequest](VolumeRequest.lean) | Joint probability law, measurable projections and absolute continuity in a common σ-finite measure | [FrameVolume](../Helpers/FrameVolume.lean) |
| [CombinedRequest](CombinedRequest.lean) | Both sets of conditions at the destination amount | [FrameGravity](../Chains/FrameGravity.lean) |
| [ParticleRequest](ParticleRequest.lean) | Admitted joint law, regular kernel, angular trial and nonnegativity | [ParticleAngular](../Helpers/ParticleAngular.lean) |
| [ExteriorRequest](ExteriorRequest.lean) | Probability law, bounded separations, regularity and nonnegative trial on the interval | [ParticleExterior](../Chains/ParticleExterior.lean) |

Freeze the statement before implementation. Review any change of hypotheses. The [build entry](../ProofChains.lean) checks these propositions against the exported proofs.
