# Independent claims

[Proof map](../README.md) · [Requirements](../../REQUIREMENTS.md)

| Claim | Inputs | Implementation |
|---|---|---|
| [RadiusUnits](RadiusUnits.lean) · [contract](radius-units-contract.json) | Product measure, velocity field, viscosity and positive units | [RadiusConversion](../Helpers/RadiusConversion.lean) |
| [RadiusAudit](RadiusAudit.lean) · [contract](radius-audit-contract.json) | The same field, positive cap, two contractions and units chosen at each radius | [NavierStokesRadius](../Chains/NavierStokesRadius.lean) |
| [DensityRequest](DensityRequest.lean) | Time, spatial and internal derivatives on one tagged joint state | [Density](../Helpers/Density.lean) |
| [RegionalRequest](RegionalRequest.lean) | Measurable region, integrable free density and signed energy totals | [Regional](../Chains/Regional.lean) |
| [SupportRequest](SupportRequest.lean) | Coherent mode projections, nonnegative rates and integrable spectral energy | [PacketSupport](../Chains/PacketSupport.lean) |
| [IsolateRequest](IsolateRequest.lean) | One outstanding nonzero contribution assigned to a single event | [Isolate](../Helpers/Isolate.lean) |
| [PositionRequest](PositionRequest.lean) | Regional balances for every joint outcome and a finite set covering the possible locations | [TaggedPosition](../Chains/TaggedPosition.lean) |
| [RecoveryRequest](RecoveryRequest.lean) | Exact condition for all regional energy data to determine a tagged position law | [Recovery](../Helpers/Recovery.lean) |
| [LocalExchangeRequest](LocalExchangeRequest.lean) | Exchange any two tagged locations with a common remainder | [LocalExchange](../Chains/LocalExchange.lean) |
| [RegroupRequest](RegroupRequest.lean) | General finite allocation of complete signed entries in a joint 16D state | [Regroup](../Helpers/Regroup.lean) |
| [ExchangeRequest](ExchangeRequest.lean) | General finite histories, per-step balance and a separate endpoint rule for surface readings | [ClosedSurface](../Chains/ClosedSurface.lean) |
| [DivisionRequest](DivisionRequest.lean) | Arbitrary subdivisions of finite, equally likely joint outcomes after admission | [Division](../Helpers/Division.lean) |
| [SourceRequest](SourceRequest.lean) | Every finite source subset with its own permitted law and one common control | [SourceInduction](../Chains/SourceInduction.lean) |
| [TransportRequest](TransportRequest.lean) | Positive clock, clock step, integrable scaled work and calibration | [FrameTransport](../Helpers/FrameTransport.lean) |
| [VolumeRequest](VolumeRequest.lean) | Joint probability law, measurable projections and absolute continuity in a common σ-finite measure | [FrameVolume](../Helpers/FrameVolume.lean) |
| [CombinedRequest](CombinedRequest.lean) | Both sets of conditions at the destination amount | [FrameGravity](../Chains/FrameGravity.lean) |
| [ParticleRequest](ParticleRequest.lean) | Admitted joint law, regular kernel, angular trial and nonnegativity | [ParticleAngular](../Helpers/ParticleAngular.lean) |
| [ExteriorRequest](ExteriorRequest.lean) | Probability law, bounded separations, regularity and nonnegative trial on the interval | [ParticleExterior](../Chains/ParticleExterior.lean) |

Freeze the statement before implementation. Review any change of hypotheses. The [build entry](../ProofChains.lean) checks these propositions against the exported proofs.
