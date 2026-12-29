# Independent claims

[Proof map](../README.md) · [Requirements](../../REQUIREMENTS.md)

**[Navier–Stokes radius test](../Chains/NavierStokesRadius.md).** So, why don't we make the radius itself the unit of measurement?

<details>
<summary>The simple idea and how we debugged it</summary>

My original thought was, why are we trying to prove Navier–Stokes? Why don't we just prove $r$?

What is the absolute value of $r$?

If I tell you that the radius of a sphere is 1, how big is the sphere? You can't answer that question until I tell you what unit of measurement I'm using.

So, why don't we make the radius itself the unit of measurement?

Now, every radius is 1.

I can take a smaller radius $R$, make that my new unit of measurement, and repeat the process indefinitely. I can make $R$ arbitrarily small.

Let

```math
a=\frac{r}{R}
```

and consider what happens as $a\rightarrow\infty$.

We can apply the same logic to time, velocity, viscosity and every other quantity that depends on our choice of units.

The interesting question is what remains after we've removed all these arbitrary choices.

Can the dimensionless measurement get arbitrarily close to zero as we examine smaller and smaller regions?

That's the entire idea. We've reduced our original radius test to a single question that is independent of our choice of measurement units.

Lean establishes that these two questions are mathematically equivalent. Whether every admissible flow satisfies the resulting condition remains open.

**How we debugged it**

We spent more time building our own [verifier](https://github.com/ChrisBergstromBeamish/lean-obfuscation-detector) than we did writing the Lean code for this proof.

Why? Because I wanted to know if we'd proved what we set out to prove.

My favorite example is how we “proved” that 3 is less than 2. Obviously, it isn't.

[Here's what we actually did](https://github.com/ChrisBergstromBeamish/lean-obfuscation-detector/blob/343db0ee0fcd73c41ba626ad121d4707ddf6017d/domain_control.py#L73-L92). We asked Lean if every eligible number was **less than or equal to 2**. The eligible numbers were 0, 1, 2 and 3. Right away, you can see the problem. What about 3?

We left the question exactly as it was written and changed the definition of “eligible” in another file. Now the only eligible numbers were 0 and 1.

Lean accepted the proof. Our first verifier missed it too.

So we taught our verifier to go back and ask a very simple question. **Does 3 still count?**

Before the change, yes. After the change, no. [That's what our verifier caught](https://github.com/ChrisBergstromBeamish/lean-obfuscation-detector/blob/343db0ee0fcd73c41ba626ad121d4707ddf6017d/RELEASE_NOTES.md#L5-L28). The arithmetic was fine. We'd changed the question.

For the radius proof, we saved the original questions and definitions separately. When we moved two definitions into a different file, our verifier flagged both of them. We checked that only their location had changed, updated the paths and ran the checks again. Both passed with zero errors and zero warnings.

</details>

[The simple idea](../Chains/NavierStokesRadius.md#the-simple-idea) · [How we debugged it](../Chains/NavierStokesRadius.md#how-we-debugged-it) · [Run the verifier](../Chains/NavierStokesRadius.md#reproduce-the-review)

| Claim | Inputs | Implementation |
|---|---|---|
| [RadiusUnits](RadiusUnits.lean) · [contract](radius-units-contract.json) | Product measure, velocity field, viscosity and positive units | [RadiusConversion](../Helpers/RadiusConversion.lean) |
| [RadiusAudit](RadiusAudit.lean) · [contract](radius-audit-contract.json) | The same field, positive cap, two contractions and units chosen at each radius | [NavierStokesRadius](../Chains/NavierStokesRadius.lean) |
| [DensityRequest](DensityRequest.lean) | Value, time, spatial and internal derivatives on one tagged joint state, and the radii of the rest constant | [Density](../Helpers/Density.lean) |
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
