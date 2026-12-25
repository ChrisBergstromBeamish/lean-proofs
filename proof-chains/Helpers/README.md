# Helper chains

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
