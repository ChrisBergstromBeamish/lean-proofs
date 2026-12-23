# Main chains

[Proof map](../README.md) · [Repository requirements](../../REQUIREMENTS.md) · [Premises](../PREMISES.md)

## Frame update and overlap

[FrameGravity.updatedOverlap](FrameGravity.lean) implements [CombinedRequest.request](../Claims/CombinedRequest.lean) for an arbitrary index set of participants on one bounded time slice in K.

1. [FrameTransport.update](../Helpers/FrameTransport.lean) integrates the logarithmic derivative of the clock factor. Given the stationary clock law and a calibrated product of clock and amount, the destination amount equals the starting amount times the endpoint clock ratio.
2. Substitute that amount into the supplied volume rule. The two representations of the destination measure agree.
3. [FrameVolume.overlap](../Helpers/FrameVolume.lean) projects the joint law onto each participant. Both densities integrate to one in the common measure. Their product integral equals an expectation over the joint law.

**Open for application.** Establish the preparation, clock law, calibration, physical volume and absolute continuity. Finiteness at coincidence requires another argument. The integral takes values in the extended nonnegative reals.

## Particle 1 in a spherical trial

[Probe.exterior](ParticleExterior.lean) implements [Probe.exteriorRequest](../Claims/ExteriorRequest.lean) for a fixed marker and two packets. The [trial density](../Claims/ParticleRequest.lean) is an input.

1. [Probe.angular](../Helpers/ParticleAngular.lean) gives unit angular mass, a continuous mean on the admitted interval and zero shift at coincidence.
2. For packet separations bounded by `b`, trial step `d`, positive scale `ℓ` and upper radius `L`, the shell integral gives the exact axial mean shift `ℓ d² / (3 r²)` on `b + d ≤ r ≤ L`.
3. The shift there is positive, at most one step, and moves the mean closer to the marker. A single draw can go the other way. The exterior formula is never evaluated at zero.

**Open for application.** Show that the admitted wave with and without particle 2 gives the required change in the mean of particle 1. Equal chances alone leave the number of outcomes per region unknown. Identifying the displacement with an acceleration requires further physics.

**Scope under G3.** Particle 1 is the specifically requested two-packet calculation. It covers all inputs of that restricted claim. Frame identities quantify over arbitrary participants under their stationary hypotheses. The two branches share the [domain](../Shared/FrameDomain.lean). Neither calls the other.
