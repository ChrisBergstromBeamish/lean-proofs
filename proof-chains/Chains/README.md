# Main chains

[Proof map](../README.md) · [Repository requirements](../../REQUIREMENTS.md) · [Premises](../PREMISES.md)

## General closed-surface conservation

**Proved for any finite number of exchanges under the stated hypotheses.** The participants may change, interactions can redistribute energy, and the region may be subdivided differently at each step. No spherical profile, particle species, fixed particle number or independent source response is required.

[ClosedSurface.exchanges](ClosedSurface.lean) implements [exchangeRequest](../Claims/ExchangeRequest.lean). The underlying sources are A3 N10 and N12a_i, OBL-CF2 §4.2(c) in *Curvature from each space*, and OBL-WM-S1 in *What is matter?*. The [premises](../PREMISES.md#general-closed-surface-result) separate the total from its measurement.

1. **Take one snapshot.** Keep the same bounded region D inside the causal boundary in K. Evaluate every signed energy entry on the whole admitted joint state, with all 16 coordinates per participant. Include all interactions once. Allocate each entry across regions with shares summing to one. [ClosedSurface.regroup](../Helpers/Regroup.lean) applies A3 N12a_i and recovers the original energy from the pieces, $C^2 M_k=E_k$. Here $M_k$ is the sum of the allocated amounts.
2. **Start at zero exchanges.** No energy has crossed the surface in the empty history, so the comparison is $M_0=M_0$.
3. **Add one exchange.** Given the complete balance $E_{k+1}+Q_k=E_k$, with $Q_k$ the independently supplied net outward energy, substitute the previous step. Induction gives every prefix of the history.

$$
M_k+\frac{\sum_{j<k} Q_j}{C^2}=M_0.
$$

4. **Read the endpoints.** For stationary endpoints the separate converted reading rule gives $R_0=M_0$ and $R_L=M_L$. Thus $R_L+\sum_{j<L} Q_j/C^2=R_0$. If nothing crosses, $R_L=R_0$. Compensating transfers may also have zero net sum. No rule for moving intermediate readings is needed.

A reaction may change the identities of the particles. If a product leaves, include the energy it carries in the outward term. An interaction can also extend across the boundary. Seeing all particle centres inside is insufficient. Admission, placement and the physical response at a particular point remain separate questions.

## General finite source induction

[Division.sources](SourceInduction.lean) implements [sourceRequest](../Claims/SourceRequest.lean). Take the mean position component $X(A)$ of particle 1 in K with the finite source set $A$. Compare matched preparations for every subset, including the empty control. Use each preparation's own finite nonempty set of equally likely elementary outcomes.

[Division.partition](../Helpers/Division.lean) preserves unit probability and the mean under every grouping of the same complete outcomes. When the actual sources change, the sum of successive changes on their actual backgrounds gives the total shift in any order. The isolated shifts add for every subset **if and only if** the following holds for every background $B$ and distinct new sources $i,j$.

$$
X(B\cup\{i,j\})-X(B\cup\{j\})=X(B\cup\{i\})-X(B).
$$

The theorem proves this criterion in both directions. The surface total alone does not settle whether physical preparations satisfy it.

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

**Scope under G3.** Particle 1 is the specifically requested two-packet calculation. It covers all inputs of that restricted claim. Frame identities quantify over arbitrary participants under their stationary hypotheses. All four chains share the [domain](../Shared/FrameDomain.lean). The general surface and finite source theorems above do not depend on the spherical trial.
