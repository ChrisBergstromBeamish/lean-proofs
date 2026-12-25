# Main chains

[Proof map](../README.md) · [Repository requirements](../../REQUIREMENTS.md) · [Premises](../PREMISES.md)

## Bare waves and energy placement

[DarkMatter.candidate](DarkMatter.lean#L46) tests the same isolated profile against two sets.

- **A · Everything that contributes to gravity.**
- **B · Everything that can be observed.**

Observation means a possible direct record at fixed gravity. Follow the [four checks](BareWave.md) or the [derivation by declaration](../../derivations/dark-matter/README.md).

[RegionalWave.regionalAmount](Regional.lean) identifies exactly where the static free-wave form contributes positive energy and when other signed changes compensate it. [PacketPlacement.energySupport](PacketSupport.lean) checks spectral support independently. Read [the derivation and limits of prediction](BareWave.md) for the source interpretation, scope and logical argument.

## Navier–Stokes radius test

So, why don't we make the radius itself the unit of measurement?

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

[The simple idea](NavierStokesRadius.md#the-simple-idea) · [How we debugged it](NavierStokesRadius.md#how-we-debugged-it) · [Run the verifier](NavierStokesRadius.md#reproduce-the-review)

[Read the argument](NavierStokesRadius.md) · [Lean proof](NavierStokesRadius.lean) · [Independent claim](../Claims/RadiusAudit.lean)

Every radius can be assigned the numerical value 1. The dimensionless reading on each physical region survives that change. `AuditCore.full_reduction` proves exactly when the search succeeds from every starting radius. Whether every admissible flow satisfies that criterion remains open.

## Recovering particle 1 from complete regional balances

**Proved for any finite nonempty pool of equally likely admitted outcomes satisfying the stated placement and accounting conditions.** The amount assigned to particle 1 may change between outcomes. The other participants may interact. The calculation keeps the complete 16D state of every participant in the same bounded slice $D$ inside the causal boundary in frame K.

[Tagged.position](TaggedPosition.lean) proves the [position claim](../Claims/PositionRequest.lean) using [Tagged.isolate](../Helpers/Isolate.lean) and its [one-outcome claim](../Claims/IsolateRequest.lean). For each outcome $n$ and region $V$, keep the initial energy $I(V)$, net outward transfer $Q_n(V)$ and every remaining entry $B_n(V)$ in joules. Include interactions exactly once. For inference these quantities must be available independently of the position being inferred.

1. **Use conservation in every region.** Subtract the net transfer and other entries. Define $L_n(V)=I(V)-Q_n(V)-B_n(V)$. A3 N4b is the arithmetic of solving for one outstanding contribution.
2. **Check placement.** Under the point assignment of A3 N12a(iii), the outstanding signed contribution $q_n$ is at the event of particle 1 in that complete outcome. Then $L_n(D)=q_n$. If this value is nonzero, $L_n(V)/L_n(D)$ equals one when the event belongs to $V$ and zero otherwise. Zero or spatially distributed residuals are outside this inference.
3. **Recover the probabilities and centre.** Normalize within each outcome before averaging. For $N$ equally likely outcomes and any finite set $S$ covering the possible event locations,

$$
P_1(V)=\frac{1}{N}\sum_n\frac{L_n(V)}{L_n(D)},\qquad
X_{1,k}=\sum_{x\in S}P_1(\{x\}) x_k .
$$

Lean checks unit probability, every regional frequency and all three coordinates against the original positions in the joint outcomes. Multiple outcomes can share one place. Extra unused sites contribute zero. Apply this to the source and control preparations separately and subtract their centres in the same K coordinates.

**What to check next time.** Identify exactly which regional entries the calculation supplies. With independently known transfers and other contributions and the stated placement, use this theorem directly. For total energy readings alone, use the [general identification test](#when-regional-energy-determines-the-local-response). A3 N20a describes forces using the present arrangement. N20b leaves the precise data and map unspecified. The assignment, independent measurements, actual candidate pool and resulting directional shift still require evidence when applying this result to a physical wave.

## When regional energy determines the local response

**General finite theorem.** The readings recover particle 1’s position law for every conditional selection exactly when two outcomes with identical regional energy readings always put particle 1 in the same place. [LocalReadout.recover](../Helpers/Recovery.lean) proves both directions of the [criterion](../Claims/RecoveryRequest.lean). [LocalReadout.exchange](LocalExchange.lean) applies it to an [exchange of two tagged contributions](../Claims/LocalExchangeRequest.lean).

**What the observer has.** Keep the same bounded slice inside the causal boundary in K. Each complete outcome carries the event and linked internal state of every participant. Inspecting a smaller region leaves every participant in the calculation. Grant the entire collection of regional energy readings for each outcome, including every individual location. Compare the frequencies of these complete profiles across selections. Knowing only the average energy in each region gives less information.

**What must be recovered.** Choose any two nonempty subsets of the same finite pool of equally likely outcomes after the energy test. For each selection, the chance of finding particle 1 in a region is the fraction of selected outcomes placing it there. Its centre is the mean of its three position coordinates. Conditioning is a mathematical test. It makes no assumption about which selections can be prepared in the laboratory.

1. **Necessity.** Compare single outcomes with identical profiles. If the positions differ, the region consisting of the first position has probability one in one selection and zero in the other.
2. **Sufficiency.** When each observed profile fixes one tagged position, read the position from any outcome with that profile. Every region indicator and coordinate is then a function of the profile. Equal profile distributions give equal probabilities and centres. Subtracting the same control centre preserves that equality.

**The exchange test.** At places $a,b$, let the tagged contributions be $q,r$ joules. Keep the same remainder in every region, including any common interaction energy once. Exchange the places while retaining the internal states on their own labels. Both alternatives pass the same whole-slice energy test. In any region $V$ the difference between the two readings is

$$
E_{ab}(V)-E_{ba}(V)=(q-r)(\mathbf{1}_{a\in V}-\mathbf{1}_{b\in V}).
$$

When the places coincide, the tagged position is already known. At different places, unequal contributions distinguish the assignments. With equal contributions **every regional reading agrees** even though the tagged position changes. Subdivision cannot distinguish these two assignments. This is an exact test of what follows from conservation alone. Whether both alternatives are admissible for a specified wave requires separate evidence.

**For reviewers.** OBL-CF1 §4.1 (a,c) concerns the placement of total energy. Its box argument has coverage hypotheses. This proof grants all subregions directly inside the finite domain. [ClosedSurface.exchanges](ClosedSurface.lean) tracks a chosen total through time. Neither operation by itself assigns particle labels. To apply the criterion to a physical preparation, check the admitted joint outcomes including interference, granularity, complete energy and F0 for active forces. Establish the position condition on that pool or compute the tagged frequencies directly. No additional physical premise was introduced.

### Author’s assessment and review scope

Chris Bergstrom, who proposed the conservation argument, is confident in the result. He expects an AI reviewer’s concern to be more likely about how the terms are used than about the underlying physics. This is his assessment. The Lean checks establish the implications under the written hypotheses. Reviewers should identify the precise disputed step and check both the wording and the physical applicability of its inputs.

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

**Scope under G3.** Particle 1 is the specifically requested two-packet calculation. It covers all inputs of that restricted claim. Frame identities quantify over arbitrary participants under their stationary hypotheses. All six chains share the [domain](../Shared/FrameDomain.lean). The general surface and finite source theorems above do not depend on the spherical trial.
