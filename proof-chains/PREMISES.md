# Model premises

[Proof map](README.md) · [Calculation rules](RULES.md) · [Adding a proof](CONTRIBUTING.md)

To add one, say **“Make this a model premise. [Statement.] Apply it to [scope].”** Look for an existing equivalent and check the deductions below. Record the stable project ID, source, scope and affected steps. Distinguish an explicit assumption from a fact established in Lean.

| ID | Scope and content | Source and use |
|---|---|---|
| ROOT.GEOMETRY | Each participant has a 16D state with linked internal returns. | [Geometry](https://github.com/ChrisBergstromBeamish/yang-mass-gap/blob/616462df67e04b53b227ff9124e43bfa3a653740/docs/lean-proofs/lean/GeometryPremise.lean) and [shared definitions](Shared/FrameDomain.lean) |
| ROOT.GRANULARITY | Standing-wave survival and the applicable whole-packet restrictions govern the permitted states. | [Standing waves and packets](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/constraints/numerical-specification.html#s3). Admission is supplied here. |
| ROOT.COLLAPSE | A5 sets the timing. One complete admitted configuration is selected. See [reversal](#og5--standing-and-survival) below. | [Collapse](https://github.com/ChrisBergstromBeamish/yang-mass-gap/blob/616462df67e04b53b227ff9124e43bfa3a653740/docs/lean-proofs/lean/CollapsePremise.lean) and [C268](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/constraints/numerical-specification.html#C268) |
| PATHS.ALL | The model admits paths in all sixteen directions. | [Path premise](https://github.com/ChrisBergstromBeamish/yang-mass-gap/blob/616462df67e04b53b227ff9124e43bfa3a653740/docs/lean-proofs/lean/AllPossiblePaths.lean). Check its role in the earlier wave chain. |
| COLLAPSE.EQUAL_OUTCOMES | In the finite description each distinct permitted elementary outcome has equal chance. A region containing n of N outcomes gets n/N when N is positive. | Author clarification, 23 December 2026. Applies to both preparations in the outcome comparison. |
| GRAVITY.OUTCOME_COUNT | Extra physical space allows more outcomes to put particle 1 in a region. Evaluate n and N separately in the presence and absence of particle 2. The regional probability increases only if n/N increases. | Author clarification, 23 December 2026. Source branch only. No proportionality constant or force follows. |

## Our Geometry

[Statements](Claims/FoundationsRequest.lean) · [Implications](Chains/Foundations.lean) · [Axiom and type checks](ProofChains.lean)

Use one observer K, a bounded region inside K’s causal boundary and the [joint 16D domain](Shared/FrameDomain.lean). Boundedness alone does not locate the boundary. The [numerical constraints](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/constraints/numerical-specification.html) apply throughout. Each implication below is reusable separately.

### OG.1 · Geometry

**ROOT.GEOMETRY.** Each event in M₃,₁ carries the product of charge U(1), spin SU(2) and color SU(3), with the two linked returns identifying equivalent points. Supply local charts compatible with both returns. [GeometryPremise](https://github.com/ChrisBergstromBeamish/yang-mass-gap/blob/d8b91a288de941295e67e54445cbde57320f2744/docs/lean-proofs/lean/GeometryPremise.lean) proves N9d_card and states Statement_N6a as a proposition.

**ROOT.GEOMETRY.DC.01.** For traceless skew-Hermitian generators take n−1 independent imaginary diagonal entries and two real numbers per upper entry. `dimensions` counts these slots. It gives 3 and 8, then 12 with the circle and 16 with the event. It does not construct the chart or select a physical geometry.

### OG.2 · Conjugate partner

**MODE.CONJUGATE.** Use a [free internal pair](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/geometry-of-i/06.html#energy-bound) on the quotient. Identify reflected circulation with the partner in this model. Charge requires a common calibration q = κL (C053, κ = k e/(3ℏ) for integer winding calibration k). Neutral particles require other labels.

**MODE.CONJUGATE.DC.01.** `conjugate` proves reflection is an involution preserving the given energy and reversing circulation and its calibrated charge. Multiplication by i preserves circulation. No extra dimension follows.

### OG.3 · Conservation

**A3.1–5.** Count each signed energy entry once in K. At rest E in K equals f times local E. The whole gravitational reading satisfies f m / γ = 𝓜 in common units by a separate premise. Forces depend on the current arrangement and sum to zero for a closed system. [F0](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/constraints/numerical-specification.html#F0) specifies zero delay. Charge and signed baryon number balance through collapse. For the [complete account](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/three-objects/04-object-collapse.html#s4) also impose momentum and total angular momentum, spin plus orbital. Check each candidate, even at zero weight, at every matched time including apparatus and transfers.

**A3.DC.01.** `reading` solves the conversion. `balance` isolates a missing entry for all five totals and compares branches with the same outflow. `impulse` sums momentum updates with zero net impulse. Torque needs a separate test. [ClosedSurface.exchanges](Chains/ClosedSurface.lean) composes successive energy balances. See [FrameTransport.update](Helpers/FrameTransport.lean) for stationary transport conditions. Balance alone supplies neither interaction energy nor an individual path.

### OG.4 · All paths

**PATHS.ALL.** Include every permitted history to a complete endpoint. The [controlled slit data](https://doi.org/10.1088/1367-2630/15/3/033018), figures 2–3, show an interference pattern built from individual arrivals. Every path and its amplitude are model inputs.

**PATHS.ALL.DC.01.** [D01.LC1_1.all_paths](https://github.com/ChrisBergstromBeamish/yang-mass-gap/blob/d8b91a288de941295e67e54445cbde57320f2744/docs/all-possible-paths/lean/D01_LC1_1_PathAmplitudes.lean) expands finite propagation. `paths` derives the cross term for disjoint route families leading to the same record, applying physical weight once. Include recoil and apparatus. Add weights across orthogonal records and normalize with a positive total.

### OG.5 · Standing and survival

**RETURN.COHERENT.** For a scalar charge harmonic with spin and color constant the linked returns require 3 ∣ n. Use the free dispersion with wave speed C, circumference L and frequency C/λ. C007 supplies one example of direction exchange with equal action, common nonzero frequency, phase one and no leakage. Let one return swap the opposite directions. Average the two contributions coherently with equal weights.

**RETURN.COHERENT.DC.01.** `harmonic` finds the smallest positive index 3 and gives 3C/L. `survival` selects the symmetric part under the supplied swap, `exchange` checks limits of that selection, and `nodes` proves the fixed node at π/6 and a nonzero antinode at phase zero. A pure travelling pair can close under the identity return, as the [travelling counterexample](https://github.com/ChrisBergstromBeamish/yang-mass-gap/blob/d8b91a288de941295e67e54445cbde57320f2744/docs/all-possible-paths/lean/D01_LC1_5_StandingSurvival.lean) demonstrates. The selected pair has no claim to one definite charge. A standing internal pattern alone does not specify a particle’s direction in space.

**ROOT.COLLAPSE.REVERSAL.** A5, author statements msg_2150–2151 and clarification of 24 December 2026. Collapse can spontaneously reverse a particle’s course when the standing pattern permits it. The test can concern one direction or a set of directions in the 16D geometry. Apply this rule to a complete, compatible candidate of positive weight passing the geometry, packet and conservation tests, including any compensating momentum. See [collapse admission](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/lean-proofs/11.3_the_collapse.html) and [the explicit premise in Lean](Claims/FoundationsRequest.lean). The rule permits a choice. It does not require a reversal at every collapse. C007 exchanges internal directions in this example. A5 governs selection of an entire configuration.

**ROOT.COLLAPSE.REVERSAL.DC.01.** Given a candidate with heading opposite the nonzero incoming heading in K, the two-mode test passes when the two coefficients have nonzero sum. `reversal` uses `survival` and the collapse premise to prove that this is a possible choice and its heading really changes. Cancelling coefficients cannot supply that pattern. This implication does not construct a reversed configuration for a particular particle, assign its odds, or select it. The wider reconstruction problem is to find the compatible modes and candidates across the three internal spaces and spacetime.

### Scope of checks

CALC-01–04 and 13 set the domain and common units. CALC-05 applies to modes, 06–07 to prior packet and action checks, 08 to each candidate, 09–11 to admission, normalization and one complete draw. CALC-12 applies to active forces and 14 to frame changes. No new force or frame change is computed here.

## Bare-wave energy

The [regional calculation](Chains/BareWave.md) uses the existing free quadratic dynamics D1 in the static T03 product geometry. Under A3.1 each energy entry counts once, A3.2 converts it to common units and A3.3 assigns the complete amount to the gravity law. The gravity identification is a model premise separate from conservation of the total. The stationary box interpretation requires regional placement and the box law in their own domain.

Here a bare wave has only an external spacetime profile and affects collapse only through curvature. This is a scope definition for this result. Empty attached matter alone is a broader test. See [what follows from this choice](Chains/BareWave.md#what-a-future-observation-could-change).

## Local positions from regional accounting

The [tagged position proof](Chains/TaggedPosition.lean) uses A3 N4b to solve for one outstanding entry. N12a(iii) allows allocation of a whole entry to one piece. For this application check that particle 1 has a nonzero contribution at its selected event on each draw and that all remaining contributions and net transfers are independently known on each region. This is a condition on the application. It does not postulate a universal point model for a wave.

Use COLLAPSE.EQUAL_OUTCOMES on the admitted pool and normalize each residual using its own whole-slice amount. A3 N20a supplies dependence on the present arrangement. N20b leaves its detailed content and the map unspecified. See the [energy-only test](Helpers/Recovery.lean) when the entry data are unavailable.

## General closed-surface result

[ClosedSurface.exchanges](Chains/ClosedSurface.lean) separates two inputs.

- **A3.1** requires complete energy conservation for a closed system. In the regional balance an outward transfer has positive sign. Include each interaction once even when it is shared. The physical placement of energy inside the surface is supplied.
- **A3.3 as used in OBL-CF2 §4.2(c)** identifies the converted gravitational reading of the stationary surface with its enclosed amount in K. The first conclusion in [the claim](Claims/ExchangeRequest.lean) does not use this identification. The endpoint comparison uses it twice.

The [proof guide](Chains/README.md#general-closed-surface-conservation) gives the induction and its limits. No law for a pointwise response is inferred from the total.

**Other inputs.** Check [F0](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/constraints/numerical-specification.html#F0) as a separate premise for active force responses. Check the stationary clock step and calibrated platform product in [TransportRequest](Claims/TransportRequest.lean) separately from closed-system energy conservation. The volume rule in [CombinedRequest](Claims/CombinedRequest.lean) and trial odds in [ParticleRequest](Claims/ParticleRequest.lean) are supplied inputs. The two outcome premises alone do not supply either law.

## Direct consequences

Assign each result the parent's permanent ID followed by `.DC.` and the next unused two-digit number, starting with `01`. Group by parent, list every contributing premise and preserve old IDs. Record the scope, deduction and check. Search for the parent followed by `.DC.` and inspect dependencies under other parents.

### ROOT.COLLAPSE.DC.01

**Granularity removes whole outcomes.** For ROOT.COLLAPSE and ROOT.GRANULARITY, keep the same finite partition of complete joint 16D outcomes in K inside the causal boundary. Preserve relative chances among the survivors. Under [C202](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/constraints/numerical-specification.html#C202) let s be their original total probability. For s positive, conserving unit total requires a common multiplier 1/s. Survivors get pᵢ/s and excluded outcomes get zero.

With COLLAPSE.EQUAL_OUTCOMES, retaining M of N outcomes gives s = M/N. Each survivor gets 1/M. At s = 0 no selection is possible. Recompute shares if interference changes relative chances. Energy conservation tests each candidate separately. See [N2b in the collapse source](https://github.com/ChrisBergstromBeamish/yang-mass-gap/blob/616462df67e04b53b227ff9124e43bfa3a653740/docs/lean-proofs/lean/CollapsePremise.lean). The [common-scale test](Checks/Overlap.lean) keeps the original set fixed.
