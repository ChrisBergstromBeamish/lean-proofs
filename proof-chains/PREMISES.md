# Model premises

[Proof map](README.md) · [Calculation rules](RULES.md) · [Adding a proof](CONTRIBUTING.md)

To add one, say **“Make this a model premise. [Statement.] Apply it to [scope].”** Look for an existing equivalent and check the deductions below. Record the stable project ID, source, scope and affected steps. Distinguish an explicit assumption from a fact established in Lean.

| ID | Scope and content | Source and use |
|---|---|---|
| ROOT.GEOMETRY | Each participant has a 16D state with linked internal returns. | [Geometry](https://github.com/ChrisBergstromBeamish/yang-mass-gap/blob/616462df67e04b53b227ff9124e43bfa3a653740/docs/lean-proofs/lean/GeometryPremise.lean) and [shared definitions](Shared/FrameDomain.lean) |
| ROOT.GRANULARITY | Standing-wave survival and the applicable whole-packet restrictions govern the permitted states. | [Standing waves and packets](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/constraints/numerical-specification.html#s3). Admission is supplied here. |
| ROOT.COLLAPSE | A5 sets the timing. One complete admitted configuration is selected. | [Collapse](https://github.com/ChrisBergstromBeamish/yang-mass-gap/blob/616462df67e04b53b227ff9124e43bfa3a653740/docs/lean-proofs/lean/CollapsePremise.lean) and [C268](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/constraints/numerical-specification.html#C268) |
| PATHS.ALL | The model admits paths in all sixteen directions. | [Path premise](https://github.com/ChrisBergstromBeamish/yang-mass-gap/blob/616462df67e04b53b227ff9124e43bfa3a653740/docs/lean-proofs/lean/AllPossiblePaths.lean). Check its role in the earlier wave chain. |
| COLLAPSE.EQUAL_OUTCOMES | In the finite description each distinct permitted elementary outcome has equal chance. A region containing n of N outcomes gets n/N when N is positive. | Author clarification, 23 December 2026. Applies to both preparations in the outcome comparison. |
| GRAVITY.OUTCOME_COUNT | Extra physical space allows more outcomes to put particle 1 in a region. Evaluate n and N separately in the presence and absence of particle 2. The regional probability increases only if n/N increases. | Author clarification, 23 December 2026. Source branch only. No proportionality constant or force follows. |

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
