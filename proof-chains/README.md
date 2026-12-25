# 16D proof chains

**Start with Our Geometry.** [Five premises and their limits](PREMISES.md#our-geometry) · [Independent statements](Claims/FoundationsRequest.lean) · [Ten implications](Chains/Foundations.lean). Import `Chains.Foundations` to reuse them. The build checks their types and transitive axioms.

**A dark matter candidate.** [A ∖ B and the four checks](Chains/BareWave.md) · [Main Lean theorem](Chains/DarkMatter.lean#L46) · [Derivation and all helpers](../derivations/dark-matter/README.md) · [Limits of prediction](Chains/BareWave.md#what-a-future-observation-could-change).

**Navier–Stokes radius test.** [Changes of units and the remaining question](Chains/NavierStokesRadius.md) · [Lean equivalence](Chains/NavierStokesRadius.lean). Regularity remains open.

**Writing a proof or derivation?** Follow the [derivation workflow](../derivations/README.md). Keep the same words and symbols from the question through the final theorem. Match each step to its Lean source.

**General result.** [Closed-surface conservation](Chains/README.md#general-closed-surface-conservation) holds for every finite history satisfying the energy balances. Participants, signed interaction energies and subdivisions may all change. The statement about the total gravitational reading uses the calibrated rule at the two stationary endpoints.

**Particle 1.** [Recover the local probabilities and centre](Chains/README.md#recovering-particle-1-from-complete-regional-balances) when the independently known regional balances leave one nonzero contribution at particle 1’s event per draw. With only total readings, apply the [exact identification test](Chains/README.md#when-regional-energy-determines-the-local-response).

Find your question below. Read the **claim** for the exact assumptions and conclusion. Open the **main proof** to see how the supporting results fit together. Follow a helper only when you need its argument.

| Question | Claim | Main proof | Helpers |
|---|---|---|---|
| When does the dimensionless reading drop from every starting radius? | [Radius claim](Claims/RadiusAudit.lean) | [AuditCore.full_reduction](Chains/NavierStokesRadius.lean) | [Unit conversion](Helpers/RadiusConversion.lean) and [units claim](Claims/RadiusUnits.lean) |
| Where does a bare free wave contribute positive energy? | [Regional claim](Claims/RegionalRequest.lean) | [RegionalWave.regionalAmount](Chains/Regional.lean) | [Local energy](Helpers/Density.lean) and [density claim](Claims/DensityRequest.lean) |
| Which modes carry positive energy after coherent projection? | [Spectral claim](Claims/SupportRequest.lean) | [PacketPlacement.energySupport](Chains/PacketSupport.lean) | Integrability and the positive support criterion in Mathlib |
| **General** · When does complete regional accounting recover the local distribution and centre? | [Position claim](Claims/PositionRequest.lean) | [Tagged.position](Chains/TaggedPosition.lean) | [Isolate](Helpers/Isolate.lean) |
| **General** · Can all regional energy readings identify a particular participant? | [Exchange test](Claims/LocalExchangeRequest.lean) | [LocalReadout.exchange](Chains/LocalExchange.lean) | [Recovery criterion](Helpers/Recovery.lean) |
| **General** · Does a closed surface retain its total through arbitrary finite exchanges? | [Exchange claim](Claims/ExchangeRequest.lean) | [ClosedSurface.exchanges](Chains/ClosedSurface.lean) | [Regroup](Helpers/Regroup.lean) |
| **General** · When do isolated shifts of particle 1 add across finite source sets? | [Source claim](Claims/SourceRequest.lean) | [Division.sources](Chains/SourceInduction.lean) | [Partition](Helpers/Division.lean) |
| How does the amount read at the destination enter a curved-volume overlap? | [CombinedRequest.request](Claims/CombinedRequest.lean) | [FrameGravity.updatedOverlap](Chains/FrameGravity.lean) | [Transport](Helpers/FrameTransport.lean) and [volume](Helpers/FrameVolume.lean) |
| For the specified spherical trial, how far does particle 1 move on average? | [Probe.exteriorRequest](Claims/ExteriorRequest.lean) | [Probe.exterior](Chains/ParticleExterior.lean) | [Angular mean](Helpers/ParticleAngular.lean) and the shell integral in the main file |

[Interpretation and open questions](Chains/README.md) · [Rules](RULES.md) · [Model premises and direct consequences](PREMISES.md) · [Add a proof](CONTRIBUTING.md) · [Agent instructions](AGENTS.md)

## Where things go

| Location | Role |
|---|---|
| [Chains](Chains/README.md) | Main theorem for each question. |
| [Helpers](Helpers/README.md) | Supporting arguments with inputs and callers. |
| [Claims](Claims/README.md) | Independent statements and definitions. |
| [Shared](Shared/README.md) | Finite domain, joint states and internal returns used across the project. |
| [Checks](Checks/README.md) | Mathematical regressions kept separate from the physical chains. |
| [ProofChains.lean](ProofChains.lean) | Checks the registered statements and audits the transitive axioms of the chains, helpers and independent checks. |
| [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json) | Compiler, build targets and exact dependency revisions. |

## Verify the chains

From the repository root with Git and elan installed, run

```sh
cd proof-chains
lake exe cache get
lake build ProofChains
```

The first run needs network access for Lean and the packages. Use Lean 4.37.0-rc1 and locked Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. To see the axiom report again after a cached build, run `lake env lean ProofChains.lean` here. The check fails on transitive axioms outside `propext`, `Classical.choice` and `Quot.sound`. A build checks the mathematical implications. Applying them to a preparation requires separate evidence.

The pinned Lake build can warn that the frame files use traditional imports with module-system Mathlib. The reviewed declarations use the existing import style. Both the Lake build and the separate compiler check accept them.

## Earlier chains

The [site's Lean project](https://github.com/ChrisBergstromBeamish/yang-mass-gap/tree/616462df67e04b53b227ff9124e43bfa3a653740/docs/lean-proofs/lean) has a separate build. Browse its pinned [gravity](https://github.com/ChrisBergstromBeamish/yang-mass-gap/blob/616462df67e04b53b227ff9124e43bfa3a653740/docs/lean-proofs/lean/GravityChain.lean), [dark matter](https://github.com/ChrisBergstromBeamish/yang-mass-gap/blob/616462df67e04b53b227ff9124e43bfa3a653740/docs/lean-proofs/lean/DarkMatterChain.lean), [waves and Schrödinger](https://github.com/ChrisBergstromBeamish/yang-mass-gap/blob/616462df67e04b53b227ff9124e43bfa3a653740/docs/lean-proofs/lean/WaveFromAllPaths.lean), [geometry](https://github.com/ChrisBergstromBeamish/yang-mass-gap/blob/616462df67e04b53b227ff9124e43bfa3a653740/docs/lean-proofs/lean/GeometryPremise.lean), [paths](https://github.com/ChrisBergstromBeamish/yang-mass-gap/blob/616462df67e04b53b227ff9124e43bfa3a653740/docs/lean-proofs/lean/AllPossiblePaths.lean) and [collapse](https://github.com/ChrisBergstromBeamish/yang-mass-gap/blob/616462df67e04b53b227ff9124e43bfa3a653740/docs/lean-proofs/lean/CollapsePremise.lean) modules. Its four `D06_` files support the earlier gravity theorem. Its all-distance scaling assumptions need a domain check before reuse in a finite calculation. The [16D observation calculation](https://github.com/ChrisBergstromBeamish/yang-mass-gap/blob/main/docs/lean-proofs/observation-dark-16d-lean.html) is published separately. These links carry no new certification.

Use the [theory index](https://github.com/ChrisBergstromBeamish/A-Theory-of-Geometry-granularity-and-collapse) to locate sources. Follow the [repository requirements](../REQUIREMENTS.md). The local reconstruction is conditional on the regional inputs and placement. Deriving those inputs and the admitted outcomes from a specified physical wave remains a separate task.
