# Working in the 16D proof project

Read the [proof map](README.md), [repository requirements](../REQUIREMENTS.md), [rules](RULES.md), [premises and deductions](PREMISES.md) and [contributor workflow](CONTRIBUTING.md) first. If the full physics workspace is available, complete its common boot and use the assigned case and step. A public checkout alone can reproduce the Lean build. Report any unavailable source or review that limits a physical claim.

1. State the requested conclusion, domain, observable, scope, sources and caller. Recover prior results before designing a new proof.
2. Preserve the approved question in Claims. Confirm scoped checks, pseudocode and approval before implementation. Treat unverified facts as open. Separate model assumptions from deductions.
3. Check the complete joint 16D state in frame K inside the causal boundary. Derive the readout and identify the measure. Trace the constraints used by each step. Include F0 when an active force is involved.
4. Put the public theorem in Chains and its supporting results in Helpers. Link each new file from the map or a folder index. Register modules, types and axiom checks. Build from this folder with `lake build ProofChains`.
5. Report the declaration names, exact scope, checks, independent review, new premises and remaining gaps separately. Respect all pauses. Publish only when authorized. Keep the PR open for review unless asked to merge.

Use [the general exchange proof](Chains/ClosedSurface.lean) for a surface total. For particle 1 use [the general finite source criterion](Chains/SourceInduction.lean) to check isolated addition. The two-packet exterior result assumes a directional trial. A change to the number of admitted outcomes needs separate justification before identifying this trial with the physical wave.

## Before reviewing the local response

Read [the regional argument and its limits](Chains/README.md#recovering-particle-1-from-complete-regional-balances). State what is available on each complete candidate. Keep the joint domain fixed when a query region changes.

- For a nonzero contribution placed at one event with independently supplied other entries and transfers, use [Tagged.position](Chains/TaggedPosition.lean). Normalize within each draw. The amount may vary.
- For total readings alone, [LocalReadout.recover](Helpers/Recovery.lean) is the exact identification test for all conditional selections. [LocalReadout.exchange](Chains/LocalExchange.lean) tests a change of labels at fixed total readings.
- Distinguish an error in a Lean implication, a difference in the meaning of a reading, and missing physical evidence for a hypothesis. Cite the exact hypothesis. Check which other entries and transfers can be determined without knowing the sought position.
