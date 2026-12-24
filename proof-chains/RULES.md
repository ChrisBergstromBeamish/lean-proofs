# Calculation rules

[Proof map](README.md) · [Repository proof requirements](../REQUIREMENTS.md) · [Model premises](PREMISES.md) · [16D numerical specification](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/constraints/numerical-specification.html)

Use the global checks throughout, including intermediate work. Carry each narrower check into every caller that depends on it. In a review, name the rule, the specification section and the exact Lean hypothesis, proof or outstanding obligation. Unknown inputs stay open. This is the public reference for these chains, drawn from the project rules of 23 December 2026.

| ID | Scope | Rule | Check |
|---|---|---|---|
| CALC-01 | Global | Every calculation uses the finite universe inside the causal boundary. | State the admitted domain. Check all inputs, operations and outputs against it. |
| CALC-02 | Global | Do all work in our 16D Geometry, with Granularity and Collapse. This includes examples, diagnostics, simulations, integrals and Lean proofs. | Show the 16D inputs and operations. Derive every readout from them. Stop if that connection is missing. |
| CALC-03 | Global | Check the 16D Numerical Specification for each step. Keep each constraint within its stated scope. | Cite applicable rules and evidence. Leave missing inputs open. A reference value, example or conditional result cannot fill a gap. |
| CALC-04 | Global | Give each participant its own 16 coordinates in one joint state. Respect both linked returns on each internal argument. | Check the quotient, pure periods and zero return mismatch for every applicable profile. Preserve correlations. |
| CALC-05 | Internal modes | Check closure and any required standing wave separately. Occupied surviving modes have nonzero amplitude. | For opposite harmonics at one nonzero frequency, fixed nodes require equal nonzero magnitudes and fixed relative phase. Keep the general interacting test open. |
| CALC-06 | Complete packets | Test action once per complete packet using Q = z†Kz = Nℏ, with K = U†U including interference. Flag the calibration condition in GRN-028. | Empty means b = 0 and N = 0. Occupation requires a positive integer N. Coherent shares may be fractional. |
| CALC-07 | Granularity tensor at fixed positive action | Normalize the complete wave and project out its phase direction before forming the action tensor. | Verify unit norm, antisymmetry, zero diagonal and closure. Keep external, mixed and internal entries. General rank is open. |
| CALC-08 | Every candidate update | Evaluate complete energy independently for each candidate, even at zero probability, in one reference convention. | Include every contribution once. Require 𝓜[Ψ⁺_λ] − 𝓜[Ψ] = 0 for every permitted λ. Check each separately imposed balance. An average cannot establish this. |
| CALC-09 | Configuration admission | Test geometry, complete packets, conservation and joint compatibility together. Include CALC-12 for active force responses. | Any required failure rejects. All required tests must pass to admit. Otherwise an unknown leaves admission unresolved. Check correlations and observations. |
| CALC-10 | Collapse probabilities | Sum indistinguishable route amplitudes before squaring. Add squared magnitudes across orthogonal endpoints in disjoint, exhaustive classes. Include physical volume once. | Rejected candidates and exact cancellations contribute zero. Require 0 < Z < ∞ and probabilities in [0, 1] summing to one. At Z = 0 stop. |
| CALC-11 | Each collapse | Select one whole admitted configuration with positive probability. Update the correlated state together. | Verify one selection, with no independent coordinate or receiver draws. Distinguish advancing temporal labels from redistributing the wave. |
| CALC-12 | Active force responses | F0 is an additional model premise for gravity, electrostatic, weak and strong forces. Recompute each response to changed source data at the same reference time on the same joint 16D candidate before assigning probabilities. | Require Δt_force = 0 s at every admitted separation, including coincidence and zero-probability candidates. Check shared domains. A known inactive pair is exempt. Unknown activity stays open. |
| CALC-13 | Global | Name the reporting observer K for every physical calculation. Convert readings to common units before combining them. | Identify the same system, domain and reference time. Track clock, rulers, scale and ε together. Keep conserved total and local reading distinct. |
| CALC-14 | Frame changes and work integrals | Recompute the local representation and amount at every step. For stationary platforms Γ(P,Q) = f(P)/f(Q) takes m(P) to m(Q). | Label endpoints. Check positive factors, work convention, intermediate cancellation, boundary and curved volume independently. Identify what changes in time. |

## How to trace an application

| Scope | What to inspect |
|---|---|
| CALC-01 to 04, 13 | [Shared domain](Shared/FrameDomain.lean). Region is bounded. A physical caller must justify the causal boundary, K, time, units and the admitted subset. Check the [constraint set](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/constraints/numerical-specification.html#s1) and unresolved parameters. |
| CALC-05 to 09 | [Standing waves](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/constraints/numerical-specification.html#s3), [complete packets](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/constraints/numerical-specification.html#s4), [conservation](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/constraints/numerical-specification.html#s6), [admission](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/constraints/numerical-specification.html#s7). Neither chain constructs the physical joint state. Check the granularity tensor when used. |
| CALC-10 to 12 | [Collapse probabilities](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/constraints/numerical-specification.html#s8), [collapse](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/constraints/numerical-specification.html#s9), [F0](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/constraints/numerical-specification.html#F0). Compare [the trial](Claims/ParticleRequest.lean) with the admitted distribution. The force response and trigger are external to that calculation. |
| CALC-13 to 14 | [Transport](Claims/TransportRequest.lean) supplies the clock and calibration hypotheses. [Combined request](Claims/CombinedRequest.lean) supplies the destination volume convention. |

## Adding a rule

Say “Make this a rule” and give its scope, what must hold and how to test it. For example, the finite causal boundary is global under CALC-01. Reuse the project ID, cite the source and check the affected callers. Keep new physical assumptions in [Model premises](PREMISES.md). A constraint alone cannot certify an observation.
