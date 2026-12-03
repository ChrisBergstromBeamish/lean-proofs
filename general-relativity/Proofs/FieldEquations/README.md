# FieldEquations

The field equations from the conservation laws, and where they part from general relativity's.

Each Lean file here has a file of physics proofs with the same name, in the same folder of the repository [physics-proofs](https://github.com/ChrisBergstromBeamish/physics-proofs). A physics proof is NOT load bearing: the Lean proof carries the result.

| Lean file | What it proves | Physics proofs |
|---|---|---|
| [OneBody.lean](OneBody.lean) | One body: the clock and the ruler, and Einstein's vacuum equations as a result | to be written |
| [SameClock.lean](SameClock.lean) | Two clocks run at the same rate exactly when the integral of f · dr between them is zero | [SameClock.md](https://github.com/ChrisBergstromBeamish/physics-proofs/blob/main/general-relativity/Proofs/FieldEquations/SameClock.md): 2 proofs |
| [CurvatureForm.lean](CurvatureForm.lean) | The curvature form | to be written |
| [SeveralBodies.lean](SeveralBodies.lean) | Several bodies, at first order | to be written |
| [TwoBodyCount.lean](TwoBodyCount.lean) | Two bodies: the readings beside them hold the pair's potential energy twice, the amount far away once | to be written |
| [Moving.lean](Moving.lean) | Forces taken at the same moment keep momentum | to be written |
| [BeyondL.lean](BeyondL.lean) | The one law on both sides of L | to be written |

Some proof names use an older word for the amount of energy. They are renamed in a later release.

## Requirements, in this folder

Results for one body, or for two bodies at first order, are particular cases of the claim about any arrangement of bodies; the audit lists them with the general statement each needs. The full requirements, with the ten questions every proof and every step has to pass: [REQUIREMENTS.md](../../../REQUIREMENTS.md).
