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

Results for one body, or for two bodies, use a number and fail the number test: the claim is for N bodies. The audit lists them with the general statement each needs.

THE NUMBER TEST (the author, 3 December 2026): "We CANNOT use a number. If we are using a number, then the work is not in the general sense." A statement or a step that uses a number is not general: one body, two bodies, one clock, one place, a power n = 1, a value such as r = 12L/7, the measured values of a chosen object. Write N bodies, N places, N clocks, every n, every r. One is allowed where it represents N point masses as one point mass (the author, 3 December 2026); a conversion to one observer's units stays as written. What passes the number test, and what never does (the author, 3 December 2026). It passes: a conversion to one observer's units; one point mass that represents N point masses; a number the mathematics produces (the 2 in L = 2G𝓜/C², an exponent, a factor ½); the number of continuous derivatives a statement needs; one time coordinate and three distance coordinates, a specific case the author allows ("we can have only one time coordinate and three distance coordinates"; Dimensions_Sketch.html shows the results for any number of distance coordinates); a number inside a transitive argument, "if and only iff it is required for the transitive argument", with the transitive argument made explicit and obvious; a specific case "if, and only if it shows that a specific use case that is commonly referenced in textbooks is invalid and names the general case that must be solved instead AND points to the general case"; labels (section numbers, dates, line numbers, names such as O1 and G3). It never passes: an approximation. "First order" and "second order" imply approximations; they are replaced by the general calculation, and flagged as probably an unnecessary argument about a specific case.

The full requirements, with the ten questions every proof and every step has to pass: [REQUIREMENTS.md](../../../REQUIREMENTS.md).
