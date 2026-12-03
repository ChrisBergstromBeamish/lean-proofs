# Proofs

The proofs of this project, and where the physics proof of each is.

A physics proof is the same derivation written the way a physicist would write it. It is NOT load bearing: the Lean proof carries the result.

| Lean file | What it proves | Physics proofs |
|---|---|---|
| [ConservationDoesNotImplyEinstein.lean](ConservationDoesNotImplyEinstein.lean) | "Einstein's field equations follow from the conservation laws alone" is false | to be written |
| [GRConservation.lean](GRConservation.lean) | General relativity's definition of conservation is incorrect: its test holds for every round, still clock and ruler | [GRConservation.md](https://github.com/ChrisBergstromBeamish/physics-proofs/blob/main/general-relativity/Proofs/GRConservation.md): 3 proofs |
| [GRConservationLong.lean](GRConservationLong.lean) | The test passes where the amount of energy is too small, where it is constant and where it is too large | [GRConservationLong.md](https://github.com/ChrisBergstromBeamish/physics-proofs/blob/main/general-relativity/Proofs/GRConservationLong.md): 4 proofs |
| [GRConservationValues.lean](GRConservationValues.lean) | At r = 12L/7 the three amounts of energy are (17/24)𝓜, 𝓜 and 2𝓜; with the source set to zero the test is Einstein's vacuum equations and nothing more | to be written |
| [GRConservationQuadrupole.lean](GRConservationQuadrupole.lean) | The closed-surface test passes a clock that no law of gravity gives and that no move of the body gives | [GRConservationQuadrupole.md](https://github.com/ChrisBergstromBeamish/physics-proofs/blob/main/general-relativity/Proofs/GRConservationQuadrupole.md): 3 proofs |
| [EinsteinCorrected.lean](EinsteinCorrected.lean) | The corrected derivation: the variable in the place of the constant, with Einstein's vacuum equations as a result | to be written |
| [Spine.lean](Spine.lean) | The corrected derivation in eight steps | to be written |
| [HiddenStaticConstant/](HiddenStaticConstant/) | One number for every observer does not keep the amount of energy constant | [HiddenStaticConstant/](https://github.com/ChrisBergstromBeamish/physics-proofs/tree/main/general-relativity/Proofs/HiddenStaticConstant): 55 proofs |
| [FieldEquations/](FieldEquations/) | The field equations from the conservation laws, and where they part from general relativity's | [FieldEquations/](https://github.com/ChrisBergstromBeamish/physics-proofs/tree/main/general-relativity/Proofs/FieldEquations): 2 proofs |
| [Frames/](Frames/) | The size of a frame of reference: zero work between its places | to be written |
| [SR/](SR/) | Special relativity at one place, from frame independence and the conservation laws | to be written |
| [Odds/](Odds/) | The odds of the collapse in curved space | to be written |
| [CausalBoundary/](CausalBoundary/) | Read speeds and the clock rate, at one place | to be written |

Some proof names use an older word for the amount of energy. They are renamed in a later release.
