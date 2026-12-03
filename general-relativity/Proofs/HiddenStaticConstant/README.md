# HiddenStaticConstant

One number for the amount of energy, the same for every observer, does not keep the amount of energy constant.

Each Lean file here has a file of physics proofs with the same name, in the same folder of the repository [physics-proofs](https://github.com/ChrisBergstromBeamish/physics-proofs). A physics proof is NOT load bearing: the Lean proof carries the result.

| Lean file | What it proves | Physics proofs |
|---|---|---|
| [Basic.lean](Basic.lean) | The definitions | [Basic.md](https://github.com/ChrisBergstromBeamish/physics-proofs/blob/main/general-relativity/Proofs/HiddenStaticConstant/Basic.md): 13 proofs |
| [WorkedFall.lean](WorkedFall.lean) | A reading frozen at one observer's value, in a worked fall | [WorkedFall.md](https://github.com/ChrisBergstromBeamish/physics-proofs/blob/main/general-relativity/Proofs/HiddenStaticConstant/WorkedFall.md): 5 proofs |
| [StaticConstant.lean](StaticConstant.lean) | The clock that the constant gives | [StaticConstant.md](https://github.com/ChrisBergstromBeamish/physics-proofs/blob/main/general-relativity/Proofs/HiddenStaticConstant/StaticConstant.md): 5 proofs |
| [FunctionPutBack.lean](FunctionPutBack.lean) | The clock that the variable gives | [FunctionPutBack.md](https://github.com/ChrisBergstromBeamish/physics-proofs/blob/main/general-relativity/Proofs/HiddenStaticConstant/FunctionPutBack.md): 4 proofs |
| [Schwarzschild.lean](Schwarzschild.lean) | Schwarzschild's form inside L | to be written |
| [SchwarzschildRulers.lean](SchwarzschildRulers.lean) | Inside L no ruler of any kind keeps the amount of energy of two bodies, between any two places | [SchwarzschildRulers.md](https://github.com/ChrisBergstromBeamish/physics-proofs/blob/main/general-relativity/Proofs/HiddenStaticConstant/SchwarzschildRulers.md): 2 proofs |
| [AgreementIsNotConfirmation.lean](AgreementIsNotConfirmation.lean) | Outside one body Schwarzschild's solution carries the variable, not the constant | [AgreementIsNotConfirmation.md](https://github.com/ChrisBergstromBeamish/physics-proofs/blob/main/general-relativity/Proofs/HiddenStaticConstant/AgreementIsNotConfirmation.md): 2 proofs |
| [Damage.lean](Damage.lean) | Where the constant does its damage | to be written |
| [InverseSquare.lean](InverseSquare.lean) | The inverse square | [InverseSquare.md](https://github.com/ChrisBergstromBeamish/physics-proofs/blob/main/general-relativity/Proofs/HiddenStaticConstant/InverseSquare.md): 9 proofs |
| [CountFromConservation.lean](CountFromConservation.lean) | The constant keeps the amount of energy constant only where no force acts | [CountFromConservation.md](https://github.com/ChrisBergstromBeamish/physics-proofs/blob/main/general-relativity/Proofs/HiddenStaticConstant/CountFromConservation.md): 3 proofs |
| [CountPower.lean](CountPower.lean) | Conservation requires the variable with the power 1 | [CountPower.md](https://github.com/ChrisBergstromBeamish/physics-proofs/blob/main/general-relativity/Proofs/HiddenStaticConstant/CountPower.md): 12 proofs |

Some proof names use an older word for the amount of energy. They are renamed in a later release.

## Requirements, in this folder

Each theorem here holds for every clock with the clock step unless its statement names one. A theorem that uses a number (one clock, one law, a power n = 1, a value of r, one body) fails the number test; the audit lists them.

THE NUMBER TEST (the author, 3 December 2026): "We CANNOT use a number. If we are using a number, then the work is not in the general sense." A statement or a step that uses a number is not general: one body, two bodies, one clock, one place, a power n = 1, a value such as r = 12L/7, the measured values of a chosen object. Write N bodies, N places, N clocks, every n, every r. One is allowed where it represents N point masses as one point mass (the author, 3 December 2026); a conversion to one observer's units stays as written. What passes the number test, and what never does (the author, 3 December 2026). It passes: a conversion to one observer's units; one point mass that represents N point masses; a number the mathematics produces (the 2 in L = 2G𝓜/C², an exponent, a factor ½); the number of continuous derivatives a statement needs; one time coordinate and three distance coordinates, a specific case the author allows ("we can have only one time coordinate and three distance coordinates"; Dimensions_Sketch.html shows the results for any number of distance coordinates); a number inside a transitive argument, "if and only iff it is required for the transitive argument", with the transitive argument made explicit and obvious; a specific case "if, and only if it shows that a specific use case that is commonly referenced in textbooks is invalid and names the general case that must be solved instead AND points to the general case"; labels (section numbers, dates, line numbers, names such as O1 and G3). It never passes: an approximation. "First order" and "second order" imply approximations; they are replaced by the general calculation, and flagged as probably an unnecessary argument about a specific case.

The full requirements, with the ten questions every proof and every step has to pass: [REQUIREMENTS.md](../../../REQUIREMENTS.md).
