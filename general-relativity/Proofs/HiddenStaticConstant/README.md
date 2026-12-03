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

Each theorem here holds for every clock with the clock step unless its statement names one. Theorems for one clock (the clock of one law, one power) or for one number are particular cases; the audit lists them. The full requirements, with the ten questions every proof and every step has to pass: [REQUIREMENTS.md](../../../REQUIREMENTS.md).
