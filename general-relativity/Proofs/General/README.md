# General

The general proofs: each holds for an arbitrary distribution of energy, at every place and moment, with no number that picks a case. The documents link to the files of this folder by the addresses the files will have; a file that is not here yet is still being written.

Each Lean file here has a file of physics proofs with the same name, in the same folder of the repository [physics-proofs](https://github.com/ChrisBergstromBeamish/physics-proofs). A physics proof is NOT load bearing: the Lean proof carries the result.

| Lean file | What it proves | Physics proofs |
|---|---|---|
| [DoesNotImply.lean](DoesNotImply.lean) | Conservation and the contracted Bianchi identity do not give Einstein's equations, for every metric with three continuous derivatives and every nonzero multiple of the inverse metric added to the source (`conservation_and_bianchi_do_not_give_einstein`). General relativity's test passes and the one fixed number is not conserved, for every still arrangement of clock rate and rulers with a force somewhere (`gr_test_passes_and_amount_not_conserved`). Built, replayed by Lean's kernel checker; independent review to come | to be written |

## Requirements, in this folder

Every theorem here is stated for the whole class its claim is about, and so is every step of its proof (the author, 3 December 2026: "Every lean proof must prove that it is general."). The full requirements, with the author's words: [REQUIREMENTS.md](../../../REQUIREMENTS.md).
