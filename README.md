# Lean proofs

**DOI (all versions):** [10.5281/zenodo.24789758](https://doi.org/10.5281/zenodo.24789758) · **v1.0.0:** [10.5281/zenodo.24789759](https://doi.org/10.5281/zenodo.24789759)

Proofs checked by computer, one folder for each project. Each folder is a Lean 4 project that builds by itself.

| Project | Folder | What it holds |
|---|---|---|
| General relativity | [general-relativity](general-relativity) | The proofs behind the documents on general relativity and the conservation laws |

## Physics proofs

Each Lean proof has a physics proof: the same derivation, written the way a physicist would write it. The physics proofs are in the repository [physics-proofs](https://github.com/ChrisBergstromBeamish/physics-proofs), in the same folders, under the same names.

**A physics proof is NOT load bearing.** The Lean proof carries the result. The physics proof is there so that people and AI assistants can follow the logic and the physics. Where the two differ, the Lean proof leads.

A Lean file and its physics proofs have the same path. Only the repository and the ending differ:

```
lean-proofs/general-relativity/Proofs/HiddenStaticConstant/CountFromConservation.lean
physics-proofs/general-relativity/Proofs/HiddenStaticConstant/CountFromConservation.md
```

Each folder of Lean files has a README that links every file to its physics proofs.

## Check it yourself

Every certified theorem rests only on Lean's three standard axioms, `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` and no added axiom. GitHub rebuilds a project from a clean machine on every change to it. To rebuild one on your own machine:

```sh
cd general-relativity
lake exe cache get
lake build Gemini Proofs
```

Licence: Apache 2.0. Author: Chris Bergstrom.
