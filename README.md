# Lean proofs

**DOI (all versions):** [10.5281/zenodo.24789758](https://doi.org/10.5281/zenodo.24789758) · **v1.0.0:** [10.5281/zenodo.24789759](https://doi.org/10.5281/zenodo.24789759)

Proofs checked by computer, one folder for each project. Each folder is a Lean 4 project that builds by itself.

| Project | Folder | What it holds |
|---|---|---|
| General relativity | [general-relativity](general-relativity) | The proofs behind the documents on general relativity and the conservation laws |


## The requirements of the proofs

Every result here is carried by mathematics in the general sense, and so is every step that leads to it: it holds for every clock, every metric, N bodies in any arrangement, any places, not for a chosen case. A particular case is never proved on its own; it is an instance of a general result. Worked examples carry nothing, are reported to the author first, and are expected only once the theory is complete. A statement that X does not imply Y is proved by a general counterexample, a whole class on which X holds and Y fails; one toy calculation may illustrate it, marked in so many words as not load bearing and not required for the proof. There is no difference between inside and outside L. THE NUMBER TEST (the author, 3 December 2026): "We CANNOT use a number. If we are using a number, then the work is not in the general sense." A statement or a step that uses a number is not general: one body, two bodies, one clock, one place, a power n = 1, a value such as r = 12L/7, the measured values of a chosen object. Write N bodies, N places, N clocks, every n, every r. One is allowed where it represents N point masses as one point mass (the author, 3 December 2026); a conversion to one observer's units stays as written. What passes the number test, and what never does (the author, 3 December 2026). It passes: a conversion to one observer's units; one point mass that represents N point masses; a number the mathematics produces (the 2 in L = 2G𝓜/C², an exponent, a factor ½); the number of continuous derivatives a statement needs; one time coordinate and three distance coordinates, a specific case the author allows ("we can have only one time coordinate and three distance coordinates"; Dimensions_Sketch.html shows the results for any number of distance coordinates); a number inside a transitive argument, "if and only iff it is required for the transitive argument", with the transitive argument made explicit and obvious; a specific case "if, and only if it shows that a specific use case that is commonly referenced in textbooks is invalid and names the general case that must be solved instead AND points to the general case"; labels (section numbers, dates, line numbers, names such as O1 and G3). It never passes: an approximation. "First order" and "second order" imply approximations; they are replaced by the general calculation, and flagged as probably an unnecessary argument about a specific case. The full text, with the ten questions every proof and every step has to pass: [REQUIREMENTS.md](REQUIREMENTS.md).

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
