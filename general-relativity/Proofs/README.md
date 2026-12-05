# Proofs

The Lean proofs of this project: what each file proves, the form every proof takes, and the test every proof has to pass before it is written.

Each Lean proof has a physics proof: the same derivation written the way a physicist would write it, in the repository [physics-proofs](https://github.com/ChrisBergstromBeamish/physics-proofs), at the same path. A physics proof is NOT load bearing: the Lean proof carries the result.

## The two principles

The author, 3 December 2026:

> "Solve the general problems, and then you can show why we don't need to prove the specific instances."

> "Every single proof needs to be in the general case. If it's a specific case, then we need to flag it and bring it to my attenton"

1. **Fewest proofs.** A claim is proved once, in the general case. Every case of it is an instance, got by substitution, and needs no proof of its own.
2. **No special places.** There is no difference between inside and outside L, so no proof is confined to a region named by L, or by any other special place. Every mention of L refers to that.
3. **General all the way down.** The mathematics that carries a result is general, and so is every step of the argument that leads to it.
4. **Worked examples carry nothing.** A particular case with numbers is a substitution into a general result. Each one is reported to the author first, and the expectation is that they come only once the theory is complete.

## The form of a proof file

Every `.lean` file in this folder has these parts, in this order.

1. **The opening docstring.**
   - The claim the file carries, in one or two plain sentences, and the document that uses it.
   - The class the claim is about: every clock, every metric, every arrangement of bodies, every two places, every observer.
   - The premises, each with its label: DERIVED, OBSERVED, DEFINITION, HINT (the author's premise), IMPORT (taken from established physics), UNTRACED. General relativity's own statements are marked "comparison side". They are stated, and never assumed as ours.
   - What the file does not show, in so many words.
   - The line "Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`."
2. **The results.** One theorem for each claim. Its docstring says exactly what the statement says, no weaker and no stronger, with every hypothesis. Its name says what it shows. A lemma that only serves a result is a step of that result.
3. **The axioms.** The last section prints the axioms of every theorem. Each must rest on `propext`, `Classical.choice` and `Quot.sound` only.

A file is published only when:

- `lake build` succeeds;
- Lean's kernel checker (`lake env leanchecker`) replays it with no output;
- one independent reviewer, who did not write it, has read every statement against its docstring and against the documents that cite it;
- it has passed the test below.

## The stress test: ten questions before any proof is written

The purpose of the test is to stop new proofs from being invented. A proof is written only if it passes all ten, or if the author has said yes to it by name after it was flagged. The same test is run on every existing proof in an audit.

| | Question | The proof passes when |
|---|---|---|
| G1 | **Which claim does it carry?** | It names a line of a document's "proves here" list, or a claim of the main page. No claim, no proof. |
| G2 | **Is it already proved?** | No result in this folder gives it, alone, by substitution, or with others. If one does, the document calls that result instead, and the search is recorded. |
| G3 | **Is it the general case?** | The class the claim is about is written down, and the statement covers all of it. A proof for one clock, one solution, one power, one number, one arrangement, one shape (round, still) or one region, where the claim is about all of them, is SPECIFIC. It is flagged to the author before it is written. |
| G4 | **Does it single out a place?** | No hypothesis and no conclusion is confined to a region named by L or by another special place. |
| G5 | **Was it made to answer one objection?** | If so, it is the general statement that covers the objection's case, and the objection is shown as an instance of it. A proof of the objection's case alone does not pass. |
| G6 | **Is it weaker than what it replaces?** | It shows at least everything that the specific results it replaces showed. Nothing is watered down. |
| G7 | **Is it needed?** | Take it away, and some claim is left unproved. If nothing is left unproved, it is not written. |
| G8 | **Is it reported?** | The document reports its new proofs, N general and S specific, and its worked examples, W. All start at zero. Each specific proof and each worked example has the author's yes, by name. |
| G9 | **Does it get a physics proof?** | Only if it is in the smallest set of proofs that carries the documents. |
| G10 | **Is it reviewed against this test?** | Every reviewer's brief carries G1 to G9, and asks for a GENERAL or SPECIFIC verdict on each result cited. |

The full text of the requirements, with the author's words, is [REQUIREMENTS.md](../../REQUIREMENTS.md) at the top of this repository.

## The files

An audit of every result in this folder against the test is under way. Results it finds SPECIFIC will be marked here.

| Lean file | What it proves | Physics proofs |
|---|---|---|
| [General/](General/) | The general proofs, for an arbitrary distribution of energy: the general counterexamples of Document 1; the clock step from the conservation laws; the complete amount of energy; the bridge between two places; the curvature on M3,1; the law of gravity each observer writes; conservation as a condition on the curvature; the paths of free bodies and of light; the conversion of a length between observers and each observer's own surface | [General/README.md](General/README.md) |
| [Instances/](Instances/) | The instance files: each theorem applies a general theorem to a case's data and discharges its hypotheses; no physical step is proved there | [Instances/](https://github.com/ChrisBergstromBeamish/physics-proofs/tree/main/general-relativity/Proofs/Instances) |
| [Math/](Math/) | Pure mathematics that the general files call | none: mathematics only |
| [BianchiGeneral.lean](BianchiGeneral.lean) | GENERAL (review REV-7, 3 December 2026). General relativity's test passes for every metric: for every symmetric, invertible metric with three continuous derivatives on an open set, the contracted Bianchi identity holds, so the source read from the metric passes the test (`gr_test_passes_every_metric`) | [BianchiGeneral.md](https://github.com/ChrisBergstromBeamish/physics-proofs/blob/main/general-relativity/Proofs/BianchiGeneral.md): 4 proofs |
| [ConservationGeneral.lean](ConservationGeneral.lean) | GENERAL (review REV-7, 3 December 2026). Conservation for any arrangement and every moment (`ConservedOn`): conserved exactly when every observer's law holds 𝓜/f; one fixed number in every observer's law gives a clock rate of 1 and no force (`static_conserved_only_without_gravity`); the core of the amount of energy, f·g = (C²/2)·∇(f²) | [ConservationGeneral.md](https://github.com/ChrisBergstromBeamish/physics-proofs/blob/main/general-relativity/Proofs/ConservationGeneral.md): 8 proofs |
| [AnyClock.lean](AnyClock.lean) | GENERAL (review REV-7, 3 December 2026). The clock rate at any place: f = exp(−I), with I the integral of f · dr out to infinite distance, along any path, in any arrangement (`clock_eq_exp_neg_fdr_integral_path`) | [AnyClock.md](https://github.com/ChrisBergstromBeamish/physics-proofs/blob/main/general-relativity/Proofs/AnyClock.md): 4 proofs |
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

## Requirements, in this folder

Every theorem here is stated for the whole class its claim is about, and so is every step of its proof. A theorem for one clock, one solution, one body or one region is flagged to the author before any document uses it as a step.

THE NUMBER TEST (the author, 3 December 2026): "We CANNOT use a number. If we are using a number, then the work is not in the general sense." A statement or a step that uses a number is not general: one body, two bodies, one clock, one place, a power n = 1, a value such as r = 12L/7, the measured values of a chosen object. Write N bodies, N places, N clocks, every n, every r. One is allowed where it represents N point masses as one point mass (the author, 3 December 2026); a conversion to one observer's units stays as written. What passes the number test, and what never does (the author, 3 December 2026). It passes: a conversion to one observer's units; one point mass that represents N point masses; a number the mathematics produces (the 2 in L = 2G𝓜/C², an exponent, a factor ½); the number of continuous derivatives a statement needs; one time coordinate and three distance coordinates, a specific case the author allows ("we can have only one time coordinate and three distance coordinates"; Dimensions_Sketch.html shows the results for any number of distance coordinates); a number inside a transitive argument, "if and only iff it is required for the transitive argument", with the transitive argument made explicit and obvious; a specific case "if, and only if it shows that a specific use case that is commonly referenced in textbooks is invalid and names the general case that must be solved instead AND points to the general case"; labels (section numbers, dates, line numbers, names such as O1 and G3). It never passes: an approximation. "First order" and "second order" imply approximations; they are replaced by the general calculation, and flagged as probably an unnecessary argument about a specific case.

The full requirements, with the ten questions every proof and every step has to pass: [REQUIREMENTS.md](../../REQUIREMENTS.md).
