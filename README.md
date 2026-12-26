# Lean proofs

**DOI (all versions):** [10.5281/zenodo.24789758](https://doi.org/10.5281/zenodo.24789758) · **v1.0.0:** [10.5281/zenodo.24789759](https://doi.org/10.5281/zenodo.24789759)

Proofs checked by computer, one folder for each project. Each folder is a Lean 4 project that builds by itself.

| Project | Folder | What it holds |
|---|---|---|
| General relativity | [general-relativity](general-relativity) | The proofs behind the documents on general relativity and the conservation laws |
| 16D proof chains | [proof-chains](proof-chains/README.md) | [General closed-surface conservation for any finite exchange history](proof-chains/Chains/README.md#general-closed-surface-conservation), [bare-wave energy and the limits of prediction](proof-chains/Chains/BareWave.md), finite source induction, frame update and a two-packet trial |
| Dark waves | [dark-return](dark-return/README.md) | [Interference of two routes, and the equal and opposite change in the rest of a closed system](dark-return/README.md#what-lean-proves), behind the article [When dark waves interfere](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/dark-matter/interference.html) |

**Start with the [proof map](proof-chains/README.md).** It links each claim to its Lean theorem, helpers, assumptions and remaining questions. Follow the [contributor guide](proof-chains/CONTRIBUTING.md) to add a proof. Agents start at [AGENTS.md](proof-chains/AGENTS.md).


**[Navier–Stokes radius test](proof-chains/Chains/NavierStokesRadius.md).** So, why don't we make the radius itself the unit of measurement?

<details>
<summary>The simple idea and how we debugged it</summary>

My original thought was, why are we trying to prove Navier–Stokes? Why don't we just prove $r$?

What is the absolute value of $r$?

If I tell you that the radius of a sphere is 1, how big is the sphere? You can't answer that question until I tell you what unit of measurement I'm using.

So, why don't we make the radius itself the unit of measurement?

Now, every radius is 1.

I can take a smaller radius $R$, make that my new unit of measurement, and repeat the process indefinitely. I can make $R$ arbitrarily small.

Let

```math
a=\frac{r}{R}
```

and consider what happens as $a\rightarrow\infty$.

We can apply the same logic to time, velocity, viscosity and every other quantity that depends on our choice of units.

The interesting question is what remains after we've removed all these arbitrary choices.

Can the dimensionless measurement get arbitrarily close to zero as we examine smaller and smaller regions?

That's the entire idea. We've reduced our original radius test to a single question that is independent of our choice of measurement units.

Lean establishes that these two questions are mathematically equivalent. Whether every admissible flow satisfies the resulting condition remains open.

**How we debugged it**

We spent more time building our own [verifier](https://github.com/ChrisBergstromBeamish/lean-obfuscation-detector) than we did writing the Lean code for this proof.

Why? Because I wanted to know if we'd proved what we set out to prove.

My favorite example is how we “proved” that 3 is less than 2. Obviously, it isn't.

[Here's what we actually did](https://github.com/ChrisBergstromBeamish/lean-obfuscation-detector/blob/343db0ee0fcd73c41ba626ad121d4707ddf6017d/domain_control.py#L73-L92). We asked Lean if every eligible number was **less than or equal to 2**. The eligible numbers were 0, 1, 2 and 3. Right away, you can see the problem. What about 3?

We left the question exactly as it was written and changed the definition of “eligible” in another file. Now the only eligible numbers were 0 and 1.

Lean accepted the proof. Our first verifier missed it too.

So we taught our verifier to go back and ask a very simple question. **Does 3 still count?**

Before the change, yes. After the change, no. [That's what our verifier caught](https://github.com/ChrisBergstromBeamish/lean-obfuscation-detector/blob/343db0ee0fcd73c41ba626ad121d4707ddf6017d/RELEASE_NOTES.md#L5-L28). The arithmetic was fine. We'd changed the question.

For the radius proof, we saved the original questions and definitions separately. When we moved two definitions into a different file, our verifier flagged both of them. We checked that only their location had changed, updated the paths and ran the checks again. Both passed with zero errors and zero warnings.

</details>

[The simple idea](proof-chains/Chains/NavierStokesRadius.md#the-simple-idea) · [How we debugged it](proof-chains/Chains/NavierStokesRadius.md#how-we-debugged-it) · [Run the verifier](proof-chains/Chains/NavierStokesRadius.md#reproduce-the-review)

## The requirements of the proofs

Every result here is carried by mathematics in the general sense, and so is every step that leads to it: it holds for every clock, every metric, N bodies in any arrangement, any places, not for a chosen case. A particular case is never proved on its own; it is an instance of a general result. Worked examples carry nothing, are reported to the author first, and are expected only once the theory is complete. A statement that X does not imply Y is proved by a general counterexample, a whole class on which X holds and Y fails; one toy calculation may illustrate it, marked in so many words as not load bearing and not required for the proof. There is no difference between inside and outside L. THE NUMBER TEST (the author, 3 December 2026): "We CANNOT use a number. If we are using a number, then the work is not in the general sense." A statement or a step that uses a number is not general: one body, two bodies, one clock, one place, a power n = 1, a value such as r = 12L/7, the measured values of a chosen object. Write N bodies, N places, N clocks, every n, every r. One is allowed where it represents N point masses as one point mass (the author, 3 December 2026); a conversion to one observer's units stays as written. What passes the number test, and what never does (the author, 3 December 2026). It passes: a conversion to one observer's units; one point mass that represents N point masses; a number the mathematics produces (the 2 in L = 2G𝓜/C², an exponent, a factor ½); the number of continuous derivatives a statement needs; one time coordinate and three distance coordinates, a specific case the author allows ("we can have only one time coordinate and three distance coordinates"; Dimensions_Sketch.html shows the results for any number of distance coordinates); a number inside a transitive argument, "if and only iff it is required for the transitive argument", with the transitive argument made explicit and obvious; a specific case "if, and only if it shows that a specific use case that is commonly referenced in textbooks is invalid and names the general case that must be solved instead AND points to the general case"; labels (section numbers, dates, line numbers, names such as O1 and G3). It never passes: an approximation. "First order" and "second order" imply approximations; they are replaced by the general calculation, and flagged as probably an unnecessary argument about a specific case. The full text, with the ten questions every proof and every step has to pass: [REQUIREMENTS.md](REQUIREMENTS.md).

## Physics proofs

For the general relativity project, each Lean proof has a physics proof: the same derivation, written the way a physicist would write it. The physics proofs are in the repository [physics-proofs](https://github.com/ChrisBergstromBeamish/physics-proofs), in the same folders, under the same names.

**A physics proof is NOT load bearing.** The Lean proof carries the result. The physics proof is there so that people and AI assistants can follow the logic and the physics. Where the two differ, the Lean proof leads.

A Lean file and its physics proofs have the same path. Only the repository and the ending differ:

```
lean-proofs/general-relativity/Proofs/HiddenStaticConstant/CountFromConservation.lean
physics-proofs/general-relativity/Proofs/HiddenStaticConstant/CountFromConservation.md
```

For the 16D project the [chain index](proof-chains/Chains/README.md) gives the physical interpretation and limits of each theorem.

## Check it yourself

Every certified theorem rests only on Lean's three standard axioms, `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` and no added axiom. The existing GitHub workflow covers general relativity. Use the [local build and axiom checks](proof-chains/README.md#verify-the-chains) for the 16D project. To rebuild general relativity locally, run the following commands.

```sh
cd general-relativity
lake exe cache get
lake build Gemini Proofs
```

Licence: Apache 2.0. Author: Chris Bergstrom.
