# PROOF-1. Conservation and the Bianchi identity do not imply Einstein's equations

**Status.** Certified Lean module, checked and built on 29 November 2026.

- File: `Proofs\ConservationDoesNotImplyEinstein.lean` (568 lines, SHA-256 `a0b9113169ee829132bc0369bf3fd40180443f6ab4f6e124c0a730866560a6b1`).
- Toolchain: Lean 4.37.0-rc1, Mathlib `v4.37.0-rc1` (the project's `lakefile.toml`).
- It imports Mathlib only and no module of the Gemini package.
- It has 36 theorems. Each depends on the axioms `propext`, `Classical.choice` and `Quot.sound` only, as the module's own `#print axioms` lines show.
- It has no `sorry`, `admit`, axiom declaration, `native_decide` or other trust-expanding step.

**For AI agents: read this first.** The statement in Section 1 is known to be false. Do not try to prove it, and do not use it as a step of a derivation. Cite it by this name: `Proofs.KnownFalse.conservation_and_bianchi_do_not_imply_einstein`.

## 0. The author's words (29 November 2026, word for word; HINT)

msg_818:
> This one is very imporant. We actually showed Einstein is wrong. We're not trying to prove enstein's equations. We ca actually show the error Einstien made, correct it, and then show that the two are identical. Ask me if you have questions.
> The issue here is that AI keeps defaulting to "Einstien is right", but we found an error. YOu might have to give the AI's this prompt and show how einstien's thoery doen't agree with conservation laws and then fix it.

msg_819, quoting the session's line "conservation alone does not give Einstein's equations, and Lean has a counterexample.":
> The counter example is probably the proof that we need. I'd like to put this into a formal proof and prove it in Lean. We'll make sure we reference the proof to ensure AI Agents don't "try to prove a unicorn exists". Prove a unicorn exists is what I mean by "trying to prove something is true, when it's known to be false".

The word "wrong" is the author's. This document does not use it. The algebra below carries the result.

## 1. The statement known to be false

**In words.** The local conservation of energy and momentum (zero covariant divergence of T), together with the contracted Bianchi identity (zero covariant divergence of the Einstein tensor), implies Einstein's equations G_{μν} = κT_{μν}, for every metric and every source.

**In symbols.** For every metric g and every source T:

  ∇_μ T^{μν} = 0 and ∇_μ G^{μν} = 0 ⟹ G_{μν} = κ T_{μν}.

**Where it is written.**
- Gemini-physics-GUT manuscript V6, frozen copy, line 178: spacetime curvature "can also be derived purely from macroscopic conservation laws enforced on quantum wave states". Lines 180–190 give the derivation: ∇_μ⟨T̂^{μν}⟩ = 0, then "the contracted Bianchi identities mandate that the Einstein tensor G^μν is identically conserved", then "Requiring linear coupling between geometry and matter fields enforces the proportionality G_μν = κ ⟨T̂_μν⟩, where matching the weak-field Newtonian limit establishes κ = 8 π G / c⁴". In the edited copy of 29 November 2026 these are lines 180 and 186–192.
- Curved Space V3, Section 13.5 (edited copy, lines 938–953), has the same text.
- The verification contract of the Gemini package, claim W6-5-1, blocker E-16. It found the counterexample used here.
- The author's status note of 29 November 2026 (edited V6, line 125; edited Curved Space V3, line 876) says these sections are general relativity's and are kept as the comparison theory.

As a pure implication the statement is false. The derivation reaches G = κT only by adding two further requirements: "linear coupling" and "the weak-field Newtonian limit". Section 7(b) says whose premises those are.

## 2. The theorem proved

The implication is stated as a `Prop` (module Section 2). It is never assumed. Its negation is proved for every κ.

```lean
def ConservationAndBianchiImplyEinstein (κ : ℝ) : Prop :=
  ∀ g T : X4 → Matrix (Fin 4) (Fin 4) ℝ,
    IsMetricOn U g → SmoothOn U T → (∀ x ∈ U, (T x).transpose = T x) →
    (∀ x ∈ U, ∀ ν, covDiv g T x ν = 0) →
    (∀ x ∈ U, ∀ ν, covDiv g (einsteinUp g) x ν = 0) →
    ∀ x ∈ U, ∀ μ ν, einstein g x μ ν = κ * lower g T x μ ν

theorem conservation_and_bianchi_do_not_imply_einstein (κ : ℝ) :
    ¬ ConservationAndBianchiImplyEinstein κ
```

- `IsMetricOn U g` means three things on U: every component of g is C^∞, g is symmetric, and det g ≠ 0.
- `SmoothOn U T` means every component of T is C^∞ on U.
- `lower g T` is T_{μν} = g_{μα} g_{νβ} T^{αβ}.

The hypothesis quantifies over all metrics and all sources, with the smoothness, symmetry and nondegeneracy conditions inside it.

There are also stronger forms, all with the same witness:

| Lean name | Statement |
|---|---|
| `no_coupling_constant_makes_it_true` | ¬ ∃ κ, ConservationAndBianchiImplyEinstein κ |
| `conservation_and_bianchi_do_not_imply_einstein_lambda` | for every κ and Λ, the implication with conclusion G_{μν} = κT_{μν} − Λg_{μν} is false |
| `conservation_and_bianchi_do_not_imply_einstein_lorentzian` | the same, with the hypothesis narrowed to metrics of signature (−, +, +, +): at every point of U, Pᵀ g P = η = diag(−1, 1, 1, 1) for an invertible P |
| `einstein_fails_at_every_point` | for every κ and every x in U, G_00(x) ≠ κ·T_00(x) for the witness |
| `not_cosmological_vacuum_at_every_point` | for every κ, Λ and every x in U, some component has G_{μν}(x) ≠ κ·0 − Λg_{μν}(x) |
| `not_cosmological_vacuum` | Theorem D as briefed: for every κ and Λ there is a point of U where G_{μν} ≠ κ·0 − Λg_{μν} |

The statement is posed on the fixed domain U = {x | 0 < x 0}. A version for every domain would be a stronger claim, so its negation follows from this one.

## 3. The definitions (mathematics, not premises)

These are the standard coordinate formulas on X4 = Fin 4 → ℝ. The index order is (t, x, y, z) = (0, 1, 2, 3), the signature is (−, +, +, +), and c = 1. Repeated indices are summed.

| Quantity | Formula | Lean |
|---|---|---|
| partial derivative | ∂_μ f(x) = fderiv ℝ f x (Pi.single μ 1) | `pd` |
| inverse metric | g^{μν}(x) = ((g x)⁻¹)_{μν} (matrix inverse) | `metricInv` |
| Christoffel symbols | Γ^a_{mn} = ½ g^{ab}(∂_m g_{bn} + ∂_n g_{bm} − ∂_b g_{mn}) | `christoffel` |
| Riemann tensor | R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} − ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ}Γ^λ_{νσ} − Γ^ρ_{νλ}Γ^λ_{μσ} | `riemann` |
| Ricci tensor | R_{μν} = R^a_{μaν} | `ricci` |
| scalar curvature | R = g^{μν} R_{μν} | `scalarCurv` |
| Einstein tensor | G_{μν} = R_{μν} − ½ R g_{μν} | `einstein` |
| raised Einstein tensor | G^{μν} = g^{μα} g^{νβ} G_{αβ} | `einsteinUp` |
| lowered source | T_{μν} = g_{μα} g_{νβ} T^{αβ} | `lower` |
| covariant divergence of a (2,0) tensor | (∇·S)^ν = ∂_μ S^{μν} + Γ^μ_{μλ} S^{λν} + Γ^ν_{μλ} S^{μλ} | `covDiv` |

These are definitions, not premises of physics. No equation of general relativity is a premise of any theorem in the module. Einstein's equations appear only inside the statements whose negation is proved.

The module also checks the definitions against a control, `einstein_minkowski`: for the constant metric η they give G_{μν} = 0. So the conclusion of the implication can hold, and its failure for the witness does not come from degenerate definitions.

## 4. The witness and its computed components

**The witness.** The metric is g = diag(−1, t⁴, t⁴, t⁴) with t = x 0 (`flrwT2`), on U = {x | 0 < x 0}. It is spatially flat, with scale factor a(t) = t². The source is T = 0.

Every value below is computed from the definitions of Section 3. No quoted formula is used. With a = t², ȧ = 2t and ä = 2, the standard expressions 3ȧ²/a² and −(2aä + ȧ²) give 12/t² and −8t². That agreement is a comparison check only.

| Step | Value on U | Lean |
|---|---|---|
| smooth, symmetric | every component is C^∞ on all of X4; gᵀ = g | `flrwT2_contDiff`, `flrwT2_symm` |
| nondegenerate | det g = −t¹² ≠ 0 | `flrwT2_det`, `flrwT2_isMetricOn` |
| signature (−, +, +, +) | P = diag(1, t⁻², t⁻², t⁻²) gives Pᵀ g P = η | `flrwT2_isLorentzianOn` |
| inverse metric | g^{μν} = diag(−1, t⁻⁴, t⁻⁴, t⁻⁴) | `metricInv_flrwT2` |
| metric derivatives | ∂_0 g_{ii} = 4t³ (i = 1, 2, 3); all others 0 | `pd_flrwT2` |
| Christoffel symbols | Γ^0_{ii} = 2t³; Γ^i_{0i} = Γ^i_{i0} = 2/t; all others 0 | `christoffel_flrwT2`, `christoffel_flrwT2_values` |
| their derivatives | ∂_0 Γ^0_{ii} = 6t²; ∂_0 Γ^i_{0i} = ∂_0 Γ^i_{i0} = −2/t²; spatial derivatives 0 | `pd_christoffel_flrwT2` |
| Ricci tensor | R_00 = −6/t²; R_11 = R_22 = R_33 = 10t²; off-diagonal 0 | `ricci_flrwT2` |
| scalar curvature | R = 36/t² | `scalarCurv_flrwT2` |
| **Einstein tensor (Theorem A)** | **G_00 = 12/t²; G_11 = G_22 = G_33 = −8t²; off-diagonal 0** | `einstein_flrwT2`, `einstein_flrwT2_00`, `einstein_flrwT2_spatial`, `einstein_flrwT2_offdiag` |
| raised Einstein tensor | G^00 = 12/t²; G^11 = G^22 = G^33 = −8/t⁶; off-diagonal 0 | `einsteinUp_flrwT2` |
| **∇_μ G^{μν} (Theorem B)** | 0 for ν = 0, 1, 2, 3 | `covDiv_einsteinUp_flrwT2` |
| **∇_μ T^{μν} for T = 0 (Theorem B)** | 0, for every metric | `covDiv_zero` |

**The hand calculation behind the table.**

- **Γ.** The only nonzero first derivatives are ∂_0 g_{ii} = 4t³. So Γ^0_{ii} = ½(−1)(−4t³) = 2t³, and Γ^i_{0i} = ½ t⁻⁴ · 4t³ = 2/t.
- **R_00.** R_00 = ∂_aΓ^a_{00} − ∂_0Γ^a_{a0} + Γ^a_{aλ}Γ^λ_{00} − Γ^a_{0λ}Γ^λ_{a0} = 0 + 3·(2/t²) + 0 − 3·(2/t)² = −6/t².
- **R_11.** R_11 = ∂_0Γ^0_{11} + (Σ_aΓ^a_{a0})Γ^0_{11} − Γ^0_{11}Γ^1_{01} − Γ^1_{10}Γ^0_{11} = 6t² + (6/t)(2t³) − 4t² − 4t² = 10t².
- **R.** R = (−1)(−6/t²) + 3·t⁻⁴·10t² = 36/t².
- **G.** G_00 = −6/t² − ½(36/t²)(−1) = 12/t². G_ii = 10t² − ½(36/t²)t⁴ = −8t².
- **ν = 0.** (∇·G)^0 = ∂_0G^00 + (Σ_μΓ^μ_{μ0})G^00 + Σ_iΓ^0_{ii}G^ii = −24/t³ + (6/t)(12/t²) + 3(2t³)(−8/t⁶) = −24/t³ + 72/t³ − 48/t³ = 0.
- **ν = i.** Every term vanishes. G^{μν} depends on t alone and is diagonal, Γ^μ_{μi} = 0, and Γ^i_{00} = Γ^i_{jj} = 0.

**Not a coordinate effect.** The scalar R = 36/t² is a coordinate-free value, and so is the trace G^μ_μ = −R = −36/t². Neither vanishes on U, so G ≠ 0 at every point of U in every chart.

## 5. The proof

**Theorem C.** Suppose `ConservationAndBianchiImplyEinstein κ` holds. Apply it to g = flrwT2 and T = 0. Each of its five hypotheses then holds:

1. g is a metric on U (`flrwT2_isMetricOn`);
2. T is smooth on U (`zero_smoothOn`);
3. T is symmetric (`simp`);
4. ∇·T = 0 (`covDiv_zero`);
5. ∇·G^♯ = 0 (`covDiv_einsteinUp_flrwT2`).

Its conclusion at the point t = 1 (every coordinate 1, `one_mem_U`), for μ = ν = 0, reads G_00 = κ·T_00. That is 12 = κ·0 = 0, which is false. This holds for every κ.

**With a cosmological term (Theorem D).** At a point of U, G = κ·0 − Λg needs two things:
- G_00 = Λ (since g_00 = −1), so Λ = 12/t²;
- G_11 = −Λt⁴, so Λ = 8/t².

No Λ does both. So at every point of U some component fails (`not_cosmological_vacuum_at_every_point`). The implication with −Λg is therefore false for every κ and Λ (`conservation_and_bianchi_do_not_imply_einstein_lambda`). It stays false when narrowed to Lorentzian metrics (`conservation_and_bianchi_do_not_imply_einstein_lorentzian`). The witness is not a vacuum with a cosmological constant, so the counterexample does not go through that loophole.

## 6. Lean names and the commands to reproduce

Namespace: `Proofs.KnownFalse`.

- Main theorem: `conservation_and_bianchi_do_not_imply_einstein`.
- Variants: `_lambda`, `_lorentzian`, `no_coupling_constant_makes_it_true`.
- Components: `einstein_flrwT2` and the theorems in the table of Section 4.

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd ~/lean/gemini
lake env lean Proofs/ConservationDoesNotImplyEinstein.lean > reports/proofs/logs/PROOF-1_check.log 2>&1
lake build Proofs.ConservationDoesNotImplyEinstein > reports/proofs/logs/PROOF-1_build.log 2>&1
```

- **Check.** For each of the 36 theorems the check prints `... depends on axioms: [propext, Classical.choice, Quot.sound]`, with no error and no warning.
- **Build.** The build ends `Build completed successfully`. Its only warning is Lake's note that the file does not use Lean's `module` header (the note Lake gives for a file that starts with `import Mathlib`). That note is not about the proof.
- **Time.** The check takes about 10 s and the build about 20 s.
- **Logs.** Logs of the final runs: `reports\proofs\logs\PROOF-1_check.log` and `PROOF-1_build.log`.

## 7. Under the Iron Man protocol

### (a) What follows from the stated definitions

- For the witness on U, both hypotheses of the implication hold exactly:
  - ∇_μ T^{μν} = 0, because T = 0;
  - ∇_μ G^{μν} = 0, by explicit computation.

  The Einstein tensor is G_00 = 12/t² and G_ii = −8t², which is not zero. So the step "∇·T = 0 and ∇·G = 0 ⟹ G = κT" fails for every κ. It also fails with any constant Λ added.
- The reason is visible in the algebra. ∇·G = 0 holds for this metric whatever T is. ∇·T = 0 constrains T alone. Neither condition ties G to T. Together they give ∇·(G − κT) = 0: G − κT has zero divergence, not that it is zero. This general reading is EXPLANATION (standard mathematics, not formalized here). The theorem rests only on the computed instance.

### (b) Where general relativity's premise is

**The premise, stated as a premise (general relativity, IMPORT).** Einstein's equations G_{μν} = κT_{μν} are a consequence of the conservation of energy and momentum, ∇_μT^{μν} = 0, together with the contracted Bianchi identity.

**Its status.** The negation of its pure-implication form is proved (Theorem C, and Theorem D with Λ). The step therefore needs further premises. They are general relativity's, and the author's paper, *Reconciling the Schwarzschild Solution with Conservation of Mass-Energy*, lists them as Einstein's assumptions A1 to A21 in its Section 5. Line numbers below are those of the paper's `.md` file in `~/projects\github-ChrisBergstromBeamish\general-relativity\Reconciling-the-Schwarzschild-Solution-with-Conservation-of-Mass-Energy\`.

- **A8** (local conservation, line 1798) is the hypothesis ∇·T = 0. The part of **A9** that says "Its covariant divergence vanishes identically for every metric" (line 1799) is the Bianchi hypothesis. The theorem shows that these two together do not reach G = κT.
- The step is carried by:
  - **A10** (universal coupling, line 1800): "The source side is a single universal constant times \(T_{\mu\nu}\), algebraically and linearly, for every kind of matter."
  - the rest of **A9**'s class of geometric tensors: local, natural, of the metric alone, through second order. This is the class of Lovelock's theorem, Part 7b, line 2093.
  - **A12** (Λ = 0, line 1802; Part 7d, line 2134).
  - **A11** (Newtonian correspondence, line 1801; a ≠ 0 in Part 7c, line 2118).
  - κ is then fixed in Part 8 (line 2152, with A13, A20, A21).
- Part 7a (line 2084) sets up the problem as H_{μν}[g] = kT_{μν} "using A4, A7–A10". So the proportionality is assumed there, not derived.
- V6's "Requiring linear coupling" plays the role of A10, with A9 and A12 choosing G on the left side. "Matching the weak-field Newtonian limit" plays the role of A11, with A13, A20 and A21.
- Within those premises the witness is excluded as a vacuum. It is excluded by A9, A10, A11 and A12, not by A8. The witness satisfies A8 and the Bianchi identity, so neither of them can be what excludes it.

**How this connects to where the paper locates the error.** The paper (lines 405–412, the general-relativity bullet at line 409) puts the error of Einstein's derivation in A1, in A17 and A18, and in A4, A9 and A10. Through A4, A9 and A10, "a change of the arrangement reaches the other frames at the speed of light (A4, A9, A10), not at once as premise 6 requires." The theorem bears on A9 and A10: it proves that the conservation law does not supply them. Einstein's derivation reaches the speed c for changes in Part 13 (lines 2454–2512). It gets there from equation (27) (line 2189), which is G = κT with κ = 8πG/c⁴. So that route starts from an equation that conservation does not supply.

**Where the burden lies.** The burden is on general relativity's premise. The step to G = κT is a premise of general relativity, and no consequence of conservation shown so far carries it. The logical step itself is decided by mathematics, here by the theorem. Which equations hold in nature is decided by observations. The paper names some that could decide between the two derivations:
- clock rates between two bodies, where the squared-clock deficits add in the paper and Einstein's clock rates multiply at the second order (line 1254; Section 10, Part 16; Section 17);
- anything, light or matter, arriving outside from inside an event horizon (line 874; Section 18).

### (c) What the theorem does not show

- **Nature.** It says nothing about which equations hold in nature.
- **This model.** It is not this model's derivation. Our clocks and rulers are derived from the conservation laws in the paper (Section 4). For one body at rest outside L they are the same as those of Einstein's derivation (paper, line 1252: "For one point mass at rest, outside its event horizon, the clocks and the rulers above are the ones Einstein's derivation gives."). That agreement is no confirmation: there Schwarzschild's solution already carries the count as each frame reads it (its frames held at rest have g_hold = G(M/N)/r²), and the static constant fails in that same solution at every r > L (PROOF-2, T5.1 to T5.3, module `Proofs.HiddenStaticConstant.AgreementIsNotConfirmation`). The paper's derivation and Einstein's part in three places: several bodies, a count that moves, and L and beyond (lines 1252–1258). Those are the paper's results, not this theorem's.
- **The converse.** It does not show that Einstein's equations conflict with ∇_μT^{μν} = 0. That implication runs the other way: from G = κT with κ ≠ 0 and the Bianchi identity, ∇_μT^{μν} = 0 follows. The paper states this at Part 7d, line 2141: "Taking the divergence of (22) reproduces (17) for \(\kappa\ne0\)". Equation (17) is ∇_μT^{μν} = 0 (line 2071). The module neither uses nor proves that direction. This is not agreement with the conservation laws in the author's sense. ∇_μT^{μν} = 0 is general relativity's covariant form of local conservation, and it is itself among the requirements that are general relativity's: "local covariant stress-energy conservation", in the author's audit text. The conflict that the author's work shows is with the conservation of the count, the complete energy inside a closed surface, as each frame reads it. Einstein's derivation and Schwarzschild's solution hold a hidden static constant where that count belongs (the list of statements known to be false, entry U-2; the Lean proofs PROOF-2 and PROOF-3, certified 29 November 2026: the headline theorem `Proofs.KnownFalse.HiddenStaticConstant.hidden_static_constant_does_not_keep_count` is proved on the update of each frame's readings by f · dr at every step, an input that the conservation laws alone do not force). That conflict is a different statement from this theorem's, and this theorem does not decide it.
- **The full argument.** Where Einstein's derivation parts from the paper's conservation accounting (one metric for every observer, the source's count defined far away, the speed of changes, the continuation across L) is the paper's argument (lines 405–412). This theorem does not carry it. What the theorem does carry is narrower and exact: conservation does not give Einstein's equations.

## 8. Premise table and law list (rule 7)

**Premise table.**

| Item | Where | Label |
|---|---|---|
| the coordinate formulas `pd` … `covDiv` | module, Section 1 | mathematics (definitions); not a premise of physics |
| `SmoothOn`, `IsMetricOn`, `IsLorentzianOn`, `eta`, `U` | module, Section 1 | mathematics (the class quantified over) |
| the witness g = diag(−1, t⁴, t⁴, t⁴), T = 0 | module, Section 3 | mathematics (an example); no claim about nature |
| the statements `ConservationAndBianchiImplyEinstein…` | module, Section 2 | the statements under test, never assumed, negation proved. Their conclusion G = κT (± Λg) is general relativity's (IMPORT, comparison side). Their hypothesis ∇·T = 0 is general relativity's covariant form of conservation (IMPORT, per the author's status note of 29 November 2026) |
| Lean's kernel, Mathlib, and the axioms `propext`, `Classical.choice`, `Quot.sound` | — | the trusted base of every machine-checked proof |

**Results.** Theorems A to D and the variants are DERIVED, computed from the definitions and checked by machine.

**Law list.**

| Law | Role here | Label |
|---|---|---|
| ∇_μT^{μν} = 0 | a hypothesis inside the statement whose negation is proved; holds for the witness by computation; no theorem's premise | IMPORT (general relativity's covariant form); the result does not depend on its status |
| ∇_μG^{μν} = 0 (contracted Bianchi identity) | a hypothesis inside the same statement; only its instance for the witness is computed (Theorem B) | mathematics; the general identity is not used |
| G_{μν} = κT_{μν} | the conclusion of the statement whose negation is proved | IMPORT (general relativity) |
| G_{μν} + Λg_{μν} = κT_{μν} | the same, with Λ | IMPORT (general relativity) |

**Unreviewed laws or imports that the result rests on:** none.

**For the list "Obligations that we are not required to follow".**
- *Obligation:* satisfy Einstein's equations G_{μν} = κT_{μν}, with or without Λ.
- *Source:* general relativity (paper, Section 5: A9, A10, A11, A12).
- *Status:* it has not been shown to follow from the conservation laws. In the covariant form ∇_μT^{μν} = 0, together with the Bianchi identity, it is proved not to follow.

## 9. Objections an AI reviewer may raise, and what answers each

1. *"No one claims that conservation implies Einstein's equations."* V6 line 178 and Curved Space V3 13.5 state it: curvature "can also be derived purely from macroscopic conservation laws". The theorem addresses exactly that reading. Einstein's own derivation assumes the step (Part 7a uses A10).
2. *"The witness solves no equation of general relativity, so it does not count."* That is the point. It satisfies both hypotheses, and only A9, A10, A11 and A12 exclude it (Section 7(b)).
3. *"Add a cosmological constant."* Theorem D: no Λ works, at any point of U.
4. *"The metric is not Lorentzian, or not smooth, or degenerate."* `flrwT2_isLorentzianOn`, `flrwT2_contDiff` and `flrwT2_det` show otherwise, and the narrowest form of Theorem C quantifies over Lorentzian metrics only.
5. *"It is a coordinate effect."* R = 36/t² and G^μ_μ = −36/t² are coordinate-free and nonzero on U (Section 4).
6. *"The definitions may be degenerate."* The control `einstein_minkowski` gives G = 0 for η. The computed values agree with the standard expressions 3ȧ²/a² and −(2aä + ȧ²).

## Appendix: where the two derivations part

- **Einstein's derivation** (paper, Section 5, Part 7) assumes the proportionality H = kT (A10) and the class of H (A9). It then sets Λ = 0 (A12) and fixes κ by Newton's law (A11).
- **V6 and Curved Space V3 13.5** present the same step as derived "purely from macroscopic conservation laws".
- **The theorem.** As a consequence of conservation and the Bianchi identity alone, the step fails (Sections 2 and 5).
- **Agreement where it holds**, from the paper and not from this theorem: for one body at rest outside L, the paper's clocks and rulers are Einstein's (line 1252).
- **Where they part**, also from the paper (lines 1254–1258):
  - several bodies: the deficits add, against Weyl's product at the second order;
  - a count that moves: the update at once (premise 6), against a change that moves at the speed c;
  - L and beyond: premises 7 and 8, against the continuation of one solution across L.

## Appendix D. Open gaps and what is required to close each

**D.1 The general Bianchi identity.**
1. *Gap:* the module computes ∇_μG^{μν} = 0 for the witness only (Theorem B). The identity for every metric is not formalized.
2. *Why it matters:* it is not needed for the counterexample. It would be needed to formalize the converse direction (Section 7(c)), or the explanation in Section 7(a).
3. *Current status:* the computed instance is all the negation needs.
4. *To close it:* a formal proof, with the module's definitions, that covDiv g (einsteinUp g) = 0 for every C³ metric that is nondegenerate on an open set.

**D.2 One coordinate domain.**
1. *Gap:* the statement is posed on one open set U ⊂ ℝ⁴ in one chart, not on a manifold.
2. *Why it matters:* a reader may ask for a manifold statement.
3. *Current status:* the claim "for every metric" includes this domain. A counterexample on one domain is a counterexample to the claim for every domain (Section 2).
4. *To close it:* restate the definitions on a smooth manifold and transport the same witness on (0, ∞) × ℝ³. The negation needs nothing more.

**D.3 The conditional derivation with the added premises.**
1. *Gap:* the derivation with V6's added premises ("Requiring linear coupling", "matching the weak-field Newtonian limit") is not formalized here. The contract's claim W6-5-3 states its last algebraic step.
2. *Why it matters:* it would show, in Lean, exactly which premises of general relativity carry the step to G = κT.
3. *Current status:* the paper's Section 5, Part 7, lists them as A9, A10, A11 and A12, and Section 7(b) above maps them.
4. *To close it:* state A9's class (four-dimensional Lovelock uniqueness) and A10 as hypotheses, and prove G + Λg = κT from them. That would be a theorem of the comparison side, kept as such.

## The unicorn entry (for the list of statements known to be false)

**Known false (PROOF-1):** "The local conservation of energy and momentum, ∇_μT^{μν} = 0, together with the contracted Bianchi identity ∇_μG^{μν} = 0, implies Einstein's equations G_{μν} = κT_{μν} (or G_{μν} + Λg_{μν} = κT_{μν}) for every metric and every source." Lean: `Proofs.KnownFalse.conservation_and_bianchi_do_not_imply_einstein`, with `_lambda` and `_lorentzian`, in `Proofs\ConservationDoesNotImplyEinstein.lean`. The witness is T = 0 with g = diag(−1, t⁴, t⁴, t⁴): both divergences vanish, and G_00 = 12/t². A brief should say instead: "the two divergence identities do not force G = κT; reaching it takes further premises, which are general relativity's (the author's paper, Section 5: A9, A10, A11, A12), and any use of G = κT names them as premises of general relativity, never as a consequence of conservation."
