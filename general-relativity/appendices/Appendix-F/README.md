# Appendix F · Frame-Correct Superposition and Entangled-State Coverage

*Chris Bergstrom · 29 November 2026 · a summary of Appendix F of* Wave-Function Foundations of Forces, Singularity-Free Gravity, and Spacetime Curvature

This is a short explanation of the appendix. The full mathematics and physics are in Lean, at the link at the end. We will write the full appendix once our AI usage resets.

## What the appendix sets out to do

Appendix F asks whether the main manuscript's waves on a curved geometry can still be added, and whether the description covers entangled states of several particles. It answers in two parts.

- **Part I** proves that the curved-space wave equation and the overlap interactions obey superposition when the waves share one geometry, one apparatus history and one interaction kernel; that this survives an explicit update of the frame and the clock with every derivative term kept; and that the same interaction acts on arbitrary entangled coefficient arrays.
- **Part II** builds a complete finite case: finitely many distinguishable two-state slots, with any normalized joint coefficients, entangled or not; a measuring coupling, called C1, with its top, buffer and binary readout; one event that conserves energy and angular momentum; and the geometry of the composite, which the event leaves unchanged.

The appendix says what it rests on: "The algebra establishes their consequences without deriving those model choices from conservation alone." Its roots are named model choices: the joint modes, the C1 coupling and its trigger and phase inputs, packet admission with q = s* = ħ, and a geometry called FG1.

**The collapse, in the author's words, before any calculation that uses it:** "A record isn't anything. It's just an observation that collapses the wave function", and "Yes, and remember that our premise that it collapses everywhere at once and separately in each internal dimension". Appendix F's event updates the whole joint array at one trigger time: it selects one complete correlated class of the joint state and recomputes every slot's readouts from it, with no factorization and no independent draws for the separate slots. The appendix does not discuss the internal spaces one by one, so the "separately in each internal dimension" part of the premise is not addressed there.

## The main results, at the strength they carry

1. **Curvature does not stop superposition.** The static curved-space wave operator, with clock rate f, spatial metric h, volume factor √|h| and internal connection Dᵢ = ∂ᵢ + Aᵢ, is linear, L(αψ₁ + βψ₂) = αLψ₁ + βLψ₂, with every curvature and ruler term kept. Curvature acts linearly too: [Dᵢ, Dⱼ]ψ = Rᵢⱼψ.
2. **Frame and clock updates keep it.** Under a change of frame U and clock rate η = dτ/dT the generator becomes K̃ = ηUKU⁻¹ + iU̇U⁻¹. It keeps the norm, is linear when the update is common and amplitude-independent, and successive updates compose. Dropping the term iU̇U⁻¹ leaves residuals of 0.074 to 0.777 in the appendix's test.
3. **The overlap interaction is linear in the amplitudes:** H = b†K(z)b gives iḃ = K(z)b.
4. **Entangled arrays are covered.** For Ψ = Σ_a c_aΞ_a, KΨ = Σ_{d,a} K_da c_a Ξ_d for every coefficient array; nothing uses factorization, and a linear joint interaction can turn a product state into an entangled one.
5. **What conservation proves here.** For constant Hermitian K, d(b†b)/dτ = 0, d(b†Kb)/dτ = 0, and the cross term of two solutions is conserved. In the appendix's words, conservation establishes the energy balance; the linearity comes from the wave dynamics, not from conservation.
6. **The FG1 geometry.** One composite with complete internal energy E, counted once, has the Gaussian source e(x) = E p_σ(x − X). It sets one positive clock factor N = u² through Δu = 2πκeu, u → 1 far away, κ = G/c⁴, on flat rulers and a common time. The positive solution is unique in its decay class and exists on the sufficient domain a < 1/2, so equal E, X and P give the same geometry. Separately solved geometries do not simply add.
7. **The C1 event conserves the energy and the angular momentum.** The trigger rate W = Γ((9/2)q + n·S₁) lies between 4Γq and 5Γq for any joint state, so the first trigger comes at a finite time, s*/(5Γq) ≤ τ* ≤ s*/(4Γq). At the trigger one complete correlated class is selected and every slot's readout is recomputed from it, spectators included. With the recoil of the top and the change in the buffer derived in full, E⁺ = E⁻ and J_w + L is conserved exactly. A buffer prepared with B⁻ + E_R > D_max stays positive in every branch: no branch is deleted or reweighted.
8. **The geometry is unchanged across the event.** The event keeps E, and its specification holds the centre X and momentum P fixed, so e⁺ = e⁻ at every place and, by uniqueness, N⁺ = N⁻. This is for the specified binary apparatus.
9. **A worked entangled example.** For c(0) = α|+−⟩ + β|−+⟩ the total wave spin is zero, the trigger time is τ* = s*/(Γq(9/2 + d/2)) with d = |α|² − |β|², and the class shares are |α|² and |β|². With the appendix's numbers, τ* = 2/9, both shares are 1/2, and the complete energy is 117.75 before and after either outcome.

**The extent of the result,** in the appendix's own words: "This is a completed conditional construction, not a proof that arbitrary spatial N-body dynamics, arbitrary joint detectors, and an arbitrary resolved source are already contained in the earlier documents." Those broader cases are its open entries D1 (a general spatial joint interaction), D3 (a new measuring apparatus) and D4 (a spatially resolved source).

## What Lean verifies

Appendix F has 82 claims: **38 verified** (two of them conditional on a blocked claim), **26 blocked**, **18 non-formal**. The module is `Gemini.B.Coverage` (94 theorems, standard axioms only).

- **Verified.** Among them: `AF_2_2` (superposition on the curved geometry); `AF_3_3_linear`, `AF_3_3_compose` (the frame and clock update); `AF_4_1` (the linear overlap action); `AF_5_1`, `AF_5_1_entangling` (entangled arrays); `AF_6_1` (the conserved quantities); `AF_7_7` (separate geometries do not add); `AF_12_2` (energy conservation of the coupled motion); `AF_13_1`, `AF_13_3`, `AF_13_4` (the finite trigger, E⁺ = E⁻ with the conserved angular momentum, every buffer positive); `AF_14_1` (the Gaussian source); `AF_14_7` (the positive clock, taking the lapse bounds as hypotheses); `AF_15_1`, `AF_15_4`, `AF_15_5` (the worked example). `AF_7_3` and `AF_8_5`, the unchanged geometry, are verified conditional on the uniqueness claim AF-7-2.
- **Blocked, with the goal and the missing step stated (19).** Among them AF-7-2, the uniqueness of FG1's geometry, which needs its energy identity on all of space (a cutoff with integration by parts, or the divergence theorem on balls); AF-12-3, the bound |Sᵢ| ≤ q/2; and existence and uniqueness for the linear and coupled systems (AF-2-4, 5-2, 12-4, E4-1). No physical premise is missing for any of them.
- **Blocked by mathematics the Lean library does not have yet (3).** The potential of a source, the shell theorem and regularity (AF-14-2, 14-3, 14-6).
- **Blocked by a missing definition (4).** The conditional phase measure of C-PHASE (AF-8-2), FG1's energy functional and its derivative (AF-12-5), and two conjunctions that use them (AF-14-9, AF-E9-1).
- **Non-formal (18).** The overview, coverage and scope statements, and the obligation tables.

**Relations that fail as printed:** none. One uncovered case was found in a formal statement, not in the appendix: the last part of AF-15-4 is false at q = 0, which the appendix does not use (its example has q = 1); the Lean statement adds that case.

## Where it parts from general relativity

**The premise of general relativity touched:** one metric shared by every observer, set by Einstein's field equations from a local source, with its changes retarded at the speed of light.

Appendix F adds none of these: "No Einstein field equation, GR continuation condition, universal boost law, or GR propagation requirement is added here." Its FG1 geometry has flat rulers, one scalar clock factor and a common time, and the appendix says that "FG1 is not required to become GR." What it shows is that a measuring event which keeps the composite's energy, with its centre and momentum held fixed, leaves that geometry unchanged (conditional on the uniqueness claim). Einstein's field equations do not follow from the conservation laws (entry U-1, the Lean proof `Proofs.KnownFalse.conservation_and_bianchi_do_not_imply_einstein`), so nothing obliges FG1 to reproduce them. Appendix F names no observation that would decide between FG1 and general relativity, and none is named here.

FG1 is also not the flat-grid construction of the main manuscript, whose squared clock deficits add exactly; FG1's clock factor is not additive in its sources. The package keeps both, without choosing.

## What is not yet understood or constructed

- The spatially resolved case: spatial N-body interactions (D1), a new measuring apparatus (D3) and a resolved source e(x; Ψ, z) with every energy counted once (D4).
- How the C1 event map relates to the author's premise that the collapse happens separately in each internal space.
- A dynamical geometry in the wave equation: the superposition proof uses the supplied static geometry.

## What the results rest on

The conservation of the complete energy and momentum (OBSERVED); the model's roots, named in the appendix and not derived from conservation there: the joint modes, the C1 coupling with its reset, buffer and trigger, C-PHASE, packet admission with q = s* = ħ, and FG1 with its flat rulers and common time (UNTRACED, on the law list); mathematics.

## Checking it yourself

You can use AI agents to check the Lean derivations. Appendix F's Lean block is here:
https://github.com/ChrisBergstromBeamish/general-relativity-lean-proofs/tree/main/appendices/Appendix-F

We will write the full appendix once our AI usage resets.

## Requirements, in this folder

Written before the requirements and not yet audited against them.

THE NUMBER TEST (the author, 3 December 2026): "We CANNOT use a number. If we are using a number, then the work is not in the general sense." A statement or a step that uses a number is not general: one body, two bodies, one clock, one place, a power n = 1, a value such as r = 12L/7, the measured values of a chosen object. Write N bodies, N places, N clocks, every n, every r. One is allowed where it represents N point masses as one point mass (the author, 3 December 2026); a conversion to one observer's units stays as written. What passes the number test, and what never does (the author, 3 December 2026). It passes: a conversion to one observer's units; one point mass that represents N point masses; a number the mathematics produces (the 2 in L = 2G𝓜/C², an exponent, a factor ½); the number of continuous derivatives a statement needs; one time coordinate and three distance coordinates, a specific case the author allows ("we can have only one time coordinate and three distance coordinates"; Dimensions_Sketch.html shows the results for any number of distance coordinates); a number inside a transitive argument, "if and only iff it is required for the transitive argument", with the transitive argument made explicit and obvious; a specific case "if, and only if it shows that a specific use case that is commonly referenced in textbooks is invalid and names the general case that must be solved instead AND points to the general case"; labels (section numbers, dates, line numbers, names such as O1 and G3). It never passes: an approximation. "First order" and "second order" imply approximations; they are replaced by the general calculation, and flagged as probably an unnecessary argument about a specific case.

The full requirements, with the ten questions every proof and every step has to pass: [REQUIREMENTS.md](../../../REQUIREMENTS.md).
