# Appendix D · Conservation, Instantaneous Updating, and Curvature (both versions)

*Chris Bergstrom · 29 November 2026 · a summary of Appendix D of* Wave-Function Foundations of Forces, Singularity-Free Gravity, and Spacetime Curvature, *first version and V2*

This is a short explanation of the appendix. The full mathematics and physics are in Lean, at the link at the end. We will write the full appendix once our AI usage resets.

**The two versions.** They carry the same claims and the same equations. V2 adds two opening notes, a cross-reference note and a notation note (m for a particle's constant in force and momentum expressions, F for the squared clock rate f²). Everything below holds for both.

## What the appendix sets out to do

Appendix D gathers three short parts that support the main manuscript's premise on time, **the same-T update premise**: when the count moves, every clock and ruler changes at once, and so does the gravitational force that the count sets, on the common T slices of the closed system's zero-momentum frame; the bodies hold all the momentum, and clocks and rulers hold none; light carries energy and what an instrument registers. The premise is stated once, in *Curved Space from the Work Integral* (V3), Section 10.2.

- **Part F** builds the frame of the calculation and its time T, and proves that the forces add up to zero at every moment.
- **Part G** checks the premise against the conservation of momentum, with a changing source and a light-borne report.
- **Part J** connects the squared clock rate to a ruler, and computes the curvature of one interior.

## The main results, at the strength they carry

1. **Forces from the count, and their sum.** Write B for the count of the arrangement at the moment T, as a function of where the bodies are at that moment. The gravitational force on body i is Fᵢ(T) = −c² ∂B/∂xᵢ. Shifting every body by the same step changes nothing (nothing crosses the closed surface), so Σᵢ ∂B/∂xᵢ = 0 and Σᵢ Fᵢ(T) = 0 at every moment, for any number of bodies. For two round counts the two forces are equal and opposite along the joining line.
2. **Momentum is constant, exactly.** With dpᵢ/dT = Fᵢ(T) and all the momentum in the bodies, dP/dT = 0, and in integrated form P(T) = P(T₀) for every solution of the force evolution, at every strength, for bodies at rest or in motion.
3. **One frame, and its time.** A closed system of constant count 𝓜_enc moving at v has E = γ𝓜_enc c² and P = γ𝓜_enc v, so exactly one far frame has P = 0. The boost to it is u = c²P/E, with |u| < c, and u stays constant while the parts rearrange. That frame is A's, the frame of the calculation, and T is A's clock carried inward by the frames that need no force. Other uniformly moving frames also have constant momentum, so the choice of the zero-momentum frame's slices is the premise's, not a consequence of the conservation of P alone.
4. **What the momentum sum fixes.** The zero sum alone does not fix each force. But when one of two bodies splits into halves at ±s across the line, with no light emitted, the halves feel together −Kq toward the other body, with K = Gm₁m₂/d² and q = (1 + s²/d²)^(−3/2). With the bodies holding all the momentum, 0 = dP/dT = F₀(T) − Kq(T) fixes the reaction on the unsplit body at F₀(T) = Kq(T), at the same T. A trial delay τ_d > 0 gives dP/dT = K[q(T − τ_d) − q(T)], which is not zero while q changes. Keeping the old +K while the halves feel −Kq would leave the momentum changing at the rate K(1 − q).
5. **Emission lowers the count.** Continual net emission of positive-energy light across a closed surface lowers the enclosed count, d𝓜_enc/dT < 0, and with it the far gravitational force G𝓜_enc m/r² at the same T.
6. **The change is at once; the report comes with the light.** The rate of change of the squared clock rate at a fixed place, ∂F/∂T = −Σ_a[L̇_a/R_a + L_a R_a·v_a/R_a³], is instantaneous. An optical report sent outward from r₁ to r₂ takes the coordinate time Δt = (1/c)∫dr/F(r), and f(r₂)Δt on the receiver's held clock. The update and its report are different things.
7. **From the squared clock rate to a ruler.** On a patch with f > 0 and a nonzero gradient, the ruler h = diag(f⁻², C) with det C = 1 (stretched by 1/f along the force, transverse area as on the grid) gives Δ_h f = (f/2)Δ_grid F. So where F is harmonic on the grid, f is harmonic in that ruler.
8. **One interior, and its centre.** For the uniform-count interior F(s) = F₀ + αs², with F₀ = 1 − 3L/(2R) > 0 and α = L/(2R³), the central clock rate is finite, √F₀. The angular curvature of that interior ruler, K_θφ = 3L/(2Rs²) − α, grows without bound as s → 0, and R_abcd R^abcd ∼ 9L²/(R²s⁴). A finite central clock and a vanishing central force do not by themselves remove the curvature divergence of that particular ruler.

## What Lean verifies

Appendix D has 25 claims: **22 verified**, **0 blocked**, **3 non-formal**. The module is `Gemini.A.SameT` (standard axioms only).

- **Verified.** `AD_F1_1` to `AD_F1_4` and `AD_F1_4_sameT` (the force from the count, the zero sum, equal and opposite forces, dP/dT = 0); `AD_F2_1` to `AD_F2_3` (the unique zero-momentum frame, the simultaneity shift u·Δx/c², other frames with constant P); `AD_F3_1`, `AD_F3_2` and `AD_F3_2_sameT` (the boost, the exact momentum invariant); `AD_G1_1`, `AD_G1_2` (emission lowers the far force; what the zero sum fixes); `AD_G2_1` (momentum over any interval with every part of a changing source included); `AD_G3_1`, `AD_G3_2` (the split body: −Kq, and the reaction +Kq); `AD_G4_1` (the reaction is fixed at the same T; a delay gives K[q(T − τ_d) − q(T)]); `AD_G5_1`, `AD_G5_2` (the instantaneous rate and the report time); `AD_J1_1` (the ruler bridge); `AD_J3_1` to `AD_J3_4` (the interior clock, curvatures, invariant and the divergence at the centre).
- **Blocked:** none.
- **Non-formal (3).** AD-F2-4 (the identification of frame A and the remark on local special relativity), AD-G3-3 (the classification sentence) and AD-V-1 (V2's notation note).

**Relations that fail as printed:** none.

## Where it parts from general relativity

**The premise of general relativity touched:** that no preferred global time slicing exists and that every gravitational update is retarded at the speed of light, the pattern of clocks and rulers carrying energy and momentum of its own.

Appendix D shows what happens to momentum under the model's premise and under a delay. With the bodies holding all the momentum, the same-T reaction is the only one that keeps dP/dT = 0; a delayed reaction changes the total momentum at the rate K[q(T − τ_d) − q(T)] (`AD_G4_1`). General relativity keeps the total by giving momentum to the pattern of clocks and rulers. The burden is on that premise.

**The observations that could decide:**
- the recoil of the unsplit body in Part G's arrangement: at the same T, or delayed;
- the time at which, at a distance d, the gravitational acceleration changes after a known change at the source, compared with d/c, with all momentum counted;
- the far gravitational force of a radiating system, compared at the same T with the energy it has emitted.

What an instrument registers comes with the light. So every registration time has to be read with the premises of its analysis listed. Which existing observations measure these quantities, and with which premises, is not established in the package.

## What is not yet understood

- How T is built at places near two bodies that move: for one round body it is the time of the frames with no force that left A; for two moving bodies it is fixed only to leading order.
- For a closed system inside a larger one, at whose moments the forces inside the part are taken.
- Which ruler holds inside a body. Part J's uniform interior has a curvature divergence at its centre, while the main manuscript's extended wave packets have a finite core; the two are different constructions, and the package keeps both without choosing.

## What the results rest on

The conservation of energy and momentum (OBSERVED); the same-T update premise with bodies-only momentum (premise 6, HINT, the author's sentence); the force from the count and the translation-invariant count (premises of the model, M6); special relativity at one place (IMPORT, on the list for review); the flat calculation grid and the additive squared clock deficits (M5); Part J's ruler and its interior profile (premises of those calculations). No law of general relativity is used.

## Checking it yourself

You can use AI agents to check the Lean derivations. Appendix D's Lean block, for both versions, is here:
https://github.com/ChrisBergstromBeamish/general-relativity-lean-proofs/tree/main/appendices/Appendix-D

We will write the full appendix once our AI usage resets.

## Requirements, in this folder

Written before the requirements and not yet audited against them.

THE NUMBER TEST (the author, 3 December 2026): "We CANNOT use a number. If we are using a number, then the work is not in the general sense." A statement or a step that uses a number is not general: one body, two bodies, one clock, one place, a power n = 1, a value such as r = 12L/7, the measured values of a chosen object. Write N bodies, N places, N clocks, every n, every r. One is allowed where it represents N point masses as one point mass (the author, 3 December 2026); a conversion to one observer's units stays as written. What passes the number test, and what never does (the author, 3 December 2026). It passes: a conversion to one observer's units; one point mass that represents N point masses; a number the mathematics produces (the 2 in L = 2G𝓜/C², an exponent, a factor ½); the number of continuous derivatives a statement needs; one time coordinate and three distance coordinates, a specific case the author allows ("we can have only one time coordinate and three distance coordinates"; Dimensions_Sketch.html shows the results for any number of distance coordinates); a number inside a transitive argument, "if and only iff it is required for the transitive argument", with the transitive argument made explicit and obvious; a specific case "if, and only if it shows that a specific use case that is commonly referenced in textbooks is invalid and names the general case that must be solved instead AND points to the general case"; labels (section numbers, dates, line numbers, names such as O1 and G3). It never passes: an approximation. "First order" and "second order" imply approximations; they are replaced by the general calculation, and flagged as probably an unnecessary argument about a specific case.

The full requirements, with the ten questions every proof and every step has to pass: [REQUIREMENTS.md](../../../REQUIREMENTS.md).
