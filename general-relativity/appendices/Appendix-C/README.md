# Appendix C · GR Calculations by Integrating Spacetime Curvature (with its second part)

*Chris Bergstrom · 29 November 2026 · a summary of Appendix C of* Wave-Function Foundations of Forces, Singularity-Free Gravity, and Spacetime Curvature, *in two parts: the main file and the file marked "(2)"*

This is a short explanation of the appendix. The full mathematics and physics are in Lean, at the link at the end. We will write the full appendix once our AI usage resets.

## What the appendix sets out to do

Appendix C is general relativity's side of the comparison. It is not part of this model's derivation, and none of its formulas is used here as a premise or as a check.

**Part 1 (the main file)** collects general relativity's calculations by integrating curvature. It takes Einstein's field equations as its premise P2, G_μν + Λg_μν = (8πG/c⁴)T_μν, and works through curvature, the Einstein–Hilbert action, conservation with a Killing vector, the 3+1 split, Schwarzschild's vacuum exterior, the ADM and Komar energies, the expanding universe (FLRW), the advance of a perihelion, and gravitational waves. Its Section 9 opens with the note that it is general relativity's mathematics, kept as a comparison, resting on the premise that every gravitational update is retarded at the speed of light.

**Part 2 (the file "(2)")** is a piece of pure geometry: given a compatible family of curvature values along geodesics, transported frames and starting data, it rebuilds the local metric through the Jacobi equation J'' + 𝒦J = 0, J(0) = 0, J'(0) = I, with g = J(1)ᵀηJ(1). It then solves the static round case, and as an example rebuilds Schwarzschild's exterior from Schwarzschild's curvature, which it labels "comparison-only". It says itself that it is "a curvature-to-metric calculation, not a derivation of source curvature from conservation alone", and that it "does not extend a positive static clock through its zero."

**Two standing results about the comparison side.** Every time Einstein's or Schwarzschild's calculations appear, two checked statements apply to them:
- **U-1.** Einstein's field equations do not follow from the conservation laws. Zero divergence of the source together with the Bianchi identity does not imply G = κT, for any κ and with any cosmological constant Λ: the source T = 0 and the flat expanding metric with scale factor a(t) = t² satisfy both, while G₀₀ = 12/t². Lean: `Proofs.KnownFalse.conservation_and_bianchi_do_not_imply_einstein` (PROOF-1, 36 theorems, standard axioms only). Appendix C's premise P2 is therefore a premise of general relativity, not a consequence of conservation.
- **U-2.** Einstein's and Schwarzschild's calculations hold one number for the source, fixed far away and the same for every frame, where the count as each frame reads it belongs. Lean (PROOF-2, 64 theorems; PROOF-3, 38 more) proves that in Schwarzschild's own exterior a frame held at r has the holding acceleration G(M/f)/r², with f the held frame's clock rate, and that the far constant fails in that same solution at every r > L (T5.1 to T5.3): the agreement of the exterior numbers confirms nothing. On the update at every step (each frame's readings, the count its law of gravity holds included, updated by f · dr as the frame changes), a count held at one frame's reading and not updated falls short in the next frame by exactly M(1 − e^(−I)), with I = ln(f₁/f₂) the f · dr integral between them, which is zero only when the clock rates are equal (`not_updated_count_fails`); the headline theorem `hidden_static_constant_does_not_keep_count` holds in Einstein's derivation and in Schwarzschild's solution. The conservation laws with the other premises alone do not force this (`countCloses_not_forced`); the update is what the far constant leaves out.

## The main results, at the strength they carry

Part 1's results are general relativity's results, computed on general relativity's premises. Where Lean decides them, they hold as computed, except for six printed formulas that contain slips of algebra (listed below). Part 2's reconstruction is valid mathematics on its stated data; its Schwarzschild example rebuilds exactly the curvature it was given, with N = r′ = √(1 − 2m/r), m = GM/c², on r > 2m.

## What Lean verifies

**Part 1** has 32 claims: **12 verified**, **16 blocked**, **4 non-formal** (module `Gemini.A.GRClosure`).
- **Verified.** `AC_1_3` and `AC_1_5` (the Ricci contraction and the cyclic identity of the coordinate Riemann tensor); `AC_5_1`, `AC_5_2` (the static round connection, and R₀₀, R₁₁ as printed); `AC_5_3` (the vacuum exterior e^(2A) = e^(−2B) = 1 − r_s/r, with its constant fixed by the Newtonian limit, an anchor); `AC_7_2` (the Friedmann equations, with the corrected R_ij); `AC_8_3` (the orbit equation, with a units note); and AC-7-1, AC-7-3, AC-8-4, AC-8-6 and AC-4-2, each decided in Lean in its computed form and against its printed form (E-07 to E-11 below).
- **Blocked by mathematics the Lean library does not have yet (14):** the existence and uniqueness of the Levi-Civita connection and the covariant-derivative identities (AC-1-1, 1-2, 1-4, 1-6, 11-2); the variational derivation (AC-2-1); the integrated conservation laws (AC-3-1, 3-2); the ADM projections (AC-4-3); the ADM and Komar integrals (AC-6-1, 6-2); geodesics as Euler–Lagrange equations (AC-8-1); the perihelion advance (AC-8-5); linearized waves (AC-9-1).
- **Blocked, with the goal stated (2):** the inverse ADM metric (AC-4-1, a finite matrix computation) and the Schwarzschild geodesic first integrals (AC-8-2, conditional on the geodesic equation).
- **Non-formal (4):** the scope, the summary table and the qualifications.

**Part 2** has 27 claims: **10 verified**, **11 blocked**, **6 non-formal** (module `Gemini.B.Reconstruction`).
- **Verified.** `C2_R5_1` (the static round connection); `C2_R6_2` (B(r) = 1/r′(ℓ)); `C2_R7_1`, `C2_R7_2`, `C2_R7_4` (clock and frequency comparisons, radial light time, normalization of motion); `C2_R8_1`, `C2_R8_2`, `C2_R8_3` (the Schwarzschild example); `C2_R9_1` (the Riccati form of the holding acceleration); `C2_R11_1` (the constant-curvature Jacobi check). `C2_R8_2` carries two stated hypotheses: r′ > 0, the case its premise states, and N′ → 0 far away, which it uses without stating and which a short further proof can supply.
- **Blocked by mathematics the Lean library does not have yet (8):** covariant derivatives, geodesics, parallel transport, the exponential map and the Killing symmetry (C2-A02, R2-1, R2-2, R4-1, R4-2, R4-4, R6-1, R7-3).
- **Blocked, with the goal stated (3):** a long Kretschmann sum (C2-1-2), existence and uniqueness for the linear matrix equation (C2-R3-1), and the Grönwall estimate (C2-R4-3).
- **Non-formal (6):** scope statements and reports of computations.

## The relations that fail as printed

All six are in Part 1. Each is **a slip of algebra**, and each sits inside a passage that is itself inherited content: general relativity's mathematics through premise P2. The failing step is the algebra, not a premise. Part 2 has none.

- **E-06 · R₂₂ (AC 5.2).** A sign. Under the appendix's own convention R₂₂ = 1 − e^(−2B)(1 + r(A′ − B′)), and R₃₃ = R₂₂ sin²θ. The printed form fails at A = 0, B = r. The vacuum equation R₂₂ = 0 is the same under either sign, so the Schwarzschild result is unaffected.
- **E-07 · R_ij for FLRW (AC 7.1).** A missing factor a⁻²: R_ij = [(aä + 2ȧ² + 2kc²)/(c²a²)]g_ij. The printed form fails for a(t) = t. The Friedmann equations hold with the corrected form.
- **E-08 · the volume of the closed universe (AC 7.3).** A factor 2: the written integral over 0 ≤ r ≤ 1 is π²a³, one hemisphere; 2π²a³ needs both.
- **E-09 · the perihelion term (AC 8.4).** An exponent: (3GM/c²)u₀² = (3G³M³/(c²L⁴))(1 + e cos φ)². The printed coefficient 3G²M²/(c²L⁴) has the dimension exponents (length, time) = (−4, 2), where u needs (−1, 0).
- **E-10 · the summary table's dφ/dr (AC 8.6).** An omitted term: the radicand is (E² − 1)/L² + (r_s/L²)u − u² + r_s u³.
- **E-11 · the 3+1 curvature identity (AC 4.2).** A sign and a factor 1/N: on ds² = −N(x)²dt² + δᵢⱼdxⁱdxʲ the curvature is R = −2N″/N, while the printed divergence term gives +2N″/N². The general identity remains blocked; only this counterexample is decided.

## Where it parts from general relativity

Appendix C *is* general relativity, so here the question is which of its premises this model does not take, and what would decide.

1. **Einstein's field equations as the law that sets curvature (P2).** Not a consequence of the conservation laws (U-1). This model's clocks and rulers come from the work integral and the count. For one body at rest outside L they give Schwarzschild's exterior numbers, because that exterior already carries each frame's reading of the count (U-2). They part for several bodies, a count that moves, and at or inside L. The observations: clock rates between two bodies at second order in the deficits; the time of a change in gravitational acceleration at distance d compared with d/c; anything arriving outside from inside an event horizon.
2. **Retarded waves that carry energy (Section 9).** The premise that changes of clocks and rulers spread at the speed of light, the pattern of clocks and rulers carrying energy and momentum of its own. This model's premise: they change at once on the common T slices; light carries energy and what an instrument registers.
3. **No general conservation of a total (Section 3).** In general relativity a conserved integral needs a Killing symmetry. In this model the complete count inside a closed surface, every energy once, is constant. The observation: the far gravitational force of a radiating system compared, at the same T, with the energy it has emitted.
4. **The point at r = 0.** That Schwarzschild's centre is a physical singularity is general relativity's statement. This model's extended wave packets have a finite core; the observation is a bound on the packet width σ.

Part 2 takes no side: it rebuilds a metric from whatever curvature it is given. Its result, that the same compatible curvature and starting data give the same local geometry, is mathematics; the Schwarzschild curvature it is given is the comparison side (U-2).

## What the results rest on

Part 1: Einstein's field equations (P2) and the Newtonian limit for its constant (IMPORT, comparison only). Part 2: the metric and connection convention (mathematics); the Schwarzschild curvature and the geodesic interpretation (IMPORT, comparison only). No result of this model rests on Appendix C.

## Checking it yourself

You can use AI agents to check the Lean derivations. Appendix C's Lean block, for both parts, is here:
https://github.com/ChrisBergstromBeamish/general-relativity-lean-proofs/tree/main/appendices/Appendix-C

We will write the full appendix once our AI usage resets.

## Requirements, in this folder

Written before the requirements and not yet audited against them.

THE NUMBER TEST (the author, 3 December 2026): "We CANNOT use a number. If we are using a number, then the work is not in the general sense." A statement or a step that uses a number is not general: one body, two bodies, one clock, one place, a power n = 1, a value such as r = 12L/7, the measured values of a chosen object. Write N bodies, N places, N clocks, every n, every r. One is allowed where it represents N point masses as one point mass (the author, 3 December 2026); a conversion to one observer's units stays as written. What passes the number test, and what never does (the author, 3 December 2026). It passes: a conversion to one observer's units; one point mass that represents N point masses; a number the mathematics produces (the 2 in L = 2G𝓜/C², an exponent, a factor ½); the number of continuous derivatives a statement needs; one time coordinate and three distance coordinates, a specific case the author allows ("we can have only one time coordinate and three distance coordinates"; Dimensions_Sketch.html shows the results for any number of distance coordinates); a number inside a transitive argument, "if and only iff it is required for the transitive argument", with the transitive argument made explicit and obvious; a specific case "if, and only if it shows that a specific use case that is commonly referenced in textbooks is invalid and names the general case that must be solved instead AND points to the general case"; labels (section numbers, dates, line numbers, names such as O1 and G3). It never passes: an approximation. "First order" and "second order" imply approximations; they are replaced by the general calculation, and flagged as probably an unnecessary argument about a specific case.

The full requirements, with the ten questions every proof and every step has to pass: [REQUIREMENTS.md](../../../REQUIREMENTS.md).
