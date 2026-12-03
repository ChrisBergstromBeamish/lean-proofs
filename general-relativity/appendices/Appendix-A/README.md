# Appendix A · The probability density |ψ|², continuity and conservation

*Chris Bergstrom · 29 November 2026 · a summary of Appendix A of* Wave-Function Foundations of Forces, Singularity-Free Gravity, and Spacetime Curvature

This is a short explanation of the appendix. The full mathematics and physics are in Lean, at the link at the end. We will write the full appendix once our AI usage resets.

## What the appendix sets out to do

Quantum mechanics usually begins by assuming that the chance of finding a particle in a region is the integral of |ψ|² over that region. Appendix A asks whether the exponent 2 can be selected instead of assumed.

The idea is simple. Give every place a physical volume q, and let it depend only on the size of the wave there, through one function F that is the same for every place, every time and every state: q = F(|ψ|). Ask that the total physical volume, the integral of q over all space, stay the same while the wave evolves. Then ask which functions F survive. The wave obeys the Schrödinger equation iħ ∂ₜψ = H₀ψ with H₀ = −(ħ²/2m)Δ + U and a real potential U (the appendix's Eq. 43). At the start, |ψ|² is only the intensity of the wave; it is not yet a probability.

## The main results, at the strength they carry

1. **A power law has one survivor.** For F(A) = kA^α, a spreading Gaussian packet of width s has total volume proportional to s^(3 − 3α/2). The width grows with time, so the total stays constant only for α = 2.
2. **Every measurable F is selected.** One spreading Gaussian passes through every width s ≥ s₀, so two packets started at different widths meet at a common width, and locality gives them the same volume there. That forces one volume V for every width and every peak height. An Abel-type inversion of the Gaussian integral (E3 to E6) then gives G(r) = Vr for almost every intensity r > 0, where G(r) = F(√r). Smooth "plateau" packets remove the exceptional null set, so F(A) = VA² for every A ≥ 0 (E7 to E9). One volume scale V serves every normalized state.
3. **No background volume.** On all of space a finite total forces F(0) = 0. On a bounded region, F(A) = b + cA² would also keep its total, so the vacuum condition is a property of the infinite domain.
4. **The probability law follows.** If a region's chance is its share of the physical volume, P(B) = Vol(B)/V, then P(B) = ∫_B |ψ|² d³x (E10).
5. **A spatial metric follows.** If the stretching of space is the same in every direction, γᵢⱼ = λ²δᵢⱼ, the volume element λ³ equals q, so γᵢⱼ = (V|ψ|²)^(2/3) δᵢⱼ (E11). It is a metric only where ψ ≠ 0, which is all of space for a Gaussian.
6. **Two shorter routes.** If constant-amplitude "box" states of every size share one total volume, F(A) = VA² at once (E12). If the volume functional is conserved under the continuity equation ∂ₜn = −∇·j, then the derivative of the total, (ħ/m)∫nG''(n)(∇n·∇θ) d³x, must vanish for every admissible phase, which forces G'' = 0 and G = cr (E13, E14). A third route assumes the volume itself is carried along with the probability current (E15).
7. **A measurement that tells the laws apart.** For a spreading packet observed at two times with widths s₁ and s₂, and a region B₁ with its dilated copy B₂ = (s₂/s₁)B₁, the conserved-volume law predicts that the two regions have exactly the same physical volume. A law that rescales the volume in time, q = V(t)n, keeps the outcome fractions equal but changes the volume ratio to V(t₂)/V(t₁) (E17).

These results are derived on the appendix's own premises, which it labels honestly: the Schrödinger evolution and amplitude superposition (IMPORT), the local function q = F(|ψ|) and the constancy of the total physical volume (HYPOTHESIS, untraced and load-bearing), uniform sampling of physical volume (HYPOTHESIS) and isotropy (HYPOTHESIS). The mathematics that joins them introduces no further physics.

## What Lean verifies

Appendix A has 27 claims: **10 verified** (one of them conditional on a blocked claim), **16 blocked**, each with its goal and the missing step, and **1 non-formal**. The module is `Gemini.B.BornExponent`; every theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

- **Verified.** `AA_2_3` (the power law selects α = 2); `AA_2_2` (one volume across every width); `AA_2_10` (the plateau step that makes G(r₀) = Vr₀ hold at every intensity, conditional on AA-2-9 below); `AA_2_11` (the probability law P(B) = ∫_B |ψ|²); `AA_2_12` (the induced metric, on the domain q > 0); `AA_1_4_i` and `AA_1_4_ii` (the bounded-domain total and the vacuum condition); `AA_3_2_i` (a non-local volume functional also keeps its total but breaks locality); `AA_3_7` (the transport route); `AA_4_1`, `AA_4_2`, `AA_4_3` (the dilation identity and the measurement test of point 7).
- **Blocked by mathematics the Lean library does not have yet (3).** The selection theorem for every measurable F (AA-1-1), its plateau form (AA-1-3) and the step it needs (AA-2-9) wait on the free Schrödinger evolution of compactly supported data, its propagator form and its real-analyticity.
- **Blocked, with the goal stated and the step within reach (13).** That the spreading Gaussian solves the free equation (AA-2-1: derivatives of complex powers); the polar integral formula (AA-2-4); the change of variables (AA-2-5); the Beta-kernel identity with Tonelli's theorem (AA-2-6); Lebesgue differentiation applied twice (AA-2-7); the coarea step on the shell (AA-2-8); AA-1-2, which needs AA-2-4 to AA-2-7; balls of every prescribed volume (AA-3-1); the second half of AA-3-2; product and chain rules (AA-3-3, AA-3-6); differentiation under the integral and the bump-function argument (AA-3-4, AA-3-5). No physical premise is missing for any of them.
- **Non-formal (1).** AA-4-4, the sentence that names the measurement and the scope note.

**Relations that fail as printed:** none. Every relation of Appendix A that Lean decided holds as printed.

## Where it touches general relativity

Appendix A's mathematics uses no premise of general relativity, and it is not a comparison with it. It meets general relativity at one point. Its spatial metric (E11) is fixed at each time by the intensity of the wave, through the conserved physical volume, and not by Einstein's field equations. Nothing obliges the geometry to come from those equations: they do not follow from the conservation laws, and Lean has a certified counterexample (entry U-1 of the list of statements known to be false, the proof `Proofs.KnownFalse.conservation_and_bianchi_do_not_imply_einstein`, 36 theorems).

The observation that could decide between the conserved-volume law and its alternatives is the appendix's own measurement of point 7: the absolute physical volume of dilated regions at two times, compared while the outcome fractions match.

**What is not yet worked out.** Appendix A works on one spatial reference map. How its induced metric (E11) relates to the clocks and rulers that the main manuscript derives from the work integral, the clock rate f and the ruler along the force dℓ = dr/f, is not worked out in the package.

## What the results rest on

Schrödinger evolution and superposition (IMPORT); locality and constancy of the total physical volume, uniform-volume sampling and isotropy (the appendix's HYPOTHESIS labels; UNTRACED in the package's labels); mathematics. Unreviewed laws or imports beyond these: none.

## Checking it yourself

You can use AI agents to check the Lean derivations. Appendix A's Lean block is here:
https://github.com/ChrisBergstromBeamish/general-relativity-lean-proofs/tree/main/appendices/Appendix-A

We will write the full appendix once our AI usage resets.

## Requirements, in this folder

Written before the requirements and not yet audited against them.

THE NUMBER TEST (the author, 3 December 2026): "We CANNOT use a number. If we are using a number, then the work is not in the general sense." A statement or a step that uses a number is not general: one body, two bodies, one clock, one place, a power n = 1, a value such as r = 12L/7, the measured values of a chosen object. Write N bodies, N places, N clocks, every n, every r. One is allowed where it represents N point masses as one point mass (the author, 3 December 2026); a conversion to one observer's units stays as written. What passes the number test, and what never does (the author, 3 December 2026). It passes: a conversion to one observer's units; one point mass that represents N point masses; a number the mathematics produces (the 2 in L = 2G𝓜/C², an exponent, a factor ½); the number of continuous derivatives a statement needs; one time coordinate and three distance coordinates, a specific case the author allows ("we can have only one time coordinate and three distance coordinates"; Dimensions_Sketch.html shows the results for any number of distance coordinates); a number inside a transitive argument, "if and only iff it is required for the transitive argument", with the transitive argument made explicit and obvious; a specific case "if, and only if it shows that a specific use case that is commonly referenced in textbooks is invalid and names the general case that must be solved instead AND points to the general case"; labels (section numbers, dates, line numbers, names such as O1 and G3). It never passes: an approximation. "First order" and "second order" imply approximations; they are replaced by the general calculation, and flagged as probably an unnecessary argument about a specific case.

The full requirements, with the ten questions every proof and every step has to pass: [REQUIREMENTS.md](../../../REQUIREMENTS.md).
