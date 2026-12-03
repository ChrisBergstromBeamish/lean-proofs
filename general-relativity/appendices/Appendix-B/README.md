# Appendix B · Gravity from Wave-Weighted Overlap in Curved Space

*Chris Bergstrom · 29 November 2026 · a summary of Appendix B of* Wave-Function Foundations of Forces, Singularity-Free Gravity, and Spacetime Curvature

This is a short explanation of the appendix. The full mathematics and physics are in Lean, at the link at the end. Appendix B's Lean block is finished as its own unit and builds on its own; six of its 31 claims are blocked, each with its goal stated. We will write the full appendix once our AI usage resets.

## What the appendix sets out to do

The main manuscript treats gravity between two bodies as the overlap of their spread-out waves. Appendix B carries that idea onto a curved space. Its densities are squared wave amplitudes, measured per unit of physical volume; those densities set a shared scalar response Φ; and the energy of the interaction is an overlap integral taken with the curved-space volume element. The goal is to show that this gives an attractive inverse-square acceleration outside a round source.

The appendix states its limits at the start. The spatial metric γᵢⱼ is prescribed and does not change in time. The calculation does not yet derive that metric from the waves, and it does not claim that gravity follows from the squared-amplitude probability law alone.

## The main results, at the strength they carry

1. **The measure.** Physical volume is dV_γ = √γ d³x. Each mode a has ρ_a = |ψ_a|² per unit physical volume, with ∫ρ_a dV_γ = 1, and the source is μ = Σ_a m_a|ψ_a|², where m_a is the mode's constant (its rest energy divided by c²); then ∫μ dV_γ = Σ_a m_a.
2. **The response.** The appendix postulates H_Φ = ∫[|∇Φ|²_γ/(2λ) + μΦ] dV_γ, and says plainly that this functional is "an additional physical postulate". Making H_Φ stationary, with the boundary terms vanishing, gives the curved-space Poisson equation Δ_γΦ = λμ, with Δ_γΦ = (1/√γ)∂ᵢ(√γ γ^ij ∂ⱼΦ).
3. **The interaction energy is an overlap.** At the stationary point H_Φ = ½∫μΦ dV_γ. For two sources, Green's symmetry removes the factor ½ from the mutual term: U_AB = ∫μ_AΦ_B dV_γ = −(1/λ)∫γ^ij(∂ᵢΦ_A)(∂ⱼΦ_B)√γ d³x. In the appendix's words, this is "the overlap of the response gradients sourced by the waves", not a bare overlap of amplitudes. The energy belongs to the interaction of the two waves; Φ is an attribute of that interaction and holds no energy of its own.
4. **Inverse square in the areal radius.** For a round geometry dℓ² = B(r)²dr² + r²dΩ², with r the areal radius (sphere area 4πr²), the enclosed source M(r) = 4π∫μBs² ds gives dΦ/dℓ = λM(r)/(4πr²). Outside the source, with λ = 4πG, the acceleration is a = −GM/r², attractive. This holds for every positive B(r) with ∫ B(s)/s² ds finite. For B = 1 + b/r the physical distance is ℓ − ℓ₀ = r − r₀ + b ln(r/r₀), while the acceleration stays GM/r² in r. So the inverse square is in the areal radius, not in the physical radial distance.
5. **The waves on curved space.** The Schrödinger–Poisson equation iħ∂ₜψ_a = −(ħ²/2m_a)Δ_γψ_a + m_aΦψ_a keeps the continuity equation ∂ₜρ + ∇ᵢjⁱ = 0, so the total ∫ρ dV_γ is constant on a time-independent geometry. In polar form it gives the quantum Hamilton–Jacobi equation with Q = −(ħ²/2m)Δ_γ√ρ/√ρ.
6. **One action, and Φ at one time.** A single action gives both equations: varying Φ gives Δ_γΦ = λμ, varying ψ* gives the Schrödinger–Poisson equation, with no stray factor of two. The action has no Φ̇ term, so Φ obeys a same-time elliptic constraint on each time slice: Φ at a time is set by μ at that same time, not by a finite-speed wave.
7. **A numerical check.** For B = 1 + b/r with GM = 2.3 and b = 0.7, centred finite differences agree with GM/r² to a relative error below 2 × 10⁻¹⁰ at r = 0.5, 1, 3 and 20.

The constant λ = 4πG is fixed by Newton's constant G, an anchor. (It is a different symbol from the λ of the pair count in the main manuscript.)

## What Lean verifies

Appendix B has 31 claims: **20 verified**, **6 blocked** with their goals, and **5 non-formal**. The module is `Gemini.B.OverlapCurved` (54 theorems, standard axioms only); its goals are in `Gemini.B.OverlapCurvedTargets`.

- **Verified.** `AB_1_1`, `AB_1_2` (the measure and the source total); `AB_4_2` (stationarity gives Δ_γΦ = λμ); `AB_5_1`, `AB_5_2` (the interaction energy and the overlap form of U_AB); `AB_6_1` to `AB_6_4` (the round geometry, the reduced operator, dΦ/dℓ = λM/(4πr²)); `AB_7_1`, `AB_7_2` (continuity and the polar form, for ħ ≠ 0); `AB_7_4` (a = −GM/r²); `AB_8_1`, `AB_8_2`, `AB_8_3` (the inverse square for every admissible B, for B = 1 and for B = 1 + b/r); `AB_9_2` (no factor-two discrepancy); `AB_9_3` (the same-time constraint); `AB_9_4` (the finite time window); `AB_11_2` (dimensions); `AB_11_3` (the numerical values); and `AB_9_1_phi`, the Φ half of the action claim.
- **Blocked by mathematics the Lean library does not have yet (5).** AB-2-1 (the integral of a Laplacian over a closed manifold); AB-4-1 (the divergence theorem with a boundary); AB-5-4 (the Green kernel; its double-integral step is verified as `AB_5_4_fubini`); AB-5-5 (the fundamental solution of the Laplacian); AB-7-3 (the covariant gradient).
- **Blocked, with the goal and the remaining step stated (1).** The ψ half of AB-9-1: the Schrödinger–Poisson equation from the ψ*-variation (`AB_9_1_psi_goal`). Every shared step exists; no physical premise is missing.
- **Non-formal (5).** AB-0-1, AB-1-3, AB-5-3, AB-10-1 and AB-11-1: the overview, scope sentences, the list of what remains and the old review notes.

**The one relation that fails as printed.** **E-15** (AB-11-3, the table at the end of the appendix). Classification: **a slip of a label**. The column headed "Computed −dΦ/dℓ" lists positive values, which are +dΦ/dℓ = GM/r² (`AB_11_3_label_as_printed_fails`). The numbers themselves agree with GM/r² to within 2 × 10⁻¹⁰ (`AB_11_3`). The correction: head the column "Computed dΦ/dℓ", or print the values with a minus sign. No equation of Appendix B fails.

## Where it parts from general relativity

**The premise of general relativity touched:** that every gravitational update is retarded at the speed of light, with no preferred global time slicing.

Appendix B's own mathematics gives the opposite structure. Its Φ obeys a same-time elliptic equation (`AB_9_3`), so the response at a time is set by the source at that time. The appendix's list of what remains names finite propagation as general relativity's premise, a comparison, and not a requirement of this model. The model's premise is the same-T update premise of the main manuscript: every clock and ruler changes at once when the count moves, on the common T slices of the closed system's zero-momentum frame, and light carries energy and what an instrument registers. Where the two differ, the burden is on general relativity's premise.

**The observation that could decide:** the time at which, at a distance d, the gravitational acceleration changes after a known change at the source, compared with d/c, with all momentum counted.

The inverse square outside a round source is also general relativity's exterior result. That agreement is not a result. Lean proves that in Schwarzschild's own exterior the holding acceleration already carries each frame's reading of the count, G(M/f)/r² with f the held frame's clock rate, and that one number fixed far away fails in that same solution at every r > L (entry U-2, PROOF-2, theorems T5.1 to T5.3).

## What is not yet constructed

Appendix B lists it itself, and the list stands:
- how the spatial geometry γᵢⱼ and the clock rate N respond to the waves;
- how Φ relates to the clocks and rulers;
- a source that holds the complete count. The conservation laws count every energy inside the closed surface once: rest energy, energy of motion and every potential energy, the binding of the waves included. Appendix B's μ holds the rest energies of the modes only, and the appendix says so;
- how its time slices are built as the common T slices of the closed system's zero-momentum frame.

Because no clock rate enters Appendix B, it does not address whether its response holds the count as each frame reads it, 𝓜/f. In the main manuscript's track that is settled on the update at every step: with each frame's readings, the count its law of gravity holds included, updated by f · dr, the law holds 𝓜/f (entry U-2, PROOF-3, `update_power_forces_one`). How Appendix B's response relates to that track is not yet constructed.

## What the results rest on

The Schrödinger–Poisson dynamics (IMPORT); λ = 4πG (IMPORT, an anchor); the probability normalization (IMPORT); the response functional H_Φ ("an additional physical postulate", UNTRACED, on the law list), the action and the geometry and source choices (UNTRACED); mathematics. No premise was added to finish a proof, and no claim was weakened.

## Checking it yourself

You can use AI agents to check the Lean derivations. Appendix B's Lean block is here:
https://github.com/ChrisBergstromBeamish/general-relativity-lean-proofs/tree/main/appendices/Appendix-B

We will write the full appendix once our AI usage resets.

## Requirements, in this folder

Written before the requirements and not yet audited against them.

THE NUMBER TEST (the author, 3 December 2026): "We CANNOT use a number. If we are using a number, then the work is not in the general sense." A statement or a step that uses a number is not general: one body, two bodies, one clock, one place, a power n = 1, a value such as r = 12L/7, the measured values of a chosen object. Write N bodies, N places, N clocks, every n, every r. One is allowed where it represents N point masses as one point mass (the author, 3 December 2026); a conversion to one observer's units stays as written. What passes the number test, and what never does (the author, 3 December 2026). It passes: a conversion to one observer's units; one point mass that represents N point masses; a number the mathematics produces (the 2 in L = 2G𝓜/C², an exponent, a factor ½); the number of continuous derivatives a statement needs; one time coordinate and three distance coordinates, a specific case the author allows ("we can have only one time coordinate and three distance coordinates"; Dimensions_Sketch.html shows the results for any number of distance coordinates); a number inside a transitive argument, "if and only iff it is required for the transitive argument", with the transitive argument made explicit and obvious; a specific case "if, and only if it shows that a specific use case that is commonly referenced in textbooks is invalid and names the general case that must be solved instead AND points to the general case"; labels (section numbers, dates, line numbers, names such as O1 and G3). It never passes: an approximation. "First order" and "second order" imply approximations; they are replaced by the general calculation, and flagged as probably an unnecessary argument about a specific case.

The full requirements, with the ten questions every proof and every step has to pass: [REQUIREMENTS.md](../../../REQUIREMENTS.md).
