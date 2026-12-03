# Appendix E · Determining the Shared Metric from Joint Wave Response

*Chris Bergstrom · 29 November 2026 · a summary of Appendix E of* Wave-Function Foundations of Forces, Singularity-Free Gravity, and Spacetime Curvature

This is a short explanation of the appendix. The full mathematics and physics are in Lean, at the link at the end. We will write the full appendix once our AI usage resets.

## What the appendix sets out to do

Appendix E asks how one shared spacetime metric g_μν could be read off from two coupled waves, ϕ₁ and ϕ₂. It writes an action with the kinetic terms X_ab = g^μν ∂_μϕ_a ∂_νϕ_b and a cross-coupling γ,

L = ½X₁₁ + ½X₂₂ + γX₁₂ − V(ϕ₁, ϕ₂),

derives the wave equations and the joint stress-energy tensor T_μν^(joint), and then tries to invert the relation: from T^(joint) and the gradients back to g_μν.

**Its status.** A note at the head of its Section 5 says what kind of construction this is. Here the shared metric is set from the waves' gradients, and the waves obey hyperbolic equations, so the clocks and rulers change where and when the waves change, at the waves' finite speed. That is an update law of general relativity's kind, kept as the comparison. As this model's statement it would conflict with the same-T update premise, under which clocks and rulers change at once on the zero-momentum T slices. Its equations are kept unchanged. So every result below is the comparison construction's mathematics, not a claim of this model. Section 1 also labels its "causality constraints": the energy conditions of Section 6 are general relativity's, kept as a comparison and not applied as requirements; hyperbolicity is a property of the appendix's own wave equations.

## The main results, at the strength they carry

1. **The wave equations.** Varying the action gives □_gϕ₁ + γ□_gϕ₂ + ∂V/∂ϕ₁ = 0 and the same with 1 and 2 exchanged, or K□_gΦ + V_,Φ = 0 with K = [[1, γ], [γ, 1]]. For |γ| < 1, det K = 1 − γ² > 0, K is invertible, and the system decouples: □_gΦ = −K⁻¹V_,Φ.
2. **The joint tensor.** The appendix defines T_μν^(joint) = −2∂L/∂g^μν + g_μν L and computes ∂L/∂g^μν. Its displayed T has a sign slip (E-13 below).
3. **Trace and potential.** For the displayed T, the trace is T^(joint) = −(X₁₁ + X₂₂ + 2γX₁₂) + 4V, so V = ¼T^(joint) + ¼Tr(KX). The kinetic part is then M_μν = Σ_ab K_ab ∂_μϕ_a ∂_νϕ_b.
4. **The step to the metric fails as printed.** The appendix says that M_μν has rank 4 and fixes g_μν up to a factor Ω². It is built from two gradient covectors, so its rank is at most 2 (E-14 below). The tensor M^(ortho) it uses is not defined.
5. **The script.** The Python check of Section 8 confirms the identity of point 3 at its data (γ = 0.35, the flat metric, V = 0.5). It computes no reconstructed metric, so it does not test point 4.

## What Lean verifies

Appendix E has 16 claims: **10 verified**, **3 blocked**, **3 non-formal**. The module is `Gemini.B.JointMetric` (standard axioms only).

- **Verified.** `AE_3_2`, `AE_3_3`, `AE_3_4` (the matrix form, det K and K⁻¹, the decoupled system); `AE_4_2` (the derivative of L with respect to g^μν); `AE_4_3_computed`, `AE_4_3_as_printed_fails` and `AE_4_3_as_printed_false` (E-13); `AE_5_1`, `AE_5_2`, `AE_5_3` (trace, potential and M_μν for the displayed T); `AE_5_4_computed`, `AE_5_4_as_printed_fails` and `AE_5_4_as_printed_false` (E-14); `AE_8_1` (the script's identity).
- **Blocked, with the goal stated (2).** AE-3-1, the Euler–Lagrange equations with √−g, and AE-4-1, Jacobi's formula for the derivative of a determinant. Both are within reach of the Lean library.
- **Blocked by mathematics the Lean library does not have yet (1).** AE-6-2 needs a definition of strict hyperbolicity and the theorem relating it to det K; the appendix does not define the term either. Its algebra, 1 − γ² > 0 ⟺ −1 < γ < 1, is verified (`AE_6_2_algebra`).
- **Non-formal (3).** AE-1-1 (the objectives), AE-6-1 (general relativity's energy conditions) and AE-7-1 (the description of a test the script does not run).

## The relations that fail as printed

- **E-13 · the joint stress-energy tensor (AE 4).** Classification: **a slip of sign, inside a construction that is itself inherited.** The failing step is the substitution of ∂L/∂g^μν into T_μν = −2∂L/∂g^μν + g_μν L. The inherited item that carries the passage is the variational stress tensor of field theory, written for signature (−+++), of general relativity's kind (comparison). The corrected algebra: the defining formula gives T_μν = −(∂_μϕ₁∂_νϕ₁ + ∂_μϕ₂∂_νϕ₂ + γ(∂_μϕ₁∂_νϕ₂ + ∂_μϕ₂∂_νϕ₁)) + g_μν L, the negative of the displayed kinetic part. To keep the displayed T, the Lagrangian would need L = −½X − V. Points 3 and 5 hold for the displayed T, as certified; with the defining formula's T the trace changes sign and V = ¼Tr(KX) − ¼T.
- **E-14 · the closure map from T^(joint) to g (AE 5).** Classification: **an inherited construction.** The inherited item is the metric as a field set by the waves' gradients, of rank 4: general relativity's kind of construction, "finite-speed field dynamics for the metric" in the status note's words. Lean proves rank M ≤ 2, so the printed rank-4 statement is false. With the inherited construction removed, the package's own premises give the clocks and rulers from the work integral instead: F = 1 − L/r, the ruler dℓ = dr/f and the static line element for one body, and for several bodies the added squared-clock deficits, each derived on its named premises in the main manuscript's track. None of those steps uses M_μν.

## Where it parts from general relativity

**The premise of general relativity touched:** that the metric follows the waves at their finite speed, so that every gravitational update is retarded, the pattern of clocks and rulers carrying energy and momentum of its own.

The appendix's step from the waves to one metric fails as printed even inside the comparison: two waves supply two gradients, and two gradients cannot fix a rank-4 metric. This model does not need the step. Its clocks and rulers come from the work integral and the count, and they change at once when the count moves. Where the two differ, the burden is on general relativity's premise.

**The observation that could decide:** the time at which, at a distance d, the gravitational acceleration changes after a known change at the source, compared with d/c, with all momentum counted.

General relativity's energy conditions (Section 6) are general relativity's demands on a source. They have not been shown to follow from the conservation laws, so this model is not required to meet them.

## What is not yet understood

- How a shared metric of this kind would change under the same-T update premise.
- Which construction from the waves, if any, fixes a full metric: Appendix E's map does not, and the appendix gives no replacement.

## What the results rest on

The scalar action and its Lagrangian (IMPORT, field theory; comparison); the premise that the metric follows the waves at finite speed (IMPORT, comparison only, a premise of none of the theorems, since none of them is about time); mathematics. No result of this model rests on Appendix E.

## Checking it yourself

You can use AI agents to check the Lean derivations. Appendix E's Lean block is here:
https://github.com/ChrisBergstromBeamish/general-relativity-lean-proofs/tree/main/appendices/Appendix-E

We will write the full appendix once our AI usage resets.

## Requirements, in this folder

Written before the requirements and not yet audited against them.

THE NUMBER TEST (the author, 3 December 2026): "We CANNOT use a number. If we are using a number, then the work is not in the general sense." A statement or a step that uses a number is not general: one body, two bodies, one clock, one place, a power n = 1, a value such as r = 12L/7, the measured values of a chosen object. Write N bodies, N places, N clocks, every n, every r. One is allowed where it represents N point masses as one point mass (the author, 3 December 2026); a conversion to one observer's units stays as written. What passes the number test, and what never does (the author, 3 December 2026). It passes: a conversion to one observer's units; one point mass that represents N point masses; a number the mathematics produces (the 2 in L = 2G𝓜/C², an exponent, a factor ½); the number of continuous derivatives a statement needs; one time coordinate and three distance coordinates, a specific case the author allows ("we can have only one time coordinate and three distance coordinates"; Dimensions_Sketch.html shows the results for any number of distance coordinates); a number inside a transitive argument, "if and only iff it is required for the transitive argument", with the transitive argument made explicit and obvious; a specific case "if, and only if it shows that a specific use case that is commonly referenced in textbooks is invalid and names the general case that must be solved instead AND points to the general case"; labels (section numbers, dates, line numbers, names such as O1 and G3). It never passes: an approximation. "First order" and "second order" imply approximations; they are replaced by the general calculation, and flagged as probably an unnecessary argument about a specific case.

The full requirements, with the ten questions every proof and every step has to pass: [REQUIREMENTS.md](../../../REQUIREMENTS.md).
