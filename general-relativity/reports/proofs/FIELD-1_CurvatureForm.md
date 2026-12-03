# FIELD-1, piece 2 — CurvatureForm: (35), (36) and (37) in the draft's own variables

*Lean module `Proofs.FieldEquations.CurvatureForm` · file `Proofs\FieldEquations\CurvatureForm.lean` · certified 29 November 2026: no `sorry`, `admit`, axiom declaration or `native_decide`; every theorem (31) rests on `propext`, `Classical.choice` and `Quot.sound` only · imports Mathlib and `Proofs.FieldEquations.OneBody`.*

This piece covers the draft's section 13, "Einstein's equations, corrected", lines 11 and 12+ to 16+, in the curvatures \(C_n\) and \(K_{ab}\) as the draft defines them. \(C_n=(1/f)\,\partial^2f/\partial\ell_n^2\) is the curvature of the clock rate along the direction \(n\). \(K_{ab}\) is Gauss's curvature of space in the plane of \(a\) and \(b\). The draft's own words, section 10, step 7: "These are the relations to set beside Einstein's equations. There they are equations to be solved. Here they are properties of the result."

## 1. Where each holds, as the draft's lines say, and what is proved

| Line of section 13 | The draft's words | Proved here |
|---|---|---|
| 11 (grey), (35) | \(C_1+C_2+C_3=\frac{4\pi G}{c^4}(\varepsilon+S)\) | stated as general relativity's `GR35` (comparison side) |
| 12+ | "The clocks of f · dr satisfy (35) for any arrangement of point masses, as a result; in empty space it is \(\nabla^2F=0\) (Section 6, 10e)." | one body: CF-4, CF-5; any arrangement: CF-7 (\(\nabla^2F=0\) off the bodies) and CF-14 (\(C_1+C_2+C_3=\frac12\nabla^2F=0\) on the held rulers) |
| 8− (red), (36) | \(K_{na}+K_{nb}-C_n=\frac{4\pi G}{c^4}(\varepsilon-S+2P_n)\) | stated as `GR36r`, `GR36t` (comparison side) |
| 13+ | "(36), for each direction \(n\), holds around one point mass, for the ruler \(d\ell=dr/f\) of f · dr (Section 6, 10f)." | CF-4, CF-5 (along and across the radius) |
| 14+ | "For several point masses the ruler along the force follows the force at each place (Section 6, 10f)." | the held rulers `heldRulers` (along the force at \(f\), across unchanged), used in CF-12 to CF-15. (36) for several bodies is not claimed by the draft, and not here |
| 9− (red), (37) | \(K_{12}+K_{13}+K_{23}=\frac{8\pi G}{c^4}\varepsilon\) | stated as `GR37`; CF-2: it is the time-time part of Einstein's tensor |
| 15+ | "(37) is zero in empty space around one point mass, as here (Section 6, 10g)." | CF-4, CF-5 |
| 16+ | "Inside a round body the ruler along the radius is that of the frame of the calculation at each sphere, with the count inside read in that frame's units; the ruler that (37) sets there keeps A's scale in the count (Section 17)." | CF-9: what (37) sets inside a round body; CF-10, CF-11: the f · dr ruler equation of CS-A05 |

## 2. What it proves

**General relativity's still equations in the draft's variables (comparison side, premises of no result).**
- `GR35`, `GR36r`, `GR36t`, `GR37`: (35) to (37) for round still clocks and rulers with the clock \(N\) and the radial ruler \(B\), with \(C_\varphi=C_\theta\), \(K_{r\varphi}=K_{r\theta}\).
- **CF-1 `round_vacuum_iff`.** With every source zero, (35) and (36) in both directions are exactly \(R_{\mu\nu}=0\) (PROOF-1's definitions, through OB-1).
- **CF-2 `einstein00_round`.** \(R=2(2K_{r\theta}+K_{\theta\varphi})-2(C_r+2C_\theta)\) and \(G_{00}=c^2N^2(K_{r\theta}+K_{r\varphi}+K_{\theta\varphi})\). So (37) is general relativity's time-time equation, \(G_{00}/(c^2N^2)=8\pi G\varepsilon/c^4\).
- **CF-3 `eq37_of_35_36`.** \(2K_{r\theta}+K_{\theta\varphi}\) is half the sum of the left sides of (35), (36) along the radius and twice (36) across it. In the draft's words (line 4 of its algebra): "outside the matter (37) adds nothing."

**Around one body: properties of the result.**
- **CF-4 `fdr_curvature_form`.** For the f · dr clocks and rulers, outside \(L\): \(C_1+C_2+C_3=0\); \(K_{na}+K_{nb}-C_n=0\) along and across the radius; \(K_{12}+K_{13}+K_{23}=0\). These are the boxed relations of section 10, step 7, from OB-9's values.
- **CF-5 `fdr_satisfies_GR_vacuum`.** So general relativity's (35), (36) and (37) hold for them with every source zero. They hold as properties of the result; no equation was solved.
- **CF-6 `curv35_ruler_one`.** For every clock \(f\) with the ruler \(B=1/f\): \(C_r+2C_\theta=F''/2+F'/r=(r^2F')'/(2r^2)\). That is half the Laplacian of \(F\) in the radius; in empty space (35) reads \(\nabla^2F=0\).

**Any arrangement of bodies (the draft's "point masses").**
- **CF-7 `lap3_pointSum`.** \(F(\mathbf x)=1-\sum_aL_a/|\mathbf x-\mathbf x_a|\) has \(\nabla^2F=0\) in the grid of the frame of the calculation, at every place that is not one of the bodies, for any finite arrangement. The Laplacian is the sum of the pure second derivatives along the grid lines (`lap3`, `d2`). Helpers: `line_sq`, `uf_self`, `hasDerivAt_uf`, `hasDerivAt_ip`, `hasDerivAt_ip'`, `deriv2_of_hasDerivAt`, `gridDist_sq_pos`, `line_pointSum`.
- **CF-12 `held_vector`.** The vector identity, with no flux: on the held rulers (the ruler along the force at \(f\), the rulers across it unchanged, CS-P15), \(\sqrt{\det h}\;h^{-1}\nabla f=\nabla F/2\). It holds for any clock, at every place where \(F>0\) and the gravitational force is not zero. Helpers: `heldMetric`, `heldMetricInv`, `vecMulVec_sq`, `heldMetric_mul_inv`, `heldMetric_inv`, `heldMetric_det` (\(\det h=1/F\)).
- **CF-13 `held_lapBeltrami`.** Hence, for any clock, in any open region where \(F>0\) and the force is not zero: \(\Delta_hf=f\cdot\tfrac12\nabla^2F\), so \(C_1+C_2+C_3=\Delta_hf/f=\tfrac12\nabla^2F\) in the grid. \(\Delta_h\) is the Laplacian on the rulers \(h\) in divergence form (`lapBeltrami`); the draft writes the sum as \(\Delta_hf/f\) ("Along a unit direction \(n\), \(D_nD_nf/f\) is \(C_n\)"). Helper: `eventually_update_mem`.
- **CF-14 `eq35_any_arrangement`.** For the sum of step 7: \(C_1+C_2+C_3=\tfrac12\nabla^2F=0\) on the held rulers, at every place of such a region off the bodies. General relativity's (35) in empty space has the right side \(0\), so the clocks of f · dr satisfy (35) for any arrangement, as line 12+ says. Helpers: `gradPS`, `hasDerivAt_line_pointSum`, `continuousOn_pointSum`, `continuousOn_gradPS`.
- **CF-15 `exists_held_region`.** Such a region exists around every place off the bodies where \(F>0\) and the force is not zero.

**Inside a round body (line 16+).**
- **CF-8 `sphere_sum_hasDerivAt`.** \(K_{r\theta}+K_{r\varphi}+K_{\theta\varphi}=(1/r^2)\,d[r(1-1/B^2)]/dr\).
- **CF-9 `gr37_interior_ruler`.** What general relativity's (37) does inside a round body (comparison side). If (37) holds on \((0,R]\) with the energy density \(\varepsilon\), and the ruler is finite at the centre, then \(1/B^2=1-\ell(r)/r\) with \(\ell(r)=(8\pi G/c^4)\int_0^r\varepsilon u^2du=2Gm(r)/c^2\), where \(m(r)=\int_0^r4\pi u^2(\varepsilon/c^2)\,du\). The ruler at each sphere is set by the count inside it as one density for every frame: "the ruler that (37) sets there keeps A's scale in the count".
- **CF-10 `csA05_ruler_root`.** The f · dr ruler equation around a round arrangement at rest (CS-A05, from premise 3) is \((ds/d\ell)^2+(2sg/c^2)(ds/d\ell)=1\). Its root with \(ds/d\ell\ge0\) is \(\sqrt{1+k^2}-k\), with \(k=sg/c^2\). The ruler is set by \(g\), the acceleration that holds the frame at rest there.
- **CF-11 `csA05_ruler_outside`.** Outside one body, with \(ds/d\ell=f\) and \(g=G(\mathcal M_{\mathrm{enc}}/f)/s^2\), that equation is exactly \(f^2=1-L/s\): the ruler \(d\ell=dr/f\).

## 3. Where it agrees with general relativity, and where it parts

- **Agreement, one body, empty space.** The f · dr curvatures satisfy (35), (36) and (37) with zero sources (CF-5). General relativity solves these equations; here they are properties of a result obtained with no field equation (piece 1). The agreement is no confirmation, for the reason piece 1 gives (PROOF-2's T5.1 to T5.3).
- **Several bodies.** (35) holds for any arrangement on the held rulers (CF-14). General relativity's full set of still equations is not linear (A9): for bodies held apart its clock rates multiply, and the two part by \(q_1q_2\) (piece 3).
- **Inside a round body.** General relativity's (37) sets the ruler from the count inside each sphere as one density for every frame (CF-9). The f · dr ruler is set by the holding acceleration of the frame there (CF-10). The premise of general relativity this touches is one count inside each sphere for every frame, and its equations holding inside matter. The burden is on that premise. The draft names the observation that bears on it (section 14, part 2). For a round fluid body, general relativity's equations inside matter exclude a surface line above 200 percent (Buchdahl's limit), and the conservation derivation does not. The interior results themselves are the paper's Section 17 and are not formalized here (gap 4).

## 4. The premises, at their labels

| Input | Where | Label |
|---|---|---|
| The curvature of a metric, the Laplacian on rulers in divergence form, the grid Laplacian | PROOF-1's definitions, `lapBeltrami`, `lap3` | mathematics (definitions) |
| The f · dr clocks and rulers of one body | OB-9 (piece 1) | DERIVED in piece 1, from the premises listed there |
| The sum \(F=1-\sum_aL_a/|\mathbf x-\mathbf x_a|\) | `pointSum` | DERIVED in piece 3 (SB-1 to SB-4) |
| The held rulers for several bodies: along the force at \(f\), across unchanged | `heldRulers` | CS-P15: derived for one body (OB-4); carried over for several, as the draft's premise table names it; where it is carried over, the paper's premise table labels it UNTRACED (Section 4) |
| General relativity's (35) to (37) | `GR35`, `GR36r`, `GR36t`, `GR37` | IMPORT, comparison side only; premise of no result |
| The CS-A05 ruler equation | CF-10, CF-11 | the draft's premise 3 (CS-P05), stated there as derived from the paper's Section 4 |

**Law list.** The held rulers for several bodies (CS-P15) are carried over, not derived for several bodies: on the list for the author's review. **Unreviewed laws and imports this piece rests on:** CS-P15 (for CF-12 to CF-15); the imports of piece 1 through OB-9.

**Hypotheses with open status carried:** none.

## 5. What it does not show, and the open gaps

- **Gap 1. The sum of the \(C_n\) and the Laplacian on the rulers.**
  1. Exact gap: CF-13 and CF-14 take \(C_1+C_2+C_3\) as \(\Delta_hf/f\) with \(\Delta_h\) in divergence form. The draft writes the same identification. The equality of the trace of the second derivatives along the straight lines of \(h\) with the divergence form is standard Riemannian geometry, not formalized here.
  2. Why it matters: it carries line 12+ from \(\nabla^2F=0\) to the draft's variables for several bodies.
  3. Current status: for one body the draft's own definition gives the same (CF-6, through OB-1).
  4. To close it: formalize \(\mathrm{tr}_h\nabla^2f=|h|^{-1/2}\partial_i(|h|^{1/2}h^{ij}\partial_jf)\) for a metric on the grid.
- **Gap 2. The rulers between two bodies.**
  1. Exact gap: the draft (line 14+, CS-A15): "Which frame of the calculation applies between two bodies, for the lengths, areas and light paths there, is not yet stated". (36) and (37) for several bodies are not claimed.
  2. Why it matters: a comparison of the clocks of the two derivations at one and the same place between two bodies, named by measurements.
  3. Current status: the clock between bodies (piece 3) and (35) for any arrangement (CF-14).
  4. To close it: the reading of the rulers between two bodies with the ruler, scale and clock updated to the frame of the calculation.
- **Gap 3. Where the gravitational force is zero.** At a place where the forces of the bodies cancel, the direction along the force is not defined, and CF-14 needs the force not to be zero. That is a limit of the formalization, not of (35): there \(\nabla f=0\), so \(\sqrt{\det h}\,h^{-1}\nabla f=0=\nabla F/2\) whatever unit direction the ruler along the force is given; the vector of CF-12 is then \(\nabla F/2\) on the whole region, and the divergence form of gap 1 gives \(C_1+C_2+C_3=\tfrac12\nabla^2F=0\) there as well. That step is not formalized. What ruler a frame there reads along the line of the bodies is not yet understood. The clock there is the sum (piece 3, SB-8).
- **Gap 4. The f · dr ruler inside a round body.** The draft's line 16+ refers to the paper's Section 17, which gives the clock and the holding acceleration inside a body. That section is not among this unit's sources. CF-10 and CF-11 give the ruler equation and its value outside. Its interior solution is not formalized here.

## 6. Reproduce

```
cd ~/lean\gemini
lake build Proofs.FieldEquations.CurvatureForm
```
Result: "Build completed successfully". The module prints 31 `#print axioms` lines, each `[propext, Classical.choice, Quot.sound]`. The warnings are linter notes only.
