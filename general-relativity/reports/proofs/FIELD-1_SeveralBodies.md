# FIELD-1, piece 3 — SeveralBodies: the exact sum, the potential energy once, and the parting q₁q₂

*Lean module `Proofs.FieldEquations.SeveralBodies` · file `Proofs\FieldEquations\SeveralBodies.lean` · certified 29 November 2026: no `sorry`, `admit`, axiom declaration or `native_decide`; every theorem (22) rests on `propext`, `Classical.choice` and `Quot.sound` only · imports Mathlib and `Proofs.FieldEquations.CurvatureForm`.*

The draft's section 13, lines 13− and 14− (red, comparison side) and 20+ and 21+ (green):
- 13−: "For bodies at rest on one line and held apart, the clock rates multiply (Weyl's solutions, with each body's rate taken in his coordinates); for two deficits \(q_1\) and \(q_2\):" 14−: \(F=(1-q_1)(1-q_2)\)
- 20+: \(F(\mathbf x)=1-\sum_a\frac{L_a}{|\mathbf x-\mathbf x_a|},\qquad L_a=\frac{2G\mathcal M_a}{c^2}\)
- 21+: "The squared-clock deficits add, exactly: for the same two deficits \(F=1-q_1-q_2\) (Section 4, statement 7)."

The draft's step 7: "A frame held at rest at \(\mathbf x\) reads every one of the masses in its own unit, \(\mathcal M_a/f\), and its law of gravity is Newton's with those masses, in which the accelerations of several bodies add. Its ruler along the force is at \(f\) (premise 5), and once more the frame's heavier reading and its smaller unit cancel." The counts are complete counts, each entry once (CS-A22).

## 1. What it proves

**The grid of the frame of the calculation.** `gridDist` is the Euclidean distance; `gridDist_eq_dist`, `gridDist_triangle`, `gridDist_comm`, `gridDist_pos`, `norm_sub_le_gridDist`.

**The exact sum, from the addition of the accelerations, with no field equation.**
- **`hasFDerivAt_pointSum`.** Off the bodies the sum has \(\nabla F=\sum_aL_a(\mathbf x-\mathbf x_a)/|\mathbf x-\mathbf x_a|^3\) (`gradSum`). Helpers: `hasFDerivAt_sqSum`, `hasFDerivAt_invDist`, `pointSum_tendsto_one`.
- **SB-1 `sum_from_gradient`.** Take a function whose gradient is, at every place off the bodies, \(\sum_a\lambda_a(\mathbf x-\mathbf x_a)/|\mathbf x-\mathbf x_a|^3\), and which tends to 1 far away. It equals \(1-\sum_a\lambda_a/|\mathbf x-\mathbf x_a|\) at every place off the bodies. The proof uses that the grid minus finitely many points is connected; no surface integral is used.
- **SB-2 `grad_of_frame_law`.** Each frame's law with the counts it reads, \(\mathcal M_a/f^{\,n}\), adds the bodies' accelerations, each with the inverse square. Premise 3's clock step on the ruler along the force (\(\nabla f=g_{\mathrm{hold}}/c^2\) in the grid) then gives \(\nabla(f^{\,n+1})=\sum_a((n+1)G\mathcal M_a/c^2)(\mathbf x-\mathbf x_a)/|\mathbf x-\mathbf x_a|^3\). For \(n=1\): \((c^2/2)\nabla F=\sum_aG\mathcal M_a(\mathbf x-\mathbf x_a)/|\mathbf x-\mathbf x_a|^3\), the equation of step 7.
- **SB-3 `several_bodies_clock`.** For every power \(n\), with the clock at A's rate far away: \(f^{\,n+1}=1-\sum_a((n+1)G\mathcal M_a/c^2)/|\mathbf x-\mathbf x_a|\). The deficits of \(f^{\,n+1}\) add exactly, at every strength.
- **SB-4 `several_bodies_F`.** For \(n=1\): \(F=f^2=1-\sum_aL_a/|\mathbf x-\mathbf x_a|\), line 20+. The squared-clock deficits add exactly.

**The parting from the multiplied rates.**
- **SB-5 `parting_q1q2`.** \((1-q_1)(1-q_2)-(1-q_1-q_2)=q_1q_2\), exactly.
- **SB-6 `fdr_clock_slower`.** For two positive deficits the f · dr clock is the slower, and the redshift of light leaving that place, \(1/\sqrt F\), is the higher, always.
- **SB-7 `parting_numbers`.** The deficits \(1/4\) and \(1/12\) give \(F=2/3\) here and \(11/16=0.6875\) for the multiplied rates. The deficits \(0.3\) and \(0.3\) give \(0.4\) and \(0.49\).
- **SB-8 `cancel_point_clock`.** The two-body example of step 7 has \(L_1=1000\) at 0 and \(L_2=500\) at 10 000. At \(x=10000(2-\sqrt2)\) (5857.9) the gravitational forces cancel, and \(F=(17-2\sqrt2)/20\) (0.708579). The clock there is slow by both deficits, \((2+\sqrt2)/20\) and \((1+\sqrt2)/20\).

**CS-A22: the potential energy of two bodies, counted once.**
- **SB-9 `entries_count_once`.** Three entries make three bodies in the sum: \(E_1\), \(E_2\) and \(U_{12}\), each with its \(E/c^2\). Their lengths add up to \(2G(E_1+E_2+U_{12})/c^4\), the length of the whole count, with the potential energy in it once.
- **SB-10 `far_total`.** Far from every body, \(|\mathbf x|\,(1-F(\mathbf x))\to\sum_aL_a\), wherever the entries sit. The far observer reads one body with the total count.
- **SB-11 `place_of_U`.** Moving the potential energy's entry \(\sigma\) between two places changes \(F\) by exactly \(L_\sigma(1/s_1-1/s_2)\). The change is at most \(|L_\sigma|\,d/(s_1s_2)\), with \(d\) the distance between the places.
- **SB-12 `trap_counts_twice`.** The trap gives each body its own count times the clock rate the other makes at its place: \(m_1\sqrt{1-2am_2}+m_2\sqrt{1-2am_1}\). Its first-order coefficient in \(a=G/(c^2d)\) is \(-2m_1m_2\). For the count of the pair, \(m_1+m_2-am_1m_2-\tfrac12a^2m_1m_2(m_1+m_2)\), it is \(-m_1m_2\). The trap holds the potential energy twice.
- **SB-13 `trap_numbers`.** For \(m_1=500\), \(m_2=250\), \(a=10^{-4}\): the count of the pair through the second order is 737.03125; the trap gives between 724.5 and 724.52.

## 2. What holds for every n

SB-2 and SB-3 hold for every \(n\): for every power, the deficits of \(f^{\,n+1}\) add exactly. The squared-clock deficits are the case \(n=1\). Which \(n\) is fixed by the update at every step (piece 1, OB-7; PROOF-3's `update_power_forces_one`), the premise that the count in each frame's law is updated as every reading of that frame is. **The conservation laws with the other premises alone do not force it** (PROOF-2's `countCloses_not_forced`). For several bodies the law holds each count as the frame reads it, \(\mathcal M_a/f\): the same premise, CS-P14, applied to each body. PROOF-3's theorem is stated for one body. SB-4 is the case \(n=1\), and SB-3 gives every other case exactly.

## 3. Where it parts from general relativity

- **General relativity's premise (A9).** The class of field equations Einstein chose: built from the metric alone, of second order, with a divergence that vanishes identically. They are not linear. For bodies at rest on one line and held apart, the logarithms of the clock rates add in Weyl's coordinates, so the rates multiply (comparison side, the draft's CS-P17).
- **The exact algebra.** Here \(F=1-q_1-q_2\); there \(F=(1-q_1)(1-q_2)\). They differ by exactly \(q_1q_2\) (SB-5). They agree to first order and part at the second. The f · dr clock is the slower (SB-6).
- **Where the burden lies.** On general relativity's premise that its non-linear class holds between bodies. The deficits add here because the accelerations add in each frame's law and the frame's heavier reading and smaller unit cancel (SB-2).
- **The observation that could decide.** The redshift of light from a place between two bodies with known deficits: \(1/\sqrt{1-q_1-q_2}\) here, against \(1/\sqrt{(1-q_1)(1-q_2)}\). The draft (section 14, part 2): "a comparison of the two at one and the same place, named by measurements, waits for that". "That" is the reading of the rulers between two bodies, which is not yet understood.
- **The potential energy.** General relativity's premise (Section 5, part 12): the energy of gravity has no place and no density of its own, and enters through non-linear equations. Here it is an entry of the count, counted once (SB-9, SB-10). Counting it twice is the trap (SB-12).

## 4. The premises, at their labels

| Input | Where | Label |
|---|---|---|
| Each frame's law with the counts it reads, the accelerations added, each with the inverse square | `hlaw` in SB-2 to SB-4 | CS-P14 (root input); for the count each frame reads, HINT, traced to premises 1 and 5 (PROOF-2's statement contract, I4); the inverse square DERIVED from premise 1 (PROOF-3's InverseSquare; piece 1, OB-0) |
| Premise 3's clock step on the ruler along the force, \(\nabla f=g_{\mathrm{hold}}/c^2\) | `hstep` | the paper's premise 3 with CS-P15 (the ruler along the force at \(f\)) |
| The grid of the frame of the calculation (distances unchanged across the force) | `gridDist` | CS-P15: derived for one body, carried over for several; where it is carried over, the paper's premise table labels it UNTRACED (Section 4) |
| The clock at A's rate far away | `hfar` | DEFINITION |
| The count of a pair, \(m_1+m_2-am_1m_2-\tfrac12a^2m_1m_2(m_1+m_2)\) | SB-12, SB-13 | the paper's result through the second order (CS-A22, point 2), stated there with its three conditions; used here only for the comparison with the trap |
| Weyl's multiplied rates | SB-5, SB-7 | IMPORT, comparison side |

**Law list.** CS-P14's addition of the accelerations is a root input. CS-P15 is carried over for several bodies. The count of the pair through the second order (SB-12, SB-13) is the paper's. It rests on the premise that "the count is a power series in the two masses with no other mass in it" (CS-A22). **Unreviewed laws and imports this piece rests on:** CS-P14 (the addition, an input); CS-P15 (carried over); the paper's count of a pair (only in SB-12, SB-13).

**Hypotheses with open status carried:** one, with a reason. SB-3 is stated for every \(n\). SB-4 (and piece 4's MV-1) takes the law with each count as the frame reads it, \(n=1\). For one body the update premise forces \(n=1\) (`update_power_forces_one`, piece 1's OB-7). For several bodies \(n=1\) is the same premise, CS-P14, applied to each body; a several-body form of PROOF-3's theorem is not formalized.

## 5. What it does not show, and the open gaps

- **Gap 1. The rulers between two bodies.**
  1. Exact gap: the reading of lengths, areas and light paths between two bodies (CS-A15: "This article claims the clock between bodies, and nothing about those").
  2. Why it matters: it names the place at which the two clocks of section 3 are compared.
  3. Current status: the clock between bodies is exact (SB-4).
  4. To close it: the rulers between two bodies with the ruler, scale and clock updated to the frame of the calculation.
- **Gap 2. Where the potential energy's entry sits** (CS-A22: "What is not yet understood. Where the point mass of the potential energy sits").
  1. Exact gap: at the bodies, in what shares, or between them.
  2. Why it matters: the clock beyond the first order near the bodies (SB-11).
  3. Current status: the total and the far \(1/r\) term are exact wherever it sits (SB-9, SB-10). The place changes \(F\) by at most \(|L_\sigma|d/(s_1s_2)\).
  4. To close it: the count of a pair from the third order on (the draft's number \(\lambda\)).
- **Gap 3. CS-P15 for several bodies.** The rulers across the force are carried over from one body. To close it: derive them for several bodies at one event, as OB-4 does for one.

## 6. Reproduce

```
cd ~/lean\gemini
lake build Proofs.FieldEquations.SeveralBodies
```
Result: "Build completed successfully". The module prints 22 `#print axioms` lines, each `[propext, Classical.choice, Quot.sound]`.
