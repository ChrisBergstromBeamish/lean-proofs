# Wave-Function Foundations of Forces, Singularity-Free Gravity, and Spacetime Curvature

## Curved space from the work integral · main manuscript

*Chris Bergstrom · 29 November 2026*

**About this text.** This is the main manuscript in a short form: about twenty pages on the physics, with a summary of two to three pages for each appendix. The full mathematics and physics are in Lean. You can use AI agents to check the Lean derivations; they are in the repository https://github.com/ChrisBergstromBeamish/general-relativity-lean-proofs, with one folder for each appendix under `appendices/`. We will write the full appendices once our AI usage resets.

**Two references used throughout.** Wherever this text shows or uses a calculation of Einstein's or of Schwarzschild's, it marks it with one or both of these tags. Both are stated in full, with their Lean proofs, in Section 11.

- **[U-1]** Einstein's field equations are not a consequence of the conservation laws. Lean proves the implication false (PROOF-1).
- **[U-2]** Einstein's and Schwarzschild's calculations hold one number for the source, fixed far away and the same for every frame, where the count as each frame reads it belongs. Lean proves that this breaks the count at every change of frame, on the premise that each frame's readings are updated by f · dr as the frame changes (PROOF-2 and PROOF-3).

**Contents.**
1. The idea
2. The complete count
3. The work integral
4. Clocks and rulers from conservation
5. One body: the clock, the ruler and the curvature
6. Several bodies, and where potential energy sits
7. The same-T update premise
8. Light past a round body
9. The causal boundary and the relay
10. The wave-function core
11. The comparison with general relativity
12. What Lean verifies
13. What is not yet understood
14. What the results rest on
15. The appendices and the Lean repository

---

## 1. The idea

Hold a stone above the ground and let it go. It speeds up as it falls, and its energy of motion grows. Every physics course tells us where that energy comes from: from the gravitational potential energy. This manuscript takes that answer at its word and asks what it requires, at every strength of gravity, if the energy inside a closed surface is really constant.

Put a closed surface around the Earth and the stone, a jar, and let a far observer A, at rest with the jar, count everything inside it in A's own units: the rest energies, the energies of motion, and every kind of potential energy, each counted once. Divide the total by c² and call it **the count**, 𝓜_enc. Nothing crosses the jar, so the count does not change. That is the whole starting point.

Now look at the stone from the places it passes. A frame held at rest beside the stone's path reads the stone's energy as γm₀c², and γ grows as the stone speeds up. A's count does not grow. The two can agree only if the clocks and rulers of the places the stone passes are not A's. Lower down, a clock held in place runs slower than A's by a factor f, and the ruler laid along the direction of gravity is shorter in the same proportion. When we follow the work done on the stone step by step, the integral of force dotted with displacement, **f · dr**, conservation fixes how f changes from place to place. The clocks, the rulers, the redshift of light, the turning of starlight past the Sun and the curvature of space all follow from it. That is what we mean by curved space from the work integral.

Three features set this account apart.

1. **Every frame reads its own value.** A frame held near the body reads the body's count as 𝓜_enc/f, while A reads 𝓜_enc. Both readings are real, each in its own frame, and conservation joins them through f · dr at every step. A frame held at rest is only a way to calculate what a frame at that place would read; neither the mathematics nor the physics needs a body to be held there.
2. **When the count moves, every clock and ruler changes at once.** Light does not carry the change to them. Light carries energy, and it carries what an instrument registers.
3. **At the gravitational radius L = 2G𝓜_enc/c², the clock of a frame held at rest reaches zero.** A zero is not a singularity. How fast a frame must move to leave depends on the frame.

The place where this account parts from Einstein's can be stated exactly. Einstein's derivation, and Schwarzschild's solution of it, keep one number for the source, fixed far away and the same for every frame, where each frame's own reading of the count belongs **[U-2]**. Put each frame's reading back, and for one body at rest outside L the corrected calculation gives the same clocks, rulers and curvature as Schwarzschild's exterior. They agree there because Schwarzschild's exterior already carries each frame's reading, and the one far number fails inside that same solution **[U-2]**. Held where each frame's updated reading belongs, the one far number leaves the count short at every change of frame with a nonzero f · dr, outside L as well as inside it **[U-2]**. Where a calculation does not carry each frame's reading (a fall computed with a frozen reading, the inside of L, two bodies, a count that moves), the two part, and the sections below say exactly how. The step usually offered to join conservation to Einstein's equations does not hold **[U-1]**.

Sections 2 to 5 derive the clocks and rulers of one body from the count; Section 6 adds a second body; Sections 7 to 9 take up time, light and the causal boundary; Section 10 is the wave picture of matter; Section 11 sets the whole against general relativity.

## 2. The complete count

Choose a reference observer A, a closed surface and a reference arrangement. Express every contribution in A's energy units, and count each one once:

  E_enc = E_reference + ΔK + Σ_α ΔU_α + ΔE_other,  𝓜_enc = E_enc/c².

The reference energy includes the rest energy and the binding already present. The "other" entry holds heat, excitation and light inside the surface. With nothing crossing the surface, dE_enc/dt = 0 and the total momentum is constant. Those two statements are the conservation of energy and of momentum, and they are observed.

**Every source of potential energy is in the count, once.** Gravitational binding between bodies and within one body; electric and magnetic configuration energy; nuclear binding (already inside a nucleus's measured rest energy, so it is not subtracted again); the energy a decay releases (a difference between states, not a separate store); chemical energy; elastic energy ½kx²; surface energy; the energy of rotation. Each is the energy of an interaction or of the bodies themselves, and it is assigned to them. None is given to a field: a field is a collection of attributes and holds no energy of its own. For two bodies the gravitational radius of the pair is

  L = 2G𝓜_enc/c² = 2G(E₁ + E₂ + U₁₂)/c⁴.

**Why every entry, and why once.** Lift two opposite charges a height h without counting their stored energy U in the count, let them come together so that their energy of motion is K = U, and lower them again. Lifting and lowering would then return more work than was spent, by Kgh/c², or U(f₂ − f₁) in terms of the clock rates at the two heights: a machine that makes energy from nothing. Lean checks the algebra: U(f₂ − f₁) − Kgh/c² is of second order in gh/c² (`WorkIntegral.W6_10_2`). Counting the stored energy once removes the machine. Counting it twice is the opposite error. For two bodies held apart, taking each body's count at the clock rate the other makes at its place holds their mutual binding twice; Section 6 gives the numbers.

**Premise 1.** *The gravitational force between two Gaussian surfaces is time invariant.* The count inside a closed surface does not change, so the far gravitational force that it sets does not change either. The count inside a closed surface is the complete energy inside it, in one observer's units. It is not a flux, and nothing in this manuscript is stated through one.

## 3. The work integral

A body whose rest energy is m₀c² falls past a row of frames held at rest. Each frame reads its energy as mc² = γm₀c². In one step dℓ along the fall, gravity does the work dW = m g·dℓ on the body, and the body's reading grows by dm = dW/c². The work acts on the body as it is at that step, so

  dm/m = g·dℓ/c²,  m_B/m_A = exp(∫_A^B g·dℓ/c²).

The reading compounds, like interest paid on a growing balance.

**A worked fall.** Take L = 1000 and let the stone go from rest at r = 2000, where f = √(1 − L/r) = 0.70711 (Section 5 derives this f). The table gives the clock rate f of the frame held at each place, the stone's γ there, its energy of motion in A's units, the drop in f times its rest energy, and its entry γf in A's count, all per unit of its rest energy.

| r | f | γ | f(γ − 1) | f(2000) − f(r) | γf |
|---|---|---|---|---|---|
| 2000 | 0.70711 | 1 | 0 | 0 | 0.70711 |
| 1500 | 0.57735 | 1.22474 | 0.12976 | 0.12976 | 0.70711 |
| 1100 | 0.30151 | 2.34521 | 0.40560 | 0.40560 | 0.70711 |
| 1010 | 0.09950 | 7.10634 | 0.60760 | 0.60760 | 0.70711 |

Between 2000 and 1100 the integral ∫g·dℓ/c² is 0.852374, and its exponential is 2.34521, the stone's γ at 1100. At every step the energy of motion the stone gains in A's units equals the drop in f times its rest energy, so its entry in A's count stays at 0.70711. The gravitational potential energy of the stone is that drop. It is already in the count, and it must not be added again.

**Freeze the reading, and the count breaks.** Hold the stone's reading at its starting value instead, a constant where the reading as it is at each step belongs. The same integral then gives γ = 1 + 0.852374 = 1.852374 at 1100, and the stone's entry in A's count would be 1.852374 × 0.30151 = 0.5585, against 0.70711 when it was let go. The count does not close. Lean proves this for every fall between two different clock rates, not only for these numbers. With I = ln(f₁/f₂), the frozen reading gives γ₂ = 1 + I, and the entry γ₂f₂ falls short of f₁ by exactly f₂(e^I − 1 − I) > 0 (`frozen_reading_breaks_count`). The compounded reading gives γ₂ = e^I and keeps the count exactly (`compounded_reading_keeps_count`). The worked numbers are certified too: 0.85237 < I < 0.85238 and 0.5585 < (1 + I)f(1100) < 0.5586 (`worked_fall_instance`). This is the first exact place where a constant held where each step's reading belongs breaks the conservation of energy **[U-2]**.

## 4. Clocks and rulers from conservation

**The clock.** In A's units the stone's energy is f times its local reading, E^(A) = f E_local. Its entry in A's count does not change while it falls freely, so

  γf = e, a constant for each freely moving body,

and between two places the clock rates of held frames are in the inverse ratio of the readings: f_A/f_B = m_B/m_A, or d ln f = g_hold·dℓ/c², with g_hold the acceleration that holds a frame in place. A body let go from rest far away has e = 1, so γ = 1/f and its speed past a held frame is v = c√(1 − f²).

**The redshift.** Identical atoms emit the same local energy E = hν with the same Planck constant everywhere. In A's units that energy is scaled by f, so light climbing out from a held frame reaches A redshifted by 1 + z = 1/f. For light sent from a held frame whose clock runs at f₁ to one whose clock runs at f₂, 1 + z = f₂/f₁. Light sent up a tower of height h and light sent down it differ in their fractional shifts by 2gh/c², to corrections of relative size gh/c². Pound and Rebka measured the ratio of the observed shift to 2gh/c² as 1.05 ± 0.10, and Pound and Snider as 0.9990 ± 0.0076. The derived ratio is 1. No principle of equivalence is used: the shift follows from the clock step alone.

**The ruler.** Matching the readings of a held frame and a freely falling frame as they pass, with special relativity at that one place, gives the held frame's ruler along the force: one coordinate step dr holds dℓ = dr/f of its ruler units. The rulers across the force are unchanged, and r is the circumference of a circle around the body divided by 2π.

**A clock on a rope.** Lower a frame on a rope and hold it at r. Three of its readings change against A's:
1. the count it reads for the body below is 𝓜_enc/f: 1.414 𝓜_enc at r = 2L, and 31.6 𝓜_enc at r = 1.001L;
2. its ruler along the rope is shorter: dℓ = dr/f, while its sideways rulers are unchanged;
3. its clock runs slow by f, and light from it reaches A with 1 + z = 1/f.

Cut the rope at r = 2L. The frame now needs no force: its accelerometer reads zero, and it keeps its own clock rate, ruler and scale along its fall, while each held frame it passes reads γ = e/f, with γf fixed at 0.70711. Freely moving frames carry no gravitational redshift of their own, which is why a small freely falling laboratory sees none across its size.

These are the clocks and rulers of a frame at every place, derived from the count, the work integral and special relativity at one place. No field equation has been used.

## 5. One body: the clock, the ruler and the curvature

**The last ingredient: how strong is gravity at a held frame?** Far away, Newton's law holds: g r² → G𝓜_enc. That observation fixes G. Two steps carry it to every strength.

- *The dependence on distance.* Premise 1, read for a round content (the gravitational force on a body outside does not change when the content changes its radius), together with Newton's law far away, gives the inverse square at every distance, with no flux (`inverse_square_from_premise1`). It takes two further inputs: the terms of the pieces add, each with one dependence on distance, and the grid of the frame of the calculation.
- *The count in the law.* Each frame's readings are updated by f · dr as the frame changes: premise 6 with statement 1, "An energy that the held frame reads as E counts as fE in A's units". That includes the count its law of gravity holds, d ln m = −d ln f. With Newton's law far away, the count in a held frame's law is therefore the count that frame reads, m = 𝓜_enc/f, at every place (`update_yields_countCloses`):

  g_hold = G(𝓜_enc/f)/r²,  with f the held frame's clock rate.

With the clock step and the ruler, g_hold = c² d ln f/dℓ = c² df/dr. So c²(f²)′ = 2c² f f′ = 2G𝓜_enc/r² = c²L/r², and with f → 1 far away,

  **F = f² = 1 − L/r,  f = √(1 − L/r),  g_hold = G𝓜_enc/(r²f)**  (r > L).

Lean proves that every positive solution of these steps on (L, ∞) has this form (`function_clock`, and `WorkIntegral.CS_6_3`). The force on a held probe, counted in A's units, is then f g_hold = G𝓜_enc/r²: Newton's law, with the complete count, at every strength (`function_counted_force_is_newton`). The clock and the ruler together give the line element

  ds² = −(1 − L/r)c²dt² + dr²/(1 − L/r) + r²dΩ²,  r > L.

**What one far number gives instead.** Put one number into every frame's law, the far count: g_hold = G𝓜_enc/r². The same clock step and ruler then give c² df/dr = G𝓜_enc/r², so f = 1 − L/2r, the only solution with f → 1 far away (`static_constant_clock`). At r = 2L this clock runs at 3/4 where the count as each frame reads it gives √(1/2) = 0.70711 (`static_constant_instance`), and √(1 − L/r) < 1 − L/2r at every r > L (`static_constant_clock_differs`). Converted to A's units with the frame's own unit, the far number is 𝓜_enc(1 − L/2r): it is the share f of the count as the frame reads it, and the share 1 − f is left out (`static_constant_count_in_A`, `static_constant_missing_share`).

**Why the far number breaks the count.** Take a count held at the reading of one frame, 𝓜_enc/f₁, and do not update it. Read in a frame whose clock runs at f₂, it counts f₂(𝓜_enc/f₁) in A's units, which falls short of the count by exactly

  𝓜_enc(1 − e^(−I)),  I = ln(f₁/f₂), the f · dr integral between the two frames

(`not_updated_count_fails`). The shortfall is zero only when f₁ = f₂. So it is not zero at any change of frame with a nonzero f · dr, outside L as well as inside it, and not only in a limit; its first order is 𝓜_enc I. The far number is the case f₁ = 1, and its shortfall is 𝓜_enc(1 − f), the share left out above. With the update the reading is 𝓜_enc/f₂, and it counts 𝓜_enc exactly. Write the law as holding 𝓜_enc/fⁿ: every power n meets the clock step, the ruler, Newton's law far away and the far normalization, with f^(n+1) = 1 − (n + 1)L/(2r) (`powClock_admissible`, `power_law_clock`), and the update forces n = 1 wherever a frame needs a force (`update_power_forces_one`). The headline theorem follows: the hidden static constant does not keep the count, in Einstein's derivation or in Schwarzschild's solution (`hidden_static_constant_does_not_keep_count`) **[U-2]**.

**What it rests on, exactly.** The conservation laws, with the clock step, the ruler, Newton's law far away and the far normalization, fix the count in a frame's law only far away (`count_closes_far_away`). They do not force n = 1: the far number, n = 0, meets every one of them (`countCloses_not_forced`). The update at every step is what the far number leaves out, and it is the premise on which the result is proved. That premise is stated in the sources and formalized at its label; it is not itself derived from the conservation laws in Lean. A second route gives n = 1 as well: a law that a frame writes with its own readings alone holds 𝓜_enc/fⁿ exactly when n = 1 (`own_readings_iff`), which rests on premise 7, that what each frame reads is real for it. The sources' third route, premise 1 written with a flux, is untraced and is not used.

**The observation that would fix n on its own.** One identified spectral line from the surface of a compact round body at rest, with x = 2G𝓜/(c²R) measured without general relativity: 𝓜 from a wide, slow orbit (Newton's law far away), and R as the circumference over 2π. The forward equation is 1 + z = (1 − (n + 1)x/2)^(−1/(n+1)), and at a known x the measured z fixes n uniquely (`redshift_fixes_power`). At x = L/R = 0.3445 the surface redshift is 20.8 percent for n = 0 and 23.5 percent for n = 1. How that radius is read for a compact body without the paths of light is not yet understood, and the published counts and radii of such bodies carry general relativity in their reduction, so they cannot serve as anchors. As a constraint, the lines on file already bear on n: the gravity paper's Section 17, statement 2, sets the two forms beside the observed surface lines, and in every row above 20 percent the observed redshift is higher than both calculations, with the n = 1 figure closer to it than the n = 0 one (PROOF-2, piece Basic: "They act as a constraint on n"). The rows keep their cautions: each line's identification is disputed or was not reproduced, and the masses and radii come from analyses that rest on general relativity.

**The curvature.** With ′ = d/dℓ = f d/dr, the clock and the areal radius give r′ = f, f′ = L/(2r²), r″ = L/(2r²) and f″ = −Lf/r³. The independent curvature components of the line element are

  C_r = f″/f = −L/r³,  C_θ = C_φ = f′r′/(fr) = L/(2r³),
  K_rθ = K_rφ = −r″/r = −L/(2r³),  K_θφ = (1 − r′²)/r² = L/r³,

and the invariant is R_abcd R^abcd = 4(C_r² + 2C_θ² + 2K_rθ² + K_θφ²) = 12L²/r⁶ = 48G²𝓜_enc²/(c⁴r⁶). At L = 1000 and r = 2000 the components are −1.25 × 10⁻⁷, +6.25 × 10⁻⁸, −6.25 × 10⁻⁸ and +1.25 × 10⁻⁷, and the invariant is 1.875 × 10⁻¹³. The Ricci contractions vanish (C_r + 2C_θ = 0, 2K_rθ − C_r = 0, K_rθ + K_θφ − C_θ = 0), so R_μν = 0 for this exterior. That is a consequence of the clocks and rulers, computed as identities of geometry; it is not assumed. (The source prints r″ = Lf/(2r²); the chain rule gives L/(2r²), and the components above already use the correct value. Lean decides both, `WorkIntegral.CS_7_1_rpp_computed` and `CS_7_1_rpp_as_printed_fails`.)

**The same numbers as Schwarzschild's exterior, and why that confirms nothing.** On r > L these clocks, rulers and curvature components are exactly those of Schwarzschild's exterior, with the same areal radius, far normalization and constant (`WorkIntegral.W6_10_1`, `GRClosure.agreement_static_exterior`) **[U-2]**. Agreement is not a result. Lean proves two things about Schwarzschild's own exterior: a frame held at r has the holding acceleration G(M/f)/r², with f the held frame's clock rate, which is the law with the count that frame reads; and the far number fails in that same solution at every r > L (`schwarzschild_holding_acceleration_carries_function`, `schwarzschild_violates_static_constant`) **[U-2]**. The agreement belongs to each frame's reading of the count, which the exterior solution already carries. It does not confirm Einstein's equations, which do not follow from the conservation laws in any case **[U-1]**.

**Frames that need no force.** For a body falling from rest far away, v = c√(L/r). Define its time by dT = dt + v dr/(c²F). The line element becomes

  ds² = −c²dT² + (dr + v dT)² + r²dΩ²,

so along the fall dT = dτ, and a slice of fixed T has the flat spatial line element dr² + r²dΩ². These frames share A's clock, carried inward. Their radial motion obeys (dr/dτ)² = c²(e² − F), and so d²r/dτ² = −G𝓜_enc/r²: Newton's form, in the body's own time, with the complete count. A fall from 50L to 1.5L takes ΔT = (2L/3c)(50^(3/2) − 1.5^(3/2)) = 234.4775 L/c.

**A shell built piece by piece.** Build a thin shell at areal radius R from pieces of rest energy dm c², each entering the count at the clock rate made by the pieces already there: d𝓜′ = √(1 − 2G𝓜′/(c²R)) dm. Integrating gives √(1 − L/R) = 1 − Gm₀/(c²R) and 𝓜 = m₀ − Gm₀²/(2c²R): the count is the rest energies less the binding, counted once. The work released, Gm₀²/(2R), belongs to whatever received it. The shell reaches L = R when m₀ = c²R/G, twice the count c²R/(2G) it then has.

## 6. Several bodies, and where potential energy sits

**Squared clock deficits add.** For several bodies with counts 𝓜_a at places x_a, on the flat calculation grid of the frame of the calculation,

  F(x) = 1 − Σ_a L_a/|x − x_a|,  L_a = 2G𝓜_a/c²,  f g_hold = (c²/2)∇F.

Each body takes its share out of the squared clock rate, and the shares add exactly. For L₁ = 1000 at x = 0 and L₂ = 500 at x = 10000:

| x | L₁/r₁ | L₂/r₂ | F | f |
|---|---|---|---|---|
| 4000 | 0.250000 | 0.083333 | 0.666667 | 0.816497 |
| 5857.9 | 0.170711 | 0.120711 | 0.708579 | 0.841771 |
| 8000 | 0.125000 | 0.250000 | 0.625000 | 0.790569 |

At x = 5857.9 the two holding forces cancel, yet the clock still runs at 0.841771 of A's. Zero force does not mean an unslowed clock.

**Against Weyl's product.** General relativity's static solution for two bodies held on a line multiplies the clock rates instead, each taken in its own coordinates **[U-1]** **[U-2]**. For the same two deficits q₁ and q₂ the two forms differ by exactly

  (1 − q₁)(1 − q₂) − (1 − q₁ − q₂) = q₁q₂

(`deficits_add_vs_rates_multiply`), and adding the deficits always gives the higher redshift (`fdr_redshift_higher`). At x = 4000 above, F is 2/3 against 11/16, and the redshifts are 22.47 percent against 20.60 percent; for two deficits of 0.3 they are 58.1 percent against 42.9 percent (`two_body_instances`).

**At what strength this holds.** The q₁q₂ difference is exact for the same two deficits. Which deficits two real bodies make at a named place depends on where their potential energy sits, and that changes the clock at the same second order. Lean shows that the counts add up to (E₁ + E₂ + U)/c² for every placement (`potential_energy_counted_once`); that taking each body's count at the clock rate the other makes holds the binding twice (`potential_energy_twice`); and that moving a share of the potential energy between two places within the pair moves the sum by at most q₁q₂/2 (`place_of_potential_energy`). So the parting is exact as algebra, and its value at a named place waits on how the rulers between two bodies are read, which is not yet understood. The observation that could decide is the clock rate measured between two bodies, at second order in their deficits. In the Solar System that product is below present measurements.

**The count of a pair.** Two bodies held at separation d have a count B(m₁, m₂), with B(m, 0) = m. Three conditions, exchange symmetry, the insertion of a small body at the clock rate it enters, B(m, dm) = m + √(1 − 2am) dm, and a power series in the two counts, give, with a = G/(c²d),

  B = m₁ + m₂ − a m₁m₂ − ½a²m₁m₂(m₁ + m₂) − ½a³m₁m₂(m₁² + m₂²) + λa³m₁²m₂² + ⋯

and leave λ free. For G = c = 1, m₁ = 500, m₂ = 250 and d = 10000, B = 737.5 to first order and 737.03125 to second. The reading m₁√(1 − 2am₂) + m₂√(1 − 2am₁) = 724.51 holds the binding twice. For bodies in motion the first-order count is m₁e₁ + m₂e₂ + Gm₁m₂/(c²d) = constant.

**λ, and where the binding sits.** Counting the overlap of the two bodies once, by building the pair piece by piece with each piece entering at the clock rate where it is placed, fixes λ where the clock rates are known.
- **A round body inside a round shell of areal radius R:** λ = −¼ exactly, with a = G/(c²R). The count is known in closed form, B = M₁ + M₂ − (1 − f₁)(1 − f₂)c²R/G, with f₁ and f₂ the clock rates each body alone makes at the shell; it reproduces every term the insertion fixes and fixes every doubly quadratic coefficient. The potential energy sits in the inner body: the count inside every sphere between the two, as A reads it, is N M₁ with N = f_B(R)/f₁(R), so at first order all of the binding is in the inner body, and from the second order on the shell's count also rises. This is constructed on the clock step for each piece, the round exterior and one count for each arrangement; the division also rests on a shell factor.
- **Two bodies at separate centres:** the overlap, counted once, reduces λ to one quantity, the regular part at a held body's own place of the clock rate's response to that body's own count through the other body (λ = −¼ exactly when it is −a(1 − f₁(d))), and to the ruler that names d to relative order a²m₁m₂. Both belong to the rulers between bodies, which are not yet understood. None of the three far-grid ways of combining two clock rates (shifts add, rates multiply, deficits add) reproduces the second-order term −½a²m₁m₂² that the insertion fixes.
- **Spread waves:** from the second order on, the count depends on the bodies' wave profiles.

The term λa³m₁²m₂² sets the far gravitational acceleration of a pair at rest at relative order ½λ(am)³ for equal bodies. Estimating it for binary pulsars needs the motion of two bodies beyond first order in this framework, which is not yet derived.

**The premise of general relativity this touches.** In general relativity the energy of a pair's interaction is held by the gravitational field and counted through the field equations **[U-1]**, and for bodies held at rest the stresses of whatever holds them apart enter their count. In the shell above, every entry is owned by a piece, no energy is given to a field, no field equation is used, and no support enters the count. The observation that could decide: the gravitational acceleration on probes between a body and a round shell around it, compared with that outside the shell (not measurable at present).

## 7. The same-T update premise

**Premise 6.** *The rulers are updated instantaneously (not transferred via information carried by light and at the speed of light). A clock and a ruler made of light do NOT carry the result to every clock and ruler. Requiring this would violate conservation of mass-energy.* Stated in full: when the count moves, every clock and ruler changes at once, and so does the gravitational force that the count sets, at one value of T, the time shared by the frames that need no force (A's time carried inward), on the common T slices of the closed system's zero-momentum frame. Positions, counts and forces are evaluated at that common T. The bodies hold all the momentum; clocks and rulers hold none. Light carries energy, and what an instrument registers comes with the light.

**The forces add to zero, exactly.** Write B for the count of the arrangement at the moment T, as a function of where the bodies are then. Moving one body by dxᵢ with the others in place takes the work c²(∂B/∂xᵢ)·dxᵢ, and the gravitational work, the integral of f · dr for that step, is its negative. So the gravitational force on the body is

  Fᵢ(T) = −c² ∂B/∂xᵢ.

Shifting every body by the same step changes nothing, because nothing crosses the closed surface and the grid is the same at every place. So Σᵢ ∂B/∂xᵢ = 0, and Σᵢ Fᵢ(T) = 0 at every moment, for any number of bodies and at every strength. With dpᵢ/dT = Fᵢ(T) and the bodies holding all the momentum, dP/dT = 0, and P(T) = P(T₀) for every solution (`SameT.AD_F1_2`, `AD_F1_4`, `AD_F3_2`).

**The frame and its time.** A closed system of count 𝓜_enc moving at v has E = γ𝓜_enc c² and P = γ𝓜_enc v, so exactly one far frame has P = 0; the boost to it is u = c²P/E, with |u| < c, and it stays constant while the parts rearrange (`AD_F2_1`, `AD_F3_1`). That frame is A's. Its time T is A's clock carried inward by the frames that need no force; for a fall toward one body, dT = dt + v dr/(c²F), as in Section 5. Other uniformly moving frames also see a constant total momentum (`AD_F2_3`), so the choice of the zero-momentum frame's slices is the premise's, not a consequence of the conservation of P alone. At each T the far gravitational force on a body is G𝓜_enc(T)m/r², with no delayed term (`WorkIntegral.CS_10_1`), and light leaving a closed surface lowers its count and that force at the same T (`AD_G1_1`).

**A body that splits.** Two bodies sit a distance d apart. One splits into two halves that move to ±s across the line, with no light emitted. At one moment the forces on the halves add to (−Kq, 0), with K = Gm₁m₂/d² and q = (1 + s²/d²)^(−3/2), and the reaction on the other body is (Kq, 0): the sum is zero (`forces_at_one_moment_add_to_zero`). Now give the other body instead the force that waited for light, the force of the body as it was before it split. The forces then add to (K(1 − q), 0), which is not zero for s ≠ 0, and the momentum of the bodies changes at that rate (`delayed_force_changes_momentum`). The same holds with the halves' own potential energy counted as a free share at their midpoint (`delayed_force_with_potential_energy_point`). For a trial delay τ_d, the total momentum changes at K[q(T − τ_d) − q(T)], not zero while q changes (`AD_G4_1`). With the bodies holding all the momentum, the same-T reaction is the only one that conserves it.

**What light does.** The squared clock rate at a fixed place changes at the instantaneous rate ∂F/∂T = −Σ_a[L̇_a/R_a + L_a R_a·v_a/R_a³]. A report of that change sent outward by light from r₁ to r₂ takes Δt = (1/c)∫dr/F(r) on A's clock. The update and its report are different things: the clocks and rulers change at once, and what an instrument registers comes with the light, along with the light's energy.

**The premise of general relativity this touches.** No preferred global T slicing exists, and every gravitational update is retarded at the speed of light, the pattern of clocks and rulers carrying energy and momentum of its own. In Einstein's derivation the speed c for changes comes from his field equations **[U-1]**: since those equations do not follow from the conservation laws, the speed of changes is a premise of general relativity, not a consequence of conservation. Where the two differ, the burden is on general relativity's premise.

**The observations that could decide.** Whether, after a known change at a source, an instrument takes up energy or recoils with no light from the event, and when it registers the change compared with the light; the recoil of the unsplit body in the arrangement above, at the same T or delayed; and the time at which, at a distance d, the gravitational acceleration changes, compared with d/c, with all momentum counted. Gravitational-wave and relativistic timing observations bear on this, and each registration time has to be read with the premises of its analysis listed, since what an instrument registers comes with the light.

**Not yet understood.** How T is built near two bodies that move (it is fixed to leading order), and, for a closed system inside a larger one, at whose moments the forces inside the part are taken.

## 8. Light past a round body

Around one round body that does not change, four statements hold: a frame held at a place has its clock at f of A's; its ruler along the force is shorter, dℓ = dr/f; its sideways rulers are A's; and light moves at c on every frame's own clock and ruler. Add one observed fact, that light is a wave whose wavelength is short compared with the distance over which f changes, and one premise, that no gravitational force acts on light. From these alone, with no formula of general relativity, the paths of light follow.

**The rays.** In A's terms light moves at cF cos α along the radius and cf sin α across it, where α is the angle to the radial direction. Follow the points of a wave front, each advancing at the local speed of light: the rays are the paths of stationary travel time on A's clock. That is a theorem, not an added law, and the frames that need no force, with their own clock T and rulers, give the same rays. Each frame registers the light's energy as E^(A)/f, with E^(A) the same along the ray. A ray keeps the quantity b = r sin α/f.

**The turning.** From far away to the closest distance r₀ and out again, the ray turns by an exact integral, which to first order is

  δ = 2L/b:  the clock gives L/b, and the ruler along the force adds another L/b.

The second order is (15π/16)(L/b)². No force acts on the light anywhere; the whole turning comes from the clock and the ruler at each place. An observer at distance r_E sees a far source at elongation ε from the body shifted outward by (L/r_E)cot(ε/2).

**The radar echo.** A radar signal that passes the body at r₀, is returned from a reflector at r_P and comes back to r_E returns later than the straight line in A's grid would give, by (2L/c)[ln(4r_E r_P/r₀²) − 1] for r₀ much smaller than r_E and r_P. The measurable part is its change with r₀, −4L/(cr₀), twice the clock-alone value. The turning and the delay are one result: the turning is the change of the one-way extra time with the closest distance.

**The figures for the Sun.** The Earth's orbit fixes G𝓜_⊙ = 1.32712426 × 10²⁰ m³/s², so L_⊙ = 2953.25 m. A ray grazing the Sun's limb turns by 1.7512 seconds of arc, of which the clock gives 0.8756″ and the ruler 0.8756″; the second-order term is 1.1 × 10⁻⁵″. Far radio sources at 1, 2 and 3 degrees from the Sun's centre are shifted by 466.6, 233.3 and 155.5 thousandths of a second of arc. A radar echo from a reflector at 1.524 AU whose ray grazes the limb returns 227.6 microseconds late, and the rate a radio link registers has the coefficient 4L/c = 3.94 × 10⁻⁵ s.

**Against the measurements.** Cassini's radio link past the Sun is reported, through the post-Newtonian reduction (an analysis built for general relativity's comparison), as γ − 1 = (2.1 ± 2.3) × 10⁻⁵. The derived results have the coefficient 2 where that reduction has 1 + γ, so read through it they are γ − 1 = 0, with no constant left free: 0.91 widths from the measured value. The designed VLBI session of 2018 gives values within one width; its global solutions lie 2.96 and 2.65 widths away, which the publication attributes to systematics "at the level of 2-3σ", stating no exclusion. With the tower measurements of Section 4, each is a consequence of the four statements and the anchor. They are also what general relativity gives; agreement is not a result.

**The premise of general relativity this touches.** Light moves on the null curves of one metric shared by every observer: (a) a ray law, the null geodesics; (b) one metric, for one round body Schwarzschild's solution of Einstein's equations **[U-1]** **[U-2]**. Here (a) is a theorem and (b) is not used: the calculation is done in A's frame with each frame's own readings converted into A's units. Part (b) is the same premise that, carried across L, merges the frames' different values into one event horizon.

**Where the two part, and what could decide.** (i) A deflecting body whose motion or count changes while the light passes, within d/c: here the light meets the clocks and rulers that the body sets at that same T; in general relativity, those set at its retarded place. For a body in uniform motion along the light at v, the turning is (2L/b)(1 − v/c) at first order, as in general relativity's calculation for a uniformly moving body **[U-2]**. The difference appears only for changing motion, and for the systems examined it is at most about 10⁻⁸ of the effect (a member of a compact binary); the timing of a pulsar's signal passing its companion near conjunction could decide. (ii) Light passing between several bodies, at second order in their deficits, once the rulers between bodies are stated. (iii) Light at L: anything, light or matter, arriving outside from inside an event horizon.

**Not yet derived.** The momentum account of the turned light; the construction in A's frame of the clocks and rulers of a moving body; light between several bodies, including the Sun in the Galaxy; rays that come closer than (3√3/2)L; the paths of planets beyond first order.

## 9. The causal boundary and the relay

**The edge belongs to a frame.** A body let go from rest far away has e = 1, and the speed it needs to escape from r is c√(L/r). At r = L that speed is c and the clock of a frame held there is zero (`Relay.W6_6_1`): this radius is the causal boundary of a frame held at rest, which is also its event horizon. A zero is not a singularity. A frame moving outward with count e needs much less: at L its extra speed along its motion is c(1 − e²)/(1 + e²), and for e ≥ 1 it needs none. The speed a frame needs depends on its own count, so the boundary is read by each frame, and it changes as the frame moves. The source pictures it as the end of a rainbow, a boundary that recedes ahead of the moving frame; what is derived is the speed each frame needs.

**Inside L.** There the clock rate of a frame at rest is f = √(L/r − 1). **Premise 7:** what each frame reads with its own clock and ruler is real for it. **Premise 8:** the one law of motion holds on both sides of L,

  (dr/dτ)² = c²(e² − |1 − L/r|),

and gives the speed c e at L. With it the count is kept on both sides, γ√|1 − L/r| = e (`one_law_keeps_count`), and the ruler's scale inside is fixed by premise 8 (`ruler_scale_fixed_by_premise8`). A body falling in with e turns at the base r = L/(1 + e²), where γ = 1 (`one_law_turn`): for L = 1000 and e = 0.5 the base is at r = 800 (`Relay.W6_6_5`). From there the gradient inside L takes it back out, through L at dr/dτ = ce = 0.5c, and to escape to infinity it needs a local speed of only 0.6c (`Relay.W6_6_8`).

**The photon leaves.** A photon of proper energy E sent outward by a frame moving outward at L has the conserved count (e + √(e² − F))E → 2eE there, which is E for e = 0.5. It reaches a far observer in a finite coordinate time, because the divergent parts of the travel-time integral cancel (`Relay.W6_6_11`). A photon sent from a frame held at L, or falling in, has zero conserved energy.

**Nobody watches the crossing.** For a frame A at rest at r = 200, inside L, the coordinate time for a photon to reach L grows without bound, and the ratios of clock rates across L are imaginary, ±i√|1 − L/r|. The photon still crosses L, through the frames it passes, carrying real energy, and its entry leaves the count inside L when it goes.

**The relay.** Station frames along the radius: A at 200, B at 900, the boundary C at 1000, D at 1100. A photon passed from Q to P is read with E_P = (f_Q/f_P)E_Q. Starting with E₀ at A, B reads 6E₀, and frames closer to C read 19.900 E₀ at 990, 63.214 E₀ at 999, 199.990 E₀ at 999.9 and 632.452 E₀ at 999.99. In the chain (f_A/f_B)(f_B/f_C)⋯ every intermediate factor cancels (`Relay.W6_7_3`), so the baton passes with no energy added, while each frame reads with its own clock and ruler, updated at once. Every frame measures the photon at c.

**A's stopwatch runs out of numbers.** Translating each runner's ruler step dℓ = dr/|f| and clock share |f|/|f_A| back to A's clock gives cT_A(r) = |f_A|[H(R_A) − H(r)], with H(r) = r + L ln|r/L − 1|. For A at 200 (|f_A| = 2): 2758.9 at 900, 7184.1 at 990, 11771.2 at 999, 16374.6 at 999.9 and 20979.6 at 999.99, with no finite value at L (`Relay.W6_7_5`). A mirror signal inside A's region comes back in finite time (5517.8 at this scale). The divergence comes from the zero of the held clock at L, not from a singularity of space.

**Two answers outside.** Stepping across C, A can compute what D at 1100 would read. Because f_A²/f_D² = (−4)/(1/11) = −44, the converted energy is E_D = ±6.633 i E₀, two imaginary answers, whatever the placing of the neighbouring frames, while D's own reading stays single, positive and real (`Relay.W6_8_1`). Three steps produce the pairs: f² < 0 inside L has the two roots ±i√(L/r − 1), with neither preferred (`premise7_two_complex_solutions`); time runs the other way across L, and the outward light speed on the far observer's clock, c(1 − L/r), changes sign there (+0.0909c at 1100, −0.111c at 900); and joining the two sides along a half-turn around L adds ±iπL/c to the far travel time, cΔt = 900 − 1000 ln 8 ∓ 1000πi for A to D (`Relay.W6_8_4`). Extended past the edge, A's clock gives every cT ≥ 0 two simultaneous radial positions, one inside C and one outside, from |x|e^x = 0.8e^(−0.8 − cT/2000) with x = (r − 1000)/1000 (`Relay.W6_8_5`); the inner branch ends at the emission event and the outer one comes in from infinity, so they never merge. These relay results are verified on their stated handoff and half-turn premises.

**What Schwarzschild's continuation does inside L [U-2].** Schwarzschild's solution keeps one constant for every frame and carries the same form to every r > 0 by a change of coordinates, F = 1 − L/r with ds² = −Fc²dt² + dr²/F. Lean proves what that form does inside L:
- no frame can be held at rest, no frame has a real clock rate with which to read 𝓜/f, and no observer is at rest (`continued_no_frame_at_rest`);
- the conserved quantity e becomes a component of momentum, which no observer at rest reads (`continued_conserved_e_is_momentum`);
- read by frames at rest with any real ruler, the count along the continued law is not constant: its square is at least L/r − 1, which has no bound (`continued_count_not_constant_any_ruler`); at L = 1000, e = ½ and r = 800 it is √3/2 against ½ (`continued_instance`);
- the statement that the continued form keeps the count inside L is false for every e (`schwarzschild_continuation_keeps_no_count`). The two laws' squared speeds differ by exactly 2c²(L/r − 1) (`continued_minus_one_law`).

So Schwarzschild's continuation keeps no count inside L **[U-2]**, and the one law with each frame's readings keeps it on both sides.

**The step at which the two accounts part most sharply.** General relativity merges the frames' different values into one event horizon: one metric, one constant, the same surface for every frame, crossed one way only **[U-2]**. Here each frame keeps its own values, and premises 7 and 8 stand in that step's place. A second place where this shows: for a round body inside a round shell, a frame held between them reads the inner body's count as M₁ in its own units, while A reads N M₁. For an inner body whose gravitational radius lies outside its matter, the clock rate near it still reaches zero where its own clock rate f₁ does, at r = 2GM₁/c²: that place is set by its count in the units of the frames around it, while A's count of it would put the place at 2GNM₁/c². (This is constructed on the shell factor, in the domain f₁(R) + f₂(R) > 1.)

**The observations that could decide.** Anything, light or matter, arriving outside from inside an event horizon; astrophysical signatures of rest energy crossing outward past an apparent causal boundary.

**Not yet derived.** The finite proper time to L from the base, which needs the interior law in a form the package does not yet trace; the energy and entropy of horizons when boundaries belong to frames; the momentum of the cross-edge description.

## 10. The wave-function core

**Particles are waves.** A particle's place is described by a wave ψ(r, t), and its density is ρ = |ψ|², with ∫|ψ|² d³r = 1. The Schrödinger equation, iħ∂ψ/∂t = −(ħ²/2m)∇²ψ + Vψ with a real V, gives the continuity equation ∂ρ/∂t + ∇·j = 0 with j = (ħ/m) Im(ψ*∇ψ): probability neither vanishes nor appears, and a change in one place is matched by the current through its edge (`WaveCore.W6_1_1` to `W6_1_5`). Appendix A shows that the exponent 2 in |ψ|² can be selected rather than assumed, from a local physical volume whose total is conserved.

**The collapse.** This model's premise on the collapse is that an observation collapses the wave function "everywhere at once and separately in each internal dimension". No calculation in this manuscript constructs a collapse; Appendix F's measuring event is summarized there with this premise stated.

**Gravity from overlapping waves.** Two bodies, each with its rest energy E_a spread over space as its squared wave, have the interaction energy

  U = −(G/c⁴)E₁E₂ ∬ |ψ₁(r₁)|²|ψ₂(r₂)|² / |r₁ − r₂| d³r₁ d³r₂,

the overlap of the two waves. When the packets are far apart compared with their widths this becomes −GE₁E₂/(c⁴R), and the force on one body is the gradient of the overlap, an integrated response over both packets. The inverse square is derived from the overlap, and at every strength from premise 1 with no flux (Section 5). Appendix B carries the same construction onto a curved space: the response Φ obeys a same-time equation, and the acceleration outside a round source is inverse square in the areal radius for every round spatial geometry.

**No point at the centre.** For a Gaussian packet ψ = (πσ²)^(−3/4) e^(−r²/(2σ²)), the density e^(−r²/σ²) has no point at its centre, and neither does its potential. With m the packet's rest energy divided by c², Lean finds that the potential printed in the source, −(Gm/r)erf(r/(√2σ)), belongs to the density of the wider width e^(−r²/(2σ²)); for the stated density the potential is −(Gm/r)erf(r/σ), with the finite centre value −2Gm/(√π σ) (`WaveCore.W6_3_4_computed`; a slip of a constant, the width). Either way the centre is finite, of order Gm/σ. The force between two identical packets is printed as F_d = −(Gm²/d²)[erf(d/(2σ)) − (d/(σ√π))e^(−d²/(4σ²))], which Lean confirms is the gradient of −(Gm²/d)erf(d/(2σ)), the interaction of two densities of that wider width (`WaveCore.W6_3_9`); near coincidence it vanishes linearly, F_d ≈ −Gm²d/(6√π σ³), so two packets at the same place feel no force. The tidal values stay finite, bounded by Gm/σ³; the printed central value is predicted to be 1/π of the value from the stated potential, which Lean has not yet decided. The finiteness holds for either width. The same holds for any round body with a bounded density: with the inverse square, the shells farther out than r give nothing at r, so the gravitational acceleration there is set by the count inside r alone, m(r)/r² in the proof's units; it is at most Kr/3 when the shell of radius a holds a count of at most Ka² da (a bounded density), and it goes to zero at the centre (`bodyForce_bound`, at first order in G).

General relativity's Schwarzschild form diverges at r = 0, and general relativity states that point to be a physical singularity **[U-2]**. Extended packets remove it. The observation that bears on the difference is a bound on the packet width σ in dense or early systems. Which ruler holds inside a body is not yet derived: the uniform interior of Appendix D has a finite central clock but an angular curvature that grows without bound at its centre, a different construction, kept beside this one.

**Entangled states.** Appendix F proves that the curved-space wave equation and the overlap interactions keep superposition when the waves share one geometry, through an explicit update of the frame and the clock with every derivative term kept, and that the same interaction acts on any entangled coefficient array of finitely many slots. Its measuring event conserves the complete energy and the angular momentum, and leaves the composite's geometry unchanged. The spatially resolved case of many bodies is not yet constructed.

**Two constructions kept as the comparison.** The source manuscript continues its Section 3, from "To achieve full field closure", through its Sections 4 and 5, with general relativity's constructions: the Einstein–Hilbert action, the field equations G_μν = (8πG/c⁴)T_μν and their semi-classical form, the covariant conservation ∇_μT^μν = 0 with the Bianchi identity, and the Schwarzschild recovery **[U-1]** **[U-2]**. Appendix E builds a shared metric from two waves in the same spirit. Read as this model's evolution in time, each would be a second update law, in conflict with the same-T update premise. They are kept unchanged as the comparison, and Section 11 says what Lean finds in them.

## 11. The comparison with general relativity

### 11.1 U-1: the field equations are not a consequence of the conservation laws

**The statement known to be false.** "The local conservation of energy and momentum, ∇_μT^μν = 0, together with the contracted Bianchi identity, ∇_μG^μν = 0, implies Einstein's equations G_μν = κT_μν, for every metric and every source." The source manuscript's Section 5 offers it as a derivation of curvature "purely from macroscopic conservation laws" **[U-1]**.

**The counterexample.** Take the source T = 0 and the spatially flat expanding metric g = diag(−1, t⁴, t⁴, t⁴), scale factor a(t) = t², on t > 0. Both hypotheses hold exactly: ∇·T = 0 because T = 0, and ∇·G = 0 by direct computation. But G₀₀ = 12/t² and G₁₁ = G₂₂ = G₃₃ = −8t², not zero. The scalar curvature R = 36/t² is the same in every chart, so this is no effect of coordinates. With a cosmological constant the conclusion G = κT − Λg needs Λ = 12/t² from one component and Λ = 8/t² from another, so no Λ works either. Lean: `Proofs.KnownFalse.conservation_and_bianchi_do_not_imply_einstein`, with the forms `_lambda`, `_lorentzian` and `no_coupling_constant_makes_it_true` (PROOF-1, 36 theorems, axioms `propext`, `Classical.choice` and `Quot.sound` only). The package's own form is `GRClosure.W6_5_1`.

**Where the step comes from instead.** The printed derivation reaches G = κT only by adding "linear coupling" and "the weak-field Newtonian limit". Those are general relativity's premises: in the list of Einstein's assumptions that the gravity paper, *Reconciling the Schwarzschild Solution with Conservation of Mass-Energy*, gives in its Section 5, they are the universal coupling to T (A10), the class of geometric tensors (A9), Λ = 0 (A12) and the Newtonian correspondence (A11). So in this package the passage is an **inherited import**: general relativity's closure written in the model's voice (blocker E-16). Without it, the package reaches the static exterior of one body from f · dr, Section 5, with no field equation **[U-1]**.

**What Lean finds in the rest of the comparison passage.**
- **E-17, an inherited import.** The closure's own three items, the metric set by the source through the field equations, a source with zero radial stress, and ∇_μT^μν = 0, fail on their own terms: for T^tt = ρ_E/(Ac²) alone in the static metric, the only term of ∇_μT^μr is ρ_E A′/(2AB), which is not zero wherever ρ_E A′ ≠ 0 (`GRClosure.E17_static_dust`). The model's own exterior does not involve these items.
- **E-04, a slip of sign inside the inherited passage.** The printed A(r) = exp(+2∫…) has the opposite sign in its exponent to the one the radial equation with zero radial stress gives. With the corrected sign, A = 1 − 2G𝓜/(c²r) outside the source, while the printed sign gives its inverse (`GRClosure.W6_5_5`).
- **E-05, an inherited import.** The printed support acceleration sets c²(ln√A)′ equal to G𝓜_eff/r², Newtonian gravity's value stated as exact. With the corrected A it is G𝓜_eff/(r²(1 − 2G𝓜_eff/(rc²))) (`GRClosure.W6_4_4_computed`). The package's own premises give the held-frame acceleration g_hold = G𝓜/(r²f), and the quantity that equals G𝓜/r² is f g_hold, Section 5. The passage's "quantum pressure", which it uses to hold the source static, is not defined in the package; the model's own track needs no body held at rest.

### 11.2 U-2: a hidden static constant where the count as each frame reads it belongs

**The statement known to be false.** "One mass for the source, a number fixed far away and the same for every frame, with one metric and one static clock for every observer, keeps the count of mass-energy." In Einstein's derivation this is the count of the source defined far away, with one metric and one static clock (the gravity paper's Section 5, assumptions A1, A15, A17 and A18) **[U-1]**. In Schwarzschild's solution it is the premise that nothing changes with time, the one constant fixed by Newton's law far away, and the same form carried inside L by a change of coordinates (the gravity paper's Section 7: assumption 2, part 9, parts 15 to 17).

**The correction is one substitution:** the count as each frame reads it, 𝓜_enc/f, with each frame's own clock and ruler, updated by f · dr at every step. With it, for one body at rest outside L, the clock, the ruler and the curvature are Schwarzschild's: F = f² = 1 − L/r, B = 1/f, NB = 1 (`function_clock`, `schwarzschild_lines_from_count`, `exterior_agreement_is_the_function`). That is the sense in which the corrected calculation and Schwarzschild's are identical, and the only place where they are **[U-2]**.

**What Lean proves.** PROOF-2: 64 theorems, certified 29 November 2026 with the standard axioms only, in `Proofs\HiddenStaticConstant\` (modules `Basic`, `WorkedFall`, `StaticConstant`, `FunctionPutBack`, `Schwarzschild`, `AgreementIsNotConfirmation`, `Damage`). PROOF-3, the same day: 38 theorems more, standard axioms only, in the same folder (modules `CountFromConservation`, `CountPower`, `InverseSquare`). The documents are `reports\proofs\PROOF-2_*.md`.
1. **A reading frozen at one frame's value breaks a falling body's count**, in every fall between two different clock rates: 0.5585 against 0.70711 in the worked fall (`WorkedFall`, T3.1 to T3.5; Section 3).
2. **A count held at one frame's reading and not updated falls short in the next frame by exactly 𝓜(1 − e^(−I))**, with I = ln(f₁/f₂) the f · dr integral between the two frames (`not_updated_count_fails`). It is zero only when the two clock rates are equal, so the static constant fails at every change of frame with a nonzero f · dr, outside L as well as inside it. With the update, n = 1 (`update_power_forces_one`), and the headline theorem holds in Einstein's derivation and in Schwarzschild's solution: `Proofs.KnownFalse.HiddenStaticConstant.hidden_static_constant_does_not_keep_count` (Section 5) **[U-1]** **[U-2]**. This is proved on the update at every step: premise 6 with statement 1, each frame's readings, the count its law of gravity holds included, updated by f · dr as the frame changes.
3. **Schwarzschild's continuation keeps no count inside L** **[U-2]** (`schwarzschild_continuation_keeps_no_count`, T4.8), while the one law with each frame's count keeps it on both sides (`one_law_keeps_count`, T4.10; Section 9).
4. **Schwarzschild's own holding acceleration outside L is G(M/f)/r², with f the held frame's clock rate, which carries the function** (`schwarzschild_holding_acceleration_carries_function`, T5.1). The static constant fails in that same solution at every r > L (`schwarzschild_violates_static_constant`, T5.2). So the agreement there confirms nothing (`exterior_agreement_is_the_function`, T5.3) **[U-1]** **[U-2]**.
5. **The damage across L, for two bodies, and for changes at the speed of light.** The continued law and the one law differ by 2c²(L/r − 1) in their squared speeds inside L (T6.1). For the same two deficits, rates that multiply and deficits that add differ by q₁q₂ (T6.2 to T6.4), with the placement of the potential energy bounded at the same order (T6.2a to T6.2c; Section 6). Forces at one moment add to zero, while a force that waits for light changes the bodies' momentum (T6.5 to T6.6a; Section 7).
6. **The inverse square at every strength, from premise 1, with no flux** (`inverse_square_from_premise1`), with the addition of the pieces and the grid of the frame of the calculation as inputs (Section 5).

**What it rests on, exactly.** The conservation laws with the other premises alone do not force n = 1: every power meets them, and the static constant, n = 0, among them (`countCloses_not_forced`, `powClock_admissible`). The update at every step is what the static constant leaves out. That update is stated in the sources and formalized at its label; it is not itself derived from the conservation laws in Lean. The comparison side's own constant, one count defined far away for every frame, is not derived from the conservation laws either, and it omits the update; the burden is on that premise of general relativity. The observation that would fix n on its own is one identified surface line of a compact body at rest, with 2G𝓜/(c²R) measured without general relativity: at L/R = 0.3445 the surface redshift is 20.8 percent for n = 0 and 23.5 percent for n = 1 (Section 5).

### 11.3 Where the two accounts part

Agreement with general relativity is never, by itself, a result. Where the two differ, the burden is on general relativity's premise.

| Topic | This model | General relativity's premise | What the mathematics shows | Observation that could decide |
|---|---|---|---|---|
| A falling body's count | the reading compounds step by step | one count for the source, fixed far away **[U-2]** | a frozen reading breaks the count in every fall (Section 3) | (a statement of algebra; nothing further to observe) |
| The count in a frame's law of gravity | each frame's readings updated by f · dr; the law holds 𝓜/f | one count fixed far away for every frame **[U-2]** | a count not updated falls short by 𝓜(1 − e^(−I)) at every change of frame; with the update, n = 1 | one surface line of a compact body at rest, with 2G𝓜/(c²R) measured without general relativity |
| One body at rest, outside L | each frame's count 𝓜/f, from f · dr | the exterior set by Einstein's equations **[U-1]** | the same clocks, rulers and curvature; the solution already carries 𝓜/f **[U-2]** | none: they give the same numbers |
| Inside L, and the event horizon | each frame's own values; premises 7 and 8; the one law | one metric and one constant carried across L; one surface for every frame, crossed one way only **[U-2]** | the continuation keeps no count inside L; the one law keeps it | anything arriving outside from inside an event horizon |
| Several bodies | squared deficits add | the field equations' many-body metric; Weyl's product for bodies on a line **[U-1]** | q₁q₂ apart for the same deficits; placement bounded at the same order | clock rates between two bodies, second order in the deficits |
| When gravity changes | at once, on the common T slices | every update retarded at c **[U-1]** | a delayed force changes the bodies' momentum | the time of a change in gravitational acceleration at d, compared with d/c; recoil with no light |
| Where momentum and interaction energy sit | in the bodies and their interactions | in the gravitational field **[U-1]** | the shell's count needs no field entry and no support | probes between a body and a shell |
| The total of a closed system | the complete count is constant | a conserved integral needs a Killing symmetry | emission lowers the count and the far force at the same T | the far force of a radiating system against its emitted energy |
| Light | rays from wave fronts, on each frame's clock and ruler | null geodesics of one shared metric **[U-2]** | the same turning and delay for one body | light past a body whose motion changes within d/c; light between bodies |
| The centre | a finite core of extended waves | a point singularity at r = 0 **[U-2]** | finite potential, zero central force, finite tides | bounds on the packet width σ |

## 12. What Lean verifies

Every certified theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. A **blocked** claim has its goal and missing step stated: mathematics within reach of the Lean library, or mathematics or a definition not yet available. A **non-formal** claim is a statement of scope or interpretation, never labelled verified. A relation that **fails as printed** is decided in its computed form and against its printed form, and is classed as an **inherited import** (a premise of standard physics or general relativity put into the text) or a **slip** (a sign, constant, exponent or label); each appendix summary gives the corrected algebra.

| Document | Claims | Verified | Blocked | Non-formal | Fails as printed |
|---|---|---|---|---|---|
| Main manuscript (V6) | 87 | 50 | 22 | 15 | E-01 (slip), E-04 (slip in an inherited passage), E-05 (import), E-16 (import), E-17 (import) |
| *Curved Space from the Work Integral* (V3) | 69 | 47 | 6 | 16 | E-12 (slip) |
| Appendix A | 27 | 10 | 16 | 1 | none |
| Appendix B | 31 | 20 | 6 | 5 | E-15 (slip of a label) |
| Appendix C, part 1 | 32 | 12 | 16 | 4 | E-06 to E-11 (slips in an inherited passage) |
| Appendix C, part 2 | 27 | 10 | 11 | 6 | none |
| Appendix D (both versions) | 25 | 22 | 0 | 3 | none |
| Appendix E | 16 | 10 | 3 | 3 | E-13 (slip in an inherited construction), E-14 (import) |
| Appendix F | 82 | 38 | 26 | 18 | none |

The package's certified modules hold 323 theorems for the main manuscript, Curved Space, Appendix D and Appendix C, part 1, and 194 for Appendices A, B, C part 2, E and F. The proofs of the two statements known to be false stand beside them: PROOF-1 (U-1, 36 theorems) and PROOF-2 with PROOF-3 (U-2, 64 and 38 theorems, the headline theorem among them). The two derivations of Sections 6 and 8, the pair count and the path of light, have 21 and 22 claims entered in the verification contract; their Lean modules are not yet built. Of the main manuscript's 22 blocked claims, 11 have a step within reach stated; the others wait on mathematics the Lean library does not have yet, such as the divergence theorem on general regions and the shell theorem, or on a definition the package does not give.

You can use AI agents to check the Lean derivations: https://github.com/ChrisBergstromBeamish/general-relativity-lean-proofs. We will write the full appendices once our AI usage resets.

## 13. What is not yet understood

Each item names what is not yet understood, in the model's own terms.

1. **The update at every step, from the conservation laws.** On the update, n = 1 (Section 5); the conservation laws with the other premises alone do not force it, and the update is not yet derived from them. How the radius of a compact body is read without the paths of light, which the deciding surface line needs, is not yet understood.
2. **The rulers between two bodies:** they set the q₁q₂ parting at a named place, λ for separate centres, the division of potential energy and the path of light between bodies (Sections 6 and 8).
3. **The time T near moving bodies** beyond leading order, and inside part of a larger closed system (Section 7).
4. **The motion of two bodies beyond first order,** on which binary-pulsar comparisons wait (Section 6).
5. **Light:** the momentum of turned light, light in the count B, and rays closer than (3√3/2)L (Section 8).
6. **The inside of a body:** which ruler holds there (Sections 10 and 11).
7. **The finite proper time to L** from the base (Section 9).
8. **Many bodies as one wave:** resolved entangled sources, new measuring apparatus, and the collapse in each internal space separately (Appendix F).
9. **The appendices' geometries and f:** Appendix A's induced metric, Appendix B's response and Appendix F's FG1 geometry are not yet related to f and dℓ = dr/f.
10. **Horizons that belong to frames:** their energy and entropy (Section 9).

## 14. What the results rest on

| Premise or input | Where it is used | Label |
|---|---|---|
| The conservation of energy and momentum: the complete count inside a closed surface is constant, every energy once | everywhere | OBSERVED |
| Premise 1: the gravitational force between two Gaussian surfaces is time invariant | the far force, the count | HINT (the source's premise); its flux form is UNTRACED and not used |
| Special relativity at one place, E_local = γm₀c² | the readings, the ruler | IMPORT, on the list for review |
| Planck's relation with one h; light at c on each frame's clock and ruler; Newton's law far away, which fixes G | the redshift, light, the anchor | OBSERVED, anchors |
| Premise 3: the clock step d ln f = g dℓ/c², and e = γf constant along a free fall | the clocks | HINT |
| The ruler dℓ = dr/f, sideways rulers unchanged | the rulers | DERIVED, with special relativity at one place |
| The update at every step: premise 6 with statement 1, each frame's readings, the count its law of gravity holds included, updated by f · dr as the frame changes | n = 1, one body's F = 1 − L/r, and the failure of the static constant (Section 5) | the sources' premise, formalized at its label (statement 1 is DERIVED in the sources from premises 1 and 3 with Planck's relation); not derived from the conservation laws in Lean |
| The addition of the pieces' terms, and the grid of the frame of the calculation | the inverse square at every strength from premise 1 | inputs, UNTRACED |
| The flat calculation grid and the added deficits for several bodies | Section 6 | UNTRACED: M5 in the package; the gravity paper derives the sum (its Section 4, statement 7), through premise 1 counted through closed surfaces, the flux form that stays UNTRACED until OP-G1 |
| Premise 6: the same-T update; the bodies hold all the momentum | Section 7 | HINT |
| Premises 7 and 8: each frame's reading is real for it; the one law at and inside L | Section 9 | HINT; premise 8's law is derived from premise 3 with the speed ce at L |
| The half-turn that joins the two sides of L, and the time of a frame held inside L carried past its causal boundary (P-RP-JOIN, P-RP-TIME2); the shell factor SH | Sections 6 and 9 | premises stated in the gravity paper and not derived there; SH UNTRACED; on the law list |
| The wave dynamics and the overlap | Section 10 | IMPORT (Schrödinger) and the model's construction |
| The appendices' own postulates (Appendix A's volume hypotheses, Appendix B's response functional, Appendix F's roots) | Section 10 | UNTRACED, on the law list |
| Einstein's equations, Schwarzschild's and Weyl's solutions, the post-Newtonian reduction | the comparison only | IMPORT, comparison only **[U-1]** **[U-2]** |

The unreviewed laws and imports the results rest on: special relativity at one place; Newton's far normalization; for the relay's paired answers and A's extended clock, P-RP-JOIN and P-RP-TIME2; for the shell's division, the shell factor SH; for the solar figures, the evaluated astronomical unit and the Earth–Moon share; the post-Newtonian reduction for the Cassini and VLBI comparisons, and the thermal correction in the Pound–Rebka reduction. No result in this manuscript is stated through a flux, and none gives energy to a field.

## 15. The appendices and the Lean repository

Each appendix has a summary of two to three pages. The full mathematics and physics are in Lean, one folder per appendix.

- [Appendix A](Appendix-A.md): Probability density |ψ|², continuity and conservation. Lean: https://github.com/ChrisBergstromBeamish/general-relativity-lean-proofs/tree/main/appendices/Appendix-A
- [Appendix B](Appendix-B.md): Gravity from Wave-Weighted Overlap in Curved Space. Lean: https://github.com/ChrisBergstromBeamish/general-relativity-lean-proofs/tree/main/appendices/Appendix-B
- [Appendix C](Appendix-C.md): GR Calculations by Integrating Spacetime Curvature, with its second part. Lean: https://github.com/ChrisBergstromBeamish/general-relativity-lean-proofs/tree/main/appendices/Appendix-C
- [Appendix D](Appendix-D.md): Conservation, Instantaneous Updating, and Curvature, both versions. Lean: https://github.com/ChrisBergstromBeamish/general-relativity-lean-proofs/tree/main/appendices/Appendix-D
- [Appendix E](Appendix-E.md): Determining the Shared Metric from Joint Wave Response. Lean: https://github.com/ChrisBergstromBeamish/general-relativity-lean-proofs/tree/main/appendices/Appendix-E
- [Appendix F](Appendix-F.md): Frame-Correct Superposition and Entangled-State Coverage. Lean: https://github.com/ChrisBergstromBeamish/general-relativity-lean-proofs/tree/main/appendices/Appendix-F

The Lean repository: https://github.com/ChrisBergstromBeamish/general-relativity-lean-proofs

You can use AI agents to check the Lean derivations. We will write the full appendices once our AI usage resets.
