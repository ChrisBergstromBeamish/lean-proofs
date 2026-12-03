# PROOF-3 — CountPower: what fixes the power n in g_hold = G M/(fⁿ r²)

*Lean module `Proofs.HiddenStaticConstant.CountPower` · file `Proofs\HiddenStaticConstant\CountPower.lean` · certified 29 November 2026: no `sorry`, `admit`, axiom declaration or `native_decide`; every theorem rests on `propext`, `Classical.choice` and `Quot.sound` only · imports Mathlib, `Proofs.HiddenStaticConstant.Basic` and `Proofs.HiddenStaticConstant.CountFromConservation` (for the update premise).*

This is a piece of the Lean proof of the error of the hidden static constant, from the author's paper *Reconciling the Schwarzschild Solution with Conservation of Mass-Energy* and his article *Curved Space from f · dr*, draft v5.1. A frame's law of gravity can hold the count as \(M/f^{\,n}\). The static constant is \(n=0\); the count as each frame reads it is \(n=1\); the paper's Section 17 also sets \(n=2\) beside them. This piece takes every route the sources offer to \(n\), with no flux. The count \(M\) is the complete count throughout.

## 1. What it proves

**Every power satisfies the premises that fix the law only far away** (the file's CS-A21: "with \(\mathcal M/f^{\,n}\) in it, the same steps give \(f^{\,n+1}=1-(n+1)L/2r\)").
- **`powClock_admissible`.** For every \(n\), the clock \((1-(n+1)L/2r)^{1/(n+1)}\), with the law holding \(M/f^{\,n}\), satisfies all of these outside \((n+1)L/2\): the clock step with the ruler, a law of gravity, the far normalization and Newton's law far away.
- **`power_law_clock`.** Every positive solution of those steps has \(f^{\,n+1}=1-(n+1)L/(2r)\).
- Helper: `powClock_hasDerivAt`.

Since the steps are met for every \(n\), these premises leave \(n\) free, as piece 1's L2.10 shows for \(n=0\).

**The routes that fix n.**
- **`update_power_forces_one`**, the update at every step (the file's section 11; statement 1; piece CountFromConservation). For the law holding \(M/f^{\,n}\), the update forces \(n=1\) wherever a frame needs a force.
- **`own_readings_iff`**, the file's CS-A14 (c), from premise 7. Ask for a law that a frame can write with its own readings alone: one function of the count as the frame reads it, the same for every count and every frame. Such a law is the law holding \(M/f^{\,n}\) exactly when \(n=1\).
- **`countCloses_power_iff`**, statements 2 (weighing) and 6 through D8. For the law holding \(M/f^{\,n}\), the count closes exactly when \(n=1\), wherever some clock differs from A's. These statements are therefore the statement \(n=1\), not a route to it.

**The clocks of different powers differ.**
- **`surfaceClock_strictAnti`.** For \(n\lt m\), the surface clock of \(m\) is strictly slower. Hence the surface redshift strictly increases with \(n\).
- **`redshift_fixes_power`.** At a known \(x=L/R\), two powers with the same surface redshift are the same power.
- **`surface_clock_difference`.** At every \(0\lt x\lt1\), \((1-x/2)-\sqrt{1-x}=\dfrac{x^2/4}{(1-x/2)+\sqrt{1-x}}\gt0\).
- **`neutron_star_surface`.** At the paper's neutron star, 1.4 suns and 12 km, \(x=L/R=0.3445\):

| \(n\) | surface clock | redshift |
|---|---|---|
| 0 | \(0.82775\) | 20.80 to 20.81 percent |
| 1 | 0.80962 to 0.80964 | 23.50 to 23.52 percent |
| 2 | 0.7847 to 0.7848 | 27.42 to 27.44 percent |

  The clocks of \(n=0\) and \(n=1\) differ by 0.0181 to 0.0182.

Helpers: `surface_clock_zero`, `surface_clock_one`, `surface_clock_two`, `log_ratio_strictAnti`.

## 2. What n came out as, and from which premises

**\(n=1\)**, from either of two premises:
- the update at every step: the file's section 11 and CS-P14; statement 1's f · dr update applied to the count in the law;
- the file's CS-A14 (c): a law written with the frame's own readings alone, resting on premise 7.

\(n\) is **not** fixed by the conservation laws together with premise 3, statements 1, 2 (by conversion) and 4, premise 1's inverse square, Newton's law far away and the far normalization. Every \(n\) satisfies all of them. The paper's statements 2 (weighing) and 6 are each equivalent to \(n=1\).

## 3. The observation that would fix n independently

The author (msg_811): "we still need to name what would allow us to fully determine the goemetry, even if it is outside of the scope of this doc."
- **The raw observation.** A line from the surface of one compact round body at rest: the observed wavelength of an identified transition over its laboratory wavelength, which gives \(1+z\).
- **The forward equation.** \(1+z=(1-(n+1)x/2)^{-1/(n+1)}\), with \(x=2GM/(c^2R)\).
- **The inverse.** `redshift_fixes_power`: at a known \(x\), the measured \(z\) fixes \(n\) uniquely.
- **What it also needs.** \(x\) measured without general relativity: the far count \(M\) from a wide, slow orbit (Newton's law far away), and the areal radius \(R\), the circumference over \(2\pi\).
- **What is not yet understood**, and lies outside the documents' scope: how that radius is read for a compact body without the paths of light, which the paper has not derived. Published "masses" and radii of such bodies carry general relativity in their reduction, so they cannot serve as anchors.
- **The sensitivity.** Far from a body all powers agree to first order. At \(x\approx0.34\) they differ by several percent in \(z\).

## 4. The premises, at their labels

- **Premise 3's clock step with statement 4's ruler** (PREMISES of the paper and DERIVED; special relativity at one place, IMPORT, on the list for the author's review).
- **The law with a count \(m\)**, its inverse square from piece InverseSquare (premise 1, no flux).
- **Newton's law far away** (OBSERVED) and **the far normalization** (DEFINITION).
- **The update at every step**, at the labels given in `PROOF-2_CountFromConservation.md`.
- **The own-readings requirement** of CS-A14 (c): the file's argument from premise 7 (HINT). It is not derived from the conservation laws.
- The neutron star's \(x=0.3445\) is the paper's worked example. It comes from a "mass" and a radius taken as given, not from an observation.

## 5. What it does not show

- It does not derive the update or the own-readings requirement from the conservation laws.
- It does not read any observed line. The four reported lines in the paper use published "masses" and radii that carry general relativity.

## 6. Reproduce

```
cd ~/lean\gemini
lake build Proofs.HiddenStaticConstant.CountPower
```
The log is `reports/proofs/logs/PROOF-2_CountPower_build.log`.
