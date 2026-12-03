# PROOF-2, piece 2 — WorkedFall: a reading frozen at one frame's value breaks the count

*Lean module `Proofs.HiddenStaticConstant.WorkedFall` · file `Proofs\HiddenStaticConstant\WorkedFall.lean` · certified 29 November 2026: no `sorry`, `admit`, axiom declaration or `native_decide`; every theorem rests on `propext`, `Classical.choice` and `Quot.sound` only · imports Mathlib and `Proofs.HiddenStaticConstant.Basic`.*

PROOF-2 is a Lean proof, in pieces, of the error of the hidden static constant in Einstein's derivation and in Schwarzschild's solution, from the author's paper *Reconciling the Schwarzschild Solution with Conservation of Mass-Energy* and his article *Curved Space from f · dr*, draft v5.1. This piece is the article's worked fall. In the article's words (section 9): "Hold the mass fixed instead, a constant where the mass as it is at each step belongs, and the same integral gives \(1+0.852374=1.852374\). The stone's entry in A's count would then be \(1.852374\times0.30151=0.5585\) of its rest energy at 1100, against 0.70711 when it was let go: the count does not close."

## 1. What it proves

A body falls from the place where the clock of a frame held at rest runs at \(f_1\) to the place where it runs at \(f_2\lt f_1\). Let \(I=\ln(f_1/f_2)\), the integral \(\int g\cdot d\ell/c^2\) along the fall, by the clock step. Let go at rest, the body's count is \(e=f_1\). That is its complete count per unit of its rest energy: its rest energy, its energy of motion and its gravitational potential energy, the last as the clock rate where it is (premise 3).

- **T3.1 `frozen_reading_breaks_count`.** Freeze the reading at its value at release (\(dm=m_0\,g\cdot d\ell/c^2\)). Then \(\gamma_2=1+I\), and the body's entry \(\gamma_2f_2\) is less than \(f_1\) by exactly \(f_2\,(e^{I}-1-I)\gt0\), for every fall with \(f_2\ne f_1\).
- **T3.2 `compounded_reading_keeps_count`.** With the reading as each step has it (\(dm/m=g\cdot d\ell/c^2\)), \(\gamma_2=e^{I}\) and \(e^{I}f_2=f_1\) exactly.
- **T3.3 `not_frozenReadingKeepsCount`.** The statement known to be false, `FrozenReadingKeepsCount` ("some fall between two different clock rates keeps the count with the reading frozen"), is proved false.
- **T3.4 `fall_integral`.** The integral of f · dr of the fall is \(\int_{r_2}^{r_1}\frac{L/2}{r(r-L)}\,dr=\ln\big(\sqrt{1-L/r_1}/\sqrt{1-L/r_2}\big)\). The integrand is \(g_{\mathrm{hold}}\,d\ell/c^2\) with \(g_{\mathrm{hold}}=GM/(f r^2)\) and \(d\ell=dr/f\).
- **`log_eleven_eighths_bounds`.** \(0.3184537\lt\ln(11/8)\lt0.3184538\), from the series of \(\ln(1-x)\) at \(x=3/11\). It is used by T3.5.
- **T3.5 `worked_fall_instance`.** The file's numbers, with \(L=1000\), from 2000 to 1100: \(0.85237\lt I\lt0.85238\); \(0.70710\lt f(2000)\lt0.70712\); \(0.5585\lt(1+I)\,f(1100)\lt0.5586\); and \(e^{I}f(1100)=f(2000)\) exactly.

## 2. The premises, at their labels

- **Premise 3**, the count \(e=\gamma f\) constant along a free fall (PREMISES of the paper; HINT, the author's sentence), with its clock step.
- **Statement 3**, \(e=f(r_1)\) for a release at rest (DERIVED in the paper).
- **The three steps**, the work turned into the energy of the body as it is at that step (the paper's table: "The three steps, in Chris's words | HINT").
- **For T3.4 and T3.5**, the clock \(\sqrt{1-L/r}\) (piece 4).
- The frozen reading is the statement under test.

## 3. What it does not show

- It does not formalize a line of Einstein's Section 5 as the source of the frozen reading. The article presents this fall as a test of the error ("They are tests of the error and no part of the derivation"). The line that holds the constant in Einstein's derivation, the count of the source fixed far away, is the object of E1-b (piece 3, and T3.7, T3.8 and T3.15, proved in the piece CountFromConservation on the update at every step).
- It does not formalize the finite steps 2.187647, 2.343624 and 2.345192. T3.4 uses the continuous integral, which the article calls the limit.
- It does not use D8.

## 4. Reproduce

```
cd ~/lean\gemini
lake build Proofs.HiddenStaticConstant.WorkedFall
```
The log is `reports/proofs/logs/PROOF-2_WorkedFall_build.log`.
