# PROOF-2, piece 3 — StaticConstant: what the static constant gives in a frame's law of gravity

*Lean module `Proofs.HiddenStaticConstant.StaticConstant` · file `Proofs\HiddenStaticConstant\StaticConstant.lean` · certified 29 November 2026: no `sorry`, `admit`, axiom declaration or `native_decide`; every theorem rests on `propext`, `Classical.choice` and `Quot.sound` only · imports Mathlib and `Proofs.HiddenStaticConstant.Basic`.*

PROOF-2 is a Lean proof, in pieces, of the error of the hidden static constant in Einstein's derivation and in Schwarzschild's solution, from the author's paper *Reconciling the Schwarzschild Solution with Conservation of Mass-Energy* and his article *Curved Space from f · dr*, draft v5.1. This piece was not in the coordinator's list of pieces. It holds the theorems of E1-b that do not use D8. They compute what one number, the far count, gives when it is put into every frame's law of gravity. In the article's words (section 10, step 4): "Put one mass into every frame's law instead, the far one: \(g_{\mathrm{hold}}=G\mathcal M_{\mathrm{enc}}/r^2\). The same clock step and ruler then give \(c^2\,df/dr=G\mathcal M_{\mathrm{enc}}/r^2\), so \(f=1-L/2r\)."

One body. Its count \(M\) is the complete count: every energy inside the closed surface, its own gravitational binding and every other potential energy included, each once.

## 1. What it proves

- **T3.6 `static_constant_clock`.** The clock \(1-L/2r\) satisfies the steps with the constant: the clock step with the ruler, \(g_{\mathrm{hold}}=GM/r^2\), and \(f\to1\) far away. It is their only solution on every \((r_0,\infty)\), \(r_0\ge0\).
- **T3.9 `static_constant_count_in_A`.** The far number, converted to A's units with the frame's own unit, is \(M(1-L/2r)\). That is below \(M\) and strictly increasing in \(r\): different at every distance.
- **T3.10 `static_constant_missing_share`.** \(M=f\cdot(M/f)\) and \(M/f-M=(1-f)\,(M/f)\). The far number is the share \(f\) of the count as the frame reads it, and the share \(1-f\) of that reading is left out.
- **T3.11 `static_constant_clock_differs`.** \(\sqrt{1-L/r}\lt1-L/2r\) at every \(r\gt L\).
- **T3.12 `static_constant_instance`.** At \(r=2L\): the clock \(3/4\) against \(\sqrt{1/2}=0.70711\), and the far number in A's units is \(\tfrac34M\).

## 2. The premises, at their labels

- **Premise 3's clock step with statement 4's ruler** (`ClockStep`; PREMISES of the paper and DERIVED, with special relativity at one place: IMPORT).
- **The law of gravity with its inverse square** (`LawOfGravity`). Here it holds the constant, which is the statement under test. Its inverse square at every strength is the file's CS-A21, entering as part of the hypothesis; PROOF-3's piece InverseSquare proves it from premise 1 with no flux (`inverse_square_from_premise1`).
- **The far normalization** (DEFINITION).
- **Statement 1's conversion** (`toA`; DERIVED).

## 3. What it does not show

- These are computations. That the far number in A's units falls short of the count is a failure of the count only if the count in a frame's law must equal the count as that frame reads it (D8). Piece 1 shows that the conservation laws, with premise 3 and statements 1, 2 (by conversion) and 4, do not decide that. The update at every step (the file's section 11) does: see `PROOF-2_CountFromConservation.md`, where T3.7, T3.8, T3.15 and the headline theorem are proved from it.
- It does not say that Einstein's exterior solution has the clock \(1-L/2r\). It does not: there the solution's frames hold \(G(M/N)/r^2\) (piece 6, T5.1).

## 4. Reproduce

```
cd ~/lean\gemini
lake build Proofs.HiddenStaticConstant.StaticConstant
```
The log is `reports/proofs/logs/PROOF-2_StaticConstant_build.log`.
