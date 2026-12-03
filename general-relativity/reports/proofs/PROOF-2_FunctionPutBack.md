# PROOF-2, piece 4 — FunctionPutBack: with the count as each frame reads it, F = f² = 1 − L/r

*Lean module `Proofs.HiddenStaticConstant.FunctionPutBack` · file `Proofs\HiddenStaticConstant\FunctionPutBack.lean` · certified 29 November 2026: no `sorry`, `admit`, axiom declaration or `native_decide`; every theorem rests on `propext`, `Classical.choice` and `Quot.sound` only · imports Mathlib and `Proofs.HiddenStaticConstant.Basic`.*

PROOF-2 is a Lean proof, in pieces, of the error of the hidden static constant in Einstein's derivation and in Schwarzschild's solution, from the author's paper *Reconciling the Schwarzschild Solution with Conservation of Mass-Energy* and his article *Curved Space from f · dr*, draft v5.1. This piece puts the function back. In the article's words: "the correction is one substitution: the mass as each frame reads it, \(\mathcal M_{\mathrm{enc}}/f\), with each frame's own clock and ruler, updated by f · dr at every step."

One body at rest, outside \(L\). Its count \(M\) is the complete count: every energy inside the closed surface, its own gravitational binding and every other potential energy included, each once.

## 1. What it proves

- **`hasDerivAt_fdrClock`, `tendsto_fdrClock`.** The derivative of \(\sqrt{1-L/r}\) is \(L/(2r^2\sqrt{1-L/r})\), and it tends to 1 far away.
- **T3.13 `function_clock`.** With the count as each frame reads it in its law, \(g_{\mathrm{hold}}=G(M/f)/r^2\), the steps (the clock step with the ruler, and \(f\to1\) far away) are satisfied by \(\sqrt{1-L/r}\). Every positive solution on \((L,\infty)\) has \(F=f^2=1-L/r\). The route: \((f^2)'=2ff'=2f\cdot G(M/f)/(c^2r^2)=L/r^2\), the derivative of \(1-L/r\), with the same far value.
- **T3.14, its second conjunct: `function_counted_force_is_newton`.** With that law, \(f\,g_{\mathrm{hold}}=GM/r^2\) at every \(r\gt L\). The force on a held probe, counted in A's units, is Newton's law with the complete count. The article: "Newton's law, exactly, at every strength."

## 2. The premises, at their labels

- **Premise 3's clock step with statement 4's ruler** (`ClockStep`; PREMISES of the paper and DERIVED, with special relativity at one place: IMPORT, on the list for the author's review).
- **The law with the count the frame reads** (`LawOfGravity` with `countRead`). This is the file's CS-P14, its "Root physical premise of this derivation", and the paper's "premise 1 read in the held frame's own units". Rule 7 label: HINT, traced to premises 1 and 5 (the author's sentences), as the statement contract labels it (I4). Its inverse square at every strength is the file's CS-A21, entering as part of the hypothesis; PROOF-3's piece InverseSquare derives it from premise 1 with no flux (`inverse_square_from_premise1`).
- **The far normalization** (DEFINITION).

## 3. What it does not show

- The first conjunct of T3.14 is D8 (`CountCloses`). The full T3.14 is proved in the piece CountFromConservation, where D8 follows from the update at every step (`PROOF-2_CountFromConservation.md`).
- It treats one count at rest outside \(L\). Several bodies are piece 7; the inside of \(L\) is piece 5.
- It does not derive CS-P14. It shows what that law gives.

## 4. Reproduce

```
cd ~/lean\gemini
lake build Proofs.HiddenStaticConstant.FunctionPutBack
```
The log is `reports/proofs/logs/PROOF-2_FunctionPutBack_build.log`.
