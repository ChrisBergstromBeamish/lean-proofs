# PROOF-2, piece 6 — AgreementIsNotConfirmation: why the agreement outside one body at rest is not a confirmation

*Lean module `Proofs.HiddenStaticConstant.AgreementIsNotConfirmation` · file `Proofs\HiddenStaticConstant\AgreementIsNotConfirmation.lean` · certified 29 November 2026: no `sorry`, `admit`, axiom declaration or `native_decide`; every theorem rests on `propext`, `Classical.choice` and `Quot.sound` only · imports Mathlib, `Proofs.HiddenStaticConstant.Basic`, `Proofs.HiddenStaticConstant.FunctionPutBack` (for the derivative and the far value of \(\sqrt{1-L/r}\)) and `Proofs.HiddenStaticConstant.Schwarzschild` (for the comparison side's clock `schwF`).*

PROOF-2 is a Lean proof, in pieces, of the error of the hidden static constant in Einstein's derivation and in Schwarzschild's solution, from the author's paper *Reconciling the Schwarzschild Solution with Conservation of Mass-Energy* and his article *Curved Space from f · dr*, draft v5.1. The article (section 12): "The reason is that there the solution of Einstein's equations already carries the function: a frame held at rest has the gravitational acceleration \(G\mathcal M_{\mathrm{enc}}/(r^2f)\), Newton's law with the mass it reads itself … The agreement does not confirm the field equations."

One body at rest, outside \(L\). Its count \(M\) is the complete count: every energy inside the closed surface, its own gravitational binding and every other potential energy included, each once. In Schwarzschild's solution the same symbol is its one constant.

## 1. What it proves

The comparison side, from the paper's Section 7: `schwN` is \(N=\sqrt F\), `schwB` is \(B=1/N\), and `schwGHold` is equation (39), \(g_{\mathrm{hold}}=c^2N'/(NB)\).
- **T5.1 `schwarzschild_holding_acceleration_carries_function`.** In the solution, with its one constant, \(g_{\mathrm{hold}}=G(M/N)/r^2\) at every \(r\gt L\): the law with the count that frame reads.
- **T5.2 `schwarzschild_violates_static_constant`.** \(GM/r^2\lt g_{\mathrm{hold}}\) at every \(r\gt L\). In the solution where the numbers agree, no frame's law holds the static constant.
- **T5.3 `exterior_agreement_is_the_function`.** The solution satisfies piece 4's premises with the function: the clock step with the ruler, the law with the count the frame reads, and the far normalization. No field equation is among them. It equals \(\sqrt{1-L/r}\) with \(B=1/f\), and it does not satisfy the constant's law.
- **T5.4 `curvature_parts_and_invariant`.** From \(F=1-L/r\) alone: \(C_r=-L/r^3\), \(C_\theta=L/2r^3\), \(K_{r\theta}=-L/2r^3\), \(K_{\theta\varphi}=L/r^3\), and the invariant \(4(C_r^2+2C_\theta^2+2K_{r\theta}^2+K_{\theta\varphi}^2)=12L^2/r^6\).

Helpers: `schwN_eq` (\(N\) is \(\sqrt{1-L/r}\)), `schwN_pos`, `schwN_mul_schwB` (\(NB=1\)).

**So what is the same, and why.** For one count at rest outside \(L\), these are the same: the clock, the ruler, the four parts and the invariant. They are the same because the solution's own holding acceleration is the law with the count each frame reads, which is piece 4's premise, and those premises have one solution. The static constant is no part of that reason: T5.2 shows it false in the same solution at every place outside \(L\).

## 2. The premises, at their labels

- **The comparison side** (Section 7's parts 7, 9, 10 and equation (39)): IMPORT, comparison only. It is computed here, and it is never a premise of a result.
- **Piece 4's premises**, stated as what the solution satisfies: the clock step with the ruler (PREMISES of the paper and DERIVED, with special relativity at one place: IMPORT), the law with the count the frame reads (the file's CS-P14), and the far normalization (DEFINITION).
- **The four parts of the curvature in terms of \(F\)** are definitions: the reductions of the file's section 10, step 6 (\(r'=f\), \(r''=F'/2\)).

## 3. What it does not show

- It does not derive the four parts from the Riemann tensor; the reductions are taken as definitions.
- It does not treat the paths of light or of bodies off the radius.
- It reads no measurement. The premise of general relativity it touches is, in the file's words, "that the clocks and rulers around a body are fixed by its field equations". Around one body at rest the two premise sets give the same numbers, so the observations that bear on the difference are those of piece 7 and of the inside of \(L\) (piece 5).
- It does not use D8.

## 4. Reproduce

```
cd ~/lean\gemini
lake build Proofs.HiddenStaticConstant.AgreementIsNotConfirmation
```
The log is `reports/proofs/logs/PROOF-2_AgreementIsNotConfirmation_build.log`.
