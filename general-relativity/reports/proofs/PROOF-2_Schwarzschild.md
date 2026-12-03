# PROOF-2, piece 5 — Schwarzschild: the continuation keeps no count inside L, and the correction

*Lean module `Proofs.HiddenStaticConstant.Schwarzschild` · file `Proofs\HiddenStaticConstant\Schwarzschild.lean` · certified 29 November 2026: no `sorry`, `admit`, axiom declaration or `native_decide`; every theorem rests on `propext`, `Classical.choice` and `Quot.sound` only · imports Mathlib, `Proofs.HiddenStaticConstant.Basic` and `Proofs.HiddenStaticConstant.FunctionPutBack`. The last import is needed only by T4.13, which uses T3.13's uniqueness.*

PROOF-2 is a Lean proof, in pieces, of the error of the hidden static constant in Einstein's derivation and in Schwarzschild's solution, from the author's paper *Reconciling the Schwarzschild Solution with Conservation of Mass-Energy* and his article *Curved Space from f · dr*, draft v5.1. This piece is Schwarzschild's side. The paper, line 410: "Inside \(L\) every frame then gets the far mass, and no frame is left at rest there to read the body at \(\mathcal M_{\mathrm{enc}}/f\) … and the conserved \(e\) becomes a momentum that no observer at rest reads, so the inside keeps no count of mass-energy (Section 9, statements 2 and 3)."

One body. Its count \(M\) is the complete count: every energy inside the closed surface, its own gravitational binding and every other potential energy included, each once. A free body's count \(e=\gamma f\) is its complete count per unit of its rest energy.

## 1. What it proves

**S1. The continued form keeps no count inside \(L\).** Comparison side: `schwF` is \(F=1-L/r\), with one constant for every frame, carried to every \(r\gt0\) (Section 7, part 9 and parts 15 to 17). `schwMetric` is \(ds^2=-Fc^2dt^2+dr^2/F\) on the \((t,r)\) plane.
- **T4.1 `continued_no_frame_at_rest`.** For \(0\lt r\lt L\):
  - no real \(\alpha\) has \(\alpha^2F=1\), so no frame can be held at rest;
  - no real \(f\) has \(f^2=F\), so no frame has a real clock rate with which to read \(M/f\);
  - no multiple of \(\xi=\partial_t\) has \(g(u,u)=-c^2\).
- **T4.2 `continued_conserved_e_is_momentum`.** \(g(\xi,\xi)=c^2(L/r-1)\gt0\). With the unit spacelike \(s=\xi/(ck)\), \(k=\sqrt{L/r-1}\), every \(p\) has \(p\cdot\xi=ck\,(p\cdot s)\). The conserved quantity is a component of momentum.
- **T4.3 `continued_law_count`.** A frame at rest inside \(L\) reads with any real ruler \(d\ell=\lambda\,dr/k\) and special relativity at one place, \(\gamma^2=1+(d\ell/d\tau)^2/c^2\). Along the continued law \((dr/d\tau)^2=c^2(e^2-1+L/r)\), the count it reads satisfies \(q^2=(\gamma k)^2=\lambda^2e^2+(1+\lambda^2)(L/r-1)\).
- **T4.4 `continued_law_count_unit_ruler`.** With \(\lambda=1\): \(q=\sqrt{e^2+2(L/r-1)}\gt e\) at every \(r\lt L\).
- **T4.5 `continued_count_not_constant_any_ruler`.** For every scale \(\lambda(r)\), even one that changes from place to place, \(q^2\) is not constant on \((0,L)\): it is at least \(L/r-1\), which has no bound.
- **T4.6 `one_scale_loophole`.** One frame's scale \(f_*\) for every frame: a free body's entry changes by \(f_*(\gamma_2-\gamma_1)E_0\) between two frames, with nothing to pay for it.
- **T4.7 `continued_instance`.** \(L=1000\), \(e=1/2\), \(r=800\): \(q=\sqrt3/2\) against \(1/2\). The continued law gives \((dr/d\tau)^2/c^2=2e^2\) where the one law gives 0.
- **T4.8 `schwarzschild_continuation_keeps_no_count`.** The statement known to be false, `ContinuedFormKeepsCount`, is proved false for every \(e\). It reads "inside \(L\) a frame can be held at rest, or, read by frames at rest with some real ruler, the count along the continued law is constant." Both horns are false.

**S2. The correction** (premises 7 and 8 in place of the continuation).
- **T4.9 `premise7_two_complex_solutions`.** For \(r_Q\lt L\lt r_P\): \(s_{PQ}^2=(1-L/r_Q)/(1-L/r_P)\lt0\). Its square roots in \(\mathbb C\) are exactly \(\pm i\sqrt{(L/r_Q-1)/(1-L/r_P)}\).
- **T4.10 `one_law_keeps_count`.** On both sides of \(L\), with the ruler at the real size of the clock rate, the one law \((dr/d\tau)^2=c^2(e^2-|1-L/r|)\) gives \(\gamma\sqrt{|1-L/r|}=e\): the count is kept.
- **T4.11 `ruler_scale_fixed_by_premise8`.** Inside \(L\), with scale \(\lambda\), the count is kept exactly when \((dr/d\tau)^2=c^2(e^2-k^2)/\lambda^2\). At \(L\) that law gives premise 8's speed \(c\,e\) exactly when \(\lambda=1\).
- **T4.12 `one_law_turn`.** The one law turns the body at \(L/(1+e^2)\), inside \(L\). There the continued law still has \((dr/d\tau)^2/c^2=2e^2\).
- **T4.13 `schwarzschild_lines_from_count`.** The lines that are kept come from the count: \(N=f\), \(B=1/f\), \(NB=1\), \(N^2=1-L/r\) with \(M\) the complete count.

Helpers: `schwF_neg`, `inside_pos`.

## 2. The premises, at their labels

- **The comparison side.** Section 7's assumption 2, part 9 and parts 15 to 17 (`schwF`, `schwMetric`, the continued law), each a premise of general relativity. They are IMPORT, comparison only, and none is a premise of a result.
- **Premise 3** (PREMISES of the paper; HINT): what "the count is kept" means.
- **Premise 7** (HINT; the file's CS-P09). Frames at rest inside \(L\) read with their own clock and ruler; a frame held at rest is a way to calculate (the file's CS-N03). In T4.3 to T4.5 and T4.8 the ruler is any.
- **Premise 8** (HINT; the file's CS-P10, derived): the one law and the speed \(c\,e\) at \(L\).
- **Special relativity at one place** (IMPORT, on the list for the author's review): `hSR`.
- **T4.13** uses piece 4's premises.

## 3. What it does not show

- It does not formalize the moving observers that the continued form leaves inside \(L\). T4.2 states the momentum; T4.1 states that no observer at rest exists.
- It does not use the two joining statements that the paper's premise 7 adopts for the far time past \(L\).
- T4.10 uses the ruler at the real size of the clock rate, which T4.11 derives from premise 3 and premise 8. The paper's further route to that ruler, through a count through every sphere (a flux formulation, UNTRACED), is not used.
- It does not use D8.

## 4. Reproduce

```
cd ~/lean\gemini
lake build Proofs.HiddenStaticConstant.Schwarzschild
```
The log is `reports/proofs/logs/PROOF-2_Schwarzschild_build.log`. Its one warning: T4.3 keeps the contract's hypothesis that the ruler's scale is positive, and the identity holds for every scale.
