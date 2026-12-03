# FIELD-1, piece 4 — Moving: when the count moves

*Lean module `Proofs.FieldEquations.Moving` · file `Proofs\FieldEquations\Moving.lean` · certified 29 November 2026: no `sorry`, `admit`, axiom declaration or `native_decide`; every theorem (11) rests on `propext`, `Classical.choice` and `Quot.sound` only · imports Mathlib and `Proofs.FieldEquations.SeveralBodies`.*

The draft's section 13, lines 15− and 16− (red, comparison side) and 22+ to 24+ (green):
- 15−: \(\Box\,\bar q_{\mu\nu}=-\frac{16\pi G}{c^4}\,T_{\mu\nu}\); 16−: "A change of the metric moves at the speed \(c\), and general relativity reads such a wave as carrying energy and momentum away (Section 5, part 13)."
- 22+: \(F(\mathbf x,T)=1-\sum_a\frac{L_a(T)}{|\mathbf x-\mathbf x_a(T)|}\); 23+: \(\frac{d\mathbf P}{dT}=\sum_i\mathbf F_i(T)=0\)
- 24+: Premise 6: "The rulers are updated instantaneously (not transferred via information carried by light and at the speed of light)."

## The author's setup, in his words

Premise 6, in full (the draft's CS-P08): "The rulers are updated instantaneously (not transferred via information carried by light and at the speed of light). A clock and a ruler made of light do NOT carry the result to every clock and ruler. Requiring this would violate conservation of mass-energy." "At once" means at the same \(T\), the time of A's clock (CS-A24).

## 1. What it proves

**The sum at every moment.**
- `Premise6Law`: premise 6 as it enters the law of gravity of the frame at \(\mathbf x\) at the moment \(T\). The gradient that law holds is built from each body's place \(\mathbf x_a(T)\) and count \(\mathcal M_a(T)\) at that same \(T\). It also holds each count as the frame reads it, \(\mathcal M_a(T)/f\) (CS-P14 for each body, \(n=1\), as piece 3's SB-4 does), with the inverse square and premise 3's clock step on the ruler along the force.
- **MV-1 `sum_every_moment`.** With premise 6: \(F(\mathbf x,T)=1-\sum_aL_a(T)/|\mathbf x-\mathbf x_a(T)|\), \(L_a(T)=2G\mathcal M_a(T)/c^2\), at every moment \(T\) and every place off the bodies. This is piece 3's SB-4 at each \(T\).
- **MV-2 `harmonic_every_moment`.** Between the bodies, at every moment \(T\), \(\nabla^2F=0\) (piece 2's CF-7).

**The exact parting from a wave with the speed c.**
- **MV-3 `instant_sum_not_wave`.** Take one body of count \(L\) in uniform motion at \(v\ne0\), and a place \((X_0,0,0)\) ahead of it. There \(\nabla^2F=0\) and \(\partial^2F/\partial T^2=-2Lv^2/(X_0-vT)^3\). So \((\nabla^2-c^{-2}\partial^2/\partial T^2)F=2Lv^2/(c^2(X_0-vT)^3)\ne0\). The difference between the two equations for the clock is the one term \(-(1/c^2)\,\partial^2F/\partial T^2\). General relativity's first-order equations carry it; the sum at every moment does not. Helpers: `movingPlace`, `timeD2`, `gridDist_axis`.

**CS-A23: the forces add up to zero at every moment, exactly.**
- **MV-4 `forces_sum_zero`.** The count \(B\) of the arrangement at \(T\) is one function of where the bodies are at that \(T\). Nothing outside the closed surface acts, so a common shift leaves it unchanged. Then the forces \(\mathbf F_i=-c^2\,\partial B/\partial\mathbf x_i\) add up to zero in every direction, for any number of bodies, at every strength, whatever terms \(B\) has beyond Newton's.
- **MV-5 `momentum_conserved`.** With \(d\mathbf p_i/dT=\mathbf F_i(T)\) and \(\sum_i\mathbf F_i(T)=0\), the total momentum does not change.
- **MV-6 `newton_forces_cancel`.** At the leading order, Newton's forces add up to zero term by term.

**Section 14, part 3: the body that comes apart with no light.**
- **MV-7 `split_forces`.** One body of count \(m_1\) is at the origin. The other, of count \(m_2\), at the distance \(d\), comes apart into halves at \((d,\pm s)\). At the same moment the forces on the halves add up to \(-Kq\) along the line, and their parts across it cancel. The other body is acted on by \(+Kq\). Here \(K=Gm_1m_2/d^2\) and \(q=(1+s^2/d^2)^{-3/2}\) (`qSplit`, `qSplit_eq_rpow`), and the sum is zero.
- **MV-8 `waiting_force_breaks_momentum`.** A force that waited for light leaves the other body feeling \(+K\) while the halves feel \(-Kq\). The momentum of the bodies then changes at the rate \(K(1-q)\), which is positive for every \(s\ne0\), with nothing to hold the difference.

**CS-A24.**
- **MV-9 `zero_momentum_frame_unique`.** The closed system's momentum \(\gamma\mathcal M_{\mathrm{enc}}\mathbf v\) is zero only for \(\mathbf v=0\). One far frame, and only one, has zero momentum.

## 2. Where it parts from general relativity

- **General relativity's premise (A4, A9, A10, A19).** Its equations go on holding while the arrangement changes. To first order they give a wave equation, and a change of the metric moves at the speed \(c\) (comparison side, CS-P17).
- **The exact algebra.** The sum at every moment has \(\nabla^2F=0\) at every \(T\) and contains no \(-(1/c^2)\partial^2/\partial T^2\) term. For a moving body the wave operator on it is not zero, by exactly \(c^{-2}\cdot2Lv^2/(X_0-vT)^3\) (MV-3).
- **Momentum.** With the same \(T\), the forces add up to zero exactly (MV-4, MV-7). A force that waits for light leaves \(K(1-q)\ne0\) (MV-8). The bodies hold all the momentum, and the clocks and rulers hold none (premise 6). The burden is on general relativity's premise that a change is carried at the speed \(c\) and carries momentum away.
- **The observation that could decide.** The draft (CS-A08): "The change is at once, and what an instrument registers comes with the light, so a delay that is observed is the light's. What is not yet written in the paper is the mathematics of what a given instrument registers." The paper names the observations that could decide (Section 6, statement 3): "whether an instrument takes up energy, or recoils, when a count far from it moves, with no light from the event; and when an instrument registers the change, compared with the light from the same event." What a given instrument registers is gap 1.

## 3. The premises, at their labels

| Input | Where | Label |
|---|---|---|
| Premise 6 | `Premise6Law` | HINT: the author's sentence, quoted above (PREMISES of the paper); the draft's root physical premise (CS-P08), with its two arguments from the conservation laws (CS-A08), of which MV-8 formalizes the momentum argument |
| The static steps at each \(T\) | MV-1 through piece 3 | as piece 3 |
| The count of the arrangement as one function of the places at one \(T\), unchanged by a common shift | `hshift` in MV-4 | CS-A23, point 2: "Nothing crosses the closed surface, nothing outside it acts, and the grid of the frame of the calculation is the same at every place" |
| \(d\mathbf p_i/dT=\mathbf F_i\) | `hp` in MV-5 | CS-A23, point 5 |
| General relativity's first-order wave equation | MV-3's comparison | IMPORT, comparison side |
| Premise 2 with special relativity where two far observers pass | MV-9 | the draft's CS-P04, CS-P11 (IMPORT) |

**Law list.** Premise 6 is a root input. The draft gives two arguments for it from the conservation laws (CS-A08); MV-8 formalizes the momentum argument. The shift-invariance of the count (CS-A23, point 2) is the closed system's own property as the draft states it. **Unreviewed laws and imports this piece rests on:** premise 6 (input); special relativity at one place (IMPORT, MV-9 only).

**Hypotheses with open status carried:** none.

## 4. What it does not show, and the open gaps

- **Gap 1. What an instrument registers.**
  1. Exact gap: the mathematics of what a given instrument registers of a change that is at once (CS-A08).
  2. Why it matters: it names the observation that decides between premise 6 and general relativity's speed \(c\).
  3. Current status: the sum at every moment and the exact algebra of MV-3 and MV-8.
  4. To close it: the instrument's response, in the model's own variables, to the sum at every moment, with the light that carries what it registers.
- **Gap 2. The count of bodies in motion beyond Newton's terms** (CS-A23: "What is not yet written in the paper: for bodies in motion, the terms of \(B\) beyond Newton's"). MV-4 needs none of them: it holds whatever terms \(B\) has.
- **Gap 3. \(T\) near two moving bodies** (CS-A24: "What is not yet understood. How \(T\) is constructed at places near two bodies that move"). MV-1 takes \(T\) as the time of A's clock, as the draft does.

## 5. Reproduce

```
cd ~/lean\gemini
lake build Proofs.FieldEquations.Moving
```
Result: "Build completed successfully". The module prints 11 `#print axioms` lines, each `[propext, Classical.choice, Quot.sound]`.
