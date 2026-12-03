# PROOF-3 — CountFromConservation: the update at every step, D8, and the headline theorem

*Lean module `Proofs.HiddenStaticConstant.CountFromConservation` · file `Proofs\HiddenStaticConstant\CountFromConservation.lean` · certified 29 November 2026: no `sorry`, `admit`, axiom declaration or `native_decide`; every theorem rests on `propext`, `Classical.choice` and `Quot.sound` only · imports Mathlib and the pieces `Basic`, `WorkedFall`, `StaticConstant`, `FunctionPutBack` and `Schwarzschild`, whose results the headline theorem joins.*

This is a piece of the Lean proof of the error of the hidden static constant in Einstein's derivation and in Schwarzschild's solution, from the author's paper *Reconciling the Schwarzschild Solution with Conservation of Mass-Energy* and his article *Curved Space from f · dr*, draft v5.1.

**Why this piece.** Piece 1 (Basic, L2.10) proved that the static constant satisfies a list of premises: premise 3's clock step with statement 4's ruler, a law of gravity, Newton's law far away and the far normalization. Those premises fix the law only in the limit far away. The author (msg_835, a HINT): "We should show that it fails as soon as the frame of reference of the object whose motion we're calculating changes and we don't update it. I think we should use the iron man rule here. Figure out the strongest version of the claim and prove it." The sources state the update that L2.10's premises leave out. The file, section 11: "What belongs in its place is a function of the frame: the count as each frame reads it, \(\mathcal M_{\mathrm{enc}}/f\), with each frame's own clock and ruler, updated by f · dr at every step". The paper's Section 4, statement 1: "An energy that the held frame reads as \(E\) counts as \(fE\) in A's units."

## 1. The premise formalized: the update at every step

As the object moves, the frame at its place changes. Two things are updated by the f · dr step:
- the frame's clock and ruler: `ClockStep`, \(f'=g_{\mathrm{hold}}/c^2\);
- the count \(m\) that the frame's law of gravity holds, as every reading of that frame is: \(d\ln m=-d\ln f=-g_{\mathrm{hold}}\,d\ell/c^2\).

The second is `UpdatedEveryStep`: \(m'=-m\,(g_{\mathrm{hold}}/c^2)/f\).

Labels:
- The update of a frame's readings by the f · dr step is statement 1 (DERIVED in the paper, from premises 1 and 3 with Planck's relation).
- Its application to the count that the law of gravity holds is the file's section 11 and its CS-P14 ("Root physical premise of this derivation: the function of the frame"). It is the step the paper's premise table calls "premise 1 read in the held frame's own units".
- The author's msg_835 says where to look (HINT).
- Rule 7 label of the update applied to the law's count: HINT, traced to premises 1 and 5 (the author's sentences), the label the statement contract gives CS-P14 (I4), to which the update is equivalent here (`countCloses_iff_updated`). It is an input, not derived from the conservation laws (section 4).

The count \(M\) is the complete count throughout: every energy inside the closed surface, every source of potential energy included, each once.

## 2. What it proves

**The strongest form of the failure (Iron Man).**
- **`not_updated_count_fails`.** Take a count held at the reading of the frame where the clock runs at \(f_1\), that is \(M/f_1\), and do not update it. Read it in the frame where the clock runs at \(f_2\): there it counts \(f_2(M/f_1)\) in A's units.
  - It falls short of the count by exactly \(M(1-e^{-I})\), with \(I=\ln(f_1/f_2)\) the integral of f · dr between the two frames.
  - The shortfall is zero only if \(f_1=f_2\), so it is nonzero for every change of frame with a nonzero f · dr, and not only in a limit.
  - For a step inward, \(f_2\le f_1\), it lies between \(MI-MI^2/2\) and \(MI\): its first nonvanishing order is \(MI\).
  - With the update the reading is \(M/f_2\), and it counts \(M\) exactly.
  - The far constant is the case where the first frame is A's (\(f_1=1\)): the shortfall is \(M(1-f)\).
  This generalizes T3.1 (the falling body's frozen reading) to the count in the law of gravity.
- **`static_constant_fails_update`.** The constant satisfies the update only where no frame needs a force: wherever \(g_{\mathrm{hold}}\ne0\) it fails it, at that step.

**D8 from the update.**
- **`function_is_updated`.** The count as each frame reads it, \(M/f\), satisfies the update at every step.
- **`update_yields_countCloses`.** The update, with the law's count far away equal to the far count (Newton's law far away) and the clock at A's rate far away, yields D8 (`CountCloses`) at every place. The route: \((m f)'=0\), so \(mf\) keeps its far value \(M\).
- **`countCloses_iff_updated`.** Under the clock step, D8 and the update are one statement.

**The theorems that waited for D8, now proved.**
- **T3.7 `static_count_closes_only_without_gravity`.**
- **T3.8 `not_staticConstantKeepsCount`.**
- **`static_constant_breaks_update`.** One number in every frame's law, with the clock step and the update, is contradictory.
- **T3.14 `function_keeps_count`** (both conjuncts).
- **T3.15 `einstein_static_constant_breaks_count`.**
- **H `hidden_static_constant_does_not_keep_count`.** U-2 is false in both derivations: \(\neg\)`FrozenReadingKeepsCount` \(\wedge\ \neg\)`StaticConstantKeepsCount` \(\wedge\ \forall e,\ \neg\)`ContinuedFormKeepsCount`.

Helper: `exp_neg_le_quadratic`, \(e^{-x}\le1-x+x^2/2\) for \(x\ge0\).

## 3. The premises, at their labels

- **The update at every step**, as in section 1 of this document.
- **Premise 3's clock step with statement 4's ruler** (PREMISES of the paper and DERIVED; statement 4 rests on special relativity at one place, IMPORT, on the list for the author's review).
- **Newton's law far away** (OBSERVED) and **the far normalization** (DEFINITION).
- **The conservation of mass-energy** (the paper's Section 2; OBSERVED): the one complete count \(M\).
- **H** also rests on the premises of WorkedFall (premise 3's count) and Schwarzschild (premises 3 and 7, special relativity at one place, the comparison side).

## 4. What it does not show

- **It does not derive the update premise from the conservation laws.** Piece 1's L2.10 still stands: without the update, those premises do not force D8. The update applied to the law's count is the documents' own input (the file's section 11 and CS-P14), now formalized at its label. `countCloses_iff_updated` shows that D8 and the update are the same statement here. H rests on the update premise in this sense: as a Lean statement H has no hypothesis beyond the setting, and its `StaticConstantKeepsCount` takes "keeps the count" to be D8; the update premise is what makes D8 the conservation of the count (`countCloses_iff_updated`). The headline in the update's own terms, with the update as a hypothesis, is `static_constant_breaks_update`.
- The update along the object's motion is formalized along the radius, for one round count at rest. Several bodies and bodies in motion are not treated here.
- It does not derive the full field equations; that is FIELD-1 (`Proofs/FieldEquations/`, documents `FIELD-1_<Piece>.md`).

## 5. Reproduce

```
cd ~/lean\gemini
lake build Proofs.HiddenStaticConstant.CountFromConservation
```
The log is `reports/proofs/logs/PROOF-2_CountFromConservation_build.log`.
