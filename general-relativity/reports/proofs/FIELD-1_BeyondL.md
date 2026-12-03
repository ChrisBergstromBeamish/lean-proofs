# FIELD-1, piece 5 — BeyondL: at L and beyond

*Lean module `Proofs.FieldEquations.BeyondL` · file `Proofs\FieldEquations\BeyondL.lean` · certified 29 November 2026: no `sorry`, `admit`, axiom declaration or `native_decide`; every theorem (9) rests on `propext`, `Classical.choice` and `Quot.sound` only · imports Mathlib, `Proofs.FieldEquations.OneBody` and PROOF-2's `Proofs.HiddenStaticConstant.Schwarzschild`.*

The draft's section 13, lines 17− and 18− (red, comparison side) and 25+ to 28+ (green):
- 17−: "One metric for all observers, with the same solution and the same mass, continued across \(L\) by a change of coordinates (Section 7, parts 15 to 17)." 18−: "Inside \(L\), the same law of free motion, continued: \((dr/d\tau)^2=c^2(e^2-1+L/r)\)."
- 25+: \(s_{PQ}=\pm\,i\,\sqrt{\frac{L/r_Q-1}{1-L/r_P}}\); 26+: "What two frames read is real for each from its own frame of reference; an inferred measurement across \(L\) has two solutions, and they are complex (premise 7)."
- 27+: \(\Big(\frac{dr}{d\tau}\Big)^2=c^2\Big(e^2-\Big|1-\frac Lr\Big|\Big)\); 28+: "Objects can (and do) move beyond their event horizon (also defined as their causal boundary)." (premise 8)

## The author's setup, in his words

- Premise 7: "When two frames of reference observe different values, both are real from the frame of reference that they're observed from. Any inferred measurement that is (a) made about an event that is beyond the causal boundary of the frame of reference from where the inferred measurement is made and (b) is made via multiple measurements where at least one measurement is from an intermediate frame of reference always will have two solutions and involve complex numbers."
- Premise 8: "Objects can (and do) move beyond their event horizon (also defined as their causal boundary)." The author adds (CS-A10): "Also, this premise is a direct consequence of conservation laws. We've already proved this."

## 1. Imported from PROOF-2, not proved again

- T4.9 `premise7_two_complex_solutions`: line 25+, the two complex values of \(s_{PQ}\) across \(L\). It is restated with the clock that piece 1 derives as **BL-8 `premise7_factor`**.
- T4.10 `one_law_keeps_count`: the one law keeps the count on both sides of \(L\).
- T4.11 `ruler_scale_fixed_by_premise8`: inside \(L\) the ruler is at the real size of the clock rate; at \(L\) premise 8's speed \(c\,e\) fixes \(\lambda=1\).
- T4.12 `one_law_turn`: the turn at \(L/(1+e^2)\), where the continued law still has \((dr/d\tau)^2/c^2=2e^2\).
- On the comparison side: T4.1 `continued_no_frame_at_rest`, T4.4 `continued_law_count_unit_ruler`, T4.5 `continued_count_not_constant_any_ruler`, T4.8 `schwarzschild_continuation_keeps_no_count`.

## 2. What it proves

- **BL-1 `one_law_of_count`.** Line 27+, derived (CS-A10); this is the converse of T4.10. A free body keeps its count at the real size of the clock rate, \(\gamma\sqrt{|1-L/r|}=e\). Special relativity at one place, with the ruler \(d\ell=dr/\sqrt{|1-L/r|}\), gives \(\gamma^2=1+(dr/d\tau)^2/(c^2|1-L/r|)\). Then \((dr/d\tau)^2=c^2(e^2-|1-L/r|)\), on both sides of \(L\).
- **BL-2 `one_law_speed_at_L`.** At \(L\) the speed on the body's own clock is \(c\,e\).
- **BL-3 `one_law_allows_inside`.** Every radius between the turn \(L/(1+e^2)\) and \(L\) is reached: there \(e^2-|1-L/r|>0\).
- **BL-4 `proper_time_finite_across_L`.** The passage across \(L\) takes a finite time on the body's own clock. On the interval \([2L/(2+e^2),\ L(2+e^2)/2]\), which holds \(L\) inside it, the integrand \(1/(c\sqrt{e^2-|1-L/r|})\) is continuous, so its integral is finite. Helper: `crossing_interval`.
- **BL-5 `far_time_diverges`.** On the clock of the observer at rest far away, the passage has no finite time: the integrand \(e/(c(1-L/r)\sqrt{e^2-|1-L/r|})\) is not integrable on any interval that reaches \(L\) from outside. "A cannot and does not observe the passage" (CS-A10).
- **BL-6 `one_law_accel`.** On the body's own clock, wherever the one law holds and \(dr/d\tau\ne0\), the acceleration is \(-G\mathcal M_{\mathrm{enc}}/r^2\) outside \(L\) (Newton's law, exactly). Inside \(L\) it is \(+G\mathcal M_{\mathrm{enc}}/r^2\), outward.
- **BL-7 `continued_minus_one_law`.** The exact parting across \(L\): inside \(L\) the continued law's \((dr/d\tau)^2\) exceeds the one law's by exactly \(2c^2(L/r-1)>0\). Outside \(L\) the two are one law. Inside \(L\) this is PROOF-2's T6.1, the theorem of the same name in `Damage` (namespace `Proofs.KnownFalse.HiddenStaticConstant`); `BeyondL` does not import `Damage`, so the algebra is proved again here, in `Proofs.FieldEquations`, with the case outside \(L\) added.
- **BL-8 `premise7_factor`**: T4.9, as above.

## 3. Where it parts from general relativity

- **General relativity's premise.** In the draft's words (line 17−): "One metric for all observers, with the same solution and the same mass, continued across \(L\) by a change of coordinates". This is the step by which general relativity merges the frames' different values into one event horizon, crossed one way only. Nothing outside \(L\) requires it (the draft's section 14, part 1).
- **The exact algebra.** The continued law and the one law differ inside \(L\) by \(2c^2(L/r-1)\) (BL-7). Read by a frame at rest there, the continued law gives a count \(\sqrt{e^2+2(L/r-1)}\) that changes along the path (T4.4, T4.5). The continued form has no frame held at rest inside \(L\) (T4.1). That is a property of the continuation, and it binds nothing here. The one law keeps the count (T4.10, BL-1) and turns the body at \(L/(1+e^2)\) (T4.12), with an outward acceleration inside (BL-6).
- **What is the same on both sides.** The far observer's clock gives the passage no finite time (BL-5), and the body's own clock reaches \(L\) in a finite time at the speed \(c\,e\) (BL-2, BL-4). That agreement is no confirmation of the continuation: outside \(L\) the two laws are one law (BL-7), and at \(L\) both give \(c\,e\); the continuation acts only inside \(L\), where they part.
- **Where the burden lies.** On general relativity's step of continuation. The observation that decides, as the paper names it (Section 6, statement 3; Section 9, statement 3): "anything, light or matter, arriving outside from inside an event horizon (Section 18)". With the one law a body that crosses \(L\) turns at \(L/(1+e^2)\) under the outward acceleration inside and comes out (T4.12, BL-6; the paper, Section 9, statement 3), where the continued law still has it moving inward. The draft's sentence "No observation reaches inside an event horizon" (section 12) says that no measurement has been made there, not that none could decide.

## 4. The premises, at their labels

| Input | Where | Label |
|---|---|---|
| The count kept by a free body, at the real size of the clock rate | `hcount` in BL-1 | premise 3 (HINT; CS-P05), with the ruler of premise 7 fixed by premise 8 (T4.11) |
| Special relativity at one place, \(\gamma^2=1+(d\ell/c\,d\tau)^2\) | `hSR` in BL-1 | IMPORT (CS-P11), on the list for the author's review |
| The one law on both sides | BL-2 to BL-6 | premise 8 (CS-P10), derived in the draft (CS-A10) and here (BL-1) |
| The clock \(F=1-L/r\) | throughout | DERIVED in piece 1, used here across \(L\) only through premises 7 and 8 |
| The continued law and continued form | BL-7, T4.1, T4.4, T4.5 | IMPORT, comparison side |

**Law list.** Special relativity at one place (IMPORT). Premise 7 adopts two joining statements (CS-A09: one joins the far observer's time across \(L\), one gives the time of a frame held at rest inside \(L\)); no theorem here uses them. **Unreviewed laws and imports this piece rests on:** special relativity at one place.

**Hypotheses with open status carried:** none.

## 5. What it does not show, and the open gaps

- **Gap 1. Motion off the radius.** The paths of bodies and of light in other directions are not worked out (the draft's A6+, section 18). BL-1 to BL-7 are for motion along the radius.
- **Gap 2. The joining statements of premise 7.**
  1. Exact gap: the far observer's time across \(L\), and the time of a frame held at rest inside \(L\) for a passage beyond its causal boundary, are adopted inputs (CS-A09).
  2. Why it matters: the timing of events across \(L\) as different frames assign it.
  3. Current status: not used by any theorem here.
  4. To close it: derive them from premise 7's inferred measurement with its two complex solutions.

## 6. Reproduce

```
cd ~/lean\gemini
lake build Proofs.FieldEquations.BeyondL
```
Result: "Build completed successfully". The module prints 9 `#print axioms` lines, each `[propext, Classical.choice, Quot.sound]`.
