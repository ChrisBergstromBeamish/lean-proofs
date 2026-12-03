# PROOF-2 statement contract: the error of the hidden static constant, in Einstein's derivation and in Schwarzschild's solution

*PROOF-2, phase 1 · Claude writer · 29 November 2026 · Iron Man protocol · general relativity, Claude only · statements only: no proof is written in this phase.*

**Status, phase 2 (29 November 2026).** The proofs are written as seven pieces, `Proofs/HiddenStaticConstant/*.lean`, each with its document `reports/proofs/PROOF-2_<piece>.md`. Q1 was answered (msg_824: "We don't get to decide. The math, and conservation laws decide"). The piece `Basic` proves that the premises formalized here do not decide D8 (`countCloses_not_forced`). Phase 2 did not prove T3.7, T3.8, the first conjunct of T3.14, T3.15 and H: they take D8 as "the count closes", and Basic shows that the premises formalized there do not decide D8 (see `PROOF-2_Basic.md`). **Status after PROOF-3 (29 November 2026).** On the author's msg_835 ("We should show that it fails as soon as the frame of reference of the object whose motion we're calculating changes and we don't update it."), the piece `CountFromConservation` formalizes the update of each frame's readings by f · dr at every step (the file's section 11). D8 follows from it (`update_yields_countCloses`, `countCloses_iff_updated`), and T3.7, T3.8, T3.14, T3.15 and H are proved there. The update is an input: the conservation laws with the other premises alone do not force it, nor n = 1 (`countCloses_not_forced`, `powClock_admissible`). Q2 was answered by msg_823 ("let's do this next") and the piece `InverseSquare` (`inverse_square_from_premise1`, no flux). The modules are ten pieces: PROOF-2's seven (64 theorems) and PROOF-3's `CountFromConservation`, `CountPower` and `InverseSquare` (38 theorems), every theorem resting on `propext`, `Classical.choice` and `Quot.sound` only. The 44 statements below are phase 1's plan (Section 0.3); the modules' statements are the ones proved. The scratch folder `Proofs/Scratch2` named below has been deleted.

**Phase 1's one action** (answered: Q1 by msg_824, then msg_835; Q2 by msg_823; see the status above) was: "Read Section 0 and answer question Q1 (yes, or the reading you want). Q2 has a default and needs no answer."

**Elaboration check.** Every Lean statement below elaborates against the pinned Mathlib (`lean-toolchain` v4.37.0-rc1), with `sorry` in place of each proof: 44 theorem statements and the definitions they use, no error, in `Proofs\Scratch2\HiddenStaticConstant_signatures.lean`, checked with `lake env lean` (log: `Proofs\Scratch2\signatures_check.log`). The Mathlib names the proof routes below point to exist at that commit (`Proofs\Scratch2\names_check.lean`). Nothing else in the project was touched.

**How quotes are located.** "The file" is *Curved Space from f · dr*, draft v5.1 (`~/Desktop\Claude Code Handoff docs\PHYSICS_Relativity_Curved_Space_from_f_dr_REWRITE_DRAFT_v5.1.html`); its quotes are from the HTML, with the section and, in brackets, the line of the plain-text extraction for searching, [txt L…]. "The paper" is *Reconciling the Schwarzschild Solution with Conservation of Mass-Energy*, version 1.2.0; its quotes give the line of `Reconciling-the-Schwarzschild-Solution-with-Conservation-of-Mass-Energy.md` in the published repository (the Desktop copy `gravity_paper.md` is byte-identical). Where a quoted source says "pull", a bracket names the quantity it is at that place.

---

## 0. In one page

### 0.1 The author's words, and his setup

msg_820 (29 November 2026): "Einstein made a mistke and it's wrong everywhere. We keep deriving the mistake and forgetting it." … "I think we should have a lean proof for this, and then make sure it's referenced repeatedly in the doc so we can't drift into accepting Einstiens full calculations. The same error also true for Schwarzschild's solution. I think the lean needs to show the error in both." msg_819: "The counter example is probably the proof that we need. I'd like to put this into a formal proof and prove it in Lean." (Ruling IDs were not supplied; these are the message locators.)

The setup, in the words of the file he named (section 11 [txt L1198]):

> The error in Einstein's derivation is a hidden static constant: one mass for the source, a number fixed far away and the same for every frame, and one metric that every observer reads, with one static clock \(t\) that never updates its rate (Section 5, assumptions A1, A15, A17 and A18; Section 7, part 9; the compact-notation page). What belongs in its place is a function of the frame: the count as each frame reads it, \(\mathcal M_{\mathrm{enc}}/f\), with each frame's own clock and ruler, updated by f · dr at every step (Section 4, statements 1, 2 and 4). A constant in that place takes one frame's reading for every frame, and the count no longer closes: in the worked fall of section 9, a mass held fixed leaves the stone's count at 0.5585 where conservation keeps 0.70711; in a frame's law of gravity, the far mass gives the clock rate \(1-L/2r\) where the mass that the frame reads gives \(\sqrt{1-L/r}\). The fix is to put the function back.

And for Schwarzschild's solution, the paper, line 410 (the bullet after line 407, "Both derivations make this error, each in its own way."):

> The Schwarzschild solution. Schwarzschild's derivation (Section 7) applies the error to one body. It assumes, before anything is solved, that nothing changes with time (assumption 2), fixes one mass by Newton's law far away (part 9), and carries the same form, with the same mass, inside \(L\) by a change of coordinates (parts 15 to 17). Inside \(L\) every frame then gets the far mass, and no frame is left at rest there to read the body at \(\mathcal M_{\mathrm{enc}}/f\), as frames held at rest do outside (Section 4, statement 2), or to take up the f dot dr of going from one frame to another; every frame gets the one event horizon at \(L\); and the conserved \(e\) becomes a momentum that no observer at rest reads, so the inside keeps no count of mass-energy (Section 9, statements 2 and 3).

### 0.2 What the Lean proof will show, in plain words

1. **The constant breaks the count wherever there is gravity** (T3.7, T3.8). With one number \(M\) in every frame's law of gravity, the count closes only where no frame needs a force: every clock at A's rate and no gravitational acceleration at all. Wherever a frame needs a force, outside \(L\) as well as inside, the constant and the conservation of the count contradict each other. With the constant the clock is \(1-L/2r\) (T3.6), and the count it puts into the frame's law, in A's units, is \(M(1-L/2r)\): less than the count, and different at every distance (T3.9), with the share \(1-f\) of the frame's own reading missing (T3.10).
2. **The worked fall** (T3.1 to T3.5). A reading frozen at one frame's value breaks the count in every fall between two different clock rates, by exactly \(f_2\,(e^{I}-1-I)\); at \(L=1000\), from 2000 to 1100, the stone's entry is 0.5585 where conservation keeps 0.70711.
3. **The function put back** (T3.13, T3.14). With the count as each frame reads it, \(\mathcal M_{\mathrm{enc}}/f\), the same steps give \(F=f^2=1-L/r\), and the count closes at every place. The steps with the constant alone, and the steps with the function and the count, are each satisfiable; only the constant together with the count is contradictory (T3.15).
4. **Schwarzschild's continuation keeps no count inside \(L\)** (T4.1 to T4.8). In the continued form no frame can be held at rest inside \(L\) (\(\alpha^2F=1\) has no real \(\alpha\)); the conserved quantity \(-p\cdot\xi=m_0c^2e\) is \(ck\) times a component of momentum along a unit spacelike direction; and read by a frame at rest inside \(L\) with any real ruler, the count along the continued law changes with \(r\): \(\sqrt{e^2+2(L/r-1)}\) for the ruler at the real size of the clock rate (for \(e=1/2\) at \(r=800\), \(L=1000\): \(\sqrt3/2\) against \(1/2\)). No ruler of any kind makes it constant (T4.5).
5. **The correction** (T4.9 to T4.13). The inferred factor across \(L\) has exactly two values, \(\pm i\sqrt{(L/r_Q-1)/(1-L/r_P)}\); the one law \((dr/d\tau)^2=c^2(e^2-|1-L/r|)\) keeps the count on both sides of \(L\); premise 8's speed \(c\,e\) at \(L\) fixes the ruler inside; the body turns at \(L/(1+e^2)\).
6. **Why the agreement outside one body at rest is no confirmation** (T5.1 to T5.4). Schwarzschild's own acceleration that holds a frame at rest, \(c^2N'/(NB)\), is \(G(M/N)/r^2\): Newton's law with the count the frame reads. The static constant fails in that same solution at every \(r\gt L\). So the exterior agreement is the function's result, reached by a solution that already carries it, and not the constant's.
7. **Where the constant does its damage, exactly** (T6.1 to T6.6). Across \(L\) the squared speeds differ by \(2c^2(L/r-1)\); for two bodies \(F_{\text{Einstein}}-F_{\text{f dot dr}}=q_1q_2\) and the f · dr redshift is always the higher; when a body comes apart with no light, the forces at one moment add up to zero, and a force that waited for light changes the momentum at the rate \(K(1-q)\).

The headline theorem, H, joins 1, 2 and 4: U-2 is false in both derivations.

### 0.3 Count

Group 3 (Einstein): 15 theorems. Group 4 (Schwarzschild): 13. Group 5 (the agreement): 4. Group 6 (the damage): 6. Plus the headline theorem H joining groups 3 and 4, and 5 lemmas of group 2: 44 theorem statements in all.

### 0.4 Questions before the proofs

- **Q1 (needed).** In E1-b, "the count closes" is stated as: *the count in each frame's law of gravity, converted to A's units with that frame's own unit \(f\) (statement 1), is the one count \(\mathcal M_{\mathrm{enc}}\)* (definition D8, `CountCloses`). The contradictions of E1-b (T3.7, T3.8, T3.15) rest on that reading; E1-a rests on premise 3's count of the falling body instead. The file says it in words: "the share \(1-f\) of the body's mass-energy, in that frame's units, is missing from its law of gravity" and "the force on the probe is then that of a mass \(\mathcal M_{\mathrm{enc}}\,(1-L/2r)\): less than the count" ([txt L1060]). Is this the conservation of the count you mean, yes or no? If no, which reading?
- **Q2 (default: no).** Should PROOF-2 also prove in Lean the inverse square at every strength from premise 1, with no flux (the file's CS-A21, the round shell read backwards)? No contradiction theorem needs it: T3.7, T3.8, T3.1 to T3.3 and group 4 use no law of distance. Only the explicit clocks \(1-L/2r\) and \(\sqrt{1-L/r}\) use it, and there it enters as a labelled hypothesis (`LawOfGravity`, CS-P14 with CS-A21).

### 0.5 The proposed module

`Proofs\HiddenStaticConstant.lean`, module `Proofs.HiddenStaticConstant`, namespace `Proofs.KnownFalse.HiddenStaticConstant`, beside PROOF-1 and with its conventions: imports Mathlib only and no module of the Gemini package; no `sorry`, `admit`, axiom declaration or `native_decide`; the last section prints the axioms of every theorem. Each statement known to be false is a `Prop` that is never assumed; its negation is proved. Nothing of general relativity is a premise of any theorem: its objects are definitions on the comparison side (Section 4 and 5 below), and they enter only the statements shown to conflict or computed.

---

## 1. The conservation premises used (item 1)

The conservation laws themselves are the paper's Section 2. Premises 1 to 8 are its Section 3. The paper's premise table is in Section 4 ("Premise table and law list", lines 1666–1705); premises 7 and 8 are not rows of it, so their status is given from Section 3 and the file's register (section 3 of the file). The last column is the label of rule 7.

| ID | The premise, as the paper states it | Kind | The paper's label | The file's register | Rule 7 | In Lean |
|---|---|---|---|---|---|---|
| C1 | "Conservation of mass-energy. Draw a closed surface around a system and let nothing cross it. The complete energy inside, counted once in one observer's units, does not change: \(\frac{dE_{\mathrm{enc}}}{dt}=0,\ \mathcal M_{\mathrm{enc}}=\frac{E_{\mathrm{enc}}}{c^2},\ \frac{d\mathcal M_{\mathrm{enc}}}{dt}=0\)." (line 445) | Conservation law, Section 2 | "The base of the paper; an allowed law anchored on observation" | CS-P01, "Root physical premise" | OBSERVED (anchored on observation) | `Setting.M`, one constant number; `CountCloses` (D8) |
| C2 | "Conservation of momentum. The total momentum of a closed system does not change: \(\frac{d\mathbf P}{dt}=0,\ \mathbf P=\sum_i\mathbf p_i\)." (line 483) | Conservation law, Section 2 | the same row | CS-P02, "Root physical premise" | OBSERVED | T6.5, T6.6 (the sum of the forces is the rate of change of \(\mathbf P\)) |
| C1a | "A reading made in another frame of reference is converted into A's units before it enters the count." (line 525) | Part of how the count is made, Section 2 | (within the base) | CS-P01 | OBSERVED, with C1 | `toA` (D3) |
| P1 | "1. The gravitational force between two Gaussian surfaces is time invariant." (line 689) | Premise 1 (H1) | "Premises 1 to 6 (Section 3) \| PREMISES of the paper, stated with their mathematics in Section 3" | CS-P03: "Its time invariance is derived from CS-P01 … That the count sets the gravitational force is the premise's own content" | HINT (the author's sentence of 22 November 2026, Section 3, "The premises as first written down"); the flux \(\Phi_g\) printed under it is UNTRACED and is **not used** (the No-flux note) | the count \(M\) is one number in time; read in a frame's own units it gives CS-P14 below |
| P2 | "2. As the matter falls, special relativity says it speeds up." (line 705), \(E=\gamma m_0c^2\) | Premise 2 (H2) | PREMISES of the paper | CS-P04, "Imported result: special relativity at one place" | HINT; its mathematics IMPORT (special relativity) | \(\gamma\) of the falling body; \(\gamma^2=1+(d\ell/d\tau)^2/c^2\) in T4.3–T4.5, T4.10, T4.11 |
| P3 | "3. The only way for the force to be invariant is for general relativity to curve space. Any potential energy (gravitational potential, electrostatic potential) must curve space so that when the potential energy is released, the curvature changes to nullify the increase in kinetic energy." (line 715), with \(\gamma(R)f(R)=\gamma_0f(R_0)\) and \(d\ln f=g\,d\ell/c^2\) | Premise 3 (H3) | PREMISES of the paper | CS-P05, "Root physical premise … Its mathematics is derived from CS-P03 and CS-P04" | HINT; mathematics as Section 3 states it | the count of a free body, \(e=\gamma f\) constant (T3.1–T3.3, T4.3–T4.5, T4.10); the clock step inside `ClockStep` (D5) |
| P4 | "4. For any frames that don't require an observer at rest in the frame to move to, then there is no redshift and we can keep the same clocks, rulers and mass." (line 747) | Premise 4 | PREMISES of the paper | CS-P06, derived | HINT | through statement 4 (the ruler) only |
| P5 | "5. If a force is required, the redshift/clocks/rulers/mass can be calculated using conservation laws." (line 761), with "the mass, a held frame reading the source at \(\mathcal M_{\mathrm{enc}}/f\)" | Premise 5 | PREMISES of the paper | CS-P07, derived | HINT | `countRead` (D4); the ruler \(d\ell=dr/f\) |
| P6 | "6. The rulers are updated instantaneously (not transferred via information carried by light and at the speed of light). A clock and a ruler made of light do NOT carry the result to every clock and ruler. Requiring this would violate conservation of mass-energy." (line 777), with "The bodies hold all the momentum, and clocks and rulers hold none" | Premise 6 | PREMISES of the paper | CS-P08, "Root physical premise, with the two arguments from the conservation laws that section 14, part 3, gives" | HINT | T6.5, T6.6: forces at one moment \(T\); the bodies hold all the momentum |
| P7 | "7. When two frames of reference observe different values, both are real from the frame of reference that they're observed from. Any inferred measurement that is (a) made about an event that is beyond the causal boundary … always will have two solutions and involve complex numbers." (line 799) | Premise 7 | Section 3: a premise of the paper; not a row of the Section 4 table | CS-P09, "Root physical premise. The two complex solutions are derived from the clock \(F=1-L/r\)" | HINT; the two solutions DERIVED (T4.9) | T4.9; the frames held at rest inside \(L\) that read with their own clock and ruler (T4.3–T4.5, T4.10, T4.11) |
| P8 | "8. Objects can (and do) move beyond their event horizon (also defined as their causal boundary)." (line 815), with \((dr/d\tau)^2=c^2(e^2-|1-L/r|)\) and the speed \(c\,e\) at \(L\) | Premise 8 | Section 3: a premise of the paper | CS-P10, "Derived from the conservation laws through CS-P05, with CS-P07, CS-P09 and CS-P11" | HINT; DERIVED as the paper states | T4.10–T4.12 |

**The other inputs, which are not conservation laws.**

| ID | Input | The paper's label | Rule 7 | In Lean |
|---|---|---|---|---|
| I1 | Special relativity at one place, between two frames that pass each other there | "IMPORT; on the list for Chris's review. A derivation of it from the conservation laws is drafted for an appendix and is not in this preview" | IMPORT, unreviewed | the relation \(\gamma^2=1+(d\ell/d\tau)^2/c^2\) as a hypothesis (T4.3–T4.5, T4.10, T4.11); statement 4's ruler |
| I2 | Planck's relation with one constant in every frame | "OBSERVED; an anchor" | OBSERVED | that the frame's clock rate and its unit of energy are the one factor \(f\) (statement 1); no separate symbol |
| I3 | Newton's law far from the mass, which fixes \(G\) | "Newton's law far away; the pull on a body goes with its mass \| OBSERVED" [pull = the gravitational force on a body] | OBSERVED | `Setting.G`; the far behaviour of `LawOfGravity` |
| I4 | Each frame's law of gravity uses the count as that frame reads it, with the same \(G\) (CS-P14) | the table's row "The pull is counted in A's units, \(f\,g_{\mathrm{hold}}\) \| A step of this section: premise 1 read in the held frame's own units" [pull = the gravitational force on a held probe]; that row's words "through its own sphere" are a flux formulation, UNTRACED, and not used | HINT, traced: P1 read in the frame's own units, with P5's "mass … can be calculated using conservation laws" (the author's sentences); the file states it as its root premise | `LawOfGravity` (D6) with `countRead` |
| I5 | The inverse square at every strength | the paper reaches it through the flux (statement 6), UNTRACED | DERIVED in the file, CS-A21, from P1 with no flux | inside `LawOfGravity` (D6); used only by the explicit clocks (Q2) |
| I6 | The clock rate is 1 far away | "The clock rate is set to 1 far away, where clocks agree with A's." (line 1128) | DEFINITION: a construction of the preparation, not a law | `FarNormalized` (D7) |
| X | The comparison side: Einstein's assumptions A1, A15, A17, A18 (Section 5), Schwarzschild's assumption 2, part 9, parts 15 to 17 and equation (39) (Section 7), Weyl's product of clock rates, a force that waits for light | the paper: Einstein's and Schwarzschild's own derivations, "the comparison side"; the file: CS-P17, "Comparison-only assumptions" | IMPORT, comparison only | definitions of section 4 and 5 below; never a premise of a result |

---

## 2. The function of the frame (item 2)

### 2.1 The definitions, in the paper's own terms

- **The count** (C1): \(\mathcal M_{\mathrm{enc}}=E_{\mathrm{enc}}/c^2\), in A's units, one number that does not change. **The count as a length**: \(L=2G\mathcal M_{\mathrm{enc}}/c^2\).
- **Each frame's clock** \(f\): "An energy that the held frame reads as \(E\) counts as \(fE\) in A's units. So the held frame's unit of energy is \(f\) times A's, its clock runs at \(f\) of A's, and light that climbs from it to A is redshifted by \(1+z=1/f\)." (statement 1, line 1030)
- **The count as each frame reads it**: "The held frame's unit of energy is \(f\) times A's. So the count that A reads as \(\mathcal M_{\mathrm{enc}}\) reads, in the held frame's unit, \(\mathcal M_{\mathrm{held}}=\mathcal M_{\mathrm{enc}}/f\)." (statement 2, line 1040)
- **Each frame's ruler**: "A step \(dr\) along the force on A's ruler therefore reads, on the held frame's own ruler, \(d\ell=dr/f\)." (statement 4, lines 1086–1090)
- **Joined by f · dr**: the clock step \(d\ln f=g_{\mathrm{hold}}\,d\ell/c^2\) (premise 3), so with the ruler, \(g_{\mathrm{hold}}=c^2\,d\ln f/d\ell=c^2\,df/dr\) (the file, section 10, step 4 [txt L1044]). The method in the author's words (Section 4, lines 1009–1011): "Figure out the integral of f dot dr." "Figure out how much energy is gained. Get the mass equivalent and divide it by the mass." "The curvature between the two points will be the same as the ratio in (2) above." (HINT; the paper's table: "The three steps, in Chris's words | HINT").
- **The function in a frame's law of gravity** (CS-P14, I4): \(g_{\mathrm{hold}}=G\,\mathcal M_{\mathrm{held}}/r^2=G\,\mathcal M_{\mathrm{enc}}/(f\,r^2)\) (the file, section 10, step 4 [txt L1039]).
- **The hidden static constant**: in every frame's law the one number fixed far away, \(g_{\mathrm{hold}}=G\mathcal M_{\mathrm{enc}}/r^2\) (the file, section 10, step 4 [txt L1060]).

### 2.2 The definitions in Lean (D1 to D11)

```lean
/-- D1. A's constants: G (fixed by Newton's law far away), c, and the count M (𝓜_enc). -/
structure Setting where
  G : ℝ
  c : ℝ
  M : ℝ
  hG : 0 < G
  hc : 0 < c
  hM : 0 < M

/-- D2. The count written as a length, L = 2 G 𝓜_enc / c². -/
noncomputable def Setting.L (S : Setting) : ℝ := 2 * S.G * S.M / S.c ^ 2

/-- D3. Statement 1: an energy that the frame held at r reads as E counts f r * E in A's units. -/
def toA (f : ℝ → ℝ) (r E : ℝ) : ℝ := f r * E

/-- D4. Statement 2: the count as the frame held at r reads it, 𝓜_enc / f r. -/
noncomputable def countRead (S : Setting) (f : ℝ → ℝ) (r : ℝ) : ℝ := S.M / f r

/-- D5. Premise 3's clock step d ln f = g_hold dℓ / c² with statement 4's ruler dℓ = dr / f:
f' = g_hold / c², on r > r₀. -/
def ClockStep (S : Setting) (f gHold : ℝ → ℝ) (r₀ : ℝ) : Prop :=
  ∀ r, r₀ < r → HasDerivAt f (gHold r / S.c ^ 2) r

/-- D6. A frame's law of gravity, holding the count m r: g_hold r = G * m r / r². -/
def LawOfGravity (S : Setting) (m gHold : ℝ → ℝ) (r₀ : ℝ) : Prop :=
  ∀ r, r₀ < r → gHold r = S.G * m r / r ^ 2

/-- D7. The clock rate is set to 1 far away, where clocks agree with A's. -/
def FarNormalized (f : ℝ → ℝ) : Prop := Tendsto f atTop (𝓝 1)

/-- D8. The count closes: the count in each frame's law, converted to A's units, is the one count. -/
def CountCloses (S : Setting) (f m : ℝ → ℝ) (r₀ : ℝ) : Prop :=
  ∀ r, r₀ < r → toA f r (m r) = S.M

/-- D9. The hidden static constant: one number, the far count, in every frame's law. -/
def staticConstant (S : Setting) : ℝ → ℝ := fun _ => S.M

/-- D10. The clock that the constant gives. -/
noncomputable def staticClock (S : Setting) (r : ℝ) : ℝ := 1 - S.L / (2 * r)

/-- D11. The clock that the count as each frame reads it gives. -/
noncomputable def fdrClock (S : Setting) (r : ℝ) : ℝ := Real.sqrt (1 - S.L / r)
```

D3 and D4 are statements 1 and 2 (DERIVED in the paper). D5 joins premise 3's clock step and statement 4's ruler; L2.3 proves that the combination follows from the clock step written as \(d\ln f/dr=(g_{\mathrm{hold}}/c^2)(1/f)\). D6 is CS-P14's form; the count it holds, `m`, is left open, so that the function and the constant are two instances of one law. D8 is Q1's reading. D10 and D11 are named for reading only: every theorem that uses them proves what they are.

### 2.3 The lemmas of group 2 (L2.1 to L2.5)

```lean
theorem L_pos (S : Setting) : 0 < S.L

theorem toA_countRead (S : Setting) (f : ℝ → ℝ) (r : ℝ) (hf : f r ≠ 0) :
    toA f r (countRead S f r) = S.M

theorem clockStep_of_logStep (S : Setting) (f gHold : ℝ → ℝ) (r₀ : ℝ)
    (hpos : ∀ r, r₀ < r → 0 < f r)
    (hlog : ∀ r, r₀ < r →
      HasDerivAt (fun x => Real.log (f x)) (gHold r / S.c ^ 2 * (1 / f r)) r) :
    ClockStep S f gHold r₀

theorem count_fixes_clock_ratio (γ₁ γ₂ f₁ f₂ : ℝ) (hγ₂ : γ₂ ≠ 0) (hf₁ : f₁ ≠ 0)
    (hcount : γ₁ * f₁ = γ₂ * f₂) : f₂ / f₁ = γ₁ / γ₂

theorem eqOn_of_hasDerivAt_of_tendsto (a l : ℝ) (u v u' : ℝ → ℝ)
    (hu : ∀ r, a < r → HasDerivAt u (u' r) r) (hv : ∀ r, a < r → HasDerivAt v (u' r) r)
    (hul : Tendsto u atTop (𝓝 l)) (hvl : Tendsto v atTop (𝓝 l)) :
    ∀ r, a < r → u r = v r
```

- **L2.2** is statement 2 read back: the count as the frame reads it, converted to A's units, is the count. Mathematics.
- **L2.3**: \(f=\exp(\ln f)\) near \(r\), so \(f'=f\cdot(g/c^2)(1/f)=g/c^2\). Mathematics; it shows that D5 is premise 3's clock step with statement 4's ruler, and no more.
- **L2.4**: premise 3's count, \(\gamma_1f_1=\gamma_2f_2\), fixes the clock ratio as the inverse ratio of the readings, \(f_2/f_1=\gamma_1/\gamma_2\) ("the falling body gets heavier by exactly the share by which the local clock runs slower", the file, section 10, step 2 [txt L1000]). Mathematics on premise 3.
- **L2.5**: two functions with the same derivative on \((a,\infty)\) and the same limit far away are equal there. Mathematics (`Convex.is_const_of_fderivWithin_eq_zero`, `tendsto_nhds_unique`). Every "the same steps give" below is this lemma.

---

## 3. The error in Einstein's derivation (item 3)

**The premise of general relativity this touches.** A17 and A18 (the paper, lines 1807–1808): "A17. Assumption. Isolated-system boundary conditions. For energy and momentum at spatial infinity, assume an asymptotically flat spacelike end …"; "A18. Assumption. Time symmetry for a Killing charge. … For the stationary mass at infinity normalize it to unit timelike length there." With A1 (line 1791): "Every observer measures components of this same metric." And A15 (line 1805): "Static specialization." The file names these as the lines that hold the constant (section 11, above). The group shows the constant false against the count; the burden is on these assumptions, not on the count.

### E1-a. The worked fall, with a reading frozen at one frame's value

**Setup, in the file's words** (section 9 [txt L910]; the same in section 10, step 4 [txt L1070]): "Take \(L=1000\) and let the stone go at rest at \(r=2000\). By \(r=1100\) the integral, divided by \(c^2\), is 0.852374, and \(\exp(0.852374)=2.34521\). The stone is 2.34521 times as heavy as when it was let go, and the clock held at 1100 runs at 0.30151 of A's clock, against 0.70711 at 2000: slower by the same factor. Hold the mass fixed instead, a constant where the mass as it is at each step belongs, and the same integral gives \(1+0.852374=1.852374\). The stone's entry in A's count would then be \(1.852374\times0.30151=0.5585\) of its rest energy at 1100, against 0.70711 when it was let go: the count does not close." The paper, line 1162: "Holding the mass fixed instead would give \(1+0.852374=1.852374\), and the count would not close."

**The mathematics.** Let the body fall from the place where the held clock runs at \(f_1\) to the place where it runs at \(f_2\lt f_1\), and let \(I=\int g\cdot d\ell/c^2\) along the fall. The clock step gives \(I=\ln(f_1/f_2)\gt0\). Let go at rest, the body's count is \(e=f_1\) (statement 3, lines 1048–1054: "\(e=\gamma f=f(r_1)\) for a release from rest at \(r_1\)").
- With the function (step 2: the work turned into the energy of the body as it is at that step, \(dm/m=g\cdot d\ell/c^2\)): \(\gamma_2=e^{I}\), and \(\gamma_2f_2=f_1=e\). The count closes.
- With the reading frozen at release (\(dm=m_0\,g\cdot d\ell/c^2\)): \(\gamma_2=1+I\), and \(\gamma_2f_2=(1+I)f_2\lt f_1\), short by exactly \(f_2(e^{I}-1-I)\gt0\). The count does not close, for every fall with \(f_2\ne f_1\).

**T3.1 `frozen_reading_breaks_count`**
```lean
theorem frozen_reading_breaks_count (f₁ f₂ : ℝ) (h₂ : 0 < f₂) (h₁₂ : f₂ < f₁) :
    (1 + Real.log (f₁ / f₂)) * f₂ < f₁ ∧
    f₁ - (1 + Real.log (f₁ / f₂)) * f₂ =
      f₂ * (Real.exp (Real.log (f₁ / f₂)) - 1 - Real.log (f₁ / f₂))
```
Route: `Real.add_one_lt_exp` at \(I\ne0\); `Real.exp_log`.

**T3.2 `compounded_reading_keeps_count`**
```lean
theorem compounded_reading_keeps_count (f₁ f₂ : ℝ) (h₁ : 0 < f₁) (h₂ : 0 < f₂) :
    Real.exp (Real.log (f₁ / f₂)) * f₂ = f₁
```

**T3.3 `not_frozenReadingKeepsCount`**: the statement known to be false, proved false.
```lean
/-- Never assumed: a fall between two different clock rates in which the reading frozen at
release keeps the count. -/
def FrozenReadingKeepsCount : Prop :=
  ∃ f₁ f₂ : ℝ, 0 < f₂ ∧ f₂ < f₁ ∧ (1 + Real.log (f₁ / f₂)) * f₂ = f₁

theorem not_frozenReadingKeepsCount : ¬ FrozenReadingKeepsCount
```
Route: \(1+\ln x=x\) only at \(x=1\) (`Real.log_lt_sub_one_of_pos`).

**T3.4 `fall_integral`**: the integral of f · dr of the fall, per unit of the body's energy, is \(\ln(f_1/f_2)\). The integrand is \(g_{\mathrm{hold}}\,d\ell/c^2\) with \(g_{\mathrm{hold}}=G\mathcal M_{\mathrm{enc}}/(f\,r^2)\) and \(d\ell=dr/f\), that is \((L/2)\,dr/(r(r-L))\).
```lean
theorem fall_integral (L r₁ r₂ : ℝ) (hL : 0 < L) (h₂ : L < r₂) (h₁₂ : r₂ ≤ r₁) :
    ∫ r in r₂..r₁, (L / 2) / (r * (r - L)) =
      Real.log (Real.sqrt (1 - L / r₁) / Real.sqrt (1 - L / r₂))
```
Route: the antiderivative \(\tfrac12\ln(1-L/r)\); `intervalIntegral.integral_eq_sub_of_hasDerivAt`.

**T3.5 `worked_fall_instance`**: the numbers of the file.
```lean
theorem worked_fall_instance :
    let f : ℝ → ℝ := fun r => Real.sqrt (1 - 1000 / r)
    let I : ℝ := Real.log (f 2000 / f 1100)
    (0.85237 < I ∧ I < 0.85238) ∧ (0.70710 < f 2000 ∧ f 2000 < 0.70712) ∧
    (0.5585 < (1 + I) * f 1100 ∧ (1 + I) * f 1100 < 0.5586) ∧
    Real.exp I * f 1100 = f 2000
```
The values: \(I=\tfrac12\ln5.5=0.8523740\), \(f(2000)=\sqrt{1/2}=0.7071068\), \(f(1100)=\sqrt{1/11}=0.3015113\), frozen entry \(1.8523740\times0.3015113=0.5585118\), compounded entry exactly \(f(2000)\). Route: bounds on \(\ln5.5\) from `Real.exp_bound` with `Real.exp_one_lt_d9` and `Real.exp_one_gt_d9`; `norm_num` on the square roots.

**Premises (E1-a).** P3 (the count \(e=\gamma f\) constant along a free fall: PREMISES of the paper; HINT); statement 3 (\(e=f_1\) for a release at rest: DERIVED); the clock step (P3's mathematics) for \(I=\ln(f_1/f_2)\); step 2 of the three steps (the author's words: HINT; "The three steps, in Chris's words | HINT") for the compounding; for T3.4 and T3.5 also the clock \(\sqrt{1-L/r}\) (T3.13). The frozen reading is the statement under test.

**What E1-a shows.** That taking one frame's reading (the release frame's, \(m_0\)) for every step of the fall, where the reading as it is at each step belongs, breaks the count in every fall between two different clock rates, by exactly \(f_2(e^{I}-1-I)\); and at the file's instance, 0.5585 against 0.70711. With the reading as each step has it, the count closes exactly.

**What E1-a does not show.** It does not formalize a line of Einstein's Section 5 as the source of the frozen reading: the file presents this fall as a test of the error, "They are tests of the error and no part of the derivation" (section 2, "The diagnostic versions" [txt L182]), and the line that holds the constant in Einstein's derivation, the count of the source fixed far away, is E1-b's object. It does not formalize the finite steps 2.187647, 2.343624 and 2.345192; T3.4 uses the continuous integral, which the file calls "the limit".

### E1-b. The far count, one number in every frame's law of gravity

**Setup, in the file's words** (section 10, step 4 [txt L1060]): "The static constant, in the same step. Put one mass into every frame's law instead, the far one: \(g_{\mathrm{hold}}=G\mathcal M_{\mathrm{enc}}/r^2\). The same clock step and ruler then give \(c^2\,df/dr=G\mathcal M_{\mathrm{enc}}/r^2\), so \(f=1-L/2r\). But the frame reads the body at \(\mathcal M_{\mathrm{enc}}/f\), and its law is given \(\mathcal M_{\mathrm{enc}}\): the share \(1-f\) of the body's mass-energy, in that frame's units, is missing from its law of gravity. Counted in A's units as above, the force on the probe is then that of a mass \(\mathcal M_{\mathrm{enc}}\,(1-L/2r)\): less than the count, and different at every distance, although nothing inside has changed. That is one frame's reading taken for every frame: the error of section 11, in one line." The paper, Section 9, statement 2 (line 5529): "Put the far mass into each held frame's own law instead, and the clock rate comes out as \(1-L/2r\) and every redshift comes out lower (Section 17)."

**T3.6 `static_constant_clock`**: the steps with the constant are satisfiable, and their only solution is \(1-L/2r\).
```lean
theorem static_constant_clock (S : Setting) :
    (ClockStep S (staticClock S) (fun r => S.G * S.M / r ^ 2) 0 ∧
      LawOfGravity S (staticConstant S) (fun r => S.G * S.M / r ^ 2) 0 ∧
      FarNormalized (staticClock S)) ∧
    ∀ (r₀ : ℝ) (f g : ℝ → ℝ), 0 ≤ r₀ → ClockStep S f g r₀ →
      LawOfGravity S (staticConstant S) g r₀ → FarNormalized f →
      ∀ r, r₀ < r → f r = staticClock S r
```
Mathematics: \(c^2f'=G\mathcal M/r^2\), \(f\to1\) far away, so \(f=1-L/2r\). Route: the derivative of \(1-L/(2r)\) is \(L/(2r^2)=G\mathcal M/(c^2r^2)\); L2.5.

**T3.7 `static_count_closes_only_without_gravity`**: the central theorem of E1-b.
```lean
theorem static_count_closes_only_without_gravity (S : Setting) (r₀ : ℝ) (f g : ℝ → ℝ)
    (hstep : ClockStep S f g r₀) (hcount : CountCloses S f (staticConstant S) r₀) :
    ∀ r, r₀ < r → f r = 1 ∧ g r = 0
```
Mathematics: \(f(r)\,\mathcal M=\mathcal M\) gives \(f=1\) on \((r_0,\infty)\); then \(f'=0\), and the clock step gives \(g_{\mathrm{hold}}=0\). With one number in every frame's law, the count closes only where every clock runs at A's rate and no frame needs a force. Route: `HasDerivAt.unique` against the constant function (`HasDerivAt.congr_of_eventuallyEq`).

**T3.8 `not_staticConstantKeepsCount`**: U-2 on Einstein's side, proved false.
```lean
/-- Never assumed: one number M in every frame's law, with the clock step and the ruler,
keeps the count. -/
def StaticConstantKeepsCount (S : Setting) : Prop :=
  ∃ (r₀ : ℝ) (f g : ℝ → ℝ), ClockStep S f g r₀ ∧ LawOfGravity S (staticConstant S) g r₀ ∧
    CountCloses S f (staticConstant S) r₀

theorem not_staticConstantKeepsCount (S : Setting) : ¬ StaticConstantKeepsCount S
```
Route: T3.7 at any \(r\gt\max(r_0,0)\), where the law gives \(g=G\mathcal M/r^2\ne0\). It holds for every \(r_0\): outside \(L\) as well as inside.

**T3.9 `static_constant_count_in_A`**: the count the constant puts into the frame's law, in A's units, is \(\mathcal M(1-L/2r)\): less than the count and different at every distance.
```lean
theorem static_constant_count_in_A (S : Setting) (r : ℝ) (hr : 0 < r) :
    toA (staticClock S) r (staticConstant S r) = S.M * (1 - S.L / (2 * r)) ∧
    toA (staticClock S) r (staticConstant S r) < S.M ∧
    StrictMonoOn (fun x => toA (staticClock S) x (staticConstant S x)) (Set.Ioi 0)
```
This is the same number as the file's force on a probe "counted in A's units": \(f\,g_{\mathrm{hold}}\,r^2/G=f\,\mathcal M\).

**T3.10 `static_constant_missing_share`**: what is missing is the share \(1-f\) of the frame's own reading.
```lean
theorem static_constant_missing_share (S : Setting) (f : ℝ → ℝ) (r : ℝ) (hf : f r ≠ 0) :
    S.M = f r * countRead S f r ∧ countRead S f r - S.M = (1 - f r) * countRead S f r
```

**T3.11 `static_constant_clock_differs`**: the two clocks differ at every place outside \(L\).
```lean
theorem static_constant_clock_differs (S : Setting) (r : ℝ) (hr : S.L < r) :
    fdrClock S r < staticClock S r
```
Mathematics: with \(x=L/r\in(0,1)\), \((1-x/2)^2=1-x+x^2/4\gt1-x\).

**T3.12 `static_constant_instance`**: at \(r=2L\), the constant gives the clock \(3/4\) where the count as the frame reads it gives \(\sqrt{1/2}=0.70711\), and the count in A's units \(\tfrac34\mathcal M\).
```lean
theorem static_constant_instance (S : Setting) :
    staticClock S (2 * S.L) = 3 / 4 ∧ fdrClock S (2 * S.L) = Real.sqrt (1 / 2) ∧
    toA (staticClock S) (2 * S.L) (staticConstant S (2 * S.L)) = 3 / 4 * S.M
```

**Premises (E1-b).** Statement 1 (D3: DERIVED), C1 with C1a (the one count in A's units: OBSERVED), D8 (Q1), the clock step with the ruler (D5: P3 and statement 4; statement 4 uses I1, IMPORT); for T3.6, T3.9, T3.11, T3.12 also D6's inverse square (I5) and I3, I6. The constant (D9) is the statement under test. T3.7 and T3.8 use neither the inverse square, nor Newton's law near the body, nor the far normalization.

**What E1-b shows.** That one number in every frame's law of gravity, together with the conservation of the count read through each frame's own unit, is contradictory wherever a frame needs a force, at every place outside \(L\) as well as inside; the exact amount, \(\mathcal M(1-L/2r)\) in A's units and the missing share \(1-f\); and the clock it gives, \(1-L/2r\), against \(\sqrt{1-L/r}\).

**What E1-b does not show.** It does not say that Einstein's exterior solution has the clock \(1-L/2r\): there "the solution already carries the function" (the file, section 12), and T5.1 to T5.3 prove that the solution's own frames do not hold the constant. It shows that the constant, wherever it is what a frame's law holds, contradicts the count. Where Einstein's and Schwarzschild's solution is carried across \(L\) with the same constant, group 4 shows the count is not kept.

### E2. The function put back

**Setup, in the file's words** (section 10, step 4 [txt L1033–L1054]): "A frame held at rest has its unit of energy at \(f\) of A's (step 2), so it reads the mass of the body as \(\mathcal M_{\mathrm{held}}=\mathcal M_{\mathrm{enc}}/f\) … \(g_{\mathrm{hold}}=\frac{G\,\mathcal M_{\mathrm{held}}}{r^2}=\frac{G\,\mathcal M_{\mathrm{enc}}}{f\,r^2}\). This is the function of the frame of section 11 … \(g_{\mathrm{hold}}=c^2\,\frac{d\ln f}{d\ell}=c^2\,\frac{df}{dr}\Longrightarrow c^2f\,\frac{df}{dr}=\frac{c^2}{2}\,\frac{dF}{dr}=\frac{G\mathcal M_{\mathrm{enc}}}{r^2}\) … \(r^2\,\frac{dF}{dr}=L\Longrightarrow F=f^2=1-\frac Lr\) … with the clock rate set to 1 far away, where clocks agree with A's." And (section 13, the fix): "the correction is one substitution: the mass as each frame reads it, \(\mathcal M_{\mathrm{enc}}/f\), with each frame's own clock and ruler, updated by f · dr at every step" (section 1 [txt L40]).

**T3.13 `function_clock`**: the same steps with the function are satisfiable, and every solution has \(F=f^2=1-L/r\).
```lean
theorem function_clock (S : Setting) :
    (ClockStep S (fdrClock S) (fun r => S.G * countRead S (fdrClock S) r / r ^ 2) S.L ∧
      LawOfGravity S (countRead S (fdrClock S))
        (fun r => S.G * countRead S (fdrClock S) r / r ^ 2) S.L ∧
      FarNormalized (fdrClock S)) ∧
    ∀ (f g : ℝ → ℝ), (∀ r, S.L < r → 0 < f r) → ClockStep S f g S.L →
      LawOfGravity S (countRead S f) g S.L → FarNormalized f →
      ∀ r, S.L < r → f r ^ 2 = 1 - S.L / r
```
Route: \((f^2)'=2ff'=2f\,G\mathcal M/(f r^2c^2)=L/r^2\), the derivative of \(1-L/r\); L2.5; `Real.hasDerivAt_sqrt` for the first part.

**T3.14 `function_keeps_count`**: with the function the count closes at every place, and the force on a held probe counted in A's units is Newton's law exactly.
```lean
theorem function_keeps_count (S : Setting) (f g : ℝ → ℝ) (hpos : ∀ r, S.L < r → 0 < f r)
    (hlaw : LawOfGravity S (countRead S f) g S.L) :
    CountCloses S f (countRead S f) S.L ∧ ∀ r, S.L < r → f r * g r = S.G * S.M / r ^ 2
```
The file: "In A's units the gravitational force on a probe of rest mass \(\mu\) held at \(r\) is \(f\,\mu\,g_{\mathrm{hold}}=G\mathcal M_{\mathrm{enc}}\,\mu/r^2\): Newton's law, exactly, at every strength." [txt L1055]

**T3.15 `einstein_static_constant_breaks_count`**: the three together.
```lean
theorem einstein_static_constant_breaks_count (S : Setting) :
    (∃ f g : ℝ → ℝ, ClockStep S f g S.L ∧ LawOfGravity S (staticConstant S) g S.L ∧
      FarNormalized f) ∧
    (∃ f g : ℝ → ℝ, (∀ r, S.L < r → 0 < f r) ∧ ClockStep S f g S.L ∧
      LawOfGravity S (countRead S f) g S.L ∧ FarNormalized f ∧
      CountCloses S f (countRead S f) S.L) ∧
    ¬ StaticConstantKeepsCount S
```

**Premises (E2).** As E1-b, with CS-P14 (I4) in place of the constant: the law holds the count as the frame reads it.

**What E2 and T3.15 show.** The contradiction of T3.8 comes from the constant together with the count, not from the steps: the steps with the constant alone are satisfied by \(1-L/2r\); the steps with the function and the count are satisfied by \(\sqrt{1-L/r}\); the constant with the count is satisfied by nothing. The fix is one substitution, and with it the count closes at every place.

**What they do not show.** They are for one round count at rest, outside \(L\), as the file's step 4 is ("Domain: one point mass, outside \(L\), at every strength of gravity" [txt L1032]). Several bodies are group 6; bodies in motion are T6.5 and T6.6.

---

## 4. The error in Schwarzschild's solution (item 4)

**The premise of general relativity this touches.** Section 7's assumption 2 (line 3366): "Staticity: The exterior geometry is time-independent and invariant under time reversal"; part 9, "This is where the mass \(M\) enters" (line 3884), "\(C_1=-\frac{2GM}{c^2}\)" (lines 3971–3976); and parts 15 to 17, labelled by the paper (line 4316): "the extension assumes that the static form of assumption 2 holds inside, and it gives one event horizon for every frame. That is the premise under attack in this paper: the merge of the frames' different values into one event horizon. As general relativity states the step: one metric is chosen for all observers, and the same solution with the same mass is continued across \(r_s\)." The observation that could decide (Section 9, statement 3, line 5549): "anything, light or matter, arriving outside from inside an event horizon (Section 18)."

### Definitions of the comparison side

```lean
/-- Section 7, part 9: F = 1 + C/r, C = −2GM/c², one constant for every frame; parts 15 to 17
carry the same form, with the same constant, to every r > 0. Comparison side. -/
noncomputable def schwF (S : Setting) (r : ℝ) : ℝ := 1 - S.L / r

/-- The continued form on the (t, r) plane: ds² = −F c² dt² + dr² / F. Comparison side. -/
noncomputable def schwMetric (S : Setting) (r : ℝ) (v w : ℝ × ℝ) : ℝ :=
  -(schwF S r) * S.c ^ 2 * v.1 * w.1 + v.2 * w.2 / schwF S r

/-- ξ = ∂_t. -/
def xi : ℝ × ℝ := (1, 0)
```

### S1. The continued form keeps no count inside \(L\)

**Setup, in the paper's words** (Section 9, statement 3, line 5535): "The same step leaves no frame at rest inside \(L\), and no one there to keep the count. In the continued form \(t\) points along space inside \(L\), so a frame held at rest would need a four-velocity along space. The conserved \(e\) becomes a momentum along that direction: there \(\xi=\partial_t\) has \(g(\xi,\xi)=c^2(L/r-1)\gt0\), and along the unit vector \(s=\xi/(ck)\), with \(k=\sqrt{L/r-1}\), a body's momentum is \(p\cdot s=-m_0c\,e/k\), which no observer at rest exists to read as an energy … So inside \(L\) the continued solution conserves a momentum, and keeps no count of mass-energy in this paper's sense". And line 5537: "a frame held at rest would move along \(\xi=\partial_t\), with the four-velocity \(u=\alpha\,\xi\) and \(g(u,u)=-c^2\), so \(\alpha^2F=1\), and where \(F\lt0\) no real \(\alpha\) exists, whatever the coordinates." The file, section 14, part 1 [txt L1527]: "Read as a frame at rest there reads it, with the ruler \(dr/\sqrt{L/r-1}\), the continued law gives the body the count \(\gamma\sqrt{L/r-1}=\sqrt{e^2+2(L/r-1)}\), which changes along the path, against premise 3 (Section 14, Part 7)." The continued law is the comparison side's: "\(\big(\frac{dr}{d\tau}\big)^2=c^2\big(e^2-1+\frac Lr\big)\) (the continued solution)" [txt L1517].

**T4.1 `continued_no_frame_at_rest`**: every frame inside \(L\) gets the far count, and none is left at rest to read \(\mathcal M_{\mathrm{enc}}/f\).
```lean
theorem continued_no_frame_at_rest (S : Setting) (r : ℝ) (h0 : 0 < r) (hL : r < S.L) :
    (¬ ∃ α : ℝ, α ^ 2 * schwF S r = 1) ∧ (¬ ∃ f : ℝ, f ^ 2 = schwF S r) ∧
    ∀ α : ℝ, schwMetric S r (α • xi) (α • xi) ≠ -S.c ^ 2
```
The second conjunct: no real clock rate exists there with which a frame could read \(\mathcal M_{\mathrm{enc}}/f\); the only count the continued form carries inside \(L\) is the far one in `schwF`.

**T4.2 `continued_conserved_e_is_momentum`**
```lean
theorem continued_conserved_e_is_momentum (S : Setting) (r : ℝ) (h0 : 0 < r) (hL : r < S.L) :
    let k := Real.sqrt (S.L / r - 1)
    let s : ℝ × ℝ := (1 / (S.c * k), 0)
    schwMetric S r xi xi = S.c ^ 2 * (S.L / r - 1) ∧ 0 < schwMetric S r xi xi ∧
    schwMetric S r s s = 1 ∧ ∀ p : ℝ × ℝ, schwMetric S r p xi = S.c * k * schwMetric S r p s
```
\(\xi\) is spacelike inside \(L\), and the conserved quantity \(-p\cdot\xi\) is \(ck\) times the component of \(p\) along the unit spacelike \(s\): a component of momentum (with \(p\cdot\xi=-m_0c^2e\), \(p\cdot s=-m_0c\,e/k\), as the paper writes).

**T4.3 `continued_law_count`**: read by a frame at rest inside \(L\) with any real ruler \(d\ell=\lambda\,dr/k\), \(\lambda\gt0\), the continued law gives the count \(q=\gamma k\) with \(q^2=\lambda^2e^2+(1+\lambda^2)k^2\).
```lean
theorem continued_law_count (S : Setting) (r e lam γ v : ℝ) (h0 : 0 < r) (hL : r < S.L)
    (hlam : 0 < lam)
    (hcont : v ^ 2 = S.c ^ 2 * (e ^ 2 - 1 + S.L / r))
    (hSR : γ ^ 2 = 1 + (lam / Real.sqrt (S.L / r - 1)) ^ 2 * v ^ 2 / S.c ^ 2) :
    (γ * Real.sqrt (S.L / r - 1)) ^ 2 = lam ^ 2 * e ^ 2 + (1 + lam ^ 2) * (S.L / r - 1)
```
`v` is \(dr/d\tau\); `hSR` is special relativity at one place, \(\gamma^2=1+(d\ell/d\tau)^2/c^2\) with \(d\ell/d\tau=(\lambda/k)\,dr/d\tau\).

**T4.4 `continued_law_count_unit_ruler`**: with the ruler at the real size of the clock rate (\(\lambda=1\)), the file's formula, and the count exceeds \(e\) at every \(r\lt L\).
```lean
theorem continued_law_count_unit_ruler (S : Setting) (r e γ v : ℝ) (h0 : 0 < r) (hL : r < S.L)
    (he : 0 ≤ e) (hγ : 0 ≤ γ)
    (hcont : v ^ 2 = S.c ^ 2 * (e ^ 2 - 1 + S.L / r))
    (hSR : γ ^ 2 = 1 + v ^ 2 / (S.c ^ 2 * (S.L / r - 1))) :
    γ * Real.sqrt (S.L / r - 1) = Real.sqrt (e ^ 2 + 2 * (S.L / r - 1)) ∧
    e < γ * Real.sqrt (S.L / r - 1)
```

**T4.5 `continued_count_not_constant_any_ruler`**: no ruler of any kind, even one whose scale changes from place to place, keeps the count along the continued law.
```lean
theorem continued_count_not_constant_any_ruler (S : Setting) (e : ℝ) (lam : ℝ → ℝ) (C : ℝ) :
    ¬ ∀ r, 0 < r → r < S.L → lam r ^ 2 * e ^ 2 + (1 + lam r ^ 2) * (S.L / r - 1) = C
```
Mathematics: the left side is at least \(L/r-1\), which has no bound as \(r\to0\). Route: take \(r=L/(|C|+2)\).

**T4.6 `one_scale_loophole`**: the paper's exact form of the loss with one frame's scale for every frame (line 5537: "Keep one frame's scale \(f_*\) for every frame, and that charge is left out: the entry of a free body read at that scale changes by \(f_*(\gamma_2-\gamma_1)\,m_0c^2\) in A's units between two frames, with nothing to pay for it, which is uncompensated kinetic energy").
```lean
theorem one_scale_loophole (fstar γ₁ γ₂ E₀ : ℝ) (hf : 0 < fstar) (hE : 0 < E₀) (hγ : γ₁ < γ₂) :
    fstar * γ₂ * E₀ - fstar * γ₁ * E₀ = fstar * (γ₂ - γ₁) * E₀ ∧
    fstar * γ₁ * E₀ ≠ fstar * γ₂ * E₀
```
`E₀` is the rest energy \(m_0c^2\).

**T4.7 `continued_instance`**: \(L=1000\), \(e=1/2\), \(r=800\) (the turn of the one law): the continued law gives the count \(\sqrt3/2=0.866\) where premise 3 keeps \(1/2\), and \((dr/d\tau)^2=2c^2e^2\) where the one law gives 0.
```lean
theorem continued_instance :
    let L : ℝ := 1000
    let e : ℝ := 1 / 2
    let r : ℝ := 800
    Real.sqrt (e ^ 2 + 2 * (L / r - 1)) = Real.sqrt 3 / 2 ∧ e ^ 2 - 1 + L / r = 2 * e ^ 2 ∧
    e ^ 2 - |1 - L / r| = 0
```
(The paper, Section 14, Part 7, line 11487: "For \(e=0.5\): … the turn at 800"; "at the turn still has the body moving inward, with \((dr/d\tau)^2=2c^2e^2\).")

**T4.8 `schwarzschild_continuation_keeps_no_count`**: U-2 on Schwarzschild's side, proved false, as a dilemma.
```lean
/-- Never assumed: inside L the continued form keeps a count: a frame can be held at rest there,
or, read by frames at rest with some real ruler, the count along the continued law is constant. -/
def ContinuedFormKeepsCount (S : Setting) (e : ℝ) : Prop :=
  (∃ r α : ℝ, 0 < r ∧ r < S.L ∧ α ^ 2 * schwF S r = 1) ∨
  (∃ (lam : ℝ → ℝ) (C : ℝ), (∀ r, 0 < r → r < S.L → 0 < lam r) ∧
    ∀ r γ v : ℝ, 0 < r → r < S.L → 0 ≤ γ →
      v ^ 2 = S.c ^ 2 * (e ^ 2 - 1 + S.L / r) →
      γ ^ 2 = 1 + (lam r / Real.sqrt (S.L / r - 1)) ^ 2 * v ^ 2 / S.c ^ 2 →
      γ * Real.sqrt (S.L / r - 1) = C)

theorem schwarzschild_continuation_keeps_no_count (S : Setting) (e : ℝ) :
    ¬ ContinuedFormKeepsCount S e
```
Route: the first horn by T4.1; the second by T4.3 at the \(v,\gamma\) that exist at every \(r\in(0,L)\), then T4.5 with \(C^2\).

**Premises (S1).** The comparison side: assumption 2, part 9 and parts 15 to 17 (`schwF`, `schwMetric`, the continued law): IMPORT, comparison only. P3 (the count of a free body is constant: PREMISES of the paper; HINT) for what "keeps the count" means; P7 for the frames at rest inside \(L\) that read with their own clock and ruler (HINT; and the file's CS-N03: "A frame held at rest is a way to do the calculation … whether or not anything is at rest there"); I1 (special relativity at one place: IMPORT, unreviewed) in T4.3 to T4.5 and T4.8. No ruler of premise 7 is used: T4.5 and T4.8 hold for every \(\lambda(r)\gt0\).

**What S1 shows.** In the continued form, inside \(L\), a free body's count is kept by nothing: no frame can be held at rest to keep it, its conserved \(e\) is a component of momentum, and a frame at rest that reads it, with any real ruler, finds it changing along the continued law, \(\sqrt{e^2+2(L/r-1)}\) for the ruler at the real size of the clock rate. The same form carries one count \(M\), the far one, to every \(r\gt0\). The exact loss with one scale for every frame is \(f_*(\gamma_2-\gamma_1)m_0c^2\).

**What S1 does not show.** It does not formalize the moving observers that the continued form leaves inside \(L\) (the paper's \(E_{\mathrm{local}}=mc^2\sqrt{1+e^2/k^2}\) for the one that falls with \(e=0\)); T4.2 states the momentum, and T4.1 that no observer at rest exists. It does not depend on a choice of coordinates: \(\alpha^2F=1\) is the normalization \(g(u,u)=-c^2\) of \(u=\alpha\xi\), and \(g(\xi,\xi)\) is a scalar.

### S2. The correction: the Section 9 diff, and what it gives

**The paper's words** (Section 9, statement 4, line 5553): "By three changes. Its assumption that nothing changes with time becomes a result, and its field equations are not needed. Its solution outside \(L\) is kept, because the count gives the same. And its continuation across \(L\), one account for every frame of reference, is replaced by premises 7 and 8." Statement 3 (line 5539): "\(s_{PQ}=\pm\,i\,\sqrt{\frac{L/r_Q-1}{1-L/r_P}}\) across \(L\), \(\big(\frac{dr}{d\tau}\big)^2=c^2\big(e^2-\big|1-\frac Lr\big|\big)\), \(\big|\frac{dr}{d\tau}\big|_{L}=c\,e\)". The diff of part 9 (line 7545): "\(M\) is \(\mathcal M_{\rm enc}\), the complete count inside the surface: every kind of energy once, with the mass equivalent of potential energy (Section 2; Section 4, statement 5). It does not change, by conservation." The teacher's diff (Section 9, line 5613): "\(\ldots\) so \(B=1/N\) and \(NB=1\) (Section 4, statement 4). No equation of Einstein's is used."

**T4.9 `premise7_two_complex_solutions`**
```lean
theorem premise7_two_complex_solutions (S : Setting) (rP rQ : ℝ) (hQ0 : 0 < rQ) (hQ : rQ < S.L)
    (hP : S.L < rP) :
    (1 - S.L / rQ) / (1 - S.L / rP) < 0 ∧
    ∀ z : ℂ, z ^ 2 = (((1 - S.L / rQ) / (1 - S.L / rP) : ℝ) : ℂ) ↔
      z = Complex.I * (Real.sqrt ((S.L / rQ - 1) / (1 - S.L / rP)) : ℂ) ∨
      z = -(Complex.I * (Real.sqrt ((S.L / rQ - 1) / (1 - S.L / rP)) : ℂ))
```
Across \(L\) the inferred factor has exactly two values, and they are complex.

**T4.10 `one_law_keeps_count`**: on both sides of \(L\), with each frame's ruler at the real size of its clock rate (\(dr/f\) outside, \(dr/k\) inside), the one law keeps the count, \(\gamma\sqrt{|1-L/r|}=e\).
```lean
theorem one_law_keeps_count (S : Setting) (r e γ v : ℝ) (h0 : 0 < r) (hr : r ≠ S.L)
    (he : 0 ≤ e) (hγ : 0 ≤ γ)
    (hlaw : v ^ 2 = S.c ^ 2 * (e ^ 2 - |1 - S.L / r|))
    (hSR : γ ^ 2 = 1 + v ^ 2 / (S.c ^ 2 * |1 - S.L / r|)) :
    γ * Real.sqrt |1 - S.L / r| = e
```

**T4.11 `ruler_scale_fixed_by_premise8`**: inside \(L\), with a ruler of scale \(\lambda\), the count is kept exactly when \((dr/d\tau)^2=c^2(e^2-k^2)/\lambda^2\); at \(L\) that gives premise 8's speed \(c\,e\) exactly when \(\lambda=1\). (The paper, Section 14, Part 7, line 11487: "with a real ruler \(d\ell=\lambda\,dr/\sqrt{L/r-1}\), \(\lambda\gt0\), the same speed \(c\,e\) on both sides of \(L\) would give \(q=\lambda e\) …; premise 3 at the real size of the clock rate, \(q=e\), then gives \(\lambda=1\)".)
```lean
theorem ruler_scale_fixed_by_premise8 (S : Setting) (e lam : ℝ) (he : 0 < e) (hlam : 0 < lam) :
    (∀ r γ v : ℝ, 0 < r → r < S.L → 0 ≤ γ →
        γ ^ 2 = 1 + (lam / Real.sqrt (S.L / r - 1)) ^ 2 * v ^ 2 / S.c ^ 2 →
        (γ * Real.sqrt (S.L / r - 1) = e ↔
          v ^ 2 = S.c ^ 2 * (e ^ 2 - (S.L / r - 1)) / lam ^ 2)) ∧
    (S.c ^ 2 * e ^ 2 / lam ^ 2 = (S.c * e) ^ 2 ↔ lam = 1)
```

**T4.12 `one_law_turn`**: the one law turns the body at \(L/(1+e^2)\), inside \(L\), where the continued law still has \((dr/d\tau)^2=2c^2e^2\).
```lean
theorem one_law_turn (S : Setting) (e : ℝ) (he : 0 < e) :
    let r := S.L / (1 + e ^ 2)
    0 < r ∧ r < S.L ∧ e ^ 2 - |1 - S.L / r| = 0 ∧ e ^ 2 - 1 + S.L / r = 2 * e ^ 2
```

**T4.13 `schwarzschild_lines_from_count`**: the lines of Schwarzschild's solution that are kept, from the count: \(N=f\), \(B=1/f\) (statement 4), \(NB=1\), and \(N^2=1-L/r\) with \(M=\mathcal M_{\mathrm{enc}}\), the complete count.
```lean
theorem schwarzschild_lines_from_count (S : Setting) (f g : ℝ → ℝ)
    (hpos : ∀ r, S.L < r → 0 < f r) (hstep : ClockStep S f g S.L)
    (hlaw : LawOfGravity S (countRead S f) g S.L) (hfar : FarNormalized f) :
    ∀ r, S.L < r → f r * (1 / f r) = 1 ∧ f r ^ 2 = schwF S r
```
That nothing changes with time is then a result: the clock depends on \(r\) and the count only, and the count does not change (C1).

**Premises (S2).** P7 (T4.9: the factor \(s_{PQ}=f_Q/f_P\) with \(F=1-L/r\)); P3 at the real size of the clock rate (T4.10, T4.11); P8's speed \(c\,e\) at \(L\) (T4.11), which the paper takes from the law outside \(L\) at \(F=0\) (the file, section 4: "the speed \(c\,e\) at \(L\) comes from the law outside \(L\), it fixes the ruler's one constant, and that ruler gives the law inside"); I1 (T4.10, T4.11); E2's premises (T4.13).

**What S2 shows.** With premises 7 and 8 in place of the continuation, the count of a free body is kept on both sides of \(L\) by one law; the ruler inside is fixed by premise 3 and premise 8, not chosen; the inferred factor across \(L\) has its two complex values; and the exterior lines of the solution come from the count, with \(NB=1\) from statement 4 and no field equation.

**What S2 does not show.** It does not use, and does not need, the two joining statements that the paper's premise 7 adopts for the far time past \(L\) (lines 799–813, "adopted with these premises on 26 November 2026" and "adopted on 27 November 2026"); what holds for the far observer's clock there is not part of PROOF-2. T4.10 uses the ruler at the real size of the clock rate, which T4.11 derives; the paper's further route to that ruler through "the counted pull through every sphere" [pull = the gravitational acceleration, counted through a surface: a flux formulation, UNTRACED] is not used.

### H. The headline theorem: both derivations

```lean
/-- U-2 is false: the hidden static constant does not keep the count, in Einstein's derivation
and in Schwarzschild's solution. -/
theorem hidden_static_constant_does_not_keep_count (S : Setting) :
    ¬ FrozenReadingKeepsCount ∧ ¬ StaticConstantKeepsCount S ∧
    ∀ e : ℝ, ¬ ContinuedFormKeepsCount S e
```
This is the name for `PHYSICS_KNOWN_FALSE.md`, entry U-2.

---

## 5. Why the agreement outside one body at rest is not a confirmation (item 5)

**The file's reason** (section 12 [txt L1207]): "The reason is that there the solution of Einstein's equations already carries the function: a frame held at rest has the gravitational acceleration \(G\mathcal M_{\mathrm{enc}}/(r^2f)\), Newton's law with the mass it reads itself (Section 9, statement 2). … The agreement does not confirm the field equations. It shows that the measurements made so far around one body cannot tell the ways apart (Section 12)". The paper, Section 9, statement 2 (line 5529): "The last row is already inside the solution. A frame held at rest feels the pull \(G\mathcal M_{\mathrm{enc}}/(r^2f)\) [pull = the gravitational acceleration that holds the frame at rest]: Newton's law with the mass that it reads itself." Section 7, (39) (line 4426): "the proper acceleration needed to hold a test mass at a fixed radius is \(g_{\rm hold}=\frac{c^2N'}{NB}\)."

```lean
/-- Section 7, part 10: N = √F (comparison side). -/
noncomputable def schwN (S : Setting) (r : ℝ) : ℝ := Real.sqrt (schwF S r)
/-- Section 7, part 7: B = 1/N (comparison side). -/
noncomputable def schwB (S : Setting) (r : ℝ) : ℝ := 1 / schwN S r
/-- Section 7, (39): the acceleration that holds a frame at rest, c² N' / (N B) (comparison side). -/
noncomputable def schwGHold (S : Setting) (r : ℝ) : ℝ :=
  S.c ^ 2 * deriv (schwN S) r / (schwN S r * schwB S r)
```

**T5.1 `schwarzschild_holding_acceleration_carries_function`**
```lean
theorem schwarzschild_holding_acceleration_carries_function (S : Setting) (r : ℝ)
    (hr : S.L < r) : schwGHold S r = S.G * countRead S (schwN S) r / r ^ 2
```
In the solution, with its one constant \(M\), the frame held at \(r\) has \(g_{\mathrm{hold}}=G(M/N)/r^2\): the law with the count that frame reads.

**T5.2 `schwarzschild_violates_static_constant`**
```lean
theorem schwarzschild_violates_static_constant (S : Setting) (r : ℝ) (hr : S.L < r) :
    S.G * staticConstant S r / r ^ 2 < schwGHold S r
```
At every \(r\gt L\) the solution's frames do not hold the static constant in their law: the constant is false in that solution at every place outside \(L\), where the numbers agree.

**T5.3 `exterior_agreement_is_the_function`**: the solution satisfies E2's premises with the function, so it is E2's unique solution, and it fails the constant's law.
```lean
theorem exterior_agreement_is_the_function (S : Setting) :
    ClockStep S (schwN S) (schwGHold S) S.L ∧
    LawOfGravity S (countRead S (schwN S)) (schwGHold S) S.L ∧
    FarNormalized (schwN S) ∧
    (∀ r, S.L < r → schwN S r = fdrClock S r ∧ schwB S r = 1 / fdrClock S r) ∧
    ¬ LawOfGravity S (staticConstant S) (schwGHold S) S.L
```

**T5.4 `curvature_parts_and_invariant`**: the four parts of the curvature and the invariant depend on \(F\) alone (the file, section 10, step 6, with \(r'=f\), \(r''=\tfrac12\,dF/dr\)), so with the same \(F\) they are the same.
```lean
noncomputable def curvCr (F : ℝ → ℝ) (r : ℝ) : ℝ := deriv (deriv F) r / 2
noncomputable def curvCθ (F : ℝ → ℝ) (r : ℝ) : ℝ := deriv F r / (2 * r)
noncomputable def curvKrθ (F : ℝ → ℝ) (r : ℝ) : ℝ := -(deriv F r) / (2 * r)
noncomputable def curvKθφ (F : ℝ → ℝ) (r : ℝ) : ℝ := (1 - F r) / r ^ 2
noncomputable def curvInvariant (F : ℝ → ℝ) (r : ℝ) : ℝ :=
  4 * (curvCr F r ^ 2 + 2 * curvCθ F r ^ 2 + 2 * curvKrθ F r ^ 2 + curvKθφ F r ^ 2)

theorem curvature_parts_and_invariant (S : Setting) (r : ℝ) (hr : 0 < r) :
    curvCr (schwF S) r = -S.L / r ^ 3 ∧ curvCθ (schwF S) r = S.L / (2 * r ^ 3) ∧
    curvKrθ (schwF S) r = -S.L / (2 * r ^ 3) ∧ curvKθφ (schwF S) r = S.L / r ^ 3 ∧
    curvInvariant (schwF S) r = 12 * S.L ^ 2 / r ^ 6
```

**What is the same, exactly, and why.** For one round count at rest, outside \(L\): the clock \(F=f^2=1-L/r\), the ruler \(d\ell=dr/f\) (\(B=1/N\)), the four parts \(-L/r^3\), \(+L/2r^3\), \(-L/2r^3\), \(+L/r^3\), and the invariant \(12L^2/r^6\). The reason is T5.1 with T5.3: the solution's own holding acceleration is the law with the count each frame reads, which is E2's premise, and E2's premises have one solution. The static constant is no part of that reason: T5.2 shows it false in the same solution at every \(r\gt L\).

**The premise of general relativity this touches.** The file (section 12): "The premise of general relativity this touches is that the clocks and rulers around a body are fixed by its field equations; here they come from the count, with no field equation (Section 12)." T5.3's premises contain no field equation.

**What group 5 does not show.** It does not derive the curvature parts from the Riemann tensor: D-curvature takes the reductions of the file's step 6 as definitions (Appendix D, gap D2). It does not treat the paths of light and of bodies off the radius ("The orbits and the paths of light are not yet derived from Section 4 (Section 18)", the file, section 12). It reads no measurement: the measurements made so far around one body at rest cannot tell the two premise sets apart, so the observations that bear on the difference are group 6's.

---

## 6. Where the error does its damage (item 6)

**The paper's words** (Section 6, statement 3, line 2754): "Three of Einstein's assumptions are not taken over." The file (section 14 [txt L1510]): "The static constant does its damage wherever the solution does not already carry the function."

### 6.1 One metric for every observer, continued across \(L\)

The premise: A1 and the continuation (Section 6, statement 3: "When his solution for one body is continued across \(L\), general relativity takes one metric for all observers and continues the same solution, with the same mass, on the other side (Section 9). Nothing outside \(L\) requires that step."). The algebra: T4.1 to T4.8, T4.9, and

**T6.1 `continued_minus_one_law`**: inside \(L\) the squared speeds of the continued law and of the one law differ by exactly \(2c^2(L/r-1)\) (the file, section 1 [txt L43] and section 14, part 1).
```lean
theorem continued_minus_one_law (S : Setting) (r e : ℝ) (h0 : 0 < r) (hL : r < S.L) :
    S.c ^ 2 * (e ^ 2 - 1 + S.L / r) - S.c ^ 2 * (e ^ 2 - |1 - S.L / r|) =
      2 * S.c ^ 2 * (S.L / r - 1)
```
The observation that could decide: "anything, light or matter, arriving outside from inside an event horizon (Section 18)."

### 6.2 Deficits that add, against rates that multiply

The premise: A9, the class of equations, which are not linear. The file (section 14, part 2 [txt L1537–L1544]): "\(F_{\text{f dot dr}}=1-q_1-q_2,\ F_{\text{Einstein}}=(1-q_1)(1-q_2)=1-q_1-q_2+q_1q_2\) … \(F_{\text{Einstein}}-F_{\text{f dot dr}}=q_1\,q_2\) … for the deficits 0.25 and 0.0833 …, the squared clock rate is 0.6667 here and 0.6875 there. Light that leaves such a place is redshifted by 22.5 percent here against 20.6 percent there; with the deficits 0.3 and 0.3, by 58.1 against 42.9 percent (Section 17). The f · dr redshift is the higher, always."

**T6.2 `deficits_add_vs_rates_multiply`**
```lean
theorem deficits_add_vs_rates_multiply (q₁ q₂ : ℝ) :
    (1 - q₁) * (1 - q₂) - (1 - q₁ - q₂) = q₁ * q₂
```

**T6.3 `fdr_redshift_higher`**
```lean
theorem fdr_redshift_higher (q₁ q₂ : ℝ) (h₁ : 0 < q₁) (h₂ : 0 < q₂) (h : q₁ + q₂ < 1) :
    1 / Real.sqrt ((1 - q₁) * (1 - q₂)) - 1 < 1 / Real.sqrt (1 - q₁ - q₂) - 1
```

**T6.4 `two_body_instances`**
```lean
theorem two_body_instances :
    (1 - (1 / 4 : ℝ) - 1 / 12 = 2 / 3 ∧ (1 - (1 / 4 : ℝ)) * (1 - 1 / 12) = 11 / 16) ∧
    (0.2247 < 1 / Real.sqrt (2 / 3) - 1 ∧ 1 / Real.sqrt (2 / 3) - 1 < 0.2248) ∧
    (0.2060 < 1 / Real.sqrt (11 / 16) - 1 ∧ 1 / Real.sqrt (11 / 16) - 1 < 0.2061) ∧
    (0.581 < 1 / Real.sqrt 0.4 - 1 ∧ 1 / Real.sqrt 0.4 - 1 < 0.582) ∧
    1 / Real.sqrt 0.49 - 1 = 3 / 7
```
(The deficits 0.25 and 0.0833 are \(L_1/r_1=1000/4000\) and \(L_2/r_2=500/6000\) at the place 4000 of the file's two-body example.)

What 6.2 does not show: the comparison side's product is taken as the file states it, "Weyl's solutions, with each body's rate taken in his coordinates", IMPORT, comparison only; and "What is not yet understood is how the rulers between two bodies are read (Section 4); a comparison of the two at one and the same place, named by measurements, waits for that" (the file [txt L1544]). T6.2 to T6.4 are the exact parting for the same two deficits, and the order of the two redshifts; they name no place. The observation that could decide: "clock rates measured between two bodies (Section 10, Part 16)" (the paper, Section 6, statement 3).

### 6.3 Changes at once, against changes at the speed of light

The premise: A4, A9 and A10 with A19, that the equations go on holding while the arrangement changes, so that a change moves at \(c\). The file (section 14, part 3 [txt L1564]): "Let one of two bodies, at the distance \(d\), come apart with no light into halves at \(\pm s\) across the line. The forces on the halves come from the body that did not change, at their present places, and add up to \(-Kq\), with \(K=Gm_1m_2/d^2\) …, and \(q=(1+s^2/d^2)^{-3/2}\). That body is acted on by \(+Kq\) at the same moment. A force on it that waited for light would change the momentum of the bodies at the rate \(K(1-q)\), with nothing to hold the difference."

```lean
/-- Newton's law for the force on the body at xa toward the body at xb, with the counts at one
moment. -/
noncomputable def pairForce (G ma mb : ℝ) (xa xb : ℝ × ℝ) : ℝ × ℝ :=
  let D := Real.sqrt ((xb.1 - xa.1) ^ 2 + (xb.2 - xa.2) ^ 2)
  ((G * ma * mb / D ^ 3) * (xb.1 - xa.1), (G * ma * mb / D ^ 3) * (xb.2 - xa.2))
```

**T6.5 `forces_at_one_moment_add_to_zero`**
```lean
theorem forces_at_one_moment_add_to_zero (G m₁ m₂ d s : ℝ) (hd : 0 < d) :
    let x₁ : ℝ × ℝ := (0, 0)
    let xa : ℝ × ℝ := (d, s)
    let xb : ℝ × ℝ := (d, -s)
    let K := G * m₁ * m₂ / d ^ 2
    let q := (1 + s ^ 2 / d ^ 2) ^ (-(3 : ℝ) / 2)
    pairForce G (m₂ / 2) m₁ xa x₁ + pairForce G (m₂ / 2) m₁ xb x₁ = (-(K * q), 0) ∧
    pairForce G m₁ (m₂ / 2) x₁ xa + pairForce G m₁ (m₂ / 2) x₁ xb = (K * q, 0) ∧
    (pairForce G (m₂ / 2) m₁ xa x₁ + pairForce G (m₂ / 2) m₁ xb x₁) +
      (pairForce G m₁ (m₂ / 2) x₁ xa + pairForce G m₁ (m₂ / 2) x₁ xb) = 0
```

**T6.6 `delayed_force_changes_momentum`**
```lean
theorem delayed_force_changes_momentum (G m₁ m₂ d s : ℝ) (hG : 0 < G) (h₁ : 0 < m₁)
    (h₂ : 0 < m₂) (hd : 0 < d) (hs : s ≠ 0) :
    let x₁ : ℝ × ℝ := (0, 0)
    let xa : ℝ × ℝ := (d, s)
    let xb : ℝ × ℝ := (d, -s)
    let K := G * m₁ * m₂ / d ^ 2
    let q := (1 + s ^ 2 / d ^ 2) ^ (-(3 : ℝ) / 2)
    q < 1 ∧
    pairForce G (m₂ / 2) m₁ xa x₁ + pairForce G (m₂ / 2) m₁ xb x₁ + pairForce G m₁ m₂ x₁ (d, 0) =
      (K * (1 - q), 0) ∧
    K * (1 - q) ≠ 0
```
The third force is the one that waited for light: on body 1, from the body as it was before it came apart, at \((d,0)\).

Premises (6.3): P6 (forces at one moment \(T\); "The bodies hold all the momentum, and clocks and rulers hold none": HINT, PREMISES of the paper), C2 (the sum of the forces is the rate of change of the total momentum), I3 with statement 6 for Newton's law between the counts. What 6.3 does not show: "What is not yet written in the paper is the mathematics of what a given instrument registers" (the file [txt L1566]); T6.5 and T6.6 compute forces only. Where general relativity gives the difference to a wave, that is its premise that a pattern of clocks and rulers carries momentum (the file: "General relativity reads such a wave as carrying energy and momentum away, while Section 5 itself gives the pattern of clocks and rulers no local density of energy (part 12)"), and the burden is on it. The observations that could decide (the paper, Section 6, statement 3): "whether an instrument takes up energy, or recoils, when a count far from it moves, with no light from the event; and when an instrument registers the change, compared with the light from the same event."

---

## 7. What is mathematics and what is a premise, for each theorem (item 7)

Mathematics goes into Lean as a proof; a premise enters as a named hypothesis or as a definition, with its label; general relativity enters only as the comparison side, in a definition or inside a statement shown false.

| Theorem | Proved (mathematics) | Premises entering, as hypotheses or definitions | Comparison side (shown to conflict, or computed) |
|---|---|---|---|
| L2.1–L2.5 | all | D3, D4 (statements 1, 2: DERIVED); D5 (P3 with statement 4) | none |
| T3.1–T3.3 | the inequality \(1+I\lt e^{I}\) and the deficit | P3's count \(e=\gamma f\) (HINT); statement 3 (DERIVED); the clock step | the frozen reading, inside `FrozenReadingKeepsCount` |
| T3.4, T3.5 | the integral, the numbers | E2's clock (T3.13) | the frozen entry \((1+I)f_2\) |
| T3.6 | the solution of the step with the constant | D5, D6 (I5 inside), D7 (I6) | the constant D9 |
| T3.7, T3.8 | \(f\mathcal M=\mathcal M\Rightarrow f=1\Rightarrow g=0\) | D3 (statement 1), D8 (C1 with C1a; Q1), D5 | the constant, inside `StaticConstantKeepsCount` |
| T3.9–T3.12 | algebra on \(1-L/2r\) and \(\sqrt{1-L/r}\) | as T3.6 | the constant |
| T3.13, T3.14 | the solution of the step with the function | D4, D5, D6 with `countRead` (I4, CS-P14), D7, D8 | none |
| T3.15 | the triangle | as T3.6 to T3.14 | the constant |
| T4.1, T4.2 | sign of \(F\), the bilinear form | none of ours | `schwF`, `schwMetric` (assumption 2, part 9, parts 15–17) |
| T4.3–T4.5, T4.7, T4.8 | the algebra of \(q^2\), its lack of bound | P3 (what "kept" means), P7 (frames at rest inside \(L\) read with their own ruler, any \(\lambda\)), I1 (`hSR`: IMPORT) | the continued law, inside `ContinuedFormKeepsCount` |
| T4.6 | algebra | P2 (\(\gamma_1\lt\gamma_2\)) | one scale \(f_*\) for every frame |
| T4.9 | the two complex roots | P7's factor \(s_{PQ}=f_Q/f_P\), E2's \(F\) | none |
| T4.10–T4.12 | algebra | P3, P8 (the one law, the speed \(c\,e\) at \(L\)), I1 | the continued law, in T4.12's last conjunct |
| T4.13 | algebra | E2's premises | `schwF` (to show the kept line) |
| H | the conjunction | as T3.3, T3.8, T4.8 | as those |
| T5.1–T5.3 | the derivative of \(N\), the comparison with \(G\mathcal M/r^2\) | D4, D5, D6, D7 (to state what the solution satisfies) | `schwN`, `schwB`, `schwGHold` ((39)) |
| T5.4 | the derivatives of \(1-L/r\) | the curvature parts as defined (the file, step 6: DEFINITION, gap D2) | none |
| T6.1 | algebra | P8's one law | the continued law |
| T6.2–T6.4 | algebra, the order of the redshifts, the numbers | statement 7's sum, as the file states it | Weyl's product (IMPORT, comparison only) |
| T6.5, T6.6 | vector algebra, \(q\lt1\) | P6, C2, I3 | the force that waits for light |

---

## 8. How the proof is referenced (item 8)

### 8.1 The sentence

> Einstein's and Schwarzschild's full calculations hold a hidden static constant, one number \(M\) fixed far away for every frame, in the place where the count as each frame reads it, \(\mathcal M_{\mathrm{enc}}/f\), belongs; the Lean proof PROOF-2 (`Proofs.KnownFalse.HiddenStaticConstant.hidden_static_constant_does_not_keep_count`; `PHYSICS_KNOWN_FALSE.md`, entry U-2) shows that this constant and the conservation of the count contradict each other wherever a frame needs a force, outside \(L\) as well as inside it, and where the numbers agree, around one body at rest outside \(L\), the solution already carries the function (*Curved Space from f · dr*, section 12), so that agreement confirms nothing; their calculations are used here only as the comparison side, never as a premise or a check.

The modules are certified (29 November 2026), and the name is in U-2's line; the headline theorem is proved in PROOF-3's `CountFromConservation`, on the update at every step.

### 8.2 The places (search of 29 November 2026; listed only, nothing edited)

**The file, *Curved Space from f · dr*, draft v5.1** (`PHYSICS_Relativity_Curved_Space_from_f_dr_REWRITE_DRAFT_v5.1.html`):
1. The header: "The mistake in Einstein's derivation, a hidden static constant, and its correction line by line."
2. Section 1, Scope: the fifth statement ("Einstein's derivation holds a hidden static constant …") and the sixth ("Around one body at rest, outside \(L\), the two derivations give exactly the same clocks and rulers. They part in three places …").
3. Section 1.1, rows CS-O09 to CS-O13.
4. Section 1.2, rows CS-N01 and CS-N04 to CS-N09.
5. Section 1.3, rows CS-X01, CS-X02, CS-X06, CS-X07 and CS-X08.
6. Section 2, Method, the last paragraph of the route ("The comparison uses the same chain with one change …").
7. Section 3, row CS-P17; section 4, Dependencies, the rows for the paper's Sections 5, 6, 7, 9, 13 and 18 and for the page on notation.
8. Appendices CS-A14, part (e); CS-A17, the whole; CS-A21, its last paragraph ("with \(\mathcal M/f^{\,n}\) in it …").
9. Section 7, tests CS-T03, CS-T09 and CS-T16.
10. Section 10, "The solution at a glance", its last sentence ("… the first line is general relativity's solution outside a round body, reached here with no field equation").
11. Section 10, step 4, the paragraph "The static constant, in the same step".
12. Section 10, step 5, the sentence "which is general relativity's solution outside a round body (Section 7), reached here with no field equation".
13. Section 10, step 6, its last line ("They come back as Einstein's equations, in section 13 below"), and step 7, "The curvature form" ("These are the relations to set beside Einstein's equations").
14. Sections 11, 12 and 13, each (in 13: the opening, each of the three views, and "The algebra behind the third view").
15. Section 14: its opening, parts 1 to 3, the observations ("The mass held static, without the correction", and the sentence "Schwarzschild's formula, as the published analyses use it, gives the conservation figures …"), and "Three places, three premises".
16. "Where this is in the paper", the rows for Sections 5, 6, 7, 9 and 13, and its closing paragraph ("The premises of general relativity this contradicts …").
17. "In Short", the first and fourth paragraphs.

**The Gemini-physics-GUT edited files** (`edited_2026-11-29\`):
18. `Curved_Space_Work_Integral_Unified (V3).txt`: §2, Layer 3 (line 127); §6 (line 223, "this equals the Schwarzschild static exterior …"); §7 (line 300, "\(R_{\mu\nu}=0\) for this exterior"); §9.2 (line 416); §10.2 (lines 575–576, and the summary table, lines 659–679, rows at 666 and 676); §12.3 (line 702, "how multi-body geometry relates to Einstein's equations"); §13.3–13.5 (lines 876–987: the status paragraph 876, the action and field equations 878–884, the semi-classical equations 889–914, §13.5's opening at 939, which is entry U-1's example, the Bianchi identity 947, the Schwarzschild recovery 954–970, general relativity's retarded account 978–987); §13.10 (lines 1069–1079, "matches the standard Schwarzschild metric").
19. `Wave-Function_Foundations_of_Forces_Singularity-Free_Gravity_and_Spacetime_Curvature_V6.md`: line 79; lines 125–131; §4, lines 135–176; §5, lines 178–207 (line 180 is entry U-1's example; the Schwarzschild recovery and Birkhoff's theorem, 194–205); lines 213–219; "Five Steps to General Relativity's Clocks and Rulers", lines 337–353; line 383.
20. `Appendix_C__GR_Calculations_by_Integrating_Spacetime_Curvature.md`: the whole document is general relativity's calculation. At its Scope (line 11) and its P2 (line 21); §1.2, line 83 (the Einstein tensor's divergence); §2 (lines 89–119); §4 (149–187); §5.3 (215–241, the Schwarzschild solution); §6 (243–271, the ADM and Komar integrals, which rest on A17 and A18: the count fixed far away, U-2's constant); §8 (313–347); §9 (349–375); §10, the table (377–388); §11 (390–408).
21. `Appendix_E__Determining_the_Shared_Metric_from_Joint_Wave_Response.md`: lines 13–25 (one shared metric \(g_{\mu\nu}\)), §6 (lines 130–139, general relativity's energy conditions).
22. `Appendix_D__Conservation_Instantaneous_Updating_and_Curvature.md`, line 65, and its V2, line 67 ("Retarded speed-\(c\) propagation is a GR comparison benchmark …").
23. `Appendix_B__Gravity_from_Wave-Weighted_Overlap_in_Curved_Space.md`: line 165 (the relation of \(\Phi\) to \(g_{\mu\nu}\)) and line 232 (the reference for the weak-field metric).
24. `README_-_Lean_4_Formal_Verification_Handoff.md`: lines 34, 115, 139, 207 ("matching the Schwarzschild exterior metric for \(r\gt2m\)"), 237 and 327.

The working files in that folder (`EDITS.md`, `R-EDIT-1*`, `RUN_EDIT-1_message*`) are edit records and briefs, not documents, and are not listed.

**The derivations** (`derivations_2026-11-29\`), each place also in its `.html` copy:
25. `D-LIGHT.md`: §0.4 (line 38); §8.1 (line 664, GR-L); §8.3, "Where the two give the same numbers" (line 670); §8.4 (lines 674–682); the law list, line 752; Appendix C, C.1 to C.4 (lines 761–767; C.2: "They are the same.").
26. `D-LAMBDA.md`: §10 (lines 634–666, P-GR at 638); §13, rows at lines 724 and 726; Appendix C, rows at lines 739–742.

---

## 9. Objections a reviewer may raise, and where each is answered

1. *"E1-b attacks something general relativity never writes: no static frame in its solution uses \(G\mathcal M/r^2\)."* That is T5.2: the solution's frames do not hold the constant anywhere outside \(L\). The constant is the derivation's (A17, A18, part 9: one number for every frame); the exterior comes out right because the solution carries the function (T5.1, T5.3), and where the solution is carried across \(L\) with the same constant, the count is not kept (T4.8). Both horns are proved.
2. *"`CountCloses` is defined so that the constant fails."* Its parts are statement 1 (the frame's unit \(f\)), the conservation of the one count in A's units (C1, C1a) and CS-P14; Q1 asks the author to confirm the reading. T3.15 shows the premise set is not vacuous: with the function it is satisfied.
3. *"There are no frames at rest inside \(L\), so nothing can be computed there."* That is general relativity's premise about its own inside (unfounded objection 4 of the session's list). T4.8 takes it as its first horn and proves it; the second horn uses frames at rest only as the file's way of calculating (CS-N03), with any ruler.
4. *"The agreement outside \(L\) confirms the field equations."* Agreement is never a result (unfounded objection 1). T5.3's premises hold no field equation, and the constant is false in the agreeing solution (T5.2).
5. *"Weyl's coordinates differ from the grid of the calculation."* T6.2 to T6.4 claim only the parting for the same two deficits and the order of the redshifts; how the rulers between two bodies are read is stated as not yet understood.
6. *"A change must move at the speed of light."* That is general relativity's premise (unfounded objection 2); T6.5 and T6.6 compute what each premise gives for the momentum of the bodies.

No obligation of the file's list CS-N01 to CS-N09 is applied by any theorem. None is reported for the list "Obligations that we are not required to follow".

---

## 10. Premise table and law list (rule 7)

| Premise or law | Label | What rests on it |
|---|---|---|
| Conservation of mass-energy and of momentum (C1, C2, C1a) | OBSERVED; the paper: "an allowed law anchored on observation" | D8; T3.7, T3.8; T6.5, T6.6 |
| Premises 1 to 8 (the author's sentences) | HINT; their mathematics as the paper's Section 3 states it | as section 1 |
| Statements 1, 2, 3, 4 of the paper's Section 4 | DERIVED (the paper) | D3, D4, D5; T3.1–T3.3 |
| CS-P14, the law with the count the frame reads | HINT, traced to P1 and P5 (the author's sentences); the file's root premise | T3.13, T3.14, T4.13, T5.3 |
| The inverse square at every strength | DERIVED in the file (CS-A21) from P1, no flux; inside D6 | T3.6, T3.9, T3.11–T3.14 only |
| Special relativity at one place | IMPORT; on the list for the author's review | statement 4; T4.3–T4.5, T4.8, T4.10, T4.11 |
| Planck's relation | OBSERVED; an anchor | statement 1 (one factor for clock and unit) |
| Newton's law far away, fixing \(G\) | OBSERVED | `Setting.G`; T6.5, T6.6 |
| The far normalization | DEFINITION | D7 |
| The curvature parts in terms of \(F\) | DEFINITION (the file's step 6 reduction; gap D2) | T5.4 |
| Einstein's A1, A15, A17, A18; Schwarzschild's assumption 2, part 9, parts 15–17, (39); Weyl's product; the force that waits for light | IMPORT, comparison only | only the statements shown false or computed |
| The flux \(\Phi_g\) of premise 1, statement 6's route, "the counted pull through every sphere" [pull = the gravitational acceleration, counted through a surface] | UNTRACED (the No-flux note) | nothing: not used |
| Premise 7's two adopted joining statements | as the paper states them | nothing: not used |

**Law list.** No law beyond the table is used. Unreviewed laws and imports that a result rests on: special relativity at one place (T4.3–T4.5, T4.8, T4.10, T4.11, and statement 4 everywhere the ruler enters). Comparison-side items are not premises of any result.

---

## Appendix C. Differences from established physics

1. **The count in a frame's law.** General relativity's derivation holds one number \(M\), defined far away (A17, A18), for every frame; here each frame's law holds the count it reads, \(\mathcal M_{\mathrm{enc}}/f\). The first with the conservation of the count is contradictory wherever there is gravity (T3.7, T3.8); the second closes it (T3.14). Bearing on it: the surface redshifts above 30 percent, where the constant in a frame's law gives \(1+z=1/(1-x/2)\) and the function gives \(1/\sqrt{1-x}\) (the file, section 14, the observations).
2. **Frames at rest inside \(L\).** The continued solution has none (T4.1); premise 7 has them, as a way to calculate. Bearing on it: anything arriving outside from inside an event horizon.
3. **The law of free motion inside \(L\).** The continued law changes the count read there (T4.3–T4.5); the one law keeps it (T4.10), and the squared speeds differ by \(2c^2(L/r-1)\) (T6.1). Bearing on it: the same observation.
4. **Several bodies.** The deficits add here; Weyl's clock rates multiply; the parting is \(q_1q_2\) (T6.2). Bearing on it: clock rates measured between two bodies.
5. **Changes.** Forces at one moment keep the momentum of the bodies (T6.5); a force that waits for light changes it at \(K(1-q)\) (T6.6). Bearing on it: the instrument observations of 6.3.

## Appendix D. Open Gaps and What Is Required to Close Each

**D1. Einstein's lines as formal objects.**
1. Gap: the identification of the constant with A1, A15, A17, A18 and part 9 is by quotation (sections 0.1, 3, 4), not a Lean object; the ADM and Komar integrals are not formalized.
2. Why it matters: it is the textual link from "a constant in a frame's law" to "Einstein's derivation".
3. Status: the lines are quoted; `schwF` carries Section 7's one constant to every \(r\gt0\); T5.2 shows the agreeing solution's frames do not hold it.
4. Required: the Komar integral of the static form, computed in Lean (PROOF-1's coordinate formulas can carry it), showing one number for every enclosing sphere and every frame.

**D2. The curvature parts.**
1. Gap: T5.4 takes the file's reductions (\(C_r=\tfrac12F''\), \(C_\theta=F'/2r\), \(K_{r\theta}=-F'/2r\), \(K_{\theta\varphi}=(1-F)/r^2\)) as definitions.
2. Why it matters: "the same four parts" rests on them.
3. Status: the file derives them in section 10, step 6, from the definition of curvature.
4. Required: the Riemann tensor of \(d\ell^2+r(\ell)^2d\Omega^2\) with \(r'=f\), and \(C_n=(1/f)\,\partial^2f/\partial\ell_n^2\), in Lean.

**D3. The inverse square at every strength (Q2).**
1. Gap: it enters D6 as part of the hypothesis.
2. Why it matters: the explicit clocks \(1-L/2r\) and \(\sqrt{1-L/r}\) use it; no contradiction does.
3. Status: derived in the file, CS-A21, from premise 1 with no flux.
4. Required: in Lean, \(\psi(r+a)+\psi(r-a)=2\psi(r)\) for continuous \(\psi\) implies \(\psi\) affine, with the shell sum of CS-A21.

**D4. Several bodies.**
1. Gap: T6.2–T6.4 take the f · dr sum and Weyl's product as stated; the reading of the rulers between two bodies is not yet understood.
2. Why it matters: a comparison at one named place.
3. Status: the exact parting for the same two deficits.
4. Required: how the rulers between two bodies are read, with the ruler, the scale and the clock of the frame of the calculation (the file, section 1.2).

**D5. Special relativity at one place.**
1. Gap: IMPORT, on the list for the author's review.
2. Why it matters: statement 4, and T4.3–T4.5, T4.8, T4.10, T4.11.
3. Status: the paper names a drafted derivation from the conservation laws.
4. Required: that derivation, reviewed.

**D6. The ruler inside \(L\) through a flux.**
1. Gap: the paper's route to \(d\ell=\lambda\,dr/\sqrt{L/r-1}\) uses "the counted pull through every sphere".
2. Why it matters: T4.10's ruler.
3. Status: T4.5 and T4.8 need no ruler; T4.11 derives \(\lambda=1\) from premise 3 and premise 8's speed \(c\,e\).
4. Required: OP-G1's agreed status for premise 1 without the flux.

**D7. The worked fall as step laws.**
1. Gap: T3.1–T3.3 use the integrated forms \(e^{I}\) and \(1+I\), not the step laws \(\gamma'=\gamma w\) and \(\gamma'=w\), and not the finite steps.
2. Why it matters: it is the file's computation written as the integral's limit.
3. Status: at the sources' strength.
4. Required: the two step laws integrated in Lean (an ODE lemma each).

**D8. The observers left inside \(L\) by the continued form.**
1. Gap: the paper's \(E_{\mathrm{local}}=mc^2\sqrt{1+e^2/k^2}\) for the observer that falls with \(e=0\) is not formalized.
2. Why it matters: it completes Section 9, statement 3.
3. Status: T4.1 and T4.2.
4. Required: a four-dimensional form of the continued solution in the variables of T4.2.

**D9. What an instrument registers when a count far away moves.**
1. Gap: T6.5 and T6.6 compute forces only.
2. Why it matters: the observations of 6.3.
3. Status: "not yet written in the paper" (the file).
4. Required: the mathematics of what a given instrument registers, from premise 6 and the light it receives.

## Files

- This contract: `reports\proofs\PROOF-2_statement_contract.md`.
- The elaborated signatures (every proof `sorry`): `Proofs\Scratch2\HiddenStaticConstant_signatures.lean`; the check's output: `Proofs\Scratch2\signatures_check.log`; the Mathlib names: `Proofs\Scratch2\names_check.lean`.
- Not touched: `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `Gemini/`, PROOF-1's module.
