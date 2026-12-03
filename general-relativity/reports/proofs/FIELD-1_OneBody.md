# FIELD-1, piece 1 — OneBody: one body at rest, outside L

*Lean module `Proofs.FieldEquations.OneBody` · file `Proofs\FieldEquations\OneBody.lean` · certified 29 November 2026: no `sorry`, `admit`, axiom declaration or `native_decide`; every theorem (39) rests on `propext`, `Classical.choice` and `Quot.sound` only · imports Mathlib, PROOF-1's `Proofs.ConservationDoesNotImplyEinstein` (the standard coordinate definitions `pd`, `christoffel`, `riemann`, `ricci`), PROOF-2's `Basic`, `FunctionPutBack` and `AgreementIsNotConfirmation`, and PROOF-3's `CountFromConservation`, `CountPower` and `InverseSquare`.*

FIELD-1 derives and proves in Lean the green lines of section 13 of the author's draft *Curved Space from f · dr*, v5.1, "Einstein's equations, corrected": what the f · dr derivation puts in the place of Einstein's field equations. This piece covers one body at rest, outside \(L\). The draft's lines:

- 17 (grey): \(F=f^2=1-\frac Lr,\qquad d\ell=\frac{dr}{f}\)
- 18+: "\(NB=1\) from equating the two integrals of f · dr: the fall toward the body and the push in empty space (Section 4, statement 4)."
- 19+: "\(L=2G\mathcal M_{\mathrm{enc}}/c^2\), with \(\mathcal M_{\mathrm{enc}}\) the complete count; the frame held at \(r\) reads it as \(\mathcal M_{\mathrm{enc}}/f\) (Section 4, statement 2)."
- 9+: \(F(r_2)-F(r_1)=\frac{2}{\mu c^2}\int_{r_1}^{r_2}\frac{G\mathcal M_{\mathrm{enc}}\,\mu}{r^2}\,dr\ \Longrightarrow\ F=1-\frac Lr\)
- 10+: "Around one point mass the clocks and rulers of f · dr satisfy \(R_{\mu\nu}=0\): a result there, not the start (Section 6, 9b)."

The count \(M\) (`Setting.M`) is the complete count throughout: every energy inside the closed surface, every source of potential energy included, each once (the author, msg_826).

## The author's setup, in his words

The method (the draft's Section 4, quoted in its section 10, step 1): "Figure out the integral of f dot dr." "Figure out how much energy is gained. Get the mass equivalent and divide it by the mass." "The curvature between the two points will be the same as the ratio in (2) above."

- Premise 3: "The only way for the force to be invariant is for general relativity to curve space. Any potential energy (gravitational potential, electrostatic potential) must curve space so that when the potential energy is released, the curvature changes to nullify the increase in kinetic energy."
- Premise 4: "For any frames that don't require an observer at rest in the frame to move to, then there is no redshift and we can keep the same clocks, rulers and mass."
- Premise 5: "If a force is required, the redshift/clocks/rulers/mass can be calculated using conservation laws."
- msg_835: "We should show that it fails as soon as the frame of reference of the object whose motion we're calculating changes and we don't update it."

Ruling IDs were not supplied; the locators are the draft's section and line numbers.

## 1. What it proves

**The curvature of round clocks and rulers, from the standard definitions (mathematics, no field equation).**
- **OB-1 `ricci_round`.** For any clock \(N(r)\) and radial ruler \(B(r)\), \(d\ell=B\,dr\), the metric \(ds^2=-c^2N^2dt^2+B^2dr^2+r^2d\theta^2+r^2\sin^2\theta\,d\varphi^2\) has, from PROOF-1's coordinate definitions, \(R_{00}=c^2N^2(C_r+2C_\theta)\), \(R_{11}=B^2(2K_{r\theta}-C_r)\), \(R_{22}=r^2(K_{\theta r}+K_{\theta\varphi}-C_\theta)\), \(R_{33}=r^2\sin^2\theta\,(K_{\varphi r}+K_{\varphi\theta}-C_\varphi)\), and every other component zero. The curvatures are the draft's own, section 13, "One round body, line by line": \(C_r=(1/N)\,d^2N/d\ell^2\), \(C_\theta=N_r/(NrB^2)\), \(K_{r\theta}=B_r/(rB^3)\), \(K_{\theta\varphi}=(1-1/B^2)/r^2\) (definitions `Cr`, `Cth`, `Krth`, `Kthph`). The region is \(r>r_0\ge0\), \(0<\theta<\pi\). Helpers: `pd_of_hasFDerivAt`, `pd_sep`, `roundMetric_sep`, `hasDerivAt_mP`, `hasDerivAt_mQ`, `isOpen_region`, `pd_roundMetric`, `metricInv_round`, `hasDerivAt_gP`, `hasDerivAt_gQ`, `christoffel_round` (all 64 Christoffel symbols), `region_facts`, `christoffel_round_region`, `pd_christoffel_round`.

**The ruler, from the two integrals of f · dr (section 10, step 3; CS-A19).**
- **OB-2 `log_ratio_eq_integral`.** Step 1: if gravity, or a force in empty space, does work on the body's energy as it is at that moment, \(dm=m\,k\,ds\) with \(m\) that energy over \(c^2\), then \(\ln(m_b/m_a)=\int_a^bk\).
- **OB-3 `same_work_same_ratio`.** The two integrals of f · dr are equal: the fall toward the body and the push in empty space, with the same work per unit of the current energy at each step and the same start, give the same ratio \(\gamma\).
- **OB-4 `ruler_from_two_integrals`.** At one event (CS-A19): the count \(e=\gamma f=1\) of a body let go at rest far away gives \(\gamma=1/f\) and \(v^2=c^2(1-f^2)\). Special relativity at one place between the held frame and the falling frame, which keeps A's ruler (premise 4), gives the held radial ruler \(B=\gamma\). So \(B=1/f\): \(d\ell=dr/f\), and \(NB=1\) with \(N=f\). This holds whatever the frame's law of gravity is.
- **OB-5 `clockStep_of_ruler`.** Premise 3's clock step \(d\ln f=g_{\mathrm{hold}}\,d\ell/c^2\) on that ruler is PROOF-2's `ClockStep`, \(df/dr=g_{\mathrm{hold}}/c^2\).

**The clock, and L.**
- **OB-0 `law_from_premise1`.** The inverse square in a frame's law comes from premise 1 with no flux (PROOF-3's `inverse_square_law`, CS-A21). A law written as \(g_{\mathrm{hold}}=G\,m\,k(r)\), with the dependence on distance \(k\) left open, is \(G\,m/r^2\).
- **OB-6 `oneBody_clock`.** Outside \(L\), the steps give \(F=f^2=1-L/r\), \(B=1/f\) and \(fB=1\), and the count in the frame's law is \(\mathcal M_{\mathrm{enc}}/f\), the count as the frame reads it. The steps are: the count \(\gamma f=1\); special relativity at one place; premise 3's clock step on the held ruler; a frame's law of gravity holding a count \(m\); the update at every step (PROOF-3's `UpdatedEveryStep`); the clock at A's rate far away; Newton's law far away. The count in the law is fixed by PROOF-3's `update_yields_countCloses` with PROOF-2's L2.6, and \(F\) then by PROOF-2's T3.13.
- **OB-7 `oneBody_power_update`.** For the law holding \(\mathcal M_{\mathrm{enc}}/f^{\,n}\): the update at every step forces \(n=1\) wherever a frame needs a force (PROOF-3's `update_power_forces_one`), and then \(F=1-L/r\). For every \(n\) the same steps give \(f^{\,n+1}=1-(n+1)L/(2r)\) (PROOF-3's `power_law_clock`).
- **OB-8 `L_fixed_by_newton_far`.** If \(f^2=1-L'/r\) with the clock step, then \(L'=2G\mathcal M_{\mathrm{enc}}/c^2\), with \(\mathcal M_{\mathrm{enc}}\) the count that Newton's law far away reads. That count is the complete count; piece 3's SB-9 shows the potential energy's entry in it once.

**\(R_{\mu\nu}=0\), as a result.**
- **OB-9 `fdr_curvatures`.** For \(N=f=\sqrt{1-L/r}\), \(B=1/f\): \(C_r=-L/r^3\), \(C_\theta=+L/(2r^3)\), \(K_{r\theta}=-L/(2r^3)\), \(K_{\theta\varphi}=+L/r^3\): the draft's boxed values of section 10, step 6. Helpers: `fdrClock_pos`, `fdrClock_sq`, `hasDerivAt_fdrN`, `hasDerivAt_fdrN'`, `hasDerivAt_fdrB`, `hasDerivAt_fdrB'`, `fdr_roundData`.
- **OB-10 `fdr_ricci_zero`.** Every component of \(R_{\mu\nu}\) of those clocks and rulers is zero for \(r>L\), computed from PROOF-1's definitions.
- **OB-11 `oneBody_ricci_zero`.** The clocks and rulers that OB-6 derives are those (`derived_clock_eq`), and they satisfy \(R_{\mu\nu}=0\). No field equation was used to obtain them.

**Every clock with the ruler \(B=1/f\), and every power \(n\).**
- **OB-12 `ricci_ruler_one`.** With \(F=f^2\): \(R_{00}=c^2F(F''/2+F'/r)\), \(R_{11}=-(F''/2+F'/r)/F\), \(R_{22}=1-F-rF'\), \(R_{33}=\sin^2\theta\,(1-F-rF')\). Helper: `roundData_ruler`.
- **OB-13 `ricci00_every_power`.** For the law holding \(\mathcal M_{\mathrm{enc}}/f^{\,n}\), with the clock step and \(B=1/f\): \(R_{00}=(1-n)\,c^2(G\mathcal M_{\mathrm{enc}}/c^2)^2f^2/(f^{2n}r^4)\). It is zero exactly when \(n=1\). Helpers: `natCast_mul_pow_pred`, `hasDerivAt_powF1`.

## 2. What holds for every n (msg_811: "it's acceptable to show that the math holds with any value of k or f(k). a scalar or function.")

- The ruler \(d\ell=dr/f\), \(NB=1\) (OB-4) holds for every law: it comes from the count and special relativity at one event.
- The inverse square (OB-0) holds for every law: PROOF-3's InverseSquare, "whichever power n of the clock rate a frame's law carries".
- The clock: \(f^{\,n+1}=1-(n+1)L/(2r)\) for every \(n\) (OB-7, PROOF-3).
- \(R_{00}\) of the resulting clocks and rulers is \((1-n)\) times a positive number (OB-13). General relativity's empty-space equation \(R_{00}=0\), on the comparison side, holds for the law with the count the frame reads, \(n=1\), and for no other power. The static constant \(n=0\) gives \(f=1-L/2r\), and its \(R_{00}\ne0\).
- Which \(n\): the update at every step forces \(n=1\) (`update_power_forces_one`). **The conservation laws with the other premises formalized here alone do not force it** (PROOF-2's L2.10, `countCloses_not_forced`). The update is the documents' own input, at its label below.

## 3. Where it agrees with general relativity, and why that is not a confirmation

For one body at rest outside \(L\) the numbers agree: the same clock \(F=1-L/r\), the same ruler \(d\ell=dr/f\), the same four parts of the curvature, \(R_{\mu\nu}=0\).

- **General relativity's premise this touches.** The clocks and rulers around a body are fixed by its field equations (A9): \(NB=1\) from two of the field equations, and \(F=1+C/r\) with one constant \(M\) fixed far away for every frame (A17, A18).
- **What stands in its place here.** \(NB=1\) comes from the count and special relativity at one event (OB-4). \(F=1-L/r\) comes from the clock step with the count each frame reads, through the update (OB-6, OB-7). \(R_{\mu\nu}=0\) is a property of the result (OB-10, OB-11).
- **Why the agreement is no confirmation.** Schwarzschild's own solution already carries the function. In it the frame held at \(r\) has \(g_{\mathrm{hold}}=G(M/N)/r^2\): Newton's law with the count that frame reads (PROOF-2's T5.1, `schwarzschild_holding_acceleration_carries_function`). Its frames do not hold the static constant (T5.2). The solution satisfies the f · dr premises, with no field equation among them (T5.3, `exterior_agreement_is_the_function`). OB-13 shows the same thing from the other side: general relativity's empty-space equation (IMPORT, comparison side) holds for \(n=1\) alone, so the exterior solution it gives is the law with the count each frame reads. It fixes nothing here: \(n=1\) comes from the update (OB-7).
- **What could decide between the routes here.** Nothing measured around one body at rest outside \(L\): both give the same numbers. The burden stays on general relativity's premise that its field equations produce these clocks and rulers. The two routes part for several bodies (piece 3), when the count moves (piece 4), and across \(L\) (piece 5).

## 4. The premises, at their labels

| Input | Where | Label |
|---|---|---|
| Conservation of the count, \(dE_{\mathrm{enc}}/dt=0\), in the count \(\gamma f=e\) | `hcount` in OB-4, OB-6 | the paper's premises 1 to 3 (HINT as the author's sentences; the mathematics is the draft's CS-P05, derived there from CS-P03 and CS-P04) |
| Premise 3's clock step \(d\ln f=g_{\mathrm{hold}}d\ell/c^2\) | `hlog` in OB-5, OB-6 | as above |
| Special relativity at one place: \(\gamma^2(1-v^2/c^2)=1\), rod contraction \(B=\gamma\) | `hγv`, `hSR` | IMPORT (CS-P11), on the law list |
| Premise 4: the falling frame keeps A's ruler | in `hSR` | HINT (the draft's CS-P06, derived there) |
| A frame's law of gravity holding a count \(m\), \(G\,m/r^2\) | `hlaw` | CS-P14 (root input of the derivation); its inverse square DERIVED from premise 1 (OB-0, PROOF-3) |
| The update at every step applied to the count in the law | `hupd` (PROOF-3's `UpdatedEveryStep`) | the draft's section 11 and CS-P14; statement 1 DERIVED in the paper; msg_835 HINT. Not forced by the conservation laws with the other premises alone (`countCloses_not_forced`) |
| The clock at A's rate far away | `hfar` | DEFINITION (CS-P16) |
| Newton's law far away, which fixes \(G\) | `hN` | OBSERVED (CS-P13) |
| The curvature tensors | PROOF-1's definitions | mathematics |

**Law list (rule 7).**
- Special relativity at one place: IMPORT, for the author's review.
- Newton's law far away: OBSERVED, a calibration.
- The update applied to the count in a frame's law (CS-P14): a root input of the derivation, with the rule 7 label HINT, traced to premises 1 and 5 (the author's sentences), as PROOF-2's statement contract labels CS-P14 (I4). PROOF-3 formalizes it at that label. It is not derived here from the three objects.
- No flux is used anywhere: OB-0 takes the inverse square from premise 1 for a round shell.
- **Unreviewed laws and imports this piece rests on:** special relativity at one place (IMPORT); the update premise (CS-P14, input).

**Hypotheses with open status carried:** none. The update premise replaced the open \(n=1\) hypothesis once PROOF-3 was certified (`update_power_forces_one`).

## 5. What it does not show, and the open gaps

- **Gap 1. The update premise from the three objects.**
  1. Exact gap: OB-6 and OB-7 take the update at every step as an input (CS-P14). The conservation laws with the other formalized premises do not force it (L2.10).
  2. Why it matters: it fixes \(n=1\), and with it \(F=1-L/r\) rather than \(f^{\,n+1}=1-(n+1)L/2r\).
  3. Current status: it is the documents' own premise, formalized by PROOF-3 at its label. For every \(n\), OB-7 and OB-13 give the exact consequences.
  4. To close it: a derivation of "the count in a frame's law is updated as every reading of that frame is" from Geometry, Granularity and Collapse. Alternatively, an observation that fixes \(n\): PROOF-3's `redshift_fixes_power`, a surface line of one compact round body with \(L/R\) measured without general relativity.
- **Gap 2. Special relativity at one place is imported.** OB-4 uses it for the ruler, as the draft does (CS-P11). To close it: derive the contraction between two passing frames from the three objects.
- **Scope.** The region is outside \(L\) (\(r>L\)); at \(L\) and beyond, piece 5 applies. The orbits and the paths of light are not derived in the draft (its section 18).

## 6. Reproduce

```
cd ~/lean\gemini
lake build Proofs.FieldEquations.OneBody
```
Result: "Build completed successfully". The module prints 39 `#print axioms` lines, one per theorem, each `[propext, Classical.choice, Quot.sound]`. The warnings are linter notes only.
