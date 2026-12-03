# PROOF-2, piece 1 — Basic: the setting, the function of the frame, and what the conservation of the count requires

*Lean module `Proofs.HiddenStaticConstant.Basic` · file `Proofs\HiddenStaticConstant\Basic.lean` · certified 29 November 2026: no `sorry`, `admit`, axiom declaration or `native_decide`; every theorem rests on `propext`, `Classical.choice` and `Quot.sound` only · imports Mathlib only.*

PROOF-2 is a Lean proof, in pieces, of the error of the hidden static constant in Einstein's derivation and in Schwarzschild's solution, from the author's paper *Reconciling the Schwarzschild Solution with Conservation of Mass-Energy* and his article *Curved Space from f · dr*, draft v5.1. Its plan is the statement contract `reports/proofs/PROOF-2_statement_contract.md`. This piece holds the definitions every other piece uses, and it answers what the conservation of the count requires of the count in a frame's law of gravity.

## 1. The result on Q1, in plain words

The contract's definition D8, `CountCloses`, says: *the count in each frame's law of gravity, converted to A's units with that frame's own unit f, is the one count M*. The author did not adopt it (msg_824: "We don't get to decide. The math, and conservation laws decide"), so this piece asks what the premises give for it.

- **What D8 is** (L2.6 to L2.8). Given a frame's law of gravity, D8 is the same statement as each of these three:
  - the count in each frame's law is the count as that frame reads it, \(m(r)=M/f(r)\) (the file's CS-P14);
  - statement 2's weighing clause, \(g_{\mathrm{hold}}\,r^2/G=M/f\);
  - the force on a held probe, counted in A's units, is Newton's law with the count at every place, \(f\,g_{\mathrm{hold}}=GM/r^2\) (the content of statement 6).
- **What the premises give** (L2.9). With Newton's law far away and the clock at A's rate far away, the count in a frame's law closes *far away*: \(f(r)\,m(r)\to M\) as \(r\to\infty\).
- **Nothing more follows** (L2.10). The static constant, with its clock \(f=1-L/2r\), satisfies all of these: premise 3's clock step with statement 4's ruler, a law of gravity, the clock at A's rate far away, and Newton's law far away. It fails D8 at every place outside \(L\). So D8 is not a consequence of those premises. Neither are the conservation laws themselves (the count is one constant number), statement 1's conversion or statement 2's conversion clause, all of which the static model also meets.

**So the E1-b contradiction theorems could not be proved from these premises alone.** T3.7, T3.8, the first conjunct of T3.14, T3.15 and the headline theorem H rest on D8. No premise was added here to finish them.

**Status after PROOF-3 (29 November 2026).** The author answered this result (msg_835): "We should show that it fails as soon as the frame of reference of the object whose motion we're calculating changes and we don't update it." The sources state that update: the file's section 11, "each frame's own clock and ruler, updated by f · dr at every step", and statement 1. The piece CountFromConservation formalizes it at its label. From it, D8 is a theorem (`update_yields_countCloses`, `countCloses_iff_updated`), and T3.7, T3.8, T3.14, T3.15 and H are proved. L2.10 still holds: without the update, the premises listed here do not force D8. See `PROOF-2_CountFromConservation.md` and `PROOF-2_CountPower.md`.

**What is not yet understood (rule 10).** Before PROOF-3 it was not yet understood what fixes the count that a held frame's law of gravity holds, at every strength. PROOF-3 fixes it from the update at every step: n = 1 (`update_power_forces_one`, piece CountPower), and one observation would fix it on its own (`redshift_fixes_power`). What is not yet understood is how the update itself follows from the conservation laws: with the premises listed here they do not force it (L2.10). In the form of the file's CS-A21 the question is the power \(n\) in \(g_{\mathrm{hold}}=GM/(f^{\,n}r^2)\). The file states "Premise 1 and the addition fix the dependence on r whichever mass a frame puts into its law: with \(\mathcal M/f^{\,n}\) in it, the same steps give \(f^{\,n+1}=1-(n+1)L/2r\). What fixes \(n=1\) is that the mass in a frame's law is the mass the frame reads: the function of the frame of section 11." Here is what is on file about it:
- The paper reaches \(n=1\) through premise 1 in its flux form. Its Section 3, line 688, says the two conservation laws alone do not fix it: "a pull of \(4\pi G\mathcal M_{\mathrm{enc}}A(r)\) through the sphere of radius \(r\), unchanging in time with \(A(\infty)=1\), keeps both laws for every \(A\), and premise 1 says \(A=1\)". [pull = the gravitational acceleration, counted in A's units, through a surface.] That flux form is UNTRACED under the No-flux note until OP-G1 agrees what premise 1 gives without it. L2.10 is that sentence proved with no flux: for the static constant, \(A(r)=f(r)=1-L/2r\).
- The file states \(n=1\) as its root premise, CS-P14. Its argument (CS-A14 (c)) is: "Of all the laws \(g_{\mathrm{hold}}=G\mathcal M_{\mathrm{enc}}/(f^{\,n}r^2)\), this one, \(n=1\), is the only one that a frame can write with its own readings alone." That argument rests on premise 7 (what each frame reads is real for it), not on the conservation laws.
- The observations on file that bear on \(n\) are the surface lines at high redshift. The file sets \(1+z=1/(1-x/2)\) (\(n=0\)) and \(1/\sqrt{1-x}\) (\(n=1\)) beside them, and reports that "the conservation figure is closer to it than the static one". They act as a constraint on \(n\).

**This weakens nothing that a document derives.** Neither document derives D8 from the conservation laws: the file lists CS-P14 as an input, and the paper's route runs through the flux. The comparison side's own constant, one count defined far away for every frame (Einstein's A17 and A18), is not derived from the conservation laws either (the file's CS-N04). So the burden stays on that premise of general relativity. And Schwarzschild's own exterior has \(n=1\): its frames held at rest have \(g_{\mathrm{hold}}=G(M/N)/r^2\) (piece 6, T5.1).

## 2. What else the piece proves

**The definitions** (D1 to D12). The count `Setting.M` is the complete count. It is the mass equivalent of every energy inside the closed surface, each counted once: the rest energies, the kinetic energies, and every source of potential energy, gravitational, electric or other, the binding of a bound arrangement included. Sources: the paper's Section 4, "Anything as a point mass"; the file's CS-A22, \(\mathcal M=(E_1+E_2+U_{12})/c^2\). The definitions:
- `Setting.L` is \(L=2GM/c^2\).
- `toA` is statement 1: \(E\mapsto f\,E\).
- `countRead` is statement 2 by conversion: \(M/f\).
- `ClockStep` is premise 3's clock step with statement 4's ruler: \(f'=g_{\mathrm{hold}}/c^2\).
- `LawOfGravity` is \(g_{\mathrm{hold}}=G\,m/r^2\), with the count \(m\) the law holds left open.
- `FarNormalized` is \(f\to1\) far away.
- `CountCloses` is D8.
- `staticConstant` is one number for every frame.
- `staticClock` is \(1-L/2r\); `fdrClock` is \(\sqrt{1-L/r}\).
- `NewtonFarAway` (D12) is \(g_{\mathrm{hold}}r^2\to GM\).

**The lemmas** (L2.1 to L2.5).
- `L_pos`: \(L\gt0\).
- `toA_countRead`: \(f\cdot(M/f)=M\), statement 2 read back.
- `clockStep_of_logStep`: D5 follows from the clock step written as \(d\ln f/dr=(g/c^2)(1/f)\).
- `count_fixes_clock_ratio`: \(\gamma_1f_1=\gamma_2f_2\Rightarrow f_2/f_1=\gamma_1/\gamma_2\).
- `eqOn_of_hasDerivAt_of_tendsto`: two functions with the same derivative on \((a,\infty)\) and the same far limit are equal there.

**The derivatives used by other pieces.**
- `hasDerivAt_one_sub_div`: \((1-L/r)'=L/r^2\).
- `hasDerivAt_staticClock`: \((1-L/2r)'=GM/(c^2r^2)\).
- `tendsto_staticClock`.

**The Q1 theorems.**
- `countCloses_iff_law_holds_countRead` (L2.6)
- `countCloses_iff_weighing` (L2.7)
- `countCloses_iff_counted_force_newton` (L2.8)
- `count_closes_far_away` (L2.9)
- `countCloses_not_forced` (L2.10)

## 3. The premises, at their labels

- **The conservation of mass-energy** (the paper's Section 2; the paper's label: "The base of the paper; an allowed law anchored on observation"; OBSERVED). It enters as the one constant count `Setting.M`, the complete count.
- **Premise 3** (PREMISES of the paper; HINT, the author's sentence). Its mathematics, \(d\ln f=g\,d\ell/c^2\), is inside `ClockStep`.
- **Statement 4**, the ruler \(d\ell=dr/f\) (DERIVED in the paper, with special relativity at one place: IMPORT, on the list for the author's review). It is inside `ClockStep`.
- **Statements 1 and 2**, the conversion (DERIVED). They are the definitions `toA` and `countRead`.
- **Newton's law far away**, which fixes \(G\) (OBSERVED). It is `NewtonFarAway`, used in L2.9 and L2.10.
- **The far normalization** (DEFINITION). It is `FarNormalized`.
- **The file's CS-P14**, that the law holds the count the frame reads (the file: "Root physical premise of this derivation"; the paper: "A step of this section: premise 1 read in the held frame's own units"). It is *not* assumed here. L2.6 shows that it is D8.

## 4. What the piece does not show

- It does not derive D8 or CS-P14, and it does not refute them. It shows that the premises listed do not decide them.
- It does not use the inverse square at every strength (CS-A21). The author asked for it (msg_823), and PROOF-3's piece InverseSquare proves it from premise 1 with no flux (`inverse_square_from_premise1`).
- It says nothing about several bodies or about the inside of \(L\). Those are pieces 5 and 7.

## 5. Reproduce

```
cd ~/lean\gemini
lake build Proofs.HiddenStaticConstant.Basic
```
Lean toolchain `leanprover/lean4:v4.37.0-rc1`, Mathlib `v4.37.0-rc1` (the project's `lakefile.toml`). The log is `reports/proofs/logs/PROOF-2_Basic_build.log`. The last lines of the module print the axioms of every theorem.
