# PROOF-3 — InverseSquare: the inverse square at every distance, from premise 1, with no flux

*Lean module `Proofs.HiddenStaticConstant.InverseSquare` · file `Proofs\HiddenStaticConstant\InverseSquare.lean` · certified 29 November 2026: no `sorry`, `admit`, axiom declaration or `native_decide`; every theorem rests on `propext`, `Classical.choice` and `Quot.sound` only · imports Mathlib and `Proofs.HiddenStaticConstant.Basic`.*

This is a piece of the Lean proof of the error of the hidden static constant, from the author's paper *Reconciling the Schwarzschild Solution with Conservation of Mass-Energy* and his article *Curved Space from f · dr*, draft v5.1. The author, 29 November 2026 (msg_823), on the inverse square from premise 1: "let's do this next." The piece formalizes the article's appendix CS-A21, "The inverse square at every strength, from premise 1": the round shell read backwards, with no flux.

## 1. What it proves

The dependence on distance of each point mass's term is left open, as \(k(s)\), with \(D(s)=\int_s^\infty k\). The counts are complete counts: a shell's count holds every energy of its pieces, their binding included, each once.

- **`shell_ring_sum` (CS-A21, point 3).** A thin round shell of radius \(a\), its count spread evenly over the sphere, adds up its pieces at the distance \(r\) from the centre, for \(a\ne r\): \(\tfrac12\int_0^\pi D(s(\theta))\sin\theta\,d\theta=\frac1{2ar}\int_{|r-a|}^{r+a}D(s)\,s\,ds\), with \(s(\theta)=\sqrt{r^2+a^2-2ar\cos\theta}\) (`ringDist`).
- **`affine_of_shell_mean` (CS-A21, point 4).** Suppose a function \(\psi\) with no jumps on \((0,\infty)\) has, for every interval \((r-a,r+a)\) inside \((0,\infty)\), \(\int_{r-a}^{r+a}\psi=2a\,\psi(r)\). Then \(\psi\) is a straight line, \(\psi(s)=\alpha+\beta s\).
- **`inverse_square_from_premise1` (CS-A21, points 2 to 4).** Premise 1 for a round content: the shell's term at \(r\) outside it is that of a point at its centre, \(D(r)\), for every radius \(a\lt r\). With Newton's law far away, \(s\,D(s)\to1\), it follows that \(D(s)=1/s\) at every distance.
- **`inverse_square_law`.** With \(D'=-k\): \(k(s)=1/s^2\) at every distance.
- **At the centre of a round body:**
  - `shell_kernel`: with the inverse square, a thin shell's term is \(1/\max(a,r)\). Outside, it is that of a point; inside, it is the same at every place, so there is no gravitational acceleration inside an empty shell.
  - `bodyDeficit_split`: for a round body made of shells with count \(\mu(a)\,da\), the grid sum at \(r\) is \(\frac1r\int_0^r\mu+\int_r^R\mu(a)/a\,da\).
  - `bodyDeficit_bounded`: with a bounded density, \(0\le\mu(a)\le K a^2\), the sum lies between 0 and \(KR^2/2\) at every \(0\lt r\le R\). A point of the same count has \(M/r\), which has no bound.
  - `bodyDeficit_hasDerivAt` and `bodyForce_bound`: the gravitational acceleration at \(r\) is \(m(r)/r^2\), with \(m(r)=\int_0^r\mu\) the count inside \(r\) alone. It lies between 0 and \(Kr/3\), and it goes to zero at the centre.

Helpers: `ringDist_continuous`, `ring_sq_lower`, `ring_sq_upper`.

## 2. The premises, at their labels

- **Premise 1 for a round content** (PREMISES of the paper; HINT, the author's sentence "The gravitational force between two Gaussian surfaces is time invariant"). Read as in the file's CS-P03: "the gravitational force on a body outside does not change when the content changes its radius". It is the hypothesis `hshell`, at the level of the shell's term in the clock. The step from the force to the clock is integration from far away (Basic, L2.5).
- **The addition of the pieces** (the file's CS-P14 without its inverse square, an input of the derivation). Each point mass adds a term with one dependence \(k\) on distance, the same for every point mass, place and strength, and the terms add. It enters through the shell's ring sum. It holds for every power \(n\) of the clock rate in a frame's law: the shell enters the additive quantity \(1-f^{n+1}\) through \(D\) alone. The file: "Premise 1 and the addition fix the dependence on r whichever mass a frame puts into its law".
- **The grid of the frame of the calculation**, for the distances of the shell's pieces (the file's CS-P15: derived for one point mass, carried over for several; where it is carried over, the paper's premise table labels it UNTRACED, Section 4).
- **Newton's law far away**, which fixes \(G\) (OBSERVED). It is the hypothesis \(s\,D(s)\to1\).
- **\(D\) has no jumps** (the file: "\(D\) is an integral, so \(\psi\) has none"). It is the hypothesis `ContinuousOn D`.
- **For the centre:** the grid sum with given counts (the paper's statement 7). The paper's Section 10 derives the centre "to first order in G". No flux is used anywhere.

## 3. What it does not show, and the hint about r = 0

- It does not derive the addition of the pieces or the grid (CS-P14 without its inverse square, and CS-P15). They remain inputs, as the file says: "What remains an input: CS-P14 without its inverse square, and CS-P15."
- It does not fix the power \(n\). That is the piece CountPower.

**The author's hint, 29 November 2026 (msg_823, a HINT): "The inverse square law is needed to prevent a singularity at r=0."**

The sources derive, and this piece proves at that strength, that the inverse square keeps the gravitational acceleration finite at the centre of a round body with a bounded density. With the inverse square, each shell farther out than \(r\) gives nothing at \(r\) (`shell_kernel`). So the acceleration at \(r\) is set by the count inside \(r\) alone. It is at most \(Kr/3\), and the grid sum stays below \(KR^2/2\), where a point would have no bound. The paper's words are "each shell of the wave farther out pulls B equally in every direction, and those pulls cancel" [pull = the gravitational force on the probe B], and "for a squared wave bounded near the centre the pull is of order d" [pull = the gravitational force on the probe].

What is not yet understood is whether the inverse square is needed for this. The sources do not show that another law \(k\) would give a singularity at \(r=0\), and by symmetry the acceleration at the exact centre is zero for any law. Nor is the exact clock at the centre of a round body formalized here: with the frame of the calculation updated sphere by sphere (the paper's Section 17, \(f(0)=(1-5L/4R)^{3/5}\) for an even spread), it is not this grid sum.

## 4. Reproduce

```
cd ~/lean\gemini
lake build Proofs.HiddenStaticConstant.InverseSquare
```
The log is `reports/proofs/logs/PROOF-2_InverseSquare_build.log`.
