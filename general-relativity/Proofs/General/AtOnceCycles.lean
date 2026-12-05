import Mathlib
import Proofs.General.AtOnce
import Proofs.Math.GL1_Fourier
import Proofs.Math.GL2_Curves
import Proofs.Math.GL3_Periodic
import Proofs.Math.GL5_Kernels

/-!
# General/AtOnceCycles: the time, the cycle and the instrument, in the general case

Module `Proofs.General.AtOnceCycles` (Document 5, "Conservation Requires That Changes Are
Instantaneous", folder `doc5`; 4 December 2026). Imports Mathlib and `Proofs.General.AtOnce`
(`coupling_eq_mixed_deriv`, `shift_identity`), and, since LEAN-W5 (4 December 2026), the four files of
pure mathematics `Proofs.Math.GL1_Fourier`, `Proofs.Math.GL2_Curves`, `Proofs.Math.GL3_Periodic`,
`Proofs.Math.GL5_Kernels` (proved by Codex from statements frozen by the controller,
`reviews\MATH_FOR_CODEX_1.md`; verified by the controller). No existing file is changed.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The derivation: `GR-Dec 3\doc5\derive\ATONCE_SUPPLEMENT.md`, sections 3 and 7, as corrected by its
independent check `GR-Dec 3\reviews\CHECK-ATONCE2.md` (C-11, C-12: R2's "if" and the holder's
opposite rate; C-23: GL-4 is false without the hypothesis that each part's own energy returns; C-4
to C-6: M4's classes). The names are those the builder registered in `doc5\stubs_add.json`;
GL-8 is the momentum line the page needed (`reviews\BUILD-DOC5_HANDBACK.md`, decision 3).

## The claims proved here

* **`cycle_amount_eq_mismatch_work`** (GL-4: Theorems M1 and M2). For every law of what acts and
  every motion held by an agent over an interval at whose ends the arrangement and each part's own
  energy are as they were, the agent takes up `Γ = ∫ Σ_a F_a · v_a`, which is the work of the
  mismatch `∫ Σ_a w_a · v_a`; under the at-once law (every mismatch zero) `Γ = 0`.
* **`instant_self_response_machine`** (GL-6: M4 (a)). A response matrix of blocks, Hermitian, with
  every part's own block zero (R′) and some block not zero, has a cycle amplitude `X` with
  `X^H A X > 0`, and one with `X^H A X < 0`.
* **`own_loss_small_cycles_lose`** (GL-6: M4 (c), the class of countermodels). A Hermitian response
  matrix of blocks whose own blocks are `−γ_a` times the identity with `γ_a` above the sum of the
  norms of the other blocks of its row has `X^H A X < 0` for every `X ≠ 0`.
* **`instrument_registers_at_once`** (GL-7: R1 and the first step of R2, with C-11 and C-12).
  Under the at-once law, what acts on each part of an instrument changes at the moment `T₀` of a
  change of a distant body at the rate `−Σ_b H_ab u_b` (`H = D²𝒰`), the holder's force at the
  opposite rate, and two parts acted on unequally per unit of each part's energy are acted on
  unequally at every moment of an interval just after `T₀`.
* **`momentum_rate_eq_mismatch_sum`** (GL-8: the momentum line of L2). The total momentum changes
  at the sum of what acts, which is the sum of the mismatches (the common shift leaves `𝒰` as it
  was), and it is the same at every moment when every mismatch is zero.
* **`momentum_same_on_interval`** (GL-8 (iii) between changes). On an interval of moments on which
  the hypotheses hold and every mismatch is zero, the total momentum is the same at every moment of
  it; no hypothesis is asked outside the interval.
* **`momentum_every_time_local_balance`** (GL-1: Theorem T (a); LEAN-W5). For an exchange of bounded
  duration with continuous worldlines, in every finite dimension: (E_w) for an open set of `w` ⟺ the
  local balance ⟺ (E_w) for every `w`.
* **`local_balance_no_exchange`** (GL-2: Theorem T (b); LEAN-W5). Where the local balance holds near
  a part's worldline, with two or more distance coordinates, that part's `K_a` and `ė_a` are zero at
  every moment (SA-5: velocity zero, own momentum zero).
* **`periodic_every_time_no_momentum_exchange`** (GL-3, the momentum half of Theorem T (c), SA-5
  alone; LEAN-W5) and **`periodic_every_time_no_exchange`** (GL-3, T (c) whole, with C-2's hypothesis
  of a fixed rest amount for each part named, `hrest`). For periodic motions at distinct places, two
  or more distance coordinates, (E_w) on an open set of `w`: `K ≡ 0`; and, with `hrest`, `ė ≡ 0`.
* **`causal_response_cycle`** (GL-5: Theorem M3, with M4 (a) completed; LEAN-W5). Under every delayed
  law with a linear response whose kernels are finite sums of derivatives of finite measures with
  integrable densities: `Γ(ε)/ε² → π Re(X^H A(Ω) X)`; the cross kernels of `A ≡ 0` are zero; where
  some cross kernel is not zero, some small cycle changes the amount by a nonzero `Γ` of one sign
  every period; with each part's own block of `A(Ω)` zero and `A(Ω) ≠ 0`, some small cycle has
  `Γ > 0`.

`re_inner_self_eq`, `workForm`, `sum_single_single`, `workForm_two`, `norm_block_le`,
`ne_zero_after_of_deriv` are steps inside them (a definition and lemmas of mathematics); so are, since
LEAN-W5, the definitions `RidgeBalance`, `LocalBalance`, `cycleMotion`, `cycleVelocity`, `cycleWork`,
`responseMatrix` and the steps `balance_near_one_part`, `hasDerivAt_cycleMotion`, `kernelFT_neg`,
`continuous_kernelFT`, `hermPart_apply`, `conj_hermPart_apply`, `kernel_zero_of_FT_zero`.

## What this module does not show

The four statements below were stopped by LEAN-W2 for want of their mathematics in the Lean library.
That mathematics is now in `Proofs/Math/` (`reviews\MATH_FOR_CODEX_1.md`), and LEAN-W5 wrote all four
(above). What LEAN-W2 wrote of each, kept as the record of what blocked it then:

* **GL-1 `momentum_every_time_local_balance` (Theorem T (a)): stopped by LEAN-W2, written by LEAN-W5.**
  LEAN-W2: its proof needs
  (Step 2) the derivatives in `w` of `w ↦ Σ_a ∫ φ(t − ⟪w, x_a t⟫)(K_a t − ė_a t • w) dt` of every
  order at `w = 0`, under the integral, and (Step 3) the density of the polynomials in the space of
  continuously differentiable functions on a compact set in the norm of the first derivatives, so
  that a distribution of order one and compact support that is zero on every polynomial is zero.
  The Lean library (Mathlib) states the density of polynomials for the norm of the values
  (Stone–Weierstrass, `polynomialFunctions.topologicalClosure`) but not for the norm of the first
  derivatives, and has no distributions of finite order. Neither was written in this run. (The route
  LEAN-W5 used avoids both: GL1.A, GL1.B, through the Fourier transform on the dual.)
* **GL-2 `local_balance_no_exchange` (Theorem T (b)): stopped by LEAN-W2, written by LEAN-W5.**
  LEAN-W2: its proof needs the two test
  functions `Ψ₁ = θ(t)(x_j − x_{a,j}(t))η(|x − x_a(t)|²)` and `Ψ₂ = θ(t)η(|x − x_a(t)|²)` built around
  a continuously differentiable worldline, the reduction of the local balance to one part when the
  other parts stay at a positive distance on the support of `θ`, and the lemma that `∫ K θ′ = 0`
  for every test function `θ` makes `K` constant (du Bois-Reymond). None of these is on file; the
  algebra of Step 4 (`K_i v_j = ė δ_ij` in two or more distance coordinates gives `ė = 0` and
  `K = 0` or `v = 0`) is short, but without the test functions it would not carry T (b).
* **GL-3 `periodic_every_time_no_exchange` (Theorem T (c)): stopped by LEAN-W2, written by LEAN-W5.**
  LEAN-W2: its proof needs the
  Fourier coefficients of periodic measures on space-time, the analyticity of the Fourier transform
  of a measure of compact support with the identity theorem, the Newtonian kernel (a distribution
  of compact support whose gradient is a finite measure is an integrable function), and that a
  curve has zero volume. None of these is in the form needed in the Lean library.
* **GL-5 `causal_response_cycle` (Theorem M3): stopped by LEAN-W2, written by LEAN-W5.** LEAN-W2:
  (i) needs the linear response of a
  kernel class (matrix-valued measures on `[0, ∞)` and their derivatives) to a sinusoidal motion
  and its integral over a period; (ii) needs the uniqueness of the Fourier transform on that class:
  the Lean library has it for finite positive measures (`Measure.ext_of_charFun`), not for signed,
  matrix-valued measures or tempered distributions of finite order; (iii) needs (i) with the bound
  on the remainder of the linear response. M4 (a) and (c) are written as statements about the
  matrix `A(Ω)` (`instant_self_response_machine`, `own_loss_small_cycles_lose`); the step from a
  kernel to its `A(Ω)` and to the work per period, `π X^H A(Ω) X`, is M3 (i) and is not in Lean.
  (Since LEAN-W5 it is: `causal_response_cycle`, conjuncts (i) and (i′).)

What LEAN-W5's statements say less than their derivation, each said in its docstring:
`causal_response_cycle` covers the kernels that are finite sums of derivatives of finite measures
with integrable densities, not D13's wider "tempered distributions of finite order with continuous
Fourier transforms", and states the cross half of M3 (ii) only (not the form of the own kernels where
`A ≡ 0`; the converse, R′'s form gives zero own blocks, is `responseMatrix_own_zero_of_instant`);
`momentum_every_time_local_balance` states T (a) for exchanges of bounded duration (its first
sentence, for exchanges that never end, is not stated) of `N` parts with worldlines (T (a)'s
continuous distribution of energy is not stated); the energy half of T (c) needs the hypothesis
of a fixed rest amount for each part (`hrest`: D1 with SA-5, as `CHECK-ATONCE2.md` C-2 corrects T's
step 5).

* **GL-7 says less than R2.** It carries what acts on the instrument's parts (R1) and that two
  parts acted on unequally per unit of each part's energy are acted on unequally at every moment
  just after `T₀`; the step from what acts to the relative motion of the parts (their accelerations
  under special relativity at a place, SA-5, and the third derivative of their relative places,
  C-11) is not stated here.

## The class, and the labels

Every number `n` of parts (and every finite set of parts for GL-6), every real inner-product space
`E` of places (a complex one for the amplitudes of GL-6; the three distance coordinates are one
instance), every law of what acts, every motion, every potential-energy entry `𝒰`. No body,
centre, shape, number of bodies, chosen clock or special place.
There is no difference between inside and outside `L`. Labels, per theorem in its docstring: A4 (IMPORT) for the work and the
momentum of each part; H2 (HYPOTHESIS: `𝒰` a function of the places at the moment); the at-once
law (AG Theorem A with Corollary A1, or taken as the law); R′, LR, TI (UNTRACED, the classes of M3
and M4); the common shift (the arrangement's entry unchanged by a common shift of every place: the
form of `𝒰`, as in `shift_identity`).

Which of Einstein's objects they test: none of the three. The premise of general relativity they
touch, as a premise: a change acts on the other bodies only after the light-time (𝔇), with an entry
for the clocks and rulers that holds energy and momentum (his (8) and (8a), 25 November 1915, p. 846;
IMPORT, comparison side, never a hypothesis here). GL-4 to GL-6 test it with the hypothesis that only
the bodies and light hold energy (H1); GL-8 with the hypothesis that only bodies and light hold
momentum (HOLD-P); GL-7 names what an instrument registers under the at-once law, the observation
that could decide.
-/

open Filter Topology
open Proofs.General.AtOnce

namespace Proofs.General.AtOnceCycles

section RealParts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **GL-4: over a cycle held by an agent, the amount the agent takes up is the work of the
mismatch, and zero at once** (`ATONCE_SUPPLEMENT.md` 3.2, Theorems M1 and M2; with
`CHECK-ATONCE2.md`, C-23).

For every number `n` of parts, every real inner-product space `E` of places, every interval of
moments `[a, b]` (one period of a cycle, or any interval at whose ends the following hold), every
motion `x` with velocities `v`, every list `F` of what acts on the parts (any law), every list `G`
of what the agent supplies, every own energy `ε` of the parts and every potential-energy entry `𝒰`
with its derivative `𝒰′ T` at the arrangement `x(T)`, with the hypotheses

* `hwork`: `dε_a/dT = ⟪F_a + G_a, v_a⟫` (A4, IMPORT, with the agent's force);
* `hx`: the places have the velocities `v` (mathematics);
* `hU`: `𝒰` is one function of the places at the moment, with its derivative there (H2,
  HYPOTHESIS);
* `hxper`: the arrangement at `b` is the arrangement at `a` (the cycle, D12);
* `hεper`: each part's own energy at `b` is its energy at `a` (HYPOTHESIS, C-23; it holds over a
  period of a periodic motion, where the velocities return as well, for each part's own energy fixed
  by its velocity: special relativity at a place with a fixed rest amount, SA-5, IMPORT reduced, and
  D1; over any other interval it is met only where the own energies return; without it the
  statement is false: one part, `x = sin T`, `F = 0`, `G = cos T`, `ε = T/2 + sin(2T)/4`, `𝒰 = 0`
  gives `−∫G·v = −π` and `∫F·v = 0`);
* `hFi`, `hGi`, `hUi`: the integrands are integrable (mathematics);

the agent takes up `−∫ Σ_a ⟪G_a, v_a⟫ = ∫ Σ_a (⟪F_a, v_a⟫ + 𝒰′(Pi.single a v_a))`, the work of the
mismatch `w_a = F_a + ∇_a𝒰` (L2 integrated), which equals `Γ = ∫ Σ_a ⟪F_a, v_a⟫` (the entry returns:
`∮ d𝒰 = 0`); and where every mismatch is zero on `[a, b]` (the at-once law: AG Corollary A1),
`Γ = 0` (M2). With the hypotheses that only the bodies, the agent among them, and light hold energy
(H1, HYPOTHESIS) and that no light is sent or taken up over the cycle (H5, UNTRACED), `Γ` is the
change of the total amount over the cycle, so A3.1 holds over cycles only where `Γ = 0`
for every cycle. That the output of the law is periodic on a periodic history (TI) is read, not a
hypothesis of the identity. Class: every `n`, every `E`, every law, every motion with the two
returns; no body, number of bodies or place is named. Which of Einstein's objects it tests: none.
The premise of general relativity it touches, as a premise: a change of a body acts on the others
only after the time light takes (the class 𝔇 of the derivation), with an entry for the clocks and
rulers that holds energy (his (8) and (8a) of 25 November 1915, p. 846: IMPORT, comparison side,
never a hypothesis here). This statement gives `Γ = 0` on every cycle under the at-once law, for
every law of what acts; with H1 and H5, a law with `Γ ≠ 0` on a cycle changes the total amount by `Γ`
in every period, and without H1 such an entry takes up `−Γ`.
Gate: G1 Document 5, 3.5 (i) (the machine); G2 L2 (`energy_rate_eq_mismatch_power`) is the rate,
this is its cycle form; G3 GENERAL; G4 to G6 pass (G6: the hypothesis `hεper` is C-23's, without
which the statement is false); G7 needed by M3, M4 and by the machine; G8 N; G9
`ATONCE_SUPPLEMENT.md` 3.2, M1. -/
theorem cycle_amount_eq_mismatch_work {n : ℕ} (x v F G : Fin n → ℝ → E) (ε : Fin n → ℝ → ℝ)
    (𝒰 : (Fin n → E) → ℝ) (𝒰' : ℝ → (Fin n → E) →L[ℝ] ℝ) (a b : ℝ)
    (hU : ∀ T ∈ Set.uIcc a b, HasFDerivAt 𝒰 (𝒰' T) (fun i => x i T))
    (hwork : ∀ i, ∀ T ∈ Set.uIcc a b,
      HasDerivAt (ε i) (inner ℝ (F i T + G i T) (v i T)) T)
    (hx : ∀ i, ∀ T ∈ Set.uIcc a b, HasDerivAt (x i) (v i T) T)
    (hxper : ∀ i, x i b = x i a) (hεper : ∀ i, ε i b = ε i a)
    (hFi : ∀ i, IntervalIntegrable (fun T => inner ℝ (F i T) (v i T)) MeasureTheory.volume a b)
    (hGi : ∀ i, IntervalIntegrable (fun T => inner ℝ (G i T) (v i T)) MeasureTheory.volume a b)
    (hUi : ∀ i, IntervalIntegrable (fun T => 𝒰' T (Pi.single i (v i T))) MeasureTheory.volume a b) :
    -(∫ T in a..b, ∑ i, inner ℝ (G i T) (v i T)) =
        ∫ T in a..b, ∑ i, (inner ℝ (F i T) (v i T) + 𝒰' T (Pi.single i (v i T))) ∧
      (∫ T in a..b, ∑ i, (inner ℝ (F i T) (v i T) + 𝒰' T (Pi.single i (v i T)))) =
        ∫ T in a..b, ∑ i, inner ℝ (F i T) (v i T) ∧
      ((∀ T ∈ Set.uIcc a b, ∀ i, ∀ y : E, inner ℝ (F i T) y + 𝒰' T (Pi.single i y) = 0) →
        ∫ T in a..b, ∑ i, inner ℝ (F i T) (v i T) = 0) := by
  -- each part's own energy returns: the work of F + G is zero
  have hε : ∀ i, ∫ T in a..b, inner ℝ (F i T + G i T) (v i T) = 0 := by
    intro i
    have hint : IntervalIntegrable (fun T => inner ℝ (F i T + G i T) (v i T))
        MeasureTheory.volume a b := by
      have := (hFi i).add (hGi i)
      refine this.congr ?_
      intro T _
      simp [inner_add_left]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (hwork i) hint, hεper i, sub_self]
  -- the entry returns: the integral of its rate is zero
  have hUint : ∫ T in a..b, ∑ i, 𝒰' T (Pi.single i (v i T)) = 0 := by
    have hd : ∀ T ∈ Set.uIcc a b, HasDerivAt (fun T => 𝒰 (fun i => x i T))
        (∑ i, 𝒰' T (Pi.single i (v i T))) T := by
      intro T hT
      have hxv : HasDerivAt (fun T => fun i => x i T) (fun i => v i T) T :=
        hasDerivAt_pi.2 fun i => hx i T hT
      have h2 := (hU T hT).comp_hasDerivAt T hxv
      refine h2.congr_deriv ?_
      rw [← map_sum]
      congr 1
      exact (Finset.univ_sum_single _).symm
    have hint : IntervalIntegrable (fun T => ∑ i, 𝒰' T (Pi.single i (v i T)))
        MeasureTheory.volume a b :=
      by simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun i _ => hUi i
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have : (fun i => x i b) = fun i => x i a := funext hxper
    simp only [this, sub_self]
  have hFsum : IntervalIntegrable (fun T => ∑ i, inner ℝ (F i T) (v i T)) MeasureTheory.volume a b :=
    by simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun i _ => hFi i
  have hGsum : IntervalIntegrable (fun T => ∑ i, inner ℝ (G i T) (v i T)) MeasureTheory.volume a b :=
    by simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun i _ => hGi i
  have hUsum : IntervalIntegrable (fun T => ∑ i, 𝒰' T (Pi.single i (v i T)))
      MeasureTheory.volume a b :=
    by simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun i _ => hUi i
  have hFG : (∫ T in a..b, ∑ i, inner ℝ (F i T) (v i T)) +
      (∫ T in a..b, ∑ i, inner ℝ (G i T) (v i T)) = 0 := by
    have h1 := intervalIntegral.integral_add hFsum hGsum
    beta_reduce at h1
    suffices h2 : ∫ T in a..b, (∑ i, inner ℝ (F i T) (v i T) + ∑ i, inner ℝ (G i T) (v i T)) = 0 by
      exact h1.symm.trans h2
    have e : (fun T => ∑ i, inner ℝ (F i T) (v i T) + ∑ i, inner ℝ (G i T) (v i T)) =
        fun T => ∑ i, inner ℝ (F i T + G i T) (v i T) := by
      funext T
      rw [← Finset.sum_add_distrib]
      simp [inner_add_left]
    rw [e, intervalIntegral.integral_finsetSum]
    · exact Finset.sum_eq_zero fun i _ => hε i
    · intro i _
      have := (hFi i).add (hGi i)
      refine this.congr ?_
      intro T _
      simp [inner_add_left]
  have hsplit : ∫ T in a..b, ∑ i, (inner ℝ (F i T) (v i T) + 𝒰' T (Pi.single i (v i T))) =
      ∫ T in a..b, ∑ i, inner ℝ (F i T) (v i T) := by
    have e : (fun T => ∑ i, (inner ℝ (F i T) (v i T) + 𝒰' T (Pi.single i (v i T)))) =
        fun T => ∑ i, inner ℝ (F i T) (v i T) + ∑ i, 𝒰' T (Pi.single i (v i T)) := by
      funext T; rw [Finset.sum_add_distrib]
    rw [e, intervalIntegral.integral_add hFsum hUsum, hUint, add_zero]
  refine ⟨?_, hsplit, ?_⟩
  · rw [hsplit]; exact neg_eq_of_add_eq_zero_left hFG
  · intro hm
    rw [← hsplit]
    have e : ∀ T ∈ Set.uIcc a b,
        ∑ i, (inner ℝ (F i T) (v i T) + 𝒰' T (Pi.single i (v i T))) = 0 := by
      intro T hT
      exact Finset.sum_eq_zero fun i _ => hm T hT i (v i T)
    rw [intervalIntegral.integral_congr e]
    simp

/-- **GL-8: the momentum line. The total momentum changes at the sum of the mismatches, and is the
same at every moment where every mismatch is zero** (`ATONCE_GENERAL.md`, L2, its momentum line;
Document 5, 3.2; `BUILD-DOC5_HANDBACK.md`, decision 3).

For every number `n` of parts, every real inner-product space `E` of places, every motion `x`,
every list of momenta `p` and of what acts `F`, and every potential-energy entry `𝒰` with its
derivative `𝒰′ T` at the arrangement `x(T)`, with the hypotheses

* `hp`: `dp_a/dT = F_a` (A4, IMPORT);
* `hU`: `𝒰` is one function of the places at the moment, with its derivative there (H2,
  HYPOTHESIS);
* `hshift`: at every moment, `𝒰` is unchanged by a common shift of every place of the arrangement
  (D2: DEFINITION of a closed system; the form of the entry: it depends on the places relative to
  each other);

(i) the total momentum `P = Σ_a p_a` has the derivative `Σ_a F_a` at every moment; (ii) along every
direction `u`, `⟪Σ_a F_a, u⟫ = Σ_a (⟪F_a, u⟫ + 𝒰′(Pi.single a u))`: the sum of what acts is the sum
of the mismatches `w_a = F_a + ∇_a𝒰`, since `Σ_a ∇_a𝒰 = 0` (`shift_identity`); (iii) where every
mismatch is zero at every moment (the at-once law), `P` is the same at every moment. The hypotheses
are asked at every moment; between two changes, on an interval, the same is
`momentum_same_on_interval`. Class: every
`n`, every `E`, every law, every motion; no body, number of bodies or place is named. It rests on
`shift_identity` (`Proofs/General/AtOnce.lean`). Which of Einstein's
objects it tests: none; it is the momentum line of an identity. The premise of general relativity it
touches, as a premise: an entry for the clocks and rulers holds momentum (his t^λ_σ of (8) and (8a),
25 November 1915, p. 846: IMPORT, comparison side, never a hypothesis here), so that the parts'
momentum may change while a total is kept. This statement gives that the parts' total momentum
changes at exactly the sum of the mismatches: with the hypothesis that only bodies and light hold
momentum (HOLD-P), it is kept at every moment where that sum is zero, and so under the at-once law.
Gate: G1 Document 5, 3.2 (the
momentum line, in place of two theorems of a file that is not general); G2 none in a general file;
G3 GENERAL; G4 to G6 pass; G7 needed; G8 N; G9 `ATONCE_GENERAL.md`, L2. -/
theorem momentum_rate_eq_mismatch_sum {n : ℕ} (x p F : Fin n → ℝ → E)
    (𝒰 : (Fin n → E) → ℝ) (𝒰' : ℝ → (Fin n → E) →L[ℝ] ℝ)
    (hU : ∀ T, HasFDerivAt 𝒰 (𝒰' T) (fun i => x i T))
    (hshift : ∀ (T : ℝ) (u : E) (t : ℝ),
      𝒰 ((fun i => x i T) + t • fun _ => u) = 𝒰 (fun i => x i T))
    (hp : ∀ i T, HasDerivAt (p i) (F i T) T) :
    (∀ T, HasDerivAt (fun T => ∑ i, p i T) (∑ i, F i T) T) ∧
    (∀ T (u : E), inner ℝ (∑ i, F i T) u =
      ∑ i, (inner ℝ (F i T) u + 𝒰' T (Pi.single i u))) ∧
    ((∀ T i (y : E), inner ℝ (F i T) y + 𝒰' T (Pi.single i y) = 0) →
      ∀ T₁ T₂, ∑ i, p i T₁ = ∑ i, p i T₂) := by
  have hrate : ∀ T, HasDerivAt (fun T => ∑ i, p i T) (∑ i, F i T) T := by
    intro T
    have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hp i T
    exact this
  have hsum : ∀ T (u : E), inner ℝ (∑ i, F i T) u =
      ∑ i, (inner ℝ (F i T) u + 𝒰' T (Pi.single i u)) := by
    intro T u
    have hs := shift_identity 𝒰 (fun i => x i T) (𝒰' T) (hU T) (fun u t => hshift T u t) u
    rw [Finset.sum_add_distrib, hs, add_zero, sum_inner]
  refine ⟨hrate, hsum, fun hm T₁ T₂ => ?_⟩
  have hzero : ∀ T, ∑ i, F i T = 0 := by
    intro T
    have h := fun u => (hsum T u).trans (Finset.sum_eq_zero fun i _ => hm T i u)
    exact inner_self_eq_zero.mp (h _)
  have hdiff : Differentiable ℝ (fun T => ∑ i, p i T) := fun T => (hrate T).differentiableAt
  have hd0 : ∀ T, deriv (fun T => ∑ i, p i T) T = 0 := fun T => by
    rw [(hrate T).deriv, hzero T]
  exact is_const_of_deriv_eq_zero hdiff hd0 T₁ T₂

/-- **GL-8 (iii) between changes: on an interval of moments on which the hypotheses hold and every
mismatch is zero, the total momentum is the same at every moment of it** (`ATONCE_GENERAL.md`, L2,
its momentum line, "between changes"; Document 5, 3.2 (ii) and (v)).

For every number `n` of parts, every real inner-product space `E`, every interval `[T₁, T₂]`, every
motion `x`, momenta `p`, what acts `F` and entry `𝒰` with its derivative `𝒰′ T` at `x(T)` for `T` in
the interval: with `dp_a/dT = F_a` within the interval (`hp`: A4, IMPORT), `𝒰` one function of the
places at the moment (`hU`: H2, HYPOTHESIS), unchanged by a common shift (`hshift`: D2, DEFINITION
of a closed system), and every mismatch zero on the interval (`hm`: the at-once law), `P` at every
moment of `[T₁, T₂]` is `P(T₁)`. No hypothesis is asked at a moment outside the interval, so a change
at either end is allowed. Which of Einstein's objects it tests: none (the premise it touches: as
`momentum_rate_eq_mismatch_sum`). Gate: G1 Document 5, 3.2 (ii), (v); G2 `momentum_rate_eq_mismatch_sum`
asks the hypotheses at every moment; G3 GENERAL; G4 to G6 pass; G7 needed ("between changes"); G8 N;
G9 `ATONCE_GENERAL.md`, L2. -/
theorem momentum_same_on_interval {n : ℕ} (x p F : Fin n → ℝ → E)
    (𝒰 : (Fin n → E) → ℝ) (𝒰' : ℝ → (Fin n → E) →L[ℝ] ℝ) (T₁ T₂ : ℝ)
    (hU : ∀ T ∈ Set.Icc T₁ T₂, HasFDerivAt 𝒰 (𝒰' T) (fun i => x i T))
    (hshift : ∀ T ∈ Set.Icc T₁ T₂, ∀ (u : E) (t : ℝ),
      𝒰 ((fun i => x i T) + t • fun _ => u) = 𝒰 (fun i => x i T))
    (hp : ∀ i, ∀ T ∈ Set.Icc T₁ T₂, HasDerivWithinAt (p i) (F i T) (Set.Icc T₁ T₂) T)
    (hm : ∀ T ∈ Set.Icc T₁ T₂, ∀ i (y : E), inner ℝ (F i T) y + 𝒰' T (Pi.single i y) = 0) :
    ∀ T ∈ Set.Icc T₁ T₂, ∑ i, p i T = ∑ i, p i T₁ := by
  have hzero : ∀ T ∈ Set.Icc T₁ T₂, ∑ i, F i T = 0 := by
    intro T hT
    have hs : ∀ u : E, inner ℝ (∑ i, F i T) u = 0 := by
      intro u
      have hsh := shift_identity 𝒰 (fun i => x i T) (𝒰' T) (hU T hT) (fun u t => hshift T hT u t) u
      have : ∑ i, (inner ℝ (F i T) u + 𝒰' T (Pi.single i u)) = 0 :=
        Finset.sum_eq_zero fun i _ => hm T hT i u
      rw [Finset.sum_add_distrib, hsh, add_zero] at this
      rw [sum_inner]; exact this
    exact inner_self_eq_zero.mp (hs _)
  have hrate : ∀ T ∈ Set.Icc T₁ T₂,
      HasDerivWithinAt (fun T => ∑ i, p i T) (∑ i, F i T) (Set.Icc T₁ T₂) T := by
    intro T hT
    exact HasDerivWithinAt.fun_sum fun i _ => hp i T hT
  have hcont : ContinuousOn (fun T => ∑ i, p i T) (Set.Icc T₁ T₂) :=
    fun T hT => (hrate T hT).continuousWithinAt
  apply constant_of_has_deriv_right_zero hcont
  intro T hT
  have hT' : T ∈ Set.Icc T₁ T₂ := Set.Ico_subset_Icc_self hT
  have h1 := hrate T hT'
  rw [hzero T hT'] at h1
  have hmem : Set.Icc T₁ T₂ ∈ 𝓝[Set.Ici T] T := by
    have : Set.Icc T T₂ ⊆ Set.Icc T₁ T₂ := Set.Icc_subset_Icc_left hT.1
    exact Filter.mem_of_superset (Icc_mem_nhdsGE hT.2) this
  exact (h1.mono_of_mem_nhdsWithin hmem)

/-- A step: a function that is zero at `T₀` with a nonzero one-sided derivative just after `T₀` is
not zero at every moment of some interval just after `T₀`. Mathematics. -/
theorem ne_zero_after_of_deriv {φ : ℝ → ℝ} {d T₀ : ℝ} (hd : HasDerivWithinAt φ d (Set.Ici T₀) T₀)
    (h0 : φ T₀ = 0) (hne : d ≠ 0) : ∀ᶠ T in 𝓝[>] T₀, φ T ≠ 0 := by
  have hs : Tendsto (slope φ T₀) (𝓝[>] T₀) (𝓝 d) := by
    exact (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl T₀)).mp hd.Ioi_of_Ici
  have hev : ∀ᶠ T in 𝓝[>] T₀, slope φ T₀ T ≠ 0 := hs.eventually_ne hne
  filter_upwards [hev, self_mem_nhdsWithin] with T hT hT'
  intro hφ
  apply hT
  rw [slope_def_field, hφ, h0, sub_self, zero_div]

/-- **GL-7: under the at-once law what acts on the parts of an instrument changes from the moment
of a distant change, and where two parts are acted on unequally per unit of each part's energy, what
acts on them per unit of energy differs at every moment just after it (R1 and the first step of R2)**
(`ATONCE_SUPPLEMENT.md` 3.3, R1 and R2, with `CHECK-ATONCE2.md` C-11 and C-12; it says less than R2,
as below).

For every number `n` of parts, every real inner-product space `E`, every `𝒰` with a second
derivative at the arrangement `x^α(T₀)` (H2 with two continuous derivatives), every two histories
`x^α` (without the change) and `x^β` (with it) that are at the same places at `T₀` (`hplace`, D7)
and whose velocities just after `T₀` are `v₀` and `v₀ + u` (`hxα`, `hxβ`: D7 with the outcome `u` of
the change, on the parts of the changing body), every two parts `a`, `c` (of the instrument), every
two numbers `ε_a`, `ε_c` (their energies at `T₀`) and every direction `e`, with what acts on each
part given by the at-once law, `−∇_a𝒰` of the arrangement at the moment (the law's form: AG
Theorem A with Corollary A1 on its hypotheses, H1 and H2 HYPOTHESES, H5 and V0 UNTRACED, H4
HYPOTHESIS, COL the Collapse's changes; or the at-once law taken as the law):

* what acts on `a` along `e`, in `β` minus in `α`, has at `T₀` the one-sided derivative
  `−D²𝒰(x(T₀))(u, Pi.single a e)`, which is `−Σ_b H_ab u_b · e` (R1; `coupling_eq_mixed_deriv`);
* the force of a holder that keeps `a` on a platform changes at the opposite rate (C-12);
* if `D²𝒰(u, Pi.single a e)/ε_a ≠ D²𝒰(u, Pi.single c e)/ε_c` (the two parts acted on unequally per
  unit of each part's energy), then at every moment of an interval just after `T₀` the changes of
  what acts on `a` and on `c`, per unit of energy, differ (C-11: "if").

It says less than R2: the step from what acts to the relative motion of the parts (their
accelerations under special relativity at a place, SA-5, IMPORT reduced, and the third derivative of
their relative places) is not stated here. Under every delayed law, what acts on a part in `β`
minus `α` is zero on the window `(T₀, T₀ + τ)` (Lemma W, AG): not a conjunct here. Class: every `n`,
every `E`, every `𝒰` of the class, every two histories, every parts and direction; no body, centre
or place is named. Which of Einstein's objects it tests: none. The premise of general relativity it
touches, as a premise: a change of a body acts on the others only after the time light takes (the
class 𝔇; IMPORT, comparison side, never a hypothesis here); under every delayed law with the premise
U, what acts on a part outside the changing body is the same in β and α until the light-time has
passed (Lemma W). This statement gives the change of what acts from the moment of the change under
the at-once law. When an instrument registers such a change, relative to the light-time, is the
observation that decides between the two; none is on file. Gate: G1
Document 5, 3.6 (R2; STUB-D5-8); G2 `coupling_eq_mixed_deriv` gives the first conjunct alone; G3
GENERAL; G4, G5 pass; G6 weaker than R2, said above; G7 needed; G8 N; G9 `ATONCE_SUPPLEMENT.md`
3.3. -/
theorem instrument_registers_at_once {n : ℕ} (𝒰 : (Fin n → E) → ℝ) (xα xβ : ℝ → Fin n → E)
    (T₀ : ℝ) (v₀ u : Fin n → E)
    (hU2 : DifferentiableAt ℝ (fderiv ℝ 𝒰) (xα T₀))
    (hplace : xβ T₀ = xα T₀)
    (hxα : HasDerivWithinAt xα v₀ (Set.Ici T₀) T₀)
    (hxβ : HasDerivWithinAt xβ (v₀ + u) (Set.Ici T₀) T₀)
    (a c : Fin n) (εa εc : ℝ) (e : E) :
    -- what acts on part `a` along `e` (the at-once law, `−∇_a𝒰`), β minus α: its rate at `T₀`
    HasDerivWithinAt
      (fun T => -(fderiv ℝ 𝒰 (xβ T) (Pi.single a e)) - -(fderiv ℝ 𝒰 (xα T) (Pi.single a e)))
      (-(fderiv ℝ (fderiv ℝ 𝒰) (xα T₀) u (Pi.single a e))) (Set.Ici T₀) T₀ ∧
    -- the holder's force on a part held on a platform, at the opposite rate
    HasDerivWithinAt
      (fun T => fderiv ℝ 𝒰 (xβ T) (Pi.single a e) - fderiv ℝ 𝒰 (xα T) (Pi.single a e))
      (fderiv ℝ (fderiv ℝ 𝒰) (xα T₀) u (Pi.single a e)) (Set.Ici T₀) T₀ ∧
    -- two parts acted on unequally per unit of each part's energy: unequal at every moment just
    -- after `T₀`
    (fderiv ℝ (fderiv ℝ 𝒰) (xα T₀) u (Pi.single a e) / εa ≠
        fderiv ℝ (fderiv ℝ 𝒰) (xα T₀) u (Pi.single c e) / εc →
      ∀ᶠ T in 𝓝[>] T₀,
        (fderiv ℝ 𝒰 (xβ T) (Pi.single a e) - fderiv ℝ 𝒰 (xα T) (Pi.single a e)) / εa ≠
          (fderiv ℝ 𝒰 (xβ T) (Pi.single c e) - fderiv ℝ 𝒰 (xα T) (Pi.single c e)) / εc) := by
  have ha := (coupling_eq_mixed_deriv 𝒰 xα xβ T₀ v₀ u (Pi.single a e) hU2 hplace hxα hxβ).1
  have hc := (coupling_eq_mixed_deriv 𝒰 xα xβ T₀ v₀ u (Pi.single c e) hU2 hplace hxα hxβ).1
  refine ⟨?_, ha, fun hne => ?_⟩
  · have := ha.neg
    convert this using 1
    funext T
    simp only [Pi.neg_apply]
    ring
  · have hd := (ha.div_const εa).sub (hc.div_const εc)
    have h0 : (fun T => (fderiv ℝ 𝒰 (xβ T) (Pi.single a e) - fderiv ℝ 𝒰 (xα T) (Pi.single a e)) / εa -
        (fderiv ℝ 𝒰 (xβ T) (Pi.single c e) - fderiv ℝ 𝒰 (xα T) (Pi.single c e)) / εc) T₀ = 0 := by
      simp [hplace]
    have := ne_zero_after_of_deriv hd h0 (sub_ne_zero.mpr hne)
    filter_upwards [this] with T hT
    exact sub_ne_zero.mp hT

end RealParts

section ResponseMatrix

open scoped InnerProductSpace ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A step: `re ⟪z, z⟫ = ‖z‖²`. Mathematics. -/
theorem re_inner_self_eq (z : E) : (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := by
  have := @inner_self_eq_norm_sq ℂ E _ _ _ z
  simpa only [RCLike.re_to_complex] using this

/-- The work form of a response matrix of blocks, `X^H A X = Σ_a Σ_b ⟪X_a, A_ab X_b⟫`, for a list
`X` of complex amplitudes of the parts' motions (each in a complex inner-product space `E`; `ℂ³` for
three distance coordinates). A definition (mathematics). -/
noncomputable def workForm (A : ι → ι → E →L[ℂ] E) (X : ι → E) : ℂ :=
  ∑ a, ∑ b, ⟪X a, A a b (X b)⟫_ℂ

/-- A step: the work form on the list with `u` at `a` and `w` at `b` alone. Mathematics. -/
theorem sum_single_single (A : ι → ι → E →L[ℂ] E) (a b : ι) (u w : E) :
    ∑ c, ∑ d, ⟪(Pi.single a u : ι → E) c, A c d ((Pi.single b w : ι → E) d)⟫_ℂ =
      ⟪u, A a b w⟫_ℂ := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro d _ hd; simp [hd]
    · simp
  · intro c _ hc; simp [Pi.single_apply, hc]
  · simp

/-- A step: the work form on `Pi.single a u + Pi.single b w`. Mathematics. -/
theorem workForm_two (A : ι → ι → E →L[ℂ] E) (a b : ι) (u w : E) :
    workForm A (Pi.single a u + Pi.single b w) =
      ⟪u, A a a u⟫_ℂ + ⟪u, A a b w⟫_ℂ + ⟪w, A b a u⟫_ℂ + ⟪w, A b b w⟫_ℂ := by
  unfold workForm
  simp only [Pi.add_apply, map_add, inner_add_left, inner_add_right, Finset.sum_add_distrib,
    sum_single_single]
  ring

/-- **GL-6, M4 (a): where each part's own response is at once, a response matrix that is not zero
has an amplitude list with `X^H A X > 0` and one with `X^H A X < 0` (with M3 (i),
`causal_response_cycle`, a cycle
in which the agent gains)** (`ATONCE_SUPPLEMENT.md` 3.2, M4 (a)).

For every finite set `ι` of parts, every complex inner-product space `E` of amplitudes and every
matrix of blocks `A` (the Hermitian part `A(Ω)` of the response at one frequency) with
`⟪A_ab x, y⟫ = ⟪x, A_ba y⟫` (`hH`: `A(Ω)` is Hermitian by its definition, `(K̂ − K̂^H)/(2i)`), every
part's own block zero (`hdiag`: R′, UNTRACED, each part's own response at once, doing no work over
a cycle) and some block not zero (`hne`: some part responds to the motion of another): there is an
amplitude list `X` with `X^H A X > 0` and one with `X^H A X < 0`. With M3 (i)
(`causal_response_cycle`, its conjunct (iv); see the module text), the cycle `δx = ε Re(X e^(iΩT))` then has, for every small enough `ε`, `Γ > 0`: the
agent gains the same amount in every period, and with H1 the total amount grows (the author's
machine). Mathematics on the matrix. Which of Einstein's objects it tests: none. The premise of
general relativity it touches, as a premise: a change of a body acts on the others only after the
time light takes (𝔇), here in the form of a linear response (LR, TI: UNTRACED restrictions of the
class examined), with an entry for the clocks and rulers that holds energy (his (8) and (8a), IMPORT,
comparison side). With M3 (i) and H1, every such law with each part's own response at once and some
cross response has a cycle that creates energy; without H1 the entry falls by `Γ` every period.
Class: every finite set of parts, every `E`, every such
matrix. Gate: G1 Document 5, 3.5 (M4 (a)); G2 none on file; G3 GENERAL in its class (R′); G4 to G6
pass; G7 needed; G8 N; G9 `ATONCE_SUPPLEMENT.md` 3.2, M4 (a). -/
theorem instant_self_response_machine (A : ι → ι → E →L[ℂ] E)
    (hH : ∀ a b x y, ⟪A a b x, y⟫_ℂ = ⟪x, A b a y⟫_ℂ) (hdiag : ∀ a, A a a = 0)
    (hne : ∃ a b, A a b ≠ 0) :
    (∃ X, 0 < (workForm A X).re) ∧ (∃ X, (workForm A X).re < 0) := by
  obtain ⟨a, b, hab⟩ := hne
  have hab' : a ≠ b := by
    rintro rfl
    exact hab (hdiag a)
  obtain ⟨y, hy⟩ : ∃ y, A a b y ≠ 0 := by
    by_contra h
    push Not at h
    exact hab (ContinuousLinearMap.ext h)
  set z := A a b y with hz
  have hz2 : 0 < ‖z‖ ^ 2 := by positivity
  have key : ∀ s : ℝ, (workForm A (Pi.single a ((s : ℂ) • z) + Pi.single b y)).re =
      2 * s * ‖z‖ ^ 2 := by
    intro s
    rw [workForm_two A a b, hdiag a, hdiag b]
    have h1 : ⟪y, A b a ((s : ℂ) • z)⟫_ℂ = ⟪A a b y, (s : ℂ) • z⟫_ℂ := (hH a b y _).symm
    rw [h1, ← hz]
    simp only [ContinuousLinearMap.zero_apply, inner_zero_right, zero_add, add_zero,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.add_re,
      Complex.re_ofReal_mul, re_inner_self_eq]
    ring
  refine ⟨⟨Pi.single a (((1 : ℝ) : ℂ) • z) + Pi.single b y, ?_⟩,
    ⟨Pi.single a (((-1 : ℝ) : ℂ) • z) + Pi.single b y, ?_⟩⟩
  · rw [key 1]; nlinarith
  · rw [key (-1)]; nlinarith

omit [Fintype ι] [DecidableEq ι] in
/-- A step: for blocks with `⟪A a b x, y⟫ = ⟪x, A b a y⟫`, `‖A b a‖ ≤ ‖A a b‖`. Mathematics. -/
theorem norm_block_le (A : ι → ι → E →L[ℂ] E)
    (hH : ∀ a b x y, ⟪A a b x, y⟫_ℂ = ⟪x, A b a y⟫_ℂ) (a b : ι) : ‖A b a‖ ≤ ‖A a b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  have h1 : ‖A b a y‖ ^ 2 ≤ ‖A a b‖ * ‖y‖ * ‖A b a y‖ := by
    have e : (‖A b a y‖ ^ 2 : ℝ) = (⟪y, A a b (A b a y)⟫_ℂ).re := by
      rw [← hH b a y (A b a y), inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [e]
    calc (⟪y, A a b (A b a y)⟫_ℂ).re ≤ ‖⟪y, A a b (A b a y)⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖y‖ * ‖A a b (A b a y)‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖A a b‖ * ‖A b a y‖) := by
          gcongr; exact (A a b).le_opNorm _
      _ = ‖A a b‖ * ‖y‖ * ‖A b a y‖ := by ring
  rcases (norm_nonneg (A b a y)).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

/-- **GL-6, M4 (c): where each part's own response loses enough, the response matrix is negative
definite (with M3 (i), `causal_response_cycle` (i′), every small cycle loses)**
(`ATONCE_SUPPLEMENT.md` 3.2, M4 (c), with `CHECK-ATONCE2.md` C-5 and C-6: a class of countermodels,
small cycles only).

For every finite set `ι` of parts, every complex inner-product space `E` and every Hermitian matrix
of blocks `A` (`hH`) whose own blocks are `−γ_a` times the identity (`hdiag`; `γ_a` is the Lean's
`g a`) with `γ_a` larger than
the sum of the norms of the other blocks of its row (`hdom`): `X^H A X < 0` for every `X ≠ 0`. For
the pure placement law with own friction (`k_aa` gains `−g_a δ′`; UNTRACED model choices), `γ_a = g_aΩ`
and `‖A_ab‖ ≤ ‖H_ab‖Ωτ_ab`, so `g_a > Σ_{b≠a} ‖H_ab‖τ_ab` gives `hdom` at every `Ω > 0`; with M3 (i)
(`causal_response_cycle` (i′): a negative limit of `Γ(ε)/ε²`), every small cycle then has `Γ < 0`: the amount is not the same after each period (it
falls, and with H1 nothing holds the difference), and no small cycle creates energy. Whether a
cycle of finite amplitude creates energy under such a law is not computed. Mathematics on the
matrix. Which of Einstein's objects it tests: none; the premise it touches is that of
`instant_self_response_machine` (𝔇 with his entry, comparison side): under these delayed laws the
amount is still not the same after each small cycle (it falls, and with H1 nothing holds the
difference), and no small cycle creates energy. Class: every finite set of parts, every `E`, every such matrix. Gate: G1 Document 5, 3.5
(M4 (c)); G2 none on file; G3 GENERAL in its class; G4, G5 pass; G6 small cycles only, as the
derivation after C-6; G7 needed; G8 N; G9 `ATONCE_SUPPLEMENT.md` 3.2, M4 (c). -/
theorem own_loss_small_cycles_lose (A : ι → ι → E →L[ℂ] E)
    (hH : ∀ a b x y, ⟪A a b x, y⟫_ℂ = ⟪x, A b a y⟫_ℂ) (g : ι → ℝ)
    (hdiag : ∀ a x, A a a x = -((g a : ℂ) • x))
    (hdom : ∀ a, ∑ b ∈ Finset.univ.erase a, ‖A a b‖ < g a) :
    ∀ X : ι → E, X ≠ 0 → (workForm A X).re < 0 := by
  intro X hX
  -- off-diagonal norms as a function on all pairs
  set off : ι → ι → ℝ := fun a b => if a = b then 0 else ‖A a b‖ with hoff
  have hoffsum : ∀ a, ∑ b, off a b = ∑ b ∈ Finset.univ.erase a, ‖A a b‖ := by
    intro a
    rw [← Finset.sum_erase (Finset.univ) (f := off a) (a := a) (by simp [hoff])]
    refine Finset.sum_congr rfl fun b hb => ?_
    have : a ≠ b := fun h => (Finset.ne_of_mem_erase hb) h.symm
    simp [hoff, this]
  have hsym : ∀ a b, off b a ≤ off a b := by
    intro a b
    by_cases h : a = b
    · subst h; exact le_rfl
    · simp only [hoff, h, Ne.symm h, if_false]
      exact norm_block_le A hH a b
  -- each term
  have hterm : ∀ a b, (⟪X a, A a b (X b)⟫_ℂ).re ≤
      (if a = b then -(g a) * ‖X a‖ ^ 2 else 0) + off a b * ((‖X a‖ ^ 2 + ‖X b‖ ^ 2) / 2) := by
    intro a b
    by_cases h : a = b
    · subst h
      simp only [hoff, if_true, zero_mul, add_zero, hdiag a, inner_neg_right, inner_smul_right,
        Complex.neg_re, Complex.re_ofReal_mul, re_inner_self_eq]
      linarith
    · simp only [hoff, h, if_false, zero_add]
      calc (⟪X a, A a b (X b)⟫_ℂ).re ≤ ‖⟪X a, A a b (X b)⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖X a‖ * ‖A a b (X b)‖ := norm_inner_le_norm _ _
        _ ≤ ‖X a‖ * (‖A a b‖ * ‖X b‖) := by gcongr; exact (A a b).le_opNorm _
        _ ≤ ‖A a b‖ * ((‖X a‖ ^ 2 + ‖X b‖ ^ 2) / 2) := by
            have := norm_nonneg (A a b)
            nlinarith [sq_nonneg (‖X a‖ - ‖X b‖)]
  have hre : (workForm A X).re = ∑ a, ∑ b, (⟪X a, A a b (X b)⟫_ℂ).re := by
    unfold workForm
    simp [Complex.re_sum]
  have hle : (workForm A X).re ≤
      ∑ a, ∑ b, ((if a = b then -(g a) * ‖X a‖ ^ 2 else 0) +
        off a b * ((‖X a‖ ^ 2 + ‖X b‖ ^ 2) / 2)) := by
    rw [hre]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
  -- the bound is `Σ_a ‖X a‖² (Σ_b (off a b + off b a)/2 − g a)`
  have hrewrite : ∑ a, ∑ b, ((if a = b then -(g a) * ‖X a‖ ^ 2 else 0) +
        off a b * ((‖X a‖ ^ 2 + ‖X b‖ ^ 2) / 2)) =
      ∑ a, ‖X a‖ ^ 2 * ((∑ b, off a b + ∑ b, off b a) / 2 - g a) := by
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have e1 : ∑ a, ∑ b, off a b * ((‖X a‖ ^ 2 + ‖X b‖ ^ 2) / 2) =
        ∑ a, ∑ b, off a b * ‖X a‖ ^ 2 / 2 + ∑ a, ∑ b, off a b * ‖X b‖ ^ 2 / 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    have e2 : ∑ a, ∑ b, off a b * ‖X b‖ ^ 2 / 2 = ∑ a, ∑ b, off b a * ‖X a‖ ^ 2 / 2 :=
      Finset.sum_comm
    rw [e1, e2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [← Finset.sum_div, ← Finset.sum_mul]
    ring
  have hneg : ∀ a, (∑ b, off a b + ∑ b, off b a) / 2 - g a < 0 := by
    intro a
    have h1 := hdom a
    rw [← hoffsum a] at h1
    have h2 : ∑ b, off b a ≤ ∑ b, off a b := Finset.sum_le_sum fun b _ => hsym a b
    linarith
  obtain ⟨a₀, ha₀⟩ : ∃ a, X a ≠ 0 := by
    by_contra h
    push Not at h
    exact hX (funext h)
  have hlt : ∑ a, ‖X a‖ ^ 2 * ((∑ b, off a b + ∑ b, off b a) / 2 - g a) < 0 := by
    apply Finset.sum_neg'
    · intro a _
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hneg a).le
    · exact ⟨a₀, Finset.mem_univ _, mul_neg_of_pos_of_neg (by positivity) (hneg a₀)⟩
  linarith

end ResponseMatrix

/-! ## The time "at every moment" names: GL-1, GL-2, GL-3 (Theorem T), written by LEAN-W5

The pure mathematics these statements call is in `Proofs/Math/GL1_Fourier.lean`,
`Proofs/Math/GL2_Curves.lean` and `Proofs/Math/GL3_Periodic.lean` (proved by Codex from statements
frozen by the controller, `reviews\MATH_FOR_CODEX_1.md`, sections 5 to 7; verified by the
controller). The physical step of each, and the reading, are here (`MATH_FOR_CODEX_1.md`, section 8;
its section 9 for what each carries). -/

section TimeGeneral

open scoped ContDiff
open MathForCodex1

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **(E_w) for `N` parts** (`ATONCE_SUPPLEMENT.md` D11). For the worldlines `x`, the rates `k a = K_a`
of the parts' own momenta (`K_a = dp_a/dt`) and the rates `e a = ė_a` of their own energies
(`ė_a = dε_a/dt`), all in A's description, and for one `w` (the linear time `t_w = t − ⟪w, x⟫`,
D9): for every smooth test function `φ` of compact support,
`Σ_a ∫ φ(t − ⟪w, x_a(t)⟫) (K_a(t) − ė_a(t) w) dt = 0`. By the change of variable
`σ = t − ⟪w, x_a(t)⟫` (D11, along worldlines with speed below `C`), it says that
`Π_w(σ) = Σ_a (p_a − w ε_a)` at the moment `σ` of `t_w` is the same at every moment of `t_w`; by D10
(special relativity at a place, SA-5, IMPORT reduced) that is the sum the observer of `t_w` reads as
its own momentum of the parts, up to a factor along `w`. A definition. -/
def RidgeBalance (x k : ι → ℝ → E) (e : ι → ℝ → ℝ) (w : E) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∑ a, ∫ t, φ (t - inner ℝ w (x a t)) • (k a t - e a t • w) = 0

/-- **The local balance LB for `N` parts** (`ATONCE_SUPPLEMENT.md` D11): `∂_tν_p + ∇ν_ε = 0` for the
measures `ν_p = Σ_a K_a δ(x − x_a(t)) dt` and `ν_ε = Σ_a ė_a δ(x − x_a(t)) dt`, that is, for every
continuously differentiable `Ψ` of compact support on (moments) × (places) and every direction `u`,
`Σ_a ∫ (∂_tΨ(t, x_a(t)) ⟪K_a(t), u⟫ + ė_a(t) ∂_uΨ(t, x_a(t))) dt = 0`. A definition. -/
def LocalBalance (x k : ι → ℝ → E) (e : ι → ℝ → ℝ) : Prop :=
  ∀ Ψ : ℝ × E → ℝ, ContDiff ℝ 1 Ψ → HasCompactSupport Ψ → ∀ u : E,
    ∑ a, ∫ t, (fderiv ℝ Ψ (t, x a t) (1, 0) * inner ℝ (k a t) u +
      e a t * fderiv ℝ Ψ (t, x a t) (0, u)) = 0

/-- **GL-1, Theorem T (a): for an exchange of bounded duration, the parts' own momenta are the same at
every moment of every time of an open set of linear times exactly when the local balance holds, and
then in every linear time** (`ATONCE_SUPPLEMENT.md` 3.1, Theorem T (a), steps 1 to 3; with
`MATH_FOR_CODEX_1.md`, section 9, item 4).

For every finite set `ι` of parts, every finite-dimensional real inner-product space `E` of places
(the three distance coordinates are one instance; any number of them), every continuous worldline
`x_a` (no derivative and no bound on the speed is used) and every continuous `K_a`, `ė_a` of compact
support (`hks`, `hes`: an exchange of bounded duration, the class of T (a); DEFINITION):

* (a) if (E_w) (`RidgeBalance`) holds for every `w` of a nonempty open set `W`, the local balance
  (`LocalBalance`) holds;
* (b) if the local balance holds, (E_w) holds for every `w` of `E`;
* (c) for every `C > 0`, (E_w) for every `w` with `‖w‖ < 1/C` (the linear times of the observers in
  uniform motion with velocity `C²w` below `C`, D9) holds exactly when the local balance does.

So, for an exchange of bounded duration: (E_w) on an open set of `w` ⟺ LB ⟺ (E_w) for every `w`. The
first sentence of T (a) (the identities with polynomials for an exchange that never ends) is not
stated here; for exchanges that never end and are not periodic, what is not yet written is the
supplement's section 9, item 2. T (a) is for every distribution of energy, `N` parts or a continuous
one; this statement is for `N` parts with worldlines (the stub's case, and the case of T (b), T (c)
and T1); a continuous distribution (measures `ν_p`, `ν_ε` that no finite set of worldlines carries)
is not stated here: GL1.A and GL1.B are for finitely many curves.

Hypotheses and labels: (E_w) is the antecedent that is examined, never assumed of the world: A3.4's
momentum clause (DEFINITION, axiom A3.4) applied in each time `t_w`, read with D10 (SA-5, special
relativity at a place, IMPORT reduced) and with the hypothesis that only bodies and light hold
momentum (HOLD-P, HYPOTHESIS), so that the parts' own momenta are the whole. No law of what acts, no
conservation law of energy and no H1 is used. Bounded duration and continuity: DEFINITION of the
class. Class: GENERAL (every number of parts, every finite dimension, every exchange of bounded
duration); no body, number of bodies or place is named. Which of Einstein's objects it tests: none
of the three. The premise of general relativity it touches, as a premise: an entry beside the bodies
that holds momentum (his t^λ_σ of (8) and (8a), 25 November 1915, p. 846: the denial of HOLD-P;
IMPORT, comparison side, never a hypothesis here), and that no time is singled out (every observer
in uniform motion writes the same law; CHECK-ATONCE2, C-16). With `local_balance_no_exchange` and
`periodic_every_time_no_exchange` it gives Corollary T1: where parts at distinct places exchange
momentum, the set of linear times that keep their own momenta at every moment contains no open set,
so "at every moment" must name its time; without HOLD-P (Corollary T2), an entry that takes up what
the parts lose keeps the total in every time.

Proof: `integral_fderiv_eq_zero_of_ridge_integrals_on_open` (GL1.A) and
`ridge_integrals_eq_zero_of_integral_fderiv_eq_zero` (GL1.B), `Proofs/Math/GL1_Fourier.lean`. A member
of the class: parts still at distinct places with `K_a = 0`, `ė_a = 0` (every (E_w) and LB hold).
Gate: G1 Document 5, 3.1 (Theorem T (a); STUB-D5-1); G2 none on file (the pair result of
`AT_ONCE_v0.5.md` part 8 is NOT GENERAL); G3 GENERAL; G4 pass (no place singled out); G5 pass; G6
wider than the stub (continuous worldlines; every `w` in (b)); G7 needed by T1; G8 N; G9
`ATONCE_SUPPLEMENT.md` 3.1, T (a). -/
theorem momentum_every_time_local_balance [FiniteDimensional ℝ E]
    (x k : ι → ℝ → E) (e : ι → ℝ → ℝ)
    (hx : ∀ a, Continuous (x a)) (hk : ∀ a, Continuous (k a))
    (hks : ∀ a, HasCompactSupport (k a)) (he : ∀ a, Continuous (e a))
    (hes : ∀ a, HasCompactSupport (e a)) :
    (∀ W : Set E, IsOpen W → W.Nonempty → (∀ w ∈ W, RidgeBalance x k e w) →
      LocalBalance x k e) ∧
    (LocalBalance x k e → ∀ w : E, RidgeBalance x k e w) ∧
    (∀ C : ℝ, 0 < C →
      ((∀ w : E, ‖w‖ < 1 / C → RidgeBalance x k e w) ↔ LocalBalance x k e)) := by
  have hA : ∀ W : Set E, IsOpen W → W.Nonempty → (∀ w ∈ W, RidgeBalance x k e w) →
      LocalBalance x k e := fun W hW hWne hr =>
    integral_fderiv_eq_zero_of_ridge_integrals_on_open x hx k hk hks e he hes hW hWne hr
  have hB : LocalBalance x k e → ∀ w : E, RidgeBalance x k e w := fun hb =>
    ridge_integrals_eq_zero_of_integral_fderiv_eq_zero x hx k hk hks e he hes hb
  refine ⟨hA, hB, fun C hC => ⟨fun h => ?_, fun hb w _ => hB hb w⟩⟩
  refine hA (Metric.ball 0 (1 / C)) Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self (by positivity)⟩ fun w hw => h w ?_
  simpa using hw

/-- A step: where an open set `N` of (moments) × (places) meets no worldline but part `a`'s, the
local balance of all parts, tested with a `Ψ` carried by `N`, is part `a`'s term alone (the derivative
of `Ψ` is zero off its closed support). Mathematics. -/
theorem balance_near_one_part {x k : ι → ℝ → E} {e : ι → ℝ → ℝ} {a : ι} {N : Set (ℝ × E)}
    (hothers : ∀ b, b ≠ a → ∀ t, (t, x b t) ∉ N) {Ψ : ℝ × E → ℝ} (hΨN : tsupport Ψ ⊆ N)
    (u : E) :
    ∑ b, ∫ t, (fderiv ℝ Ψ (t, x b t) (1, 0) * inner ℝ (k b t) u +
      e b t * fderiv ℝ Ψ (t, x b t) (0, u)) =
    ∫ t, (fderiv ℝ Ψ (t, x a t) (1, 0) * inner ℝ (k a t) u +
      e a t * fderiv ℝ Ψ (t, x a t) (0, u)) := by
  classical
  rw [Finset.sum_eq_single a]
  · intro b _ hb
    have hz : ∀ t, fderiv ℝ Ψ (t, x b t) = 0 := by
      intro t
      by_contra h
      exact hothers b hb t (hΨN (support_fderiv_subset ℝ (Function.mem_support.mpr h)))
    simp [hz]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- **GL-2, Theorem T (b): where the local balance holds near the worldline of a part, with two or
more distance coordinates, that part's own momentum and own energy do not change at any moment**
(`ATONCE_SUPPLEMENT.md` 3.1, Theorem T (b), step 4; `MATH_FOR_CODEX_1.md`, section 9, item 5).

For every finite set `ι` of parts, every finite-dimensional real inner-product space `E` of places
with two or more dimensions (`hE`; DEFINITION of the class: with one distance coordinate the identity
`K v = ė` is the work law itself and gives nothing), every part `a` whose worldline `x_a` is
continuously differentiable (`hxa`), with continuous `K_a`, `ė_a` (`hka`, `hea`), and every open set
`N` of (moments) × (places) that holds part `a`'s worldline (`hxN`) and no point of another part's
(`hothers`: the parts are at distinct places, D1, and the others stay at a positive distance; no
regularity of the other worldlines is used), with

* `hbal`: the local balance of all the parts for every `Ψ` carried by `N` (LB near the worldline of
  `a`: the conclusion of `momentum_every_time_local_balance` read near one part);
* `hp`: `K_a = dp_a/dt` (D11: DEFINITION of `K_a`);
* `hpv`: where `a`'s velocity is zero its own momentum is zero (special relativity at a place,
  `p = μγv` with `μ > 0`: SA-5, IMPORT reduced; only this consequence is used);

`K_a` and `ė_a` are zero at every moment: no part's own momentum or own energy changes. The steps:
`curve_identities_of_integral_fderiv_eq_zero` (GL2.2) gives `⟪K_a, u⟫⟪v_a, v⟫ = ė_a⟪u, v⟫` at every
moment and `K_a` the same at every moment; `eq_zero_of_inner_mul_inner_eq_smul_inner` (GL2.4) gives
`ė_a = 0` and `K_a = 0` or `v_a = 0` at each moment (two or more dimensions); the physical step, here:
if the constant `K_a` were not zero, `v_a` would be zero at every moment, so `p_a` would be zero at
every moment (`hpv`) and `K_a = dp_a/dt = 0`. No law of what acts, no conservation law of energy and
no H1 is used. Class: GENERAL (every number of parts, every dimension two or more, every part, every
open set as above); no body, number of bodies or place is named. Which of Einstein's objects it tests:
none; the premise it touches is that of `momentum_every_time_local_balance` (HOLD-P denied by his
entry; no time singled out). A member of the class: parts still at distinct places with `K = ė = 0`,
`p = 0`, and `N` the places at which no other part stands. Gate: G1 Document 5, 3.1 (Theorem T (b),
T1); G2 none on file; G3 GENERAL; G4 pass (no place singled out); G5 pass; G6 as the stub ("the
conclusion of GL-1 near one part"); G7 needed by T1; G8 N; G9 `ATONCE_SUPPLEMENT.md` 3.1, T (b),
step 4. -/
theorem local_balance_no_exchange [FiniteDimensional ℝ E] (hE : 2 ≤ Module.finrank ℝ E)
    (x k p : ι → ℝ → E) (e : ι → ℝ → ℝ) (a : ι)
    (hxa : ContDiff ℝ 1 (x a)) (hka : Continuous (k a)) (hea : Continuous (e a))
    (N : Set (ℝ × E)) (hN : IsOpen N) (hxN : ∀ t, (t, x a t) ∈ N)
    (hothers : ∀ b, b ≠ a → ∀ t, (t, x b t) ∉ N)
    (hbal : ∀ Ψ : ℝ × E → ℝ, ContDiff ℝ 1 Ψ → HasCompactSupport Ψ → tsupport Ψ ⊆ N →
      ∀ u : E, ∑ b, ∫ t, (fderiv ℝ Ψ (t, x b t) (1, 0) * inner ℝ (k b t) u +
        e b t * fderiv ℝ Ψ (t, x b t) (0, u)) = 0)
    (hp : ∀ t, HasDerivAt (p a) (k a t) t)
    (hpv : ∀ s, deriv (x a) s = 0 → p a s = 0) :
    k a = 0 ∧ e a = 0 := by
  have hbal1 : ∀ Ψ : ℝ × E → ℝ, ContDiff ℝ 1 Ψ → HasCompactSupport Ψ → tsupport Ψ ⊆ N →
      ∀ u : E, ∫ t, (fderiv ℝ Ψ (t, x a t) (1, 0) * inner ℝ (k a t) u +
        e a t * fderiv ℝ Ψ (t, x a t) (0, u)) = 0 := by
    intro Ψ hΨ hΨs hΨN u
    rw [← balance_near_one_part hothers hΨN u]
    exact hbal Ψ hΨ hΨs hΨN u
  obtain ⟨hid, hconst⟩ := curve_identities_of_integral_fderiv_eq_zero (I := Set.univ)
    isOpen_univ hN (fun _ _ => Set.mem_univ _) hxa.contDiffOn (fun t _ => hxN t)
    hka.continuousOn hea.continuousOn hbal1
  have hpt : ∀ t, e a t = 0 ∧ (k a t = 0 ∨ deriv (x a) t = 0) := fun t =>
    eq_zero_of_inner_mul_inner_eq_smul_inner hE (hid t (Set.mem_univ t))
  obtain ⟨c, hc⟩ := hconst Set.univ subset_rfl isPreconnected_univ
  have hc0 : c = 0 := by
    by_contra hne
    have hv : ∀ t, deriv (x a) t = 0 := fun t =>
      ((hpt t).2.resolve_left (by rw [hc t (Set.mem_univ t)]; exact hne))
    have hpz : p a = fun _ => 0 := funext fun t => hpv t (hv t)
    have h0 : k a 0 = 0 := by
      have h1 := hp 0
      rw [hpz] at h1
      exact h1.unique (hasDerivAt_const 0 0)
    exact hne (by rw [← hc 0 (Set.mem_univ 0)]; exact h0)
  exact ⟨funext fun t => by simp [hc t (Set.mem_univ t), hc0],
    funext fun t => (hpt t).1⟩

/-- **GL-3, Theorem T (c), its momentum half: for `N` parts in periodic motion with two or more
distance coordinates, if (E_w) holds for an open set of linear times, no part's own momentum changes
at any moment** (`ATONCE_SUPPLEMENT.md` 3.1, Theorem T (c), step 5, with `CHECK-ATONCE2.md` C-1;
`MATH_FOR_CODEX_1.md`, section 9, item 1: this half needs SA-5 alone).

For every finite set `ι` of parts, every finite-dimensional real inner-product space `E` of places
with two or more dimensions (`hE`; C-1: with one, an orbit is an interval of nonzero length), every
period `P > 0`, continuously differentiable worldlines with period `P` (`hx`, `hxP`) at distinct places
at every moment (`hdist`: D1), continuous `K_a`, `ė_a` with period `P` (`hk`, `hkP`, `he`, `heP`; the
periodic class: DEFINITION), and every nonempty open set `W` of `w` with (E_w) for every `w` of `W`
(`hridge`: the antecedent examined, as in `momentum_every_time_local_balance`), with `K_a = dp_a/dt`
(`hp`: D11, DEFINITION) and "where a part's velocity is zero its own momentum is zero" (`hpv`: SA-5,
IMPORT reduced): `K_a` is zero at every moment for every part.

The steps: `periodic_ridge_integrals_stationary` (GL3.F) gives, where some `⟪K_a(t₁), u⟫ ≠ 0`, a part
`b` standing at one place on an open interval of moments with `⟪K_b, u⟫ = ⟪K_a(t₁), u⟫ ≠ 0` there;
the physical step, here: its velocity is zero there, so its own momentum is zero there (`hpv`), so
`K_b = dp_b/dt = 0` there, a contradiction. No law of what acts, no conservation law of energy and no
H1 is used. Class: GENERAL (every number of parts, every dimension two or more, every period, every
periodic motion at distinct places); no body, number of bodies or place is named. Which of
Einstein's objects it tests: none; the premise it touches is that of
`momentum_every_time_local_balance`. A member of the class: parts still at distinct places with
`K = ė = 0` and `p = 0`, any period, `W` any nonempty open set. Gate: G1 Document 5, 3.1 (Theorem
T (c): T1 for bodies that turn about each other); G2 none on file; G3 GENERAL (periodic class); G4
pass (no place singled out); G5 pass; G6 the momentum half of T (c), whole; G7 needed by T1 for
periodic motions (the derivation's G7 condition: written on the brief's word); G8 N; G9
`ATONCE_SUPPLEMENT.md` 3.1, T (c), step 5. -/
theorem periodic_every_time_no_momentum_exchange [FiniteDimensional ℝ E]
    (hE : 2 ≤ Module.finrank ℝ E) {P : ℝ} (hP : 0 < P)
    (x k p : ι → ℝ → E) (e : ι → ℝ → ℝ)
    (hx : ∀ a, ContDiff ℝ 1 (x a)) (hxP : ∀ a, Function.Periodic (x a) P)
    (hdist : ∀ t : ℝ, ∀ a b : ι, a ≠ b → x a t ≠ x b t)
    (hk : ∀ a, Continuous (k a)) (hkP : ∀ a, Function.Periodic (k a) P)
    (he : ∀ a, Continuous (e a)) (heP : ∀ a, Function.Periodic (e a) P)
    {W : Set E} (hW : IsOpen W) (hWne : W.Nonempty) (hridge : ∀ w ∈ W, RidgeBalance x k e w)
    (hp : ∀ a t, HasDerivAt (p a) (k a t) t)
    (hpv : ∀ a s, deriv (x a) s = 0 → p a s = 0) :
    ∀ a, k a = 0 := by
  intro a
  funext t₁
  by_contra hne0
  have hne : k a t₁ ≠ 0 := hne0
  have hu : inner ℝ (k a t₁) (k a t₁) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; positivity
  obtain ⟨b, r, s, hrs, hint⟩ := (periodic_ridge_integrals_stationary hE hP x hx hxP hdist k hk hkP
    e he heP hW hWne hridge).1 a t₁ (k a t₁) hu
  set t₀ := (r + s) / 2 with ht₀
  have ht₀mem : t₀ ∈ Set.Ioo r s := ⟨by linarith, by linarith⟩
  have hv : ∀ t ∈ Set.Ioo r s, deriv (x b) t = 0 := by
    intro t ht
    have hev : x b =ᶠ[𝓝 t] fun _ => x a t₁ :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => (hint s hs).1
    rw [hev.deriv_eq]
    simp
  have hpz : p b =ᶠ[𝓝 t₀] fun _ => 0 :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht₀mem.1 ht₀mem.2) fun s hs => hpv b s (hv s hs)
  have hk0 : k b t₀ = 0 :=
    (hp b t₀).unique ((hasDerivAt_const t₀ (0 : E)).congr_of_eventuallyEq hpz)
  have h2 := (hint t₀ ht₀mem).2
  rw [hk0, inner_zero_left] at h2
  exact hu h2.symm

/-- **GL-3, Theorem T (c), whole: for `N` parts in periodic motion with two or more distance
coordinates, if (E_w) holds for an open set of linear times, no part's own momentum or own energy
changes at any moment; the energy half with the hypothesis of a fixed rest amount for each part**
(`ATONCE_SUPPLEMENT.md` 3.1, Theorem T (c), step 5, as corrected by `CHECK-ATONCE2.md` C-1 and C-2;
`MATH_FOR_CODEX_1.md`, section 9, item 1).

Everything of `periodic_every_time_no_momentum_exchange`, and in addition, for the own energies `ε_a`
in A's description:

* `hε`: `ė_a = dε_a/dt` (D11: DEFINITION of `ė_a`);
* `hrest`: each part's own energy is fixed by its own momentum, `ε_a(t) = Φ_a(p_a(t))` for some
  function `Φ_a`: a fixed rest amount for each part (DEFINITION, as Document 5's page names it for
  exactly this step, `doc5\parts\p05c_s3.html`, the premise table) with special relativity at a place
  (SA-5, IMPORT reduced: `ε_a² = ‖p_a‖²C² + μ_a²C⁴` with `μ_a` fixed is one such `Φ_a`). T's list
  names D1 (each part with its rest amount `μ_a`) and SA-5, but its step 5 did not use them for this
  half (`MATH_FOR_CODEX_1.md`, section 9, item 1); `CHECK-ATONCE2.md` C-2 corrects the step with
  exactly these, and `hrest` is their consequence, stated on `ε_a`; no conservation law of energy is
  used, as T says. Without `hrest` the energy half is false (`MATH_FOR_CODEX_1.md`, section 9, item 1: two parts at rest at
  distinct places with `K = 0` and `ė₁ = −ė₂ ≠ 0` meet (E_w) for every `w`). The momentum half does
  not use it (`periodic_every_time_no_momentum_exchange`). A4 (`dε/dT = F·v`, IMPORT) in its place
  would give the energy half too, through the part standing still of GL3.F; it is not used here.

Conclusion: `K_a` and `ė_a` are zero at every moment for every part. The step, here: `K_a ≡ 0` makes
`p_a` the same at every moment, so `ε_a = Φ_a(p_a)` is the same at every moment and `ė_a = 0`. Class:
GENERAL (periodic class, as the momentum half). Which of Einstein's objects it tests: none; premise
touched: as `momentum_every_time_local_balance`. A member of the class: as the momentum half, with
`ε_a` constant and `Φ_a` constant. Gate: G1 Document 5, 3.1 (Theorem T (c)); G2 none on file; G3
GENERAL (periodic class); G4 pass; G5 pass; G6 T (c) as C-2 corrects it, with C-2's hypothesis named
(`hrest`); G7 needed by T1 for periodic motions; G8 N; G9 `ATONCE_SUPPLEMENT.md` 3.1, T (c),
step 5, with C-2. -/
theorem periodic_every_time_no_exchange [FiniteDimensional ℝ E]
    (hE : 2 ≤ Module.finrank ℝ E) {P : ℝ} (hP : 0 < P)
    (x k p : ι → ℝ → E) (e ε : ι → ℝ → ℝ)
    (hx : ∀ a, ContDiff ℝ 1 (x a)) (hxP : ∀ a, Function.Periodic (x a) P)
    (hdist : ∀ t : ℝ, ∀ a b : ι, a ≠ b → x a t ≠ x b t)
    (hk : ∀ a, Continuous (k a)) (hkP : ∀ a, Function.Periodic (k a) P)
    (he : ∀ a, Continuous (e a)) (heP : ∀ a, Function.Periodic (e a) P)
    {W : Set E} (hW : IsOpen W) (hWne : W.Nonempty) (hridge : ∀ w ∈ W, RidgeBalance x k e w)
    (hp : ∀ a t, HasDerivAt (p a) (k a t) t)
    (hpv : ∀ a s, deriv (x a) s = 0 → p a s = 0)
    (hε : ∀ a t, HasDerivAt (ε a) (e a t) t)
    (hrest : ∀ a, ∃ Φ : E → ℝ, ∀ t, ε a t = Φ (p a t)) :
    ∀ a, k a = 0 ∧ e a = 0 := by
  have hK := periodic_every_time_no_momentum_exchange hE hP x k p e hx hxP hdist hk hkP he heP
    hW hWne hridge hp hpv
  intro a
  refine ⟨hK a, funext fun t => ?_⟩
  obtain ⟨Φ, hΦ⟩ := hrest a
  have hpc : ∀ s, p a s = p a 0 := by
    intro s
    have hd : Differentiable ℝ (p a) := fun s => (hp a s).differentiableAt
    exact is_const_of_deriv_eq_zero hd (fun s => by simp [(hp a s).deriv, hK a]) s 0
  have hεc : ε a = fun _ => Φ (p a 0) := funext fun s => by rw [hΦ s, hpc s]
  have h1 := hε a t
  rw [hεc] at h1
  exact h1.unique (hasDerivAt_const t _)

end TimeGeneral

/-! ## The cycle under a delayed law with a linear response: GL-5 (Theorem M3), written by LEAN-W5

The pure mathematics it calls is in `Proofs/Math/GL5_Kernels.lean` (proved by Codex from statements
frozen by the controller, `reviews\MATH_FOR_CODEX_1.md`, section 3; verified by the controller). The
physical reading is here (`MATH_FOR_CODEX_1.md`, section 8). The index of the response is flattened:
`ι × d`, a part and a coordinate of an orthonormal basis of the places (`MATH_FOR_CODEX_1.md`,
section 9, item 6); the bridge to GL-6 is `ι := ι × d`, `E := ℂ` (conjunct (iv)). -/

section ResponseKernels

open MeasureTheory
open scoped ContDiff Matrix ComplexConjugate
open MathForCodex1

variable {ι d : Type*} [Fintype ι] [Fintype d]

/-- **The cycle** (`ATONCE_SUPPLEMENT.md` D12, M3): the displacement of coordinate `α = (a, i)` of the
parts from the still arrangement, `δx_α(T) = ε Re(X_α e^{iΩT})`, for a complex amplitude list `X`, a
frequency `Ω` and a size `ε`. A definition. -/
noncomputable def cycleMotion (X : ι × d → ℂ) (Ω ε : ℝ) (α : ι × d) (T : ℝ) : ℝ :=
  ε * (X α * Complex.exp (Complex.I * Ω * T)).re

/-- **The velocity of the cycle**: `ε Re(iΩ X_α e^{iΩT})` (its derivative: conjunct (o) of
`causal_response_cycle`). A definition. -/
noncomputable def cycleVelocity (X : ι × d → ℂ) (Ω ε : ℝ) (α : ι × d) (T : ℝ) : ℝ :=
  ε * (Complex.I * Ω * X α * Complex.exp (Complex.I * Ω * T)).re

/-- **The work of the law over one period** (`ATONCE_SUPPLEMENT.md` M1, M3): for a law of what acts,
written as a map from the displacement history `δx` to what acts on each coordinate of each part,
`Γ(ε) = ∫ over one period of Σ_α F_α(T) · v_α(T)` on the cycle. By `cycle_amount_eq_mismatch_work`
(M1) it is what the agent takes up over the period. A definition. -/
noncomputable def cycleWork (law : (ι × d → ℝ → ℝ) → ι × d → ℝ → ℝ) (X : ι × d → ℂ)
    (Ω ε T₀ : ℝ) : ℝ :=
  ∫ T in T₀..T₀ + 2 * Real.pi / Ω,
    ∑ α, law (cycleMotion X Ω ε) α T * cycleVelocity X Ω ε α T

/-- **The matrix `A(Ω) = (K̂(Ω) − K̂(Ω)^H)/(2i)`** of the kernels `k_αβ` of a linear response
(`ATONCE_SUPPLEMENT.md` D13): `hermPart` of the matrix of their Fourier transforms `kernelFT`. A
definition. -/
noncomputable def responseMatrix (ρ : ι × d → ι × d → ℕ → Measure ℝ)
    (m : ι × d → ι × d → ℕ → ℝ → ℝ) (J : ℕ) (Ω : ℝ) : Matrix (ι × d) (ι × d) ℂ :=
  hermPart (Matrix.of fun α β => kernelFT (ρ α β) (m α β) J Ω)

omit [Fintype ι] [Fintype d] in
/-- A step: the velocity of the cycle is the derivative of its displacement. Mathematics. -/
theorem hasDerivAt_cycleMotion (X : ι × d → ℂ) (Ω ε : ℝ) (α : ι × d) (T : ℝ) :
    HasDerivAt (cycleMotion X Ω ε α) (cycleVelocity X Ω ε α T) T := by
  have h1 : HasDerivAt (fun z : ℂ => X α * Complex.exp (Complex.I * Ω * z))
      (X α * (Complex.exp (Complex.I * Ω * (T : ℂ)) * (Complex.I * Ω))) (T : ℂ) := by
    have := ((hasDerivAt_id (T : ℂ)).const_mul (Complex.I * (Ω : ℂ))).cexp
    simpa using this.const_mul (X α)
  have h2 := (h1.real_of_complex).const_mul ε
  unfold cycleMotion cycleVelocity
  convert h2 using 2
  congr 1
  ring

/-- A step: for a real kernel, `K̂(−Ω)` is the conjugate of `K̂(Ω)`. Mathematics. -/
theorem kernelFT_neg (ρ : ℕ → Measure ℝ) (m : ℕ → ℝ → ℝ) (J : ℕ) (Ω : ℝ) :
    kernelFT ρ m J (-Ω) = conj (kernelFT ρ m J Ω) := by
  unfold kernelFT
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∀ σ : ℝ, (m j σ : ℂ) * Complex.exp (-(Complex.I * ((-Ω : ℝ) : ℂ) * σ)) =
      conj ((m j σ : ℂ) * Complex.exp (-(Complex.I * (Ω : ℂ) * σ))) := by
    intro σ
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have h2 : (Complex.I * ((-Ω : ℝ) : ℂ)) = conj (Complex.I * (Ω : ℂ)) := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have h3 : ∫ σ, (m j σ : ℂ) * Complex.exp (-(Complex.I * ((-Ω : ℝ) : ℂ) * σ)) ∂(ρ j) =
      conj (∫ σ, (m j σ : ℂ) * Complex.exp (-(Complex.I * (Ω : ℂ) * σ)) ∂(ρ j)) := by
    rw [← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall h1)
  rw [h3, h2, ← map_pow, ← map_mul]

/-- A step: the Fourier transform of a kernel of finite order is continuous in the frequency.
Mathematics (dominated convergence). -/
theorem continuous_kernelFT (ρ : ℕ → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (m : ℕ → ℝ → ℝ) (hm : ∀ j, Integrable (m j) (ρ j)) (J : ℕ) :
    Continuous (kernelFT ρ m J) := by
  unfold kernelFT
  refine continuous_finsetSum _ fun j _ => ?_
  refine Continuous.mul (by fun_prop) ?_
  refine continuous_of_dominated (bound := fun σ => |m j σ|) (fun Ω => ?_) (fun Ω => ?_)
    (hm j).abs ?_
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable (hm j).aestronglyMeasurable).mul
      (by fun_prop : Continuous fun σ : ℝ => Complex.exp (-(Complex.I * Ω * σ))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun σ => ?_
    rw [norm_mul, Complex.norm_exp]
    simp
  · exact Filter.Eventually.of_forall fun σ => by fun_prop

/-- A step: an entry of `hermPart`. Mathematics. -/
theorem hermPart_apply {κ : Type*} (K : Matrix κ κ ℂ) (α β : κ) :
    hermPart K α β = (2 * Complex.I)⁻¹ * (K α β - conj (K β α)) := by
  unfold hermPart
  rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul]
  rfl

/-- A step: `hermPart K` is Hermitian. Mathematics. -/
theorem conj_hermPart_apply {κ : Type*} (K : Matrix κ κ ℂ) (α β : κ) :
    conj (hermPart K α β) = hermPart K β α := by
  rw [hermPart_apply, hermPart_apply]
  simp only [map_mul, map_inv₀, map_sub, Complex.conj_conj, Complex.conj_I, map_ofNat]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  ring

/-- A step: a kernel of finite order whose Fourier transform is zero at every frequency pairs to zero
with every smooth function of compact support (`kernelPairing_eq_of_kernelFT_eq`, GL5.4, with the zero
kernel). Mathematics. -/
theorem kernel_zero_of_FT_zero (ρ : ℕ → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (m : ℕ → ℝ → ℝ) (hm : ∀ j, Integrable (m j) (ρ j)) (J : ℕ)
    (h : ∀ Ω, kernelFT ρ m J Ω = 0) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → kernelPairing ρ m J φ = 0 := by
  intro φ hφ hφs
  have hz : ∀ Ω, kernelFT ρ m J Ω = kernelFT (fun _ => (0 : Measure ℝ)) (fun _ _ => 0) 0 Ω := by
    intro Ω; rw [h Ω]; simp [kernelFT]
  have := kernelPairing_eq_of_kernelFT_eq ρ (fun _ => (0 : Measure ℝ)) m (fun _ _ => 0) hm
    (fun _ => integrable_zero _ _ _) J 0 hz φ hφ hφs
  rw [this]
  simp [kernelPairing]

/-- **GL-5, Theorem M3 (with M4 (a) completed): under every delayed law with a linear response, the
work per period of a sinusoidal cycle is `π X^H A(Ω) X` in the limit of small cycles; where some part
responds to the motion of another, some small cycle changes the amount by the same nonzero `Γ` every
period; and where each part's own response is at once, some small cycle gains**
(`ATONCE_SUPPLEMENT.md` 3.2, Theorems M3 (i) to (iii) and M4 (a); `MATH_FOR_CODEX_1.md`, sections 3,
8 and 9, item 2).

For every finite set `ι` of parts and every finite set `d` of coordinates (an orthonormal basis of
the places; three distance coordinates are one instance), every law of what acts on the cycles about
a still arrangement (`law`: what acts on coordinate `α` at `T` for the displacement history `δx`),
with

* `hLR`: a linear response at the still arrangement (LR, D13: HYPOTHESIS, UNTRACED, a restriction of
  the class 𝔇 examined): what acts is the constant output `F₀`, plus the kernels' response
  `Σ_β k_αβ ∗ δx_β`, plus a remainder `rem`; each kernel `k_αβ = Σ_{j ≤ J} ∂^j (m_αβj ρ_αβj)` is a
  finite sum of derivatives of finite measures with integrable densities (`hm`; velocity terms are
  inside it, as derivatives). THE CLASS: every such finite sum, at every finite order `J`; D13's wider
  wording, "tempered distributions of finite order with continuous Fourier transforms", is NOT covered
  (a kernel that is no finite sum of derivatives of finite measures, for one a density that is not
  absolutely integrable but has a continuous Fourier transform, is outside it; for such a kernel the
  response to a sinusoid is not an absolutely convergent integral: `MATH_FOR_CODEX_1.md`, section 9,
  item 2). This statement says less than D13 there;
* `hrem`, `hrem_int`: LR's remainder on the cycles is of size `|ε| η(ε)` with `η → 0` (D13's
  `sup|r| / (sup|δx| + sup|δẋ|) → 0`, read on the cycles of each `X`, `Ω`), and integrable over a
  period (LR, HYPOTHESIS, UNTRACED; mathematics for the integrability);
* `hτ`, `hcausal`: what part `b` does acts on part `a ≠ b` only after `τ_ab > 0` (the class 𝔇 for the
  derivative of the law: the premise of general relativity under test, never a premise of ours);

it gives:

* (o) the velocity of the cycle is the derivative of its displacement (mathematics);
* (i) the work per period of the linear part on the cycle of size one is exactly `π Re(X^H A(Ω) X)`,
  `A(Ω) = (K̂(Ω) − K̂(Ω)^H)/(2i)` (`period_integral_kernelResponse`, GL5.3; M3 (i));
* (i′) for every cycle, `Γ(ε)/ε² → π Re(X^H A(Ω) X)` as `ε → 0` (`period_integral_div_sq_tendsto`,
  GL5.7: `F₀` does no work over a period and the remainder does `o(ε²)`; M3 (i));
* (ii) if `A(Ω)` has a zero entry between coordinates of two different parts at every `Ω`, their cross
  kernel is zero: its Fourier transform is zero at every frequency and it pairs to zero with every
  smooth function of compact support (`kernelFT_eq_zero_of_eq_conj`, GL5.5; `kernel_zero_of_FT_zero`;
  M3 (ii), its half for `a ≠ b`). The other half of M3 (ii), that an own kernel `k_aa` with `A ≡ 0` is
  a finite sum `Σ_j c_j δ^(j)` with `c_j = (−1)^j c_j^T`, is NOT stated here: the stub asks the cross
  half only, and the library has no statement on kernels carried by a point; its converse (R′'s
  form gives zero own blocks) is `responseMatrix_own_zero_of_instant`;
* (iii) if some cross kernel `k_αβ` of two different parts is not zero (it pairs to a nonzero number
  with some smooth function of compact support: some part responds to the motion of another), there
  are `Ω > 0` and `X` with `Re(X^H A(Ω) X) ≠ 0`, and for every start `T₀` and every small enough
  `ε ≠ 0` the work `Γ(ε)` of the law over the period is not zero and has the sign of
  `Re(X^H A(Ω) X)` (`exists_re_hermPart_form_ne_zero`, GL5.6; M3 (iii));
* (iv) at every `Ω > 0` at which every part's own block of `A(Ω)` is zero (R′, D13: HYPOTHESIS,
  UNTRACED, each part's own response at once, doing no work over a cycle; R′ on the kernels gives it:
  `responseMatrix_own_zero_of_instant`)
  and `A(Ω) ≠ 0`, there is `X` with `Re(X^H A(Ω) X) > 0` and, for every start and every small enough
  `ε ≠ 0`, `Γ(ε) > 0` (`instant_self_response_machine`, GL-6, through `ι := ι × d`, `E := ℂ`; M4 (a)).

Reading (M1, M3, M4 with H1): by `cycle_amount_eq_mismatch_work` (M1: A4, IMPORT; H2, HYPOTHESIS; H5,
UNTRACED; TI, UNTRACED, for "the same every period") the agent takes up `Γ` in each period while the
parts' own amount returns; with H1 (only bodies, the agent among them, and light hold energy:
HYPOTHESIS) the total amount after each period differs from before by `Γ`, so in (iii) A3.1 fails
over the cycles, and in (iv) the total amount grows by `Γ > 0` every period: the author's machine.
Without H1, an entry beside the bodies takes up `−Γ` (section 5 of the supplement). Under the at-once
law every `Γ` is zero (`cycle_amount_eq_mismatch_work`, its third conjunct; M2).

Class: GENERAL in its class (every number of parts, every number of coordinates, every law with a
linear response whose kernels are finite sums of derivatives of finite measures, every causal
support, every cycle, every `Ω > 0`); no body, number of bodies or place is named; no approximation:
(i′) is an exact limit, and (iii), (iv) draw exact conclusions from it for every small enough `ε`.
Which of Einstein's objects it tests: none of the three (not his test, not his one fixed number, not
a solution). The premise of general relativity it touches, as a premise: a change of a body acts on
the others only after the time light takes (𝔇), with an entry for the clocks and rulers that holds
energy (his (8) and (8a), 25 November 1915, p. 846: IMPORT, comparison side, never a hypothesis
here). With H1, every such law with a linear response in which some part responds to another
changes the amount over some small cycle, the same amount every period. A member of the class: one
part (`ι` with one element), one coordinate, `J = 0`, `ρ = dirac 0`, `m = 0`, `F₀ = 0`, `law = 0`,
`rem = 0`, `η = 0` (every hypothesis holds; `hcausal` is empty); the pure placement law of
`two_surfaces_cycle` (`Proofs/Instances/Machine.lean`) is a member with every part. Gate: G1 Document
5, 3.5 (M3; the machine); G2 none on file (the library's lemmas are mathematics; `cycle_amount_eq_mismatch_work`
and `instant_self_response_machine` are called); G3 GENERAL in its class; G4 pass (no place singled
out); G5 pass (the "delayed laws that lose" of a hostile reader are `own_loss_small_cycles_lose`);
G6 weaker than D13 for the kernels outside the class and than M3 (ii) for the own kernels, said
above; G7 needed by M3, M4 and the machine; G8 N; G9 `ATONCE_SUPPLEMENT.md` 3.2, M3. -/
theorem causal_response_cycle
    (ρ : ι × d → ι × d → ℕ → Measure ℝ) [∀ α β j, IsFiniteMeasure (ρ α β j)]
    (m : ι × d → ι × d → ℕ → ℝ → ℝ) (hm : ∀ α β j, Integrable (m α β j) (ρ α β j)) (J : ℕ)
    (F₀ : ι × d → ℝ) (law rem : (ι × d → ℝ → ℝ) → ι × d → ℝ → ℝ)
    (hLR : ∀ δx α T, law δx α T =
      F₀ α + ∑ β, kernelResponse (ρ α β) (m α β) J (δx β) T + rem δx α T)
    (hrem : ∀ (X : ι × d → ℂ) (Ω : ℝ), 0 < Ω → ∃ η : ℝ → ℝ, Tendsto η (𝓝[≠] 0) (𝓝 0) ∧
      ∀ ε, ε ≠ 0 → ∀ α T, |rem (cycleMotion X Ω ε) α T| ≤ |ε| * η ε)
    (hrem_int : ∀ (X : ι × d → ℂ) (Ω ε : ℝ) (α : ι × d) (a b : ℝ),
      IntervalIntegrable (rem (cycleMotion X Ω ε) α) volume a b)
    (τ : ι → ι → ℝ) (hτ : ∀ a b, a ≠ b → 0 < τ a b)
    (hcausal : ∀ a b, a ≠ b → ∀ i j k, ρ (a, i) (b, j) k (Set.Iio (τ a b)) = 0) :
    -- (o) the velocity of the cycle
    (∀ (X : ι × d → ℂ) (Ω ε : ℝ) (α : ι × d) (T : ℝ),
      HasDerivAt (cycleMotion X Ω ε α) (cycleVelocity X Ω ε α T) T) ∧
    -- (i) the linear part's work per period, exactly
    (∀ (X : ι × d → ℂ) (Ω T₀ : ℝ), 0 < Ω →
      ∫ T in T₀..T₀ + 2 * Real.pi / Ω,
          ∑ α, (∑ β, kernelResponse (ρ α β) (m α β) J (cycleMotion X Ω 1 β) T) *
            cycleVelocity X Ω 1 α T =
        Real.pi * (star X ⬝ᵥ (responseMatrix ρ m J Ω *ᵥ X)).re) ∧
    -- (i′) the law's work per period over ε², in the limit of small cycles
    (∀ (X : ι × d → ℂ) (Ω T₀ : ℝ), 0 < Ω →
      Tendsto (fun ε => cycleWork law X Ω ε T₀ / ε ^ 2) (𝓝[≠] 0)
        (𝓝 (Real.pi * (star X ⬝ᵥ (responseMatrix ρ m J Ω *ᵥ X)).re))) ∧
    -- (ii) A(Ω) zero at every Ω between two parts: their cross kernel is zero
    (∀ a b, a ≠ b → ∀ i j, (∀ Ω, responseMatrix ρ m J Ω (a, i) (b, j) = 0) →
      (∀ Ω, kernelFT (ρ (a, i) (b, j)) (m (a, i) (b, j)) J Ω = 0) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        kernelPairing (ρ (a, i) (b, j)) (m (a, i) (b, j)) J φ = 0) ∧
    -- (iii) some cross kernel not zero: a cycle that changes the amount, one sign, every small ε
    ((∃ a b, a ≠ b ∧ ∃ i j, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        kernelPairing (ρ (a, i) (b, j)) (m (a, i) (b, j)) J φ ≠ 0) →
      ∃ Ω, 0 < Ω ∧ ∃ X : ι × d → ℂ, (star X ⬝ᵥ (responseMatrix ρ m J Ω *ᵥ X)).re ≠ 0 ∧
        ∀ T₀, ∀ᶠ ε in 𝓝[≠] 0, cycleWork law X Ω ε T₀ ≠ 0 ∧
          SignType.sign (cycleWork law X Ω ε T₀) =
            SignType.sign ((star X ⬝ᵥ (responseMatrix ρ m J Ω *ᵥ X)).re)) ∧
    -- (iv) each part's own block of A(Ω) zero and A(Ω) ≠ 0: a cycle on which the agent gains
    (∀ Ω, 0 < Ω → (∀ a i j, responseMatrix ρ m J Ω (a, i) (a, j) = 0) →
      responseMatrix ρ m J Ω ≠ 0 →
      ∃ X : ι × d → ℂ, 0 < (star X ⬝ᵥ (responseMatrix ρ m J Ω *ᵥ X)).re ∧
        ∀ T₀, ∀ᶠ ε in 𝓝[≠] 0, 0 < cycleWork law X Ω ε T₀) := by
  -- the limit, for every cycle
  have hlim : ∀ (X : ι × d → ℂ) (Ω T₀ : ℝ), 0 < Ω →
      Tendsto (fun ε => cycleWork law X Ω ε T₀ / ε ^ 2) (𝓝[≠] 0)
        (𝓝 (Real.pi * (star X ⬝ᵥ (responseMatrix ρ m J Ω *ᵥ X)).re)) := by
    intro X Ω T₀ hΩ
    obtain ⟨η, hη, hb⟩ := hrem X Ω hΩ
    have h := period_integral_div_sq_tendsto ρ m hm J X hΩ T₀ F₀
      (fun ε α T => rem (cycleMotion X Ω ε) α T)
      (fun ε _ α => hrem_int X Ω ε α _ _) η hη hb
    refine h.congr' (Filter.Eventually.of_forall fun ε => ?_)
    unfold cycleWork
    congr 1
    refine intervalIntegral.integral_congr fun T _ => ?_
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hLR]
    rfl
  -- (ii)
  have hii : ∀ a b, a ≠ b → ∀ i j, (∀ Ω, responseMatrix ρ m J Ω (a, i) (b, j) = 0) →
      (∀ Ω, kernelFT (ρ (a, i) (b, j)) (m (a, i) (b, j)) J Ω = 0) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        kernelPairing (ρ (a, i) (b, j)) (m (a, i) (b, j)) J φ = 0 := by
    intro a b hab i j hA
    have hconj : ∀ Ω, kernelFT (ρ (a, i) (b, j)) (m (a, i) (b, j)) J Ω =
        conj (kernelFT (ρ (b, j) (a, i)) (m (b, j) (a, i)) J Ω) := by
      intro Ω
      have h := hA Ω
      rw [responseMatrix, hermPart_apply] at h
      have h2 : (2 * Complex.I)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      have h3 := (mul_eq_zero.mp h).resolve_left h2
      simpa [Matrix.of_apply, sub_eq_zero] using h3
    have hFT := kernelFT_eq_zero_of_eq_conj (ρ (a, i) (b, j)) (ρ (b, j) (a, i))
      (m (a, i) (b, j)) (m (b, j) (a, i)) (hm _ _) (hm _ _) J J
      (add_pos (hτ a b hab) (hτ b a (Ne.symm hab)))
      (hcausal a b hab i j) (hcausal b a (Ne.symm hab) j i) hconj
    exact ⟨hFT, kernel_zero_of_FT_zero _ _ (hm _ _) J hFT⟩
  -- the sign of Γ for small ε, from a nonzero limit
  have hsign : ∀ (X : ι × d → ℂ) (Ω T₀ : ℝ), 0 < Ω →
      (star X ⬝ᵥ (responseMatrix ρ m J Ω *ᵥ X)).re ≠ 0 →
      ∀ᶠ ε in 𝓝[≠] 0, cycleWork law X Ω ε T₀ ≠ 0 ∧
        SignType.sign (cycleWork law X Ω ε T₀) =
          SignType.sign ((star X ⬝ᵥ (responseMatrix ρ m J Ω *ᵥ X)).re) := by
    intro X Ω T₀ hΩ hne
    have hL := hlim X Ω T₀ hΩ
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hε : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ε ≠ 0 := self_mem_nhdsWithin
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hlt : Real.pi * (star X ⬝ᵥ (responseMatrix ρ m J Ω *ᵥ X)).re < 0 :=
        mul_neg_of_pos_of_neg hpi hneg
      filter_upwards [hL.eventually (gt_mem_nhds hlt), hε] with ε h1 h2
      have hε2 : 0 < ε ^ 2 := by positivity
      have hw : cycleWork law X Ω ε T₀ < 0 := by
        have := (div_neg_iff.mp h1)
        rcases this with ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd hε2 (not_lt.mpr h.le)
        · exact h
      exact ⟨hw.ne, by rw [sign_neg hw, sign_neg hneg]⟩
    · have hgt : 0 < Real.pi * (star X ⬝ᵥ (responseMatrix ρ m J Ω *ᵥ X)).re :=
        mul_pos hpi hpos
      filter_upwards [hL.eventually (lt_mem_nhds hgt), hε] with ε h1 h2
      have hε2 : 0 < ε ^ 2 := by positivity
      have hw : 0 < cycleWork law X Ω ε T₀ := (div_pos_iff_of_pos_right hε2).mp h1
      exact ⟨hw.ne', by rw [sign_pos hw, sign_pos hpos]⟩
  refine ⟨hasDerivAt_cycleMotion, ?_, hlim, hii, ?_, ?_⟩
  · -- (i)
    intro X Ω T₀ hΩ
    have h := period_integral_kernelResponse ρ m hm J X hΩ T₀
    rw [responseMatrix, ← h]
    refine intervalIntegral.integral_congr fun T _ => ?_
    refine Finset.sum_congr rfl fun α _ => ?_
    have e1 : ∀ β, cycleMotion X Ω 1 β =
        fun s : ℝ => (X β * Complex.exp (Complex.I * Ω * s)).re := by
      intro β; funext s; simp [cycleMotion]
    simp only [e1, cycleVelocity, one_mul]
  · -- (iii)
    rintro ⟨a, b, hab, i, j, φ, hφ, hφs, hpair⟩
    -- some frequency at which A(Ω)_{(a,i),(b,j)} is not zero
    have hex : ∃ Ω₁, responseMatrix ρ m J Ω₁ (a, i) (b, j) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hpair ((hii a b hab i j hcon).2 φ hφ hφs)
    obtain ⟨Ω₁, hΩ₁⟩ := hex
    have hcont : Continuous fun Ω => responseMatrix ρ m J Ω (a, i) (b, j) := by
      have e : (fun Ω => responseMatrix ρ m J Ω (a, i) (b, j)) = fun Ω =>
          (2 * Complex.I)⁻¹ * (kernelFT (ρ (a, i) (b, j)) (m (a, i) (b, j)) J Ω -
            conj (kernelFT (ρ (b, j) (a, i)) (m (b, j) (a, i)) J Ω)) := by
        funext Ω; rw [responseMatrix, hermPart_apply]; rfl
      rw [e]
      have h1 := continuous_kernelFT (ρ (a, i) (b, j)) (m (a, i) (b, j)) (hm _ _) J
      have h2 := continuous_kernelFT (ρ (b, j) (a, i)) (m (b, j) (a, i)) (hm _ _) J
      exact continuous_const.mul (h1.sub (Complex.continuous_conj.comp h2))
    have hneg : ∀ Ω, responseMatrix ρ m J (-Ω) (a, i) (b, j) =
        -conj (responseMatrix ρ m J Ω (a, i) (b, j)) := by
      intro Ω
      rw [responseMatrix, responseMatrix, hermPart_apply, hermPart_apply]
      simp only [Matrix.of_apply, kernelFT_neg, map_mul, map_inv₀, map_sub, Complex.conj_conj,
        Complex.conj_I, map_ofNat]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp
    obtain ⟨Ω, hΩpos, hΩ⟩ : ∃ Ω, 0 < Ω ∧ responseMatrix ρ m J Ω (a, i) (b, j) ≠ 0 := by
      rcases lt_trichotomy Ω₁ 0 with h | h | h
      · refine ⟨-Ω₁, neg_pos.mpr h, ?_⟩
        rw [hneg]
        simpa using hΩ₁
      · subst h
        have hev : ∀ᶠ Ω in 𝓝 (0 : ℝ), responseMatrix ρ m J Ω (a, i) (b, j) ≠ 0 :=
          hcont.continuousAt.eventually_ne hΩ₁
        have hpos : ∀ᶠ Ω in 𝓝[>] (0 : ℝ), 0 < Ω := eventually_nhdsWithin_of_forall fun _ hx => hx
        have hev' : ∀ᶠ Ω in 𝓝[>] (0 : ℝ), 0 < Ω ∧ responseMatrix ρ m J Ω (a, i) (b, j) ≠ 0 :=
          hpos.and (hev.filter_mono nhdsWithin_le_nhds)
        exact hev'.exists
      · exact ⟨Ω₁, h, hΩ₁⟩
    have hAne : hermPart (Matrix.of fun α β => kernelFT (ρ α β) (m α β) J Ω) ≠ 0 := by
      intro h0
      apply hΩ
      rw [responseMatrix, h0]
      rfl
    obtain ⟨X, hX⟩ := exists_re_hermPart_form_ne_zero hAne
    exact ⟨Ω, hΩpos, X, hX, fun T₀ => hsign X Ω T₀ hΩpos hX⟩
  · -- (iv): M4 (a) with M3
    intro Ω hΩ hdiag hne
    classical
    set H := responseMatrix ρ m J Ω with hHdef
    let A : ι × d → ι × d → ℂ →L[ℂ] ℂ := fun α β => H α β • ContinuousLinearMap.id ℂ ℂ
    have hH : ∀ α β (x y : ℂ), inner ℂ (A α β x) y = inner ℂ x (A β α y) := by
      intro α β x y
      show inner ℂ (H α β * x) y = inner ℂ x (H β α * y)
      rw [RCLike.inner_apply', RCLike.inner_apply', map_mul, hHdef, responseMatrix,
        conj_hermPart_apply]
      ring
    have hAdiag : ∀ α, A α α = 0 := by
      intro α
      have h0 : H α α = 0 := by obtain ⟨a, i⟩ := α; exact hdiag a i i
      refine ContinuousLinearMap.ext fun x => ?_
      show H α α • x = 0
      rw [h0, zero_smul]
    have hAne : ∃ α β, A α β ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hne
      ext α β
      have h := congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) (hcon α β)
      simpa [A] using h
    obtain ⟨⟨X, hX⟩, -⟩ := instant_self_response_machine A hH hAdiag hAne
    have hwf : workForm A X = star X ⬝ᵥ (H *ᵥ X) := by
      unfold workForm
      show ∑ α, ∑ β, inner ℂ (X α) (H α β * X β) = star X ⬝ᵥ (H *ᵥ X)
      simp only [RCLike.inner_apply', dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply,
        RCLike.star_def]
    rw [hwf] at hX
    refine ⟨X, hX, fun T₀ => ?_⟩
    filter_upwards [hsign X Ω T₀ hΩ hX.ne'] with ε h
    have hs := h.2
    rw [sign_pos hX] at hs
    exact sign_eq_one_iff.mp hs

omit [Fintype ι] [Fintype d] in
/-- **R′ on the kernels gives the hypothesis of conjunct (iv) of `causal_response_cycle`**
(`ATONCE_SUPPLEMENT.md` D13, R′, and Theorem M3 (ii), its converse: "each such form gives a Hermitian
`K̂`"; M4 (a): "with R′ in addition, `A(Ω)` has zero diagonal blocks"). If every own kernel `k_aa`
is at once, `Σ_{j ≤ J} c_{a,j} δ^(j)` (`hρ`: its measures are `δ` at `0`), with `c_{a,j}` symmetric
for even `j` and antisymmetric for odd `j` (`hR`: R′, HYPOTHESIS, UNTRACED), then each part's own
block of `A(Ω)` is zero at every `Ω`. Mathematics (the Fourier transform of `δ^(j)` is `(iΩ)^j`).
Class: GENERAL (every number of parts, of coordinates, every order `J`). -/
theorem responseMatrix_own_zero_of_instant
    (ρ : ι × d → ι × d → ℕ → Measure ℝ) (m : ι × d → ι × d → ℕ → ℝ → ℝ) (J : ℕ)
    (hρ : ∀ a i i' j, ρ (a, i) (a, i') j = Measure.dirac 0)
    (hR : ∀ a i i' j, m (a, i) (a, i') j 0 = (-1) ^ j * m (a, i') (a, i) j 0) (Ω : ℝ) :
    ∀ a i i', responseMatrix ρ m J Ω (a, i) (a, i') = 0 := by
  intro a i i'
  have hFT : ∀ i₁ i₂, kernelFT (ρ (a, i₁) (a, i₂)) (m (a, i₁) (a, i₂)) J Ω =
      ∑ j ∈ Finset.range (J + 1), (Complex.I * Ω) ^ j * (m (a, i₁) (a, i₂) j 0 : ℂ) := by
    intro i₁ i₂
    unfold kernelFT
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hρ, integral_dirac]
    simp
  have key : ∀ (z : ℂ) (c : ℝ) (j : ℕ), z ^ j * (((-1) ^ j * c : ℝ) : ℂ) - conj (z ^ j * (c : ℂ)) =
      (z ^ j * (-1) ^ j - conj z ^ j) * c := by
    intro z c j
    simp only [map_mul, map_pow, Complex.conj_ofReal]
    push_cast
    ring
  have hz : conj (Complex.I * (Ω : ℂ)) = -1 * (Complex.I * Ω) := by
    simp [Complex.conj_ofReal]
  rw [responseMatrix, hermPart_apply]
  simp only [Matrix.of_apply]
  rw [hFT, hFT, map_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_zero, mul_zero]
  intro j _
  rw [hR a i i' j, key, hz, mul_pow (-1 : ℂ)]
  ring

end ResponseKernels

end Proofs.General.AtOnceCycles

/-! ## The axioms of every theorem -/

#print axioms Proofs.General.AtOnceCycles.cycle_amount_eq_mismatch_work
#print axioms Proofs.General.AtOnceCycles.momentum_rate_eq_mismatch_sum
#print axioms Proofs.General.AtOnceCycles.momentum_same_on_interval
#print axioms Proofs.General.AtOnceCycles.ne_zero_after_of_deriv
#print axioms Proofs.General.AtOnceCycles.instrument_registers_at_once
#print axioms Proofs.General.AtOnceCycles.re_inner_self_eq
#print axioms Proofs.General.AtOnceCycles.sum_single_single
#print axioms Proofs.General.AtOnceCycles.workForm_two
#print axioms Proofs.General.AtOnceCycles.instant_self_response_machine
#print axioms Proofs.General.AtOnceCycles.norm_block_le
#print axioms Proofs.General.AtOnceCycles.own_loss_small_cycles_lose
#print axioms Proofs.General.AtOnceCycles.momentum_every_time_local_balance
#print axioms Proofs.General.AtOnceCycles.balance_near_one_part
#print axioms Proofs.General.AtOnceCycles.local_balance_no_exchange
#print axioms Proofs.General.AtOnceCycles.periodic_every_time_no_momentum_exchange
#print axioms Proofs.General.AtOnceCycles.periodic_every_time_no_exchange
#print axioms Proofs.General.AtOnceCycles.hasDerivAt_cycleMotion
#print axioms Proofs.General.AtOnceCycles.kernelFT_neg
#print axioms Proofs.General.AtOnceCycles.continuous_kernelFT
#print axioms Proofs.General.AtOnceCycles.hermPart_apply
#print axioms Proofs.General.AtOnceCycles.conj_hermPart_apply
#print axioms Proofs.General.AtOnceCycles.kernel_zero_of_FT_zero
#print axioms Proofs.General.AtOnceCycles.causal_response_cycle
#print axioms Proofs.General.AtOnceCycles.responseMatrix_own_zero_of_instant
