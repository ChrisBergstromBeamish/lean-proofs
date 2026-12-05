import Mathlib
import Proofs.General.Motion

/-!
# Circumstance (ii): under the conservation laws every change acts at once

Module `Proofs.General.AtOnce` (LEAN-ATONCE, Document 5, 3 December 2026). Imports Mathlib and
`Proofs.General.Motion` (M-6 (i) `torques_sum_zero`, `momentAB`, `rotAbout`). No existing file is
changed. The derivation
is `doc5\derive\ATONCE_GENERAL.md` (DERIVE-ATONCE, corrected by ATONCE-FIX after its independent
check CHECK-ATONCE); the targets are its section 5, as `reviews\ATONCE-FIX_HANDBACK.md` section 2
states them. The physics proof of each theorem is the result of the derivation's section 3 that the
theorem's docstring names.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last section
prints the axioms of every theorem.

The author (3 December 2026, msg_1249): "Yes, which implies nothing can change (their can be no motion). But, let's prove it."

The author (3 December 2026, msg_1256): "We need to simply state what the math and physics say, and why they say it."

The author (3 December 2026, msg_1198): "Every lean proof must prove that it is general."

## The claims

* **`circumstance_implies_no_motion`, Theorem S.** His implication, proved as he wrote it, with no
  hypothesis of physics: if at every moment every two parts stay at their places throughout the
  light-time between them before that moment, no part moves.
* **`energy_rate_eq_mismatch_power`, L2 (the energy line).** For every law of what acts, the rate of
  the amount of energy held by the bodies with the potential-energy entry is the power of the
  mismatch, `Σ_a w_a · v_a`, with `w_a` what acts on part `a` minus what the present arrangement
  gives it. The momentum line and the turning line of L2 are `shift_identity` (the argument of
  MV-4, `forces_sum_zero`, written in every real inner-product space of places) and
  `torques_sum_zero`, called (in the lemma of Theorem B2), not rewritten.
* **`at_once_from_energy`, Theorem A and Corollary A1.** If the amount of energy is the same at
  every moment, what acts on the parts of a body just after a change of that body that its earlier
  state does not fix does no work along every possible outcome; where the outcomes span every
  direction, what acts on each of its parts is `−∇_a𝒰` of the arrangement at that moment.
* **`delayed_law_breaks_energy` with `coupling_eq_mixed_deriv`, Theorem B, its contrapositive (the
  general counterexample) and Corollary B1.** For every law of the delayed class, with any
  dependence on the present velocities, the four energy rates of Theorem B cannot all be zero where
  a change of body `l` alters what the present arrangement gives the parts of body `k`: the integral
  form at every moment of the window, the derivative form at the change.
* **`delayed_law_leaves_no_potential_coupling` with the lemma `no_coupling_no_action`, Theorem B2.**
  Under a delayed law, with changes possible in every body with outcomes in every direction (the
  outcomes of a body's change that can occur in both histories compared included), conservation of
  the amount of energy leaves the second derivatives of `𝒰` between the parts of different bodies
  zero ((i)), and with R between every two distinct parts ((ii)); then, arrangement by arrangement,
  the present arrangement gives each body no total push and no total turning: no body acts on
  another through the potential energy (the lemma, (1) and (2)); with R, the derivative of `𝒰` is
  zero (the lemma, (3)). With V0 (what acts does not depend on the present velocities), what acts is
  `−∇𝒰` (Corollary A1), so no body acts on another at all; without V0 that does not follow
  (CHECK-B2, correction 4).
* **`delayed_law_breaks_momentum`, Theorem B′.** Its conjuncts (a) to (c), and (d), the widened form
  whose hypotheses take the setting of the split of `delayed_force_changes_momentum` as an instance;
  that theorem's evaluation of the two totals at a chosen arrangement, `(K(1 − q), 0)`, is not
  given by (d).

## The class

Every number `n` of parts (`Fin n`, as `shift_identity` and `torques_sum_zero` are), grouped into
bodies of any shape and any number of parts (every set of parts, every grouping `g`); every real
inner-product space `E` of places (Theorem S: every metric space; Theorem B′: every real normed
space); every potential-energy entry `𝒰` with the derivatives each statement names; every law of
what acts (`F` arbitrary: any dependence on the history, any dependence on the present velocities
where the statement says so); every history and every window. Where a turning enters, a number of
distance coordinates is needed and named: two or more for the total of what acts on a group, three
or more for its total turning (three distance coordinates are the case the author allows, and both
statements cover it). No hypothesis names a body, a centre, a number of bodies, a chosen
arrangement, a chosen clock, a power or a region. `K` and `L` name the sets of the parts of any two
bodies `k` and `l`; `L` here is never the length 2G𝓜/C², and no statement singles out a place: there
is no difference between inside and outside L. Every statement is exact.

## What is tested, and what is not

The premise under test is general relativity's, named in words and never imported as mathematics: a
change of a body acts on the others only after the time light takes between them (the delayed class
𝔇 of D5: what acts on part `a` at `T` is fixed by `a`'s own history up to `T` and by every other
part `b`'s history up to `T − τ_ab`, with any dependence on those histories: earlier velocities, any
number of earlier derivatives, any extrapolation, any memory). It enters only as what the statements
test, through Lemma W (a property of the class 𝔇: within the light-time after a change, nothing
outside the changing body can take part in it), as the hypotheses `hdelay`, `hothers`, `hout` and
the forms of `hR`; it is never a premise of ours. In our own description every change acts at once
(axiom A3.4).

The author (22 November 2026, msg_434): "I think they all change instantanously."

Where a sentence here describes a change that acts only after the light-time, it describes the
premise under test, and says so.

Which of Einstein's objects each result tests (GR_PROMPT.md: his test `∇_μ T^μν = 0`, his one fixed
number, a solution of his equations): Theorem S and L2 test none (mathematics; an identity).
Theorems A, B, B2 and B′ test the premise of a front at the speed of light together with H1 (the
bodies and light hold all the energy; HOLD-P for B′), which his printed (8) and (8a) of 25 November
1915 (Sitzungsberichte, p. 846; `doc3\EXHIBIT.md` A.2) deny by giving the pattern of clocks and
rulers an entry `t^λ_σ` of energy and momentum of its own. Not tested: his test, his one fixed
number, any solution of his equations. Nothing here says that a solution of Einstein's equations
breaks the conservation laws; whether his `t^λ_σ` of (8) and (8a), evaluated on a solution through a
change the earlier state does not fix, takes up exactly the missing amount is not computed.

## Premises, with their labels (each a HYPOTHESIS of the theorems that use it)

Labels as `doc5\derive\ATONCE_GENERAL.md` section 6 gives them; what the mathematics gives with each
and without each is that file's section 10, and each theorem's docstring repeats it for the
hypotheses it uses.

* A3.1, the amount of energy the same at every moment: DEFINITION (axiom A3.1). A3.4, its clause
  ‘the total momentum is the same at every moment’ only: DEFINITION (its clause that what acts is
  set at the same moment is what is proved, never used).
* H1 (HOLD-E), the bodies and light hold all the energy, `E = Σ_a ε_a + 𝒰(x(T)) + E_light`, and
  HOLD-P for the momentum: HYPOTHESIS. Its words and its mathematical form are the session's; the
  hints it is built on are RL-586 (energy) and msg_611's conditional yes (momentum); it is never
  presented as settled. Without it the theorems that use it are false (an entry given to the clocks
  and rulers, `E_cr(T) = −∫ Σ_a w_a·v_a dT`, keeps the amount under every law); what survives
  without it is L2, an identity, which fixes exactly what any other holder must take up.
* H2 (D2), `𝒰` one function of the places of all the parts at the moment, with the derivatives each
  statement names: HYPOTHESIS for ‘a function of the places at T’; DEFINITION for the common shift
  and the common turn (a closed system).
* A4, `dp_a/dT = F_a` and `dε_a/dT = F_a · v_a` between changes: IMPORT (axioms page A4).
* H3 (V0), what acts at a moment does not depend on the present velocities, given the places and the
  earlier history: HYPOTHESIS, UNTRACED (Theorem A only; Theorem B does not use it; in Theorem B2
  (ii) R supplies it for the parts of `l`).
* H4, the outcomes of a change span every direction of the parts' velocities: HYPOTHESIS (supplied
  by special relativity at a place, SA-5, in the exact instances of CHECK-ATONCE k2; its general
  proof for every body in motion is not written). For Theorem B2 (i) it is asked of the outcomes of
  a body's change that can occur both in `α` and in `β` (CHECK-B2, correction 2; it holds when the
  outcome set of a change is fixed by the changing body's own state, a HYPOTHESIS on COL).
* H5 (NL), the change sends out no light, or the light it sends out holds its amount while in flight
  on the window: HYPOTHESIS, UNTRACED (its second form is not derived).
* COL, a change the earlier state does not fix can occur in any body at any moment, and keeps the
  amount of energy and the momentum (the Collapse; registry 2.1); its occurrence OBSERVED in kind,
  no primary observation cited.
* U, a law fixes the motion from its inputs: DEFINITION (it enters through Lemma W).
* R, `F_a(T) = Φ_a(T, x_a(T))`, a part responds where it is, with no memory of its own history after
  the change: HYPOTHESIS, UNTRACED.
* The premise of AT_ONCE_v0.5 named I (the forces among the parts of `l` add to zero at every
  moment): UNTRACED; conjunct (d) of Theorem B′ only.
* CL, the circumstance (every two parts at their places throughout the light-time between them
  before every moment): the antecedent of Theorem S (the session's words, with his yes, msg_1249;
  the mathematical form is the session's). Continuity of the places and distinct places for distinct
  parts: DEFINITION (D7, D1).
* The time: ‘at every moment’ is the time that the observers with no force between them share (HINT,
  msg_611, conditional), a hypothesis of every statement.

General relativity: no statement of it is a premise, and none of its mathematics is used.

## What this module does not show

* The general proof that every body whose momentum in the named time is not zero has the full span
  (H4): exact instances only (CHECK-ATONCE k2). Theorems A and B2 take H4 as a hypothesis.
* The edge of the class 𝒞 for confined spans (`H_ab = ρ_a α_b + β_a ρ_b`): it stays in the physics
  proof; no claim beyond the description of that edge needs it.
* Corollary A2 (confined spans) and what acts while a body's momentum in the named time stays zero:
  not yet understood (the derivation's section 0, item 8).
* (B3) (c), the analytic-continuation law that equals the at-once law on every history with no
  change the earlier state does not fix: it needs analytic solutions of the equations of motion, and
  no claim needs it beyond saying where the absence of motion does not come from.
* ‘No body acts on another at all’ as one Lean statement: it is a transitive argument, made here
  explicit, through `at_once_from_energy` (with V0 and full spans, what acts on the parts of a body
  is `−∇_a𝒰` of the arrangement at that moment) and `no_coupling_no_action` (the present arrangement
  gives that body no total push and no total turning). Without V0 it does not follow (CHECK-B2,
  correction 4: a delayed coupling `v_a × B_a`, which does no work, keeps the amount of energy and
  lets bodies act on each other).
* Whether the conservation of energy, momentum and angular momentum together exclude every coupling
  that depends on the present velocities: not computed (CHECK-B2, section 3.7).
* Each body's own term (CHECK-B2 section 3.5: near each arrangement of a connected open set on which
  (i) holds, `𝒰` is a sum of a term for each body plus a constant): not written in Lean; no target
  asks for it.
* Any statement about a solution of Einstein's equations. -/

open Filter Topology

namespace Proofs.General.AtOnce

open Proofs.FieldEquations
open Proofs.General.Motion

/-! ## 1. L2, the energy line -/

section EnergyLine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **L2, the energy line: under every law, the rate of the amount of energy is the power of the
mismatch** (`doc5\derive\ATONCE_GENERAL.md` section 3, L2; target 1).

For every number `n` of parts, every real inner-product space `E` of places, every motion `x` with
velocities `v`, every list `F` of what acts on the parts (any law: `F` is arbitrary), every own
energy `ε` of the parts, every potential-energy entry `𝒰` with the derivative `𝒰′ T` at the
arrangement `x(T)`, and every set `s` of moments (`s = univ`: the two-sided rate; `s = Ici T`: the
rate just after `T`):

`T ↦ Σ_a ε_a(T) + 𝒰(x(T))` has, at `T` within `s`, the derivative
`Σ_a (⟪F_a, v_a⟫ + 𝒰′(Pi.single a v_a))`, which is `Σ_a w_a · v_a` with `w_a = F_a + ∇_a𝒰(x(T))`
what acts on part `a` minus what the present arrangement gives it.

Hypotheses and labels:
* `hwork`, `dε_a/dT = F_a · v_a`: A4 (IMPORT, axioms page A4).
* `hx`, the places have the velocities `v`: mathematics.
* `hU`, `𝒰` is one function of the places of all the parts at the moment, with its derivative there:
  H2 (HYPOTHESIS; the form of the statement). Without it: if the entry is `𝒰(x(T), η(T))` with `η`
  any quantity fixed by the history, the same steps add the term `∂_η𝒰 · η̇` (the derivation's
  section 10, row H2).

Class: GENERAL (every `n`, every `E`, every law, every motion). Stronger than the target, which is
the instance `s = univ` (checked by the `example` below, word for word as the target states it).
Consequence (the derivation's L2): under the at-once law every mismatch is zero and the amount is
the same at every moment; under any other law the amount changes at exactly this rate. The momentum
and turning lines of L2 are `shift_identity` (the argument of MV-4, written in every real
inner-product space of places; the momentum line whole is `momentum_rate_eq_mismatch_sum`,
`Proofs/General/AtOnceCycles.lean`) and `torques_sum_zero`. Which of Einstein's
objects it tests: none; it is an identity. Gate: G1 L2 (Document 5, Q3; Document 3, result 3); G2
the energy line and the mismatch form are new; G3 GENERAL; G4 no place singled out; G5 the circle of
AT_ONCE is an instance; G6 pass; G7 needed by targets 2 and 3 (the form of their rates); G8 N.
-/
theorem energy_rate_eq_mismatch_power {n : ℕ} (x v F : Fin n → ℝ → E) (ε : Fin n → ℝ → ℝ)
    (𝒰 : (Fin n → E) → ℝ) (𝒰' : ℝ → (Fin n → E) →L[ℝ] ℝ) (T : ℝ) (s : Set ℝ)
    (hU : HasFDerivAt 𝒰 (𝒰' T) (fun a => x a T))
    (hwork : ∀ a, HasDerivWithinAt (ε a) (inner ℝ (F a T) (v a T)) s T)
    (hx : ∀ a, HasDerivWithinAt (x a) (v a T) s T) :
    HasDerivWithinAt (fun T => ∑ a, ε a T + 𝒰 (fun a => x a T))
      (∑ a, (inner ℝ (F a T) (v a T) + 𝒰' T (Pi.single a (v a T)))) s T := by
  have h1 : HasDerivWithinAt (fun T => ∑ a, ε a T) (∑ a, inner ℝ (F a T) (v a T)) s T := by
    have := HasDerivWithinAt.sum (u := Finset.univ) fun a _ => hwork a
    convert this using 1
    funext t
    simp [Finset.sum_apply]
  have hxv : HasDerivWithinAt (fun T => fun a => x a T) (fun a => v a T) s T :=
    hasDerivWithinAt_pi.2 hx
  have h2 : HasDerivWithinAt (fun T => 𝒰 (fun a => x a T)) (𝒰' T (fun a => v a T)) s T :=
    hU.comp_hasDerivWithinAt T hxv
  have hsplit : 𝒰' T (fun a => v a T) = ∑ a, 𝒰' T (Pi.single a (v a T)) := by
    rw [← map_sum]
    congr 1
    exact (Finset.univ_sum_single _).symm
  convert h1.add h2 using 1
  rw [hsplit, Finset.sum_add_distrib]

/-! The target's statement word for word (two-sided derivatives), as the instance `s = univ`. The
check is elaborated at every build and adds no name to the library. -/

example {n : ℕ} (x v F : Fin n → ℝ → E) (ε : Fin n → ℝ → ℝ)
    (𝒰 : (Fin n → E) → ℝ) (𝒰' : ℝ → (Fin n → E) →L[ℝ] ℝ) (T : ℝ)
    (hU : HasFDerivAt 𝒰 (𝒰' T) (fun a => x a T))
    (hwork : ∀ a, HasDerivAt (ε a) (inner ℝ (F a T) (v a T)) T)
    (hx : ∀ a, HasDerivAt (x a) (v a T) T) :
    HasDerivAt (fun T => ∑ a, ε a T + 𝒰 (fun a => x a T))
      (∑ a, (inner ℝ (F a T) (v a T) + 𝒰' T (Pi.single a (v a T)))) T :=
  hasDerivWithinAt_univ.1 (energy_rate_eq_mismatch_power x v F ε 𝒰 𝒰' T Set.univ hU
    (fun a => (hwork a).hasDerivWithinAt) (fun a => (hx a).hasDerivWithinAt))

end EnergyLine

/-! ## 2. Theorem S -/

section TheoremS

/-- **Theorem S: the circumstance implies no motion. His implication, proved as he wrote it**
(`doc5\derive\ATONCE_GENERAL.md` section 3, Theorem S; target 6).

The author (3 December 2026): "Yes, which implies nothing can change (their can be no motion). But, let's prove it."

For every type `ι` of parts, every metric space `P` of places (every real normed space is one),
every `C > 0`, every motion `x` and every light-time `τ`: if the places are continuous, distinct
parts are at distinct places, every part has another part, `τ` is the light-time of D5, and (CL)
holds, then `x a T₁ = x a T₂` for every part `a` and all moments `T₁`, `T₂`: no part moves.

Hypotheses and labels (no hypothesis of physics; no law of what acts and no conservation law is
used):
* `hC`, `C > 0`: the constant `C` named, its value not printed.
* `hcont`, the places are continuous in `T` (D7, the places do not jump): DEFINITION.
* `hdist`, distinct parts are at distinct places at every moment (D1): DEFINITION.
* `hother`, every part has another part: DEFINITION of ‘between the parts’.
* `hτ`, `τ_ab(T) > 0` and `C τ_ab(T) = |x_a(T) − x_b(T − τ_ab(T))|` (D5's light-time): DEFINITION.
* `hcirc`, (CL), the circumstance: at every moment `T`, every two distinct parts `a`, `b` are at
  their places of `T` at every moment `s` with `T − τ_ab(T) ≤ s ≤ T`: the antecedent of the
  implication (the session's words, with his yes of 3 December 2026; this mathematical form is the
  session's).

Route: the shorter one the hand-back names. On (CL) the light-time at every moment is the distance
at that moment divided by `C`; by continuity and distinct places it stays above a positive bound
near every moment `T`, so (CL) at `T` and at the moments just after `T` fixes the place of `a` on a
neighbourhood of `T`: the place of `a` is locally constant on ℝ, and ℝ is connected, so it is
constant. No compact interval and no chain of steps are needed. Only one other part is used for each
part: the statement asks (CL) and distinct places of every pair, and
`circumstance_one_partner_no_motion` asks them of one other part for each part, a stronger
statement of which this one is an instance.

Class: GENERAL (every set of parts with more than one part, every space of places, every continuous
motion); stronger than the target in its space of places (every metric space). Which of Einstein's
objects it tests: none; it is mathematics about the circumstance itself. It does not say that the
conservation laws under a delay exclude motion: they do not ((B3) (c) of the derivation); what they
exclude under a delay is coupling (Theorem B2, `delayed_law_leaves_no_potential_coupling`). Gate: G1
his implication of 3 December 2026 (Document 3, result 3, and CE-3; Document 5); G2 none on file; G3
GENERAL; G4 pass; G5 pass; G6 stronger than the first version (no proof there); G7 needed; G8 N. -/
theorem circumstance_implies_no_motion {ι : Type*} {P : Type*} [MetricSpace P] (C : ℝ)
    (hC : 0 < C) (x : ι → ℝ → P) (τ : ι → ι → ℝ → ℝ)
    (hcont : ∀ a, Continuous (x a))
    (hdist : ∀ a b, a ≠ b → ∀ T, x a T ≠ x b T)
    (hother : ∀ a : ι, ∃ b : ι, b ≠ a)
    (hτ : ∀ (a b : ι) (T : ℝ), a ≠ b →
      0 < τ a b T ∧ C * τ a b T = dist (x a T) (x b (T - τ a b T)))
    (hcirc : ∀ (a b : ι) (T : ℝ), a ≠ b → ∀ s : ℝ, T - τ a b T ≤ s → s ≤ T →
      x a s = x a T ∧ x b s = x b T) :
    ∀ (a : ι) (T₁ T₂ : ℝ), x a T₁ = x a T₂ := by
  intro a
  obtain ⟨b, hba⟩ := hother a
  have hab : a ≠ b := fun h => hba h.symm
  -- on (CL) the light-time at every moment is the distance at that moment divided by `C`
  have hτeq : ∀ T, C * τ a b T = dist (x a T) (x b T) := by
    intro T
    obtain ⟨hpos, heq⟩ := hτ a b T hab
    rw [heq, (hcirc a b T hab (T - τ a b T) le_rfl (by linarith)).2]
  have hloc : IsLocallyConstant (x a) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro T
    set d := dist (x a T) (x b T) with hd
    have hdpos : 0 < d := dist_pos.2 (hdist a b hab T)
    have hcd : Continuous fun s => dist (x a s) (x b s) := (hcont a).dist (hcont b)
    have hev1 : ∀ᶠ s in 𝓝 T, d / 2 < dist (x a s) (x b s) :=
      continuousAt_const.eventually_lt hcd.continuousAt (by simp only [← hd]; linarith)
    have hr : 0 < d / (2 * C) := by positivity
    have hev2 : ∀ᶠ s in 𝓝 T, dist s T < d / (2 * C) := Metric.ball_mem_nhds T hr
    filter_upwards [hev1, hev2] with s hs1 hs2
    rw [Real.dist_eq] at hs2
    have hτs : d / (2 * C) < τ a b s := by
      rw [div_lt_iff₀ (by positivity)]
      have := hτeq s
      nlinarith
    have hτT : d / (2 * C) < τ a b T := by
      rw [div_lt_iff₀ (by positivity)]
      have := hτeq T
      nlinarith
    rcases le_total T s with hTs | hsT
    · have h1 : s - τ a b s ≤ T := by
        have := (abs_lt.1 hs2).2
        linarith
      exact ((hcirc a b s hab T h1 hTs).1).symm
    · have h1 : T - τ a b T ≤ s := by
        have := (abs_lt.1 hs2).1
        linarith
      exact (hcirc a b T hab s h1 hsT).1
  exact fun T₁ T₂ => hloc.apply_eq_of_preconnectedSpace T₁ T₂

end TheoremS

/-! ## 3. The rates just after a moment: the power of the mismatch -/

section Rates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A step: a function with a one-sided derivative just after `T₀` that is zero at `T₀` and on
`(T₀, T₀ + τ)` has that derivative zero (mathematics). -/
theorem rightDeriv_eq_zero_of_vanish {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {f' : F} {T₀ τ : ℝ} (hτ : 0 < τ) (hf : HasDerivWithinAt f f' (Set.Ici T₀) T₀)
    (h0 : f T₀ = 0) (hW : ∀ T ∈ Set.Ioo T₀ (T₀ + τ), f T = 0) : f' = 0 := by
  have hzero : HasDerivWithinAt f 0 (Set.Ici T₀) T₀ := by
    have hc : HasDerivWithinAt (fun _ : ℝ => (0 : F)) 0 (Set.Ici T₀) T₀ :=
      hasDerivWithinAt_const _ _ _
    refine hc.congr_of_eventuallyEq ?_ h0
    have hmem : Set.Ico T₀ (T₀ + τ) ∈ 𝓝[≥] T₀ := Ico_mem_nhdsGE (by linarith)
    filter_upwards [hmem] with T hT
    rcases eq_or_lt_of_le hT.1 with h | h
    · rw [← h, h0]
    · exact hW T ⟨h, hT.2⟩
  exact (uniqueDiffWithinAt_Ici T₀).eq_deriv _ hf hzero

/-- **The power of the mismatch** (D3 with L2): for the list `F` of what acts on the parts, the
derivative `𝒰′` of the potential-energy entry at the arrangement and the list `v` of the parts'
velocities, `Σ_a (⟪F_a, v_a⟫ + 𝒰′(Pi.single a v_a))`, which is `Σ_a w_a · v_a` with `w_a` what acts
on part `a` minus what the present arrangement gives it. DEFINITION. By L2
(`energy_rate_eq_mismatch_power`) it is the rate of the amount of energy held by the bodies with the
potential-energy entry. -/
def mismatchPower {n : ℕ} (F : Fin n → E) (𝒰' : (Fin n → E) →L[ℝ] ℝ) (v : Fin n → E) : ℝ :=
  ∑ a, (inner ℝ (F a) (v a) + 𝒰' (Pi.single a (v a)))

/-- The lists of velocity changes on the parts of `K` only (zero on every other part). A definition.
-/
def supportedOn {n : ℕ} (K : Finset (Fin n)) : Submodule ℝ (Fin n → E) where
  carrier := {z | ∀ a ∉ K, z a = 0}
  add_mem' := by
    intro z z' hz hz' a ha
    simp [hz a ha, hz' a ha]
  zero_mem' := by
    intro a _
    rfl
  smul_mem' := by
    intro c z hz a ha
    simp [hz a ha]

/-- A step: the power of the mismatch adds over velocity lists (mathematics). -/
theorem mismatchPower_add {n : ℕ} (F : Fin n → E) (𝒰' : (Fin n → E) →L[ℝ] ℝ)
    (v z : Fin n → E) :
    mismatchPower F 𝒰' (v + z) = mismatchPower F 𝒰' v + mismatchPower F 𝒰' z := by
  simp only [mismatchPower, Pi.add_apply, inner_add_right, Pi.single_add, map_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- A step: the power of the mismatch scales with the velocity list (mathematics). -/
theorem mismatchPower_smul {n : ℕ} (F : Fin n → E) (𝒰' : (Fin n → E) →L[ℝ] ℝ)
    (c : ℝ) (v : Fin n → E) :
    mismatchPower F 𝒰' (c • v) = c * mismatchPower F 𝒰' v := by
  simp only [mismatchPower, Pi.smul_apply, inner_smul_right, Pi.single_smul', map_smul,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The power of the mismatch as a linear map of the velocity list. A definition. -/
def mismatchPowerL {n : ℕ} (F : Fin n → E) (𝒰' : (Fin n → E) →L[ℝ] ℝ) :
    (Fin n → E) →ₗ[ℝ] ℝ where
  toFun := mismatchPower F 𝒰'
  map_add' := mismatchPower_add F 𝒰'
  map_smul' c v := by simp [mismatchPower_smul]

/-- A step: for a list that is zero outside the parts of `K`, the power of the mismatch is the sum
over the parts of `K` (mathematics). -/
theorem mismatchPower_supported {n : ℕ} (F : Fin n → E) (𝒰' : (Fin n → E) →L[ℝ] ℝ)
    (K : Finset (Fin n)) (z : Fin n → E) (hz : ∀ a ∉ K, z a = 0) :
    mismatchPower F 𝒰' z = ∑ a ∈ K, (inner ℝ (F a) (z a) + 𝒰' (Pi.single a (z a))) := by
  unfold mismatchPower
  symm
  apply Finset.sum_subset (Finset.subset_univ K)
  intro a _ ha
  simp [hz a ha]

/-- A step: a continuous linear map applied to a list that is zero outside the parts of `K` is the
sum over the parts of `K` of its values on the single entries (mathematics). -/
theorem clm_apply_supported {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : (Fin n → E) →L[ℝ] G) (K : Finset (Fin n)) (z : Fin n → E) (hz : ∀ a ∉ K, z a = 0) :
    L z = ∑ a ∈ K, L (Pi.single a (z a)) := by
  conv_lhs => rw [← Finset.univ_sum_single z]
  rw [map_sum]
  symm
  apply Finset.sum_subset (Finset.subset_univ K)
  intro a _ ha
  simp [hz a ha]

/-! ## 4. Theorem A and Corollary A1 -/

/-- **Theorem A and Corollary A1: what acts just after a change is fixed by the arrangement at that
moment** (`doc5\derive\ATONCE_GENERAL.md` section 3, Theorem A, Corollary A1; target 2).

The setting: a history `H` and its extension `H′` by a change of body `k` (parts `K`) at the moment
`T` that the earlier state does not fix. Just after `T`: the places are those of `T` in both (they
do not jump), `𝒰′` is the derivative of `𝒰` there, `v` is the velocity list in `H`, `v + z` in `H′`
for an outcome difference `z` of the change (zero off `K`), `F` is what acts on the parts in `H` and
`F′ z` in `H′`. The rate of the amount of energy just after `T` is `mismatchPower` (L2,
`energy_rate_eq_mismatch_power` with `s = Ici T`). The statement itself holds no moment, no history
and no window: it is linear algebra on the lists `F`, `F′ z`, `v`, `z`, the derivative `𝒰′` and the
set `Z`. The moment `T`, the histories `H`, `H′` and the change enter only through how its
hypotheses are read: `hvel` as the change of `k`'s parts, `hsame` as V0 just after `T`, `hE` as
A3.1 just after `T` in both histories through L2.

For every number `n` of parts, every real inner-product space `E`, every set `K` of parts, every set
`Z` of outcome differences:
* the linear map `z ↦ Σ_{a∈K} (⟪F_a, z_a⟫ + 𝒰′(Pi.single a z_a))` (the power of the mismatch on the
  outcome) vanishes on the span of `Z`;
* if that span holds every list on `K` (`hspan`), then `⟪F_a, u⟫ = −𝒰′(Pi.single a u)` for every
  part `a` of `K` and every direction `u`, that is `F_a = −∇_a𝒰(x(T))`; and `F_a = −g_a` for every
  list `g` of vectors with `⟪g_a, w⟫ = 𝒰′(Pi.single a w)` (the vectors `∇_a𝒰`).

Hypotheses and labels (each a HYPOTHESIS of this theorem):
* `hvel`, the change is a change of `k`'s parts: D7 with COL (the Collapse).
* `hsame`, what acts just after `T` is the same in `H` and `H′`: H3, V0 (HYPOTHESIS, UNTRACED).
  Without it: the mismatch is shown only to do no work at every velocity list a change can produce;
  a part on which it does no work is not fixed by the energy (section 10, row H3).
* `hE`, the rate of the amount of energy is zero just after `T` in `H` and in every `H′`: A3.1
  (DEFINITION) with H1, HOLD-E (HYPOTHESIS; the session's form; hints: the author's words of 7 November 2026 and his conditional yes), H2
  (HYPOTHESIS) and H5, NL (HYPOTHESIS, UNTRACED). Without H1 the conclusion is false: an entry given
  to the clocks and rulers can take up the rate (section 10, row H1).
* `hspan` (second conjunct only), H4, full span (HYPOTHESIS; supplied by special relativity at a
  place, SA-5, in the exact instances of CHECK-ATONCE k2). Without it the first conjunct is what
  stands: fixed up to the directions the outcomes do not reach (Corollary A2: one common
  acceleration per body for the confined span).

Class: GENERAL in its class (every `n`, every `K`, every outcome set, every law with V0). The single
change of the target is the instance `Z = {z}`. Which of Einstein's objects it tests: the premise of
a front at the speed of light, on H1; not his test, not his one fixed number, not a solution, not
his `t^λ_σ` (with `t^λ_σ` as an entry, H1 is not the hypothesis). Gate: G1 Document 5's title and
Q1, Document 3 result 3; G2 none on file general; G3 GENERAL in its class; G4 pass; G6 stronger than
FC58 and AT_ONCE part 5; G7 the title's carrier, needed by Theorem B2 (ii); G8 N. -/
theorem at_once_from_energy {n : ℕ} (K : Finset (Fin n)) (F : Fin n → E)
    (F' : (Fin n → E) → Fin n → E) (v : Fin n → E) (𝒰' : (Fin n → E) →L[ℝ] ℝ)
    (Z : Set (Fin n → E))
    (hvel : ∀ z ∈ Z, ∀ a ∉ K, z a = 0)
    (hsame : ∀ z ∈ Z, F' z = F)
    (hE : mismatchPower F 𝒰' v = 0 ∧ ∀ z ∈ Z, mismatchPower (F' z) 𝒰' (v + z) = 0) :
    (∀ z ∈ Submodule.span ℝ Z,
      ∑ a ∈ K, (inner ℝ (F a) (z a) + 𝒰' (Pi.single a (z a))) = 0) ∧
    ((∀ z : Fin n → E, (∀ a ∉ K, z a = 0) → z ∈ Submodule.span ℝ Z) →
      (∀ a ∈ K, ∀ u : E, inner ℝ (F a) u = -𝒰' (Pi.single a u)) ∧
      (∀ g : Fin n → E, (∀ (a : Fin n) (w : E), inner ℝ (g a) w = 𝒰' (Pi.single a w)) →
        ∀ a ∈ K, F a = -g a)) := by
  have hker : Submodule.span ℝ Z ≤ LinearMap.ker (mismatchPowerL F 𝒰') := by
    rw [Submodule.span_le]
    intro z hz
    have h1 := hE.2 z hz
    rw [hsame z hz, mismatchPower_add, hE.1, zero_add] at h1
    exact h1
  have hsupp : Submodule.span ℝ Z ≤ supportedOn K := by
    rw [Submodule.span_le]
    intro z hz
    exact hvel z hz
  have hfirst : ∀ z ∈ Submodule.span ℝ Z,
      ∑ a ∈ K, (inner ℝ (F a) (z a) + 𝒰' (Pi.single a (z a))) = 0 := by
    intro z hz
    rw [← mismatchPower_supported F 𝒰' K z (hsupp hz)]
    exact hker hz
  refine ⟨hfirst, fun hspan => ?_⟩
  have hone : ∀ a ∈ K, ∀ u : E, inner ℝ (F a) u = -𝒰' (Pi.single a u) := by
    intro a ha u
    have hz : (Pi.single a u : Fin n → E) ∈ Submodule.span ℝ Z := by
      apply hspan
      intro b hb
      have hba : b ≠ a := fun h => hb (h ▸ ha)
      simp [hba]
    have h1 := hfirst _ hz
    rw [Finset.sum_eq_single a] at h1
    · simp only [Pi.single_eq_same] at h1
      linarith
    · intro b _ hba
      simp [hba]
    · intro h
      exact absurd ha h
  refine ⟨hone, fun g hg a ha => ?_⟩
  have hw : ∀ w, inner ℝ (F a + g a) w = 0 := by
    intro w
    rw [inner_add_left, hone a ha w, hg a w]
    ring
  have h0 := hw (F a + g a)
  rw [inner_self_eq_zero] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-! ## 5. Theorem B: the integral form and the derivative form -/

/-- **Theorem B, the integral form, its contrapositive (the general counterexample) and Corollary
B1: every law of the delayed class breaks the conservation of the amount of energy after a change
that the earlier state does not fix** (`doc5\derive\ATONCE_GENERAL.md` section 3, Theorem B; target
3).

The setting, at a moment `T` of the window `W = (T₀, T₀ + τ)` after a change of body `l` at `T₀`
(`τ` the least light-time between a part of `l` and a part outside `l`): the history `α`, the
history `β` (α with the change of `l` at `T₀`), and `α_k(T)`, `β_k(T)`, each with in addition a
change of body `k` (parts `K`) at `T` with outcome difference `z` in `Z`. Just after `T`: `vα`, `vβ`
the velocity lists, `vα + z`, `vβ + z` in `α_k`, `β_k`; `Fα`, `Fβ`, `Fαk z`, `Fβk z` what acts;
`𝒰′α`, `𝒰′β` the derivatives of `𝒰` at the arrangements of `α` and `β` at `T`. The four rates of the
amount of energy are `mismatchPower` (L2, target 1, with `s = Ici T`). The statement itself holds no
moment, no history and no window: it is linear algebra on the velocity lists, the lists of what
acts, the derivatives `𝒰′α`, `𝒰′β` and the set `Z`. The moment `T` of the window, the four histories
and Lemma W enter only through how its hypotheses are read (`hdelay` and `hothers` as Lemma W at
that moment; the four rates zero as A3.1 through L2 at that moment);
`delayed_law_leaves_no_potential_coupling` applies it at every moment of the window.

For every number `n` of parts, every real inner-product space `E`, every set `K` and every set `Z`:
* the identity, with no conservation hypothesis:
  `[rate(β_k) − rate(β)] − [rate(α_k) − rate(α)] = Σ_{a∈K} (𝒰′β − 𝒰′α)(Pi.single a z_a)`, which is
  `Σ_{a∈K} δ_a · z_a` with `δ_a = ∇_a𝒰(x^β(T)) − ∇_a𝒰(x^α(T))`, whatever the dependence of what acts
  on `k`'s parts on their present velocities;
* if the four rates are zero, `𝒰′β − 𝒰′α` vanishes on the span of `Z`;
* the contrapositive (the general counterexample): if `(𝒰′β − 𝒰′α) z ≠ 0` for some `z` in `Z`, the
  four rates are not all zero: in at least one of the four histories of the comparison the amount
  of energy is not the same at every moment.

Hypotheses and labels:
* `hdelay`: for the parts of `k`, the velocities and what acts are the same in `α` and `β`, and what
  acts after `k`'s change is the same function of `k`'s own present state in both. This is Lemma W
  as a hypothesis on the law: D5 with U (the premise under test, general relativity's, in words: a
  change of `l` acts on the parts of `k` only after the light-time; U: DEFINITION). Under the
  at-once law it does not hold: what acts on `k`'s parts changes at `T₀` by exactly `δ_K`.
* `hothers`: what acts on the parts outside `k` just after `T` is not changed by `k`'s change at `T`
  (the class 𝔇, Lemma W for that change).
* `hZ`, the outcomes are changes of `k`'s parts: D7 with COL. One `Z` serves `α` and `β`: a
  HYPOTHESIS on COL, that the outcomes of a change of `k` that can occur depend on nothing but
  `k`'s own state, which is the same in `α` and `β` (Lemma W). Keeping the energy and the momentum
  of `k`'s parts fixes from that state which outcomes are allowed, with special relativity at a
  place (SA-5) for the velocities; that nothing else bears on them is the hypothesis (CHECK-ATONCE
  correction 17; CHECK-B2 correction 2). Without it, `Z` is the set of the outcomes that can occur
  in both, and the conclusion holds on its span.
* the four rates zero (second and third conjuncts): A3.1 (DEFINITION) with H1, H2 and H5
  (HYPOTHESES) in the four histories.

Not used: V0, and Theorem A is not called (CHECK-ATONCE correction 3). Class: GENERAL (every `n`,
every law of 𝔇 with any dependence on the present velocities, every history, every arrangement). The
extrapolating laws of a hostile reader are instances: an extrapolation from earlier states cannot
contain a change those states do not fix. Corollary B1 is this theorem at every arrangement reached.
Which of Einstein's objects it tests: the premise of a front at the speed of light, together with
H1, which his printed (8) and (8a) of p. 846 deny by giving the pattern of clocks and rulers an
entry `t^λ_σ`; not his test, not his one fixed number, not a solution of his equations (whether his
`t^λ_σ` takes up exactly this amount on a solution is not computed). The burden is on the premise.
Gate: G1 Document 5's general counterexample, Document 3 result 3 and CE-3; G2 none; G3 GENERAL,
wider than the first version (no V0); G4 pass; G5 the hostile reader's laws are instances; G6
stronger than the first version; G7 needed; G8 N. -/
theorem delayed_law_breaks_energy {n : ℕ} (K : Finset (Fin n)) (Z : Set (Fin n → E))
    (vα vβ Fα Fβ : Fin n → E) (Fαk Fβk : (Fin n → E) → Fin n → E)
    (𝒰'α 𝒰'β : (Fin n → E) →L[ℝ] ℝ)
    (hZ : ∀ z ∈ Z, ∀ a ∉ K, z a = 0)
    (hdelay : ∀ a ∈ K, vα a = vβ a ∧ Fα a = Fβ a ∧ ∀ z ∈ Z, Fαk z a = Fβk z a)
    (hothers : ∀ z ∈ Z, ∀ a ∉ K, Fαk z a = Fα a ∧ Fβk z a = Fβ a) :
    (∀ z ∈ Z, (mismatchPower (Fβk z) 𝒰'β (vβ + z) - mismatchPower Fβ 𝒰'β vβ) -
        (mismatchPower (Fαk z) 𝒰'α (vα + z) - mismatchPower Fα 𝒰'α vα) =
      ∑ a ∈ K, (𝒰'β (Pi.single a (z a)) - 𝒰'α (Pi.single a (z a)))) ∧
    ((mismatchPower Fα 𝒰'α vα = 0 ∧ mismatchPower Fβ 𝒰'β vβ = 0 ∧
        ∀ z ∈ Z, mismatchPower (Fαk z) 𝒰'α (vα + z) = 0 ∧
          mismatchPower (Fβk z) 𝒰'β (vβ + z) = 0) →
      ∀ z ∈ Submodule.span ℝ Z, 𝒰'β z = 𝒰'α z) ∧
    ((∃ z ∈ Z, 𝒰'β z ≠ 𝒰'α z) →
      ¬ (mismatchPower Fα 𝒰'α vα = 0 ∧ mismatchPower Fβ 𝒰'β vβ = 0 ∧
        ∀ z ∈ Z, mismatchPower (Fαk z) 𝒰'α (vα + z) = 0 ∧
          mismatchPower (Fβk z) 𝒰'β (vβ + z) = 0)) := by
  -- the four rates, part by part
  have key : ∀ z ∈ Z, ∀ a,
      ((inner ℝ (Fβk z a) ((vβ + z) a) + 𝒰'β (Pi.single a ((vβ + z) a))) -
          (inner ℝ (Fβ a) (vβ a) + 𝒰'β (Pi.single a (vβ a)))) -
        ((inner ℝ (Fαk z a) ((vα + z) a) + 𝒰'α (Pi.single a ((vα + z) a))) -
          (inner ℝ (Fα a) (vα a) + 𝒰'α (Pi.single a (vα a)))) =
      if a ∈ K then 𝒰'β (Pi.single a (z a)) - 𝒰'α (Pi.single a (z a)) else 0 := by
    intro z hz a
    by_cases ha : a ∈ K
    · obtain ⟨hv, hF, hk⟩ := hdelay a ha
      simp only [ha, ite_true, Pi.add_apply, hv, hF, hk z hz, Pi.single_add, map_add,
        inner_add_right]
      ring
    · simp only [ha, ite_false, Pi.add_apply, hZ z hz a ha, add_zero, (hothers z hz a ha).1,
        (hothers z hz a ha).2]
      ring
  have hident : ∀ z ∈ Z, (mismatchPower (Fβk z) 𝒰'β (vβ + z) - mismatchPower Fβ 𝒰'β vβ) -
        (mismatchPower (Fαk z) 𝒰'α (vα + z) - mismatchPower Fα 𝒰'α vα) =
      ∑ a ∈ K, (𝒰'β (Pi.single a (z a)) - 𝒰'α (Pi.single a (z a))) := by
    intro z hz
    simp only [mismatchPower, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun a _ => key z hz a, Finset.sum_ite_mem, Finset.univ_inter]
  have hsecond : (mismatchPower Fα 𝒰'α vα = 0 ∧ mismatchPower Fβ 𝒰'β vβ = 0 ∧
        ∀ z ∈ Z, mismatchPower (Fαk z) 𝒰'α (vα + z) = 0 ∧
          mismatchPower (Fβk z) 𝒰'β (vβ + z) = 0) →
      ∀ z ∈ Submodule.span ℝ Z, 𝒰'β z = 𝒰'α z := by
    rintro ⟨h1, h2, h3⟩
    have hZker : Submodule.span ℝ Z ≤ LinearMap.ker ((𝒰'β - 𝒰'α : (Fin n → E) →L[ℝ] ℝ) :
        (Fin n → E) →ₗ[ℝ] ℝ) := by
      rw [Submodule.span_le]
      intro z hz
      have hi := hident z hz
      rw [(h3 z hz).1, (h3 z hz).2, h1, h2] at hi
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, FunLike.coe_sub,
        Pi.sub_apply, SetLike.mem_coe]
      rw [clm_apply_supported 𝒰'β K z (hZ z hz), clm_apply_supported 𝒰'α K z (hZ z hz),
        ← Finset.sum_sub_distrib, ← hi]
      ring
    intro z hz
    have := hZker hz
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, FunLike.coe_sub,
      Pi.sub_apply] at this
    exact sub_eq_zero.mp this
  refine ⟨hident, hsecond, ?_⟩
  rintro ⟨z, hz, hne⟩ hall
  exact hne (hsecond hall z (Submodule.subset_span hz))

/-- **Theorem B, the derivative form: at the change, the condition of the integral form is the
coupling `B_kl(z, u)`** (`doc5\derive\ATONCE_GENERAL.md` section 3, Theorem B, its second claim;
target 3, `coupling_eq_mixed_deriv`).

For every number `n` of parts, every real inner-product space `E`, every `𝒰` with a second
derivative at the arrangement `x^α(T₀)`, and every two motions `x^α`, `x^β` that are at the same
places at `T₀` and whose one-sided derivatives just after `T₀` are `v₀` and `v₀ + u`:
* `T ↦ 𝒰′(x^β(T)) z − 𝒰′(x^α(T)) z` has, just after `T₀`, the one-sided derivative
  `D²𝒰(x(T₀))(u, z)`; for `z` on the parts of `K` and `u` on the parts of `L` this is
  `B_kl(z, u) = Σ_{a∈K} Σ_{b∈L} z_a · H_ab u_b`, the coupling of D8 (`L`: the set of the parts of
  `l`, not the length L; there is no difference between inside and outside L);
* if that function is zero at every moment of a window `(T₀, T₀ + τ)`, `τ > 0` (the conclusion of
  `delayed_law_breaks_energy` at every moment of `W`), then `B_kl(z, u) = 0`.

Hypotheses and labels: `hU2`, `𝒰` has a second derivative at the arrangement of `T₀` (D2, H2: two
continuous derivatives give it); `hplace`, the places do not jump at the change (D7: DEFINITION);
`hxα`, `hxβ`, the velocities just after the change differ by the outcome `u` of the change of `l`
(D7 with COL). Mathematics. With every list on `K` and every list on `L` (`L`: the set of the parts
of `l`, not the length L; there is no difference between inside and outside L) (full spans, H4) it
gives `H_ab = 0` for every part `a` of `k` and `b` of `l`: Theorem B2 (i),
`delayed_law_leaves_no_potential_coupling`. Class: GENERAL. -/
theorem coupling_eq_mixed_deriv {n : ℕ} (𝒰 : (Fin n → E) → ℝ) (xα xβ : ℝ → Fin n → E)
    (T₀ : ℝ) (v₀ u z : Fin n → E)
    (hU2 : DifferentiableAt ℝ (fderiv ℝ 𝒰) (xα T₀))
    (hplace : xβ T₀ = xα T₀)
    (hxα : HasDerivWithinAt xα v₀ (Set.Ici T₀) T₀)
    (hxβ : HasDerivWithinAt xβ (v₀ + u) (Set.Ici T₀) T₀) :
    HasDerivWithinAt (fun T => fderiv ℝ 𝒰 (xβ T) z - fderiv ℝ 𝒰 (xα T) z)
      (fderiv ℝ (fderiv ℝ 𝒰) (xα T₀) u z) (Set.Ici T₀) T₀ ∧
    (∀ τ : ℝ, 0 < τ → (∀ T ∈ Set.Ioo T₀ (T₀ + τ), fderiv ℝ 𝒰 (xβ T) z = fderiv ℝ 𝒰 (xα T) z) →
      fderiv ℝ (fderiv ℝ 𝒰) (xα T₀) u z = 0) := by
  set D2 := fderiv ℝ (fderiv ℝ 𝒰) (xα T₀) with hD2
  have hD : HasFDerivAt (fderiv ℝ 𝒰) D2 (xα T₀) := hU2.hasFDerivAt
  have hα : HasDerivWithinAt (fun T => fderiv ℝ 𝒰 (xα T)) (D2 v₀) (Set.Ici T₀) T₀ :=
    hD.comp_hasDerivWithinAt (l := fderiv ℝ 𝒰) T₀ hxα
  have hβ : HasDerivWithinAt (fun T => fderiv ℝ 𝒰 (xβ T)) (D2 (v₀ + u)) (Set.Ici T₀) T₀ := by
    have hD' : HasFDerivAt (fderiv ℝ 𝒰) D2 (xβ T₀) := by
      rw [hplace]
      exact hD
    exact hD'.comp_hasDerivWithinAt (l := fderiv ℝ 𝒰) T₀ hxβ
  have hαz := hα.clm_apply (hasDerivWithinAt_const T₀ (Set.Ici T₀) z)
  have hβz := hβ.clm_apply (hasDerivWithinAt_const T₀ (Set.Ici T₀) z)
  have hderiv : HasDerivWithinAt (fun T => fderiv ℝ 𝒰 (xβ T) z - fderiv ℝ 𝒰 (xα T) z)
      (D2 u z) (Set.Ici T₀) T₀ := by
    convert hβz.sub hαz using 1
    simp [map_add]
  refine ⟨hderiv, fun τ hτ hW => ?_⟩
  exact rightDeriv_eq_zero_of_vanish hτ hderiv (by simp [hplace])
    (fun T hT => by rw [hW T hT, sub_self])

end Rates

/-! ## 6. The lemma: no coupling, no action -/

section NoCoupling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The turn generator on the pair of directions `e`, `e'`: `y ↦ ⟪e, y⟫ e' − ⟪e', y⟫ e`, the map `A`
of the proof of `torques_sum_zero`. A definition. -/
noncomputable def turnGen (e e' : E) : E →L[ℝ] E :=
  (innerSL ℝ e).smulRight e' - (innerSL ℝ e').smulRight e

/-- A step: the turn generator written out (mathematics). -/
theorem turnGen_apply (e e' y : E) : turnGen e e' y = inner ℝ e y • e' - inner ℝ e' y • e := by
  simp [turnGen]

/-- A step: the bracket of two turn generators through a unit direction `u` perpendicular to `p` and
`q` is the turn generator on `p`, `q` (mathematics; it needs such a `u`, which three or more
distance coordinates give). -/
theorem turnGen_bracket (p q u : E) (hr : ‖u‖ = 1) (hpr : inner ℝ p u = 0)
    (hqr : inner ℝ q u = 0) (y : E) :
    turnGen u q (turnGen p u y) - turnGen p u (turnGen u q y) = turnGen p q y := by
  have hrr : inner ℝ u u = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hr]
    norm_num
  have hrp : inner ℝ u p = (0 : ℝ) := by rw [real_inner_comm]; exact hpr
  have hrq : inner ℝ u q = (0 : ℝ) := by rw [real_inner_comm]; exact hqr
  have hqp : inner ℝ q p = inner ℝ p q := real_inner_comm _ _
  simp only [turnGen_apply, inner_sub_right, real_inner_smul_right, hrr, hrp, hrq, hpr, hqr, hqp]
  module

/-- A step: with at least two distance coordinates, every direction has a nonzero direction
perpendicular to it (mathematics). -/
theorem exists_ne_zero_perp [FiniteDimensional ℝ E] (h2 : 2 ≤ Module.finrank ℝ E) (v : E) :
    ∃ w : E, w ≠ 0 ∧ inner ℝ v w = 0 := by
  set K : Submodule ℝ E := Submodule.span ℝ ({v} : Finset E) with hK
  have hKle : Module.finrank ℝ K ≤ 1 :=
    (finrank_span_finset_le_card (R := ℝ) ({v} : Finset E)).trans (by simp)
  have hsum := Submodule.finrank_add_finrank_orthogonal K
  have hne : Kᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hsum
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨w, hw0, Submodule.inner_right_of_mem_orthogonal ?_ hw⟩
  exact Submodule.subset_span (by simp)

/-- A step: with at least three distance coordinates, every two directions have a unit direction
perpendicular to both (mathematics). -/
theorem exists_unit_perp_two [FiniteDimensional ℝ E] (h3 : 3 ≤ Module.finrank ℝ E) (p q : E) :
    ∃ u : E, ‖u‖ = 1 ∧ inner ℝ p u = 0 ∧ inner ℝ q u = 0 := by
  classical
  set K : Submodule ℝ E := Submodule.span ℝ ({p, q} : Finset E) with hK
  have hKle : Module.finrank ℝ K ≤ 2 :=
    (finrank_span_finset_le_card (R := ℝ) ({p, q} : Finset E)).trans Finset.card_le_two
  have hsum := Submodule.finrank_add_finrank_orthogonal K
  have hne : Kᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hsum
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  refine ⟨‖w‖⁻¹ • w, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn]
  · rw [real_inner_smul_right, Submodule.inner_right_of_mem_orthogonal ?_ hw, mul_zero]
    exact Submodule.subset_span (by simp)
  · rw [real_inner_smul_right, Submodule.inner_right_of_mem_orthogonal ?_ hw, mul_zero]
    exact Submodule.subset_span (by simp)

/-- A step of the lemma, its step 1 for the shift: `Σ_c 𝒰′(Pi.single c w) = 0` for every direction
`w`, from `𝒰` unchanged by a common shift. The derivative of `𝒰` along the common shift is zero,
and the shift is the sum of its parts (the argument of MV-4, written here in every real
inner-product space of places; it calls no file that is not general). -/
theorem shift_identity {n : ℕ} (𝒰 : (Fin n → E) → ℝ) (y : Fin n → E)
    (𝒰' : (Fin n → E) →L[ℝ] ℝ) (hU : HasFDerivAt 𝒰 𝒰' y)
    (hshift : ∀ (u : E) (t : ℝ), 𝒰 (y + t • fun _ => u) = 𝒰 y) (w : E) :
    ∑ c, 𝒰' (Pi.single c w) = 0 := by
  have hline : HasDerivAt (fun t : ℝ => 𝒰 (y + t • fun _ => w)) (𝒰' fun _ => w) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => y + t • fun _ : Fin n => w) (fun _ => w) 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).smul_const (fun _ : Fin n => w)).const_add y
      simpa using this
    have hU0 : HasFDerivAt 𝒰 𝒰' (y + (0 : ℝ) • fun _ => w) := by simpa using hU
    exact hU0.comp_hasDerivAt 0 hlin
  have hconst : HasDerivAt (fun t : ℝ => 𝒰 (y + t • fun _ => w)) 0 0 := by
    have : (fun t : ℝ => 𝒰 (y + t • fun _ => w)) = fun _ => 𝒰 y := funext fun t => hshift w t
    rw [this]
    exact hasDerivAt_const 0 (𝒰 y)
  have h0 : 𝒰' (fun _ => w) = 0 := hline.unique hconst
  have hsplit : (fun _ : Fin n => w) = ∑ i, Pi.single i w := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsplit, map_sum] at h0
  exact h0

/-- A step of the lemma, its step 1 for the turn: `Σ_c 𝒰′(Pi.single c (A_{e,e'} y_c)) = 0` for every
pair of directions, from `𝒰` unchanged by a common turn. It CALLS `torques_sum_zero` (M-6 (i),
`Proofs\General\Motion.lean`) with the vectors `−∇_c𝒰` (each exists: a complete space of places). -/
theorem turn_identity [CompleteSpace E] {n : ℕ} (𝒰 : (Fin n → E) → ℝ) (y : Fin n → E)
    (𝒰' : (Fin n → E) →L[ℝ] ℝ) (hU : HasFDerivAt 𝒰 𝒰' y)
    (hrot : ∀ A : E →L[ℝ] E, (∀ p q : E, inner ℝ (A p) q = -inner ℝ p (A q)) →
      ∀ (o : E) (t : ℝ), 𝒰 (fun i => rotAbout A t o (y i)) = 𝒰 y)
    (e e' : E) :
    ∑ c, 𝒰' (Pi.single c (turnGen e e' (y c))) = 0 := by
  let F : Fin n → E := fun i =>
    -(InnerProductSpace.toDual ℝ E).symm (𝒰'.comp (ContinuousLinearMap.single ℝ (fun _ => E) i))
  have hF : ∀ (i : Fin n) (w : E), inner ℝ (F i) w = -(1 ^ 2 * 𝒰' (Pi.single i w)) := by
    intro i w
    simp [F, inner_neg_left, InnerProductSpace.toDual_symm_apply]
  have h := torques_sum_zero 1 𝒰 y 𝒰' hU hrot F hF 0 e e'
  have hm : ∀ i, momentAB e e' (y i - 0) (F i) = -𝒰' (Pi.single i (turnGen e e' (y i))) := by
    intro i
    rw [sub_zero, momentAB, real_inner_comm (F i) e', real_inner_comm (F i) e, hF, hF,
      turnGen_apply, Pi.single_sub, Pi.single_smul', Pi.single_smul', map_sub, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  simp only [hm, Finset.sum_neg_distrib, neg_eq_zero] at h
  exact h

/-- A step: a second derivative of `𝒰` in the places of the parts vanishes between two lists whose
nonzero entries lie in different groups, when it vanishes between every two single parts of
different groups (mathematics). -/
theorem cross_zero {n : ℕ} {γ : Type*} (g : Fin n → γ)
    (D2 : (Fin n → E) →L[ℝ] (Fin n → E) →L[ℝ] ℝ)
    (hcross : ∀ a b, g a ≠ g b → ∀ p q : E, D2 (Pi.single a p) (Pi.single b q) = 0)
    (h₁ h₂ : Fin n → E) (hhk : ∀ a b, h₁ a ≠ 0 → h₂ b ≠ 0 → g a ≠ g b) : D2 h₁ h₂ = 0 := by
  have e : D2 h₁ h₂ = ∑ a, ∑ b, D2 (Pi.single a (h₁ a)) (Pi.single b (h₂ b)) := by
    have hh : h₁ = ∑ a, Pi.single a (h₁ a) := (Finset.univ_sum_single h₁).symm
    have hk : h₂ = ∑ b, Pi.single b (h₂ b) := (Finset.univ_sum_single h₂).symm
    calc D2 h₁ h₂ = D2 (∑ a, Pi.single a (h₁ a)) (∑ b, Pi.single b (h₂ b)) := by
          rw [← hh, ← hk]
      _ = ∑ a, ∑ b, D2 (Pi.single a (h₁ a)) (Pi.single b (h₂ b)) := by
          simp only [map_sum, FunLike.coe_sum, Finset.sum_apply]
          exact Finset.sum_comm
  rw [e]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases ha : h₁ a = 0
  · simp [ha]
  by_cases hb : h₂ b = 0
  · simp [hb]
  exact hcross a b (hhk a b ha hb) _ _

/-- A step: a sum over the parts of one group is the derivative applied to the list restricted to
that group (mathematics). -/
theorem sum_group_eq {n : ℕ} {γ : Type*} [DecidableEq γ] (g : Fin n → γ) (G : γ)
    (L : (Fin n → E) →L[ℝ] ℝ) (v : Fin n → E) :
    ∑ c ∈ Finset.univ.filter (fun c => g c = G), L (Pi.single c (v c)) =
      L (fun c => if g c = G then v c else 0) := by
  rw [Finset.sum_filter]
  conv_rhs => rw [← Finset.univ_sum_single (fun c => if g c = G then v c else 0)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

/-- A step: lists whose nonzero entries lie in a group `G` and outside it give a vanishing second
derivative `D2`, when `D2` is symmetric and vanishes between a part of `G` and a part outside `G`
(mathematics). -/
theorem cross_in_out {n : ℕ} {γ : Type*} (g : Fin n → γ) (G : γ)
    (D2 : (Fin n → E) →L[ℝ] (Fin n → E) →L[ℝ] ℝ) (hsymm : ∀ v w, D2 v w = D2 w v)
    (hcross : ∀ a b, g a = G → g b ≠ G → ∀ p q : E, D2 (Pi.single b p) (Pi.single a q) = 0)
    (h₁ h₂ : Fin n → E) :
    ((∀ a, g a ≠ G → h₁ a = 0) → (∀ b, g b = G → h₂ b = 0) → D2 h₁ h₂ = 0) ∧
    ((∀ a, g a = G → h₁ a = 0) → (∀ b, g b ≠ G → h₂ b = 0) → D2 h₁ h₂ = 0) := by
  classical
  -- the grouping into `G` and the rest
  have hcross' : ∀ a b, decide (g a = G) ≠ decide (g b = G) → ∀ p q : E,
      D2 (Pi.single a p) (Pi.single b q) = 0 := by
    intro a b hab p q
    by_cases ha : g a = G
    · have hb : g b ≠ G := by
        intro hb
        exact hab (by simp [ha, hb])
      rw [hsymm]
      exact hcross a b ha hb q p
    · have hb : g b = G := by
        by_contra hb
        exact hab (by simp [ha, hb])
      exact hcross b a hb ha p q
  refine ⟨fun hh hk => cross_zero (fun c => decide (g c = G)) D2 hcross' h₁ h₂ ?_,
    fun hh hk => cross_zero (fun c => decide (g c = G)) D2 hcross' h₁ h₂ ?_⟩
  · intro a b ha hb
    have hga : g a = G := by
      by_contra hne
      exact ha (hh a hne)
    have hgb : g b ≠ G := fun e => hb (hk b e)
    simp [hga, hgb]
  · intro a b ha hb
    have hga : g a ≠ G := fun e => ha (hh a e)
    have hgb : g b = G := by
      by_contra hne
      exact hb (hk b hne)
    simp [hga, hgb]

/-- **The pointwise core of the lemma** (steps 2, 3 and 5 of Theorem B2 (iii), at an arrangement `x`
taken by itself; CHECK-B2's Lemma P). With `𝒰` of two continuous derivatives on an open set `𝒪`
containing `x` (the regularity only), unchanged by a common shift and a common turn at the
arrangements of `𝒪`, and with the second derivative of `𝒰` between the parts of a group `G` and the
parts outside `G` vanishing AT `x` (`hcross`; nothing is asked between two other groups): with two
or more distance coordinates, the total `F_G(w) = 𝒰′(x)(w on the parts of G)` is zero for every `w`
(steps 2 and 3); with three or more, the total turning about the origin,
`𝒰′(x)(A_{p,q} x_c on the parts of G)`, is zero for every `p`, `q` (step 5). Mathematics; the
derivatives of the shift and turn identities at `x` and the symmetry of the second derivative there
carry it. -/
theorem no_coupling_at [FiniteDimensional ℝ E] {n : ℕ} {γ : Type*} [DecidableEq γ]
    (g : Fin n → γ) (𝒰 : (Fin n → E) → ℝ) (𝒪 : Set (Fin n → E)) (h𝒪 : IsOpen 𝒪)
    (hU : ContDiffOn ℝ 2 𝒰 𝒪)
    (hshift : ∀ y ∈ 𝒪, ∀ (u : E) (t : ℝ), 𝒰 (y + t • fun _ => u) = 𝒰 y)
    (hrot : ∀ y ∈ 𝒪, ∀ A : E →L[ℝ] E, (∀ p q : E, inner ℝ (A p) q = -inner ℝ p (A q)) →
      ∀ (o : E) (t : ℝ), 𝒰 (fun i => rotAbout A t o (y i)) = 𝒰 y)
    (x : Fin n → E) (hx : x ∈ 𝒪) (G : γ)
    (hcross : ∀ a b, g a = G → g b ≠ G → ∀ p q : E,
      fderiv ℝ (fderiv ℝ 𝒰) x (Pi.single b p) (Pi.single a q) = 0) :
    (2 ≤ Module.finrank ℝ E → ∀ w : E, fderiv ℝ 𝒰 x (fun c => if g c = G then w else 0) = 0) ∧
    (3 ≤ Module.finrank ℝ E → ∀ p q : E,
      fderiv ℝ 𝒰 x (fun c => if g c = G then turnGen p q (x c) else 0) = 0) := by
  set D1 := fderiv ℝ 𝒰 x with hD1def
  set D2 := fderiv ℝ (fderiv ℝ 𝒰) x with hD2def
  have hCx : ContDiffAt ℝ 2 𝒰 x := hU.contDiffAt (h𝒪.mem_nhds hx)
  have hdiff : ∀ y ∈ 𝒪, HasFDerivAt 𝒰 (fderiv ℝ 𝒰 y) y := fun y hy =>
    ((hU.contDiffAt (h𝒪.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
  have hD2 : HasFDerivAt (fderiv ℝ 𝒰) D2 x :=
    ((hCx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsymm : ∀ v w, D2 v w = D2 w v :=
    hCx.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  -- step 1 for the shift, differentiated at `x`
  have hshiftD : ∀ (h : Fin n → E) (w : E), D2 h (fun _ => w) = 0 := by
    intro h w
    have hφ : HasFDerivAt (fun y => fderiv ℝ 𝒰 y (fun _ => w)) (D2.flip (fun _ => w)) x := by
      have := hD2.clm_apply (hasFDerivAt_const (fun _ : Fin n => w) x)
      simpa using this
    have hzero : (fun y => fderiv ℝ 𝒰 y (fun _ => w)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [h𝒪.mem_nhds hx] with y hy
      have h1 := shift_identity 𝒰 y _ (hdiff y hy) (hshift y hy) w
      rw [← map_sum] at h1
      convert h1 using 2
      funext c
      simp [Finset.sum_apply, Pi.single_apply]
    have h0 := hφ.unique ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hzero)
    have := congrArg (fun L : (Fin n → E) →L[ℝ] ℝ => L h) h0
    simpa using this
  -- step 1 for the turn, differentiated at `x`
  have hturnD : ∀ (e e' : E) (h : Fin n → E),
      D1 (fun c => turnGen e e' (h c)) + D2 h (fun c => turnGen e e' (x c)) = 0 := by
    intro e e' h
    set Abar : (Fin n → E) →L[ℝ] (Fin n → E) :=
      ContinuousLinearMap.pi fun c => (turnGen e e').comp (ContinuousLinearMap.proj c) with hAbar
    have hAb : ∀ y, Abar y = fun c => turnGen e e' (y c) := fun y => rfl
    have hψ : HasFDerivAt (fun y => fderiv ℝ 𝒰 y (Abar y)) (D1.comp Abar + D2.flip (Abar x)) x :=
      hD2.clm_apply Abar.hasFDerivAt
    have hzero : (fun y => fderiv ℝ 𝒰 y (Abar y)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [h𝒪.mem_nhds hx] with y hy
      have h1 := turn_identity 𝒰 y _ (hdiff y hy) (hrot y hy) e e'
      rw [← map_sum] at h1
      rw [hAb]
      convert h1 using 2
      exact (Finset.univ_sum_single _).symm
    have h0 := hψ.unique ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hzero)
    have := congrArg (fun L : (Fin n → E) →L[ℝ] ℝ => L h) h0
    simpa [hAb] using this
  have hcx := cross_in_out g G D2 hsymm hcross
  -- step 2: the turning of the group alone has zero derivative at `x`
  have hstep2 : ∀ (e e' : E) (h : Fin n → E),
      D1 (fun c => if g c = G then turnGen e e' (h c) else 0) +
        D2 h (fun c => if g c = G then turnGen e e' (x c) else 0) = 0 := by
    intro e e' h
    have hsplit : h =
        (fun c => if g c = G then h c else 0) + (fun c => if g c = G then 0 else h c) := by
      funext c
      simp only [Pi.add_apply]
      by_cases hc : g c = G <;> simp [hc]
    have hAx : (fun c => turnGen e e' (x c)) =
        (fun c => if g c = G then turnGen e e' (x c) else 0) +
          (fun c => if g c = G then 0 else turnGen e e' (x c)) := by
      funext c
      simp only [Pi.add_apply]
      by_cases hc : g c = G <;> simp [hc]
    have hAhG : (fun c => turnGen e e' ((fun c => if g c = G then h c else 0) c)) =
        fun c => if g c = G then turnGen e e' (h c) else 0 := by
      funext c
      by_cases hc : g c = G <;> simp [hc]
    have h1 := hturnD e e' (fun c => if g c = G then h c else 0)
    rw [hAhG, hAx, map_add, (hcx (fun c => if g c = G then h c else 0)
      (fun c => if g c = G then 0 else turnGen e e' (x c))).1 (fun a ha => by simp [ha])
      (fun b hb => by simp [hb]), add_zero] at h1
    have h2 : D2 h (fun c => if g c = G then turnGen e e' (x c) else 0) =
        D2 (fun c => if g c = G then h c else 0)
          (fun c => if g c = G then turnGen e e' (x c) else 0) := by
      conv_lhs => rw [hsplit]
      rw [map_add, add_apply, (hcx (fun c => if g c = G then 0 else h c)
        (fun c => if g c = G then turnGen e e' (x c) else 0)).2 (fun a ha => by simp [ha])
        (fun b hb => by simp [hb]), add_zero]
    rw [h2]
    exact h1
  -- the total of the group, as a function of the direction, is linear
  have hFG_lin : ∀ (a b : ℝ) (u v : E),
      D1 (fun c => if g c = G then a • u - b • v else 0) =
        a * D1 (fun c => if g c = G then u else 0) -
          b * D1 (fun c => if g c = G then v else 0) := by
    intro a b u v
    have e : (fun c => if g c = G then a • u - b • v else 0) =
        a • (fun c => if g c = G then u else 0) - b • (fun c => if g c = G then v else 0) := by
      funext c
      simp only [Pi.sub_apply, Pi.smul_apply]
      by_cases hc : g c = G <;> simp [hc]
    rw [e, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  -- step 3: shifting the group alone
  have hstep3 : ∀ (e e' δ : E), D1 (fun c => if g c = G then turnGen e e' δ else 0) = 0 := by
    intro e e' δ
    have h1 := hstep2 e e' (fun c => if g c = G then δ else 0)
    have hA : (fun c => if g c = G then turnGen e e' ((fun c => if g c = G then δ else 0) c)
        else 0) = fun c => if g c = G then turnGen e e' δ else 0 := by
      funext c
      by_cases hc : g c = G <;> simp [hc]
    have hδ : (fun c => if g c = G then δ else 0) =
        (fun _ => δ) - (fun c => if g c = G then 0 else δ) := by
      funext c
      simp only [Pi.sub_apply]
      by_cases hc : g c = G <;> simp [hc]
    have h2 : D2 (fun c => if g c = G then δ else 0)
        (fun c => if g c = G then turnGen e e' (x c) else 0) = 0 := by
      rw [hδ, map_sub, sub_apply, hsymm (fun _ => δ), hshiftD,
        (hcx (fun c => if g c = G then 0 else δ)
          (fun c => if g c = G then turnGen e e' (x c) else 0)).2 (fun a ha => by simp [ha])
          (fun b hb => by simp [hb]), sub_zero]
    rw [hA, h2, add_zero] at h1
    exact h1
  refine ⟨fun h2 w => ?_, fun h3 p q => ?_⟩
  · obtain ⟨δ, hδ0, hδw⟩ := exists_ne_zero_perp h2 w
    have h1 := hstep3 δ w δ
    rw [show (fun c => if g c = G then turnGen δ w δ else 0) =
        (fun c => if g c = G then inner ℝ δ δ • w - inner ℝ w δ • δ else 0) by
          simp only [turnGen_apply], hFG_lin, hδw, zero_mul, sub_zero] at h1
    have hδδ : inner ℝ δ δ ≠ (0 : ℝ) := by
      rw [Ne, inner_self_eq_zero]
      exact hδ0
    exact (mul_eq_zero.mp h1).resolve_left hδδ
  · obtain ⟨r, hr1, hpr, hqr⟩ := exists_unit_perp_two h3 p q
    have h1 : D1 (fun c => if g c = G then turnGen r q (turnGen p r (x c)) else 0) +
        D2 (fun c => if g c = G then turnGen p r (x c) else 0)
          (fun c => if g c = G then turnGen r q (x c) else 0) = 0 := by
      have := hstep2 r q (fun c => if g c = G then turnGen p r (x c) else 0)
      convert this using 3
      funext c
      by_cases hc : g c = G <;> simp [hc]
    have h2 : D1 (fun c => if g c = G then turnGen p r (turnGen r q (x c)) else 0) +
        D2 (fun c => if g c = G then turnGen r q (x c) else 0)
          (fun c => if g c = G then turnGen p r (x c) else 0) = 0 := by
      have := hstep2 p r (fun c => if g c = G then turnGen r q (x c) else 0)
      convert this using 3
      funext c
      by_cases hc : g c = G <;> simp [hc]
    rw [hsymm] at h2
    have e3 : (fun c => if g c = G then turnGen p q (x c) else 0) =
        (fun c => if g c = G then turnGen r q (turnGen p r (x c)) else 0) -
          (fun c => if g c = G then turnGen p r (turnGen r q (x c)) else 0) := by
      funext c
      simp only [Pi.sub_apply]
      split_ifs
      · exact (turnGen_bracket p q r hr1 hpr hqr (x c)).symm
      · simp
    rw [e3, map_sub]
    linarith

/-- **The lemma of Theorem B2: no coupling, no push and no turning from the potential energy**
(`doc5\derive\ATONCE_GENERAL.md` section 3, Theorem B2 (iii), steps 1 to 5, in the form of
CHECK-B2's Lemma P, arrangement by arrangement; target 7, `no_coupling_no_action`, as CHECK-B2
correction 8 states it). Pure mathematics.

For every number `n` of parts, every grouping `g` of the parts (any groups: the bodies, or each part
on its own), every finite-dimensional real inner-product space `E` of places, every `𝒰` with two
continuous derivatives on an open set `𝒪` of arrangements and unchanged there by a common shift and
by a common turn about every point:
* (1) with two or more distance coordinates: at every arrangement `y` of `𝒪` and for every group `G`
  such that the second derivative of `𝒰` at `y` between every part of `G` and every part outside `G`
  is zero (`H_ab(y) = 0`), the total of what the present arrangement gives the parts of `G` is zero,
  `Σ_{g a = G} ∇_a𝒰(y) = 0` (in components: `Σ_{g a = G} 𝒰′(y)(Pi.single a w) = 0` for every `w`);
* (2) with three or more distance coordinates (three: the case the author allows): at every such
  arrangement and group, the total turning about every point `o` is zero,
  `Σ_{g a = G} momentAB e e′ (y_a − o) (∇_a𝒰(y)) = 0` for all directions `e`, `e′` (with three
  distance coordinates, the components of `Σ_{g a = G} (y_a − o) × ∇_a𝒰 = 0`);
* (3) with two or more: at every arrangement of `𝒪` at which every two distinct parts are uncoupled
  (`H_ab(y) = 0` for `a ≠ b`), the derivative of `𝒰` is zero; and if that holds at every arrangement
  of a connected `𝒪`, the entry `𝒰` is constant on `𝒪`.

So, at every arrangement at which a body is uncoupled from the other parts, the present arrangement
gives that body no total push and no total turning: no body acts on another through the potential
energy. That what the present arrangement gives a part of `G` does not change as a part outside `G`
moves is the hypothesis `H_ab = 0` itself. These are statements about `𝒰`, that is, about what the
present arrangement gives (`−∇𝒰`). They become statements about what acts only where what acts is
`−∇𝒰`: with V0 (H3, UNTRACED) and full spans, by Corollary A1 (`at_once_from_energy`); then no body
acts on another at all. Without V0 they say nothing about what acts: a delayed coupling `v_a × B_a`,
which does no work, keeps the amount of energy while these statements on `𝒰` stand (CHECK-B2,
section 3.7, correction 4).

Hypotheses and labels: `hU`, two continuous derivatives (D2, H2); `hshift`, `hrot`, unchanged by a
common shift and a common turn (D2: DEFINITION of a closed system, as in `shift_identity` and
`torques_sum_zero`); `𝒪` open (the regularity and the invariances near each arrangement), and
connected for the last claim of (3) only (DEFINITION of the domain); the vanishing second
derivatives: in Theorem B2 they come from (i) (between a body and every other body) and from (i)
with (ii) (between every two distinct parts), `delayed_law_leaves_no_potential_coupling`; the
numbers of distance coordinates: what each step needs (CHECK-B2 correction 1).

**What the proof found about steps 3 and 5 of B2 (iii)** (added by ATONCE-FIX after the independent
check CHECK-ATONCE; this proof is their check, and CHECK-B2 checked them independently). Both hold
as stated, and more: (1) and (2) hold at each arrangement by itself at which the second derivatives
between the group and the other parts vanish, with nothing asked between two other groups; the open
set serves only the regularity and the invariances, and connectedness serves only ‘𝒰 constant’ in
(3). Step 3 (and step 4) holds with two or more distance coordinates; with fewer it fails (for parts
`a`, `b` of different groups, `𝒰 = c (x_a − x_b)` has `H = 0` and a nonzero push). Step 5 holds with
three or more and uses the symmetry of the second derivative (two continuous derivatives): the
bracket `A_{p,q} = A_{r,q} A_{p,r} − A_{p,r} A_{r,q}`, for a unit `r` perpendicular to `p` and `q`,
is `turnGen_bracket`. Step 1 calls `shift_identity` (the argument of MV-4, `forces_sum_zero`,
written in every real inner-product space of places) and `torques_sum_zero` (`turn_identity`).

Class: GENERAL (every `n`, every grouping, every `𝒰` of the class, every open set; the numbers of
distance coordinates as each conjunct names). Stronger than the target of the hand-back (which asked
the vanishing between every two groups on all of `𝒪`): it is the form of CHECK-B2 correction 8. -/
theorem no_coupling_no_action [FiniteDimensional ℝ E] {n : ℕ} {γ : Type*} [DecidableEq γ]
    (g : Fin n → γ) (𝒰 : (Fin n → E) → ℝ) (𝒪 : Set (Fin n → E)) (h𝒪 : IsOpen 𝒪)
    (hU : ContDiffOn ℝ 2 𝒰 𝒪)
    (hshift : ∀ y ∈ 𝒪, ∀ (u : E) (t : ℝ), 𝒰 (y + t • fun _ => u) = 𝒰 y)
    (hrot : ∀ y ∈ 𝒪, ∀ A : E →L[ℝ] E, (∀ p q : E, inner ℝ (A p) q = -inner ℝ p (A q)) →
      ∀ (o : E) (t : ℝ), 𝒰 (fun i => rotAbout A t o (y i)) = 𝒰 y) :
    -- (1) the total of what the arrangement gives the parts of a group is zero
    (2 ≤ Module.finrank ℝ E → ∀ y ∈ 𝒪, ∀ G : γ,
      (∀ a b, g a = G → g b ≠ G → ∀ p q : E,
        fderiv ℝ (fderiv ℝ 𝒰) y (Pi.single b p) (Pi.single a q) = 0) →
      ∀ w : E, ∑ c ∈ Finset.univ.filter (fun c => g c = G), fderiv ℝ 𝒰 y (Pi.single c w) = 0) ∧
    -- (2) its total turning about every point is zero
    (3 ≤ Module.finrank ℝ E → ∀ y ∈ 𝒪, ∀ G : γ,
      (∀ a b, g a = G → g b ≠ G → ∀ p q : E,
        fderiv ℝ (fderiv ℝ 𝒰) y (Pi.single b p) (Pi.single a q) = 0) →
      ∀ Grad : Fin n → E,
        (∀ (c : Fin n) (w : E), inner ℝ (Grad c) w = fderiv ℝ 𝒰 y (Pi.single c w)) →
        ∀ o e e' : E,
          ∑ c ∈ Finset.univ.filter (fun c => g c = G), momentAB e e' (y c - o) (Grad c) = 0) ∧
    -- (3) every two distinct parts uncoupled: the derivative of `𝒰` is zero there, and `𝒰` is
    -- constant on a connected `𝒪` at every arrangement of which they are uncoupled
    (2 ≤ Module.finrank ℝ E →
      (∀ y ∈ 𝒪, (∀ a b : Fin n, a ≠ b → ∀ p q : E,
        fderiv ℝ (fderiv ℝ 𝒰) y (Pi.single b p) (Pi.single a q) = 0) → fderiv ℝ 𝒰 y = 0) ∧
      (IsPreconnected 𝒪 → (∀ y ∈ 𝒪, ∀ a b : Fin n, a ≠ b → ∀ p q : E,
        fderiv ℝ (fderiv ℝ 𝒰) y (Pi.single b p) (Pi.single a q) = 0) →
        ∀ y ∈ 𝒪, ∀ y' ∈ 𝒪, 𝒰 y = 𝒰 y')) := by
  have hone : 2 ≤ Module.finrank ℝ E → ∀ y ∈ 𝒪, ∀ G : γ,
      (∀ a b, g a = G → g b ≠ G → ∀ p q : E,
        fderiv ℝ (fderiv ℝ 𝒰) y (Pi.single b p) (Pi.single a q) = 0) →
      ∀ w : E, ∑ c ∈ Finset.univ.filter (fun c => g c = G), fderiv ℝ 𝒰 y (Pi.single c w) = 0 := by
    intro h2 y hy G hc w
    rw [sum_group_eq g G (fderiv ℝ 𝒰 y) (fun _ => w)]
    exact (no_coupling_at g 𝒰 𝒪 h𝒪 hU hshift hrot y hy G hc).1 h2 w
  -- single parts, at an arrangement
  have hpoint : 2 ≤ Module.finrank ℝ E → ∀ y ∈ 𝒪, (∀ a b : Fin n, a ≠ b → ∀ p q : E,
      fderiv ℝ (fderiv ℝ 𝒰) y (Pi.single b p) (Pi.single a q) = 0) → fderiv ℝ 𝒰 y = 0 := by
    intro h2 y hy hc
    have hpart : ∀ (a : Fin n) (w : E), fderiv ℝ 𝒰 y (Pi.single a w) = 0 := by
      intro a w
      have h1 := (no_coupling_at (fun c : Fin n => c) 𝒰 𝒪 h𝒪 hU hshift hrot y hy a
        (fun a' b ha' hb p q => hc a' b (fun e => hb (e ▸ ha')) p q)).1 h2 w
      have e : (fun c : Fin n => if c = a then w else 0) = Pi.single a w := by
        funext c
        by_cases hca : c = a
        · subst hca
          simp
        · simp [hca]
      rw [e] at h1
      exact h1
    ext h
    rw [← Finset.univ_sum_single h, map_sum]
    simp [hpart]
  refine ⟨hone, ?_, fun h2 => ⟨hpoint h2, fun hconn hc y hy y' hy' => ?_⟩⟩
  · intro h3 y hy G hc Grad hGrad o e e'
    have h2 : 2 ≤ Module.finrank ℝ E := le_trans (by norm_num) h3
    have hterm : ∀ c, momentAB e e' (y c - o) (Grad c) =
        fderiv ℝ 𝒰 y (Pi.single c (turnGen e e' (y c))) -
          fderiv ℝ 𝒰 y (Pi.single c (turnGen e e' o)) := by
      intro c
      rw [momentAB, real_inner_comm (Grad c) e', real_inner_comm (Grad c) e, hGrad, hGrad,
        ← map_sub, ← Pi.single_sub, ← map_sub, turnGen_apply, Pi.single_sub, Pi.single_smul',
        Pi.single_smul', map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_sub_distrib,
      sum_group_eq g G (fderiv ℝ 𝒰 y) (fun c => turnGen e e' (y c)),
      sum_group_eq g G (fderiv ℝ 𝒰 y) (fun _ => turnGen e e' o),
      (no_coupling_at g 𝒰 𝒪 h𝒪 hU hshift hrot y hy G hc).2 h3 e e',
      (no_coupling_at g 𝒰 𝒪 h𝒪 hU hshift hrot y hy G hc).1 h2 (turnGen e e' o), sub_zero]
  · exact h𝒪.is_const_of_fderiv_eq_zero hconn (hU.differentiableOn (by norm_num))
      (fun z hz => by simp [hpoint h2 z hz (hc z hz)]) hy hy'

end NoCoupling

/-! ## 7. Theorem B2 -/

section TheoremB2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A step: a continuous linear map that vanishes on a set vanishes on its span (mathematics). -/
theorem clm_zero_on_span {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] (ℓ : M →L[ℝ] ℝ)
    (S : Set M) (h : ∀ u ∈ S, ℓ u = 0) : ∀ u ∈ Submodule.span ℝ S, ℓ u = 0 := by
  have hle : Submodule.span ℝ S ≤ LinearMap.ker (ℓ : M →ₗ[ℝ] ℝ) := by
    rw [Submodule.span_le]
    intro u hu
    exact h u hu
  intro u hu
  exact hle hu

/-- **Theorem B2: under a delayed law, the conservation of the amount of energy leaves no body
acting on another through the potential energy; with V0, nothing acting between bodies; with R,
nothing acting on anything** (`doc5\derive\ATONCE_GENERAL.md` section 3, Theorem B2 (i) and (ii),
with the corrections of CHECK-B2; target 7, `delayed_law_leaves_no_potential_coupling`; its (iii) is
the lemma `no_coupling_no_action`).

For every number `n` of parts, every real inner-product space `E` and every `𝒰`:

* **(i)** For every two sets of parts `K`, `L`, read as the parts of bodies `k ≠ l` (`L`: the
  set of the parts of `l`, not the length L; there is no difference between inside and outside L).
  The statement asks nothing of `K` and `L` and holds for every two sets. Where they share a part,
  `hdelay` asks that part's entries of the velocity lists and what acts on it to be the same in `α`
  and `β u` on the window, which no change of `l` with an outcome at that part gives when those
  lists are read as the velocities of the motions; in the Lean they are data separate from `xα`,
  `xβ u`.
  A change of `l` at `T₀` with outcomes
  `Sl` (each `u` in `Sl` with its history `β u`), a window `(T₀, T₀ + τ)`, and at every moment `T`
  of it the outcomes `Zk u T` of a change of `k` that can occur both in `α` and in `β u` (histories
  `α_k`, `β_k`): if Theorem B's hypotheses hold at every moment of the window and the four rates are
  zero there, then `H_ab = D²𝒰(x(T₀))(Pi.single b p, Pi.single a q) = 0` for every part `a` of `k`,
  every part `b` of `l` and all directions `p`, `q`: what the present arrangement gives a part of
  `k` does not change when a part of `l` moves. Proof: `delayed_law_breaks_energy` at every moment
  of the window, `coupling_eq_mixed_deriv` at `T₀` for every outcome of `Sl`, then linearity in the
  outcome.
* **(ii)** With R in addition (what acts on a part `a` of `l` is `Φ_a(T, x_a(T))` in `α` and in
  every `β u`, the same `Φ_a`, with a derivative `DΦ_a` of `(T, y) ↦ Φ_a(T, y)` at `(T₀, x_a(T₀))`):
  for every part `a` of `l`, every list `u` in the span of `Sl` and every direction `q`,
  `⟪q, ∂_yΦ_a u_a⟫ + D²𝒰(x(T₀))(u, Pi.single a q) = 0` (written `⟪q, DΦ_a (0, u_a)⟫ + …`), and so
  `H_ab = 0` for every two distinct parts `a`, `b` of `l`. Proof: `at_once_from_energy` for body `l`
  at every moment of the window, in `α` and in `β u` separately (a second change of `l` there; no
  common outcome is needed), then the one-sided derivative at `T₀` with `coupling_eq_mixed_deriv`,
  then linearity in the outcome.
* **(iii)** is `no_coupling_no_action`, arrangement by arrangement: at every arrangement reached at
  which (i) holds between body `k` and every other body, the present arrangement gives `k` no total
  push (two or more distance coordinates) and no total turning (three or more): no body acts on
  another through the potential energy. Where (i) and (ii) hold for every two distinct parts, the
  derivative of `𝒰` is zero there, and on a connected open set of such arrangements `𝒰` is constant.

What acts, and V0 (CHECK-B2, correction 4). (i), (ii) and (iii) are statements about `𝒰`, that is,
about what the present arrangement gives. Where what acts does not depend on the present velocities
(V0, H3: HYPOTHESIS, UNTRACED), with full spans for every body at every moment, what acts is what
the present arrangement gives (Corollary A1, `at_once_from_energy`): then no body acts on another at
all, and no body changes the momentum or the angular momentum of another. Without V0 that does not
follow: a delayed coupling `v_a × B_a`, which does no work, meets every hypothesis here, keeps the
amount of energy, and lets bodies act on each other (CHECK-B2 section 3.7). With R, which supplies
V0 for the parts it covers, and (ii) for every body: nothing acts on anything.

Hypotheses and labels:
* the delayed class (the premise under test, general relativity's, in words: a change of `l` acts on
  the other parts only after the light-time), through Lemma W: in (i) `hdelay` and `hothers` at
  every moment of the window (D5 with U: U DEFINITION); in (ii) the same `Φ_a` in `α` and `β u` (R
  with 𝔇: its inputs are histories before `T₀`) and, for the second change of `l` at `T`, what acts
  just after `T` unchanged (`hsame`: for `l`'s parts R gives V0, for the other parts 𝔇 gives it).
* the rates zero: A3.1 (DEFINITION) with H1, HOLD-E (HYPOTHESIS; the session's form; hints: the
  author's words of 7 November 2026 and his conditional yes), H2 (HYPOTHESIS) and H5, NL (HYPOTHESIS, UNTRACED).
* the outcome sets and their spans: COL (the Collapse, able to act in any body at any moment) with
  H4, full spans (HYPOTHESIS; supplied by SA-5 for every body whose momentum in the named time is
  not zero, in the exact instances of CHECK-ATONCE k2): the span of `Sl` holds every list on `L`
  (`L`: the set of the parts of `l`, not the length L; there is
  no difference between inside and outside L); in (i), at every moment of the window, the span of
  the outcomes of `k`'s change that can occur BOTH in `α` and in `β u` holds every list on `K` (a
  named hypothesis, CHECK-B2 correction 2: Theorem B subtracts the rates of `α_k` and `β_k` with the
  same outcome; it holds when the outcome set of a change is fixed by the changing body's own state,
  a HYPOTHESIS on COL); in (ii), at every moment of the window, the spans of the outcomes of `l`'s
  second change in `α` and in each `β u` hold every list on `L`. Without H4: Corollary B1's edge,
  `H_ab = ρ_a α_b + β_a ρ_b` between bodies at rest in the named time (not written in Lean; it stays
  in the physics proof).
* the places do not jump and the outcome changes the velocities just after `T₀`: D7 with COL; the
  second derivative of `𝒰` at the arrangement of `T₀`: D2 (H2).
* R (in (ii) only): HYPOTHESIS, UNTRACED. Its regularity here is a derivative of
  `(T, y) ↦ Φ_a(T, y)` at `(T₀, x_a(T₀))`, jointly in the moment and the place, and nothing else.
  That asks a derivative in `T` at `T₀`, which the corrected derivation does not ask (CHECK-B2
  correction 3: `Φ_a` and `∂_yΦ_a` continuous in `(T, y)`, no derivative in `T`); neither
  regularity contains the other. `noPotentialCoupling_ii_diffY` states (ii) under `DiffY`, which
  each of the two gives (`diffY_of_joint`, `diffY_of_cont_partial`). Without
  R: (i) and the bodies' half of (iii) stand (no body acts on another through the potential energy);
  what acts among the parts of a body is not constrained.

Without H1 none of this follows: the premise under test keeps the balances only by giving the
pattern of clocks and rulers energy and momentum of its own, which is what Einstein's printed (8)
and (8a) of p. 846 do. The premise of general relativity it touches: a change has a front at the
speed of light (EP-9 of the axioms full text, in words). The observation it stands against: bodies
act on each other (OBSERVED; no primary observation cited in the derivation). The burden is on the
premise. It tests that premise together with H1; it tests no solution of his equations. Class:
GENERAL (every `n`, all bodies `k ≠ l`, every delayed law with any dependence on the present
velocities in (i), every history, every window, every outcome set with the stated spans). Gate: G1
Document 3 result 3 and CE-3; G2 none on file, it calls targets 2 and 3; G3 GENERAL; G4 pass; G5
pass; G6 stronger than C2 of the first version; G7 needed; G8 N. -/
theorem delayed_law_leaves_no_potential_coupling {n : ℕ} (𝒰 : (Fin n → E) → ℝ) :
    -- (i) between the parts of different bodies
    (∀ (K L : Finset (Fin n)) (T₀ τ : ℝ) (xα : ℝ → Fin n → E) (v₀ : Fin n → E)
      (Sl : Set (Fin n → E)) (xβ : (Fin n → E) → ℝ → Fin n → E)
      (Zk : (Fin n → E) → ℝ → Set (Fin n → E))
      (vα : ℝ → Fin n → E) (vβ : (Fin n → E) → ℝ → Fin n → E)
      (Fα : ℝ → Fin n → E) (Fβ : (Fin n → E) → ℝ → Fin n → E)
      (Fαk : ℝ → (Fin n → E) → Fin n → E) (Fβk : (Fin n → E) → ℝ → (Fin n → E) → Fin n → E),
      0 < τ →
      DifferentiableAt ℝ (fderiv ℝ 𝒰) (xα T₀) →
      HasDerivWithinAt xα v₀ (Set.Ici T₀) T₀ →
      (∀ u ∈ Sl, (∀ c ∉ L, u c = 0) ∧
        xβ u T₀ = xα T₀ ∧ HasDerivWithinAt (xβ u) (v₀ + u) (Set.Ici T₀) T₀) →
      (∀ u : Fin n → E, (∀ c ∉ L, u c = 0) → u ∈ Submodule.span ℝ Sl) →
      (∀ u ∈ Sl, ∀ T ∈ Set.Ioo T₀ (T₀ + τ), ∀ z ∈ Zk u T, ∀ c ∉ K, z c = 0) →
      (∀ u ∈ Sl, ∀ T ∈ Set.Ioo T₀ (T₀ + τ), ∀ z : Fin n → E, (∀ c ∉ K, z c = 0) →
        z ∈ Submodule.span ℝ (Zk u T)) →
      (∀ u ∈ Sl, ∀ T ∈ Set.Ioo T₀ (T₀ + τ), ∀ a ∈ K,
        vα T a = vβ u T a ∧ Fα T a = Fβ u T a ∧ ∀ z ∈ Zk u T, Fαk T z a = Fβk u T z a) →
      (∀ u ∈ Sl, ∀ T ∈ Set.Ioo T₀ (T₀ + τ), ∀ z ∈ Zk u T, ∀ a ∉ K,
        Fαk T z a = Fα T a ∧ Fβk u T z a = Fβ u T a) →
      (∀ u ∈ Sl, ∀ T ∈ Set.Ioo T₀ (T₀ + τ),
        mismatchPower (Fα T) (fderiv ℝ 𝒰 (xα T)) (vα T) = 0 ∧
        mismatchPower (Fβ u T) (fderiv ℝ 𝒰 (xβ u T)) (vβ u T) = 0 ∧
        ∀ z ∈ Zk u T, mismatchPower (Fαk T z) (fderiv ℝ 𝒰 (xα T)) (vα T + z) = 0 ∧
          mismatchPower (Fβk u T z) (fderiv ℝ 𝒰 (xβ u T)) (vβ u T + z) = 0) →
      ∀ a ∈ K, ∀ b ∈ L, ∀ p q : E,
        fderiv ℝ (fderiv ℝ 𝒰) (xα T₀) (Pi.single b p) (Pi.single a q) = 0) ∧
    -- (ii) among the parts of a body, with R
    (∀ (L : Finset (Fin n)) (T₀ τ : ℝ) (xα : ℝ → Fin n → E) (v₀ : Fin n → E)
      (Sl : Set (Fin n → E)) (xβ : (Fin n → E) → ℝ → Fin n → E)
      (Zα : ℝ → Set (Fin n → E)) (Zβ : (Fin n → E) → ℝ → Set (Fin n → E))
      (vα : ℝ → Fin n → E) (vβ : (Fin n → E) → ℝ → Fin n → E)
      (Fα : ℝ → Fin n → E) (Fβ : (Fin n → E) → ℝ → Fin n → E)
      (Fα' : ℝ → (Fin n → E) → Fin n → E) (Fβ' : (Fin n → E) → ℝ → (Fin n → E) → Fin n → E)
      (Φ : Fin n → ℝ → E → E) (DΦ : Fin n → (ℝ × E) →L[ℝ] E),
      0 < τ →
      DifferentiableAt ℝ (fderiv ℝ 𝒰) (xα T₀) →
      HasDerivWithinAt xα v₀ (Set.Ici T₀) T₀ →
      (∀ u ∈ Sl, (∀ c ∉ L, u c = 0) ∧
        xβ u T₀ = xα T₀ ∧ HasDerivWithinAt (xβ u) (v₀ + u) (Set.Ici T₀) T₀) →
      (∀ u : Fin n → E, (∀ c ∉ L, u c = 0) → u ∈ Submodule.span ℝ Sl) →
      (∀ a ∈ L, HasFDerivAt (fun r : ℝ × E => Φ a r.1 r.2) (DΦ a) (T₀, xα T₀ a)) →
      (∀ T ∈ Set.Ioo T₀ (T₀ + τ), ∀ a ∈ L, Fα T a = Φ a T (xα T a) ∧
        ∀ u ∈ Sl, Fβ u T a = Φ a T (xβ u T a)) →
      (∀ T ∈ Set.Ioo T₀ (T₀ + τ), (∀ z ∈ Zα T, ∀ c ∉ L, z c = 0) ∧
        ∀ u ∈ Sl, ∀ z ∈ Zβ u T, ∀ c ∉ L, z c = 0) →
      (∀ T ∈ Set.Ioo T₀ (T₀ + τ), ∀ z : Fin n → E, (∀ c ∉ L, z c = 0) →
        z ∈ Submodule.span ℝ (Zα T) ∧ ∀ u ∈ Sl, z ∈ Submodule.span ℝ (Zβ u T)) →
      (∀ T ∈ Set.Ioo T₀ (T₀ + τ), (∀ z ∈ Zα T, Fα' T z = Fα T) ∧
        ∀ u ∈ Sl, ∀ z ∈ Zβ u T, Fβ' u T z = Fβ u T) →
      (∀ T ∈ Set.Ioo T₀ (T₀ + τ),
        mismatchPower (Fα T) (fderiv ℝ 𝒰 (xα T)) (vα T) = 0 ∧
        (∀ z ∈ Zα T, mismatchPower (Fα' T z) (fderiv ℝ 𝒰 (xα T)) (vα T + z) = 0) ∧
        ∀ u ∈ Sl, mismatchPower (Fβ u T) (fderiv ℝ 𝒰 (xβ u T)) (vβ u T) = 0 ∧
          ∀ z ∈ Zβ u T, mismatchPower (Fβ' u T z) (fderiv ℝ 𝒰 (xβ u T)) (vβ u T + z) = 0) →
      (∀ a ∈ L, ∀ u ∈ Submodule.span ℝ Sl, ∀ q : E,
        inner ℝ q (DΦ a (0, u a)) + fderiv ℝ (fderiv ℝ 𝒰) (xα T₀) u (Pi.single a q) = 0) ∧
      ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ p q : E,
        fderiv ℝ (fderiv ℝ 𝒰) (xα T₀) (Pi.single b p) (Pi.single a q) = 0) := by
  refine ⟨?_, ?_⟩
  · intro K L T₀ τ xα v₀ Sl xβ Zk vα vβ Fα Fβ Fαk Fβk hτ hU2 hxα hβ hspanL hZk hspanK hdelay
      hothers hE a ha b hb p q
    have hzK : ∀ c ∉ K, (Pi.single a q : Fin n → E) c = 0 := by
      intro c hc
      have hca : c ≠ a := fun h => hc (h ▸ ha)
      simp [hca]
    have huL : ∀ c ∉ L, (Pi.single b p : Fin n → E) c = 0 := by
      intro c hc
      have hcb : c ≠ b := fun h => hc (h ▸ hb)
      simp [hcb]
    -- for every outcome of the change of `l`: Theorem B at every moment of the window, then at
    -- the change
    have hSl : ∀ u ∈ Sl, fderiv ℝ (fderiv ℝ 𝒰) (xα T₀) u (Pi.single a q) = 0 := by
      intro u hu
      have hW : ∀ T ∈ Set.Ioo T₀ (T₀ + τ), fderiv ℝ 𝒰 (xβ u T) (Pi.single a q) =
          fderiv ℝ 𝒰 (xα T) (Pi.single a q) := by
        intro T hT
        have h3 := delayed_law_breaks_energy K (Zk u T) (vα T) (vβ u T) (Fα T) (Fβ u T)
          (Fαk T) (Fβk u T) (fderiv ℝ 𝒰 (xα T)) (fderiv ℝ 𝒰 (xβ u T)) (hZk u hu T hT)
          (fun c hc => hdelay u hu T hT c hc) (hothers u hu T hT)
        exact h3.2.1 (hE u hu T hT) _ (hspanK u hu T hT _ hzK)
      exact (coupling_eq_mixed_deriv 𝒰 xα (xβ u) T₀ v₀ u (Pi.single a q) hU2 (hβ u hu).2.1 hxα
        (hβ u hu).2.2).2 τ hτ hW
    -- linear in the outcome: every list on the parts of `l` (full span)
    have h := clm_zero_on_span ((fderiv ℝ (fderiv ℝ 𝒰) (xα T₀)).flip (Pi.single a q)) Sl
      (fun u hu => by simpa using hSl u hu) _ (hspanL _ huL)
    simpa using h
  · intro L T₀ τ xα v₀ Sl xβ Zα Zβ vα vβ Fα Fβ Fα' Fβ' Φ DΦ hτ hU2 hxα hβ hspanL hΦ hR hZ
      hspanZ hsame hE
    have hidSl : ∀ a ∈ L, ∀ u ∈ Sl, ∀ q : E,
        inner ℝ q (DΦ a (0, u a)) + fderiv ℝ (fderiv ℝ 𝒰) (xα T₀) u (Pi.single a q) = 0 := by
      intro a ha u hu q
      -- Theorem A for body `l` at every moment of the window, in `α` and in `β`
      have hA : ∀ T ∈ Set.Ioo T₀ (T₀ + τ),
          inner ℝ q (Φ a T (xα T a)) = -fderiv ℝ 𝒰 (xα T) (Pi.single a q) ∧
          inner ℝ q (Φ a T (xβ u T a)) = -fderiv ℝ 𝒰 (xβ u T) (Pi.single a q) := by
        intro T hT
        have h2α := at_once_from_energy L (Fα T) (Fα' T) (vα T) (fderiv ℝ 𝒰 (xα T))
          (Zα T) (hZ T hT).1 (hsame T hT).1 ⟨(hE T hT).1, (hE T hT).2.1⟩
        have h2β := at_once_from_energy L (Fβ u T) (Fβ' u T) (vβ u T)
          (fderiv ℝ 𝒰 (xβ u T)) (Zβ u T) ((hZ T hT).2 u hu) ((hsame T hT).2 u hu)
          ⟨((hE T hT).2.2 u hu).1, ((hE T hT).2.2 u hu).2⟩
        have hα := (h2α.2 (fun z hz => (hspanZ T hT z hz).1)).1 a ha q
        have hβ' := (h2β.2 (fun z hz => (hspanZ T hT z hz).2 u hu)).1 a ha q
        rw [(hR T hT a ha).1, real_inner_comm] at hα
        rw [(hR T hT a ha).2 u hu, real_inner_comm] at hβ'
        exact ⟨hα, hβ'⟩
      -- the one-sided derivative at the change
      have hplace : xβ u T₀ = xα T₀ := (hβ u hu).2.1
      have hxa : HasDerivWithinAt (fun T => xα T a) (v₀ a) (Set.Ici T₀) T₀ :=
        hasDerivWithinAt_pi.1 hxα a
      have hxb : HasDerivWithinAt (fun T => xβ u T a) (v₀ a + u a) (Set.Ici T₀) T₀ :=
        hasDerivWithinAt_pi.1 (hβ u hu).2.2 a
      have hΦα : HasDerivWithinAt (fun T => Φ a T (xα T a)) (DΦ a (1, v₀ a)) (Set.Ici T₀) T₀ := by
        have hpair : HasDerivWithinAt (fun T => (T, xα T a)) ((1 : ℝ), v₀ a) (Set.Ici T₀) T₀ :=
          (hasDerivWithinAt_id T₀ _).prodMk hxa
        exact (hΦ a ha).comp_hasDerivWithinAt (l := fun r : ℝ × E => Φ a r.1 r.2) T₀ hpair
      have hΦβ : HasDerivWithinAt (fun T => Φ a T (xβ u T a)) (DΦ a (1, v₀ a + u a))
          (Set.Ici T₀) T₀ := by
        have hpair : HasDerivWithinAt (fun T => (T, xβ u T a)) ((1 : ℝ), v₀ a + u a)
            (Set.Ici T₀) T₀ := (hasDerivWithinAt_id T₀ _).prodMk hxb
        have hΦ' : HasFDerivAt (fun r : ℝ × E => Φ a r.1 r.2) (DΦ a) (T₀, xβ u T₀ a) := by
          rw [hplace]
          exact hΦ a ha
        exact hΦ'.comp_hasDerivWithinAt (l := fun r : ℝ × E => Φ a r.1 r.2) T₀ hpair
      have hinner : HasDerivWithinAt (fun T => inner ℝ q (Φ a T (xβ u T a) - Φ a T (xα T a)))
          (inner ℝ q (DΦ a (0, u a))) (Set.Ici T₀) T₀ := by
        have h1 : HasDerivWithinAt
            (fun T => innerSL ℝ q (Φ a T (xβ u T a) - Φ a T (xα T a)))
            (innerSL ℝ q (DΦ a (1, v₀ a + u a) - DΦ a (1, v₀ a))) (Set.Ici T₀) T₀ :=
          (innerSL ℝ q).hasFDerivAt.comp_hasDerivWithinAt T₀ (hΦβ.sub hΦα)
        have e : DΦ a (1, v₀ a + u a) - DΦ a (1, v₀ a) = DΦ a (0, u a) := by
          rw [← map_sub]
          congr 1
          ext <;> simp
        rw [e] at h1
        simpa only [innerSL_apply_apply] using h1
      have hcoup := (coupling_eq_mixed_deriv 𝒰 xα (xβ u) T₀ v₀ u (Pi.single a q) hU2 hplace hxα
        (hβ u hu).2.2).1
      have hsum := hinner.add hcoup
      refine rightDeriv_eq_zero_of_vanish hτ hsum ?_ ?_
      · simp [hplace]
      · intro T hT
        obtain ⟨h1, h2⟩ := hA T hT
        simp only [Pi.add_apply]
        rw [inner_sub_right, h1, h2]
        ring
    -- linear in the outcome: every list in the span
    have hidentity : ∀ a ∈ L, ∀ u ∈ Submodule.span ℝ Sl, ∀ q : E,
        inner ℝ q (DΦ a (0, u a)) + fderiv ℝ (fderiv ℝ 𝒰) (xα T₀) u (Pi.single a q) = 0 := by
      intro a ha u hu q
      set ℓ : (Fin n → E) →L[ℝ] ℝ := (innerSL ℝ q).comp ((DΦ a).comp
          ((ContinuousLinearMap.inr ℝ ℝ E).comp (ContinuousLinearMap.proj a))) +
        (fderiv ℝ (fderiv ℝ 𝒰) (xα T₀)).flip (Pi.single a q) with hℓ
      have hℓu : ∀ v : Fin n → E, ℓ v =
          inner ℝ q (DΦ a (0, v a)) + fderiv ℝ (fderiv ℝ 𝒰) (xα T₀) v (Pi.single a q) := by
        intro v
        simp [hℓ]
      have h := clm_zero_on_span ℓ Sl (fun v hv => by rw [hℓu]; exact hidSl a ha v hv q) u hu
      rw [hℓu] at h
      exact h
    refine ⟨hidentity, fun a ha b hb hab p q => ?_⟩
    have hu : ∀ c ∉ L, (Pi.single b p : Fin n → E) c = 0 := by
      intro c hc
      have hcb : c ≠ b := fun h => hc (h ▸ hb)
      simp [hcb]
    have h := hidentity a ha (Pi.single b p) (hspanL _ hu) q
    have hab' : a ≠ b := hab
    simp only [Pi.single_eq_of_ne hab', Prod.mk_zero_zero, map_zero, inner_zero_right,
      zero_add] at h
    exact h

end TheoremB2

/-! ## 8. Theorem B′: the momentum -/

section TheoremBprime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A step of Theorem B′ (its conjunct (d), of which (a) is the instance with no forces among the
parts of `l`): on a window on which the parts outside `l` have the same momenta in `α` and `β`, the
total momentum is the same at every moment in each and the two agree before the change, what acts on
the parts of `l` from outside is `Φ_a(T, x_a(T))` in both, and the forces among the parts of `l` add
to zero, the totals `Σ_{a∈L} Φ_a(T, x_a(T))` agree in `α` and `β` (`L`: the set of the parts of `l`,
not the length L; there is no difference between inside and outside L). -/
theorem momentum_window_step {n : ℕ} (L : Finset (Fin n)) (T₀ τ : ℝ)
    (Φ : Fin n → ℝ → E → E) (xα xβ pα pβ Fα Fβ Iα Iβ : Fin n → ℝ → E)
    (hR : ∀ T ∈ Set.Ioo T₀ (T₀ + τ), ∀ a ∈ L,
      Fα a T = Φ a T (xα a T) + Iα a T ∧ Fβ a T = Φ a T (xβ a T) + Iβ a T)
    (hI : ∀ T ∈ Set.Ioo T₀ (T₀ + τ), ∑ a ∈ L, Iα a T = 0 ∧ ∑ a ∈ L, Iβ a T = 0)
    (hp : ∀ a, ∀ T ∈ Set.Ioo T₀ (T₀ + τ),
      HasDerivAt (pα a) (Fα a T) T ∧ HasDerivAt (pβ a) (Fβ a T) T)
    (hPα : ∀ T T' : ℝ, ∑ a, pα a T = ∑ a, pα a T')
    (hPβ : ∀ T T' : ℝ, ∑ a, pβ a T = ∑ a, pβ a T')
    (hbefore : ∃ T₁, ∀ a, pβ a T₁ = pα a T₁)
    (hout : ∀ a ∉ L, ∀ T ∈ Set.Ioo T₀ (T₀ + τ), pβ a T = pα a T) :
    ∀ T ∈ Set.Ioo T₀ (T₀ + τ), ∑ a ∈ L, (Φ a T (xβ a T) - Φ a T (xα a T)) = 0 := by
  obtain ⟨T₁, hT₁⟩ := hbefore
  -- the totals agree at every moment
  have htot : ∀ T, ∑ a, pβ a T = ∑ a, pα a T := by
    intro T
    rw [hPβ T T₁, hPα T T₁]
    exact Finset.sum_congr rfl fun a _ => hT₁ a
  -- so the parts of `l` hold the same momentum on the window
  have hL : ∀ T ∈ Set.Ioo T₀ (T₀ + τ), ∑ a ∈ L, (pβ a T - pα a T) = 0 := by
    intro T hT
    have h1 := htot T
    rw [← Finset.sum_add_sum_compl L, ← Finset.sum_add_sum_compl L (fun a => pα a T)] at h1
    have h2 : ∑ a ∈ Lᶜ, pβ a T = ∑ a ∈ Lᶜ, pα a T :=
      Finset.sum_congr rfl fun a ha => hout a (Finset.mem_compl.1 ha) T hT
    rw [h2, add_left_inj] at h1
    rw [Finset.sum_sub_distrib, h1, sub_self]
  intro T hT
  -- the derivative of a function that vanishes near `T`
  have hderiv : HasDerivAt (fun T => ∑ a ∈ L, (pβ a T - pα a T))
      (∑ a ∈ L, (Fβ a T - Fα a T)) T := by
    have := HasDerivAt.sum (u := L) fun a _ => ((hp a T hT).2.sub (hp a T hT).1)
    convert this using 1
    funext s
    simp [Finset.sum_apply]
  have hzero : HasDerivAt (fun T => ∑ a ∈ L, (pβ a T - pα a T)) 0 T := by
    apply (hasDerivAt_const T (0 : E)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hT.1 hT.2] with s hs
    exact hL s hs
  have hF : ∑ a ∈ L, (Fβ a T - Fα a T) = 0 := hderiv.unique hzero
  have hsplit : ∑ a ∈ L, (Fβ a T - Fα a T) =
      ∑ a ∈ L, (Φ a T (xβ a T) - Φ a T (xα a T)) + (∑ a ∈ L, Iβ a T - ∑ a ∈ L, Iα a T) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(hR T hT a ha).1, (hR T hT a ha).2]
    abel
  rw [hsplit, (hI T hT).1, (hI T hT).2, sub_zero, add_zero] at hF
  exact hF

/-- **Theorem B′: every delayed law in which a part responds where it is breaks the conservation of
momentum after a change the earlier state does not fix** (`doc5\derive\ATONCE_GENERAL.md` section 3,
Theorem B′; target 4; the general statement R5 of the axioms page links).

The setting: the history `α` and the history `β`, the same up to `T₀`, with a change of body `l`
(parts `L`; `L` is the set of the parts of `l`, not the length L, and there is
no difference between inside and outside L) at `T₀`; places `x`, momenta `p`, what acts `F`, per
part and moment; a window `(T₀, T₀ + τ)`. For every number `n` of parts and every real normed space
`E` of places:

* **(a)** On the window `W_l` (`τ` the least light-time between a part of `l` and any other part,
  `l`'s own parts included), with R for everything that acts on the parts of `l`: if the momentum is
  the same at every moment in `α` and in `β` and the two agree before the change, and the parts
  outside `l` have the same momenta in both on the window, then
  `Σ_{a∈L} [Φ_a(T, x^β_a(T)) − Φ_a(T, x^α_a(T))] = 0` at every moment of the window.
* **(b)** With the derivatives of `Φ_a` at `(T₀, x_a(T₀))` and the outcome `u` of the change (the
  velocities just after `T₀` are `v₀` in `α` and `v₀ + u` in `β`):
  `Σ_{a∈L} ∂_yΦ_a(T₀, x_a(T₀)) u_a = 0`, written `Σ_{a∈L} DΦ_a (0, u_a) = 0`; for every outcome `u`
  of `S_l`, each with its history `β`.
* **(c)** With the outcomes confined to `S_l = {u : Σ_{a∈L} ρ_a u_a = 0}` (`L` the set of the parts
  of `l`, not the length L: there is no difference between inside and outside L; factors `ρ_a ≠ 0`;
  for a body at rest coming apart into its parts in one way, the parts' energies after the change,
  CHECK-ATONCE k2 (S1)): (b) for every `u` of `S_l` holds exactly when `∂_yΦ_a = ρ_a Γ` for one map
  `Γ` and every part `a` of `l`; a larger span asks more.
* **(d)** The same argument on the window `W` of Theorem B (`τ` the least light-time between a part
  of `l` and a part outside `l`), with R only for what the parts outside `l` give the parts of `l`
  (`Φ_a`), and what the parts of `l` give each other (`I_a`) adding to zero at every moment: the
  same conclusion as (a). (a) is the instance of (d) with `I = 0`.

Hypotheses and labels:
* `hR`, R: `F_a(T) = Φ_a(T, x_a(T))` (in (d): plus `I_a(T)`), with the same `Φ_a` in `α` and `β`:
  HYPOTHESIS, UNTRACED (a part responds where it is, at that moment, with no memory of its own
  history after the change; its inputs, the other parts' histories up to the light-times, are
  histories before `T₀` on the window: the class 𝔇, the premise under test). R's exclusion of a
  part's memory of its own history is needed: with that memory the momentum can be kept on the
  window, while the amount of energy still fails (`delayed_law_breaks_energy`; CHECK-ATONCE k4
  (M0)).
* `hp`, `dp_a/dT = F_a` on the window: A4 (IMPORT).
* `hPα`, `hPβ`, the total momentum the same at every moment in each history (the change keeps the
  momentum): A3.4's conservation clause (DEFINITION) with HOLD-P (HYPOTHESIS: the bodies and light
  hold all the momentum; the session's form; hint: the author's conditional yes), H5 and COL.
* `hbefore`, the histories are the same at some moment before the change: D7 (DEFINITION).
* `hout`, the parts outside `l` have the same momenta in both on the window: Lemma W (D5 with U).
* `hI` (in (d) only): the forces among the parts of `l` add to zero at every moment (the premise I
  of AT_ONCE: UNTRACED).
* in (b): `hΦ`, a derivative of `(T, y) ↦ Φ_a(T, y)` at `(T₀, x_a(T₀))`, jointly in the moment and
  the place (a derivative in `T` included; `momentum_b_diffY` gives (b) under `DiffY`, with none);
  the places do not jump and the outcome `u` changes the
  velocities: D7 with COL. In (c): `ρ_a ≠ 0`, mathematics.

**Whether (d) contains the case of `delayed_force_changes_momentum`** (Damage.lean, a chosen
arrangement; kept as it is): its setting, yes, as an instance of the contrapositive of (d), with
that theorem's evaluation as the input (`L`: the set of the parts of
`l`, not the length L; there is no difference between inside and outside L). With `E = ℝ × ℝ`, `L`
the halves of the body that comes apart, `Φ_a(T, y)` the pair force of that theorem from the other
body at its place on the half at `y`, `I` the forces between the halves, and a moment of the window
at which the halves are at `(d, s)` and `(d, −s)` in `β` and together at `(d, 0)` in `α` (the places
taken as given at that moment, as there), (d) asks `Σ_{a∈L} Φ_a(T, x^β_a) = Σ_{a∈L} Φ_a(T, x^α_a)`;
that theorem, with its companion `forces_at_one_moment_add_to_zero`, computes that the totals differ
by `(K (1 − q), 0)` (its `K` and `q`), with `q < 1` for `s ≠ 0`. So there the hypotheses of (d)
cannot all hold: with R, I, A4 and Lemma W, the total momentum is not the same at every moment. The
case is not an instance of (a) to (c): with the halves at a common place `W_l` is empty
(CHECK-ATONCE correction 6). A Lean check of the substitution would be a specific instance (a
worked example) and is not written here. What (d) does not give is that evaluation: no statement of
this file says when the two totals differ for a body whose parts start at a common place (there the
criterion of (b) and (c), on the derivative just after the change, is silent: `W_l` is empty, and
for equal parts moving apart oppositely the first derivative of the sum is zero). So that theorem is
not an instance of (d); references that cite it for the general statement go to (d) with (b) and
(c), and its evaluation at a chosen arrangement is a worked example.

The converse, at once: under the at-once law the forces add to zero at every moment and the total
momentum is the same at every moment (`shift_identity`, with what acts given by the arrangement at the moment; and
`momentum_rate_eq_mismatch_sum` (iii), with `momentum_same_on_interval` between changes, in
`Proofs/General/AtOnceCycles.lean`; not restated). Which of Einstein's objects it tests: the premise of a front at the speed of light,
together with HOLD-P (his (8) and (8a) give the pattern of clocks and rulers momentum `t^λ_σ` of its
own); not his test, his one fixed number, or a solution of his equations. Class: GENERAL with R
(every `n`, every `L` (`L`: the set of the parts of `l`, not the length L; there is
no difference between inside and outside L), every `Φ`, every history, every window); (c) for every
set of nonzero factors. Gate: G1 R5, EP-9 (the momentum), Document 3 result 3; G2 with (d),
references that cite the specific `delayed_force_changes_momentum` for the general statement go
here (gate point 9; the controller's steps); its evaluation at a chosen arrangement is a
worked example that (d) does not give; G3 GENERAL with R; G4 pass; G5 the split is an
instance of (d), not of (a) to (c); G6 passes for the general statement, short of that theorem by
its evaluation at a chosen arrangement; G7 needed (R5 links it); G8 N. -/
theorem delayed_law_breaks_momentum {n : ℕ} :
    -- (a) on `W_l`, with R for everything that acts on the parts of `l`
    (∀ (L : Finset (Fin n)) (T₀ τ : ℝ) (Φ : Fin n → ℝ → E → E)
      (xα xβ pα pβ Fα Fβ : Fin n → ℝ → E),
      (∀ T ∈ Set.Ioo T₀ (T₀ + τ), ∀ a ∈ L, Fα a T = Φ a T (xα a T) ∧ Fβ a T = Φ a T (xβ a T)) →
      (∀ a, ∀ T ∈ Set.Ioo T₀ (T₀ + τ),
        HasDerivAt (pα a) (Fα a T) T ∧ HasDerivAt (pβ a) (Fβ a T) T) →
      (∀ T T' : ℝ, ∑ a, pα a T = ∑ a, pα a T') →
      (∀ T T' : ℝ, ∑ a, pβ a T = ∑ a, pβ a T') →
      (∃ T₁, ∀ a, pβ a T₁ = pα a T₁) →
      (∀ a ∉ L, ∀ T ∈ Set.Ioo T₀ (T₀ + τ), pβ a T = pα a T) →
      ∀ T ∈ Set.Ioo T₀ (T₀ + τ), ∑ a ∈ L, (Φ a T (xβ a T) - Φ a T (xα a T)) = 0) ∧
    -- (b) the derivative just after the change
    (∀ (L : Finset (Fin n)) (T₀ τ : ℝ) (Φ : Fin n → ℝ → E → E) (DΦ : Fin n → (ℝ × E) →L[ℝ] E)
      (xα xβ pα pβ Fα Fβ : Fin n → ℝ → E) (v₀ u : Fin n → E),
      0 < τ →
      (∀ T ∈ Set.Ioo T₀ (T₀ + τ), ∀ a ∈ L, Fα a T = Φ a T (xα a T) ∧ Fβ a T = Φ a T (xβ a T)) →
      (∀ a, ∀ T ∈ Set.Ioo T₀ (T₀ + τ),
        HasDerivAt (pα a) (Fα a T) T ∧ HasDerivAt (pβ a) (Fβ a T) T) →
      (∀ T T' : ℝ, ∑ a, pα a T = ∑ a, pα a T') →
      (∀ T T' : ℝ, ∑ a, pβ a T = ∑ a, pβ a T') →
      (∃ T₁, ∀ a, pβ a T₁ = pα a T₁) →
      (∀ a ∉ L, ∀ T ∈ Set.Ioo T₀ (T₀ + τ), pβ a T = pα a T) →
      (∀ a ∈ L, HasFDerivAt (fun r : ℝ × E => Φ a r.1 r.2) (DΦ a) (T₀, xα a T₀)) →
      (∀ a, xβ a T₀ = xα a T₀) →
      (∀ a, HasDerivWithinAt (xα a) (v₀ a) (Set.Ici T₀) T₀) →
      (∀ a, HasDerivWithinAt (xβ a) (v₀ a + u a) (Set.Ici T₀) T₀) →
      ∑ a ∈ L, DΦ a (0, u a) = 0) ∧
    -- (c) with the outcomes confined to `Σ ρ_a u_a = 0`
    (∀ (L : Finset (Fin n)) (ρ : Fin n → ℝ) (D : Fin n → E →L[ℝ] E), (∀ a ∈ L, ρ a ≠ 0) →
      ((∀ u : Fin n → E, (∀ c ∉ L, u c = 0) → ∑ a ∈ L, ρ a • u a = 0 →
          ∑ a ∈ L, D a (u a) = 0) ↔
        ∃ Γ : E →L[ℝ] E, ∀ a ∈ L, D a = ρ a • Γ)) ∧
    -- (d) on `W`, with R for what the parts outside `l` give the parts of `l`, and the forces
    -- among the parts of `l` adding to zero at every moment
    (∀ (L : Finset (Fin n)) (T₀ τ : ℝ) (Φ : Fin n → ℝ → E → E)
      (xα xβ pα pβ Fα Fβ Iα Iβ : Fin n → ℝ → E),
      (∀ T ∈ Set.Ioo T₀ (T₀ + τ), ∀ a ∈ L,
        Fα a T = Φ a T (xα a T) + Iα a T ∧ Fβ a T = Φ a T (xβ a T) + Iβ a T) →
      (∀ T ∈ Set.Ioo T₀ (T₀ + τ), ∑ a ∈ L, Iα a T = 0 ∧ ∑ a ∈ L, Iβ a T = 0) →
      (∀ a, ∀ T ∈ Set.Ioo T₀ (T₀ + τ),
        HasDerivAt (pα a) (Fα a T) T ∧ HasDerivAt (pβ a) (Fβ a T) T) →
      (∀ T T' : ℝ, ∑ a, pα a T = ∑ a, pα a T') →
      (∀ T T' : ℝ, ∑ a, pβ a T = ∑ a, pβ a T') →
      (∃ T₁, ∀ a, pβ a T₁ = pα a T₁) →
      (∀ a ∉ L, ∀ T ∈ Set.Ioo T₀ (T₀ + τ), pβ a T = pα a T) →
      ∀ T ∈ Set.Ioo T₀ (T₀ + τ), ∑ a ∈ L, (Φ a T (xβ a T) - Φ a T (xα a T)) = 0) := by
  -- (a) is (d) with no forces among the parts of `l`
  have ha : ∀ (L : Finset (Fin n)) (T₀ τ : ℝ) (Φ : Fin n → ℝ → E → E)
      (xα xβ pα pβ Fα Fβ : Fin n → ℝ → E),
      (∀ T ∈ Set.Ioo T₀ (T₀ + τ), ∀ a ∈ L, Fα a T = Φ a T (xα a T) ∧ Fβ a T = Φ a T (xβ a T)) →
      (∀ a, ∀ T ∈ Set.Ioo T₀ (T₀ + τ),
        HasDerivAt (pα a) (Fα a T) T ∧ HasDerivAt (pβ a) (Fβ a T) T) →
      (∀ T T' : ℝ, ∑ a, pα a T = ∑ a, pα a T') →
      (∀ T T' : ℝ, ∑ a, pβ a T = ∑ a, pβ a T') →
      (∃ T₁, ∀ a, pβ a T₁ = pα a T₁) →
      (∀ a ∉ L, ∀ T ∈ Set.Ioo T₀ (T₀ + τ), pβ a T = pα a T) →
      ∀ T ∈ Set.Ioo T₀ (T₀ + τ), ∑ a ∈ L, (Φ a T (xβ a T) - Φ a T (xα a T)) = 0 := by
    intro L T₀ τ Φ xα xβ pα pβ Fα Fβ hR hp hPα hPβ hbefore hout
    exact momentum_window_step L T₀ τ Φ xα xβ pα pβ Fα Fβ (fun _ _ => 0) (fun _ _ => 0)
      (fun T hT a haL => by simp [(hR T hT a haL).1, (hR T hT a haL).2])
      (fun T _ => by simp) hp hPα hPβ hbefore hout
  refine ⟨ha, ?_, ?_, ?_⟩
  · intro L T₀ τ Φ DΦ xα xβ pα pβ Fα Fβ v₀ u hτ hR hp hPα hPβ hbefore hout hΦ hplace hxα hxβ
    have hW := ha L T₀ τ Φ xα xβ pα pβ Fα Fβ hR hp hPα hPβ hbefore hout
    have hterm : ∀ a ∈ L, HasDerivWithinAt (fun T => Φ a T (xβ a T) - Φ a T (xα a T))
        (DΦ a (0, u a)) (Set.Ici T₀) T₀ := by
      intro a haL
      have hΦα : HasDerivWithinAt (fun T => Φ a T (xα a T)) (DΦ a (1, v₀ a)) (Set.Ici T₀) T₀ :=
        (hΦ a haL).comp_hasDerivWithinAt (l := fun r : ℝ × E => Φ a r.1 r.2) T₀
          ((hasDerivWithinAt_id T₀ _).prodMk (hxα a))
      have hΦ' : HasFDerivAt (fun r : ℝ × E => Φ a r.1 r.2) (DΦ a) (T₀, xβ a T₀) := by
        rw [hplace a]
        exact hΦ a haL
      have hΦβ : HasDerivWithinAt (fun T => Φ a T (xβ a T)) (DΦ a (1, v₀ a + u a))
          (Set.Ici T₀) T₀ :=
        hΦ'.comp_hasDerivWithinAt (l := fun r : ℝ × E => Φ a r.1 r.2) T₀
          ((hasDerivWithinAt_id T₀ _).prodMk (hxβ a))
      have e : DΦ a (1, v₀ a + u a) - DΦ a (1, v₀ a) = DΦ a (0, u a) := by
        rw [← map_sub]
        congr 1
        ext <;> simp
      rw [← e]
      exact hΦβ.sub hΦα
    have hsum := HasDerivWithinAt.sum (u := L) hterm
    have hsum' : HasDerivWithinAt (fun T => ∑ a ∈ L, (Φ a T (xβ a T) - Φ a T (xα a T)))
        (∑ a ∈ L, DΦ a (0, u a)) (Set.Ici T₀) T₀ := by
      convert hsum using 1
      funext s
      simp [Finset.sum_apply]
    exact rightDeriv_eq_zero_of_vanish hτ hsum' (by simp [hplace]) hW
  · intro L ρ D hρ
    constructor
    · intro h
      by_cases hL : L.Nonempty
      · obtain ⟨a₀, ha₀⟩ := hL
        refine ⟨(ρ a₀)⁻¹ • D a₀, fun a haL => ?_⟩
        ext w
        by_cases haa : a = a₀
        · subst haa
          simp [smul_smul, mul_inv_cancel₀ (hρ a haL)]
        · set u : Fin n → E := Pi.single a ((ρ a)⁻¹ • w) - Pi.single a₀ ((ρ a₀)⁻¹ • w) with hu
          have hsupp : ∀ c ∉ L, u c = 0 := by
            intro c hc
            have h1 : c ≠ a := fun e => hc (e ▸ haL)
            have h2 : c ≠ a₀ := fun e => hc (e ▸ ha₀)
            simp [hu, h1, h2]
          have hsingle : ∀ (f : Fin n → E → E) (b : Fin n) (y : E), b ∈ L → (∀ c, f c 0 = 0) →
              ∑ c ∈ L, f c ((Pi.single b y : Fin n → E) c) = f b y := by
            intro f b y hb hf0
            rw [Finset.sum_eq_single b]
            · simp
            · intro c _ hcb
              simp [hcb, hf0]
            · intro hb'
              exact absurd hb hb'
          have hρu : ∑ c ∈ L, ρ c • u c = 0 := by
            simp only [hu, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
            rw [hsingle (fun c y => ρ c • y) a _ haL (fun c => smul_zero _),
              hsingle (fun c y => ρ c • y) a₀ _ ha₀ (fun c => smul_zero _), smul_smul, smul_smul,
              mul_inv_cancel₀ (hρ a haL), mul_inv_cancel₀ (hρ a₀ ha₀), sub_self]
          have hDu := h u hsupp hρu
          simp only [hu, Pi.sub_apply, map_sub, Finset.sum_sub_distrib] at hDu
          rw [hsingle (fun c y => D c y) a _ haL (fun c => map_zero _),
            hsingle (fun c y => D c y) a₀ _ ha₀ (fun c => map_zero _), sub_eq_zero, map_smul,
            map_smul] at hDu
          have := congrArg (fun y => ρ a • y) hDu
          simp only [smul_smul, mul_inv_cancel₀ (hρ a haL), one_smul] at this
          rw [this]
          simp [smul_smul]
      · refine ⟨0, fun a haL => absurd ⟨a, haL⟩ hL⟩
    · rintro ⟨Γ, hΓ⟩ u _ hu
      rw [Finset.sum_congr rfl fun a haL => by rw [hΓ a haL]]
      simp only [smul_apply, ← map_smul, ← map_sum, hu, map_zero]
  · intro L T₀ τ Φ xα xβ pα pβ Fα Fβ Iα Iβ hR hI hp hPα hPβ hbefore hout
    exact momentum_window_step L T₀ τ Φ xα xβ pα pβ Fα Fβ Iα Iβ hR hI hp hPα hPβ hbefore hout

end TheoremBprime

/-! ## 10. Two stronger forms, added after the independent review (REV-11, R11-01 and R11-06)

Added by LEAN-FIX-11 on 4 December 2026, after the existing declarations, so that the lines the
documents link move as little as possible. No existing name and no existing statement is changed.
Each new headline is stronger than the existing theorem it strengthens, and that theorem is
its instance: an `example` after each checks it (an `example` is elaborated at every build and adds
no name to the library).

* `circumstance_one_partner_no_motion`: Theorem S with (CL), distinct places and the light-time
  asked of one other part for each part, where `circumstance_implies_no_motion` asks them of every
  pair.
* `DiffY`, with the steps `diffY_of_joint`, `diffY_of_cont_partial` and `diffY_along`: the
  regularity of R with no derivative in the moment. The joint derivative that Theorem B2 (ii) and
  Theorem B′ (b) ask gives it, and so does the regularity of the corrected derivation (CHECK-B2,
  correction 3); neither of those two contains the other.
* `momentum_b_diffY` and `noPotentialCoupling_ii_diffY`: Theorem B′ (b) and Theorem B2 (ii) under
  `DiffY`. -/

section TheoremSOnePartner

/-- **Theorem S with one partner for each part: no part moves** (`doc5\derive\ATONCE_GENERAL.md`
section 3, Theorem S; REV-11, R11-01).

For every type `ι` of parts, every metric space `P` of places (every real normed space is one),
every `C > 0`, every motion `x` and every light-time `τ`: if the places are continuous and every
part `a` has a partner `b`, a part at a place distinct from that of `a` at every moment, such that
`τ_ab` is the light-time of D5 between them at every moment and (CL) holds for `a` and `b` at every
moment, then `x a T₁ = x a T₂` for every part `a` and all moments `T₁`, `T₂`: no part moves. The
partner may differ from part to part, and need not be mutual.

Hypotheses and labels (no hypothesis of physics; no law of what acts and no conservation law is
used):
* `hC`, `C > 0`: the constant `C` named, its value not printed.
* `hcont`, the places are continuous in `T` (D7, the places do not jump): DEFINITION.
* `hpartner`, for every part `a` a part `b` with: `x_a(T) ≠ x_b(T)` at every moment (D1; it makes
  `b` another part): DEFINITION; `τ_ab(T) > 0` and `C τ_ab(T) = |x_a(T) − x_b(T − τ_ab(T))|` at
  every moment (D5's light-time): DEFINITION; and (CL) for `a` and `b`: at every moment `T`, both
  are at their places of `T` at every moment `s` with `T − τ_ab(T) ≤ s ≤ T`, the antecedent of the
  implication (the session's words, with his yes of 3 December 2026; this mathematical form is the
  session's).

Route: that of `circumstance_implies_no_motion`, whose argument uses one other part for each part.
On (CL) the light-time at every moment is the distance at that moment divided by `C`; by continuity
and distinct places it stays above a positive bound near every moment, so the place of `a` is
locally constant on ℝ, and ℝ is connected.

`circumstance_implies_no_motion` is its instance in which (CL), distinct places and the light-time
are asked of every pair, any other part being a partner (checked by the `example` below). Class:
GENERAL (every type of parts in which every part has a partner, every metric space of places, every
continuous motion); stronger than `circumstance_implies_no_motion`. Which of Einstein's objects it
tests: none; it is mathematics about the circumstance itself. It does not say that the conservation
laws under a delay exclude motion ((B3) (c) of the derivation). Gate: G1 his implication of
3 December 2026 (Document 3, result 3, and CE-3; Document 5), at the strength its proof gives; G2
`circumstance_implies_no_motion` does not give it (it asks more), and is its instance; G3 GENERAL;
G4 pass (no place singled out); G5 pass (it answers no objection); G6 stronger than
`circumstance_implies_no_motion`; G7 needed: without it the implication is proved only with (CL)
asked of every pair, more than it needs; G8 N; G9 the physics proof of Theorem S (the derivation's
section 3), whose argument already uses one other part for each part: no new physics proof. -/
theorem circumstance_one_partner_no_motion {ι : Type*} {P : Type*} [MetricSpace P] (C : ℝ)
    (hC : 0 < C) (x : ι → ℝ → P) (τ : ι → ι → ℝ → ℝ)
    (hcont : ∀ a, Continuous (x a))
    (hpartner : ∀ a : ι, ∃ b : ι, (∀ T, x a T ≠ x b T) ∧
      (∀ T, 0 < τ a b T ∧ C * τ a b T = dist (x a T) (x b (T - τ a b T))) ∧
      (∀ T, ∀ s : ℝ, T - τ a b T ≤ s → s ≤ T → x a s = x a T ∧ x b s = x b T)) :
    ∀ (a : ι) (T₁ T₂ : ℝ), x a T₁ = x a T₂ := by
  intro a
  obtain ⟨b, hdist, hτ, hcirc⟩ := hpartner a
  -- on (CL) the light-time at every moment is the distance at that moment divided by `C`
  have hτeq : ∀ T, C * τ a b T = dist (x a T) (x b T) := by
    intro T
    obtain ⟨hpos, heq⟩ := hτ T
    rw [heq, (hcirc T (T - τ a b T) le_rfl (by linarith)).2]
  have hloc : IsLocallyConstant (x a) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro T
    set d := dist (x a T) (x b T) with hd
    have hdpos : 0 < d := dist_pos.2 (hdist T)
    have hcd : Continuous fun s => dist (x a s) (x b s) := (hcont a).dist (hcont b)
    have hev1 : ∀ᶠ s in 𝓝 T, d / 2 < dist (x a s) (x b s) :=
      continuousAt_const.eventually_lt hcd.continuousAt (by simp only [← hd]; linarith)
    have hr : 0 < d / (2 * C) := by positivity
    have hev2 : ∀ᶠ s in 𝓝 T, dist s T < d / (2 * C) := Metric.ball_mem_nhds T hr
    filter_upwards [hev1, hev2] with s hs1 hs2
    rw [Real.dist_eq] at hs2
    have hτs : d / (2 * C) < τ a b s := by
      rw [div_lt_iff₀ (by positivity)]
      have := hτeq s
      nlinarith
    have hτT : d / (2 * C) < τ a b T := by
      rw [div_lt_iff₀ (by positivity)]
      have := hτeq T
      nlinarith
    rcases le_total T s with hTs | hsT
    · have h1 : s - τ a b s ≤ T := by
        have := (abs_lt.1 hs2).2
        linarith
      exact ((hcirc s T h1 hTs).1).symm
    · have h1 : T - τ a b T ≤ s := by
        have := (abs_lt.1 hs2).1
        linarith
      exact (hcirc T s h1 hsT).1
  exact fun T₁ T₂ => hloc.apply_eq_of_preconnectedSpace T₁ T₂

/-! `circumstance_implies_no_motion`, word for word, as the instance of
`circumstance_one_partner_no_motion` in which any other part is a partner. The check is elaborated
at every build and adds no name to the library. -/

example {ι : Type*} {P : Type*} [MetricSpace P] (C : ℝ)
    (hC : 0 < C) (x : ι → ℝ → P) (τ : ι → ι → ℝ → ℝ)
    (hcont : ∀ a, Continuous (x a))
    (hdist : ∀ a b, a ≠ b → ∀ T, x a T ≠ x b T)
    (hother : ∀ a : ι, ∃ b : ι, b ≠ a)
    (hτ : ∀ (a b : ι) (T : ℝ), a ≠ b →
      0 < τ a b T ∧ C * τ a b T = dist (x a T) (x b (T - τ a b T)))
    (hcirc : ∀ (a b : ι) (T : ℝ), a ≠ b → ∀ s : ℝ, T - τ a b T ≤ s → s ≤ T →
      x a s = x a T ∧ x b s = x b T) :
    ∀ (a : ι) (T₁ T₂ : ℝ), x a T₁ = x a T₂ :=
  circumstance_one_partner_no_motion C hC x τ hcont fun a => by
    obtain ⟨b, hba⟩ := hother a
    have hab : a ≠ b := fun h => hba h.symm
    exact ⟨b, hdist a b hab, fun T => hτ a b T hab, fun T => hcirc a b T hab⟩

end TheoremSOnePartner

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **`DiffY`: the regularity of R with no derivative in the moment** (REV-11, R11-06).
A definition.

`DiffY Φ D T₀ x₀`: the map `(T, y, y′) ↦ Φ(T, y′) − Φ(T, y)`, what acts at a place `y′` minus what
acts at a place `y` at the same moment `T`, has at `(T₀, x₀, x₀)` the derivative
`(t, h, h′) ↦ D(h′ − h)`. In words: near `(T₀, x₀)` that difference is `D(y′ − y)` plus a remainder
whose ratio to `|T − T₀| + ‖y − x₀‖ + ‖y′ − x₀‖` tends to zero (the definition of a derivative; an
exact statement). No derivative of `Φ` in the moment is asked: `Φ` may have a kink in `T` at `T₀`.
Under the premise under test a change of another body at `T₀ − τ` enters what the delayed law gives
a part at `T₀`, so what acts on that part can have such a kink under a law of the delayed class; the
joint derivative that Theorem B2 (ii) and Theorem B′ (b) ask excludes those laws, and `DiffY` does
not. Both that joint derivative (`diffY_of_joint`) and the regularity of the corrected derivation
(`diffY_of_cont_partial`; CHECK-B2, correction 3) give `DiffY`. Where it is asked, it is R's
regularity: HYPOTHESIS, UNTRACED with R. -/
def DiffY (Φ : ℝ → E → E) (D : E →L[ℝ] E) (T₀ : ℝ) (x₀ : E) : Prop :=
  HasFDerivAt (fun p : ℝ × E × E => Φ p.1 p.2.2 - Φ p.1 p.2.1)
    (D.comp ((ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E).comp
      (ContinuousLinearMap.snd ℝ ℝ (E × E)))) (T₀, x₀, x₀)

/-- A step: a derivative `DΦ` of `(T, y) ↦ Φ(T, y)` at `(T₀, x₀)`, jointly in the moment and the
place (the regularity `hΦ` of Theorem B2 (ii) and of Theorem B′ (b)), gives `DiffY` with
`D h = DΦ(0, h)` (mathematics: the derivative of a composition). -/
theorem diffY_of_joint (Φ : ℝ → E → E) (DΦ : (ℝ × E) →L[ℝ] E) (T₀ : ℝ) (x₀ : E)
    (h : HasFDerivAt (fun r : ℝ × E => Φ r.1 r.2) DΦ (T₀, x₀)) :
    DiffY Φ (DΦ.comp (ContinuousLinearMap.inr ℝ ℝ E)) T₀ x₀ := by
  have hA : HasFDerivAt (fun p : ℝ × E × E => (p.1, p.2.2))
      ((ContinuousLinearMap.fst ℝ ℝ (E × E)).prod
        ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))))
      (T₀, x₀, x₀) :=
    hasFDerivAt_fst.prodMk hasFDerivAt_snd.snd
  have hB : HasFDerivAt (fun p : ℝ × E × E => (p.1, p.2.1))
      ((ContinuousLinearMap.fst ℝ ℝ (E × E)).prod
        ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))))
      (T₀, x₀, x₀) :=
    hasFDerivAt_fst.prodMk hasFDerivAt_snd.fst
  have h2 := h.comp (g := fun r : ℝ × E => Φ r.1 r.2) (T₀, x₀, x₀) hA
  have h1 := h.comp (g := fun r : ℝ × E => Φ r.1 r.2) (T₀, x₀, x₀) hB
  unfold DiffY
  refine (h2.sub h1).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.inr_apply]
  rw [← map_sub]
  congr 1
  ext <;> simp

/-- A step: the regularity of the corrected derivation (CHECK-B2, correction 3) gives `DiffY`, with
less asked than it writes: a derivative `D′(T, y)` of `Φ(T, ·)` in the place at every `(T, y)` near
`(T₀, x₀)`, continuous at `(T₀, x₀)` in the moment and the place; no derivative in `T`, and no
continuity of `Φ` itself (mathematics: the mean-value inequality in the place, at each moment). -/
theorem diffY_of_cont_partial (Φ : ℝ → E → E) (D' : ℝ → E → E →L[ℝ] E) (T₀ : ℝ) (x₀ : E)
    (hD : ∀ᶠ r : ℝ × E in 𝓝 (T₀, x₀), HasFDerivAt (Φ r.1) (D' r.1 r.2) r.2)
    (hc : ContinuousAt (fun r : ℝ × E => D' r.1 r.2) (T₀, x₀)) :
    DiffY Φ (D' T₀ x₀) T₀ x₀ := by
  unfold DiffY
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  -- near `(T₀, x₀)`: a derivative in the place, within `ε / 2` of `D′(T₀, x₀)`
  have hev : ∀ᶠ r : ℝ × E in 𝓝 (T₀, x₀),
      HasFDerivAt (Φ r.1) (D' r.1 r.2) r.2 ∧ ‖D' r.1 r.2 - D' T₀ x₀‖ < ε / 2 := by
    refine hD.and ?_
    have h2 := (Metric.tendsto_nhds.1 hc.tendsto) (ε / 2) (by positivity)
    simpa [dist_eq_norm] using h2
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × E × E) hδ] with h hh
  have hnorm : ‖h‖ < δ := by simpa using hh
  have hsub : ∀ z ∈ Metric.ball x₀ δ,
      HasFDerivAt (Φ (T₀ + h.1)) (D' (T₀ + h.1) z) z ∧
        ‖D' (T₀ + h.1) z - D' T₀ x₀‖ < ε / 2 := by
    intro z hz
    have hmem : ((T₀ + h.1, z) : ℝ × E) ∈ Metric.ball (T₀, x₀) δ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ hz
      rw [Real.dist_eq, add_sub_cancel_left]
      exact lt_of_le_of_lt (norm_fst_le h) hnorm
    exact hball (T₀ + h.1, z) hmem
  have h21 : ‖h.2.1‖ ≤ ‖h‖ := (norm_fst_le h.2).trans (norm_snd_le h)
  have h22 : ‖h.2.2‖ ≤ ‖h‖ := (norm_snd_le h.2).trans (norm_snd_le h)
  have hy : x₀ + h.2.1 ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_le_of_lt h21 hnorm
  have hy' : x₀ + h.2.2 ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_le_of_lt h22 hnorm
  have hmv := (convex_ball x₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := Φ (T₀ + h.1)) (f' := D' (T₀ + h.1)) (φ := D' T₀ x₀) (C := ε / 2)
    (fun z hz => (hsub z hz).1.hasFDerivWithinAt) (fun z hz => (hsub z hz).2.le) hy hy'
  rw [add_sub_add_left_eq_sub] at hmv
  have hle : ‖h.2.2 - h.2.1‖ ≤ 2 * ‖h‖ := by
    calc ‖h.2.2 - h.2.1‖ ≤ ‖h.2.2‖ + ‖h.2.1‖ := norm_sub_le _ _
      _ ≤ 2 * ‖h‖ := by linarith
  have key : ‖Φ (T₀ + h.1) (x₀ + h.2.2) - Φ (T₀ + h.1) (x₀ + h.2.1) - D' T₀ x₀ (h.2.2 - h.2.1)‖
      ≤ ε * ‖h‖ := by
    calc _ ≤ ε / 2 * ‖h.2.2 - h.2.1‖ := hmv
      _ ≤ ε / 2 * (2 * ‖h‖) := by gcongr
      _ = ε * ‖h‖ := by ring
  simpa using key

/-- A step: along two motions `x^α`, `x^β` at the same place at `T₀`, with one-sided velocities
`vα`, `vβ` just after `T₀`, `T ↦ Φ(T, x^β(T)) − Φ(T, x^α(T))` has, just after `T₀`, the one-sided
derivative `D(vβ − vα)` (mathematics: the derivative of a composition, through `DiffY`). -/
theorem diffY_along (Φ : ℝ → E → E) (D : E →L[ℝ] E) (T₀ : ℝ) (xα xβ : ℝ → E) (vα vβ : E)
    (hD : DiffY Φ D T₀ (xα T₀)) (hplace : xβ T₀ = xα T₀)
    (hα : HasDerivWithinAt xα vα (Set.Ici T₀) T₀) (hβ : HasDerivWithinAt xβ vβ (Set.Ici T₀) T₀) :
    HasDerivWithinAt (fun T => Φ T (xβ T) - Φ T (xα T)) (D (vβ - vα)) (Set.Ici T₀) T₀ := by
  have hγ : HasDerivWithinAt (fun T => (T, xα T, xβ T)) ((1 : ℝ), vα, vβ) (Set.Ici T₀) T₀ :=
    (hasDerivWithinAt_id T₀ _).prodMk (hα.prodMk hβ)
  have hD' : HasFDerivAt (fun p : ℝ × E × E => Φ p.1 p.2.2 - Φ p.1 p.2.1)
      (D.comp ((ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E).comp
        (ContinuousLinearMap.snd ℝ ℝ (E × E)))) (T₀, xα T₀, xβ T₀) := by
    rw [hplace]
    exact hD
  have h : HasDerivWithinAt (fun T => Φ T (xβ T) - Φ T (xα T))
      ((D.comp ((ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E).comp
        (ContinuousLinearMap.snd ℝ ℝ (E × E)))) ((1 : ℝ), vα, vβ)) (Set.Ici T₀) T₀ :=
    hD'.comp_hasDerivWithinAt (l := fun p : ℝ × E × E => Φ p.1 p.2.2 - Φ p.1 p.2.1) T₀ hγ
  simpa using h

/-- **Theorem B′ (b) under `DiffY`: the derivative just after the change, with no derivative in
the moment asked** (`doc5\derive\ATONCE_GENERAL.md` section 3, Theorem B′; REV-11, R11-06).

For every number `n` of parts, every real normed space `E` of places, every set `L` of parts (`L`:
the set of the parts of body `l`, not the length L; there is no difference between inside and
outside L), every `Φ` and every list `D` of continuous linear maps: with the hypotheses of conjunct
(b) of `delayed_law_breaks_momentum` (R on the window, A4, the total momentum the same at every
moment in `α` and in `β`, the histories the same at a moment before the change, the parts outside
`l` with the same momenta in both on the window, the places equal at `T₀`, and the one-sided
velocities `v₀` in `α` and `v₀ + u` in `β` just after `T₀`), and with `DiffY (Φ a) (D a) T₀
(x^α_a(T₀))` for every part `a` of `l` in the place of the joint derivative:
`Σ_{a∈L} D_a(u_a) = 0`.

Hypotheses and labels (as in (b)):
* `hτ`, the window has positive length.
* `hR`, R: `F_a(T) = Φ_a(T, x_a(T))` with the same `Φ_a` in `α` and `β`: HYPOTHESIS, UNTRACED (its
  inputs, the other parts' histories up to the light-times, are histories before `T₀` on the
  window: the class 𝔇, the premise under test).
* `hp`, `dp_a/dT = F_a` on the window: A4 (IMPORT).
* `hPα`, `hPβ`, the total momentum the same at every moment in each history: A3.4's conservation
  clause (DEFINITION) with HOLD-P (HYPOTHESIS; the session's form; hint: the author's conditional yes), H5
  and COL.
* `hbefore`, the momenta equal in both histories at some moment `T₁` (any moment): D7 (DEFINITION).
* `hout`, the parts outside `l` with the same momenta in both on the window: Lemma W (D5 with U).
* `hΦ`, `DiffY`: R's regularity, with no derivative in the moment (HYPOTHESIS, UNTRACED with R).
* `hplace`, `hxα`, `hxβ`, the places do not jump and the outcome `u` changes the velocities: D7
  with COL.

Conjunct (b) of `delayed_law_breaks_momentum` is its instance through `diffY_of_joint`, with
`D_a h = DΦ_a(0, h)` (checked by the `example` below). Class: GENERAL with R (every `n`, every `L`
(`L`: the set of the parts of `l`, not the length L; there is no difference between inside and
outside L), every `Φ`, every history, every window). Which of Einstein's objects it tests: the
premise of a front at the speed of light, together with HOLD-P; not his test, his one fixed number
or a solution of his equations. Gate: G1 R5, EP-9 (the momentum), Document 3 result 3, as Theorem
B′ (b); G2 (b)
does not give it (it asks a derivative in `T`), and is its instance; G3 GENERAL with R; G4 pass;
G5 pass (it answers no objection); G6 stronger than (b), and it covers the regularity of the
corrected derivation (`diffY_of_cont_partial`); G7 needed: without it (b) is proved only for laws
with a derivative in the moment at `T₀`, not under the derivation's regularity; G8 N; G9 the
physics proof of Theorem B′ (the derivation's section 3, with CHECK-B2 correction 3): no new physics
proof. -/
theorem momentum_b_diffY {n : ℕ} (L : Finset (Fin n)) (T₀ τ : ℝ)
    (Φ : Fin n → ℝ → E → E) (D : Fin n → E →L[ℝ] E)
    (xα xβ pα pβ Fα Fβ : Fin n → ℝ → E) (v₀ u : Fin n → E) (hτ : 0 < τ)
    (hR : ∀ T ∈ Set.Ioo T₀ (T₀ + τ), ∀ a ∈ L, Fα a T = Φ a T (xα a T) ∧ Fβ a T = Φ a T (xβ a T))
    (hp : ∀ a, ∀ T ∈ Set.Ioo T₀ (T₀ + τ),
      HasDerivAt (pα a) (Fα a T) T ∧ HasDerivAt (pβ a) (Fβ a T) T)
    (hPα : ∀ T T' : ℝ, ∑ a, pα a T = ∑ a, pα a T')
    (hPβ : ∀ T T' : ℝ, ∑ a, pβ a T = ∑ a, pβ a T')
    (hbefore : ∃ T₁, ∀ a, pβ a T₁ = pα a T₁)
    (hout : ∀ a ∉ L, ∀ T ∈ Set.Ioo T₀ (T₀ + τ), pβ a T = pα a T)
    (hΦ : ∀ a ∈ L, DiffY (Φ a) (D a) T₀ (xα a T₀))
    (hplace : ∀ a, xβ a T₀ = xα a T₀)
    (hxα : ∀ a, HasDerivWithinAt (xα a) (v₀ a) (Set.Ici T₀) T₀)
    (hxβ : ∀ a, HasDerivWithinAt (xβ a) (v₀ a + u a) (Set.Ici T₀) T₀) :
    ∑ a ∈ L, D a (u a) = 0 := by
  have hW := (delayed_law_breaks_momentum (E := E) (n := n)).1 L T₀ τ Φ xα xβ pα pβ Fα Fβ hR hp
    hPα hPβ hbefore hout
  have hterm : ∀ a ∈ L, HasDerivWithinAt (fun T => Φ a T (xβ a T) - Φ a T (xα a T))
      (D a (u a)) (Set.Ici T₀) T₀ := by
    intro a haL
    have h := diffY_along (Φ a) (D a) T₀ (xα a) (xβ a) (v₀ a) (v₀ a + u a) (hΦ a haL) (hplace a)
      (hxα a) (hxβ a)
    rwa [add_sub_cancel_left] at h
  have hsum := HasDerivWithinAt.sum (u := L) hterm
  have hsum' : HasDerivWithinAt (fun T => ∑ a ∈ L, (Φ a T (xβ a T) - Φ a T (xα a T)))
      (∑ a ∈ L, D a (u a)) (Set.Ici T₀) T₀ := by
    convert hsum using 1
    funext s
    simp [Finset.sum_apply]
  exact rightDeriv_eq_zero_of_vanish hτ hsum' (by simp [hplace]) hW

/-! Conjunct (b) of `delayed_law_breaks_momentum`, word for word (its type, taken from the library),
as the instance of `momentum_b_diffY` through `diffY_of_joint`. The check is elaborated at every
build and adds no name to the library. -/

example {n : ℕ} : type_of% (delayed_law_breaks_momentum (E := E) (n := n)).2.1 := by
  intro L T₀ τ Φ DΦ xα xβ pα pβ Fα Fβ v₀ u hτ hR hp hPα hPβ hbefore hout hΦ hplace hxα hxβ
  simpa using momentum_b_diffY L T₀ τ Φ (fun a => (DΦ a).comp (ContinuousLinearMap.inr ℝ ℝ E))
    xα xβ pα pβ Fα Fβ v₀ u hτ hR hp hPα hPβ hbefore hout
    (fun a ha => diffY_of_joint (Φ a) (DΦ a) T₀ (xα a T₀) (hΦ a ha)) hplace hxα hxβ

end Regularity

section RegularityInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Theorem B2 (ii) under `DiffY`: among the parts of a body, with R, with no derivative in the
moment asked** (`doc5\derive\ATONCE_GENERAL.md` section 3, Theorem B2 (ii), with the corrections of
CHECK-B2; REV-11, R11-06).

The statement of (ii) of `delayed_law_leaves_no_potential_coupling`, word for word, but for the
regularity of R: in the place of a derivative `DΦ_a` of `(T, y) ↦ Φ_a(T, y)` at `(T₀, x_a(T₀))`,
jointly in the moment and the place, it asks `DiffY (Φ a) (D a) T₀ (x^α_a(T₀))` for every part `a`
of `l` (`L`: the set of the parts of `l`, not the length L; there is no difference between inside
and outside L), and `DΦ_a(0, u_a)` becomes `D_a(u_a)`. For every number `n` of parts, every real
inner-product space `E` and every `𝒰`: for every part `a` of `l`, every list `u` in the span of
`Sl` and every direction `q`, `⟪q, D_a u_a⟫ + D²𝒰(x(T₀))(u, Pi.single a q) = 0`, and so
`H_ab = D²𝒰(x(T₀))(Pi.single b p, Pi.single a q) = 0` for every two distinct parts `a`, `b` of `l`.
Proof: as (ii), with `diffY_along` for the one-sided derivative at `T₀`.

Hypotheses and labels (as in (ii)):
* the delayed class (the premise under test, general relativity's, in words: a change of `l` acts
  on the other parts only after the light-time), through Lemma W: the same `Φ_a` in `α` and `β u` (R
  with 𝔇: its inputs are histories before `T₀`) and, for the second change of `l` at `T`, what acts
  just after `T` unchanged (`hsame`: for `l`'s parts R gives V0, for the other parts 𝔇 gives it).
* the rates zero: A3.1 (DEFINITION) with H1, HOLD-E (HYPOTHESIS; the session's form; hints: the
  author's words of 7 November 2026 and his conditional yes), H2 (HYPOTHESIS) and H5, NL (HYPOTHESIS, UNTRACED).
* the outcome sets and their spans: COL with H4, full spans (HYPOTHESIS): the span of `Sl` holds
  every list on `L` (`L`: the set of the parts of `l`, not the length L; there is
  no difference between inside and outside L); at every moment of the window, the spans of the
  outcomes of `l`'s second change in `α` and in each `β u` hold every list on `L`.
* the places do not jump and the outcome changes the velocities just after `T₀`: D7 with COL; the
  second derivative of `𝒰` at the arrangement of `T₀`: D2 (H2).
* R: HYPOTHESIS, UNTRACED; its regularity `DiffY`, with no derivative in the moment (HYPOTHESIS,
  UNTRACED with R).

(ii) of `delayed_law_leaves_no_potential_coupling` is its instance through `diffY_of_joint`, with
`D_a h = DΦ_a(0, h)` (checked by the `example` below). Without H1 none of this follows. Class:
GENERAL (every `n`, every `L` (`L`: the set of the parts of `l`, not the length L; there is
no difference between inside and outside L), every delayed law with R, every history, every
window, every outcome set with the stated spans). Which of Einstein's objects it tests: the premise
of a front at the speed of light, together with H1; no solution of his equations. Gate: G1
Document 3 result 3 and CE-3, as Theorem B2 (ii); G2 (ii) does not give it (it asks a derivative
in `T`), and is its instance; G3 GENERAL; G4 pass; G5 pass (it answers no objection); G6 stronger
than (ii), and it covers the regularity of the corrected derivation (`diffY_of_cont_partial`): at
least as strong as the derivation in its regularity; G7 needed: without it (ii) is proved only for
laws with a derivative in the moment at `T₀`, not under the derivation's regularity, which holds
laws of the delayed class with a kink in `T` at `T₀`; G8 N; G9 the physics proof of Theorem B2 (the
derivation's section 3, with CHECK-B2 correction 3): no new physics proof. -/
theorem noPotentialCoupling_ii_diffY {n : ℕ} (𝒰 : (Fin n → E) → ℝ) :
    (∀ (L : Finset (Fin n)) (T₀ τ : ℝ) (xα : ℝ → Fin n → E) (v₀ : Fin n → E)
      (Sl : Set (Fin n → E)) (xβ : (Fin n → E) → ℝ → Fin n → E)
      (Zα : ℝ → Set (Fin n → E)) (Zβ : (Fin n → E) → ℝ → Set (Fin n → E))
      (vα : ℝ → Fin n → E) (vβ : (Fin n → E) → ℝ → Fin n → E)
      (Fα : ℝ → Fin n → E) (Fβ : (Fin n → E) → ℝ → Fin n → E)
      (Fα' : ℝ → (Fin n → E) → Fin n → E) (Fβ' : (Fin n → E) → ℝ → (Fin n → E) → Fin n → E)
      (Φ : Fin n → ℝ → E → E) (D : Fin n → E →L[ℝ] E),
      0 < τ →
      DifferentiableAt ℝ (fderiv ℝ 𝒰) (xα T₀) →
      HasDerivWithinAt xα v₀ (Set.Ici T₀) T₀ →
      (∀ u ∈ Sl, (∀ c ∉ L, u c = 0) ∧
        xβ u T₀ = xα T₀ ∧ HasDerivWithinAt (xβ u) (v₀ + u) (Set.Ici T₀) T₀) →
      (∀ u : Fin n → E, (∀ c ∉ L, u c = 0) → u ∈ Submodule.span ℝ Sl) →
      (∀ a ∈ L, DiffY (Φ a) (D a) T₀ (xα T₀ a)) →
      (∀ T ∈ Set.Ioo T₀ (T₀ + τ), ∀ a ∈ L, Fα T a = Φ a T (xα T a) ∧
        ∀ u ∈ Sl, Fβ u T a = Φ a T (xβ u T a)) →
      (∀ T ∈ Set.Ioo T₀ (T₀ + τ), (∀ z ∈ Zα T, ∀ c ∉ L, z c = 0) ∧
        ∀ u ∈ Sl, ∀ z ∈ Zβ u T, ∀ c ∉ L, z c = 0) →
      (∀ T ∈ Set.Ioo T₀ (T₀ + τ), ∀ z : Fin n → E, (∀ c ∉ L, z c = 0) →
        z ∈ Submodule.span ℝ (Zα T) ∧ ∀ u ∈ Sl, z ∈ Submodule.span ℝ (Zβ u T)) →
      (∀ T ∈ Set.Ioo T₀ (T₀ + τ), (∀ z ∈ Zα T, Fα' T z = Fα T) ∧
        ∀ u ∈ Sl, ∀ z ∈ Zβ u T, Fβ' u T z = Fβ u T) →
      (∀ T ∈ Set.Ioo T₀ (T₀ + τ),
        mismatchPower (Fα T) (fderiv ℝ 𝒰 (xα T)) (vα T) = 0 ∧
        (∀ z ∈ Zα T, mismatchPower (Fα' T z) (fderiv ℝ 𝒰 (xα T)) (vα T + z) = 0) ∧
        ∀ u ∈ Sl, mismatchPower (Fβ u T) (fderiv ℝ 𝒰 (xβ u T)) (vβ u T) = 0 ∧
          ∀ z ∈ Zβ u T, mismatchPower (Fβ' u T z) (fderiv ℝ 𝒰 (xβ u T)) (vβ u T + z) = 0) →
      (∀ a ∈ L, ∀ u ∈ Submodule.span ℝ Sl, ∀ q : E,
        inner ℝ q (D a (u a)) + fderiv ℝ (fderiv ℝ 𝒰) (xα T₀) u (Pi.single a q) = 0) ∧
      ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ p q : E,
        fderiv ℝ (fderiv ℝ 𝒰) (xα T₀) (Pi.single b p) (Pi.single a q) = 0) := by
  intro L T₀ τ xα v₀ Sl xβ Zα Zβ vα vβ Fα Fβ Fα' Fβ' Φ D hτ hU2 hxα hβ hspanL hΦ hR hZ
    hspanZ hsame hE
  have hidSl : ∀ a ∈ L, ∀ u ∈ Sl, ∀ q : E,
      inner ℝ q (D a (u a)) + fderiv ℝ (fderiv ℝ 𝒰) (xα T₀) u (Pi.single a q) = 0 := by
    intro a ha u hu q
    -- Theorem A for body `l` at every moment of the window, in `α` and in `β`
    have hA : ∀ T ∈ Set.Ioo T₀ (T₀ + τ),
        inner ℝ q (Φ a T (xα T a)) = -fderiv ℝ 𝒰 (xα T) (Pi.single a q) ∧
        inner ℝ q (Φ a T (xβ u T a)) = -fderiv ℝ 𝒰 (xβ u T) (Pi.single a q) := by
      intro T hT
      have h2α := at_once_from_energy L (Fα T) (Fα' T) (vα T) (fderiv ℝ 𝒰 (xα T))
        (Zα T) (hZ T hT).1 (hsame T hT).1 ⟨(hE T hT).1, (hE T hT).2.1⟩
      have h2β := at_once_from_energy L (Fβ u T) (Fβ' u T) (vβ u T)
        (fderiv ℝ 𝒰 (xβ u T)) (Zβ u T) ((hZ T hT).2 u hu) ((hsame T hT).2 u hu)
        ⟨((hE T hT).2.2 u hu).1, ((hE T hT).2.2 u hu).2⟩
      have hα := (h2α.2 (fun z hz => (hspanZ T hT z hz).1)).1 a ha q
      have hβ' := (h2β.2 (fun z hz => (hspanZ T hT z hz).2 u hu)).1 a ha q
      rw [(hR T hT a ha).1, real_inner_comm] at hα
      rw [(hR T hT a ha).2 u hu, real_inner_comm] at hβ'
      exact ⟨hα, hβ'⟩
    -- the one-sided derivative at the change
    have hplace : xβ u T₀ = xα T₀ := (hβ u hu).2.1
    have hxa : HasDerivWithinAt (fun T => xα T a) (v₀ a) (Set.Ici T₀) T₀ :=
      hasDerivWithinAt_pi.1 hxα a
    have hxb : HasDerivWithinAt (fun T => xβ u T a) (v₀ a + u a) (Set.Ici T₀) T₀ :=
      hasDerivWithinAt_pi.1 (hβ u hu).2.2 a
    have hdiff : HasDerivWithinAt (fun T => Φ a T (xβ u T a) - Φ a T (xα T a))
        (D a (u a)) (Set.Ici T₀) T₀ := by
      have h := diffY_along (Φ a) (D a) T₀ (fun T => xα T a) (fun T => xβ u T a) (v₀ a)
        (v₀ a + u a) (hΦ a ha) (congrFun hplace a) hxa hxb
      rwa [add_sub_cancel_left] at h
    have hinner : HasDerivWithinAt (fun T => inner ℝ q (Φ a T (xβ u T a) - Φ a T (xα T a)))
        (inner ℝ q (D a (u a))) (Set.Ici T₀) T₀ := by
      have h1 : HasDerivWithinAt
          (fun T => innerSL ℝ q (Φ a T (xβ u T a) - Φ a T (xα T a)))
          (innerSL ℝ q (D a (u a))) (Set.Ici T₀) T₀ :=
        (innerSL ℝ q).hasFDerivAt.comp_hasDerivWithinAt T₀ hdiff
      simpa only [innerSL_apply_apply] using h1
    have hcoup := (coupling_eq_mixed_deriv 𝒰 xα (xβ u) T₀ v₀ u (Pi.single a q) hU2 hplace hxα
      (hβ u hu).2.2).1
    have hsum := hinner.add hcoup
    refine rightDeriv_eq_zero_of_vanish hτ hsum ?_ ?_
    · simp [hplace]
    · intro T hT
      obtain ⟨h1, h2⟩ := hA T hT
      simp only [Pi.add_apply]
      rw [inner_sub_right, h1, h2]
      ring
  -- linear in the outcome: every list in the span
  have hidentity : ∀ a ∈ L, ∀ u ∈ Submodule.span ℝ Sl, ∀ q : E,
      inner ℝ q (D a (u a)) + fderiv ℝ (fderiv ℝ 𝒰) (xα T₀) u (Pi.single a q) = 0 := by
    intro a ha u hu q
    set ℓ : (Fin n → E) →L[ℝ] ℝ := (innerSL ℝ q).comp ((D a).comp
        (ContinuousLinearMap.proj a)) +
      (fderiv ℝ (fderiv ℝ 𝒰) (xα T₀)).flip (Pi.single a q) with hℓ
    have hℓu : ∀ v : Fin n → E, ℓ v =
        inner ℝ q (D a (v a)) + fderiv ℝ (fderiv ℝ 𝒰) (xα T₀) v (Pi.single a q) := by
      intro v
      simp [hℓ]
    have h := clm_zero_on_span ℓ Sl (fun v hv => by rw [hℓu]; exact hidSl a ha v hv q) u hu
    rw [hℓu] at h
    exact h
  refine ⟨hidentity, fun a ha b hb hab p q => ?_⟩
  have hu : ∀ c ∉ L, (Pi.single b p : Fin n → E) c = 0 := by
    intro c hc
    have hcb : c ≠ b := fun h => hc (h ▸ hb)
    simp [hcb]
  have h := hidentity a ha (Pi.single b p) (hspanL _ hu) q
  have hab' : a ≠ b := hab
  simp only [Pi.single_eq_of_ne hab', map_zero, inner_zero_right, zero_add] at h
  exact h

/-! (ii) of `delayed_law_leaves_no_potential_coupling`, word for word (its type, taken from the
library), as the instance of `noPotentialCoupling_ii_diffY` through `diffY_of_joint`. The check is
elaborated at every build and adds no name to the library. -/

example {n : ℕ} (𝒰 : (Fin n → E) → ℝ) :
    type_of% (delayed_law_leaves_no_potential_coupling 𝒰).2 := by
  intro L T₀ τ xα v₀ Sl xβ Zα Zβ vα vβ Fα Fβ Fα' Fβ' Φ DΦ hτ hU2 hxα hβ hspanL hΦ hR hZ
    hspanZ hsame hE
  have h := noPotentialCoupling_ii_diffY 𝒰 L T₀ τ xα v₀ Sl xβ Zα Zβ vα vβ Fα Fβ Fα' Fβ' Φ
    (fun a => (DΦ a).comp (ContinuousLinearMap.inr ℝ ℝ E)) hτ hU2 hxα hβ hspanL
    (fun a ha => diffY_of_joint (Φ a) (DΦ a) T₀ (xα T₀ a) (hΦ a ha)) hR hZ hspanZ hsame hE
  refine ⟨fun a ha u hu q => ?_, h.2⟩
  simpa using h.1 a ha u hu q

end RegularityInner

end Proofs.General.AtOnce

/-! ## 9. The axioms of every theorem -/

#print axioms Proofs.General.AtOnce.energy_rate_eq_mismatch_power
#print axioms Proofs.General.AtOnce.circumstance_implies_no_motion
#print axioms Proofs.General.AtOnce.rightDeriv_eq_zero_of_vanish
#print axioms Proofs.General.AtOnce.mismatchPower_add
#print axioms Proofs.General.AtOnce.mismatchPower_smul
#print axioms Proofs.General.AtOnce.mismatchPower_supported
#print axioms Proofs.General.AtOnce.clm_apply_supported
#print axioms Proofs.General.AtOnce.at_once_from_energy
#print axioms Proofs.General.AtOnce.delayed_law_breaks_energy
#print axioms Proofs.General.AtOnce.coupling_eq_mixed_deriv
#print axioms Proofs.General.AtOnce.turnGen_apply
#print axioms Proofs.General.AtOnce.turnGen_bracket
#print axioms Proofs.General.AtOnce.exists_ne_zero_perp
#print axioms Proofs.General.AtOnce.exists_unit_perp_two
#print axioms Proofs.General.AtOnce.shift_identity
#print axioms Proofs.General.AtOnce.turn_identity
#print axioms Proofs.General.AtOnce.cross_zero
#print axioms Proofs.General.AtOnce.sum_group_eq
#print axioms Proofs.General.AtOnce.cross_in_out
#print axioms Proofs.General.AtOnce.no_coupling_at
#print axioms Proofs.General.AtOnce.no_coupling_no_action
#print axioms Proofs.General.AtOnce.clm_zero_on_span
#print axioms Proofs.General.AtOnce.delayed_law_leaves_no_potential_coupling
#print axioms Proofs.General.AtOnce.momentum_window_step
#print axioms Proofs.General.AtOnce.delayed_law_breaks_momentum
#print axioms Proofs.General.AtOnce.circumstance_one_partner_no_motion
#print axioms Proofs.General.AtOnce.diffY_of_joint
#print axioms Proofs.General.AtOnce.diffY_of_cont_partial
#print axioms Proofs.General.AtOnce.diffY_along
#print axioms Proofs.General.AtOnce.momentum_b_diffY
#print axioms Proofs.General.AtOnce.noPotentialCoupling_ii_diffY

/-! ## 7. Added 4 December 2026: the rigid-turning line (Document 3, 3.3 (iii))

Added at the end of the file, so that no line above moves. The claim:
`rigid_turning_energy_rate_eq_turning_rate`. For every arrangement turning rigidly about any point
`o` at a moment, the rate of the amount of energy (L2) is the rate of the angular momentum about `o`
read along the turning: `dE/dT = ω·d𝒥_o/dT` with three distance coordinates
(`rigid_turning_line_three`), and the same with the turning given by any skew map `A` for any number
of distance coordinates. The physics proof is the derivation's L2 (`ATONCE_GENERAL.md`, section 3,
L2, its line on rigid turning). Which of Einstein's objects it tests: none; it is an identity of the
lines of energy and turning, for every law of what acts. -/

namespace Proofs.General.AtOnce

open Proofs.General.Motion

section RigidTurning

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **The rigid-turning line: for every arrangement turning rigidly about any point, under every law
of what acts, the rate of the amount of energy is the rate of the angular momentum about that point
read along the turning.**

For every real complete inner-product space `E` of places (three distance coordinates are one
instance; every number of distance coordinates is covered), every number `n` of parts with places
`x_a`, velocities `v_a`, momenta `p_a`, what acts `F_a` (any law: `F` is arbitrary) and own energies
`ε_a`, every potential-energy entry `𝒰` with its derivative `𝒰′` at the arrangement `x(T)`, every
moment `T`, every point `o` and every skew map `A` (`⟪A y, z⟫ = −⟪y, A z⟫`), with the hypotheses

* `hU`: `𝒰` is one function of the places of all the parts at the moment, with its derivative
  there: H2 (HYPOTHESIS; as in L2);
* `hwork`, `dε_a/dT = F_a · v_a`, and `hp`, `dp_a/dT = F_a`: A4 (IMPORT);
* `hx`, the places have the velocities `v`: mathematics;
* `hpv`, each momentum is along its part's velocity at `T`: UNTRACED (premise V, as in M-6 (ii),
  `angular_momentum_conserved`);
* `hrot`, `𝒰` is unchanged by the common turn `y ↦ o + exp(tA)(y − o)` of the places about `o`:
  the class (as in M-6 (i), `torques_sum_zero`);
* `hrigid`, the arrangement turns rigidly about `o` at `T`, `v_a = A(x_a − o)` for every part: the
  arrangements the statement is about (every rigid turning, about every point, at every rate);

then (i) `d/dT (Σ_a ε_a + 𝒰) = Σ_a (F_a · v_a + 𝒰′(Pi.single a v_a))` (L2, `Σ_a ŵ_a · v_a` with `ŵ_a`
what acts on part `a` minus what the present arrangement gives it); (ii) the same number is the rate
of `𝒥_A = Σ_a ⟪A(x_a − o), p_a⟫`, the angular momentum about `o` read along `A`; (iii) that number is
`Σ_a ⟪A(x_a − o), F_a⟫`, the moment about `o` of what acts, read along `A`. So `dE/dT = d𝒥_A/dT`.
With three distance coordinates and `A = ω ×`, `𝒥_A = ω · 𝒥_o` and `dE/dT = ω · d𝒥_o/dT`
(`rigid_turning_line_three`).

Class (G3): every space of places, every number of parts, every law of what acts, every potential
entry with the turning property, every point, every skew map, every moment. GENERAL. No body, centre,
number of bodies, chosen clock, power or special place is in a hypothesis. Which of Einstein's
objects it tests: none; it is an identity. The amount of energy here is `Σ_a ε_a + 𝒰`, the parts'
own energies and the potential entry: the whole amount between changes, with no light taken up or
sent out, where only the bodies and light hold energy (H1, HYPOTHESIS); the identity itself does not
use H1. The premise of general relativity it touches: that a change acts on other bodies only after
the time light takes, with the clocks and rulers given an entry of their own (his `t^λ_σ`, (8) and
(8a), 25 November 1915, p. 846) to hold what the bodies lose. In rigid turning, under every law, the
bodies' energy changes at `ω` times the rate of their angular momentum along `ω`; so, if the amount of
energy and the angular momentum are both the same at every moment, whatever takes up what the bodies
lose takes up energy at `ω` times the rate at which it takes up angular momentum along `ω`.
Gate: G1 Document 3, 3.3 (iii) (the rigid-turning line);
G2 not given by L2 alone (`energy_rate_eq_mismatch_power` has no turning line) nor by M-6 (its
`angular_momentum_conserved` needs what acts to be the derivative of one amount; here every law is
covered); G3 GENERAL; G4 pass (the point `o` is every point); G5 pass; G6 it weakens nothing on file;
G7 needed: without it 3.3 (iii) of Document 3 has no Lean statement; G8 N (one new general proof);
G9 its physics proof is the derivation's L2 (`ATONCE_GENERAL.md`, section 3), no new physics proof.
-/
theorem rigid_turning_energy_rate_eq_turning_rate {n : ℕ} (x v p F : Fin n → ℝ → E)
    (ε : Fin n → ℝ → ℝ) (𝒰 : (Fin n → E) → ℝ) (𝒰' : (Fin n → E) →L[ℝ] ℝ) (T : ℝ)
    (hU : HasFDerivAt 𝒰 𝒰' (fun a => x a T))
    (hwork : ∀ a, HasDerivAt (ε a) (inner ℝ (F a T) (v a T)) T)
    (hx : ∀ a, HasDerivAt (x a) (v a T) T)
    (hp : ∀ a, HasDerivAt (p a) (F a T) T)
    (hpv : ∀ a, ∃ μ : ℝ, p a T = μ • v a T)
    (A : E →L[ℝ] E) (hA : ∀ y z : E, inner ℝ (A y) z = -inner ℝ y (A z)) (o : E)
    (hrot : ∀ t : ℝ, 𝒰 (fun a => rotAbout A t o (x a T)) = 𝒰 (fun a => x a T))
    (hrigid : ∀ a, v a T = A (x a T - o)) :
    HasDerivAt (fun T => ∑ a, ε a T + 𝒰 (fun a => x a T))
      (∑ a, (inner ℝ (F a T) (v a T) + 𝒰' (Pi.single a (v a T)))) T ∧
    HasDerivAt (fun T => ∑ a, inner ℝ (A (x a T - o)) (p a T))
      (∑ a, (inner ℝ (F a T) (v a T) + 𝒰' (Pi.single a (v a T)))) T ∧
    ∑ a, (inner ℝ (F a T) (v a T) + 𝒰' (Pi.single a (v a T))) =
      ∑ a, inner ℝ (A (x a T - o)) (F a T) := by
  -- the energy line, L2
  have hE := hasDerivWithinAt_univ.1 (energy_rate_eq_mismatch_power x v F ε 𝒰 (fun _ => 𝒰') T
    Set.univ hU (fun a => (hwork a).hasDerivWithinAt) (fun a => (hx a).hasDerivWithinAt))
  -- the potential entry does not change along the common turn about o
  have hcurve :
      HasDerivAt (fun t : ℝ => fun a => rotAbout A t o (x a T)) (fun a => A (x a T - o)) 0 := by
    rw [hasDerivAt_pi]
    intro a
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (0 : ℝ)).clm_apply
      (hasDerivAt_const (0 : ℝ) (x a T - o))
    have h2 := h1.const_add o
    refine h2.congr_deriv ?_
    simp
  have hP0 : (fun a => rotAbout A 0 o (x a T)) = fun a => x a T := by
    funext a
    simp [rotAbout]
  have hcomp : HasDerivAt (fun t : ℝ => 𝒰 (fun a => rotAbout A t o (x a T)))
      (𝒰' (fun a => A (x a T - o))) 0 := by
    have hU0 : HasFDerivAt 𝒰 𝒰' ((fun t : ℝ => fun a => rotAbout A t o (x a T)) 0) := by
      simpa only [hP0] using hU
    exact hU0.comp_hasDerivAt 0 hcurve
  have hconst : HasDerivAt (fun t : ℝ => 𝒰 (fun a => rotAbout A t o (x a T))) 0 0 := by
    have : (fun t : ℝ => 𝒰 (fun a => rotAbout A t o (x a T))) = fun _ => 𝒰 (fun a => x a T) :=
      funext fun t => hrot t
    rw [this]
    exact hasDerivAt_const 0 _
  have h0 : 𝒰' (fun a => A (x a T - o)) = 0 := hcomp.unique hconst
  have hsplit : (fun a => A (x a T - o)) = ∑ a, Pi.single a (A (x a T - o)) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsplit, map_sum] at h0
  have hrate : ∑ a, (inner ℝ (F a T) (v a T) + 𝒰' (Pi.single a (v a T))) =
      ∑ a, inner ℝ (A (x a T - o)) (F a T) := by
    simp only [hrigid]
    rw [Finset.sum_add_distrib, h0, add_zero]
    exact Finset.sum_congr rfl fun a _ => real_inner_comm _ _
  -- the turning line read along A
  have hself : ∀ q : E, inner ℝ (A q) q = 0 := by
    intro q
    have h1 := hA q q
    have h2 : inner ℝ q (A q) = inner ℝ (A q) q := real_inner_comm _ _
    linarith
  have hJ : ∀ a, HasDerivAt (fun T => inner ℝ (A (x a T - o)) (p a T))
      (inner ℝ (A (x a T - o)) (F a T)) T := by
    intro a
    have hAx : HasDerivAt (fun T => A (x a T - o)) (A (v a T)) T :=
      A.hasFDerivAt.comp_hasDerivAt T ((hx a).sub_const o)
    have h := hAx.inner ℝ (hp a)
    refine h.congr_deriv ?_
    obtain ⟨μ, hμ⟩ := hpv a
    rw [hμ, real_inner_smul_right, hself, mul_zero, add_zero]
  have hJsum : HasDerivAt (fun T => ∑ a, inner ℝ (A (x a T - o)) (p a T))
      (∑ a, inner ℝ (A (x a T - o)) (F a T)) T := by
    have := HasDerivAt.sum (u := Finset.univ) fun a _ => hJ a
    convert this using 1
    funext t
    simp [Finset.sum_apply]
  refine ⟨hE, ?_, hrate⟩
  rw [hrate]
  exact hJsum

end RigidTurning

/-- A step (mathematics), the reading of `rigid_turning_energy_rate_eq_turning_rate` with three
distance coordinates and `A = ω ×` (the specific case of one time coordinate and three distance
coordinates that the author allows): for every number of parts, every point `o`, every `ω` and all
vectors `x_a`, `ŵ_a`, `p_a`: `Σ_a ŵ_a · (ω × (x_a − o)) = ω · Σ_a (x_a − o) × ŵ_a`, and
`Σ_a (ω × (x_a − o)) · p_a = ω · Σ_a (x_a − o) × p_a`, the angular momentum about `o` read along
`ω`. By the triple product. It is (ii) and (iii) of `rigid_turning_energy_rate_eq_turning_rate`
with `A = ω ×`, by substitution through `crossE_inner_skew`. -/
theorem rigid_turning_line_three {n : ℕ} (ω o : Fin 3 → ℝ) (x w p : Fin n → Fin 3 → ℝ) :
    ∑ a, w a ⬝ᵥ crossProduct ω (x a - o) = ω ⬝ᵥ ∑ a, crossProduct (x a - o) (w a) ∧
    ∑ a, crossProduct ω (x a - o) ⬝ᵥ p a = ω ⬝ᵥ ∑ a, crossProduct (x a - o) (p a) := by
  constructor
  · rw [dotProduct_sum]
    exact Finset.sum_congr rfl fun a _ => triple_product_permutation (w a) ω (x a - o)
  · rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dotProduct_comm]
    exact triple_product_permutation (p a) ω (x a - o)

/-- `ω ×` as a continuous linear map of the Euclidean space of three distance coordinates (the
specific case the author allows). A definition. -/
noncomputable def crossE (ω : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 (crossProduct ω (WithLp.ofLp y))
      map_add' := by intro y z; simp [map_add]
      map_smul' := by intro c y; simp [map_smul] }

theorem crossE_apply (ω : Fin 3 → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp (crossE ω y) = crossProduct ω (WithLp.ofLp y) := rfl

/-- **`ω ×` is a skew map, and it reads the angular momentum along `ω`** (mathematics): for every
`ω` and all `y`, `z` of the Euclidean space of three distance coordinates,
`⟪ω × y, z⟫ = ω · (y × z)` and `⟪ω × y, z⟫ = −⟪y, ω × z⟫`. So `A = ω ×` meets `hA` of
`rigid_turning_energy_rate_eq_turning_rate`, and that theorem's (ii) and (iii) with `A = ω ×` are
`rigid_turning_line_three` by substitution: `dE/dT = ω · d𝒥_o/dT`. Mathematics.

Class (G3): every `ω`, `y`, `z` in three distance coordinates, the specific case of one time
coordinate and three distance coordinates the author allows (the general statement, every skew map
in every space of places, is `rigid_turning_energy_rate_eq_turning_rate`). Which of Einstein's
objects it tests: none; it is an identity. The premise of general relativity it bears on is that of
`rigid_turning_energy_rate_eq_turning_rate`. Gate: G1 Document 3, 3.3 (iii) (the rigid-turning line
in three distance coordinates); G2 not on file; G3 GENERAL (every `ω`; three distance coordinates,
the allowed case); G4 pass; G5 pass; G6 it weakens nothing on file; G7 needed for the substitution
`A = ω ×`; G8 one step. -/
theorem crossE_inner_skew (ω : Fin 3 → ℝ) (y z : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (crossE ω y) z = ω ⬝ᵥ crossProduct (WithLp.ofLp y) (WithLp.ofLp z) ∧
      inner ℝ (crossE ω y) z = -inner ℝ y (crossE ω z) := by
  have h1 : inner ℝ (crossE ω y) z = ω ⬝ᵥ crossProduct (WithLp.ofLp y) (WithLp.ofLp z) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, crossE_apply]
    simp only [star_trivial]
    exact triple_product_permutation _ _ _
  have h2 : inner ℝ y (crossE ω z) = ω ⬝ᵥ crossProduct (WithLp.ofLp z) (WithLp.ofLp y) := by
    rw [real_inner_comm]
    rw [EuclideanSpace.inner_eq_star_dotProduct, crossE_apply]
    simp only [star_trivial]
    exact triple_product_permutation _ _ _
  refine ⟨h1, ?_⟩
  rw [h1, h2, ← cross_anticomm, dotProduct_neg]

end Proofs.General.AtOnce

#print axioms Proofs.General.AtOnce.rigid_turning_energy_rate_eq_turning_rate
#print axioms Proofs.General.AtOnce.rigid_turning_line_three
#print axioms Proofs.General.AtOnce.crossE_apply
#print axioms Proofs.General.AtOnce.crossE_inner_skew
