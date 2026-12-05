import Mathlib
import Proofs.General.Motion
import Proofs.General.Clock
import Proofs.AnyClock

/-!
# Circumstance (i): one fixed number in every observer's law, and the integral of f · dr

One fixed number is the amount of energy in every observer's law exactly when the integral of
f · dr between them, the work that changes the motion included, is zero.

Module `Proofs.General.Circumstances` (LEAN-C1, Document 3, 3 December 2026). Imports Mathlib,
`Proofs.General.Motion` (`energyFactor`, `energyFactor_facts`, M-4 `moving_observer_reads`),
`Proofs.General.Clock` (CS-2 `fdr_integral_eq_log_ratio`; through it `ConservedOn` of
`Proofs.ConservationGeneral`) and `Proofs.AnyClock` (O3 `clock_eq_exp_neg_fdr_integral_path`). No
existing file is changed. The derivation is `doc3\derive\CIRC_I_GENERAL.md` (DERIVE-C1, corrected
by C1-FIX after its independent check CHECK-C1); its section 7 is the target this module states.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The author (3 December 2026, msg_1246): "Einstein's definition of conservation only holds true in this narrow set of circumstances. List the circumstances. ____,____, ____. Be VERY explicit here. Write is in prose, and also math. The math will be load bearing."

Asked whether observers in relative motion are a separate circumstance, he answered:

The author (3 December 2026, msg_1248): "This would violate the f dot dr requirement of all frames of all objects in the frame of reference that we're calculating."

## The object

One fixed number in every observer's law: the amount of energy that axiom A3, item 3, puts in the
law of each observer, held as one number for all of them. It is the amount Einstein's derivation
writes, fixed at infinite distance and the same for every observer (Document 2's exhibit,
`doc2/EXHIBIT.md`; the comparison side, IMPORT, named and not used). No statement here names his
equations, and none uses them.

## The claims

* **`conservedAmong_fixed_iff`, the algebra, stated once** (CIRC_I_GENERAL E1 to E4; CHECK-C1,
  correction 6 (b)). For every index type of members, every clock rate in A's units and every set
  `D` of members: one fixed number `𝓜` is the amount in every member's law exactly when every
  member's clock rate is 1; and, with the clock rates positive on `D`, the pair form with its exact
  error `𝓜(e^I − 1)`, the number fixed in a member's units, any one number (E3′), and the value of
  that number (`X = 𝓜/f_O` for every member). `conservedOn_fixed_iff` (DoesNotImply.lean) is its
  first conjunct with the members indexed by moments and places (checked below, with no new name).
* **`fixed_amount_conserved_iff_fdr_zero`, circumstance (i) for observers in any motion**
  (CIRC_I_GENERAL section 5, C1). Observers are indexed by moment, place and velocity relative to
  the observer on the platform there (CHECK-C1, correction 6 (a)). For every set of them with
  positive clock rates at their places and velocities below `C`: (i) the exponential of `I` is the
  ratio of their clock rates in A's units, `I` is antisymmetric and adds along every chain of
  members; (ii) the integral form, for members at one moment: `I` is the integral of f · dr between
  the places minus the net force's f · dr per unit energy, and `J` is their sum; (iii) the pair
  form, exact; (iv) the number fixed at infinite distance, with the integral of f · dr out to
  infinite distance (it has a limit `I∞`, and `I∞ + ln γ(u_O) = −ln f_O`: CIRC_I_GENERAL's
  `I(O, A)`, A not an observer of the statement); (v) the number fixed in the units of
  a member; (v′) any one number; (vi) with the frame's own observers on platforms at the members'
  places among the members (the session's reading of msg_1248), `I = 0` between every two members
  holds exactly when `J = 0` between every two members holds, and exactly when no member moves
  relative to the frame and the clock rates at all their places agree; with the number fixed at
  infinite distance, exactly when no member moves relative to the frame and the clock rate at every
  member's place is 1 (`fixed_at_infinity_with_platforms`); (vi′) for members at one
  moment, the clock rates at their places agree exactly when the integral of f · dr between the
  places is zero; (vii) without that hypothesis, for every set: `I = 0` and `J = 0` between every
  two members hold together exactly when the clock rates at all the members' places agree and all
  the members' speeds agree.

## The class

Every real inner-product space of places: the three distance coordinates of the documents are one
instance, the specific case the author allows. Every clock rate `f > 0` of the moment and the place
(every arrangement of energy, N bodies of arbitrary shape, still or changing in time: the bodies
enter only through `f`, and none is named), every set of observers at any moments, every velocity
below `C`, every path and every history of the forces that meet the hypotheses. The algebra
(`conservedAmong_fixed_iff`) holds for every index type and every clock rate in A's units, so for
every line element (CIRC_I_GENERAL E4, Part J). No hypothesis names a body, a centre, a number of
bodies, a chosen clock, a power or a region named by `L`; there is no difference between inside and
outside `L`. The integral form (conjuncts (ii), (iv) and (vi′)) is taken at one moment, for a frame
of the calculation whose line element has no term joining the time and a place (Part J says what
changes outside it; for that class the integral form is not yet understood, the algebra holds).

## Premises, with their labels

* `S : Setting` (G > 0, C > 0, 𝓜 > 0; 𝓜 the complete amount, A3.1): DEFINITION; 𝓜 > 0 is used.
* `ConservedAmong`, axiom A3, item 3, for the members of a set: A3.2 and A3.3 as printed name
  observers on platforms; for an observer in motion, `f_O · m_O = 𝓜` with `f_O = f/γ` is a
  DEFINITION of the amount in its law (in M-4 a hypothesis of the conjunct; CHECK-C1, correction 2).
  With special relativity at a place (IMPORT, reduced) it is the observer's reading of an amount at
  rest in the frame of the calculation (CIRC_I_GENERAL I4); an energy at rest with the observer
  enters A's units by `γ f` instead (BRIDGE_PROOF E1; `fdrRequired`).
* `obsClock`, the clock rate `f/γ` of an observer in motion in A's units: DEFINITION in the Lean;
  its reading as that clock rate is M-4 (`moving_observer_reads`, from SR-L8 `moving_clock`):
  special relativity at a place, IMPORT CS-P11, reduced by SR-L18 and SR-L19 to SR-1's anchors; at
  a place where `f` changes from place to place it also needs BRIDGE (HINT) and LOCAL (UNTRACED),
  carried by SR-L19's hypothesis `hB`. SR-1's anchors: A3-E, A3-P (AXIOM A3), A3-M (UNTRACED, gap
  D-2), "every uniformly moving frame is valid" (HINT msg_609; its split A-1 to A-3 UNTRACED), S-H
  and S-I (unconfirmed readings of registry 1.0, gap D-1), REG (mathematics), O-MERGE and O-MOTION
  (OBSERVED), C as the unit of speed (registry 3.2).
* `fdrBetween` (`I` by its ends) and `fdrRequired` (`J` by its ends, the ratio of the energy
  factors `γ f`, BRIDGE_PROOF E1 to E3): DEFINITION; their integral form is conjunct (ii).
* The clock step `∇ₓf = g/C²` at the places of a path at one moment: DERIVED from A3.1 and A3.2
  (`clockStep_from_conservation`, `Proofs\General\Clock.lean`, with `g = f·w`); its words at the
  moment: STUB-AT-ONCE (Document 5).
* The energy a body's observers on platforms read, `E = μ C² γ`: DERIVED in SR-1 (SR-L12
  `energy_function`), IMPORT CS-P11 reduced; SR-L12's flags on file (speeds on one line; a chosen
  meeting O-MERGE in its route).
* The net force's f · dr per step, `P = dE`, the change of the energy read on the platforms:
  DEFINITION of the net force's work (the push's alone where it acts at places of the same clock
  rate; CIRC_I_GENERAL Part H, H2 and H3).
* `f → 1` at infinite distance: DEFINITION (the units of the observer A at infinite distance).
* Positivity, continuity, the derivative of a path, `μ > 0`: mathematics.
* The frame's own observers on platforms at the members' places are members: a HYPOTHESIS of
  conjunct (vi) only, the session's reading of msg_1248 (HINT for his sentence; the reading is the
  session's; CIRC_I_GENERAL G2 and G3). Conjunct (vii) states what the mathematics gives without it.

General relativity: no statement of it is a premise, and none is used or compared.

## The reading of msg_1248: what the mathematics gives with it and without it

The session reads "the frame of reference that we're calculating" as the frame `K` in which the
calculation is done, with its own observers on platforms at the objects' places among "all frames
of all objects": so `K`'s observers at the members' places are members. That is the session's
reading of his sentence, and it is labelled so (HINT for his sentence); it enters only as the
hypothesis of conjunct (vi).

* With it (conjunct (vi)): `I = 0` between every two members holds exactly when `J = 0` between
  every two members holds, and exactly when no member moves relative to the frame and the clock
  rates at all the members' places agree. Why: against `K`'s observer on the platform at its place,
  a member has `I = −ln γ` and `J = +ln γ`, and each is zero exactly when `γ` is 1, that is,
  exactly when the member does not move relative to `K`.
* Without it (conjunct (vii), for every set): `I = 0` and `J = 0` between every two members hold
  together exactly when the clock rates at all the members' places agree and all the members'
  speeds agree. Why: `I` follows `f/γ`, `J` follows `γ f`, and both agree exactly when `f` and `γ`
  agree; `γ` depends only on the speed. So members at places of equal clock rate moving at equal
  speeds in different directions meet both (a net force that only turns a motion and keeps its
  speed does no work; CHECK-C1, D4 to D6).

## What this module does not show

* Whether the third term of CIRC_I_GENERAL Part J2, `ln(1 − β/(C²f²))`, for a frame of the
  calculation whose line element joins the time and a place, is an integral of f · dr: not yet
  understood (on our side such a line element is not derived: M-3, M-5, P-09).
* Part H of the derivation (the push's f · dr along a carried path) for an arrangement that changes
  in time (BRIDGE_PROOF D7; STUB-AT-ONCE). It is not in this module; no conjunct uses it.
* Any statement about a solution of Einstein's equations: the object here is the one fixed number,
  not a solution.
-/

open Filter Topology

namespace Proofs.General.Circumstances

open Proofs.KnownFalse.HiddenStaticConstant
open Proofs.ConservationGeneral
open Proofs.FieldEquations
open Proofs.General.Motion
open Proofs.General.Clock
open Proofs.AnyClock

/-! ## 1. The amount in every member's law, for members of any index -/

/-- **Axiom A3, item 3, for the members `D` of any set of observers, indexed by any type.** For
every member `i` of `D`, the amount of energy `m i` that its law holds, converted into A's units by
its clock rate `fO i`, is the complete amount `𝓜`. A definition only. Label: A3.2 and A3.3 as
printed name observers on platforms; for an observer in motion, `fO i · m i = 𝓜` with `fO i = f/γ`
is a DEFINITION of the amount in its law (CHECK-C1, correction 2). `ConservedOn`
(ConservationGeneral.lean) is this definition with the index `ℝ × E3`. -/
def ConservedAmong {ι : Type*} (S : Setting) (fO m : ι → ℝ) (D : Set ι) : Prop :=
  ∀ i ∈ D, fO i * m i = S.M

/-- **The algebra of one fixed number, stated once** (CIRC_I_GENERAL E1 to E4 and E3′; CHECK-C1,
corrections 5 and 6 (b)).

For every index type `ι` of members, every setting `S`, every clock rate `fO` of the members in A's
units and every set `D` of members:

* the number fixed at infinite distance, `𝓜`, is the amount in every member's law exactly when every
  member's clock rate is 1 (no positivity needed);

and, with every member's clock rate positive (mathematics: a logarithm is taken), with
`Real.log (fO j) - Real.log (fO i)` the integral `I` between the members `i` and `j`:

* the pair form, exact: `f_i · (𝓜/f_{i₀}) − 𝓜 = 𝓜(e^{I(i₀, i)} − 1)`, and the number fixed in the
  units of `i₀` is the amount in `i`'s law exactly when `I(i₀, i) = 0`;
* the number fixed in the units of a member `i₀` is the amount in every member's law exactly when
  `I = 0` between every two members;
* any one number (E3′): some number `X` is the amount in every member's law exactly when `I = 0`
  between every two members (for the empty set both sides hold);
* and then `X = 𝓜/f_i` for every member.

Class: every index type (members at any moments, places and velocities, or any other index), every
clock rate in A's units, every set; so every line element (CIRC_I_GENERAL E4, Part J). The
statement fixes no number of members. Labels: `S` DEFINITION (𝓜 > 0 is used); `ConservedAmong`
as its docstring says; the positivity of the clock rates, mathematics. `conservedOn_fixed_iff`
(DoesNotImply.lean) is the first conjunct with `ι = ℝ × E3` (checked below). -/
theorem conservedAmong_fixed_iff {ι : Type*} (S : Setting) (fO : ι → ℝ) (D : Set ι) :
    -- the number fixed at infinite distance
    (ConservedAmong S fO (fun _ => S.M) D ↔ ∀ i ∈ D, fO i = 1) ∧
    ((∀ i ∈ D, 0 < fO i) →
      -- the pair form, exact
      (∀ i₀ ∈ D, ∀ i ∈ D,
        fO i * (S.M / fO i₀) - S.M = S.M * (Real.exp (Real.log (fO i) - Real.log (fO i₀)) - 1) ∧
          (fO i * (S.M / fO i₀) = S.M ↔ Real.log (fO i) - Real.log (fO i₀) = 0)) ∧
      -- the number fixed in the units of a member
      (∀ i₀ ∈ D, ConservedAmong S fO (fun _ => S.M / fO i₀) D ↔
          ∀ i ∈ D, ∀ j ∈ D, Real.log (fO j) - Real.log (fO i) = 0) ∧
      -- any one number
      ((∃ X : ℝ, ConservedAmong S fO (fun _ => X) D) ↔
          ∀ i ∈ D, ∀ j ∈ D, Real.log (fO j) - Real.log (fO i) = 0) ∧
      -- and then that number is `𝓜/f_i` for every member
      (∀ X : ℝ, ConservedAmong S fO (fun _ => X) D → ∀ i ∈ D, X = S.M / fO i)) := by
  have hM : S.M ≠ 0 := S.hM.ne'
  refine ⟨⟨fun h i hi => ?_, fun h i hi => ?_⟩, fun hpos => ?_⟩
  · have h1 : fO i * S.M = S.M := h i hi
    have h2 : (fO i - 1) * S.M = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact absurd h3 hM
  · change fO i * S.M = S.M
    rw [h i hi, one_mul]
  · -- the logarithm separates positive clock rates
    have hlog : ∀ i ∈ D, ∀ j ∈ D, Real.log (fO j) - Real.log (fO i) = 0 ↔ fO i = fO j := by
      intro i hi j hj
      rw [sub_eq_zero]
      exact ⟨fun e => (Real.log_injOn_pos (Set.mem_Ioi.2 (hpos j hj))
        (Set.mem_Ioi.2 (hpos i hi)) e).symm, fun e => by rw [e]⟩
    -- the number fixed in the units of `i₀` is the amount in `i`'s law exactly when their clock
    -- rates agree
    have hunit : ∀ i₀ ∈ D, ∀ i ∈ D, fO i * (S.M / fO i₀) = S.M ↔ fO i = fO i₀ := by
      intro i₀ hi₀ i hi
      have h0 : fO i₀ ≠ 0 := (hpos i₀ hi₀).ne'
      constructor
      · intro e
        have e2 : fO i * S.M = fO i₀ * S.M := by
          rw [mul_div_assoc', div_eq_iff h0] at e
          rw [e, mul_comm]
        exact mul_right_cancel₀ hM e2
      · intro e
        rw [e]
        field_simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i₀ hi₀ i hi
      refine ⟨?_, ?_⟩
      · rw [Real.exp_sub, Real.exp_log (hpos i hi), Real.exp_log (hpos i₀ hi₀)]
        have h0 : fO i₀ ≠ 0 := (hpos i₀ hi₀).ne'
        field_simp
      · rw [hunit i₀ hi₀ i hi, hlog i₀ hi₀ i hi]
        exact eq_comm
    · intro i₀ hi₀
      constructor
      · intro h i hi j hj
        rw [hlog i hi j hj]
        have e1 := (hunit i₀ hi₀ i hi).1 (h i hi)
        have e2 := (hunit i₀ hi₀ j hj).1 (h j hj)
        rw [e1, e2]
      · intro h i hi
        exact (hunit i₀ hi₀ i hi).2 ((hlog i₀ hi₀ i hi).1 (h i₀ hi₀ i hi)).symm
    · constructor
      · rintro ⟨X, hX⟩ i hi j hj
        rw [hlog i hi j hj]
        have e1 : fO i * X = S.M := hX i hi
        have e2 : fO j * X = S.M := hX j hj
        have hX0 : X ≠ 0 := by
          rintro rfl
          rw [mul_zero] at e1
          exact hM e1.symm
        exact mul_right_cancel₀ hX0 (e1.trans e2.symm)
      · intro h
        by_cases hD : D.Nonempty
        · obtain ⟨i₀, hi₀⟩ := hD
          exact ⟨S.M / fO i₀, fun i hi =>
            (hunit i₀ hi₀ i hi).2 ((hlog i₀ hi₀ i hi).1 (h i₀ hi₀ i hi)).symm⟩
        · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ hD⟩
    · intro X hX i hi
      have e : fO i * X = S.M := hX i hi
      rw [eq_div_iff (hpos i hi).ne', mul_comm]
      exact e

/-! `conservedOn_fixed_iff` (`Proofs\General\DoesNotImply.lean`) is the first conjunct of the lemma
with the members indexed by moments and places: `ConservedOn` is `ConservedAmong` with the index
`ℝ × E3`. The two checks below are elaborated and checked at every build; they add no name to the
library. -/

example (S : Setting) (f m : ℝ × E3 → ℝ) (D : Set (ℝ × E3)) :
    ConservedOn S f m D ↔ ConservedAmong S f m D :=
  Iff.rfl

example (S : Setting) (f : ℝ × E3 → ℝ) (D : Set (ℝ × E3)) :
    ConservedOn S f (fun _ => S.M) D ↔ ∀ p ∈ D, f p = 1 :=
  (conservedAmong_fixed_iff S f D).1

/-! ## 2. Observers in any motion: the clock rate, `I` and `J` -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The clock rate of an observer in any motion, in A's units** (M-4). An observer `O` is a
moment `O.1`, a place `O.2.1` and a velocity `O.2.2` relative to the observer on the platform at
that place at that moment, read on that observer's rods and clock (CHECK-C1, correction 6 (a)). Its
clock rate in A's units is `f_O = f(O.1, O.2.1)/γ(O.2.2)`. DEFINITION in the Lean; its reading as
that clock rate is M-4 (`moving_observer_reads`, from SR-L8 `moving_clock`: special relativity at a
place, IMPORT CS-P11, reduced by SR-L18 and SR-L19 to SR-1's anchors, with BRIDGE (HINT) and LOCAL
(UNTRACED) through SR-L19's `hB`), for a frame of the calculation whose line element has no term
joining the time and a place (CIRC_I_GENERAL Part A; Part J for the other class). -/
noncomputable def obsClock (S : Setting) (f : ℝ × E → ℝ) (O : ℝ × E × E) : ℝ :=
  f (O.1, O.2.1) / energyFactor S.c O.2.2

/-- **`I`: the integral of f · dr between observers, the work that changes the motion included**
(CIRC_I_GENERAL D3), written by its ends: `I(O, O′) = ln f_{O′} − ln f_O`. DEFINITION; its
integral form, the integral of f · dr between the places minus the net force's f · dr per unit
energy, is conjunct (ii) of `fixed_amount_conserved_iff_fdr_zero`. -/
noncomputable def fdrBetween (S : Setting) (f : ℝ × E → ℝ) (O O' : ℝ × E × E) : ℝ :=
  Real.log (obsClock S f O') - Real.log (obsClock S f O)

/-- **`J`: the integral of f · dr of the energy required between observers** (CIRC_I_GENERAL Part
I; the author's words, "the energy required to go from one frame of reference to another"),
written by its ends: the logarithm of the ratio of the energy factors `γ f`,
`J(O, O′) = ln(γ′ f′) − ln(γ f)` (BRIDGE_PROOF E1 to E3). DEFINITION; its integral form, the
integral of f · dr between the places plus the net force's f · dr per unit energy, is conjunct (ii)
of `fixed_amount_conserved_iff_fdr_zero`. With `Γ(O, O′) = e/e′`, the ratio of the energy factors
`e = γ f`, `ln Γ(O, O′) = −J(O, O′)`; along every chain of observers the `J` of the links add (each
is a difference of logarithms: the transitive argument, as conjunct (i) states it for `I`), from this
definition alone (Document 6, 3.3 (vi)). -/
noncomputable def fdrRequired (S : Setting) (f : ℝ × E → ℝ) (O O' : ℝ × E × E) : ℝ :=
  Real.log (energyFactor S.c O'.2.2 * f (O'.1, O'.2.1)) -
    Real.log (energyFactor S.c O.2.2 * f (O.1, O.2.1))

/-! ## 3. The headline -/

/-- **Circumstance (i) for observers in any motion: one fixed number is the amount in every
observer's law exactly when the integral of f · dr between them, the work that changes the motion
included, is zero** (CIRC_I_GENERAL section 5, C1; its section 7).

The author (3 December 2026): "Einstein's definition of conservation only holds true in this narrow set of circumstances. List the circumstances. ____,____, ____. Be VERY explicit here. Write is in prose, and also math. The math will be load bearing."

The author (3 December 2026): "This would violate the f dot dr requirement of all frames of all objects in the frame of reference that we're calculating."

For every real inner-product space `E` of places, every setting `S`, every clock rate `f` of the
moment and the place (in A's units), and every set `D` of observers (each a moment, a place and a
velocity relative to the observer on the platform there) with a positive clock rate at every
member's place at its moment (`hpos`) and every member's speed below `C` (`hu`); with
`f_O = obsClock S f O`, `I = fdrBetween`, `J = fdrRequired`:

* **(i)** `e^{I(O, O′)} = f_{O′}/f_O` for every two members; `I(O′, O) = −I(O, O′)` and
  `I(O, O″) = I(O, O′) + I(O′, O″)` for all observers (the transitive argument, made explicit:
  each `I` is a difference of the logarithms of the clock rates, so along a chain of observers the
  links add and every observer in between drops out; the indices only label the chain).
* **(ii) The integral form**, for members at one moment (`O′.1 = O.1`): for every path `x` at that
  moment from `O`'s place to `O′`'s with the clock step at its places, a positive clock rate there
  and a continuous integrand, and for every history of the forces that takes a body of rest amount
  `μ > 0` from `O`'s velocity to `O′`'s, with speeds below `C`, the energy `En = μ C² γ(v)` that the
  observers on platforms read, its change `P` per step (the net force's f · dr) and `P/En`
  continuous: `I` is the integral of f · dr between the places minus `∫ P/En`, and `J` is their
  sum. The path and the history are taken independently (they share no parameter, and the history
  need not be that of a body following the path): the statement holds for every pair. Each integral
  depends only on its ends: the first is `ln(f(O′'s place)/f(O's place))` for every such path, the
  second `ln(γ(u_{O′})/γ(u_O))` for every such history.
* **(iii) The pair form, exact**: `f_O · (𝓜/f_{O₀}) − 𝓜 = 𝓜(e^{I(O₀, O)} − 1)`; the number fixed in
  `O₀`'s units is the amount in `O`'s law exactly when `I(O₀, O) = 0`.
* **(iv) The number fixed at infinite distance**: `𝓜` is the amount in every member's law exactly
  when every member's clock rate in A's units is 1; and, at the member's own moment, along every
  path from its place out to infinite distance with the clock step, a positive clock rate and a
  continuous integrand, and `f → 1` at infinite distance: the integral of f · dr along it has a
  limit, and for that limit `I∞`, `I∞ + ln γ(u_O) = −ln f_O`, so `f_O = 1` exactly when
  `I∞ + ln γ(u_O) = 0`. CIRC_I_GENERAL D4 calls `I∞ + ln γ(u_O)` the integral `I(O, A)` to A, the
  observer at infinite distance; A is not an observer of this statement (no place of `E` is at
  infinite distance), so `I(O, A)` is named here only. The number fixed at infinite distance is the
  number fixed in A's units; in the statement it is (v) with `O₀` any member whose clock rate in A's
  units is 1, where one exists (CIRC_I_GENERAL F2). `cocompact E` is "at infinite distance",
  `‖y‖ → ∞`, in every space with finitely many distance coordinates, any number of them
  (`Metric.cobounded_eq_cocompact`). In a space with infinitely many, every compact set has empty
  interior, so `f → 1` along `cocompact E` with the clock step along the path makes `f = 1` at every
  point of the path; the conjunct then holds with `I∞ = 0`.
* **(v) The number fixed in the units of a member**: `𝓜/f_{O₀}` is the amount in every member's
  law exactly when `I = 0` between every two members.
* **(v′) Any one number**: some number is the amount in every member's law exactly when `I = 0`
  between every two members (the lemma gives its value, `𝓜/f_O` for every member).
* **(vi) With the frame's own observers on platforms at the members' places among the members**
  (his sentence of 3 December 2026, under the session's reading of it): the number fixed in a member's units is
  the amount in every member's law exactly when no member moves relative to the frame and the clock
  rates at all the members' places agree; `J = 0` between every two members exactly when `I = 0`
  between every two members; and `I = 0` between every two members exactly when no member moves
  relative to the frame and the clock rates at all the members' places agree; and `𝓜`, the number
  fixed at infinite distance, is the amount in every member's law exactly when no member moves
  relative to the frame and the clock rate at every member's place is 1
  (`fixed_at_infinity_with_platforms`, which extends (vi) by this; by (iv), along every path out to
  infinite distance that meets (iv)'s hypotheses, exactly when the integral of f · dr from every
  member's place out to infinite distance is zero; CIRC_I_GENERAL G2). So `I = 0` and
  `J = 0` hold together, and the result does not depend on which of the two his requirement names.
* **(vi′)** For members at one moment and every path between their places with the clock step, a
  positive clock rate and a continuous integrand: the clock rates at their places agree exactly when
  the integral of f · dr between the places is zero (by CS-2, `fdr_integral_eq_log_ratio`: the
  statement of `same_clock_iff_fdr_integral_zero` along a path at that moment). With (vi), for
  members at one moment, and with a path between the places of every two members that meets these
  hypotheses: `I = 0` between every two members exactly when no member moves relative to the frame
  and the integral of f · dr along each of those paths is zero. Where no such path joins the places
  of some members, (vi′) says nothing of them and (vi) speaks of their clock rates only.
* **(vii) Without the hypothesis of (vi)**, for every set: `I = 0` and `J = 0` between every two
  members hold together exactly when the clock rates at all the members' places agree and all the
  members' speeds agree (`I` follows `f/γ`, `J` follows `γ f`, and `γ` depends only on the speed).
  Members at places of equal clock rate moving at equal speeds in different directions meet both
  (CHECK-C1, D4 to D6). This is what the mathematics gives without the session's reading of
  his sentence of 3 December 2026.

Class: every space of places, every clock rate of the moment and the place (any arrangement, N
bodies of arbitrary shape; none is named), every set of observers at any moments, every velocity
below `C`, every path and every history of the forces that meet the hypotheses. No hypothesis names
a body, a centre, a number of bodies, a chosen clock, a power or a region named by `L`;
there is no difference between inside and outside `L`. GENERAL under G3.

Labels: `S` DEFINITION; `hpos` mathematics (the places where an observer can be on a platform);
`hu` the class; `obsClock` and `ConservedAmong` as their docstrings say (special relativity at a
place, IMPORT reduced; A3 item 3 for an observer in motion, DEFINITION); in (ii) `O′.1 = O.1` the
class of the integral form, the clock step DERIVED (`clockStep_from_conservation`; its words at the
moment: STUB-AT-ONCE), `En = μ C² γ(v)` DERIVED in SR-1 (`energy_function`, IMPORT CS-P11
reduced; SR-L12's flags), `HasDerivAt En (P s) s` DEFINITION of the net force's work, positivity,
continuity and the path's derivative mathematics; in (iv) `f → 1` at infinite distance DEFINITION
of A's units, the path going out to infinite distance mathematics; in (vi) the frame's own
observers at the members' places are members, a hypothesis of (vi) only: the session's reading of
his sentence of 3 December 2026 (HINT; the reading is the session's; CIRC_I_GENERAL G2 and G3); (vii)
carries no such hypothesis. -/
theorem fixed_amount_conserved_iff_fdr_zero (S : Setting) (f : ℝ × E → ℝ)
    (D : Set (ℝ × E × E)) (hpos : ∀ O ∈ D, 0 < f (O.1, O.2.1))
    (hu : ∀ O ∈ D, ‖O.2.2‖ ^ 2 < S.c ^ 2) :
    -- (i) its exponential is the ratio of the clock rates in A's units; antisymmetric; the chain
    ((∀ O ∈ D, ∀ O' ∈ D,
        Real.exp (fdrBetween S f O O') = obsClock S f O' / obsClock S f O) ∧
      (∀ O O' : ℝ × E × E, fdrBetween S f O' O = -fdrBetween S f O O') ∧
      ∀ O O' O'' : ℝ × E × E,
        fdrBetween S f O O'' = fdrBetween S f O O' + fdrBetween S f O' O'') ∧
    -- (ii) the integral form, for members at one moment: f · dr between the places, minus (I)
    -- or plus (J) the net force's f · dr per unit energy
    (∀ O ∈ D, ∀ O' ∈ D, O'.1 = O.1 →
      ∀ (g : ℝ × E → E →L[ℝ] ℝ) (x x' : ℝ → E) (a b : ℝ),
      x a = O.2.1 → x b = O'.2.1 → (∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s) →
      (∀ s ∈ Set.uIcc a b,
        HasFDerivAt (fun y => f (O.1, y)) ((1 / S.c ^ 2) • g (O.1, x s)) (x s)) →
      (∀ s ∈ Set.uIcc a b, 0 < f (O.1, x s)) →
      ContinuousOn (fun s => g (O.1, x s) (x' s) / (S.c ^ 2 * f (O.1, x s))) (Set.uIcc a b) →
      ∀ (v : ℝ → E) (En P : ℝ → ℝ) (μ a' b' : ℝ), 0 < μ → v a' = O.2.2 → v b' = O'.2.2 →
      (∀ s ∈ Set.uIcc a' b', ‖v s‖ ^ 2 < S.c ^ 2) →
      (∀ s ∈ Set.uIcc a' b', En s = μ * S.c ^ 2 * energyFactor S.c (v s)) →
      (∀ s ∈ Set.uIcc a' b', HasDerivAt En (P s) s) →
      ContinuousOn (fun s => P s / En s) (Set.uIcc a' b') →
      fdrBetween S f O O' =
          (∫ s in a..b, g (O.1, x s) (x' s) / (S.c ^ 2 * f (O.1, x s))) -
            (∫ s in a'..b', P s / En s) ∧
        fdrRequired S f O O' =
          (∫ s in a..b, g (O.1, x s) (x' s) / (S.c ^ 2 * f (O.1, x s))) +
            (∫ s in a'..b', P s / En s)) ∧
    -- (iii) the pair form, exact
    (∀ O₀ ∈ D, ∀ O ∈ D,
      obsClock S f O * (S.M / obsClock S f O₀) - S.M =
          S.M * (Real.exp (fdrBetween S f O₀ O) - 1) ∧
        (obsClock S f O * (S.M / obsClock S f O₀) = S.M ↔ fdrBetween S f O₀ O = 0)) ∧
    -- (iv) the number fixed at infinite distance; its integral form at the member's moment
    (ConservedAmong S (obsClock S f) (fun _ => S.M) D ↔ ∀ O ∈ D, obsClock S f O = 1) ∧
    (∀ O ∈ D, ∀ (g : E → E →L[ℝ] ℝ) (x x' : ℝ → E) (a : ℝ), x a = O.2.1 →
      (∀ s, a ≤ s → HasDerivAt x (x' s) s) →
      (∀ s, a ≤ s → HasFDerivAt (fun y => f (O.1, y)) ((1 / S.c ^ 2) • g (x s)) (x s)) →
      (∀ s, a ≤ s → 0 < f (O.1, x s)) →
      ContinuousOn (fun s => g (x s) (x' s) / (S.c ^ 2 * f (O.1, x s))) (Set.Ici a) →
      Tendsto (fun y => f (O.1, y)) (cocompact E) (𝓝 1) → Tendsto x atTop (cocompact E) →
      (∃ I₀ : ℝ,
        Tendsto (fun b => ∫ s in a..b, g (x s) (x' s) / (S.c ^ 2 * f (O.1, x s))) atTop (𝓝 I₀)) ∧
      ∀ Iinf : ℝ,
        Tendsto (fun b => ∫ s in a..b, g (x s) (x' s) / (S.c ^ 2 * f (O.1, x s))) atTop (𝓝 Iinf) →
        (Iinf + Real.log (energyFactor S.c O.2.2) = -Real.log (obsClock S f O) ∧
          (obsClock S f O = 1 ↔ Iinf + Real.log (energyFactor S.c O.2.2) = 0))) ∧
    -- (v) the number fixed in the units of a member
    (∀ O₀ ∈ D,
      ConservedAmong S (obsClock S f) (fun _ => S.M / obsClock S f O₀) D ↔
        ∀ O ∈ D, ∀ O' ∈ D, fdrBetween S f O O' = 0) ∧
    -- (v′) any one number
    ((∃ X : ℝ, ConservedAmong S (obsClock S f) (fun _ => X) D) ↔
        ∀ O ∈ D, ∀ O' ∈ D, fdrBetween S f O O' = 0) ∧
    -- (vi) with the frame's own observers on platforms at the members' places among the members
    -- (the author's sentence, under our reading of it): the amount; I and J are zero
    -- together; and exactly when no member moves relative to the frame
    -- and the clock rates at all the members' places agree
    ((∀ O ∈ D, (O.1, O.2.1, (0 : E)) ∈ D) →
      (∀ O₀ ∈ D,
        ConservedAmong S (obsClock S f) (fun _ => S.M / obsClock S f O₀) D ↔
          (∀ O ∈ D, O.2.2 = 0) ∧ ∀ O ∈ D, ∀ O' ∈ D, f (O.1, O.2.1) = f (O'.1, O'.2.1)) ∧
      ((∀ O ∈ D, ∀ O' ∈ D, fdrRequired S f O O' = 0) ↔
        ∀ O ∈ D, ∀ O' ∈ D, fdrBetween S f O O' = 0) ∧
      ((∀ O ∈ D, ∀ O' ∈ D, fdrBetween S f O O' = 0) ↔
        (∀ O ∈ D, O.2.2 = 0) ∧ ∀ O ∈ D, ∀ O' ∈ D, f (O.1, O.2.1) = f (O'.1, O'.2.1))) ∧
    -- (vi′) for members at one moment: the clock rates at their places agree exactly when the
    -- integral of f · dr between the places is zero
    (∀ O ∈ D, ∀ O' ∈ D, O'.1 = O.1 →
      ∀ (g : ℝ × E → E →L[ℝ] ℝ) (x x' : ℝ → E) (a b : ℝ),
      x a = O.2.1 → x b = O'.2.1 → (∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s) →
      (∀ s ∈ Set.uIcc a b,
        HasFDerivAt (fun y => f (O.1, y)) ((1 / S.c ^ 2) • g (O.1, x s)) (x s)) →
      (∀ s ∈ Set.uIcc a b, 0 < f (O.1, x s)) →
      ContinuousOn (fun s => g (O.1, x s) (x' s) / (S.c ^ 2 * f (O.1, x s))) (Set.uIcc a b) →
      (f (O.1, O.2.1) = f (O'.1, O'.2.1) ↔
        (∫ s in a..b, g (O.1, x s) (x' s) / (S.c ^ 2 * f (O.1, x s))) = 0)) ∧
    -- (vii) without the hypothesis of (vi): I and J are zero together exactly when the clock rates
    -- at all the members' places agree and all the members' speeds agree
    ((∀ O ∈ D, ∀ O' ∈ D, fdrBetween S f O O' = 0) ∧
        (∀ O ∈ D, ∀ O' ∈ D, fdrRequired S f O O' = 0) ↔
      ∀ O ∈ D, ∀ O' ∈ D, f (O.1, O.2.1) = f (O'.1, O'.2.1) ∧ ‖O.2.2‖ = ‖O'.2.2‖) := by
  have hC : S.c ≠ 0 := S.hc.ne'
  -- the energy factor of every velocity below `C` is positive (`energyFactor_facts`)
  have hγ : ∀ u : E, ‖u‖ ^ 2 < S.c ^ 2 → 0 < energyFactor S.c u :=
    fun u h => (energyFactor_facts hC u h).2.1
  -- M-4's conjunct `u = 0 ↔ fx / γ = fx`, at every place with a positive clock rate
  have hM4 : ∀ (fx : ℝ) (u : E), 0 < fx → ‖u‖ ^ 2 < S.c ^ 2 →
      (u = 0 ↔ fx / energyFactor S.c u = fx) := by
    intro fx u hfx hu'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h0, -⟩ :=
      moving_observer_reads S fx (S.M / fx) hfx (by field_simp) u hu'
    exact h0
  -- the energy factor is 1 exactly at rest
  have hγ1 : ∀ u : E, ‖u‖ ^ 2 < S.c ^ 2 → (energyFactor S.c u = 1 ↔ u = 0) := by
    intro u h
    rw [hM4 1 u one_pos h, div_eq_one_iff_eq (hγ u h).ne']
    exact eq_comm
  have hOpos : ∀ O ∈ D, 0 < obsClock S f O := fun O hO => div_pos (hpos O hO) (hγ _ (hu O hO))
  -- the lemma, with the members' clock rates in A's units
  obtain ⟨hA, hrest⟩ := conservedAmong_fixed_iff S (obsClock S f) D
  obtain ⟨hpair, hunit, hany, -⟩ := hrest hOpos
  -- the logarithms of `f/γ` and of `γ f`
  have hlogO : ∀ O ∈ D, Real.log (obsClock S f O) =
      Real.log (f (O.1, O.2.1)) - Real.log (energyFactor S.c O.2.2) :=
    fun O hO => Real.log_div (hpos O hO).ne' (hγ _ (hu O hO)).ne'
  have hlogJ : ∀ O ∈ D, Real.log (energyFactor S.c O.2.2 * f (O.1, O.2.1)) =
      Real.log (energyFactor S.c O.2.2) + Real.log (f (O.1, O.2.1)) :=
    fun O hO => Real.log_mul (hγ _ (hu O hO)).ne' (hpos O hO).ne'
  -- `I = 0` exactly when the clock rates in A's units agree; `J = 0` exactly when `γ f` agree
  have hIeq : ∀ O ∈ D, ∀ O' ∈ D, fdrBetween S f O O' = 0 ↔ obsClock S f O = obsClock S f O' := by
    intro O hO O' hO'
    unfold fdrBetween
    rw [sub_eq_zero]
    exact ⟨fun e => (Real.log_injOn_pos (Set.mem_Ioi.2 (hOpos O' hO'))
      (Set.mem_Ioi.2 (hOpos O hO)) e).symm, fun e => by rw [e]⟩
  have hJeq : ∀ O ∈ D, ∀ O' ∈ D, fdrRequired S f O O' = 0 ↔
      energyFactor S.c O.2.2 * f (O.1, O.2.1) = energyFactor S.c O'.2.2 * f (O'.1, O'.2.1) := by
    intro O hO O' hO'
    unfold fdrRequired
    rw [sub_eq_zero]
    have h1 := mul_pos (hγ _ (hu O hO)) (hpos O hO)
    have h2 := mul_pos (hγ _ (hu O' hO')) (hpos O' hO')
    exact ⟨fun e => (Real.log_injOn_pos (Set.mem_Ioi.2 h2) (Set.mem_Ioi.2 h1) e).symm,
      fun e => by rw [e]⟩
  -- a member at rest relative to the frame has the clock rate of the platform at its place
  have hrest0 : ∀ O ∈ D, (O.2.2 = 0 ↔ obsClock S f O = f (O.1, O.2.1)) :=
    fun O hO => hM4 (f (O.1, O.2.1)) O.2.2 (hpos O hO) (hu O hO)
  refine ⟨⟨fun O hO O' hO' => ?_, fun O O' => ?_, fun O O' O'' => ?_⟩, ?_, hpair, hA, ?_,
    hunit, hany, ?_, ?_, ?_⟩
  -- (i)
  · rw [fdrBetween, Real.exp_sub, Real.exp_log (hOpos O' hO'), Real.exp_log (hOpos O hO)]
  · unfold fdrBetween
    ring
  · unfold fdrBetween
    ring
  -- (ii)
  · intro O hO O' hO' hT g x x' a b hxa hxb hx hstep hposx hk v En P μ a' b' hμ hva hvb hv hEn
      hP hkP
    -- the integral of f · dr between the places (CS-2, `fdr_integral_eq_log_ratio`)
    have h1 := fdr_integral_eq_log_ratio S.c f g O.1 x x' a b hx hstep hposx hk
    have hfa := hposx a Set.left_mem_uIcc
    have hfb := hposx b Set.right_mem_uIcc
    rw [Real.log_div hfb.ne' hfa.ne', hxa, hxb] at h1
    -- the net force's f · dr per unit energy: the fundamental theorem of calculus on `ln En`
    have hEnpos : ∀ s ∈ Set.uIcc a' b', 0 < En s := by
      intro s hs
      rw [hEn s hs]
      exact mul_pos (mul_pos hμ (pow_pos S.hc 2)) (hγ (v s) (hv s hs))
    have hderiv : ∀ s ∈ Set.uIcc a' b',
        HasDerivAt (fun s => Real.log (En s)) (P s / En s) s :=
      fun s hs => (hP s hs).log (hEnpos s hs).ne'
    have h2 : (∫ s in a'..b', P s / En s) = Real.log (En b') - Real.log (En a') :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hkP.intervalIntegrable
    have hμC : 0 < μ * S.c ^ 2 := mul_pos hμ (pow_pos S.hc 2)
    rw [hEn a' Set.left_mem_uIcc, hEn b' Set.right_mem_uIcc, hva, hvb,
      Real.log_mul hμC.ne' (hγ _ (hu O' hO')).ne', Real.log_mul hμC.ne' (hγ _ (hu O hO)).ne']
      at h2
    have e1 : fdrBetween S f O O' =
        (Real.log (f (O'.1, O'.2.1)) - Real.log (energyFactor S.c O'.2.2)) -
          (Real.log (f (O.1, O.2.1)) - Real.log (energyFactor S.c O.2.2)) := by
      unfold fdrBetween
      rw [hlogO O' hO', hlogO O hO]
    have e2 : fdrRequired S f O O' =
        (Real.log (energyFactor S.c O'.2.2) + Real.log (f (O'.1, O'.2.1))) -
          (Real.log (energyFactor S.c O.2.2) + Real.log (f (O.1, O.2.1))) := by
      unfold fdrRequired
      rw [hlogJ O' hO', hlogJ O hO]
    rw [hT] at e1 e2
    rw [e1, e2, h1, h2]
    constructor <;> ring
  -- (iv), the integral form to infinite distance (O3 along any path, `AnyClock.lean`)
  · intro O hO g x x' a hxa hx hstep hposx hk hfar hxfar
    have hO3 := clock_eq_exp_neg_fdr_integral_path S.c (fun y => f (O.1, y)) g x x' a hx hstep
      hposx hk hfar hxfar
    refine ⟨hO3.1, fun Iinf hI => ?_⟩
    have hclock : f (O.1, x a) = Real.exp (-Iinf) := (hO3.2 Iinf).mp hI
    rw [hxa] at hclock
    have hlog : Real.log (obsClock S f O) = -Iinf - Real.log (energyFactor S.c O.2.2) := by
      rw [hlogO O hO, hclock, Real.log_exp]
    refine ⟨by rw [hlog]; ring, ⟨fun h1 => ?_, fun h0 => ?_⟩⟩
    · have : Real.log (obsClock S f O) = 0 := by rw [h1, Real.log_one]
      linarith
    · have hl : Real.log (obsClock S f O) = 0 := by linarith
      exact Real.eq_one_of_pos_of_log_eq_zero (hOpos O hO) hl
  -- (vi)
  · intro hK
    have hγ0 : energyFactor S.c (0 : E) = 1 :=
      (hγ1 0 (by rw [norm_zero, zero_pow two_ne_zero]; exact pow_pos S.hc 2)).2 rfl
    -- the observer on the platform at a member's place has the clock rate of that place
    have hplat : ∀ O ∈ D, obsClock S f (O.1, O.2.1, (0 : E)) = f (O.1, O.2.1) := by
      intro O hO
      change f (O.1, O.2.1) / energyFactor S.c (0 : E) = f (O.1, O.2.1)
      rw [hγ0, div_one]
    -- the clock rates in A's units agree between every two members exactly when no member moves
    -- relative to the frame and the clock rates at all the members' places agree
    have hI0 : (∀ O ∈ D, ∀ O' ∈ D, fdrBetween S f O O' = 0) ↔
        (∀ O ∈ D, O.2.2 = 0) ∧ ∀ O ∈ D, ∀ O' ∈ D, f (O.1, O.2.1) = f (O'.1, O'.2.1) := by
      constructor
      · intro h
        have hu0 : ∀ O ∈ D, O.2.2 = 0 := by
          intro O hO
          have e := (hIeq O hO _ (hK O hO)).1 (h O hO _ (hK O hO))
          rw [hplat O hO] at e
          exact (hrest0 O hO).2 e
        refine ⟨hu0, fun O hO O' hO' => ?_⟩
        have e := (hIeq O hO O' hO').1 (h O hO O' hO')
        rwa [(hrest0 O hO).1 (hu0 O hO), (hrest0 O' hO').1 (hu0 O' hO')] at e
      · rintro ⟨hu0, hf⟩ O hO O' hO'
        rw [hIeq O hO O' hO', (hrest0 O hO).1 (hu0 O hO), (hrest0 O' hO').1 (hu0 O' hO')]
        exact hf O hO O' hO'
    -- the same for `J`: the energy factors `γ f` agree between every two members exactly then
    have hJ0 : (∀ O ∈ D, ∀ O' ∈ D, fdrRequired S f O O' = 0) ↔
        (∀ O ∈ D, O.2.2 = 0) ∧ ∀ O ∈ D, ∀ O' ∈ D, f (O.1, O.2.1) = f (O'.1, O'.2.1) := by
      have hγrest : ∀ O ∈ D, O.2.2 = 0 → energyFactor S.c O.2.2 = 1 :=
        fun O hO h0 => (hγ1 _ (hu O hO)).2 h0
      constructor
      · intro h
        have hu0 : ∀ O ∈ D, O.2.2 = 0 := by
          intro O hO
          have e := (hJeq O hO _ (hK O hO)).1 (h O hO _ (hK O hO))
          have e' : energyFactor S.c O.2.2 * f (O.1, O.2.1) = 1 * f (O.1, O.2.1) := by
            rw [e]
            change energyFactor S.c (0 : E) * f (O.1, O.2.1) = 1 * f (O.1, O.2.1)
            rw [hγ0]
          exact (hγ1 _ (hu O hO)).1 (mul_right_cancel₀ (hpos O hO).ne' e')
        refine ⟨hu0, fun O hO O' hO' => ?_⟩
        have e := (hJeq O hO O' hO').1 (h O hO O' hO')
        rwa [hγrest O hO (hu0 O hO), hγrest O' hO' (hu0 O' hO'), one_mul, one_mul] at e
      · rintro ⟨hu0, hf⟩ O hO O' hO'
        rw [hJeq O hO O' hO', hγrest O hO (hu0 O hO), hγrest O' hO' (hu0 O' hO'), one_mul,
          one_mul]
        exact hf O hO O' hO'
    refine ⟨fun O₀ hO₀ => (hunit O₀ hO₀).trans hI0, hJ0.trans hI0.symm, hI0⟩
  -- (vi′), CS-2 at the members' common moment
  · intro O hO O' hO' hT g x x' a b hxa hxb hx hstep hposx hk
    rw [fdr_integral_eq_log_ratio S.c f g O.1 x x' a b hx hstep hposx hk]
    have hA' := hposx a Set.left_mem_uIcc
    have hB' := hposx b Set.right_mem_uIcc
    rw [hxa] at hA' ⊢
    rw [hxb] at hB' ⊢
    rw [hT]
    constructor
    · intro e
      rw [e, div_self hB'.ne', Real.log_one]
    · intro e
      have h1 : f (O.1, O'.2.1) / f (O.1, O.2.1) = 1 :=
        Real.eq_one_of_pos_of_log_eq_zero (div_pos hB' hA') e
      exact ((div_eq_one_iff_eq hA'.ne').mp h1).symm
  -- (vii), for every set: `f/γ` and `γ f` agree exactly when `f` and the speed agree
  · -- the energy factor of a speed below `C` fixes that speed (`energyFactor_facts`: `γ² F = 1`)
    have hγspeed : ∀ O ∈ D, ∀ O' ∈ D,
        (energyFactor S.c O.2.2 = energyFactor S.c O'.2.2 ↔ ‖O.2.2‖ = ‖O'.2.2‖) := by
      intro O hO O' hO'
      constructor
      · intro e
        have h1 := (energyFactor_facts hC O.2.2 (hu O hO)).2.2.1
        have h2 := (energyFactor_facts hC O'.2.2 (hu O' hO')).2.2.1
        rw [e] at h1
        have hne : energyFactor S.c O'.2.2 ^ 2 ≠ 0 := pow_ne_zero _ (hγ _ (hu O' hO')).ne'
        have hF : Proofs.General.Scale.fallerF S.c O.2.2 =
            Proofs.General.Scale.fallerF S.c O'.2.2 := mul_left_cancel₀ hne (h1.trans h2.symm)
        unfold Proofs.General.Scale.fallerF at hF
        have hC2 : S.c ^ 2 ≠ 0 := pow_ne_zero _ hC
        have hq : ‖O.2.2‖ ^ 2 / S.c ^ 2 = ‖O'.2.2‖ ^ 2 / S.c ^ 2 := by linarith
        exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
          ((div_left_inj₀ hC2).mp hq)
      · intro e
        unfold energyFactor
        rw [e]
    constructor
    · rintro ⟨hI, hJ⟩ O hO O' hO'
      have e1 := (hIeq O hO O' hO').1 (hI O hO O' hO')
      have e2 := (hJeq O hO O' hO').1 (hJ O hO O' hO')
      have ha := hpos O hO
      have ha' := hpos O' hO'
      have hb := hγ _ (hu O hO)
      have hb' := hγ _ (hu O' hO')
      unfold obsClock at e1
      rw [div_eq_div_iff hb.ne' hb'.ne'] at e1
      have h3 : f (O.1, O.2.1) ^ 2 * (energyFactor S.c O.2.2 * energyFactor S.c O'.2.2) =
          f (O'.1, O'.2.1) ^ 2 * (energyFactor S.c O.2.2 * energyFactor S.c O'.2.2) := by
        linear_combination (energyFactor S.c O.2.2 * f (O.1, O.2.1)) * e1 +
          (f (O'.1, O'.2.1) * energyFactor S.c O.2.2) * e2
      have hf : f (O.1, O.2.1) = f (O'.1, O'.2.1) :=
        (pow_left_inj₀ ha.le ha'.le two_ne_zero).mp (mul_right_cancel₀ (mul_pos hb hb').ne' h3)
      refine ⟨hf, (hγspeed O hO O' hO').1 ?_⟩
      rw [hf] at e2
      exact mul_right_cancel₀ ha'.ne' e2
    · intro h
      refine ⟨fun O hO O' hO' => ?_, fun O hO O' hO' => ?_⟩
      · rw [hIeq O hO O' hO']
        unfold obsClock
        rw [(hγspeed O hO O' hO').2 (h O hO O' hO').2, (h O hO O' hO').1]
      · rw [hJeq O hO O' hO', (hγspeed O hO O' hO').2 (h O hO O' hO').2, (h O hO O' hO').1]

/-! ## 3a. Conjunct (vi) with the number fixed at infinite distance (added after the independent
review REV-11B, R11B-02)

Added by LEAN-FIX-11 on 4 December 2026, after the existing declarations, so that the lines the
documents link move as little as possible. No existing name and no existing statement is changed. -/

/-- **(vi) of `fixed_amount_conserved_iff_fdr_zero`, extended to the number fixed at infinite
distance** (CIRC_I_GENERAL G2 and section 5 (v): "to infinite distance, with the number fixed
there"; REV-11B, R11B-02).

For every real inner-product space `E` of places, every setting, every clock rate `f` of the moment
and the place, and every set `D` of observers with `f > 0` at every member's place and every speed
below `C`: if the observer on the platform at every member's place and moment is a member (the
hypothesis of (vi)), then `𝓜`, the number fixed at infinite distance, is the amount in every
member's law exactly when no member moves relative to the frame and the clock rate at every
member's place is 1. With (iv), along every path out to infinite distance that meets (iv)'s
hypotheses, the clock rate at a member's place on a platform is 1 exactly when the integral of
f · dr from that place out to infinite distance is zero.

It extends conjunct (vi) of `fixed_amount_conserved_iff_fdr_zero`, which says the same for the
number fixed in a member's units (with "the clock rates at all the members' places agree" where
this says "is 1"); it is proved from that theorem's (iv) and from M-4 (`moving_observer_reads`).

Hypotheses and labels, as in (vi): `S` DEFINITION; `hpos` mathematics (the places where an observer
can be on a platform); `hu` the class; `obsClock` and `ConservedAmong` as their docstrings say
(special relativity at a place, IMPORT reduced; A3 item 3 for an observer in motion, DEFINITION);
`hK`, the frame's own observers at the members' places are members: the session's reading of
his sentence of 3 December 2026 (HINT; the reading is the session's), a hypothesis of this statement only.

Class: every space of places, every clock rate of the moment and the place (any arrangement, N
bodies of arbitrary shape; none is named), every set of observers at any moments with velocities
below `C`. No hypothesis names a body, a centre, a number of bodies, a chosen clock, a power or a
region named by `L`; there is no difference between inside and outside `L`. The 1 is the clock rate
of A, the conversion to A's units. GENERAL under G3. Which of Einstein's objects it tests: his one
fixed number, fixed by the source and the values at infinite distance. Gate: G1 Document 3,
circumstance (i) (CIRC_I_GENERAL G2, with the number fixed at infinite distance); G2 not given by
`fixed_amount_conserved_iff_fdr_zero` (its (vi) speaks of the number fixed in a member's units and
its (iv) does not carry (vi)'s hypothesis), which it calls; G3 GENERAL; G4 pass; G5 pass (it
answers no objection); G6 it adds to (vi) and weakens nothing; G7 needed: without it the statement
of CIRC_I_GENERAL G2 with the number fixed at infinite distance has no Lean statement; G8 N; G9 the
physics proof of circumstance (i) (`Circumstances.md`, second section): no new physics proof. -/
theorem fixed_at_infinity_with_platforms (S : Setting) (f : ℝ × E → ℝ)
    (D : Set (ℝ × E × E)) (hpos : ∀ O ∈ D, 0 < f (O.1, O.2.1))
    (hu : ∀ O ∈ D, ‖O.2.2‖ ^ 2 < S.c ^ 2)
    (hK : ∀ O ∈ D, (O.1, O.2.1, (0 : E)) ∈ D) :
    ConservedAmong S (obsClock S f) (fun _ => S.M) D ↔
      (∀ O ∈ D, O.2.2 = 0) ∧ ∀ O ∈ D, f (O.1, O.2.1) = 1 := by
  obtain ⟨-, -, -, hA, -⟩ := fixed_amount_conserved_iff_fdr_zero S f D hpos hu
  rw [hA]
  have hγ0 : energyFactor S.c (0 : E) = 1 := by
    unfold energyFactor
    rw [norm_zero]
    exact Proofs.SR.FromConservation.gam_zero _
  have hplat : ∀ O ∈ D, obsClock S f (O.1, O.2.1, (0 : E)) = f (O.1, O.2.1) := by
    intro O _
    change f (O.1, O.2.1) / energyFactor S.c (0 : E) = f (O.1, O.2.1)
    rw [hγ0, div_one]
  have hrest : ∀ O ∈ D, (O.2.2 = 0 ↔ 1 / energyFactor S.c O.2.2 = 1) := by
    intro O hO
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h0, -⟩ :=
      moving_observer_reads S 1 S.M one_pos (by ring) O.2.2 (hu O hO)
    exact h0
  constructor
  · intro h
    have hf : ∀ O ∈ D, f (O.1, O.2.1) = 1 := fun O hO => by
      have e := h _ (hK O hO)
      rwa [hplat O hO] at e
    refine ⟨fun O hO => ?_, hf⟩
    have e : f (O.1, O.2.1) / energyFactor S.c O.2.2 = 1 := h O hO
    rw [hf O hO] at e
    exact (hrest O hO).2 e
  · rintro ⟨hu0, hf⟩ O hO
    change f (O.1, O.2.1) / energyFactor S.c O.2.2 = 1
    rw [hf O hO]
    exact (hrest O hO).1 (hu0 O hO)

end Proofs.General.Circumstances

/-! ## 4. The axioms of every theorem -/

#print axioms Proofs.General.Circumstances.conservedAmong_fixed_iff
#print axioms Proofs.General.Circumstances.fixed_amount_conserved_iff_fdr_zero
#print axioms Proofs.General.Circumstances.fixed_at_infinity_with_platforms
