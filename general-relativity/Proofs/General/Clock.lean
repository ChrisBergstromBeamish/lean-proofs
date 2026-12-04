import Mathlib
import Proofs.ConservationGeneral
import Proofs.FieldEquations.SameClock

/-!
# The clock step from the conservation laws

Module `Proofs.General.Clock` (LEAN-D1b, 3 December 2026). Document 6, result 6.1-A; the
derivation is `doc6\derive\CLOCKSTEP_DERIVATION.md`, whose statements were first compiled against
the library as its scratch file `ClockStepScratch.lean`. Imports Mathlib,
`Proofs.ConservationGeneral` (`Setting`, the grid `E3`, `ClockStepOn`) and
`Proofs.FieldEquations.SameClock` (`clock_ratio_eq_fdr_integral`, called here, not proved again).
No existing file is changed.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem; each rests on `propext`, `Classical.choice` and
`Quot.sound` only.

The author (3 December 2026, msg_1198): "Every lean proof must prove that it is general."
The author (3 December 2026, msg_1213): "Basically, it's an arbitrary distribution of mass and
energy."

## The claim

For every distribution of energy, at every moment, at every place where an observer is on a
platform, along every direction and for every probe, axioms A3.1 and A3.2 give the clock step
`∇ₓf = g/C²` in the form `ClockStepOn` writes it, with `g = f·w`: the work per unit rest amount
`w` that the observer at the place reads for a step of the grid, converted into the units of the
observer A at infinite distance. The probe enters only through its rest amount `μ ≠ 0`, as the
derivative of the complete amount with respect to a rest amount added at a place (Step 1 of the
derivation); every statement holds for every probe, and no probe is chosen.

* `balanceOn_iff_clockStepOn`: the balance of energy for every probe on a set `D` of moments and
  places holds exactly when the clock step holds on `D` with `g = f·w`;
  `balance_iff_clockStep_anySpace`: the same at a moment and a place for every real normed space
  of places (the three distance coordinates are one instance; Step 10 of the derivation);
* `balance_at_from_closed_total`, `clockStep_from_closed_total` (REV-10, R10-01): the balance, and
  so the clock step, from A3.1 written as the constancy of the complete amount (the probe's entry,
  the holder's store and every other entry add to one total for every place of the probe at the
  moment), A3.2 for the store's converted work, and every other entry with derivative zero in the
  probe's place (P6; the moment: STUB-AT-ONCE);
* `clockStep_from_conservation`, the headline: (i) the clock step on `D` with `g = f·w`; (ii) at
  every moment `T`, along every path inside the places of `D` at `T` with a positive clock rate and
  a continuous integrand, the integral of f · dr, `∫ w(x′)/C² ds`, is `ln(f(T, x b)/f(T, x a))`;
* `clock_paths_from_conservation`: so the integral of f · dr between any places at a moment is the
  same along every path; it is zero around every closed loop; and along a chain of observers the
  clock rates multiply (the transitive argument, written out).
* `clock_response_symmetric` (RC-1, added by LEAN-6C): where the clock is the derivative of the
  complete amount with respect to the arrangement (`f(x) = ∂M/∂m_x`, RULERS_FROM_CYCLES Step 1),
  its responses are symmetric: the response of the clock at `x` to a rest amount added at `y` is
  the response of the clock at `y` to one added at `x`, for every arrangement.

Two routes of the library are called, not proved again: `clock_ratio_eq_fdr_integral`
(`FieldEquations/SameClock.lean`) for the integral along a path, through
`fdr_integral_eq_log_ratio`; and `ClockStepOn` (`ConservationGeneral.lean`) for the form of the
clock step.

## The class

Every setting `S`, every clock rate `f : ℝ × E3 → ℝ` of the moment and the place, every work
reading `w : ℝ × E3 → (E3 →L[ℝ] ℝ)`, every rest amount `μ ≠ 0` of the probe, every set `D` of
moments and places, every moment and every path. No body, centre, shape, number of bodies, power,
chosen clock or region named by `L` is in a hypothesis (There is no difference between inside and
outside L.): the distribution of energy enters only through `f` and `w`. One time coordinate and
three distance coordinates are the author's allowed case; `balance_iff_clockStep_anySpace` and
`fdr_integral_eq_log_ratio` hold for every real normed space of places.

## Premises, with their labels

* A3.1 (every energy of the closed system included exactly once; the complete amount does not
  change): DEFINITION.
* A3.2 (an energy read by the observer on a platform at the moment and place `p` enters A's amount
  multiplied by `f p`, the same factor for every energy there): DEFINITION. `probeEntry` writes it
  for the probe's rest energy; `BalanceOn` writes A3.1 with A3.2 for a displacement of the probe.
* The work reading `w`: DEFINITION of the reading (energy delivered per unit rest amount per unit
  step, read on the observer's own instruments; it does not depend on a ruler).
* "At the moment `T`": the one hypothesis still labelled. `BalanceOn` compares configurations at
  the same moment, with the holder's work as the only energy that passes between them; that rests
  on the document "Conservation Requires That Changes Are Instantaneous" (STUB-AT-ONCE, the stub
  "at-once"), as the derivation states it.
* A positive clock rate on a path and a continuous integrand (so that the integral is defined):
  mathematics.

No ruler, no law of gravity and no special relativity are used. General relativity: no statement
of it is a premise, and none is used.

## What this module does not yet hold

* The clock from the distribution: the law each observer writes is `law_from_point_amount`
  (`Proofs\General\Source.lean`, from the hint H-P), and the condition on the curvature that is
  equivalent to conservation is `conserved_iff_clock_curvature_totals`
  (`Proofs\General\FieldEquations.lean`); that a given distribution fixes its clock rate
  (LAW_DERIVATION D0-K) is a physics proof, not a statement of this library.
* The rulers. Reading `g = f·w` as the accelerometer reading laid on the grid along the force
  needs `h⁻¹(n, n) = f²` (the own distance between neighbouring surfaces of equal clock rate is
  `1/f` times their grid distance); `ConservationGeneral.lean`, `ClockStepOn`, says where it holds
  (`joined_rods_from_bridge`, `joined_rods_inverse`). Nothing in this module needs it.
* The derivative of `f` in time: the balance fixes the derivative in the place at each moment, not
  `∂_T f`.
* The value of `f` anywhere: the clock step fixes ratios along paths.
* Places where no observer is on a platform: they are outside the set `D`, and nothing here says
  where they are.
-/

open Filter Topology

namespace Proofs.General.Clock

open Proofs.ConservationGeneral
open Proofs.FieldEquations
open Proofs.KnownFalse.HiddenStaticConstant

/-! ## 1. Definitions: the probe's entry and the balance -/

/-- **The probe's entry in A's amount**, in units of energy: `μ C² f(T, x)` (axiom A3.2: the rest
energy `μC²` of the probe, read by the observer on a platform at the moment and place `p`, enters
A's amount multiplied by the clock rate `f p`). A definition. -/
noncomputable def probeEntry (S : Setting) (f : ℝ × E3 → ℝ) (μ : ℝ) (p : ℝ × E3) : ℝ :=
  μ * S.c ^ 2 * f p

/-- **The balance for a probe on a platform (axiom A3.1 with A3.2).** At every moment and place
`p` of `D`, the probe's entry in A's amount changes, along every displacement `v` of the probe at
the moment of `p`, by the work that the observer at `p` reads for that displacement, `μ · w p v`,
converted into A's units by `f p`. A definition. Written out, it is `∇ₓ(μC²f) = (f μ)·w`: the
clock step `∇ₓf = (f·w)/C²` multiplied by `μC²`; what makes it a statement of A3.1 and A3.2 is
CLOCKSTEP Steps 1 to 3 (the probe's entry `μC²f`, and its change equal to the holder's converted
work at the moment), which `clockStep_from_closed_total` states with A3.1 as the constancy of the
complete amount. The comparison at the moment of `p` rests on the
document "Conservation Requires That Changes Are Instantaneous" (STUB-AT-ONCE). -/
def BalanceOn (S : Setting) (f : ℝ × E3 → ℝ) (w : ℝ × E3 → E3 →L[ℝ] ℝ) (μ : ℝ)
    (D : Set (ℝ × E3)) : Prop :=
  ∀ p ∈ D, HasFDerivAt (fun y : E3 => probeEntry S f μ (p.1, y)) ((f p * μ) • w p) p.2

/-! ## 2. The balance is the clock step -/

/-- **CS-1. The clock step is equivalent to the balance.** For every setting, every clock rate `f`,
every work reading `w`, every set `D` of moments and places and every probe (every rest amount
`μ ≠ 0`): the balance holds on `D` exactly when the clock step `∇ₓf = g/C²` holds on `D` with
`g = f·w`. -/
theorem balanceOn_iff_clockStepOn (S : Setting) (f : ℝ × E3 → ℝ) (w : ℝ × E3 → E3 →L[ℝ] ℝ)
    (μ : ℝ) (hμ : μ ≠ 0) (D : Set (ℝ × E3)) :
    BalanceOn S f w μ D ↔ ClockStepOn S f (fun p => f p • w p) D := by
  have hc0 : S.c ≠ 0 := S.hc.ne'
  have hc : S.c ^ 2 ≠ 0 := pow_ne_zero _ hc0
  have hk : μ * S.c ^ 2 ≠ 0 := mul_ne_zero hμ hc
  constructor
  · intro h p hp
    have h1 := (h p hp).const_mul (1 / (μ * S.c ^ 2))
    have e : (fun y : E3 => 1 / (μ * S.c ^ 2) * probeEntry S f μ (p.1, y)) =
        fun y => f (p.1, y) := by
      funext y
      unfold probeEntry
      rw [← mul_assoc, one_div_mul_cancel hk, one_mul]
    rw [e] at h1
    convert h1 using 1
    simp only [smul_smul]
    congr 1
    field_simp
  · intro h p hp
    have h1 := (h p hp).const_mul (μ * S.c ^ 2)
    have e : (fun y : E3 => μ * S.c ^ 2 * f (p.1, y)) =
        fun y => probeEntry S f μ (p.1, y) := by
      funext y
      rfl
    rw [e] at h1
    convert h1 using 1
    simp only [smul_smul]
    congr 1
    field_simp

/-- **The balance at a moment and place, from A3.1 as the constancy of the complete amount**
(REV-10, R10-01; added by LEAN-6E, 3 December 2026). For every setting, every clock rate `f`, every
work reading `w`, every rest amount `μ` of the probe, every moment and place `p`, every store
`store y` (the holder's store's entry in A's units, with the probe at `y` at the moment of `p`),
every other entry `rest y` (every other energy of the closed system, in A's units) and every total
`Mtot`: the probe's entry changes along every displacement of the probe at the moment of `p` by the
work read at `p` converted by `f p`, that is, `BalanceOn` holds at `p`.

Hypotheses, with their labels:
* `htotal`: the probe's entry, the store and every other entry add to the same total `Mtot` for
  every place `y` of the probe at the moment of `p` (A3.1, DEFINITION: every energy included once,
  the complete amount the same for every place of the probe at the moment);
* `hstore`: the store's derivative in the probe's place is minus the work read at `p` converted by
  `f p` (A3.2, DEFINITION, with CLOCKSTEP Step 2: the store's loss in A's units is the converted
  work, wherever the store sits);
* `hrest`: every other entry has derivative zero in the probe's place (P6; the comparison at the
  moment of `p`: STUB-AT-ONCE, the document "Conservation Requires That Changes Are
  Instantaneous").

Class: every setting, clock rate, work reading, probe, moment and place, every store and every
other entry; the distribution of energy enters only through `f`, `w`, the store and the other
entries. No body, centre, shape, number of bodies, power, chosen clock or region is named. -/
theorem balance_at_from_closed_total (S : Setting) (f : ℝ × E3 → ℝ) (w : ℝ × E3 → E3 →L[ℝ] ℝ)
    (μ : ℝ) (p : ℝ × E3) (store rest : E3 → ℝ) (Mtot : ℝ)
    (htotal : ∀ y, probeEntry S f μ (p.1, y) + store y + rest y = Mtot)
    (hstore : HasFDerivAt store (-((f p * μ) • w p)) p.2)
    (hrest : HasFDerivAt rest (0 : E3 →L[ℝ] ℝ) p.2) :
    HasFDerivAt (fun y => probeEntry S f μ (p.1, y)) ((f p * μ) • w p) p.2 := by
  have e : (fun y => probeEntry S f μ (p.1, y)) = fun y => Mtot - store y - rest y := by
    funext y
    have := htotal y
    linarith
  rw [e]
  have h := ((hasFDerivAt_const Mtot p.2).sub hstore).sub hrest
  convert h using 1
  simp

/-- **The clock step from A3.1 as the constancy of the complete amount, and A3.2** (REV-10,
R10-01; added by LEAN-6E, 3 December 2026). For every setting, every clock rate `f`, every work
reading `w`, every probe (every rest amount `μ ≠ 0`), every set `D` of moments and places, every
store `store p y` and every other entry `rest p y` (in A's units, with the probe at `y` at the
moment of `p`) and every total `Mtot p`: the balance `BalanceOn` holds on `D`, and the clock step
`∇ₓf = g/C²` holds on `D` with `g = f·w` (`ClockStepOn`). With it, the clock step is concluded in
Lean from A3.1 written as the constancy of the complete amount, not assumed in the form
`BalanceOn`.

Hypotheses, with their labels, at every `p` of `D`: `htotal` (A3.1, DEFINITION: the probe's entry,
the store and every other entry add to the same total for every place of the probe at the moment
of `p`); `hstore` (A3.2, DEFINITION, with CLOCKSTEP Step 2: the store's derivative in the probe's
place is minus the work read at `p` converted by `f p`, wherever the store sits); `hrest` (P6:
every other entry has derivative zero in the probe's place; the moment: STUB-AT-ONCE); `μ ≠ 0`
mathematics. Class: every distribution of energy, every moment, every place of `D`, every
direction, every probe; no body, centre, shape, number of bodies, power, chosen clock or region is
named. -/
theorem clockStep_from_closed_total (S : Setting) (f : ℝ × E3 → ℝ) (w : ℝ × E3 → E3 →L[ℝ] ℝ)
    (μ : ℝ) (hμ : μ ≠ 0) (D : Set (ℝ × E3)) (store rest : ℝ × E3 → E3 → ℝ) (Mtot : ℝ × E3 → ℝ)
    (htotal : ∀ p ∈ D, ∀ y, probeEntry S f μ (p.1, y) + store p y + rest p y = Mtot p)
    (hstore : ∀ p ∈ D, HasFDerivAt (store p) (-((f p * μ) • w p)) p.2)
    (hrest : ∀ p ∈ D, HasFDerivAt (rest p) (0 : E3 →L[ℝ] ℝ) p.2) :
    BalanceOn S f w μ D ∧ ClockStepOn S f (fun p => f p • w p) D := by
  have hbal : BalanceOn S f w μ D := fun p hp =>
    balance_at_from_closed_total S f w μ p (store p) (rest p) (Mtot p) (htotal p hp)
      (hstore p hp) (hrest p hp)
  exact ⟨hbal, (balanceOn_iff_clockStepOn S f w μ hμ D).1 hbal⟩

/-- **CS-1 for every real normed space of places** (the three distance coordinates are one
instance; any other number of them is another). For every `C ≠ 0`, every clock rate, every work
reading, every probe (every `μ ≠ 0`) and every moment and place: the balance there is equivalent
to the clock step written inline, `∇ₓf = (f·w)/C²`. -/
theorem balance_iff_clockStep_anySpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc0 : c ≠ 0) (f : ℝ × E → ℝ) (w : ℝ × E → E →L[ℝ] ℝ) (μ : ℝ) (hμ : μ ≠ 0)
    (p : ℝ × E) :
    HasFDerivAt (fun y : E => μ * c ^ 2 * f (p.1, y)) ((f p * μ) • w p) p.2 ↔
      HasFDerivAt (fun y : E => f (p.1, y)) ((1 / c ^ 2) • (f p • w p)) p.2 := by
  have hc : c ^ 2 ≠ 0 := pow_ne_zero _ hc0
  have hk : μ * c ^ 2 ≠ 0 := mul_ne_zero hμ hc
  constructor
  · intro h
    have h1 := h.const_mul (1 / (μ * c ^ 2))
    have e : (fun y : E => 1 / (μ * c ^ 2) * (μ * c ^ 2 * f (p.1, y))) =
        fun y => f (p.1, y) := by
      funext y
      rw [← mul_assoc, one_div_mul_cancel hk, one_mul]
    rw [e] at h1
    convert h1 using 1
    simp only [smul_smul]
    congr 1
    field_simp
  · intro h
    have h1 := h.const_mul (μ * c ^ 2)
    convert h1 using 1
    simp only [smul_smul]
    congr 1
    field_simp

/-! ## 3. The integral of f · dr along a path at one moment -/

/-- **CS-4. In the derived form the integrand of f · dr is the work reading itself.** With
`g = f·w`, `g(x′)/(C² f) = w(x′)/C²` wherever `f ≠ 0`: the integral of f · dr is the integral of
the work per unit rest amount that the observers read on their own instruments, divided by `C²`.
For every real normed space of places. -/
theorem fdr_integrand_eq_work (c : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fp : ℝ) (wp : E →L[ℝ] ℝ) (v : E) (hf : fp ≠ 0) :
    (fp • wp) v / (c ^ 2 * fp) = wp v / c ^ 2 := by
  rw [smul_apply, smul_eq_mul]
  by_cases hc : c = 0
  · simp [hc]
  · field_simp

/-- **CS-2. The integral of f · dr along any path at one moment.** For every real normed space `E`
of places, every clock rate `f`, every `g` with the clock step at the places of a path `x` at the
moment `T`, a positive clock rate there and a continuous integrand: the integral of f · dr along
the path is `ln(f(T, x b)/f(T, x a))`. By the derivative of the composite function along the
path, a substitution into
`clock_ratio_eq_fdr_integral` (`FieldEquations/SameClock.lean`). -/
theorem fdr_integral_eq_log_ratio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : ℝ × E → ℝ) (g : ℝ × E → E →L[ℝ] ℝ) (T : ℝ) (x x' : ℝ → E) (a b : ℝ)
    (hx : ∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s)
    (hstep : ∀ s ∈ Set.uIcc a b,
      HasFDerivAt (fun y => f (T, y)) ((1 / c ^ 2) • g (T, x s)) (x s))
    (hpos : ∀ s ∈ Set.uIcc a b, 0 < f (T, x s))
    (hk : ContinuousOn (fun s => g (T, x s) (x' s) / (c ^ 2 * f (T, x s))) (Set.uIcc a b)) :
    ∫ s in a..b, g (T, x s) (x' s) / (c ^ 2 * f (T, x s)) =
      Real.log (f (T, x b) / f (T, x a)) := by
  have hstep' : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun s => f (T, x s)) (g (T, x s) (x' s) / c ^ 2) s := by
    intro s hs
    have h := (hstep s hs).comp_hasDerivAt s (hx s hs)
    rw [smul_apply, smul_eq_mul] at h
    exact h.congr_deriv (by ring)
  exact (clock_ratio_eq_fdr_integral (fun s => f (T, x s)) (fun s => g (T, x s) (x' s))
    c a b hstep' hpos hk).symm

/-! ## 4. The headline -/

/-- **The clock step from the conservation laws.** For every setting `S`, every clock rate `f`
of the moment and the place, every work reading `w`, every probe (every rest amount `μ ≠ 0`) and
every set `D` of moments and places on which the balance holds (axiom A3.1 with A3.2, at the
moment: `BalanceOn`):

* (i) the clock step `∇ₓf = g/C²` holds on `D` with `g = f·w` (`ClockStepOn`);
* (ii) at every moment `T`, along every path `x` with velocity `x′` on `[a, b]` whose places at
  `T` lie in `D`, with a positive clock rate there and a continuous integrand, the integral of
  f · dr, `∫ w(x′)/C² ds`, is `ln(f(T, x b)/f(T, x a))`: it depends only on the ends of the path.

Class: every distribution of energy (it enters only through `f` and `w`), every moment, every
place of `D`, every direction, every probe; no body, centre, shape, number of bodies, power,
chosen clock or region is named. Labels: A3.1, A3.2, `probeEntry`, `BalanceOn`, `w` DEFINITION;
"at the moment `T`" STUB-AT-ONCE (the document "Conservation Requires That Changes Are
Instantaneous"), the one hypothesis still labelled; `μ ≠ 0`, `f > 0` on the path and the
continuity of the integrand mathematics. No ruler, no law of gravity and no special relativity
are used. -/
theorem clockStep_from_conservation (S : Setting) (f : ℝ × E3 → ℝ) (w : ℝ × E3 → E3 →L[ℝ] ℝ)
    (μ : ℝ) (hμ : μ ≠ 0) (D : Set (ℝ × E3)) (hbal : BalanceOn S f w μ D) :
    ClockStepOn S f (fun p => f p • w p) D ∧
    ∀ (T : ℝ) (x x' : ℝ → E3) (a b : ℝ),
      (∀ s ∈ Set.uIcc a b, ((T, x s) : ℝ × E3) ∈ D) →
      (∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s) →
      (∀ s ∈ Set.uIcc a b, 0 < f (T, x s)) →
      ContinuousOn (fun s => w (T, x s) (x' s) / S.c ^ 2) (Set.uIcc a b) →
      ∫ s in a..b, w (T, x s) (x' s) / S.c ^ 2 = Real.log (f (T, x b) / f (T, x a)) := by
  have hstepD := (balanceOn_iff_clockStepOn S f w μ hμ D).1 hbal
  refine ⟨hstepD, ?_⟩
  intro T x x' a b hD hx hpos hk
  have hcongr : Set.EqOn (fun s => (f (T, x s) • w (T, x s)) (x' s) / (S.c ^ 2 * f (T, x s)))
      (fun s => w (T, x s) (x' s) / S.c ^ 2) (Set.uIcc a b) := by
    intro s hs
    exact fdr_integrand_eq_work S.c (f (T, x s)) (w (T, x s)) (x' s) (hpos s hs).ne'
  have hk' : ContinuousOn
      (fun s => (f (T, x s) • w (T, x s)) (x' s) / (S.c ^ 2 * f (T, x s))) (Set.uIcc a b) :=
    hk.congr hcongr
  have hstep : ∀ s ∈ Set.uIcc a b,
      HasFDerivAt (fun y => f (T, y)) ((1 / S.c ^ 2) • (f (T, x s) • w (T, x s))) (x s) :=
    fun s hs => hstepD (T, x s) (hD s hs)
  have h := fdr_integral_eq_log_ratio S.c f (fun p => f p • w p) T x x' a b hx hstep hpos hk'
  rw [← h]
  exact (intervalIntegral.integral_congr hcongr).symm

/-! ## 5. The path statements it gives -/

/-- **The path statements from the conservation laws.** For every setting, every clock rate `f`,
every work reading `w`, every probe (every `μ ≠ 0`), every set `D` of moments and places with the
balance and every moment `T`:

* (a) the integral of f · dr, `∫ w(x′)/C² ds`, between any places at the moment `T` is the same
  along every path at `T` inside the places of `D` with a positive clock rate and a continuous
  integrand;
* (b) it is zero around every such closed path;
* (c) along every chain of observers on platforms at the places `P 0, P 1, …, P N`, the link `k`
  being a path at `T` from `P k` to `P (k + 1)` inside the places of `D` with a positive clock rate
  and a continuous integrand, the clock rates multiply:
  `f(T, P N) = f(T, P 0) · ∏_{k < N} exp(∫ link k)`. This is the transitive argument, written
  out: each link gives the ratio of the clock rates at its ends as the exponential of its integral
  (ii), and the ratios of consecutive links multiply; the indices `0`, `k` and `N` label the
  places of the chain and are used only as the transitive argument requires.

Every number of observers `N`, every chain, every path. -/
theorem clock_paths_from_conservation (S : Setting) (f : ℝ × E3 → ℝ)
    (w : ℝ × E3 → E3 →L[ℝ] ℝ) (μ : ℝ) (hμ : μ ≠ 0) (D : Set (ℝ × E3))
    (hbal : BalanceOn S f w μ D) (T : ℝ) :
    (∀ (x x' y y' : ℝ → E3) (a b a₂ b₂ : ℝ),
      (∀ s ∈ Set.uIcc a b, ((T, x s) : ℝ × E3) ∈ D) →
      (∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s) →
      (∀ s ∈ Set.uIcc a b, 0 < f (T, x s)) →
      ContinuousOn (fun s => w (T, x s) (x' s) / S.c ^ 2) (Set.uIcc a b) →
      (∀ s ∈ Set.uIcc a₂ b₂, ((T, y s) : ℝ × E3) ∈ D) →
      (∀ s ∈ Set.uIcc a₂ b₂, HasDerivAt y (y' s) s) →
      (∀ s ∈ Set.uIcc a₂ b₂, 0 < f (T, y s)) →
      ContinuousOn (fun s => w (T, y s) (y' s) / S.c ^ 2) (Set.uIcc a₂ b₂) →
      x a = y a₂ → x b = y b₂ →
      ∫ s in a..b, w (T, x s) (x' s) / S.c ^ 2 = ∫ s in a₂..b₂, w (T, y s) (y' s) / S.c ^ 2) ∧
    (∀ (x x' : ℝ → E3) (a b : ℝ),
      (∀ s ∈ Set.uIcc a b, ((T, x s) : ℝ × E3) ∈ D) →
      (∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s) →
      (∀ s ∈ Set.uIcc a b, 0 < f (T, x s)) →
      ContinuousOn (fun s => w (T, x s) (x' s) / S.c ^ 2) (Set.uIcc a b) →
      x a = x b → ∫ s in a..b, w (T, x s) (x' s) / S.c ^ 2 = 0) ∧
    (∀ (N : ℕ) (P : ℕ → E3) (γ γ' : ℕ → ℝ → E3) (a b : ℕ → ℝ),
      (∀ k < N, ∀ s ∈ Set.uIcc (a k) (b k), ((T, γ k s) : ℝ × E3) ∈ D) →
      (∀ k < N, ∀ s ∈ Set.uIcc (a k) (b k), HasDerivAt (γ k) (γ' k s) s) →
      (∀ k < N, ∀ s ∈ Set.uIcc (a k) (b k), 0 < f (T, γ k s)) →
      (∀ k < N, ContinuousOn (fun s => w (T, γ k s) (γ' k s) / S.c ^ 2)
        (Set.uIcc (a k) (b k))) →
      (∀ k < N, γ k (a k) = P k) → (∀ k < N, γ k (b k) = P (k + 1)) →
      f (T, P N) = f (T, P 0) * ∏ k ∈ Finset.range N,
        Real.exp (∫ s in a k..b k, w (T, γ k s) (γ' k s) / S.c ^ 2)) := by
  have H := (clockStep_from_conservation S f w μ hμ D hbal).2 T
  refine ⟨?_, ?_, ?_⟩
  · intro x x' y y' a b a₂ b₂ hDx hx hposx hkx hDy hy hposy hky hstart hend
    rw [H x x' a b hDx hx hposx hkx, H y y' a₂ b₂ hDy hy hposy hky, hstart, hend]
  · intro x x' a b hD hx hpos hk hloop
    rw [H x x' a b hD hx hpos hk, hloop, div_self (hpos b Set.right_mem_uIcc).ne', Real.log_one]
  · intro N P γ γ' a b hD hγ hpos hk hstart hend
    induction N with
    | zero => simp
    | succ n ih =>
      have hlt : n < n + 1 := Nat.lt_succ_self n
      have hI := H (γ n) (γ' n) (a n) (b n) (hD n hlt) (hγ n hlt) (hpos n hlt) (hk n hlt)
      have ha := hpos n hlt (a n) Set.left_mem_uIcc
      have hb := hpos n hlt (b n) Set.right_mem_uIcc
      rw [hstart n hlt] at ha hI
      rw [hend n hlt] at hb hI
      have hstep : f (T, P (n + 1)) =
          f (T, P n) * Real.exp (∫ s in a n..b n, w (T, γ n s) (γ' n s) / S.c ^ 2) := by
        rw [hI, Real.exp_log (div_pos hb ha)]
        field_simp
      have ih' := ih (fun k hk' => hD k (Nat.lt_succ_of_lt hk'))
        (fun k hk' => hγ k (Nat.lt_succ_of_lt hk')) (fun k hk' => hpos k (Nat.lt_succ_of_lt hk'))
        (fun k hk' => hk k (Nat.lt_succ_of_lt hk'))
        (fun k hk' => hstart k (Nat.lt_succ_of_lt hk'))
        (fun k hk' => hend k (Nat.lt_succ_of_lt hk'))
      rw [hstep, ih', Finset.prod_range_succ, mul_assoc]

/-! ## 6. The response of the clocks is symmetric (RC-1) -/

/-- **RC-1. The clock is the derivative of the complete amount, and its responses are symmetric**
(RULERS_FROM_CYCLES, Step 1 and section 6; added by LEAN-6C, 3 December 2026).

For every real normed space `V` of arrangements (rest amounts at places, any number of them, any
distribution; a vector of `V` is a change of the arrangement, such as a rest amount added at a
place), every complete amount `M : V → ℝ` of the closed system as a function of the arrangement
with a continuous second derivative at the arrangement `a` (`hM`: mathematics), and every `f`
that is the derivative of `M` on a neighbourhood of `a` (`hf`: A3.2 as the hypothesis that it is
the clock, `f(x) = ∂M/∂m_x`: a rest amount added at `x` enters the complete amount at `f(x)` times
its rest amount; DERIVED for every arrangement by the closed cycle of RULERS_FROM_CYCLES Step 1 from
A3.1 and A3.2): the derivative of `f` at `a` is symmetric,

  `Df(a)(u)(w) = Df(a)(w)(u)` for all changes `u`, `w`.

With `u` a rest amount added at `y` and `w` one added at `x`: the response of the clock at `x` to
an element added at `y` equals the response of the clock at `y` to an element added at `x`,
`∂f(x)/∂m_y = ∂f(y)/∂m_x`; the response kernel is the second derivative of the complete amount.
R4's C1 (a round shell, the probe inside it) is an instance. No rod is used. Labels: `hM`,
mathematics; `hf`, A3.2 (DEFINITION) with Step 1's cycle (A3.1, DEFINITION); the symmetry of second
derivatives: mathematics (Mathlib, `ContDiffAt.isSymmSndFDerivAt`). Class: every space of
arrangements, every complete amount with a continuous second derivative, every arrangement, every
two changes; no body, number of bodies, place or region named by `L` is in a hypothesis (there is
no difference between inside and outside `L`). -/
theorem clock_response_symmetric {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : V → ℝ) (a : V) (hM : ContDiffAt ℝ 2 M a) (f : V → V →L[ℝ] ℝ)
    (hf : f =ᶠ[𝓝 a] fderiv ℝ M) :
    ∀ u w : V, fderiv ℝ f a u w = fderiv ℝ f a w u := by
  have hsym := hM.isSymmSndFDerivAt (by simp)
  intro u w
  rw [hf.fderiv_eq]
  exact hsym u w

end Proofs.General.Clock

/-! ## 6. The axioms of every theorem -/

#print axioms Proofs.General.Clock.balanceOn_iff_clockStepOn
#print axioms Proofs.General.Clock.balance_at_from_closed_total
#print axioms Proofs.General.Clock.clockStep_from_closed_total
#print axioms Proofs.General.Clock.balance_iff_clockStep_anySpace
#print axioms Proofs.General.Clock.fdr_integrand_eq_work
#print axioms Proofs.General.Clock.fdr_integral_eq_log_ratio
#print axioms Proofs.General.Clock.clockStep_from_conservation
#print axioms Proofs.General.Clock.clock_paths_from_conservation
#print axioms Proofs.General.Clock.clock_response_symmetric
