import Mathlib
import Proofs.ConservationGeneral
import Proofs.FieldEquations.SameClock

/-!
# CB-L1 · General/CausalBoundary: the length of the amount each observer reads

Module `Proofs.General.CausalBoundary` (LEAN-6A, Document 6, item CB-L1 of the audit AUDIT-6-C,
3 December 2026). Imports Mathlib, `Proofs.ConservationGeneral` (the setting `Setting`, its length
`Setting.L = 2G𝓜/C²`, and the definition `ConservedOn` this module writes for any space of places)
and `Proofs.FieldEquations.SameClock` (`clock_ratio_eq_fdr_integral`, SameClock:47, used as it is).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The author (3 December 2026): "Every lean proof must prove that it is general."

## The claim it carries (CB-L1)

`length_between_observers`. At any moment `T`, for any observer `P` and any observer `Q` on
platforms at places joined at that moment by a path along which the clock rate `f` is positive and
the clock step holds, with `W` the integral of f · dr along the path from `P` to `Q` (the Lean
integral `∫ g(x′)/(C² f) ds` is `W/C²`, as `Scale.lean` and the pages write it):

* `f_Q / f_P = exp(W/C²)` (SameClock:47, with the derivative of the clock rate taken along the
  path);
* the length `Λ = 2G·m/C²` of the amount of energy `m = 𝓜/f` that each observer's law holds
  satisfies `Λ_Q = Λ_P · exp(−W/C²)`;
* `f_P · Λ_P = f_Q · Λ_Q = L`, with `L = 2G𝓜/C²`;
* at every moment and place of the set `D` on which conservation holds, `Λ = L` exactly where
  `f = 1`;
* the amounts each observer reads: `m_Q = m_P · exp(−W/C²)`;
* `W/C² = ln f_Q − ln f_P`: so `W` depends only on the ends, and is the same along every path with
  the same ends that meets the hypotheses;
* at every moment and place of `D`, `Λ = L / f`.

The sign, derived here and not copied: `W` runs from `P` to `Q`, so `f_Q = f_P · exp(W/C²)`, and
`Λ = 2G𝓜/(C² f)` gives `Λ_Q = Λ_P · f_P / f_Q = Λ_P · exp(−W/C²)`. The audit AUDIT-6-C writes
`W_T(P, x_Q)` for the integral from `Q` to `P`, which is `−W`; with that convention the same result
reads `Λ_Q = Λ_P · exp(W_T(P, x_Q)/C²)`. The two forms are one statement.

**It converts a length between observers; it places nothing.** No statement here says where the
length `Λ` lies, which places it bounds, or what any observer observes. The surface where an
observer's own length for the amount inside a clock surface reaches that surface's area radius is
`own_length_surface_of_every_observer`; reading it as the causal boundary of the observer in whose
frame the calculation is done is the author's HINT (msg_625, msg_1119, msg_1240, msg_1243, quoted
there).

## The registration edge and the own-length surface (LEAN-6D, 3 December 2026)

* `registration_edge_of_every_observer` (R6.6 of `GR-Dec 3\doc6\derive\BOUNDARY_DERIVATION.md`,
  its sections Q7 and 9, with CHECK-BOUNDARY C12), with CB-L2 as its conjunct (Z): the edge of what
  an observer registers, on the registration statement (HINT), at `W_T(P, x)/C² = ln(E₀/ε)` for a
  quantum of one own energy `E₀` (no largest energy needed) and at `κ = ln(E_cap/ε)` for every
  quantum together (`E_cap` the energy of the largest own amount of energy of a quantum, a defined
  symbol; the statement holds for every finite value of it, msg_1247, quoted at the theorem); each
  moves one-for-one with the f · dr between observers; and every test of the zero kind (where a
  clock rate reaches zero) gives every observer joined by a finite integral the same set.
  The smallest transition is held by Granularity and the Collapse, two of the theory's objects; a
  manuscript about them is to be released in the near future.
  The author (3 December 2026, msg_1241): "This is held by granularity and collapse. You can reference these object and say that we will be releasing a manuscript abou them in the near future"
* `own_length_surface_of_every_observer` (CHECK-BOUNDARY section 3 (i)): the surface where the
  length of the amount an observer reads inside a clock surface reaches that surface's area radius,
  one condition on a finite value of the integral of f · dr between the observer and the surface,
  derived; reading it as the observer's causal boundary is the author's HINT.
  `own_length_surface_equality` (added by LEAN-6E after REV-10, R10-24): on that surface the
  observer's own law, written with the amount it reads, gives `2·G·m_P/(C²·R) = 1` and
  `2·ā_P·R/C² = 1`, and it is `ln f_P − ln f_x = ln(Λ_x/R)` exactly.
* No statement here calls either surface the causal boundary. The registration edge need not be
  defined there.
  The author (3 December 2026, msg_1240): "There's a chance it's not defined at the casual boundary. That's fine. The definition of the causual boundary is where the math breaks down. So, this result is expected"
  The author (3 December 2026, msg_1243), asked which surface is where the mathematics breaks down: "The causal boudary of the frame of reference we're doing the calculations in."
  Reading the own-length surface as that observer's causal boundary is HINT (msg_625, msg_1119,
  msg_1240, msg_1243). CB-L1 above still places nothing.

## The class it covers

Every real normed space `E` of places (the three distance coordinates of the documents are one
instance, the specific case the author allows; any other number of them is another); every moment
`T`; every clock rate `f` and every amount `m` on moments and places; every acceleration `g` that
holds an observer on a platform; every set `D` of moments and places; every path `x` with velocity
`x′` from the place of `P` to the place of `Q` at the moment `T`. No body, centre, number of
bodies, chosen clock, power or region is named in a hypothesis: any arrangement of the energy is
covered, and the arrangement may change in time (the statement is made at each moment `T`).

`L` appears only in conclusions, as the value of the product `f · Λ` that conservation fixes for
every observer, and as the value of `Λ` where `f = 1`. No hypothesis and no conclusion is confined
to a region named by `L`: the statements hold at every place where the clock rate is positive, so
there is no difference between inside and outside `L` (PROOF_GATE, point 4).

## Premises, with their labels

* `Setting` (`G > 0`, `C > 0`, `𝓜 > 0`): DEFINITION (Basic.lean, D1).
* `lengthOf S m = 2G·m/C²`: DEFINITION (the length that goes with an amount of energy `m`). Its
  reading as the size of an observer's causal boundary is not made here. Set against the area
  radius of a clock surface it gives the surface of `own_length_surface_of_every_observer`, whose
  reading as the observer's causal boundary is the author's HINT (msg_625, msg_1119, msg_1240,
  msg_1243); the reading on file from paper 1 (AUDIT-6-C, row 1) is not a source.
* `hcons`, `f p · m p = 𝓜` at every moment and place of `D`: DEFINITION (axiom A3, item 3). With
  `E` the three distance coordinates it is `ConservedOn S f m D` (ConservationGeneral.lean:117),
  and `m = 𝓜/f` is `conservedOn_iff_law_holds_amountRead` (ConservationGeneral.lean:158).
* `hstep`, the clock step `∇ₓf = g/C²` at the places of the path at the moment `T`: DERIVED from
  A3.1 and A3.2 (CLOCKSTEP_DERIVATION, CS-H; `clockStep_from_conservation`,
  `Proofs\General\Clock.lean`), with `g = f·w`, `w` the work per unit rest amount that the
  observer on the platform reads; no ruler enters (`ClockStepOn`, ConservationGeneral.lean:131,
  asked only along the path). The statement is the same; only the label moved. For any real
  normed space of places (the statement here is for every one), the same derivation at a moment
  and place is `balance_iff_clockStep_anySpace` (`Proofs\General\Clock.lean`).
* `hx` (the path has the velocity `x′`), `hpos` (a positive clock rate on the path) and `hk` (the
  integrand is continuous, so that the integral is defined): mathematics.

General relativity: no statement of it is a premise, and none is used.

## What this module does not show

* Where the length `Λ` of CB-L1 lies: CB-L1 places nothing. Where an observer's own length for the
  amount inside a clock surface reaches that surface's area radius is
  `own_length_surface_of_every_observer`; where that surface lies on the rods of an arrangement
  that is not round waits on which family's rods hold there (BRIDGE_PROOF section 9, item 1).
* What `f_P` and `m_P` are for an observer that is not on a platform (AUDIT-6-C, D5).
* The moment `T` itself, and that `f` and `g` at `T` are set by the energy at `T`: stubs to the
  document "Conservation Requires That Changes Are Instantaneous" (STUB-AT-ONCE-1, -2). The
  statements hold for each `T` as it is given.
-/

open Filter Topology

namespace Proofs.General.CausalBoundary

open Proofs.KnownFalse.HiddenStaticConstant
open Proofs.FieldEquations

/-- The length that goes with an amount of energy `m`: `Λ = 2G·m/C²`. A definition. Its reading
as the size of an observer's causal boundary is not made here. Set against the area radius of a
clock surface it gives the surface of `own_length_surface_of_every_observer`, whose reading as the
observer's causal boundary is the author's HINT (his words of 25 November and 3 December 2026); the
reading on file from paper 1 (AUDIT-6-C, row 1) is not a source. -/
noncomputable def lengthOf (S : Setting) (m : ℝ) : ℝ := 2 * S.G * m / S.c ^ 2

/-- A step of CB-L1. An observer whose law holds an amount `m` with `f · m = 𝓜` (axiom A3, item 3,
DEFINITION) has `f · Λ = L`, and `Λ = L` exactly when `f = 1`. Any clock rate, any amount. -/
theorem lengthOf_mul_and_eq_L_iff (S : Setting) {f m : ℝ} (h : f * m = S.M) :
    f * lengthOf S m = S.L ∧ (lengthOf S m = S.L ↔ f = 1) := by
  have hL : f * lengthOf S m = S.L := by
    unfold lengthOf Setting.L
    rw [← h]
    ring
  have hL0 : S.L ≠ 0 := by
    unfold Setting.L
    have := S.hG
    have := S.hM
    have := S.hc
    positivity
  refine ⟨hL, ⟨fun hΛ => ?_, fun hf => ?_⟩⟩
  · rw [hΛ] at hL
    have h2 : (f - 1) * S.L = 0 := by linarith
    have h3 := (mul_eq_zero.mp h2).resolve_right hL0
    linarith
  · rw [hf, one_mul] at hL
    exact hL

/-- A step of CB-L1, the algebra between any observers `P` and `Q`. If each holds its amount with
`f · m = 𝓜` (axiom A3, item 3, DEFINITION) and `f_Q / f_P = exp(W)`, then
`Λ_Q = Λ_P · exp(−W)`, and `f_P · Λ_P = f_Q · Λ_Q = L`. -/
theorem lengthOf_between (S : Setting) {fP fQ mP mQ W : ℝ}
    (hP : fP * mP = S.M) (hQ : fQ * mQ = S.M) (hW : fQ / fP = Real.exp W) :
    lengthOf S mQ = lengthOf S mP * Real.exp (-W) ∧ fP * lengthOf S mP = S.L ∧
      fQ * lengthOf S mQ = S.L := by
  have hfP : fP ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hP
    exact S.hM.ne' hP.symm
  have hfQ : fQ ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hQ
    exact S.hM.ne' hQ.symm
  have hmP : mP = S.M / fP := eq_div_of_mul_eq hfP (by rw [mul_comm]; exact hP)
  have hmQ : mQ = S.M / fQ := eq_div_of_mul_eq hfQ (by rw [mul_comm]; exact hQ)
  have hexp : Real.exp (-W) = fP / fQ := by
    rw [Real.exp_neg, ← hW, inv_div]
  refine ⟨?_, (lengthOf_mul_and_eq_L_iff S hP).1, (lengthOf_mul_and_eq_L_iff S hQ).1⟩
  rw [hexp, hmP, hmQ]
  unfold lengthOf
  have hc : S.c ^ 2 ≠ 0 := pow_ne_zero _ S.hc.ne'
  field_simp

/-- **CB-L1. The length of the amount each observer reads, between any observers.**

For every real normed space `E` of places, every setting `S`, every clock rate `f` and amount `m`
on moments and places, every acceleration `g` that holds an observer on a platform, every set `D`
of moments and places with `f · m = 𝓜` on `D` (axiom A3, item 3: DEFINITION), every moment `T`,
and every path `x` with velocity `x′` from the place `x a` of the observer `P` to the place `x b` of
the observer `Q` at the moment `T`, with both ends in `D`: if the clock step `∇ₓf = g/C²` holds at
the places of the path (DERIVED from A3.1 and A3.2: CLOCKSTEP_DERIVATION, CS-H;
`clockStep_from_conservation`, `Proofs\General\Clock.lean`; with `g = f·w`, `w` the work per unit
rest amount that the observer on the platform reads; no ruler enters), the clock rate is positive
there and the integrand is continuous (mathematics), then, with `W/C² = ∫ₐᵇ g(x′)/(C² f) ds`, `W`
the integral of f · dr from `P` to `Q`:

* `f_Q / f_P = exp(W/C²)`;
* `Λ_Q = Λ_P · exp(−W/C²)`, where `Λ = 2G·m/C²` is the length of the amount `m` each observer's
  law holds;
* `f_P · Λ_P = L` and `f_Q · Λ_Q = L`, with `L = 2G𝓜/C²`;
* at every moment and place of `D`, `Λ = L` exactly when `f = 1`;
* the amounts read: `m_Q = m_P · exp(−W/C²)`;
* `W/C² = ln f_Q − ln f_P`, so `W` depends only on the ends of the path: every path with the same
  ends that meets the hypotheses gives the same `W`;
* at every moment and place of `D`, `Λ = L / f`.

It converts a length between observers; it places nothing. Class: every space of places, every
moment, every clock rate and amount, every arrangement of the energy (none is named), every path
with a velocity at each point, a positive clock rate and a continuous integrand (paths in pieces:
the factors of conjunct 1 multiply). No region is named by `L`;
there is no difference between inside and outside `L`. -/
theorem length_between_observers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Setting) (f m : ℝ × E → ℝ) (g : ℝ × E → E →L[ℝ] ℝ) (D : Set (ℝ × E))
    (hcons : ∀ p ∈ D, f p * m p = S.M) (T : ℝ) (x x' : ℝ → E) (a b : ℝ)
    (hP : (T, x a) ∈ D) (hQ : (T, x b) ∈ D)
    (hx : ∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s)
    (hstep : ∀ s ∈ Set.uIcc a b,
      HasFDerivAt (fun y => f (T, y)) ((1 / S.c ^ 2) • g (T, x s)) (x s))
    (hpos : ∀ s ∈ Set.uIcc a b, 0 < f (T, x s))
    (hk : ContinuousOn (fun s => g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s))) (Set.uIcc a b)) :
    f (T, x b) / f (T, x a) =
        Real.exp (∫ s in a..b, g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s))) ∧
      lengthOf S (m (T, x b)) = lengthOf S (m (T, x a)) *
        Real.exp (-∫ s in a..b, g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s))) ∧
      f (T, x a) * lengthOf S (m (T, x a)) = S.L ∧
      f (T, x b) * lengthOf S (m (T, x b)) = S.L ∧
      (∀ p ∈ D, (lengthOf S (m p) = S.L ↔ f p = 1)) ∧
      m (T, x b) = m (T, x a) *
        Real.exp (-∫ s in a..b, g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s))) ∧
      (∫ s in a..b, g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s))) =
        Real.log (f (T, x b)) - Real.log (f (T, x a)) ∧
      ∀ p ∈ D, lengthOf S (m p) = S.L / f p := by
  have hstep' : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun s => f (T, x s)) (g (T, x s) (x' s) / S.c ^ 2) s := by
    intro s hs
    have h := (hstep s hs).comp_hasDerivAt s (hx s hs)
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h
    exact h.congr_deriv (by ring)
  have hlog := clock_ratio_eq_fdr_integral (fun s => f (T, x s)) (fun s => g (T, x s) (x' s))
    S.c a b hstep' hpos hk
  have hb := hpos b Set.right_mem_uIcc
  have ha := hpos a Set.left_mem_uIcc
  have hq : 0 < f (T, x b) / f (T, x a) := div_pos hb ha
  have hratio : f (T, x b) / f (T, x a) =
      Real.exp (∫ s in a..b, g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s))) := by
    rw [← hlog, Real.exp_log hq]
  obtain ⟨h1, h2, h3⟩ := lengthOf_between S (hcons _ hP) (hcons _ hQ) hratio
  -- the amounts read, from the lengths (the factor `2G/C²` is not zero)
  have hcoef : 2 * S.G / S.c ^ 2 ≠ 0 := by
    have := S.hG
    have := S.hc
    positivity
  have hm : m (T, x b) = m (T, x a) *
      Real.exp (-∫ s in a..b, g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s))) := by
    have e1 : lengthOf S (m (T, x b)) = (2 * S.G / S.c ^ 2) * m (T, x b) := by
      unfold lengthOf; ring
    have e2 : ∀ r, lengthOf S (m (T, x a)) * r = (2 * S.G / S.c ^ 2) * (m (T, x a) * r) := by
      intro r; unfold lengthOf; ring
    exact mul_left_cancel₀ hcoef (e1.symm.trans (h1.trans (e2 _)))
  -- `W = ln f_Q − ln f_P`
  have hW : (∫ s in a..b, g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s))) =
      Real.log (f (T, x b)) - Real.log (f (T, x a)) := by
    rw [← Real.log_div hb.ne' ha.ne', hratio, Real.log_exp]
  -- `Λ = L/f` at every moment and place of `D`
  have hΛ : ∀ p ∈ D, lengthOf S (m p) = S.L / f p := by
    intro p hp
    have hfp : f p ≠ 0 := fun h0 => by
      have := hcons p hp
      rw [h0, zero_mul] at this
      exact S.hM.ne' this.symm
    rw [eq_div_iff hfp, mul_comm]
    exact (lengthOf_mul_and_eq_L_iff S (hcons p hp)).1
  exact ⟨hratio, h1, h2, h3, fun p hp => (lengthOf_mul_and_eq_L_iff S (hcons p hp)).2, hm, hW,
    hΛ⟩

/-- **On or beyond the edge of what an observer registers, for every quantum together.** For an
observer with clock rate `fP` and a place with clock rate `fx` (both in A's units, at one moment):
`E_cap·fx ≤ ε·fP`, that is: the most energetic quantum the observer at the place can send, `E_cap`
in its own units, reaches the observer with the energy `E_cap·fx/fP`, at most `ε`
(BOUNDARY_DERIVATION D9). A definition (DEFINITION); its reading as the edge of what the observer
registers rests on the registration statement (HINT: the author's words of 17 and 18 November 2026).
The smallest transition is held by Granularity and the Collapse, two of the theory's objects; a
manuscript about them is to be released in the near future.
The author (3 December 2026): "This is held by granularity and collapse. You can reference these object and say that we will be releasing a manuscript abou them in the near future" -/
def onOrBeyond (ε Ecap fP fx : ℝ) : Prop := Ecap * fx ≤ ε * fP

/-- **The edge of what an observer registers, for a quantum of one own energy and for every
quantum together, for every observer (R6.6 of BOUNDARY_DERIVATION, with CHECK-BOUNDARY C12); with
CB-L2 as its conjunct (Z).**

What it is: the edge of what an observer registers, on the registration statement (a quantum
registers at an observer exactly when its energy in that observer's units is at least `ε`; HINT,
the author's words of 17 and 18 November 2026).
The smallest transition is held by Granularity and the Collapse, two of the theory's objects; a
manuscript about them is to be released in the near future.
The author (3 December 2026): "This is held by granularity and collapse. You can reference these object and say that we will be releasing a manuscript abou them in the near future"
For a quantum of one own energy `E₀` the edge lies at
`W_T(P, x)/C² = ln(E₀/ε)` and needs no largest energy; for every quantum together it lies at
`κ = ln(E_cap/ε)` and needs `E_cap`. It is not called the causal boundary here, and nothing here
requires it to be defined at the causal boundary.
The author (3 December 2026): "There's a chance it's not defined at the casual boundary. That's fine. The definition of the causual boundary is where the math breaks down. So, this result is expected"
The field equations give the surface of `own_length_surface_of_every_observer` at a finite value of
the integral of f · dr; its reading as the causal boundary of the observer in whose frame the
calculation is done is the author's HINT (his words of 25 November and 3 December 2026).

The largest own amount of energy of a quantum is a defined symbol, `𝓜_max`, and `E_cap = 𝓜_max·C²`
is its energy: the statement holds for every finite value of it (every real `E_cap` with
`ε ≤ E_cap`), and the edge for a quantum of one own energy, (E₀), needs none.
The author (3 December 2026): "I think we can just define Mmax (maximum mass) and show that the formulas work as long as Mmax is not infinite."

For every real normed space `E` of places, every setting `S`, every clock rate `f` on moments and
places, every moment `T`, and every `ε`, `E_cap` with `0 < ε ≤ E_cap`; with
`W_T(P, x)/C² = ln(f_P/f_x)`, `W_T(P, x)` the integral of f · dr from `x` up to `P`:

* (R) for all places `p`, `x` with positive clock rates: `x` lies on or beyond the edge of what the
  observer at `p` registers from every quantum exactly when `κ ≤ W_T(P, x)/C²`; and, in the law each
  observer writes (`f·m = 𝓜` at `x` and at the observer's place, A3 item 3), exactly when `m_x ≥ (E_cap/ε)·m_P`;
* (reg) for every set `A` of admissible own energies, each positive and at most `E_cap`, with
  `E_cap` in `A` (`E_cap` attained): the observer at `p` registers a quantum of some own energy in
  `A` sent from `x` (its energy at `p`, `E₀·f_x/f_P`, at least `ε`) exactly when
  `ε·f_P ≤ E_cap·f_x`;
* (E₀) for a quantum of one own energy `E₀ > 0`: it registers at `p` exactly when
  `W_T(P, x)/C² ≤ ln(E₀/ε)`; and at `q` exactly when
  `W_T(P, x)/C² ≤ ln(E₀/ε) + W_T(P, Q)/C²`: the edge of
  one energy moves between observers by the integral of f · dr between them, with no largest
  energy needed;
* (I1) observers with the same clock rate (joined by a path of zero f · dr: `SameClock`) have the
  same edge;
* (I2) observers with different clock rates (a net force is needed between them) share no place of
  their edges; and for positive clock rates the edge of `q`, read by `p`, is
  `κ + W_T(P, Q)/C² ≤ W_T(P, x)/C²`: it moves one-for-one with the f · dr between the observers;
* (I3) the observer at infinite distance (`f = 1`): `E_cap·f_x ≤ ε`;
* (own) where `ε < E_cap`, no observer with a positive clock rate has its own place on or beyond its
  edge;
* (Z), CB-L2 as BOUNDARY_DERIVATION D6 states it: for all `p`, `q` with `f(T, p) ≠ 0` and
  `f(T, q) ≠ 0` and every `x`, `f_x/f_P = 0` exactly when `f_x/f_Q = 0`: every condition fixed by a
  limiting value of the share (where a clock rate reaches zero) gives every observer joined by a
  finite integral of f · dr the same set; and its instance for this family: on or beyond for every
  `E_cap ≥ ε` (the cap without bound) holds exactly where `f_x ≤ 0`, the same set for every observer
  with a positive clock rate. Nothing in this module places an edge where a clock rate reaches zero;
* (X) the crossing: along every path at `T` on which the clock rate is continuous and runs from at
  most `(ε/E_cap)·f_P` to at least it, some place of the path lies on `P`'s edge (intermediate
  values): every reading along the path has a value;
* (path) along every path at `T` from `p` to `x` with the clock step, a positive clock rate and a
  continuous integrand, `ln(f_P/f_x)` is minus the integral of f · dr from `p` to `x`
  (`length_between_observers`, CB-L1), and the condition is `κ ≤` that value;
* (M) observers in any motion: with own clock rates `f_P = f(T, x_P)/γ_P`, `f_O = f(T, x_O)/γ_O`
  and the direction factors `c = 1 − u·n/C > 0`, the share of a quantum is
  `(f_O/f_P)·(c_P/c_O) = (f(T, x_O)/f(T, x_P))·(γ_P c_P)/(γ_O c_O)`, and `O` lies on or beyond
  `P`'s edge for that direction exactly when `κ ≤ ln(f(T, x_P)/f(T, x_O)) + ln D_O − ln D_P` with
  `D = γ c`.

Labels, as BOUNDARY_DERIVATION has them. The registration statement: HINT (the author's words of 17
and 18 November 2026; and of 3 December 2026 for the smallest transition), on the law list. `ε > 0`:
Granularity's smallest transition, an anchor (OBSERVED, used as the anchor: Planck's constant, the
author's answer of 30 November 2026).
The smallest transition is held by Granularity and the Collapse, two of the theory's objects; a
manuscript about them is to be released in the near future.
The author (3 December 2026): "This is held by granularity and collapse. You can reference these object and say that we will be releasing a manuscript abou them in the near future"
`E_cap`, the energy of the largest own amount of energy of a quantum, `E_cap = 𝓜_max·C²`: `𝓜_max`
is a defined symbol (the author's words of 3 December 2026, quoted above), and the statement holds for every finite value of
it, every real `E_cap` with `ε ≤ E_cap` (`hcap`); the value `κ = ln(E_cap/ε)` is finite for each.
(E₀) needs no `E_cap`. `ε` and `E_cap` are own readings, the same number in every observer's own
units (DEFINITION, SA-4, for `ε` through Planck's constant; for `E_cap` by its definition as one
symbol for every observer's own units, CHECK-BOUNDARY C5). The share `f_x/f_P` of what the observer
receives from `x`: DERIVED (BOUNDARY_DERIVATION D1, D2: the bridge's factor
`Γ(P, x) = f_P/f_x = exp(W_T(P, x)/C²)`, B4 to B6
and D1 of BRIDGE_PROOF, from A3.1 and A3.2, in an arrangement every part of which is still);
`bridge_between_two_places` (`Proofs\General\Scale.lean`) imports this module and is not called
here; its factor is CB-L1's first conjunct, called in (path). `onOrBeyond`: DEFINITION. The clock
step in (path): DERIVED (`clockStep_from_conservation`). In (M): `f_P = f(T, x_P)/γ_P` is DERIVED in
M-4 (`moving_observer_reads`, `Proofs\General\Motion.lean`, which imports this module through
Scale); the direction factors and the share in motion: special relativity at a place, IMPORT
reduced by SR-L18 and SR-L19 (BOUNDARY_DERIVATION bd4 (a)); they enter as hypotheses. The rest:
mathematics.

Class (G3): every space of places, every moment, every clock rate (of any sign at `x` in (I3) and
(Z) as algebra; at a place with `f(T, x) ≤ 0` the linear form has no reading as what `P` registers,
since no observer is on a platform there and BOUNDARY_DERIVATION D3 carries the condition there
through the temporary observer's share, which no conjunct states), every `ε` and `E_cap` with
`0 < ε ≤ E_cap`, all places, every path, every observer in any motion. No body, centre, number of
bodies, shape, power, value or region is named.
There is no difference between inside and outside L: `L` enters no hypothesis and no conclusion
here. -/
theorem registration_edge_of_every_observer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Setting) (f : ℝ × E → ℝ) (T ε Ecap : ℝ) (hε : 0 < ε) (hcap : ε ≤ Ecap) :
    -- (R) the condition, as a finite value of the integral of f · dr between the observer and x
    (∀ p x : E, 0 < f (T, p) → 0 < f (T, x) →
      (onOrBeyond ε Ecap (f (T, p)) (f (T, x)) ↔
        Real.log (Ecap / ε) ≤ Real.log (f (T, p) / f (T, x)))) ∧
    -- (R) in the law each observer writes
    (∀ (p x : E) (mp mx : ℝ), 0 < f (T, p) → 0 < f (T, x) → f (T, p) * mp = S.M →
      f (T, x) * mx = S.M → (onOrBeyond ε Ecap (f (T, p)) (f (T, x)) ↔ Ecap / ε * mp ≤ mx)) ∧
    -- (reg) registration, for every set of admissible own energies with its largest attained
    (∀ A : Set ℝ, (∀ E₀ ∈ A, 0 < E₀ ∧ E₀ ≤ Ecap) → Ecap ∈ A → ∀ p x : E, 0 < f (T, p) →
      ((∃ E₀ ∈ A, ε ≤ E₀ * f (T, x) / f (T, p)) ↔ ε * f (T, p) ≤ Ecap * f (T, x))) ∧
    -- (E₀) the edge for a quantum of one own energy, and its shift between observers
    (∀ (E₀ : ℝ) (p q x : E), 0 < E₀ → 0 < f (T, p) → 0 < f (T, q) → 0 < f (T, x) →
      (ε ≤ E₀ * f (T, x) / f (T, p) ↔ Real.log (f (T, p) / f (T, x)) ≤ Real.log (E₀ / ε)) ∧
      (ε ≤ E₀ * f (T, x) / f (T, q) ↔
        Real.log (f (T, p) / f (T, x)) ≤ Real.log (E₀ / ε) + Real.log (f (T, p) / f (T, q)))) ∧
    -- (I1)
    (∀ p q : E, f (T, p) = f (T, q) → ∀ x : E,
      (onOrBeyond ε Ecap (f (T, p)) (f (T, x)) ↔ onOrBeyond ε Ecap (f (T, q)) (f (T, x)))) ∧
    -- (I2)
    (∀ p q : E, f (T, p) ≠ f (T, q) →
      ¬ ∃ x : E, Ecap * f (T, x) = ε * f (T, p) ∧ Ecap * f (T, x) = ε * f (T, q)) ∧
    (∀ p q x : E, 0 < f (T, p) → 0 < f (T, q) → 0 < f (T, x) →
      (onOrBeyond ε Ecap (f (T, q)) (f (T, x)) ↔
        Real.log (Ecap / ε) + Real.log (f (T, p) / f (T, q)) ≤ Real.log (f (T, p) / f (T, x)))) ∧
    -- (I3)
    (∀ a x : E, f (T, a) = 1 → (onOrBeyond ε Ecap (f (T, a)) (f (T, x)) ↔ Ecap * f (T, x) ≤ ε)) ∧
    -- (own)
    (ε < Ecap → ∀ p : E, 0 < f (T, p) → ¬ onOrBeyond ε Ecap (f (T, p)) (f (T, p))) ∧
    -- (Z), CB-L2 as D6 states it
    (∀ p q x : E, f (T, p) ≠ 0 → f (T, q) ≠ 0 →
      (f (T, x) / f (T, p) = 0 ↔ f (T, x) / f (T, q) = 0)) ∧
    -- (Z), its instance for this family
    (∀ p x : E, 0 < f (T, p) →
      ((∀ Ec, ε ≤ Ec → onOrBeyond ε Ec (f (T, p)) (f (T, x))) ↔ f (T, x) ≤ 0)) ∧
    (∀ p q x : E, 0 < f (T, p) → 0 < f (T, q) →
      ((∀ Ec, ε ≤ Ec → onOrBeyond ε Ec (f (T, p)) (f (T, x))) ↔
        (∀ Ec, ε ≤ Ec → onOrBeyond ε Ec (f (T, q)) (f (T, x))))) ∧
    -- (X) the crossing
    (∀ (γ : ℝ → E) (a b : ℝ) (p : E), a ≤ b → ContinuousOn (fun s => f (T, γ s)) (Set.Icc a b) →
      f (T, γ a) ≤ ε / Ecap * f (T, p) → ε / Ecap * f (T, p) ≤ f (T, γ b) →
      ∃ σ ∈ Set.Icc a b, Ecap * f (T, γ σ) = ε * f (T, p)) ∧
    -- (path)
    (∀ (g : ℝ × E → E →L[ℝ] ℝ) (x x' : ℝ → E) (a b : ℝ),
      (∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s) →
      (∀ s ∈ Set.uIcc a b,
        HasFDerivAt (fun y => f (T, y)) ((1 / S.c ^ 2) • g (T, x s)) (x s)) →
      (∀ s ∈ Set.uIcc a b, 0 < f (T, x s)) →
      ContinuousOn (fun s => g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s))) (Set.uIcc a b) →
      Real.log (f (T, x a) / f (T, x b)) =
          -∫ s in a..b, g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s)) ∧
        (onOrBeyond ε Ecap (f (T, x a)) (f (T, x b)) ↔
          Real.log (Ecap / ε) ≤ -∫ s in a..b, g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s)))) ∧
    -- (M) observers in any motion
    (∀ fxP fxO γP γO cP cO : ℝ, 0 < fxP → 0 < fxO → 0 < γP → 0 < γO → 0 < cP → 0 < cO →
      (fxO / γO) / (fxP / γP) * (cP / cO) = fxO / fxP * ((γP * cP) / (γO * cO)) ∧
      (Ecap * ((fxO / γO) / (fxP / γP) * (cP / cO)) ≤ ε ↔
        Real.log (Ecap / ε) ≤
          Real.log (fxP / fxO) + Real.log (γO * cO) - Real.log (γP * cP))) := by
  have hcap0 : 0 < Ecap := lt_of_lt_of_le hε hcap
  have hR : ∀ p x : E, 0 < f (T, p) → 0 < f (T, x) →
      (onOrBeyond ε Ecap (f (T, p)) (f (T, x)) ↔
        Real.log (Ecap / ε) ≤ Real.log (f (T, p) / f (T, x))) := by
    intro p x hp hx
    unfold onOrBeyond
    rw [Real.log_le_log_iff (div_pos hcap0 hε) (div_pos hp hx), div_le_div_iff₀ hε hx,
      mul_comm (f (T, p)) ε]
  refine ⟨hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- in the law each observer writes
    intro p x mp mx hp hx hmp hmx
    have hM := S.hM
    have e1 : mp = S.M / f (T, p) := by field_simp; linarith
    have e2 : mx = S.M / f (T, x) := by field_simp; linarith
    unfold onOrBeyond
    rw [e1, e2, div_mul_div_comm, div_le_div_iff₀ (mul_pos hε hp) hx]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  · -- registration
    intro A hA hcapA p x hp
    constructor
    · rintro ⟨E₀, hE0A, hreg⟩
      obtain ⟨hE0, hE0c⟩ := hA E₀ hE0A
      rw [le_div_iff₀ hp] at hreg
      have hx : 0 < f (T, x) := by
        by_contra hneg
        push Not at hneg
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hE0.le hneg, mul_pos hε hp]
      nlinarith [mul_le_mul_of_nonneg_right hE0c hx.le]
    · intro h
      refine ⟨Ecap, hcapA, ?_⟩
      rw [le_div_iff₀ hp]
      linarith
  · -- (E₀): the edge of one own energy and its shift
    intro E₀ p q x hE0 hp hq hx
    have hone : ∀ r : E, 0 < f (T, r) →
        (ε ≤ E₀ * f (T, x) / f (T, r) ↔ Real.log (f (T, r) / f (T, x)) ≤ Real.log (E₀ / ε)) := by
      intro r hr
      rw [Real.log_le_log_iff (div_pos hr hx) (div_pos hE0 hε), le_div_iff₀ hr,
        div_le_div_iff₀ hx hε]
      constructor <;> intro h <;> linarith
    refine ⟨hone p hp, ?_⟩
    rw [hone q hq]
    have e : Real.log (f (T, p) / f (T, x)) =
        Real.log (f (T, p) / f (T, q)) + Real.log (f (T, q) / f (T, x)) := by
      rw [← Real.log_mul (div_pos hp hq).ne' (div_pos hq hx).ne']
      congr 1
      field_simp
    rw [e]
    constructor <;> intro h <;> linarith
  · -- (I1)
    intro p q hpq x
    rw [hpq]
  · -- (I2): no place on both boundaries
    rintro p q hpq ⟨x, h1, h2⟩
    exact hpq (mul_left_cancel₀ hε.ne' (h1.symm.trans h2))
  · -- (I2): the shift is the integral between the observers
    intro p q x hp hq hx
    rw [hR q x hq hx]
    have e : Real.log (f (T, p) / f (T, x)) =
        Real.log (f (T, p) / f (T, q)) + Real.log (f (T, q) / f (T, x)) := by
      rw [← Real.log_mul (div_pos hp hq).ne' (div_pos hq hx).ne']
      congr 1
      field_simp
    rw [e]
    constructor <;> intro h <;> linarith
  · -- (I3)
    intro a x ha
    unfold onOrBeyond
    rw [ha, mul_one]
  · -- (own)
    intro hlt p hp h
    unfold onOrBeyond at h
    have := (mul_le_mul_iff_left₀ hp).1 h
    linarith
  · -- (Z): CB-L2 as D6 states it
    intro p q x hp hq
    rw [div_eq_zero_iff, div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact absurd h hp
    · rintro (h | h)
      · exact Or.inl h
      · exact absurd h hq
  · -- (Z): the zero kind
    intro p x hp
    unfold onOrBeyond
    constructor
    · intro h
      by_contra hx
      push Not at hx
      have := h (ε + ε * f (T, p) / f (T, x)) (by
        have : 0 ≤ ε * f (T, p) / f (T, x) := by positivity
        linarith)
      rw [add_mul, div_mul_cancel₀ _ hx.ne'] at this
      nlinarith [mul_pos hε hx]
    · intro hx Ec hEc
      have hEc0 : 0 < Ec := lt_of_lt_of_le hε hEc
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hEc0.le hx, mul_pos hε hp]
  · -- (Z): the same for every observer
    intro p q x hp hq
    have hZ : ∀ r : E, 0 < f (T, r) →
        ((∀ Ec, ε ≤ Ec → onOrBeyond ε Ec (f (T, r)) (f (T, x))) ↔ f (T, x) ≤ 0) := by
      intro r hr
      unfold onOrBeyond
      constructor
      · intro h
        by_contra hx
        push Not at hx
        have := h (ε + ε * f (T, r) / f (T, x)) (by
          have : 0 ≤ ε * f (T, r) / f (T, x) := by positivity
          linarith)
        rw [add_mul, div_mul_cancel₀ _ hx.ne'] at this
        nlinarith [mul_pos hε hx]
      · intro hx Ec hEc
        have hEc0 : 0 < Ec := lt_of_lt_of_le hε hEc
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hEc0.le hx, mul_pos hε hr]
    rw [hZ p hp, hZ q hq]
  · -- (X) the crossing
    intro γ a b p hab hc ha hb
    obtain ⟨σ, hσ, hσv⟩ := intermediate_value_Icc hab hc ⟨ha, hb⟩
    refine ⟨σ, hσ, ?_⟩
    simp only at hσv
    rw [hσv]
    field_simp
  · -- (path), with CB-L1
    intro g x x' a b hx hstep hpos hk
    have hpa := hpos a Set.left_mem_uIcc
    have hpb := hpos b Set.right_mem_uIcc
    have hcons : ∀ r ∈ ({(T, x a), (T, x b)} : Set (ℝ × E)), f r * (S.M / f r) = S.M := by
      intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl <;> field_simp
    have hL := length_between_observers S f (fun r => S.M / f r) g {(T, x a), (T, x b)} hcons T
      x x' a b (by simp) (by simp) hx hstep hpos hk
    have hW := hL.2.2.2.2.2.2.1
    have hlog : Real.log (f (T, x a) / f (T, x b)) =
        -∫ s in a..b, g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s)) := by
      rw [Real.log_div hpa.ne' hpb.ne', hW]
      ring
    refine ⟨hlog, ?_⟩
    rw [hR _ _ hpa hpb, hlog]
  · -- (M)
    intro fxP fxO γP γO cP cO hP hO hγP hγO hcP hcO
    have hshare : (fxO / γO) / (fxP / γP) * (cP / cO) = fxO / fxP * ((γP * cP) / (γO * cO)) := by
      field_simp
    refine ⟨hshare, ?_⟩
    rw [hshare]
    have hpos1 : 0 < fxO / fxP * ((γP * cP) / (γO * cO)) := by positivity
    have hls : Real.log (fxO / fxP * ((γP * cP) / (γO * cO))) =
        Real.log fxO - Real.log fxP + (Real.log γP + Real.log cP) -
          (Real.log γO + Real.log cO) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity)
        (by positivity), Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity)]
      ring
    have hrhs : Real.log (fxP / fxO) + Real.log (γO * cO) - Real.log (γP * cP) =
        Real.log fxP - Real.log fxO + (Real.log γO + Real.log cO) -
          (Real.log γP + Real.log cP) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity), Real.log_mul (by positivity) (by positivity)]
    have hle : Ecap * (fxO / fxP * ((γP * cP) / (γO * cO))) ≤ ε ↔
        Real.log (Ecap * (fxO / fxP * ((γP * cP) / (γO * cO)))) ≤ Real.log ε :=
      (Real.log_le_log_iff (by positivity) hε).symm
    rw [hle, Real.log_mul hcap0.ne' hpos1.ne', hls, hrhs,
      Real.log_div hcap0.ne' hε.ne']
    constructor <;> intro h <;> linarith


/-- **The surface of the observer's own length: where the length of the amount an observer reads
inside a clock surface reaches that surface's area radius; one condition on a finite value of the
integral of f · dr between the observer and the surface, for every observer (CHECK-BOUNDARY
section 3 (i), script `reviews\check_boundary_scripts\cb3_finite_values.py`).**

For every real normed space `E` of places, every setting `S` (`G > 0`, `C > 0`), every clock rate
`f` on moments and places, every moment `T`, every amount `𝓜_in` inside the clock surface through
a place `x` (a real number in A's units; positive where a conjunct says so) and every area radius
`R > 0` of that surface; with `Λ_P = 2G·(𝓜_in/f_P)/C²` (`lengthOf`) the length of the amount the
observer at `p` reads inside, `𝓜_in/f_P`, and `Λ_x` likewise with `f_x`:

* (i) `Λ_P = Λ_x·exp(−W/C²)` with `W/C² = ln f_P − ln f_x`; and along every path at `T` from the
  surface (`x a`) to the observer (`x b`) with the clock step, a positive clock rate and a
  continuous integrand, `W/C²` is the Lean integral along it (`W` the integral of f · dr), from the
  surface to the observer (the sign convention of `length_between_observers`, which is called: `W`
  runs from the first end to the second, `f_second/f_first = exp(W/C²)`), and
  `Λ_P = Λ_x·exp(−W/C²)` with that integral;
* (ii) with `ā·R² = G·𝓜_in/f_x` (the law each observer writes, on the clock surface, with `ā` the
  mean holding acceleration over it: a hypothesis, DERIVED in `LAW_DERIVATION.md` D0-S from the
  hint H-P and the observation at infinite distance): `Λ_x/R = 2 · ā·R/C²`;
* (iii) for `𝓜_in > 0`: `R ≤ Λ_P` exactly when `W/C² ≤ ln(Λ_x/R)`: one condition on a finite value
  of the integral between the observer and the surface;
* (iv) observers with the same clock rate have the same condition; and for `𝓜_in ≠ 0`, observers
  whose surfaces meet (`R = Λ_P` and `R = Λ_Q`) have the same clock rate: observers between whom the
  integral is not zero share no surface;
* (v) for `𝓜_in ≥ 0` and `0 < f_Q ≤ f_P`: `R ≤ Λ_P` gives `R ≤ Λ_Q`: the deeper observer's set
  holds the other's;
* (vi) for the observer at infinite distance (`f = 1`): `R ≤ Λ` exactly when `R ≤ 2G·𝓜_in/C²`; and
  if one observer's unit is laid over the radius too (`R/f_P` in place of `R`), the condition is
  `R ≤ 2G·𝓜_in/C²` for every observer: the factors cancel.

What is derived and what is read. The surface and its dependence on the integral of f · dr are
derived: (i) from A3.2 (`m = 𝓜/f`) and CB-L1; (ii) from law (T) (D0-S); (iii) to (vi) by
mathematics; on the surface the observer's own law, written with the amount it reads, gives
`2·G·m_P/(C²·R) = 2·ā_P·R/C² = 1` (`own_length_surface_equality`). Reading this surface as the
causal boundary of the observer in whose frame the calculation is done is the author's HINT; it
is not made in this theorem. The author's words, each read in the archive:
The author (25 November 2026): "yes (as long as this is what conservation laws and the math say)"
The author (3 December 2026): "The general rule is that if a net force is required to move from one frame of reference to another, then they have different event horizons."
The author (3 December 2026): "The definition of the causual boundary is where the math breaks down."
The author (3 December 2026): "The causal boudary of the frame of reference we're doing the calculations in."
The area radius `R` is read on the rulers. The rods of the observers on platforms follow from
f · dr through the bridge (`bridge_between_two_places`) for every family of observers in free
motion with the bridge's speed and a time shared with the platforms (`joined_rods_from_bridge`:
`h = 1 + (Γ² − 1) n n` along the family's motion `n`); which family carries one flat grid at a
place, for an arbitrary distribution, is not yet understood (RULERS_FROM_CYCLES section 7, item 1;
CHECK-DERIV section 5). At the centre of a body:
The author (3 December 2026): "You can make a note that we have a manuscript in the works to explain this. We'll release the manuscript in the next 10 days."
No statement names Einstein's equations.

Labels: `lengthOf`: DEFINITION; the amount read, `𝓜_in/f`: DEFINITION (A3.2, A3 item 3); the clock
step in (i): DERIVED (`clockStep_from_conservation`); `ā·R² = G·𝓜_in/f_x`: DERIVED in
LAW_DERIVATION D0-S (from H-P, HINT, and D12, OBSERVED), a hypothesis here; the rest: mathematics.

Class (G3): every space of places, every moment, every clock rate, every amount inside, every area
radius, every observer; no body, centre, chosen clock, power or value; the numerals `2` are the
mathematics' own (the `2` of `Λ = 2G·m/C²` and of `2ā·R/C²`).
There is no difference between inside and outside L: no hypothesis or conclusion names `L`. -/
theorem own_length_surface_of_every_observer {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Setting) (f : ℝ × E → ℝ) (T Min R : ℝ) (hR : 0 < R) :
    -- (i) the lengths of the amount inside, read by `P` and by the observers on the surface
    (∀ p x : E, 0 < f (T, p) → 0 < f (T, x) →
      lengthOf S (Min / f (T, p)) =
        lengthOf S (Min / f (T, x)) * Real.exp (-(Real.log (f (T, p)) - Real.log (f (T, x))))) ∧
    -- (i) with the clock step on a path from the surface (`x a`) to the observer (`x b`)
    (∀ (g : ℝ × E → E →L[ℝ] ℝ) (x x' : ℝ → E) (a b : ℝ),
      (∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s) →
      (∀ s ∈ Set.uIcc a b,
        HasFDerivAt (fun y => f (T, y)) ((1 / S.c ^ 2) • g (T, x s)) (x s)) →
      (∀ s ∈ Set.uIcc a b, 0 < f (T, x s)) →
      ContinuousOn (fun s => g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s))) (Set.uIcc a b) →
      Real.log (f (T, x b)) - Real.log (f (T, x a)) =
          ∫ s in a..b, g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s)) ∧
        lengthOf S (Min / f (T, x b)) = lengthOf S (Min / f (T, x a)) *
          Real.exp (-∫ s in a..b, g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s)))) ∧
    -- (ii) the law each observer writes, on the surface
    (∀ (x : E) (abar : ℝ), 0 < f (T, x) → abar * R ^ 2 = S.G * Min / f (T, x) →
      lengthOf S (Min / f (T, x)) / R = 2 * abar * R / S.c ^ 2) ∧
    -- (iii) one condition on a finite value of the integral between the observer and the surface
    (0 < Min → ∀ p x : E, 0 < f (T, p) → 0 < f (T, x) →
      (R ≤ lengthOf S (Min / f (T, p)) ↔
        Real.log (f (T, p)) - Real.log (f (T, x)) ≤ Real.log (lengthOf S (Min / f (T, x)) / R))) ∧
    -- (iv) the same clock rate, the same condition; different clock rates, no shared surface
    (∀ p q : E, f (T, p) = f (T, q) →
      (R ≤ lengthOf S (Min / f (T, p)) ↔ R ≤ lengthOf S (Min / f (T, q)))) ∧
    (Min ≠ 0 → ∀ p q : E, R = lengthOf S (Min / f (T, p)) → R = lengthOf S (Min / f (T, q)) →
      f (T, p) = f (T, q)) ∧
    -- (v) the deeper observer's set holds the other's
    (0 ≤ Min → ∀ p q : E, 0 < f (T, q) → f (T, q) ≤ f (T, p) →
      R ≤ lengthOf S (Min / f (T, p)) → R ≤ lengthOf S (Min / f (T, q))) ∧
    -- (vi) the observer at infinite distance; and one observer's unit laid over the radius
    (∀ a : E, f (T, a) = 1 → (R ≤ lengthOf S (Min / f (T, a)) ↔ R ≤ 2 * S.G * Min / S.c ^ 2)) ∧
    (∀ p : E, 0 < f (T, p) →
      (R / f (T, p) ≤ lengthOf S (Min / f (T, p)) ↔ R ≤ 2 * S.G * Min / S.c ^ 2)) := by
  have hG := S.hG
  have hc := S.hc
  have hc2 : 0 < S.c ^ 2 := by positivity
  have hΛ : ∀ y : ℝ, lengthOf S (Min / y) = 2 * S.G * Min / (S.c ^ 2 * y) := by
    intro y
    unfold lengthOf
    rw [mul_div_assoc', div_div, mul_comm y]
  have hi : ∀ p x : E, 0 < f (T, p) → 0 < f (T, x) →
      lengthOf S (Min / f (T, p)) =
        lengthOf S (Min / f (T, x)) * Real.exp (-(Real.log (f (T, p)) - Real.log (f (T, x)))) := by
    intro p x hp hx
    have e : Real.exp (-(Real.log (f (T, p)) - Real.log (f (T, x)))) = f (T, x) / f (T, p) := by
      rw [neg_sub, ← Real.log_div hx.ne' hp.ne', Real.exp_log (div_pos hx hp)]
    rw [e, hΛ, hΛ]
    field_simp
  refine ⟨hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (i) along a path, with CB-L1
    intro g x x' a b hx hstep hpos hk
    have hpa := hpos a Set.left_mem_uIcc
    have hpb := hpos b Set.right_mem_uIcc
    have hcons : ∀ r ∈ ({(T, x a), (T, x b)} : Set (ℝ × E)), f r * (S.M / f r) = S.M := by
      intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl <;> field_simp
    have hL := length_between_observers S f (fun r => S.M / f r) g {(T, x a), (T, x b)} hcons T
      x x' a b (by simp) (by simp) hx hstep hpos hk
    have hW := hL.2.2.2.2.2.2.1
    refine ⟨hW.symm, ?_⟩
    rw [hi (x b) (x a) hpb hpa, hW]
  · -- (ii)
    intro x abar hx hlaw
    rw [hΛ]
    have h' : S.G * Min = abar * R ^ 2 * f (T, x) := by
      rw [hlaw]
      field_simp
    rw [show 2 * S.G * Min = 2 * (S.G * Min) by ring, h']
    field_simp
  · -- (iii)
    intro hM p x hp hx
    have hΛx : 0 < lengthOf S (Min / f (T, x)) := by rw [hΛ]; positivity
    rw [hi p x hp hx, Real.le_log_iff_exp_le (div_pos hΛx hR), le_div_iff₀ hR, Real.exp_neg,
      le_mul_inv_iff₀ (Real.exp_pos _), mul_comm]
  · -- (iv) the same clock rate
    intro p q hpq
    rw [hpq]
  · -- (iv) no shared surface
    intro hM p q hp hq
    have hfp : f (T, p) ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hp
      unfold lengthOf at hp
      simp at hp
      linarith
    have hfq : f (T, q) ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hq
      unfold lengthOf at hq
      simp at hq
      linarith
    have heq : lengthOf S (Min / f (T, p)) = lengthOf S (Min / f (T, q)) := hp.symm.trans hq
    rw [hΛ, hΛ] at heq
    have h2 : 2 * S.G * Min ≠ 0 := by positivity
    field_simp at heq
    exact heq.symm
  · -- (v)
    intro hM p q hq hqp h
    have hp : 0 < f (T, p) := lt_of_lt_of_le hq hqp
    refine h.trans ?_
    rw [hΛ, hΛ]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hqp hc2.le
  · -- (vi) at infinite distance
    intro a ha
    rw [ha, div_one]
    rfl
  · -- (vi) one unit over the radius
    intro p hp
    rw [hΛ, div_le_div_iff₀ hp (by positivity)]
    constructor
    · intro h
      have : R * S.c ^ 2 * f (T, p) ≤ 2 * S.G * Min * f (T, p) := by nlinarith
      have h3 := le_of_mul_le_mul_right this hp
      rw [le_div_iff₀ hc2]
      linarith
    · intro h
      rw [le_div_iff₀ hc2] at h
      nlinarith

/-- **On the own-length surface: the equality case** (REV-10, R10-24; added by LEAN-6E,
3 December 2026). For every real normed space `E` of places, every setting `S`, every clock rate
`f` on moments and places, every moment `T`, every amount `𝓜_in` inside the clock surface (a real
number in A's units), every area radius `R > 0` (`hR`, mathematics) and every observer at `p` with
`f_P > 0` (`hp`, mathematics), with `m_P = 𝓜_in/f_P` the amount it reads inside (DEFINITION, A3.2,
A3 item 3) and `Λ_P = 2G·m_P/C²` (`lengthOf`, DEFINITION):

* `R = Λ_P` exactly when `2·G·m_P/(C²·R) = 1`;
* for every `ā_P` with `ā_P·R² = G·m_P` (the observer's own law on the clock surface, in its own
  units: law (T), DERIVED in LAW_DERIVATION D0-S from H-P, HINT, and D12, OBSERVED; a hypothesis
  here): `R = Λ_P` exactly when `2·ā_P·R/C² = 1`;
* for `𝓜_in > 0` and every place `x` with `f_x > 0`: `R = Λ_P` exactly when
  `ln f_P − ln f_x = ln(Λ_x/R)` (the equality case of conjunct (iii) of
  `own_length_surface_of_every_observer`, which is called).

It places nothing where a clock rate reaches zero, and its reading as the observer's causal
boundary is the author's HINT, as `own_length_surface_of_every_observer` says; it is not made
here. Class (G3): every space of places, every moment, every clock rate, every amount inside, every
area radius, every observer; no body, centre, chosen clock, power or value; the numerals `2` and
`1` are the mathematics' own (the `2` of `Λ = 2G·m/C²`; `= 1` is the equality itself).
There is no difference between inside and outside L: no hypothesis or conclusion names `L`. -/
theorem own_length_surface_equality {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Setting) (f : ℝ × E → ℝ) (T Min R : ℝ) (hR : 0 < R)
    (p : E) (hp : 0 < f (T, p)) :
    (R = lengthOf S (Min / f (T, p)) ↔ 2 * S.G * (Min / f (T, p)) / (S.c ^ 2 * R) = 1) ∧
      (∀ aP : ℝ, aP * R ^ 2 = S.G * (Min / f (T, p)) →
        (R = lengthOf S (Min / f (T, p)) ↔ 2 * aP * R / S.c ^ 2 = 1)) ∧
      (0 < Min → ∀ x : E, 0 < f (T, x) →
        (R = lengthOf S (Min / f (T, p)) ↔
          Real.log (f (T, p)) - Real.log (f (T, x)) =
            Real.log (lengthOf S (Min / f (T, x)) / R))) := by
  have hc2 : 0 < S.c ^ 2 := by have := S.hc; positivity
  have hRne := hR.ne'
  have h1 : R = lengthOf S (Min / f (T, p)) ↔
      2 * S.G * (Min / f (T, p)) / (S.c ^ 2 * R) = 1 := by
    unfold lengthOf
    rw [div_eq_one_iff_eq (mul_ne_zero hc2.ne' hRne), eq_div_iff hc2.ne']
    constructor <;> intro h <;> linarith
  refine ⟨h1, fun aP haP => ?_, fun hM x hx => ?_⟩
  · have e : 2 * S.G * (Min / f (T, p)) / (S.c ^ 2 * R) = 2 * aP * R / S.c ^ 2 := by
      rw [mul_assoc 2 S.G, ← haP]
      field_simp
    rw [h1, e]
  · have hΛx : 0 < lengthOf S (Min / f (T, x)) := by
      unfold lengthOf; have := S.hG; positivity
    have hΛp : 0 < lengthOf S (Min / f (T, p)) := by
      unfold lengthOf; have := S.hG; positivity
    have hi := (own_length_surface_of_every_observer S f T Min R hR).1 p x hp hx
    have hex : Real.exp (-(Real.log (f (T, p)) - Real.log (f (T, x)))) =
        f (T, x) / f (T, p) := by
      rw [neg_sub, ← Real.log_div hx.ne' hp.ne', Real.exp_log (div_pos hx hp)]
    constructor
    · intro hReq
      rw [hReq, hi, hex, ← Real.log_div hp.ne' hx.ne']
      congr 1
      field_simp
    · intro hW
      have h2 : f (T, p) / f (T, x) = lengthOf S (Min / f (T, x)) / R := by
        rw [← Real.log_div hp.ne' hx.ne'] at hW
        exact Real.log_injOn_pos (div_pos hp hx) (div_pos hΛx hR) hW
      have hΛx0 := hΛx.ne'
      have hR' : R = lengthOf S (Min / f (T, x)) / (f (T, p) / f (T, x)) := by
        rw [h2]
        field_simp
      rw [hi, hex, hR']
      have := hp.ne'
      have := hx.ne'
      field_simp

end Proofs.General.CausalBoundary

/-! ## The axioms of every theorem -/

#print axioms Proofs.General.CausalBoundary.lengthOf_mul_and_eq_L_iff
#print axioms Proofs.General.CausalBoundary.lengthOf_between
#print axioms Proofs.General.CausalBoundary.length_between_observers
#print axioms Proofs.General.CausalBoundary.registration_edge_of_every_observer
#print axioms Proofs.General.CausalBoundary.own_length_surface_of_every_observer
#print axioms Proofs.General.CausalBoundary.own_length_surface_equality

/-! ## Added 4 December 2026: what an observer receives from a place, and every test by a limiting value (Document 6, 3.6 (a))

Added at the end of the file, so that no line above moves. The claim: `what_an_observer_receives`.
The physics proof is `BOUNDARY_DERIVATION.md`, Parts B and C (D4 to D7). Which of Einstein's
objects it tests: none of his equations; the premise of general relativity it bears on is the
merge, one surface for every observer.
-/

namespace Proofs.General.CausalBoundary

/-- **What an observer receives from a place is a condition on the integral of f · dr between them;
a condition at a finite value moves one-for-one between observers, and a test by a limiting value is
the same surface for every observer.**

For every space `E` of places (any number of distance coordinates), every clock rate `f` at one
moment and every `C`. Write `W(P, x) = ln(f_P/f_x)`: along every path from `x` to `P` at that moment
with the clock step, a positive clock rate and a continuous integrand, it is the integral of
f · dr divided by `C²` (`fdr_integral_eq_log_ratio`, `Proofs\General\Clock.lean`; in this file, the
conjunct `∫ = ln f_Q − ln f_P` of `length_between_observers`; and `what_an_observer_receives_along_paths`
below), so the share
`s = f_x/f_P = exp(−W)`. An energy, an amount or a frequency that the observer on the platform at `x`
reads enters `P`'s units times `s`, a duration times `1/s` (DERIVED: BRIDGE_PROOF B4 to B6, from A3.2
and own units; `bridge_between_two_places`, `Proofs\General\Scale.lean`); so every condition of `P`
built from what it receives is a condition on `W(P, x)` with the own readings of what is sent (the
same for every observer: own units, DEFINITION; BOUNDARY_DERIVATION D4). Neither the conversion nor
that reading is a conjunct of this statement: it carries what follows for `W`. Then:

* (i) for all places `p`, `q`, `x` with positive clock rates: `W(Q, x) = W(P, x) − W(P, q)`; for
  every value `κ`, `W(Q, x) ≥ κ` exactly when `W(P, x) ≥ κ + W(P, q)`: `Q`'s condition is `P`'s
  moved by the integral between them; and the surfaces `W(P, x) = κ` and `W(Q, x) = κ` share a place
  only if `f_P = f_Q`: observers between whom a net force is needed (`W(P, q) ≠ 0`, that is
  `f_P ≠ f_Q`: `same_clock_iff_fdr_integral_zero`) have surfaces at a finite value
  with no place in common;
* (ii) along every chain of places `p₀, …, p_N` the moves add,
  `W(p₀, p_N) = Σ_k ln(f_{p_k}/f_{p_{k+1}})` (the transitive argument, made explicit: the indices
  only label the chain);
* (iii) a test by a limiting value is the same for every observer: for every two observers on
  platforms and every way `x_i` of going among places (every filter), the share `s` tends to zero
  for `P` exactly when it does for `Q`, and `W` grows without bound for `P` exactly when it does for
  `Q` (dividing by a finite clock rate that is not zero moves no zero);
* (iv) along every free path (`γ·f` the same at each of its points, `γ ≥ 1` there), the energy
  factor in A's units at its start, `γ_x·f_x`, is at least every clock rate met on it: a body reaches
  `P` from `x` along a free path only if `γ_x·f_x ≥ m*`, with `m* ≥ f_P` the least, over the free
  paths, of the largest clock rate met (the step from the bound along one path to `m*` is the
  reading: the bound holds on the path the body takes, and `m*` is at most the largest clock rate
  met there);
* (v) every speed `v` read at `x` with `γ_x·f_x ≥ m* ≥ f_P` and `v² = C²(1 − 1/γ_x²)` has
  `v² ≥ C²(1 − (f_x/m*)²) ≥ C²(1 − (f_x/f_P)²) = C²(1 − e^(−2W))`, and `v² < C²` wherever
  `f_x > 0`: at every place where `W` is finite the escape speed is below `C`, and its bound
  `C²(1 − e^(−2W))` reaches `C²` only as `W` grows without bound.

Hypotheses, with their labels: positive clock rates (the places where observers can be on
platforms); in (iv), that a free path joins the places and keeps `γ·f` (`free_amount_constant_from_conservation`,
DERIVED from A3.1 and A3.2 for an arrangement every part of which is still, its class; in an
arrangement that changes in time the entry changes along the path by its exchange with the entries
that change, STUB-AT-ONCE-5, and there `γ·f` the same along the path is a HYPOTHESIS; that such a path
exists is a HYPOTHESIS, not on file) with `γ ≥ 1`
(special relativity at a place: IMPORT, reduced); in (v), `v² = C²(1 − 1/γ²)` (special relativity at
a place: IMPORT, reduced). Class (G3): every space of places, every clock rate, every observer on a
platform, every place, every chain, every free path; no body, centre, number of bodies, chosen clock,
power or special place. GENERAL.

The premise of general relativity it bears on: the merge, one surface for every observer. The
mathematics gives: a condition at a finite value of the integral is a different surface for each
pair of observers between whom a net force is needed ((i)); of the conditions on `W`, only a test
by a limiting value is the same for every observer ((i), (iii)), and such a test names no finite
value of `W` ((v), for the escape speed; the other tests of Document 6, 3.6 (a): the share, the work
to bring a body up and the carrier's speed, `limiting_tests_of_W`; the time light takes, a statement
about rays, is not stated in Lean); a surface fixed by the arrangement alone, such as where a ray runs
along a surface of equal clock rate, is the same for every observer too and is not a condition on
`W` (CHECK-BOUNDARY, settle 2 (ii)). Which of
Einstein's objects it tests: none of his equations.

A caller that uses a conjunct other than (iii) names the universe of `ι`, for example
`what_an_observer_receives.{u, 0}`: only (iii) fixes it.

Gate: G1 Document 6, 3.6 (a); G2 `registration_edge_of_every_observer` carries the registration
edge only, `own_length_surface_of_every_observer` the own-length surface only; no theorem states the
shift, the limiting tests and the escape bound for every observer; G3 GENERAL; G4 pass; G5 pass; G6 it
weakens nothing on file; G7 needed: without it 3.6 (a) of Document 6 has no Lean statement; G8 N
(one new general proof); G9 its physics proof is `BOUNDARY_DERIVATION.md`, Parts B and C, no new
physics proof. -/
theorem what_an_observer_receives {E : Type*} (f : E → ℝ) (C : ℝ) :
    -- (i) the shift between observers, and the surfaces at a finite value
    (∀ p q x : E, 0 < f p → 0 < f q → 0 < f x →
      Real.log (f q / f x) = Real.log (f p / f x) - Real.log (f p / f q) ∧
      (∀ κ : ℝ, κ ≤ Real.log (f q / f x) ↔ κ + Real.log (f p / f q) ≤ Real.log (f p / f x)) ∧
      (∀ κ : ℝ, Real.log (f p / f x) = κ → Real.log (f q / f x) = κ → f p = f q)) ∧
    -- (ii) along every chain of places the shifts add
    (∀ (N : ℕ) (p : ℕ → E), (∀ k, 0 < f (p k)) →
      Real.log (f (p 0) / f (p N)) = ∑ k ∈ Finset.range N, Real.log (f (p k) / f (p (k + 1)))) ∧
    -- (iii) a test by a limiting value is the same for every observer
    (∀ p q : E, 0 < f p → 0 < f q → ∀ {ι : Type*} (l : Filter ι) (x : ι → E),
      (∀ i, 0 < f (x i)) →
      (Tendsto (fun i => f (x i) / f p) l (𝓝 0) ↔ Tendsto (fun i => f (x i) / f q) l (𝓝 0)) ∧
      (Tendsto (fun i => Real.log (f p / f (x i))) l atTop ↔
        Tendsto (fun i => Real.log (f q / f (x i))) l atTop)) ∧
    -- (iv) along every free path the energy factor in A's units bounds every clock rate met
    (∀ (c : ℝ → E) (γ : ℝ → ℝ) (a b : ℝ), (∀ t ∈ Set.uIcc a b, 1 ≤ γ t) →
      (∀ t ∈ Set.uIcc a b, γ t * f (c t) = γ a * f (c a)) →
      ∀ t ∈ Set.uIcc a b, 0 < f (c t) → f (c t) ≤ γ a * f (c a)) ∧
    -- (v) the escape speed
    (∀ fx fP m γx v2 : ℝ, 0 < fx → 0 < fP → fP ≤ m → m ≤ γx * fx →
      v2 = C ^ 2 * (1 - 1 / γx ^ 2) →
      C ^ 2 * (1 - (fx / m) ^ 2) ≤ v2 ∧
      C ^ 2 * (1 - (fx / fP) ^ 2) ≤ C ^ 2 * (1 - (fx / m) ^ 2) ∧
      (C ≠ 0 → v2 < C ^ 2)) := by
  refine ⟨fun p q x hp hq hx => ?_, fun N p hp => ?_, fun p q hp hq ι l x hx => ?_,
    fun c γ a b hγ hc t ht hft => ?_, fun fx fP m γx v2 hfx hfP hm hγx hv => ?_⟩
  · have e : Real.log (f q / f x) = Real.log (f p / f x) - Real.log (f p / f q) := by
      rw [Real.log_div hq.ne' hx.ne', Real.log_div hp.ne' hx.ne', Real.log_div hp.ne' hq.ne']
      ring
    refine ⟨e, fun κ => ?_, fun κ h1 h2 => ?_⟩
    · rw [e]; constructor <;> intro h <;> linarith
    · have h3 : Real.log (f p / f q) = 0 := by linarith
      rcases Real.log_eq_zero.1 h3 with h | h | h
      · rw [div_eq_zero_iff] at h; rcases h with h | h <;> linarith
      · field_simp at h; linarith
      · have : 0 < f p / f q := div_pos hp hq
        linarith
  · induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, Real.log_div (hp 0).ne' (hp n).ne',
        Real.log_div (hp n).ne' (hp (n + 1)).ne', Real.log_div (hp 0).ne' (hp (n + 1)).ne']
      ring
  · have e1 : (fun i => f (x i) / f q) = fun i => (f p / f q) * (f (x i) / f p) := by
      funext i; field_simp
    have e2 : (fun i => Real.log (f q / f (x i))) =
        fun i => Real.log (f p / f (x i)) + Real.log (f q / f p) := by
      funext i
      rw [Real.log_div hq.ne' (hx i).ne', Real.log_div hp.ne' (hx i).ne',
        Real.log_div hq.ne' hp.ne']
      ring
    have hk : 0 < f p / f q := div_pos hp hq
    refine ⟨?_, ?_⟩
    · rw [e1]
      constructor
      · intro h
        simpa using h.const_mul (f p / f q)
      · intro h
        have := h.const_mul (f p / f q)⁻¹
        simp only [mul_zero] at this
        refine this.congr fun i => ?_
        field_simp
    · rw [e2]
      constructor
      · intro h
        exact tendsto_atTop_add_const_right _ _ h
      · intro h
        have := tendsto_atTop_add_const_right _ (-Real.log (f q / f p)) h
        simpa using this
  · have h1 := hc t ht
    have h2 := hγ t ht
    nlinarith
  · have hγ1 : 0 < γx := by
      by_contra hneg
      have hle := not_lt.1 hneg
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hle hfx.le]
    have hm0 : 0 < m := lt_of_lt_of_le hfP hm
    have hk1 : fx / m ≤ fx / fP := div_le_div_of_nonneg_left hfx.le hfP hm
    have hk0 : 0 ≤ fx / m := div_nonneg hfx.le hm0.le
    have hγm : 1 / γx ≤ fx / m := by
      rw [div_le_div_iff₀ hγ1 hm0]; linarith
    have hγ0 : 0 < 1 / γx := by positivity
    refine ⟨?_, ?_, fun hC => ?_⟩
    · rw [hv]
      have : (1 / γx) ^ 2 ≤ (fx / m) ^ 2 := pow_le_pow_left₀ hγ0.le hγm 2
      have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
      rw [one_div, ← inv_pow] at *
      nlinarith [mul_le_mul_of_nonneg_left this hC2]
    · have : (fx / m) ^ 2 ≤ (fx / fP) ^ 2 := pow_le_pow_left₀ hk0 hk1 2
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg C)]
    · rw [hv]
      have hC2 : 0 < C ^ 2 := by positivity
      have : 0 < 1 / γx ^ 2 := by positivity
      nlinarith

/-- **`W(P, x)` of `what_an_observer_receives` is the integral of f · dr along every path from `x` to
`P`.** For every real normed space of places, every clock rate `f` at one moment, every `g` with the
clock step `∇f = g/C²` at the places of a path from `x a` (the place `x`) to `x b` (the observer
`P`), a positive clock rate there and a continuous integrand: `ln(f_P/f_x) = ∫ g(x′)/(C² f)`, and the
share `f_x/f_P = exp(−∫ g(x′)/(C² f))`. Through `clock_ratio_eq_fdr_integral`
(`Proofs\FieldEquations\SameClock.lean`).

Hypotheses, with their labels: `hstep`, the clock step, DERIVED (`clockStep_from_conservation`);
`hx`, `hpos`, `hk`: mathematics (the path, the places where observers can be on platforms, the
integrand). Class (G3): every space of places, every clock rate, every path; no body, centre,
number of bodies, chosen clock, power or special place. GENERAL. Which of Einstein's objects it
tests: none of his equations; the premise it bears on is that of `what_an_observer_receives`.
Gate: G1 Document 6, 3.6 (a) (`W` as the integral of f · dr); G2 `fdr_integral_eq_log_ratio` is in a
file this one does not import, and `length_between_observers` carries the form with the logarithm
of `f_Q/f_P` only; G3 GENERAL; G4 pass; G5 pass; G6 it weakens nothing on file; G7 needed for the
reading of `W` in `what_an_observer_receives`; G8 one step. -/
theorem what_an_observer_receives_along_paths {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (C : ℝ) (f : E → ℝ) (g : E → E →L[ℝ] ℝ) (x x' : ℝ → E) (a b : ℝ)
    (hx : ∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s)
    (hstep : ∀ s ∈ Set.uIcc a b, HasFDerivAt f ((1 / C ^ 2) • g (x s)) (x s))
    (hpos : ∀ s ∈ Set.uIcc a b, 0 < f (x s))
    (hk : ContinuousOn (fun s => g (x s) (x' s) / (C ^ 2 * f (x s))) (Set.uIcc a b)) :
    Real.log (f (x b) / f (x a)) = ∫ s in a..b, g (x s) (x' s) / (C ^ 2 * f (x s)) ∧
      f (x a) / f (x b) = Real.exp (-∫ s in a..b, g (x s) (x' s) / (C ^ 2 * f (x s))) := by
  have hstep' : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun s => f (x s)) (g (x s) (x' s) / C ^ 2) s := by
    intro s hs
    have h := (hstep s hs).comp_hasDerivAt s (hx s hs)
    rw [smul_apply, smul_eq_mul] at h
    exact h.congr_deriv (by ring)
  have hlog := Proofs.FieldEquations.clock_ratio_eq_fdr_integral (fun s => f (x s))
    (fun s => g (x s) (x' s)) C a b hstep' hpos hk
  refine ⟨hlog, ?_⟩
  have hb := hpos b Set.right_mem_uIcc
  have ha := hpos a Set.left_mem_uIcc
  rw [← hlog, ← Real.exp_log (div_pos ha hb), ← Real.log_inv, inv_div]

/-- **The share, the work to bring a body up and the carrier's speed each reach their limiting value
exactly where `W` grows without bound, along every way of going, and none reaches it at a finite
`W`.** For every `C ≠ 0`, every rest amount `μ > 0` and every filter: `e^(−W) → 0`,
`μC²(1 − e^(−W)) → μC²` and `C²(1 − e^(−2W)) → C²` each hold exactly when `W → ∞`; and at every
real `W`: `e^(−W) > 0`, `μC²(1 − e^(−W)) < μC²`, `C²(1 − e^(−2W)) < C²` (Document 6, 3.6 (a);
BOUNDARY_DERIVATION D7). Mathematics.

Its readings, each a conjunct's: the share `e^(−W)`, DERIVED (BRIDGE_PROOF B4 to B6, A3.2); the work
`μC²(1 − e^(−W))` in `P`'s units, A3.2; the carrier's speed squared `C²(1 − e^(−2W))`, special
relativity at a place, IMPORT, reduced (BOUNDARY_DERIVATION D7, CHECK-BOUNDARY cb2). Class (G3):
every `W`, every way of going (every filter), every rest amount. GENERAL. Which of Einstein's objects
it tests: none of his equations. The premise of general relativity it bears on: the merge, one
surface for every observer; a test by a limiting value names no finite value of the integral of
f · dr, so it is the same for every observer (with `what_an_observer_receives`, (i) and (iii)).
Gate: G1 Document 6, 3.6 (a); G2 not on file (`what_an_observer_receives` (v) carries the escape
speed only); G3 GENERAL; G4 pass; G5 pass; G6 it weakens nothing on file; G7 needed for the tests
of 3.6 (a) other than the escape speed; G8 one new general proof; G9 BOUNDARY_DERIVATION D7. -/
theorem limiting_tests_of_W (C μ : ℝ) (hC : C ≠ 0) (hμ : 0 < μ) {ι : Type*} (l : Filter ι)
    (W : ι → ℝ) :
    (Tendsto (fun i => Real.exp (-W i)) l (𝓝 0) ↔ Tendsto W l atTop) ∧
    (Tendsto (fun i => μ * C ^ 2 * (1 - Real.exp (-W i))) l (𝓝 (μ * C ^ 2)) ↔
      Tendsto W l atTop) ∧
    (Tendsto (fun i => C ^ 2 * (1 - Real.exp (-2 * W i))) l (𝓝 (C ^ 2)) ↔
      Tendsto W l atTop) ∧
    (∀ w : ℝ, 0 < Real.exp (-w) ∧ μ * C ^ 2 * (1 - Real.exp (-w)) < μ * C ^ 2 ∧
      C ^ 2 * (1 - Real.exp (-2 * w)) < C ^ 2) := by
  have hC2 : 0 < C ^ 2 := by positivity
  have hk : 0 < μ * C ^ 2 := mul_pos hμ hC2
  -- the share
  have share : ∀ (V : ι → ℝ), Tendsto (fun i => Real.exp (-V i)) l (𝓝 0) ↔
      Tendsto V l atTop := by
    intro V
    rw [Real.tendsto_exp_comp_nhds_zero, tendsto_neg_atBot_iff]
  -- an affine map `e ↦ k(1 − e)` with `k ≠ 0` sends `0` to `k` and back
  have affine : ∀ (k : ℝ), k ≠ 0 → ∀ (e : ι → ℝ),
      Tendsto (fun i => k * (1 - e i)) l (𝓝 k) ↔ Tendsto e l (𝓝 0) := by
    intro k hk0 e
    constructor
    · intro h
      have h2 := (h.const_mul k⁻¹).const_sub 1
      have e1 : (fun i => 1 - k⁻¹ * (k * (1 - e i))) = e := by
        funext i; field_simp; ring
      rw [e1] at h2
      simpa [inv_mul_cancel₀ hk0] using h2
    · intro h
      have h2 := (h.const_sub 1).const_mul k
      simpa using h2
  refine ⟨share W, ?_, ?_, fun w => ⟨Real.exp_pos _, ?_, ?_⟩⟩
  · rw [affine _ hk.ne', share]
  · rw [affine _ hC2.ne']
    have e2 : (fun i => Real.exp (-2 * W i)) = fun i => Real.exp (-(2 * W i)) := by
      funext i; ring_nf
    rw [e2, share, tendsto_const_mul_atTop_of_pos two_pos]
  · have := Real.exp_pos (-w); nlinarith
  · have := Real.exp_pos (-2 * w); nlinarith

/-- **The share test by the limiting value zero is the same for every two observers whose clock
rates are not zero, along every way of going, with no hypothesis on the clock rates of the places
passed** (the first part of conjunct (iii) of `what_an_observer_receives`, stronger: it is D6 as
BOUNDARY_DERIVATION states it, "whose clock rate is finite and not zero"). For every type of places,
every clock rate `f`, every two places `p`, `q` with `f_p ≠ 0`, `f_q ≠ 0`, every filter and every
family `x_i` of places: `f(x_i)/f_p → 0` exactly when `f(x_i)/f_q → 0`. Mathematics (dividing by a
finite clock rate that is not zero moves no zero). It carries its own universe of `ι`.

Class (G3): every type of places, every clock rate, every two observers, every way of going.
GENERAL. Which of Einstein's objects it tests: none of his equations. The premise of general
relativity it bears on: the merge; a test by the limiting value of the share is the same set for
every observer whose clock rate is not zero. Gate: G1 Document 6, 3.6 (a); G2 conjunct (iii) of
`what_an_observer_receives` asks positive clock rates at the places passed; G3 GENERAL; G4 pass; G5
pass; G6 stronger than (iii)'s first part; G7 needed for D6 at its derivation's strength; G8 one
step. -/
theorem share_limit_same {E : Type*} (f : E → ℝ) (p q : E) (hp : f p ≠ 0) (hq : f q ≠ 0)
    {ι : Type*} (l : Filter ι) (x : ι → E) :
    Tendsto (fun i => f (x i) / f p) l (𝓝 0) ↔ Tendsto (fun i => f (x i) / f q) l (𝓝 0) := by
  have e1 : (fun i => f (x i) / f q) = fun i => (f p / f q) * (f (x i) / f p) := by
    funext i; field_simp
  rw [e1]
  constructor
  · intro h
    simpa using h.const_mul (f p / f q)
  · intro h
    have := h.const_mul (f p / f q)⁻¹
    simp only [mul_zero] at this
    refine this.congr fun i => ?_
    field_simp

end Proofs.General.CausalBoundary

#print axioms Proofs.General.CausalBoundary.what_an_observer_receives
#print axioms Proofs.General.CausalBoundary.what_an_observer_receives_along_paths
#print axioms Proofs.General.CausalBoundary.limiting_tests_of_W
#print axioms Proofs.General.CausalBoundary.share_limit_same
