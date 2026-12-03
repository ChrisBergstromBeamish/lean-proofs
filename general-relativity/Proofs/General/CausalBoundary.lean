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
the clock step holds, with `W` the integral of f · dr along the path from `P` to `Q`:

* `f_Q / f_P = exp(W)` (SameClock:47, with the derivative of the clock rate taken along the path);
* the length `Λ = 2G·m/C²` of the amount of energy `m = 𝓜/f` that each observer's law holds
  satisfies `Λ_Q = Λ_P · exp(−W)`;
* `f_P · Λ_P = f_Q · Λ_Q = L`, with `L = 2G𝓜/C²`;
* at every moment and place of the set `D` on which conservation holds, `Λ = L` exactly where
  `f = 1`;
* the amounts each observer reads: `m_Q = m_P · exp(−W)`;
* `W = ln f_Q − ln f_P`: so `W` depends only on the ends, and is the same along every path with
  the same ends that meets the hypotheses;
* at every moment and place of `D`, `Λ = L / f`.

The sign, derived here and not copied: `W` runs from `P` to `Q`, so `f_Q = f_P · exp(W)`, and
`Λ = 2G𝓜/(C² f)` gives `Λ_Q = Λ_P · f_P / f_Q = Λ_P · exp(−W)`. The audit AUDIT-6-C writes
`W_T(P, x_Q)` for the integral from `Q` to `P`, which is `−W`; with that convention the same result
reads `Λ_Q = Λ_P · exp(W_T(P, x_Q))`. The two forms are one statement.

**It converts a length between observers; it places nothing.** No statement here says where the
length `Λ` lies, which places it bounds, or what any observer observes. Where the causal boundary
lies is result 6.6 (CB-L3), which waits for the field equations of 6.5.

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
  reading as the size of an observer's causal boundary is not made here; on file that reading is
  UNTRACED (AUDIT-6-C, row 1: from paper 1, not a source). What the causal boundary is, is result
  6.6.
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

* Where the length `Λ` lies, and what the causal boundary is: result 6.6 (CB-L3), which needs the
  condition on a finite value of the integral of f · dr that 6.5 gives.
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
as the size of an observer's causal boundary is not made here; on file that reading is UNTRACED
(AUDIT-6-C, row 1: from paper 1, not a source). What the causal boundary is, is result 6.6. -/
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
there and the integrand is continuous (mathematics), then, with `W = ∫ₐᵇ g(x′)/(C² f) ds` the
integral of f · dr from `P` to `Q`:

* `f_Q / f_P = exp(W)`;
* `Λ_Q = Λ_P · exp(−W)`, where `Λ = 2G·m/C²` is the length of the amount `m` each observer's law
  holds;
* `f_P · Λ_P = L` and `f_Q · Λ_Q = L`, with `L = 2G𝓜/C²`;
* at every moment and place of `D`, `Λ = L` exactly when `f = 1`;
* the amounts read: `m_Q = m_P · exp(−W)`;
* `W = ln f_Q − ln f_P`, so `W` depends only on the ends of the path: every path with the same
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

end Proofs.General.CausalBoundary

/-! ## The axioms of every theorem -/

#print axioms Proofs.General.CausalBoundary.lengthOf_mul_and_eq_L_iff
#print axioms Proofs.General.CausalBoundary.lengthOf_between
#print axioms Proofs.General.CausalBoundary.length_between_observers
