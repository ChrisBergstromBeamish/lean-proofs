import Mathlib
import Proofs.FieldEquations.OneBody

/-!
# Two clocks run at the same rate only where the integral of f · dr between them is zero

Module `Proofs.FieldEquations.SameClock` (3 December 2026). Imports Mathlib and
`Proofs.FieldEquations.OneBody`.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The author (3 December 2026): "N=1 ONLY in the special case at infinity or where there is a path of
f dot dr where the integral is zero".

What is stated. With the clock step `f' = g / c²` on the path between two places `a` and `b`
(DERIVED from A3.1 and A3.2, `clockStep_from_conservation`, `Proofs\General\Clock.lean`, with
`g = f·w`, `w` the work per unit rest amount that the observer on the platform reads; no ruler
enters):

* `clock_ratio_eq_fdr_integral`: `ln (f b / f a)` is the integral of f · dr along the path,
  `∫ g / (c² f) dr`, which with `g = f·w` is `∫ w dr / c²` (the reading `∫ g dℓ / c²` with
  `dℓ = dr / f` is the ruler condition, not derived and not needed by any statement here);
* `same_clock_iff_fdr_integral_zero`: the two clocks run at the same rate exactly when that
  integral is zero.

Both are instances of OB-2, `log_ratio_eq_integral` (`OneBody.lean`).

Premises: the clock step (DERIVED from A3.1 and A3.2, `clockStep_from_conservation`; no ruler is
needed); a positive clock rate on the path; the integrand continuous on the path. Nothing of
general relativity is a premise.

What the module does not show: the limit at infinite distance. For the clocks of the laws that hold
`𝓜/Nⁿ`, the clock rate is below 1 at every place of its region; 1 is its limit as `r → ∞`
(`powClock_lt_one` in `Proofs/GRConservationLong.lean`; `powClock_admissible` in
`Proofs/HiddenStaticConstant/CountPower.lean`).
-/

open Real

namespace Proofs.FieldEquations

/-- With the clock step `f' = g / c²`, `f > 0` and `g / (c² f)` continuous on the path from `a` to
`b`: `ln (f b / f a) = ∫ g / (c² f) dr`, the integral of f · dr; with `g = f·w` (the clock step
DERIVED from A3.1 and A3.2, `clockStep_from_conservation`) the integrand is `w/c²`. The reading
`∫ g dℓ / c²`, `dℓ = dr / f`, is the ruler condition, not derived and not used. -/
theorem clock_ratio_eq_fdr_integral (f g : ℝ → ℝ) (c a b : ℝ)
    (hstep : ∀ s ∈ Set.uIcc a b, HasDerivAt f (g s / c ^ 2) s)
    (hpos : ∀ s ∈ Set.uIcc a b, 0 < f s)
    (hk : ContinuousOn (fun s => g s / (c ^ 2 * f s)) (Set.uIcc a b)) :
    Real.log (f b / f a) = ∫ s in a..b, g s / (c ^ 2 * f s) := by
  refine log_ratio_eq_integral f (fun s => g s / (c ^ 2 * f s)) a b ?_ hpos hk
  intro s hs
  have h := hstep s hs
  have hf := (hpos s hs).ne'
  have e : f s * (g s / (c ^ 2 * f s)) = g s / c ^ 2 := by
    by_cases hc : c = 0
    · simp [hc]
    · field_simp
  rw [e]
  exact h

/-- With the same three hypotheses: the clocks at `a` and `b` run at the same rate exactly when
the integral of f · dr along the path between them is zero. -/
theorem same_clock_iff_fdr_integral_zero (f g : ℝ → ℝ) (c a b : ℝ)
    (hstep : ∀ s ∈ Set.uIcc a b, HasDerivAt f (g s / c ^ 2) s)
    (hpos : ∀ s ∈ Set.uIcc a b, 0 < f s)
    (hk : ContinuousOn (fun s => g s / (c ^ 2 * f s)) (Set.uIcc a b)) :
    f a = f b ↔ ∫ s in a..b, g s / (c ^ 2 * f s) = 0 := by
  have h := clock_ratio_eq_fdr_integral f g c a b hstep hpos hk
  have ha := hpos a Set.left_mem_uIcc
  have hb := hpos b Set.right_mem_uIcc
  rw [← h]
  constructor
  · intro e
    rw [e, div_self hb.ne', Real.log_one]
  · intro e
    have hq : 0 < f b / f a := div_pos hb ha
    have h1 : f b / f a = 1 := by
      have := Real.exp_log hq
      rw [e, Real.exp_zero] at this
      exact this.symm
    exact ((div_eq_one_iff_eq ha.ne').mp h1).symm


/-! ## Added after the review REV-6: the clock at infinite distance -/

section AtInfiniteDistance

open Filter Topology

/-- With the clock step `f' = g / c²`, `f > 0` and `g / (c² f)` continuous from the place `a`
outward, and the clock rate tending to 1 as `r → ∞`: the integral of f · dr from `a` out to `b`
tends to `− ln f(a)` as `b → ∞`. -/
theorem tendsto_fdr_integral_atTop (f g : ℝ → ℝ) (c a : ℝ)
    (hstep : ∀ s, a ≤ s → HasDerivAt f (g s / c ^ 2) s)
    (hpos : ∀ s, a ≤ s → 0 < f s)
    (hk : ContinuousOn (fun s => g s / (c ^ 2 * f s)) (Set.Ici a))
    (hfar : Tendsto f atTop (𝓝 1)) :
    Tendsto (fun b => ∫ s in a..b, g s / (c ^ 2 * f s)) atTop (𝓝 (-Real.log (f a))) := by
  have hfa := hpos a le_rfl
  have h1 : Tendsto (fun b => Real.log (f b / f a)) atTop (𝓝 (Real.log (1 / f a))) :=
    (Real.continuousAt_log (by positivity)).tendsto.comp (hfar.div_const (f a))
  have e : Real.log (1 / f a) = -Real.log (f a) := by
    rw [one_div, Real.log_inv]
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop a] with b hb
  have hsub : Set.uIcc a b ⊆ Set.Ici a := by
    rw [Set.uIcc_of_le hb]
    exact Set.Icc_subset_Ici_self
  exact clock_ratio_eq_fdr_integral f g c a b (fun s hs => hstep s (hsub hs))
    (fun s hs => hpos s (hsub hs)) (hk.mono hsub)

/-- The author's sentence of 3 December 2026 as one theorem. With the same hypotheses: the clock
at the place `a` runs at the far observer's rate, `f(a) = 1`, exactly when the integral of f · dr
from `a` out to infinite distance is zero. -/
theorem clock_one_iff_fdr_integral_to_infinity_zero (f g : ℝ → ℝ) (c a : ℝ)
    (hstep : ∀ s, a ≤ s → HasDerivAt f (g s / c ^ 2) s)
    (hpos : ∀ s, a ≤ s → 0 < f s)
    (hk : ContinuousOn (fun s => g s / (c ^ 2 * f s)) (Set.Ici a))
    (hfar : Tendsto f atTop (𝓝 1)) :
    f a = 1 ↔ Tendsto (fun b => ∫ s in a..b, g s / (c ^ 2 * f s)) atTop (𝓝 0) := by
  have h := tendsto_fdr_integral_atTop f g c a hstep hpos hk hfar
  constructor
  · intro e
    rw [e, Real.log_one, neg_zero] at h
    exact h
  · intro h0
    have hu := tendsto_nhds_unique h h0
    have hl : Real.log (f a) = 0 := by linarith
    exact Real.eq_one_of_pos_of_log_eq_zero (hpos a le_rfl) hl

end AtInfiniteDistance

end Proofs.FieldEquations

/-! ## The axioms of every theorem -/

#print axioms Proofs.FieldEquations.clock_ratio_eq_fdr_integral
#print axioms Proofs.FieldEquations.same_clock_iff_fdr_integral_zero
#print axioms Proofs.FieldEquations.tendsto_fdr_integral_atTop
#print axioms Proofs.FieldEquations.clock_one_iff_fdr_integral_to_infinity_zero
