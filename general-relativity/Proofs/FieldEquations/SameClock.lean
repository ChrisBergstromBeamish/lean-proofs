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

What is stated. With premise 3's clock step `f' = g / c²` on the path between two places `a` and
`b` (the ruler `dℓ = dr / f` is inside it, so `d ln f = g dℓ / c²`):

* `clock_ratio_eq_fdr_integral`: `ln (f b / f a)` is the integral of f · dr along the path,
  `∫ g / (c² f) dr`, which is `∫ g dℓ / c²` on the observers' own rulers;
* `same_clock_iff_fdr_integral_zero`: the two clocks run at the same rate exactly when that
  integral is zero.

Both are instances of OB-2, `log_ratio_eq_integral` (`OneBody.lean`).

Premises: the clock step (premise 3, HINT) with its ruler; a positive clock rate on the path; the
integrand continuous on the path. Nothing of general relativity is a premise.

What the module does not show: the limit at infinite distance. For the clocks of the laws that hold
`𝓜/Nⁿ`, the clock rate is below 1 at every place of its region and tends to 1 far away
(`powClock_lt_one` in `Proofs/GRConservationLong.lean`; `powClock_admissible` in
`Proofs/HiddenStaticConstant/CountPower.lean`).
-/

open Real

namespace Proofs.FieldEquations

/-- Between two places `a` and `b`: `ln (f b / f a)` is the integral of f · dr along the path,
`∫ g / (c² f) dr`, which is `∫ g dℓ / c²` on the observers' own rulers `dℓ = dr / f`. -/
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

/-- The clocks at two places run at the same rate exactly when the integral of f · dr along the
path between them is zero. -/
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

end Proofs.FieldEquations

/-! ## The axioms of every theorem -/

#print axioms Proofs.FieldEquations.clock_ratio_eq_fdr_integral
#print axioms Proofs.FieldEquations.same_clock_iff_fdr_integral_zero
