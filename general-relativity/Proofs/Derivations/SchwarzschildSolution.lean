import Mathlib.Tactic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Schwarzschild's solution, with the constant followed through (page 10.2e)

The equations are the textbook's. `F = f² = Y²`.
-/

namespace Proofs.Derivations.SchwarzschildSolution

/-- The derivative of `b/s`. -/
theorem hasDerivAt_const_div' (b r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => b / s) (-(b / r ^ 2)) r := by
  have e : (fun s : ℝ => b / s) = fun s : ℝ => b * s⁻¹ := by
    funext s
    exact div_eq_mul_inv b s
  rw [e]
  exact ((hasDerivAt_inv hr).const_mul b).congr_deriv (by ring)

/-- Outside the body the equation across the sphere is `F + r F′ = 1`. Its solutions are
`F = 1 − α/r` with one constant of integration `α`, the same at every `r`. -/
theorem one_constant (r₀ : ℝ) (h0 : 0 < r₀) (F F' : ℝ → ℝ)
    (hF : ∀ r, r₀ < r → HasDerivAt F (F' r) r) (heq : ∀ r, r₀ < r → F r + r * F' r = 1) :
    ∃ α : ℝ, ∀ r, r₀ < r → F r = 1 - α / r := by
  have hd : ∀ r ∈ Set.Ioi r₀, HasDerivAt (fun s => s * (1 - F s)) 0 r := by
    intro r hr
    have h := (hasDerivAt_id r).mul ((hF r hr).const_sub 1)
    refine h.congr_deriv ?_
    simp only [id]
    linarith [heq r hr]
  refine ⟨(r₀ + 1) * (1 - F (r₀ + 1)), fun r hr => ?_⟩
  have hc : r * (1 - F r) = (r₀ + 1) * (1 - F (r₀ + 1)) := by
    refine (isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi r₀).isPreconnected
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) (x := r) (y := r₀ + 1) hr (by simp))
  have hr0 : r ≠ 0 := (h0.trans hr).ne'
  rw [← hc]
  field_simp
  ring

/-- The local law. With `F = 1 − α/r`, `f = Y = √F`, the holding acceleration `a = c² Y f′/f`
satisfies `a r² = c² (α/2)/f`: the constant divided by the observer's own clock. -/
theorem local_law_holds_the_function (α c r : ℝ) (hr : 0 < r) (h : 0 < 1 - α / r) :
    HasDerivAt (fun s : ℝ => Real.sqrt (1 - α / s))
      (α / (2 * r ^ 2 * Real.sqrt (1 - α / r))) r ∧
    c ^ 2 * Real.sqrt (1 - α / r) * (α / (2 * r ^ 2 * Real.sqrt (1 - α / r))) /
      Real.sqrt (1 - α / r) * r ^ 2 = c ^ 2 * (α / 2) / Real.sqrt (1 - α / r) := by
  have hs : 0 < Real.sqrt (1 - α / r) := Real.sqrt_pos.mpr h
  have hr' : r ≠ 0 := hr.ne'
  constructor
  · have h1 : HasDerivAt (fun s : ℝ => 1 - α / s) (α / r ^ 2) r :=
      ((hasDerivAt_const_div' α r hr').const_sub 1).congr_deriv (by ring)
    have h2 := h1.sqrt h.ne'
    convert h2 using 1
    field_simp
  · generalize Real.sqrt (1 - α / r) = q at hs
    have hq : q ≠ 0 := hs.ne'
    field_simp

/-- The slip. Read `α/2` as the energy in every observer's law and `f = Y = 1 − α/(2r)`. The
time–time equation then reads a source `(1/r²) d[r(1 − Y²)]/dr = α²/(4r⁴)` where there is nothing. -/
theorem slip_leaves_a_source (α r : ℝ) (hr : 0 < r) (hα : α ≠ 0) :
    HasDerivAt (fun s : ℝ => s * (1 - (1 - α / (2 * s)) ^ 2)) (α ^ 2 / (4 * r ^ 2)) r ∧
    1 / r ^ 2 * (α ^ 2 / (4 * r ^ 2)) = α ^ 2 / (4 * r ^ 4) ∧ α ^ 2 / (4 * r ^ 4) ≠ 0 := by
  have hr' : r ≠ 0 := hr.ne'
  refine ⟨?_, by field_simp, by positivity⟩
  have h1 : HasDerivAt (fun s : ℝ => α - α ^ 2 / 4 * s⁻¹) (α ^ 2 / (4 * r ^ 2)) r := by
    exact (((hasDerivAt_inv hr').const_mul (α ^ 2 / 4)).const_sub α).congr_deriv (by ring)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with s hs
  have hs' : s ≠ 0 := (hs : 0 < s).ne'
  field_simp
  ring

/-- The function does not go into the metric either. Put `α/f` for `α`, `F = 1 − α/(r f)`: then
`d[r(1 − F)]/dr = −α f′/f²`, not zero wherever the clock changes from place to place. -/
theorem function_in_the_metric_leaves_a_source (α r f' : ℝ) (f : ℝ → ℝ) (hr : 0 < r)
    (hf : HasDerivAt f f' r) (hpos : 0 < f r) :
    HasDerivAt (fun s : ℝ => s * (1 - (1 - α / (s * f s)))) (-(α * f' / f r ^ 2)) r ∧
    (α ≠ 0 → f' ≠ 0 → -(α * f' / f r ^ 2) ≠ 0) := by
  refine ⟨?_, fun h1 h2 => neg_ne_zero.mpr (div_ne_zero (mul_ne_zero h1 h2)
    (pow_ne_zero 2 hpos.ne'))⟩
  have h1 : HasDerivAt (fun s : ℝ => α * (f s)⁻¹) (-(α * f' / f r ^ 2)) r := by
    have := (hf.inv hpos.ne').const_mul α
    convert this using 1
    ring
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with s hs
  have hs' : s ≠ 0 := (hs : 0 < s).ne'
  have e : s * (1 - (1 - α / (s * f s))) = s * (α / (s * f s)) := by ring
  rw [e, div_eq_mul_inv, mul_inv]
  field_simp

/-- Schwarzschild's own variables: `f₂ = (3x + ρ)^{2/3}`, `f₄ = 1 − α(3x + ρ)^{−1/3}`. Then
`f₄′ = α (3x + ρ)^{−4/3}`, so `f₂² f₄′ = α`: the one constant. -/
theorem his_variables (α ρ x : ℝ) (h : 0 < 3 * x + ρ) :
    HasDerivAt (fun y : ℝ => 1 - α * (3 * y + ρ) ^ (-(1 / 3) : ℝ))
      (α * (3 * x + ρ) ^ (-(4 / 3) : ℝ)) x ∧
    ((3 * x + ρ) ^ (2 / 3 : ℝ)) ^ 2 * (α * (3 * x + ρ) ^ (-(4 / 3) : ℝ)) = α := by
  constructor
  · have h1 : HasDerivAt (fun y : ℝ => 3 * y + ρ) 3 x := by
      simpa using ((hasDerivAt_id x).const_mul 3).add_const ρ
    have h2 := ((h1.rpow_const (p := (-(1 / 3) : ℝ)) (Or.inl h.ne')).const_mul α).const_sub 1
    convert h2 using 1
    have e : (-(1 / 3) : ℝ) - 1 = -(4 / 3) := by norm_num
    rw [e]
    ring
  · have e : ((3 * x + ρ) ^ (2 / 3 : ℝ)) ^ 2 * (3 * x + ρ) ^ (-(4 / 3) : ℝ) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h.le, ← Real.rpow_add h]
      norm_num
    linear_combination α * e

/-- Light from the surface of a round, still body, `x = 2G𝓜/(c⁴R)`. The fixed number gives
`1 + z = 1/(1 − x/2)`. The reading `𝓜/f` gives `1 + z = 1/√(1 − x)`, always the larger. -/
theorem fixed_number_redshift_is_lower (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    1 / (1 - x / 2) < 1 / Real.sqrt (1 - x) := by
  have hs : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr (by linarith)
  apply one_div_lt_one_div_of_lt hs
  rw [Real.sqrt_lt' (by linarith)]
  nlinarith [sq_nonneg x, pow_pos h0 2]

end Proofs.Derivations.SchwarzschildSolution
