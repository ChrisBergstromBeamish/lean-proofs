import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The test of conservation (page 10.2c)

`b = G𝓜/c⁴`. An observer at rest at area radius `r` reads its own holding acceleration
`a = c² Y f′/f` and puts it into its law, `m = c² a r²/G`. Converted by its clock,
`f m = (c⁴/G) r² Y f′`. The test: `r² Y f′` is the same number, `b`, at every `r`.
-/

namespace Proofs.Derivations.ConservationTest

/-- The derivative of `b/s`. -/
theorem hasDerivAt_const_div' (b r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => b / s) (-(b / r ^ 2)) r := by
  have e : (fun s : ℝ => b / s) = fun s : ℝ => b * s⁻¹ := by
    funext s
    exact div_eq_mul_inv b s
  rw [e]
  exact ((hasDerivAt_inv hr).const_mul b).congr_deriv (by ring)

/-- The clock and ruler `f = Y = √(1 − 2b/r)` pass: `r² Y f′ = b` at every `r`. -/
theorem reading_passes (b r : ℝ) (hr : 0 < r) (h : 0 < 1 - 2 * b / r) :
    HasDerivAt (fun s : ℝ => Real.sqrt (1 - 2 * b / s))
      (b / (r ^ 2 * Real.sqrt (1 - 2 * b / r))) r ∧
    r ^ 2 * Real.sqrt (1 - 2 * b / r) * (b / (r ^ 2 * Real.sqrt (1 - 2 * b / r))) = b := by
  have hs : 0 < Real.sqrt (1 - 2 * b / r) := Real.sqrt_pos.mpr h
  have hr' : r ≠ 0 := hr.ne'
  constructor
  · have h1 : HasDerivAt (fun s : ℝ => 1 - 2 * b / s) (2 * b / r ^ 2) r :=
      ((hasDerivAt_const_div' (2 * b) r hr').const_sub 1).congr_deriv (by ring)
    have h2 := h1.sqrt h.ne'
    convert h2 using 1
    field_simp
  · generalize Real.sqrt (1 - 2 * b / r) = q at hs
    have hq : q ≠ 0 := hs.ne'
    field_simp

/-- One fixed number in every law, `f = Y = 1 − b/r`: the converted reading is `b (1 − b/r)`. It is
not the same at two places, so the test fails. -/
theorem fixed_number_fails (b r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => 1 - b / s) (b / r ^ 2) r ∧
    r ^ 2 * (1 - b / r) * (b / r ^ 2) = b * (1 - b / r) ∧
    (b ≠ 0 → r ^ 2 * (1 - b / r) * (b / r ^ 2) ≠ b) := by
  have hr' : r ≠ 0 := hr.ne'
  have e : r ^ 2 * (1 - b / r) * (b / r ^ 2) = b * (1 - b / r) := by field_simp
  refine ⟨?_, e, ?_⟩
  · exact ((hasDerivAt_const_div' b r hr').const_sub 1).congr_deriv (by ring)
  · intro hb he
    rw [e] at he
    have h1 : b * (b / r) = 0 := by linarith
    have h2 : b / r ≠ 0 := div_ne_zero hb hr'
    exact (mul_ne_zero hb h2) h1

/-- The clock `f = e^{−b/r}` with `Y = 1` fails too: the converted reading is `b e^{−b/r}`. -/
theorem exponential_clock_fails (b r : ℝ) (hr : 0 < r) (hb : b ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.exp (-(b / s))) (Real.exp (-(b / r)) * (b / r ^ 2)) r ∧
    r ^ 2 * 1 * (Real.exp (-(b / r)) * (b / r ^ 2)) ≠ b := by
  have hr' : r ≠ 0 := hr.ne'
  constructor
  · have h1 : HasDerivAt (fun s : ℝ => -(b / s)) (b / r ^ 2) r :=
      (hasDerivAt_const_div' b r hr').neg.congr_deriv (by ring)
    exact h1.exp
  · intro he
    have h1 : b * Real.exp (-(b / r)) = b * 1 := by
      have : r ^ 2 * 1 * (Real.exp (-(b / r)) * (b / r ^ 2)) = b * Real.exp (-(b / r)) := by
        field_simp
      linarith
    have h2 := mul_left_cancel₀ hb h1
    rw [Real.exp_eq_one_iff] at h2
    exact (div_ne_zero hb hr') (by linarith)

/-- The test alone does not choose the rulers: `f = 1 − b/r` with `Y = 1` passes. -/
theorem second_clock_passes (b r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => 1 - b / s) (b / r ^ 2) r ∧ r ^ 2 * 1 * (b / r ^ 2) = b := by
  refine ⟨(fixed_number_fails b r hr).1, ?_⟩
  have hr' : r ≠ 0 := hr.ne'
  field_simp

/-- Radiation in a space whose lengths grow as `s(t)`. The line `ν = 0` of `∇_μT^{μν} = 0` is
`d(s³ρ)/dt = −3 s² s′ p` with `p = ρ/3`. It holds at every moment, `s⁴ρ` stays the same, and the
total `s³ρ` changes at the rate `−s² s′ ρ`, which is not zero while `s` changes and `ρ ≠ 0`. -/
theorem local_test_passes_and_total_changes (s ρ : ℝ → ℝ) (s' ρ' t : ℝ) (hs : HasDerivAt s s' t)
    (hρ : HasDerivAt ρ ρ' t) (hpos : 0 < s t)
    (hlocal : 3 * s t ^ 2 * s' * ρ t + s t ^ 3 * ρ' = -(3 * s t ^ 2 * s' * (ρ t / 3))) :
    HasDerivAt (fun u => s u ^ 4 * ρ u) 0 t ∧
    HasDerivAt (fun u => s u ^ 3 * ρ u) (-(s t ^ 2 * s' * ρ t)) t ∧
    (s' ≠ 0 → ρ t ≠ 0 → -(s t ^ 2 * s' * ρ t) ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (hs.pow 4).mul hρ
    convert h using 1
    simp only [Pi.pow_apply]
    push_cast
    linear_combination (-(s t)) * hlocal
  · have h := (hs.pow 3).mul hρ
    convert h using 1
    simp only [Pi.pow_apply]
    push_cast
    linear_combination -hlocal
  · intro h1 h2
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hpos.ne') h1) h2)

/-- The source given first: dust held at rest with nothing to hold it has divergence `ρ a/c²`. It is
zero only with no dust or no holding acceleration. -/
theorem dust_at_rest_fails (ρ a c : ℝ) (hc : c ≠ 0) : ρ * a / c ^ 2 = 0 ↔ ρ = 0 ∨ a = 0 := by
  rw [div_eq_zero_iff, mul_eq_zero]
  simp [hc]

end Proofs.Derivations.ConservationTest
