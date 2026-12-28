/-
The rulers of a round, still body: the falling body, and shells that push on each other.
Steps 7 and 9.3 of "General Relativity from the Conservation of Energy".
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

namespace Proofs.Derivations.RoundBody

/-- A body let go at rest far away keeps its converted energy, `f γ = 1`. If its own ruler, which
nothing has changed, reads the step `dr`, the observer at rest reads `dℓ = γ dr`, so `Y γ = 1`.
Then `Y = f`. The hypothesis `hruler` is the statement about the falling body's ruler. -/
theorem falling_body_gives_ruler (f Y γ : ℝ) (henergy : f * γ = 1) (hruler : Y * γ = 1) :
    Y = f := by
  have hγ : γ ≠ 0 := right_ne_zero_of_mul_eq_one henergy
  exact mul_right_cancel₀ hγ (hruler.trans henergy.symm)

/-- The clock `f = 1 − b/r` with `Y = 1` passes for observers at rest and fails for the falling
body: `Y γ ≠ 1`. -/
theorem second_clock_fails_falling (b r γ : ℝ) (hb : 0 < b) (hr : 0 < r)
    (henergy : (1 - b / r) * γ = 1) : (1 : ℝ) * γ ≠ 1 := by
  intro h
  have h1 : γ = 1 := by linarith
  rw [h1] at henergy
  have : 0 < b / r := div_pos hb hr
  linarith

/-- A layer of energy `E = ρ V` and volume `V = A / y`, converted by `y`. When `y` changes, the
push `p` does the work `−p dV`. The converted energy changes at the rate `(ρ + p) V`. -/
theorem layer_with_push (A p ρ y : ℝ) (E : ℝ → ℝ) (hy : y ≠ 0)
    (hE : HasDerivAt E (-p * (-A / y ^ 2)) y) (hval : E y = ρ * (A / y)) :
    HasDerivAt (fun s => s * E s) ((ρ + p) * (A / y)) y := by
  have h := (hasDerivAt_id y).mul hE
  refine h.congr_deriv ?_
  simp only [id, hval]
  field_simp

/-- The ruler line with the push. `b` is the energy inside in units of length, `b' = κ r² ρ / 2`,
`Y = √(1 − 2b/r)`, and the clock is `f = Y e^{−I}` with `I' = −κ r (ρ + p)/(2Y²)`, so
`f'/f = Y'/Y + κ r (ρ + p)/(2Y²)`. Then `Y² + 2r Y² f'/f = 1 + κ r² p`, where
`Y² f'/f = a Y/c²`. -/
theorem ruler_line_with_push (κ ρ p r : ℝ) (b : ℝ → ℝ) (hr : 0 < r)
    (hb : HasDerivAt b (κ * r ^ 2 * ρ / 2) r) (hpos : 0 < 1 - 2 * b r / r) :
    HasDerivAt (fun s => Real.sqrt (1 - 2 * b s / s))
      ((b r / r ^ 2 - κ * r * ρ / 2) / Real.sqrt (1 - 2 * b r / r)) r ∧
    Real.sqrt (1 - 2 * b r / r) ^ 2 + 2 * r * (Real.sqrt (1 - 2 * b r / r) ^ 2 *
        ((b r / r ^ 2 - κ * r * ρ / 2) / Real.sqrt (1 - 2 * b r / r) /
            Real.sqrt (1 - 2 * b r / r) +
          κ * r * (ρ + p) / (2 * Real.sqrt (1 - 2 * b r / r) ^ 2))) = 1 + κ * r ^ 2 * p := by
  have hr' : r ≠ 0 := hr.ne'
  have hs : 0 < Real.sqrt (1 - 2 * b r / r) := Real.sqrt_pos.2 hpos
  constructor
  · have h0 : HasDerivAt (fun s => 1 - 2 * b s / s) (2 * (b r / r ^ 2 - κ * r * ρ / 2)) r := by
      refine (((hb.const_mul 2).div (hasDerivAt_id r) hr').const_sub 1).congr_deriv ?_
      simp only [id]
      field_simp
      ring
    refine (h0.sqrt hpos.ne').congr_deriv ?_
    field_simp
  · have hsq := Real.sq_sqrt hpos.le
    have hY2 : Real.sqrt (1 - 2 * b r / r) ^ 2 * r = r - 2 * b r := by
      rw [hsq]; field_simp
    generalize Real.sqrt (1 - 2 * b r / r) = Y at hs hY2
    have hY : Y ≠ 0 := hs.ne'
    field_simp
    linear_combination hY2

end Proofs.Derivations.RoundBody
