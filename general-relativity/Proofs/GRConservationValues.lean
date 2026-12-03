import Mathlib
import Proofs.GRConservationLong

/-!
# The three amounts of energy at one distance, and the test with the source set to zero

Module `Proofs.GRConservationValues` (3 December 2026). Imports Mathlib and
`Proofs.GRConservationLong`.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

What is stated.

* `twelve_sevenths_in_three_regions`: the distance `r = 12L/7` lies in the region of each of the
  three clocks of `gr_conservation_cannot_tell_short_exact_long`.
* `clocks_at_twelve_sevenths`: there the three clocks are `17/24`, `√(5/12)` and `1/2`.
* `amounts_at_twelve_sevenths`: there the three amounts of energy, in the far observer's units,
  are `(17/24) 𝓜`, `𝓜` and `2 𝓜`. General relativity's test holds for all three clocks
  (`gr_conservation_cannot_tell_short_exact_long`).
* `grConserves_zero_iff`: with the source set to zero, `GRConserves` says that the Einstein tensor
  is zero and nothing more: the divergence of the zero source is zero for every metric. So "the
  source is zero in empty space" is a separate premise, and with it the test is Einstein's vacuum
  equations themselves.

Premises: those of `Proofs/GRConservationLong.lean`, and no others. Every number is exact.
General relativity's side (`GRConserves`, `einstein`) is the comparison side, stated and never
assumed.
-/

open Proofs.KnownFalse
open Proofs.KnownFalse.HiddenStaticConstant
open Proofs.FieldEquations

namespace Proofs.GRConservation

/-- The distance `r = 12L/7` lies in all three regions: beyond `L/2`, beyond `L` and beyond
`3L/2`. -/
theorem twelve_sevenths_in_three_regions (S : Setting) :
    S.L / 2 < 12 * S.L / 7 ∧ S.L < 12 * S.L / 7 ∧ 3 * S.L / 2 < 12 * S.L / 7 := by
  have hL := L_pos S
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The three clocks at `r = 12L/7`: `17/24`, `√(5/12)` and `1/2`. -/
theorem clocks_at_twelve_sevenths (S : Setting) :
    staticClock S (12 * S.L / 7) = 17 / 24 ∧
    fdrClock S (12 * S.L / 7) = Real.sqrt (5 / 12) ∧
    powClock S 2 (12 * S.L / 7) = 1 / 2 := by
  have hL := (L_pos S).ne'
  refine ⟨?_, ?_, ?_⟩
  · unfold staticClock
    field_simp
    ring
  · unfold fdrClock
    congr 1
    field_simp
    ring
  · rw [powClock_two]
    have h8 : (1 - 3 * S.L / (2 * (12 * S.L / 7)) : ℝ) = (1 / 2) ^ (3 : ℕ) := by
      field_simp
      ring
    rw [h8, show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

/-- The three amounts of energy at `r = 12L/7`, in the far observer's units: `(17/24) 𝓜` for the
clock `1 − L/(2r)`, `𝓜` for the clock `√(1 − L/r)`, and `2 𝓜` for the clock
`(1 − 3L/(2r))^(1/3)`. No value depends on `κ`; `κ ≠ 0` is asked only by the cited summary. -/
theorem amounts_at_twelve_sevenths (S : Setting) (κ : ℝ) (hκ : κ ≠ 0) :
    toA (staticClock S) (12 * S.L / 7) (staticConstant S (12 * S.L / 7)) = 17 / 24 * S.M ∧
    toA (fdrClock S) (12 * S.L / 7) (countRead S (fdrClock S) (12 * S.L / 7)) = S.M ∧
    toA (powClock S 2) (12 * S.L / 7) (S.M / powClock S 2 (12 * S.L / 7) ^ 2) = 2 * S.M := by
  have hL := (L_pos S).ne'
  obtain ⟨h0, h1, h2⟩ := gr_conservation_cannot_tell_short_exact_long S κ hκ
  obtain ⟨hr0, hr1, hr2⟩ := twelve_sevenths_in_three_regions S
  obtain ⟨-, -, hc2⟩ := clocks_at_twelve_sevenths S
  refine ⟨?_, h1.2.2 _ hr1, ?_⟩
  · rw [(h0.2.2 _ hr0).1]
    field_simp
    ring
  · rw [(h2.2.2 _ hr2).1, hc2]
    ring

/-- With the source set to zero, `GRConserves` is the statement that the Einstein tensor is zero,
and nothing more: its divergence half holds for every metric. -/
theorem grConserves_zero_iff (κ : ℝ) (g : X4 → Matrix (Fin 4) (Fin 4) ℝ) (s : Set X4) :
    GRConserves κ g 0 s ↔ ∀ x ∈ s, ∀ μ ν, einstein g x μ ν = 0 := by
  constructor
  · intro h x hx μ ν
    rw [h.1 x hx μ ν, lower_zero, mul_zero]
  · intro h
    exact ⟨fun x hx μ ν => by rw [h x hx μ ν, lower_zero, mul_zero],
      fun x _ ν => covDiv_zero _ x ν⟩

end Proofs.GRConservation

/-! ## The axioms of every theorem -/

#print axioms Proofs.GRConservation.twelve_sevenths_in_three_regions
#print axioms Proofs.GRConservation.clocks_at_twelve_sevenths
#print axioms Proofs.GRConservation.amounts_at_twelve_sevenths
#print axioms Proofs.GRConservation.grConserves_zero_iff
