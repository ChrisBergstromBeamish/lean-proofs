import Mathlib
import Proofs.HiddenStaticConstant.Basic

/-!
# PROOF-2 · WorkedFall: a reading frozen at one frame's value breaks the count (E1-a)

Module `Proofs.HiddenStaticConstant.WorkedFall` (PROOF-2, piece 2). Imports Mathlib and
`Proofs.HiddenStaticConstant.Basic` only.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The falling body's count, `e = γ f`, is its complete count per unit of its rest energy: its rest
energy, its energy of motion and its gravitational potential energy, the last as the clock rate
`f` of the frame held where it is (premise 3). The source's count `M` in `fall_integral` and in
the worked fall is the complete count (`Setting.M`).

* T3.1 `frozen_reading_breaks_count`, T3.2 `compounded_reading_keeps_count`,
  T3.3 `not_frozenReadingKeepsCount`: for every fall between two different clock rates.
* T3.4 `fall_integral`: the integral of f · dr of the fall, `ln (f₁/f₂)`.
* T3.5 `worked_fall_instance`: `L = 1000`, from 2000 to 1100: 0.5585 against 0.70711.
-/

open Real Filter Topology

namespace Proofs.KnownFalse.HiddenStaticConstant

/-- The statement known to be false, in the worked fall (never assumed): a fall between two
different clock rates in which the reading frozen at release keeps the count. -/
def FrozenReadingKeepsCount : Prop :=
  ∃ f₁ f₂ : ℝ, 0 < f₂ ∧ f₂ < f₁ ∧ (1 + Real.log (f₁ / f₂)) * f₂ = f₁

/-- T3.1. With the reading frozen at release, `γ₂ = 1 + I` with `I = ln (f₁/f₂)`, and the body's
entry `γ₂ f₂` falls short of its count `e = f₁` by exactly `f₂ (e^I − 1 − I) > 0`. -/
theorem frozen_reading_breaks_count (f₁ f₂ : ℝ) (h₂ : 0 < f₂) (h₁₂ : f₂ < f₁) :
    (1 + Real.log (f₁ / f₂)) * f₂ < f₁ ∧
    f₁ - (1 + Real.log (f₁ / f₂)) * f₂ =
      f₂ * (Real.exp (Real.log (f₁ / f₂)) - 1 - Real.log (f₁ / f₂)) := by
  have h₁ : 0 < f₁ := h₂.trans h₁₂
  have hx : 0 < f₁ / f₂ := div_pos h₁ h₂
  have hexp : Real.exp (Real.log (f₁ / f₂)) = f₁ / f₂ := Real.exp_log hx
  have hI : Real.log (f₁ / f₂) ≠ 0 := (Real.log_pos ((one_lt_div h₂).mpr h₁₂)).ne'
  have hlt := Real.add_one_lt_exp hI
  rw [hexp] at hlt
  have key : (Real.log (f₁ / f₂) + 1) * f₂ < f₁ := (lt_div_iff₀ h₂).mp hlt
  have h3 : f₂ * (f₁ / f₂) = f₁ := by field_simp
  refine ⟨?_, ?_⟩
  · linarith [key, show (1 + Real.log (f₁ / f₂)) * f₂ = (Real.log (f₁ / f₂) + 1) * f₂ by ring]
  · rw [hexp]
    linear_combination (-1 : ℝ) * h3

/-- T3.2. With the reading as each step has it (`dm/m = g · dℓ / c²`), `γ₂ = e^I`, and the
entry `γ₂ f₂` is the count `f₁` exactly. -/
theorem compounded_reading_keeps_count (f₁ f₂ : ℝ) (h₁ : 0 < f₁) (h₂ : 0 < f₂) :
    Real.exp (Real.log (f₁ / f₂)) * f₂ = f₁ := by
  rw [Real.exp_log (div_pos h₁ h₂)]
  field_simp

/-- T3.3. The statement known to be false, proved false. -/
theorem not_frozenReadingKeepsCount : ¬ FrozenReadingKeepsCount := by
  rintro ⟨f₁, f₂, h₂, h₁₂, heq⟩
  have := (frozen_reading_breaks_count f₁ f₂ h₂ h₁₂).1
  linarith

/-- T3.4. The integral of f · dr of the fall, per unit of the body's energy: `g_hold dℓ / c²`
with `g_hold = G 𝓜 / (f r²)` and `dℓ = dr / f`, that is `(L/2) dr / (r (r − L))`, from `r₂` to
`r₁`, is `ln (f(r₁)/f(r₂))` with `f = √(1 − L/r)`. -/
theorem fall_integral (L r₁ r₂ : ℝ) (hL : 0 < L) (h₂ : L < r₂) (h₁₂ : r₂ ≤ r₁) :
    ∫ r in r₂..r₁, (L / 2) / (r * (r - L)) =
      Real.log (Real.sqrt (1 - L / r₁) / Real.sqrt (1 - L / r₂)) := by
  have hpos : ∀ x, L < x → 0 < 1 - L / x := by
    intro x hx
    have hx0 : 0 < x := hL.trans hx
    rw [sub_pos, div_lt_one hx0]; exact hx
  have hderiv : ∀ x ∈ Set.uIcc r₂ r₁,
      HasDerivAt (fun r => Real.log (Real.sqrt (1 - L / r))) ((L / 2) / (x * (x - L))) x := by
    intro x hx
    rw [Set.uIcc_of_le h₁₂] at hx
    have hxL : L < x := lt_of_lt_of_le h₂ hx.1
    have hx0 : 0 < x := hL.trans hxL
    have hu := hpos x hxL
    have h1 := hasDerivAt_one_sub_div L x hx0.ne'
    have h2 := h1.sqrt hu.ne'
    have hs : 0 < Real.sqrt (1 - L / x) := Real.sqrt_pos.mpr hu
    have h3 := h2.log hs.ne'
    convert h3 using 1
    have hss : Real.sqrt (1 - L / x) * Real.sqrt (1 - L / x) = 1 - L / x :=
      Real.mul_self_sqrt hu.le
    have hxL' : x - L ≠ 0 := (sub_pos.mpr hxL).ne'
    rw [div_div (L / x ^ 2), mul_assoc, hss]
    field_simp
  have hcont : ContinuousOn (fun r => (L / 2) / (r * (r - L))) (Set.uIcc r₂ r₁) := by
    apply continuousOn_const.div (continuousOn_id.mul (continuousOn_id.sub continuousOn_const))
    intro x hx
    rw [Set.uIcc_of_le h₁₂] at hx
    have hxL : L < x := lt_of_lt_of_le h₂ hx.1
    have hx0 : 0 < x := hL.trans hxL
    exact mul_ne_zero hx0.ne' (sub_pos.mpr hxL).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  have hs1 : 0 < Real.sqrt (1 - L / r₁) := Real.sqrt_pos.mpr (hpos r₁ (lt_of_lt_of_le h₂ h₁₂))
  have hs2 : 0 < Real.sqrt (1 - L / r₂) := Real.sqrt_pos.mpr (hpos r₂ h₂)
  rw [Real.log_div hs1.ne' hs2.ne']

/-- Bounds on `ln (11/8)` from the series of `ln (1 − x)` at `x = 3/11`. -/
theorem log_eleven_eighths_bounds :
    0.3184537 < Real.log (11 / 8) ∧ Real.log (11 / 8) < 0.3184538 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (3 / 11 : ℝ)) (by norm_num) 14
  have hl : Real.log (1 - 3 / 11) = -Real.log (11 / 8) := by
    rw [show (1 : ℝ) - 3 / 11 = (11 / 8)⁻¹ by norm_num, Real.log_inv]
  rw [hl] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- T3.5. The worked fall of the file: `L = 1000`, let go at rest at 2000, read at 1100. -/
theorem worked_fall_instance :
    let f : ℝ → ℝ := fun r => Real.sqrt (1 - 1000 / r)
    let I : ℝ := Real.log (f 2000 / f 1100)
    (0.85237 < I ∧ I < 0.85238) ∧ (0.70710 < f 2000 ∧ f 2000 < 0.70712) ∧
    (0.5585 < (1 + I) * f 1100 ∧ (1 + I) * f 1100 < 0.5586) ∧
    Real.exp I * f 1100 = f 2000 := by
  intro f I
  have hf2 : f 2000 = Real.sqrt (1 / 2) := by
    simp only [f]; norm_num
  have hf1 : f 1100 = Real.sqrt (1 / 11) := by
    simp only [f]; norm_num
  have hp2 : 0 < f 2000 := by rw [hf2]; positivity
  have hp1 : 0 < f 1100 := by rw [hf1]; positivity
  -- I = log 2 + log (11/8) / 2
  have hI : I = Real.log 2 + Real.log (11 / 8) / 2 := by
    simp only [I]
    rw [hf2, hf1, Real.log_div (by positivity) (by positivity),
      Real.log_sqrt (by norm_num), Real.log_sqrt (by norm_num)]
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, show (1 / 11 : ℝ) = 11⁻¹ by norm_num,
      Real.log_inv, Real.log_inv]
    have h11 : Real.log 11 = Real.log (11 / 8) + 3 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast; ring
    rw [h11]; ring
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  obtain ⟨hla, hlb⟩ := log_eleven_eighths_bounds
  have hIa : 0.85237 < I := by rw [hI]; linarith
  have hIb : I < 0.85238 := by rw [hI]; linarith
  -- the two clock rates
  have hs2a : (0.70710 : ℝ) < Real.sqrt (1 / 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2b : Real.sqrt (1 / 2) < (0.70712 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs1a : (0.30151 : ℝ) < Real.sqrt (1 / 11) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs1b : Real.sqrt (1 / 11) < (0.30152 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨⟨hIa, hIb⟩, ⟨by rw [hf2]; exact hs2a, by rw [hf2]; exact hs2b⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hf1]; nlinarith
  · rw [hf1]; nlinarith
  · simp only [I]
    exact compounded_reading_keeps_count _ _ hp2 hp1

/-! ## Axioms -/

#print axioms frozen_reading_breaks_count
#print axioms compounded_reading_keeps_count
#print axioms not_frozenReadingKeepsCount
#print axioms fall_integral
#print axioms log_eleven_eighths_bounds
#print axioms worked_fall_instance

end Proofs.KnownFalse.HiddenStaticConstant
