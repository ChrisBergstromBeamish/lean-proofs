import Mathlib
import Proofs.FieldEquations.OneBody
import Proofs.HiddenStaticConstant.Schwarzschild

/-!
# FIELD-1 · BeyondL: at `L` and beyond

Module `Proofs.FieldEquations.BeyondL` (FIELD-1, piece 5). Imports Mathlib,
`Proofs.FieldEquations.OneBody` and PROOF-2's `Proofs.HiddenStaticConstant.Schwarzschild`.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The draft *Curved Space from f · dr*, v5.1, section 13, lines 17− and 18− (red, comparison side)
and 25+ to 28+ (green):
* 17− "One metric for all observers, with the same solution and the same mass, continued across L
  by a change of coordinates (Section 7, parts 15 to 17)." 18− "Inside L, the same law of free
  motion, continued: (dr/dτ)² = c²(e² − 1 + L/r)."
* 25+ `s_PQ = ± i √((L/r_Q − 1)/(1 − L/r_P))`; 26+ "What two frames read is real for each from its
  own frame of reference; an inferred measurement across L has two solutions, and they are
  complex (premise 7)." 27+ `(dr/dτ)² = c²(e² − |1 − L/r|)`; 28+ "Objects can (and do) move
  beyond their event horizon (also defined as their causal boundary)." (premise 8)

## Imported from PROOF-2, not proved again

* T4.9 `premise7_two_complex_solutions`: line 25+.
* T4.10 `one_law_keeps_count`: the one law keeps the count on both sides of `L`.
* T4.11 `ruler_scale_fixed_by_premise8`: the ruler at the real size of the clock rate inside `L`.
* T4.12 `one_law_turn`: the turn at `L/(1 + e²)`.
* On the comparison side: T4.1 `continued_no_frame_at_rest`, T4.4
  `continued_law_count_unit_ruler`, T4.5 `continued_count_not_constant_any_ruler`, T4.8
  `schwarzschild_continuation_keeps_no_count`.

## Proved here

1. `one_law_of_count`: the converse of T4.10, the derivation of line 27+ (CS-A10): the count kept
   at the real size of the clock rate, with special relativity at one place, gives the one law.
2. Premise 8 from the one law: `one_law_speed_at_L` (the speed `c e` at `L`), `one_law_allows_inside`
   (every radius between `L/(1 + e²)` and `L` is reached), `proper_time_finite_across_L` (a finite time
   on the body's own clock across `L`), `far_time_diverges` (no finite time on the clock of the
   frame at rest far away), `one_law_accel` (the acceleration on the body's own clock: `−G𝓜/r²`
   outside, `+G𝓜/r²` inside).
3. The exact parting from the continued law: `continued_minus_one_law`.
4. `premise7_factor`: line 25+ with the clock that OB-6 derives (imports T4.9).
-/

open Filter Topology MeasureTheory

namespace Proofs.FieldEquations

open Proofs.KnownFalse
open Proofs.KnownFalse.HiddenStaticConstant

/-- **BL-1.** Line 27+, derived (CS-A10). A body in free motion keeps its count `e` at the real size
of the clock rate of the frame at rest where it passes, `γ √|1 − L/r| = e` (premise 3, with the
ruler of T4.11), and special relativity at one place with the ruler `dℓ = dr/√|1 − L/r|` gives
`γ² = 1 + (dr/dτ)²/(c²|1 − L/r|)`. Then `(dr/dτ)² = c²(e² − |1 − L/r|)`, on both sides of `L`. -/
theorem one_law_of_count (S : Setting) (r e γ v : ℝ) (h0 : 0 < r) (hr : r ≠ S.L)
    (hcount : γ * Real.sqrt |1 - S.L / r| = e)
    (hSR : γ ^ 2 = 1 + v ^ 2 / (S.c ^ 2 * |1 - S.L / r|)) :
    v ^ 2 = S.c ^ 2 * (e ^ 2 - |1 - S.L / r|) := by
  have hF : 1 - S.L / r ≠ 0 := by
    intro h
    have : S.L / r = 1 := by linarith
    rw [div_eq_one_iff_eq h0.ne'] at this
    exact hr this.symm
  have habs : 0 < |1 - S.L / r| := abs_pos.mpr hF
  have hc := S.hc.ne'
  have he2 : e ^ 2 = γ ^ 2 * |1 - S.L / r| := by
    rw [← hcount, mul_pow, Real.sq_sqrt habs.le]
  rw [he2, hSR]
  field_simp
  ring

/-- **BL-2.** At `L` the one law gives the speed `c e` on the body's own clock: `|1 − L/L| = 0`. -/
theorem one_law_speed_at_L (S : Setting) (e : ℝ) :
    S.c ^ 2 * (e ^ 2 - |1 - S.L / S.L|) = (S.c * e) ^ 2 := by
  have hL := (L_pos S).ne'
  rw [div_self hL, sub_self, abs_zero]
  ring

/-- **BL-3.** Every radius between the turn `L/(1 + e²)` and `L` is reached: there
`e² − |1 − L/r| > 0`, so the one law has a real, nonzero speed. -/
theorem one_law_allows_inside (S : Setting) (e r : ℝ) (he : 0 < e) (h1 : S.L / (1 + e ^ 2) < r)
    (h2 : r < S.L) : 0 < e ^ 2 - |1 - S.L / r| := by
  have hL := L_pos S
  have hd : 0 < 1 + e ^ 2 := by positivity
  have hr0 : 0 < r := lt_trans (div_pos hL hd) h1
  have hin : 1 < S.L / r := (one_lt_div hr0).mpr h2
  rw [abs_of_neg (by linarith)]
  have : S.L / r < 1 + e ^ 2 := by
    rw [div_lt_iff₀ hr0]
    rw [div_lt_iff₀ hd] at h1
    linarith
  linarith

/-- The interval `[2L/(2 + e²), L(2 + e²)/2]` holds `L` inside it, and on it the one law's speed is
real and nonzero. -/
theorem crossing_interval (S : Setting) (e : ℝ) (he : 0 < e) :
    2 * S.L / (2 + e ^ 2) < S.L ∧ S.L < S.L * (2 + e ^ 2) / 2 ∧
      ∀ r ∈ Set.Icc (2 * S.L / (2 + e ^ 2)) (S.L * (2 + e ^ 2) / 2), 0 < r ∧
        |1 - S.L / r| < e ^ 2 := by
  have hL := L_pos S
  have he2 : 0 < e ^ 2 := by positivity
  have hd : 0 < 2 + e ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hd]; nlinarith
  · nlinarith
  · rintro r ⟨ha, hb⟩
    have ha0 : 0 < 2 * S.L / (2 + e ^ 2) := by positivity
    have hr0 : 0 < r := lt_of_lt_of_le ha0 ha
    refine ⟨hr0, ?_⟩
    rw [abs_lt]
    constructor
    · -- inside: `L/r − 1 < e²`
      have : S.L / r ≤ S.L / (2 * S.L / (2 + e ^ 2)) := div_le_div_of_nonneg_left hL.le ha0 ha
      have heq : S.L / (2 * S.L / (2 + e ^ 2)) = (2 + e ^ 2) / 2 := by field_simp
      rw [heq] at this
      nlinarith
    · -- outside: `1 − L/r < e²`
      have hbpos : 0 < S.L * (2 + e ^ 2) / 2 := by positivity
      have : S.L / (S.L * (2 + e ^ 2) / 2) ≤ S.L / r := div_le_div_of_nonneg_left hL.le hr0 hb
      have heq : S.L / (S.L * (2 + e ^ 2) / 2) = 2 / (2 + e ^ 2) := by field_simp
      rw [heq] at this
      have h2 : 1 - 2 / (2 + e ^ 2) < e ^ 2 := by
        rw [show 1 - 2 / (2 + e ^ 2) = e ^ 2 / (2 + e ^ 2) by field_simp; ring]
        rw [div_lt_iff₀ hd]
        nlinarith
      linarith

/-- **BL-4.** Premise 8: the passage across `L` takes a finite time on the body's own clock. The
integrand `dτ/dr = 1/(c √(e² − |1 − L/r|))` of the one law is continuous on an interval with `L`
inside it, so its integral is finite. -/
theorem proper_time_finite_across_L (S : Setting) (e : ℝ) (he : 0 < e) :
    2 * S.L / (2 + e ^ 2) < S.L ∧ S.L < S.L * (2 + e ^ 2) / 2 ∧
      IntervalIntegrable (fun r => 1 / (S.c * Real.sqrt (e ^ 2 - |1 - S.L / r|))) volume
        (2 * S.L / (2 + e ^ 2)) (S.L * (2 + e ^ 2) / 2) := by
  obtain ⟨h1, h2, h3⟩ := crossing_interval S e he
  refine ⟨h1, h2, ?_⟩
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by linarith)]
  apply ContinuousOn.div continuousOn_const
  · apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.sqrt
    apply ContinuousOn.sub continuousOn_const
    apply ContinuousOn.abs
    apply ContinuousOn.sub continuousOn_const
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro r hr
    exact (h3 r hr).1.ne'
  · intro r hr
    have hc := S.hc
    have : 0 < Real.sqrt (e ^ 2 - |1 - S.L / r|) := Real.sqrt_pos.mpr (by linarith [(h3 r hr).2])
    exact mul_ne_zero hc.ne' this.ne'

/-- **BL-5.** The observer at rest far away cannot and does not observe the passage: the time on
its clock, with the integrand `dt/dr = e/(c (1 − L/r) √(e² − |1 − L/r|))`, is not finite on any
interval that reaches `L` from outside. -/
theorem far_time_diverges (S : Setting) (e b : ℝ) (he : 0 < e) (hb : S.L < b) :
    ¬ IntervalIntegrable
      (fun r => e / (S.c * (1 - S.L / r) * Real.sqrt (e ^ 2 - |1 - S.L / r|))) volume S.L b := by
  have hL := L_pos S
  have hc := S.hc
  apply not_intervalIntegrable_of_sub_inv_isBigO_punctured _ hb.ne
    (Set.left_mem_uIcc)
  -- near `L`: `r > L/2` and `|1 − L/r| < e²`
  have hcont : ContinuousAt (fun r => e ^ 2 - |1 - S.L / r|) S.L := by
    apply ContinuousAt.sub continuousAt_const
    apply ContinuousAt.abs
    apply ContinuousAt.sub continuousAt_const
    exact continuousAt_const.div continuousAt_id hL.ne'
  have hval : (fun r => e ^ 2 - |1 - S.L / r|) S.L = e ^ 2 := by
    simp [div_self hL.ne']
  have hev1 : ∀ᶠ r in 𝓝 S.L, 0 < e ^ 2 - |1 - S.L / r| := by
    have := hcont.eventually (lt_mem_nhds (show (0 : ℝ) < (fun r => e ^ 2 - |1 - S.L / r|) S.L by
      rw [hval]; positivity))
    exact this
  have hev2 : ∀ᶠ r in 𝓝 S.L, S.L / 2 < r := lt_mem_nhds (by linarith)
  apply Asymptotics.IsBigO.of_bound (2 * S.c / S.L)
  filter_upwards [nhdsWithin_le_nhds hev1, nhdsWithin_le_nhds hev2, self_mem_nhdsWithin]
    with r h1 h2 h3
  have hr0 : 0 < r := by linarith
  have hrL : r - S.L ≠ 0 := sub_ne_zero.mpr h3
  have hs : 0 < Real.sqrt (e ^ 2 - |1 - S.L / r|) := Real.sqrt_pos.mpr h1
  have hsle : Real.sqrt (e ^ 2 - |1 - S.L / r|) ≤ e := by
    rw [Real.sqrt_le_left he.le]
    nlinarith [abs_nonneg (1 - S.L / r)]
  have hF : 1 - S.L / r = (r - S.L) / r := by field_simp
  set s := Real.sqrt (e ^ 2 - |1 - S.L / r|) with hsdef
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hF, abs_inv]
  have hpos : 0 < |r - S.L| := abs_pos.mpr hrL
  rw [abs_div, abs_mul, abs_mul, abs_div, abs_of_pos he, abs_of_pos hc, abs_of_pos hr0,
    abs_of_pos hs]
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  have key : 2 * S.c / S.L * (e / (S.c * (|r - S.L| / r) * s)) * |r - S.L| =
      2 * e * r / (S.L * s) := by
    field_simp
  rw [key, le_div_iff₀ (by positivity)]
  nlinarith

/-- **BL-6.** The acceleration on the body's own clock, from the one law. Along a motion `r(τ)`
with speed `v = dr/dτ ≠ 0` and acceleration `a = dv/dτ`, where the one law holds near `τ₀`:
outside `L`, `a = −c²L/(2r²) = −G𝓜_enc/r²` (Newton's law, exactly); inside `L`,
`a = +c²L/(2r²) = +G𝓜_enc/r²`, outward. -/
theorem one_law_accel (S : Setting) (e : ℝ) (r v a : ℝ → ℝ) (τ₀ : ℝ)
    (hr : HasDerivAt r (v τ₀) τ₀) (hv : HasDerivAt v (a τ₀) τ₀) (hv0 : v τ₀ ≠ 0)
    (hr0 : r τ₀ ≠ 0) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hlaw : ∀ᶠ τ in 𝓝 τ₀, v τ ^ 2 = S.c ^ 2 * (e ^ 2 - σ * (1 - S.L / r τ))) :
    a τ₀ = -σ * (S.G * S.M / r τ₀ ^ 2) := by
  have hc := S.hc.ne'
  have hl : HasDerivAt (fun τ => v τ ^ 2) (2 * v τ₀ * a τ₀) τ₀ := by
    have := hv.pow 2
    convert this using 1
    ring
  have hrhs : HasDerivAt (fun τ => S.c ^ 2 * (e ^ 2 - σ * (1 - S.L / r τ)))
      (-(S.c ^ 2 * σ * S.L * v τ₀ / r τ₀ ^ 2)) τ₀ := by
    have h := (((hr.inv hr0).const_mul S.L).const_sub 1).const_mul σ |>.const_sub (e ^ 2)
      |>.const_mul (S.c ^ 2)
    convert h using 1
    · funext τ; simp [div_eq_mul_inv]
    · field_simp
  have hrhs' := hrhs.congr_of_eventuallyEq (hlaw.mono fun τ h => h)
  have heq := hl.unique hrhs'
  have h2v : 2 * v τ₀ ≠ 0 := mul_ne_zero two_ne_zero hv0
  have h2 : 2 * v τ₀ * a τ₀ = 2 * v τ₀ * (-σ * (S.G * S.M / r τ₀ ^ 2)) := by
    rw [heq]
    unfold Setting.L
    field_simp
  exact mul_left_cancel₀ h2v h2

/-- **BL-7.** The exact parting across `L`. Inside `L` the continued law (general relativity's,
comparison side) has `(dr/dτ)² = c²(e² − 1 + L/r)` where the one law has `c²(e² − |1 − L/r|)`; the
two differ by exactly `2c²(L/r − 1) > 0`. Outside `L` they are one law. -/
theorem continued_minus_one_law (S : Setting) (e r : ℝ) (h0 : 0 < r) :
    (r < S.L → S.c ^ 2 * (e ^ 2 - 1 + S.L / r) - S.c ^ 2 * (e ^ 2 - |1 - S.L / r|) =
        2 * S.c ^ 2 * (S.L / r - 1) ∧ 0 < 2 * S.c ^ 2 * (S.L / r - 1)) ∧
    (S.L < r → S.c ^ 2 * (e ^ 2 - 1 + S.L / r) = S.c ^ 2 * (e ^ 2 - |1 - S.L / r|)) := by
  have hc := S.hc
  constructor
  · intro hL
    have hin : 1 < S.L / r := (one_lt_div h0).mpr hL
    rw [abs_of_neg (by linarith)]
    refine ⟨by ring, ?_⟩
    have : 0 < S.L / r - 1 := by linarith
    positivity
  · intro hL
    have hout : S.L / r < 1 := (div_lt_one h0).mpr hL
    rw [abs_of_pos (by linarith)]
    ring

/-- **BL-8.** Line 25+ with the clock that OB-6 derives: for frames at rest on the two sides of
`L`, the factor `s_PQ = f_Q/f_P` has `s_PQ² = (1 − L/r_Q)/(1 − L/r_P) < 0`, and its two values are
`± i √((L/r_Q − 1)/(1 − L/r_P))` (PROOF-2's T4.9). -/
theorem premise7_factor (S : Setting) (rP rQ : ℝ) (hQ0 : 0 < rQ) (hQ : rQ < S.L) (hP : S.L < rP) :
    (1 - S.L / rQ) / (1 - S.L / rP) < 0 ∧
    ∀ z : ℂ, z ^ 2 = (((1 - S.L / rQ) / (1 - S.L / rP) : ℝ) : ℂ) ↔
      z = Complex.I * (Real.sqrt ((S.L / rQ - 1) / (1 - S.L / rP)) : ℂ) ∨
      z = -(Complex.I * (Real.sqrt ((S.L / rQ - 1) / (1 - S.L / rP)) : ℂ)) :=
  premise7_two_complex_solutions S rP rQ hQ0 hQ hP

/-! ## Axioms -/

#print axioms one_law_of_count
#print axioms one_law_speed_at_L
#print axioms one_law_allows_inside
#print axioms crossing_interval
#print axioms proper_time_finite_across_L
#print axioms far_time_diverges
#print axioms one_law_accel
#print axioms continued_minus_one_law
#print axioms premise7_factor

end Proofs.FieldEquations
