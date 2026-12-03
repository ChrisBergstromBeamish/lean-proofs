import Mathlib
import Proofs.HiddenStaticConstant.Basic

/-!
# PROOF-2 · FunctionPutBack: with the count as each frame reads it, `F = f² = 1 − L/r` (E2)

Module `Proofs.HiddenStaticConstant.FunctionPutBack` (PROOF-2, piece 4). Imports Mathlib and
`Proofs.HiddenStaticConstant.Basic` only.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

One body at rest, outside `L`. Its count `M` is the complete count (`Setting.M`): the mass
equivalent of every energy inside the closed surface, its gravitational self-binding and every
other potential energy included, each once.

* `hasDerivAt_fdrClock`, `tendsto_fdrClock`: the derivative and the far value of `√(1 − L/r)`.
* T3.13 `function_clock`: the steps with the count as each frame reads it (`countRead`, the file's
  CS-P14) are satisfied by `√(1 − L/r)`, and every solution has `F = f² = 1 − L/r`.
* T3.14, second conjunct, `function_counted_force_is_newton`: with that law, the force on a held
  probe counted in A's units is Newton's law with the count, at every place outside `L`.

T3.14's first conjunct is D8 (`CountCloses`) and waits for the step named in
`reports/proofs/PROOF-2_Basic.md`.
-/

open Real Filter Topology

namespace Proofs.KnownFalse.HiddenStaticConstant

/-- The derivative of `√(1 − L/r)` at `r > L`: `L / (r² · 2 √(1 − L/r))`. -/
theorem hasDerivAt_fdrClock (S : Setting) (r : ℝ) (hr : S.L < r) :
    HasDerivAt (fdrClock S) (S.L / r ^ 2 / (2 * Real.sqrt (1 - S.L / r))) r := by
  have hL := L_pos S
  have hr0 : 0 < r := hL.trans hr
  have hu : 0 < 1 - S.L / r := by rw [sub_pos, div_lt_one hr0]; exact hr
  exact (hasDerivAt_one_sub_div S.L r hr0.ne').sqrt hu.ne'

/-- `√(1 − L/r)` tends to 1 far away. -/
theorem tendsto_fdrClock (S : Setting) : FarNormalized (fdrClock S) := by
  unfold FarNormalized fdrClock
  have h : Tendsto (fun r : ℝ => 1 - S.L / r) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  have := h.sqrt
  simpa using this

/-- T3.13. With the count as each frame reads it in its law of gravity, the steps are satisfied
by `√(1 − L/r)`, and every solution has `F = f² = 1 − L/r`. One body, its count `M` the complete
count. -/
theorem function_clock (S : Setting) :
    (ClockStep S (fdrClock S) (fun r => S.G * countRead S (fdrClock S) r / r ^ 2) S.L ∧
      LawOfGravity S (countRead S (fdrClock S))
        (fun r => S.G * countRead S (fdrClock S) r / r ^ 2) S.L ∧
      FarNormalized (fdrClock S)) ∧
    ∀ (f g : ℝ → ℝ), (∀ r, S.L < r → 0 < f r) → ClockStep S f g S.L →
      LawOfGravity S (countRead S f) g S.L → FarNormalized f →
      ∀ r, S.L < r → f r ^ 2 = 1 - S.L / r := by
  have hL := L_pos S
  have hc := S.hc.ne'
  refine ⟨⟨?_, fun r _ => rfl, tendsto_fdrClock S⟩, ?_⟩
  · intro r hr
    have hr0 : 0 < r := hL.trans hr
    have hu : 0 < 1 - S.L / r := by rw [sub_pos, div_lt_one hr0]; exact hr
    have hs : 0 < Real.sqrt (1 - S.L / r) := Real.sqrt_pos.mpr hu
    convert hasDerivAt_fdrClock S r hr using 1
    simp only [countRead, fdrClock, Setting.L]
    field_simp
  · intro f g hpos hstep hlaw hfar
    apply eqOn_of_hasDerivAt_of_tendsto S.L 1 (fun r => f r ^ 2) (fun r => 1 - S.L / r)
      (fun r => S.L / r ^ 2)
    · intro r hr
      have hr0 : 0 < r := hL.trans hr
      have hfr := (hpos r hr).ne'
      have h := (hstep r hr).pow 2
      convert h using 1
      rw [hlaw r hr]
      simp only [countRead, Setting.L]
      field_simp
      ring
    · intro r hr
      exact hasDerivAt_one_sub_div S.L r (hL.trans hr).ne'
    · simpa using hfar.pow 2
    · have h : Tendsto (fun r : ℝ => 1 - S.L / r) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      simpa using h

/-- T3.14, second conjunct. With the count as each frame reads it in its law, the force on a
held probe, per unit of its rest energy over `c²` and counted in A's units, is Newton's law with
the complete count, at every place outside `L`. -/
theorem function_counted_force_is_newton (S : Setting) (f g : ℝ → ℝ)
    (hpos : ∀ r, S.L < r → 0 < f r) (hlaw : LawOfGravity S (countRead S f) g S.L) :
    ∀ r, S.L < r → f r * g r = S.G * S.M / r ^ 2 := by
  intro r hr
  have hfr := (hpos r hr).ne'
  rw [hlaw r hr]
  unfold countRead
  field_simp

/-! ## Axioms -/

#print axioms hasDerivAt_fdrClock
#print axioms tendsto_fdrClock
#print axioms function_clock
#print axioms function_counted_force_is_newton

end Proofs.KnownFalse.HiddenStaticConstant
