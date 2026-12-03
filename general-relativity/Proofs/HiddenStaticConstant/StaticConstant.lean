import Mathlib
import Proofs.HiddenStaticConstant.Basic

/-!
# PROOF-2 · StaticConstant: what the static constant gives in a frame's law of gravity

Module `Proofs.HiddenStaticConstant.StaticConstant` (PROOF-2, piece 3). Imports Mathlib and
`Proofs.HiddenStaticConstant.Basic` only.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The theorems of E1-b that do not use D8 (`CountCloses`): computations of what one number, the
far count, gives when it is put into every frame's law of gravity. The count `M` is the complete
count of one body (`Setting.M`): every energy inside the closed surface, its own gravitational
binding and every other potential energy included, each once.

* T3.6 `static_constant_clock`: the steps with the constant have the one solution `1 − L/(2r)`.
* T3.9 `static_constant_count_in_A`: the constant, converted to A's units with each frame's own
  unit, is `M (1 − L/(2r))`, below `M` and different at every distance.
* T3.10 `static_constant_missing_share`: the far number is the share `f` of the count as the frame
  reads it; the share `1 − f` of that reading is missing.
* T3.11 `static_constant_clock_differs`: `√(1 − L/r) < 1 − L/(2r)` at every `r > L`.
* T3.12 `static_constant_instance`: at `r = 2L`, `3/4` against `√(1/2)`.

What these computations mean for the count rests on what a frame's law of gravity holds: D8 is
not a consequence of the premises formalized here (Basic, `countCloses_not_forced`). T3.7, T3.8,
T3.15 and the headline theorem wait for that step; see `reports/proofs/PROOF-2_Basic.md`.
-/

open Real Filter Topology

namespace Proofs.KnownFalse.HiddenStaticConstant

/-- T3.6. The steps with the constant are satisfiable, and their only solution is
`1 − L/(2r)`. One body, its count `M` the complete count. -/
theorem static_constant_clock (S : Setting) :
    (ClockStep S (staticClock S) (fun r => S.G * S.M / r ^ 2) 0 ∧
      LawOfGravity S (staticConstant S) (fun r => S.G * S.M / r ^ 2) 0 ∧
      FarNormalized (staticClock S)) ∧
    ∀ (r₀ : ℝ) (f g : ℝ → ℝ), 0 ≤ r₀ → ClockStep S f g r₀ →
      LawOfGravity S (staticConstant S) g r₀ → FarNormalized f →
      ∀ r, r₀ < r → f r = staticClock S r := by
  refine ⟨⟨fun r hr => hasDerivAt_staticClock S r hr, fun r _ => rfl, tendsto_staticClock S⟩, ?_⟩
  intro r₀ f g hr₀ hstep hlaw hfar
  apply eqOn_of_hasDerivAt_of_tendsto r₀ 1 f (staticClock S) (fun r => S.G * S.M / r ^ 2 / S.c ^ 2)
  · intro r hr
    have := hstep r hr
    rw [hlaw r hr] at this
    simpa [staticConstant] using this
  · intro r hr
    exact hasDerivAt_staticClock S r (lt_of_le_of_lt hr₀ hr)
  · exact hfar
  · exact tendsto_staticClock S

/-- T3.9. The far number, converted to A's units with the frame's own unit, is `M (1 − L/(2r))`:
below the count and different at every distance. -/
theorem static_constant_count_in_A (S : Setting) (r : ℝ) (hr : 0 < r) :
    toA (staticClock S) r (staticConstant S r) = S.M * (1 - S.L / (2 * r)) ∧
    toA (staticClock S) r (staticConstant S r) < S.M ∧
    StrictMonoOn (fun x => toA (staticClock S) x (staticConstant S x)) (Set.Ioi 0) := by
  have hL := L_pos S
  have hM := S.hM
  refine ⟨?_, ?_, ?_⟩
  · simp only [toA, staticClock, staticConstant]; ring
  · simp only [toA, staticClock, staticConstant]
    have : 0 < S.L / (2 * r) := by positivity
    nlinarith
  · intro x hx y hy hxy
    simp only [Set.mem_Ioi] at hx hy
    simp only [toA, staticClock, staticConstant]
    have h1 : S.L / (2 * y) < S.L / (2 * x) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    nlinarith

/-- T3.10. What the law with the far number leaves out: the far number is the share `f` of the
count as the frame reads it, and the share `1 − f` of that reading is missing. -/
theorem static_constant_missing_share (S : Setting) (f : ℝ → ℝ) (r : ℝ) (hf : f r ≠ 0) :
    S.M = f r * countRead S f r ∧ countRead S f r - S.M = (1 - f r) * countRead S f r := by
  unfold countRead
  constructor
  · field_simp
  · field_simp

/-- T3.11. The two clocks differ at every place outside `L`. -/
theorem static_constant_clock_differs (S : Setting) (r : ℝ) (hr : S.L < r) :
    fdrClock S r < staticClock S r := by
  have hL := L_pos S
  have hr0 : 0 < r := hL.trans hr
  unfold fdrClock staticClock
  set t := S.L / (2 * r) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 / 2 := by
    rw [ht, div_lt_iff₀ (by positivity)]; linarith
  have h2t : S.L / r = 2 * t := by rw [ht]; field_simp
  rw [h2t, Real.sqrt_lt' (by linarith)]
  nlinarith

/-- T3.12. At `r = 2L`: the constant gives the clock `3/4`, the count as the frame reads it
gives `√(1/2)`, and the far number in A's units is `3/4` of the count. -/
theorem static_constant_instance (S : Setting) :
    staticClock S (2 * S.L) = 3 / 4 ∧ fdrClock S (2 * S.L) = Real.sqrt (1 / 2) ∧
    toA (staticClock S) (2 * S.L) (staticConstant S (2 * S.L)) = 3 / 4 * S.M := by
  have hL := (L_pos S).ne'
  have h1 : staticClock S (2 * S.L) = 3 / 4 := by
    unfold staticClock; field_simp; norm_num
  refine ⟨h1, ?_, ?_⟩
  · unfold fdrClock
    congr 1
    field_simp; norm_num
  · simp only [toA, staticConstant]; rw [h1]

/-! ## Axioms -/

#print axioms static_constant_clock
#print axioms static_constant_count_in_A
#print axioms static_constant_missing_share
#print axioms static_constant_clock_differs
#print axioms static_constant_instance

end Proofs.KnownFalse.HiddenStaticConstant
