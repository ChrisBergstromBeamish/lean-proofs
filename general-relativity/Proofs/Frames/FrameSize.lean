import Mathlib

/-!
# The size of a frame of reference: zero work between its places

Module `Proofs.Frames.FrameSize` (FR-1 to FR-4). Imports Mathlib only.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The author (1 December 2026, msg_1005), word for word: "I think the easy way to solve this is
define the size of a frame of reference. The easiest way to do this is to say that it exists at on
point in space. The integral of f dot dr over any surface within the frame of reference must be
zero (this is actually the definition Einstien used either implicity or explicitly)."

**The definition, in math (the prose is narrative only, msg_993).** Along a line through a place,
`F x` is the force on a probe of the frame at `x` (the force per unit count that holds it there;
for gravity the holding acceleration `g`). A set of places is one frame when the work between any
two of its places is zero: `∫ s in x..y, F s = 0` for all `x`, `y` in it. A single place is always
a frame (the integral from a place to itself is zero).

**What is proved.**
* FR-1 `zero_work_zero_force`: on an open interval, a continuous force with zero work between
  every two of its places is zero at every place of it.
* FR-2 `zero_force_same_clock`: with premise 3's clock step `f' = g / c ^ 2` and no force on an
  interval, the clock rate is the same at every place of it. So inside one frame the change of
  frame is the same at every place (the global reading of the frame-independence axiom holds
  within a frame, and only there).
* FR-3 `force_somewhere_no_extent`: where the force is not zero at a place, no open interval
  around that place is one frame: the frame there has no extent along the line; it is the place.
* FR-4 `point_is_frame`: one place is always a frame.

**Scope.** Along one line (each line through a place, separately). Whether "over any surface" in
the author's words means every path, or every closed loop, the statements here use the work
between any two places, which covers both. No light cone is used (msg_988).
-/

namespace Proofs.Frames

open Set Filter Topology

/-- FR-1. On an open interval, a continuous force whose work between every two of its places is
zero vanishes at every place of the interval. -/
theorem zero_work_zero_force (F : ℝ → ℝ) (a b : ℝ) (hF : ContinuousOn F (Ioo a b))
    (hwork : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, ∫ s in x..y, F s = 0) :
    ∀ x ∈ Ioo a b, F x = 0 := by
  intro x hx
  have hnhds : Ioo a b ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
  have hderiv : HasDerivAt (fun y => ∫ s in x..y, F s) (F x) x :=
    intervalIntegral.integral_hasDerivAt_right (IntervalIntegrable.refl)
      (hF.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hF.continuousAt hnhds)
  have hzero : (fun y => ∫ s in x..y, F s) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hnhds] with y hy using hwork x hx y hy
  have h2 := hderiv.congr_of_eventuallyEq hzero.symm
  exact h2.unique (hasDerivAt_const x (0 : ℝ))

/-- FR-2. With premise 3's clock step `f' = g / c ^ 2` on an open interval and no force there,
the clock rate is the same at every place of the interval. -/
theorem zero_force_same_clock (f g : ℝ → ℝ) (c a b : ℝ)
    (hstep : ∀ x ∈ Ioo a b, HasDerivAt f (g x / c ^ 2) x)
    (hg : ∀ x ∈ Ioo a b, g x = 0) :
    ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, f x = f y := by
  have hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x := by
    intro x hx
    have := hstep x hx
    rwa [hg x hx, zero_div] at this
  intro x hx y hy
  exact IsOpen.is_const_of_deriv_eq_zero (f := f) isOpen_Ioo
    (convex_Ioo a b).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv) hx hy

/-- FR-3. Where the force is not zero at a place, no open interval around that place is one
frame: the frame there has no extent along the line. -/
theorem force_somewhere_no_extent (F : ℝ → ℝ) (x₀ : ℝ) (hF0 : F x₀ ≠ 0)
    (a b : ℝ) (hx₀ : x₀ ∈ Ioo a b) (hF : ContinuousOn F (Ioo a b)) :
    ¬ ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, ∫ s in x..y, F s = 0 := by
  intro hwork
  exact hF0 (zero_work_zero_force F a b hF hwork x₀ hx₀)

/-- FR-4. One place is always a frame: the work from a place to itself is zero. -/
theorem point_is_frame (F : ℝ → ℝ) (x : ℝ) : ∀ y ∈ ({x} : Set ℝ), ∀ z ∈ ({x} : Set ℝ),
    ∫ s in y..z, F s = 0 := by
  intro y hy z hz
  rw [mem_singleton_iff] at hy hz
  subst hy hz
  simp

/-! ## Axioms -/

#print axioms zero_work_zero_force
#print axioms zero_force_same_clock
#print axioms force_somewhere_no_extent
#print axioms point_is_frame

end Proofs.Frames
