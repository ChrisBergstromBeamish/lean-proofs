import Mathlib

/-!
# The size of a frame in every dimension: zero work in every direction

Module `Proofs.Frames.FrameSizeND` (FR-5 to FR-7). Imports Mathlib only.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The author (1 December 2026, msg_1007), word for word: "It should be in all 4 dimensions +
internal dimensions if applicable. Check the math though." And: "Any surfaces in the geometry
above."

**The definition, in math (the prose is narrative only, msg_993).** `E` is any real inner-product
space: the four dimensions of M3,1, or those with internal dimensions added. `F x` is the force on a
probe of the frame at `x` (in the time direction, its component is the change of the clock with
time; in an internal direction, the component along that direction, where one is defined) (that
reading of the time direction is UNTRACED and no page uses it: the documents use the places at one
moment). A set
`U` of places is one frame when it is open in `E` (it reaches every direction) and the work along
every short straight path in it is zero; a single place is also a frame (`FrameSize.lean`, FR-4).

**What is proved.**
* FR-5 `zero_work_zero_force_nd`: on an open set, a continuous force whose work along every short
  straight path through each place is zero vanishes at every place of the set, in every
  direction of `E`.
* FR-6 `force_somewhere_no_open_frame`: where the force is not zero at a place, no open set around
  that place is one frame.
* FR-7 `surface_patch_not_open`: a set that lies in one surface of equal clock rate and holds a
  place where the force is not zero is not open (in every real inner-product space); so the
  definition, read in
  every direction, does not admit such a patch as one frame (the loophole of the one-line reading).

**Scope.** The statements hold in every finite or infinite dimension of a real inner-product space;
"internal dimensions if applicable" means: where a force component along that direction is defined.
The statements use the work along paths only.

The premise of general relativity these bear on: that one frame, with one clock rate, serves a
region or a body where a force acts. On every open set, zero work between its parts is no force at
all, and the places of equal clock rate through a place with a force hold no open set.

Added 4 December 2026 after the review REV-12 (R12-87), at the end of the file:
`zero_work_iff_zero_force_nd`, FR-5 with its converse.
-/

namespace Proofs.Frames

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- FR-5. On an open set, a continuous force whose work along every short straight path through
each place is zero vanishes at every place, in every direction. -/
theorem zero_work_zero_force_nd (U : Set E) (hU : IsOpen U) (F : E → E) (hF : ContinuousOn F U)
    (hwork : ∀ x ∈ U, ∀ e : E, ∀ᶠ t in 𝓝 (0 : ℝ),
      ∫ s in (0 : ℝ)..t, @inner ℝ E _ (F (x + s • e)) e = 0) :
    ∀ x ∈ U, F x = 0 := by
  intro x hx
  -- the line through x in the direction e = F x
  set e := F x with he
  -- the set of s with x + s • e ∈ U is open and contains 0
  have hline : Continuous (fun s : ℝ => x + s • e) := by continuity
  have hV : IsOpen ((fun s : ℝ => x + s • e) ⁻¹' U) := hU.preimage hline
  have h0V : (0 : ℝ) ∈ (fun s : ℝ => x + s • e) ⁻¹' U := by simp [hx]
  have hcont : ContinuousOn (fun s : ℝ => @inner ℝ E _ (F (x + s • e)) e)
      ((fun s : ℝ => x + s • e) ⁻¹' U) := by
    have h1 : ContinuousOn (fun s : ℝ => F (x + s • e)) ((fun s : ℝ => x + s • e) ⁻¹' U) :=
      hF.comp hline.continuousOn (fun s hs => hs)
    exact h1.inner continuousOn_const
  have hderiv : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, @inner ℝ E _ (F (x + s • e)) e)
      (@inner ℝ E _ (F (x + (0 : ℝ) • e)) e) 0 :=
    intervalIntegral.integral_hasDerivAt_right (IntervalIntegrable.refl)
      (hcont.stronglyMeasurableAtFilter hV 0 h0V)
      (hcont.continuousAt (hV.mem_nhds h0V))
  have hzero : (fun t => ∫ s in (0 : ℝ)..t, @inner ℝ E _ (F (x + s • e)) e) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ) := hwork x hx e
  have h2 := (hderiv.congr_of_eventuallyEq hzero.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simp only [zero_smul, add_zero] at h2
  rw [← he] at h2
  exact inner_self_eq_zero.mp h2

/-- FR-6. Where the force is not zero at a place, no open set around that place is one frame. -/
theorem force_somewhere_no_open_frame (U : Set E) (hU : IsOpen U) (F : E → E)
    (hF : ContinuousOn F U) (x₀ : E) (hx₀ : x₀ ∈ U) (hF0 : F x₀ ≠ 0) :
    ¬ ∀ x ∈ U, ∀ e : E, ∀ᶠ t in 𝓝 (0 : ℝ),
      ∫ s in (0 : ℝ)..t, @inner ℝ E _ (F (x + s • e)) e = 0 := by
  intro hwork
  exact hF0 (zero_work_zero_force_nd U hU F hF hwork x₀ hx₀)

/-- FR-7. A set that lies in one level surface `{y | φ y = φ x₀}` of a function `φ` whose
derivative at `x₀` is not zero is not a neighbourhood of `x₀`: it does not reach every direction.
(With `φ` the clock rate at one moment, a patch of one surface of equal clock rate that holds a place
where the force is not zero is not open, since an open set that holds `x₀` is a neighbourhood of
`x₀`; so it is not one frame in every direction. The statement holds in every real inner-product
space; no number of dimensions is a hypothesis.) -/
theorem surface_patch_not_open (φ : E → ℝ) (x₀ : E) (φ' : E →L[ℝ] ℝ)
    (hφ : HasFDerivAt φ φ' x₀) (hne : φ' ≠ 0) (S : Set E) (hS : S ⊆ {y | φ y = φ x₀}) :
    S ∉ 𝓝 x₀ := by
  intro hS0
  -- φ is constant near x₀, so its derivative there is zero
  have hev : φ =ᶠ[𝓝 x₀] fun _ => φ x₀ := by
    filter_upwards [hS0] with y hy using hS hy
  have h1 := hφ.congr_of_eventuallyEq hev.symm
  have h2 := h1.unique (hasFDerivAt_const (φ x₀) x₀)
  exact hne h2

/-! ## Axioms -/

#print axioms zero_work_zero_force_nd
#print axioms force_somewhere_no_open_frame
#print axioms surface_patch_not_open

end Proofs.Frames

/-! ## Added 4 December 2026 (REV-12, R12-87): FR-5 with its converse

Added at the end of the file. It goes with
`zero_work_zero_force_nd` into a general file when that statement is moved (LEAN-OPEN, LO-16).
-/

namespace Proofs.Frames

open Set Filter Topology

/-- **FR-5 with its converse** (REV-12, R12-87; the page's "is the same as"). On an open set `U` of
every real inner-product space, a continuous force does zero work along every short straight path
through every place exactly when it is zero at every place. The forward direction is
`zero_work_zero_force_nd`; the converse: a force that is zero on `U` does zero work along every
segment that stays in `U`. Mathematics. Class: every real inner-product space (every number of
dimensions), every open set, every continuous force. The premise of general relativity it bears
on: as the module's. Member: the zero force on every set meets the left side (and, by the
statement, only zero forces do). -/
theorem zero_work_iff_zero_force_nd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Set E) (hU : IsOpen U) (F : E → E) (hF : ContinuousOn F U) :
    (∀ x ∈ U, ∀ e : E, ∀ᶠ t in 𝓝 (0 : ℝ),
      ∫ s in (0 : ℝ)..t, @inner ℝ E _ (F (x + s • e)) e = 0) ↔ ∀ x ∈ U, F x = 0 := by
  constructor
  · exact zero_work_zero_force_nd U hU F hF
  · intro h0 x hx e
    have hline : Continuous (fun s : ℝ => x + s • e) := by continuity
    have hV : IsOpen ((fun s : ℝ => x + s • e) ⁻¹' U) := hU.preimage hline
    have h0V : (0 : ℝ) ∈ (fun s : ℝ => x + s • e) ⁻¹' U := by simp [hx]
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV 0 h0V
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
    apply intervalIntegral.integral_zero_ae
    refine Eventually.of_forall fun s hs => ?_
    have hs' : s ∈ Metric.ball (0 : ℝ) r := by
      rw [Set.uIoc] at hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht ⊢
      rcases le_total 0 t with h | h
      · rw [min_eq_left h, max_eq_right h] at hs
        rw [abs_lt] at ht ⊢
        constructor <;> linarith [hs.1, hs.2]
      · rw [min_eq_right h, max_eq_left h] at hs
        rw [abs_lt] at ht ⊢
        constructor <;> linarith [hs.1, hs.2]
    rw [h0 _ (hball hs'), inner_zero_left]

end Proofs.Frames

#print axioms Proofs.Frames.zero_work_iff_zero_force_nd
