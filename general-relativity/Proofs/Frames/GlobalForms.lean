import Mathlib
import Proofs.HiddenStaticConstant.Basic
import Proofs.Frames.FrameSize

/-!
# The global forms of special relativity's two postulates hold only where no force acts

Module `Proofs.Frames.GlobalForms` (GL-1 to GL-6). Imports Mathlib,
`Proofs.HiddenStaticConstant.Basic` (the setting and the f · dr clock) and
`Proofs.Frames.FrameSize` (FR-2).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The author (1 December 2026, msg_1006), word for word, on the session's line "Textbook special
relativity smuggles the global version in.": "If this is true, then we need to be VERY explicit
about this. We need to present a lean proof that proves this."

**The two postulates, in their two forms (the prose is narrative only, msg_993).**
* Light. LOCAL: the frame at a place reads light passing that place at `C` on its own clock and
  ruler (`dℓ/dτ = C`; the author, msg_1004: "It's local"). GLOBAL: any frame reads light at `C`
  at any place, for example the far frame `A` reading light near a body.
* Sameness of frames. LOCAL: within one frame (a set of places with zero work between any two,
  `FrameSize.lean`) the change of frame is the same at every place. GLOBAL: a frame's origin moved
  to any place gives a frame with the same clock rate.

**What is proved.** With the f · dr clock and rulers of a place (clock rate `f`, the ruler along
the force stretched by `1 / f`, the rulers across it unchanged):
* GL-1 `far_reads_local_light`: light read at `C` locally is read by `A` at `C f²` along the force
  and at `C f` across it.
* GL-2 `global_light_iff`: `A` reads that light at `C` in both directions exactly when `f = 1`.
* GL-3 `global_light_fails_near_body`: around one body, at every place outside `L`, `A` reads it
  at `C (1 - L / r) < C` along the radius: the global light form fails.
* GL-4 `global_frame_fails_near_body`: around one body, at every place outside `L`, the clock rate
  is not `1`: the global sameness of frames fails.
* GL-5 `same_clock_iff_no_force`: on a stretch of places, with premise 3's clock step, the clock
  rate is the same at every place exactly when no force acts there (FR-2 and its converse).
* GL-6 `global_forms_iff_no_force` (the headline): on a stretch where the clock reads `1` at one
  place, both global forms hold at every place of the stretch exactly when no force acts there.

**Scope (no watering down, in so many words).** Textbook special relativity is set where no force acts: its
global forms hold there, and nothing here says otherwise. What is proved is that the global forms
fail wherever a force acts, while the local forms hold there; carrying the global forms to such a
place is the smuggling. General relativity's own local clause states the local forms only.
-/

namespace Proofs.Frames

open Set
open Proofs.KnownFalse.HiddenStaticConstant

/-- GL-1. With the local clock rate `f > 0`, the ruler along the force stretched by `1 / f` and
the rulers across it unchanged, light read at `C` locally is read by the far frame at `C f²` along
the force and at `C f` across it. Here `u` and `w` are the far frame's readings (grid length per
far-clock time); the local readings are `u / f²` and `w / f`. -/
theorem far_reads_local_light (C f u w : ℝ) (hf : 0 < f) :
    (u / f ^ 2 = C ↔ u = C * f ^ 2) ∧ (w / f = C ↔ w = C * f) := by
  have hf2 : f ^ 2 ≠ 0 := by positivity
  constructor
  · constructor
    · intro h; field_simp at h; linarith
    · intro h; rw [h]; field_simp
  · constructor
    · intro h; field_simp at h; linarith
    · intro h; rw [h]; field_simp

/-- GL-2. The far frame reads locally-`C` light at `C` along the force and across it exactly when
the clock rate there is `1`. -/
theorem global_light_iff (C f : ℝ) (hC : 0 < C) (hf : 0 < f) :
    (C * f ^ 2 = C ∧ C * f = C) ↔ f = 1 := by
  constructor
  · rintro ⟨_, h2⟩
    have : C * (f - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  · intro h
    subst h
    constructor <;> ring

/-- GL-3. Around one body, at every place outside `L`, the far frame reads radial light (locally
`C`) at `C (1 - L / r)`, which is less than `C`: the global light form fails there. -/
theorem global_light_fails_near_body (S : Setting) (C r : ℝ) (hC : 0 < C) (hr : S.L < r) :
    C * fdrClock S r ^ 2 = C * (1 - S.L / r) ∧ C * fdrClock S r ^ 2 < C := by
  have hL := L_pos S
  have hr0 : 0 < r := hL.trans hr
  have hpos : 0 ≤ 1 - S.L / r := by
    rw [sub_nonneg, div_le_one hr0]; exact hr.le
  have hsq : fdrClock S r ^ 2 = 1 - S.L / r := by
    unfold fdrClock; rw [Real.sq_sqrt hpos]
  refine ⟨by rw [hsq], ?_⟩
  rw [hsq]
  have : 0 < S.L / r := div_pos hL hr0
  nlinarith

/-- GL-4. Around one body, at every place outside `L`, the clock rate is not `1`: a frame's origin
moved from far away to that place does not keep the far frame's clock rate. -/
theorem global_frame_fails_near_body (S : Setting) (r : ℝ) (hr : S.L < r) :
    fdrClock S r ≠ 1 ∧ fdrClock S r < 1 := by
  have hL := L_pos S
  have hr0 : 0 < r := hL.trans hr
  have hlt : 1 - S.L / r < 1 := by
    have : 0 < S.L / r := div_pos hL hr0
    linarith
  have hpos : 0 ≤ 1 - S.L / r := by
    rw [sub_nonneg, div_le_one hr0]; exact hr.le
  have h1 : fdrClock S r < 1 := by
    unfold fdrClock
    have h := Real.sqrt_lt_sqrt hpos hlt
    rwa [Real.sqrt_one] at h
  exact ⟨h1.ne, h1⟩

/-- GL-5. Along a path (a real parameter `s`, as in `same_clock_iff_fdr_integral_zero`), with the
clock step `f' = g / c²` on an open stretch `(a, b)` (`c ≠ 0`; DERIVED from A3.1 and A3.2,
`clockStep_from_conservation`, with `g` the clock rate times the work reading along the path): the
clock rate is the same at every point of the stretch exactly when `g` is zero there. In one
distance coordinate no force acts there; in more, the force has no component along the path there
(no force at all on an open set: `zero_work_zero_force_nd`, every direction). No positivity of `f`
and no continuity of `g` is used. -/
theorem same_clock_iff_no_force (f g : ℝ → ℝ) (c a b : ℝ) (hc : c ≠ 0)
    (hstep : ∀ x ∈ Ioo a b, HasDerivAt f (g x / c ^ 2) x) :
    (∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, f x = f y) ↔ ∀ x ∈ Ioo a b, g x = 0 := by
  constructor
  · intro hsame x hx
    have hev : f =ᶠ[nhds x] fun _ => f x := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (hsame x hx y hy).symm
    have h1 := (hstep x hx).congr_of_eventuallyEq hev.symm
    have h2 := h1.unique (hasDerivAt_const x (f x))
    have hc2 : c ^ 2 ≠ 0 := by positivity
    field_simp at h2
    linarith
  · intro hg
    exact zero_force_same_clock f g c a b hstep hg

/-- GL-6, the headline. On a stretch of places where the clock reads `1` at one place `x₀`, with
premise 3's clock step: both global forms hold at every place of the stretch (the clock rate is
`1` there, so the far frame reads locally-`C` light at `C` in both directions, and every place
keeps the far frame's clock rate) exactly when no force acts on the stretch. -/
theorem global_forms_iff_no_force (f g : ℝ → ℝ) (c C a b x₀ : ℝ) (hc : c ≠ 0) (hC : 0 < C)
    (hx₀ : x₀ ∈ Ioo a b) (hf₀ : f x₀ = 1) (hfpos : ∀ x ∈ Ioo a b, 0 < f x)
    (hstep : ∀ x ∈ Ioo a b, HasDerivAt f (g x / c ^ 2) x) :
    (∀ x ∈ Ioo a b, f x = 1 ∧ C * f x ^ 2 = C ∧ C * f x = C) ↔ ∀ x ∈ Ioo a b, g x = 0 := by
  constructor
  · intro h
    refine (same_clock_iff_no_force f g c a b hc hstep).mp ?_
    intro x hx y hy
    rw [(h x hx).1, (h y hy).1]
  · intro hg x hx
    have hsame := (same_clock_iff_no_force f g c a b hc hstep).mpr hg
    have h1 : f x = 1 := by rw [hsame x hx x₀ hx₀, hf₀]
    exact ⟨h1, (global_light_iff C (f x) hC (hfpos x hx)).mpr h1⟩

/-! ## Axioms -/

#print axioms far_reads_local_light
#print axioms global_light_iff
#print axioms global_light_fails_near_body
#print axioms global_frame_fails_near_body
#print axioms same_clock_iff_no_force
#print axioms global_forms_iff_no_force

end Proofs.Frames
