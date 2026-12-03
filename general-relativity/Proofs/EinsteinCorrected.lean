import Mathlib
import Proofs.FieldEquations.OneBody

/-!
# Einstein's derivation, corrected: the function in the place of the constant

Module `Proofs.EinsteinCorrected`. Imports Mathlib and `Proofs.FieldEquations.OneBody` only.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The author (1 December 2026, msg_973): "GR and Einstein was right. He just made a small math
error because a variably was smuggled in as a result of compact notation which made it hard to
spot." The error on file (PROOF-2's statement contract) is the hidden static constant: one count
for the source, fixed far away and the same for every frame, where the count as each frame reads
it, `𝓜/f`, belongs.

This module puts the two side by side, one body at rest, outside `L`, in the family of laws that
hold the count `𝓜/fⁿ` (`n = 0` is the constant, `n = 1` the count as the frame reads it), with
premise 3's clock step and the ruler `1/f` of OB-4:

* EC-0 `exists_clock_ne_one`: wherever such a law acts, some clock differs from A's.
* EC-1 `count_closes_iff_einstein_vacuum`: the count closes exactly when general relativity's own
  `R₀₀ = 0` holds. Conservation and Einstein's vacuum equation pick the same law.
* EC-2 `static_constant_fails_both`: the constant (`n = 0`) breaks the count, and its clock is not
  a solution of Einstein's own `R₀₀ = 0`.
* EC-3 `function_keeps_both`: the count as the frame reads it (`n = 1`) keeps the count and
  satisfies `R₀₀ = 0`.
* EC-4 `einstein_corrected`: the corrected result. The clock `√(1 − L/r)` with the ruler `1/f`
  satisfies every component of `R_μν = 0` outside `L`, keeps the count, and the constant cannot
  keep it.

General relativity's `R_μν` is on the comparison side: it is a premise of no result here. The
clock step, the ruler of OB-4 (special relativity at one place, IMPORT) and the law with a count
are the inputs of PROOF-2 and FIELD-1, at the labels given there.
-/

open Filter Topology

namespace Proofs.FieldEquations

open Proofs.KnownFalse
open Proofs.KnownFalse.HiddenStaticConstant

/-- EC-0. With the clock step and a law that holds a positive count, the clock is not A's at every
place: some clock differs from 1. -/
theorem exists_clock_ne_one (S : Setting) (n : ℕ) (f g : ℝ → ℝ) (r₀ : ℝ) (hr₀ : 0 ≤ r₀)
    (hstep : ClockStep S f g r₀)
    (hlaw : LawOfGravity S (fun r => S.M / f r ^ n) g r₀) : ∃ r, r₀ < r ∧ f r ≠ 1 := by
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  have hr : r₀ < r₀ + 1 := by linarith
  have hr0 : 0 < r₀ + 1 := by linarith
  have hev : f =ᶠ[𝓝 (r₀ + 1)] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using h x hx
  have h1 := (hstep (r₀ + 1) hr).congr_of_eventuallyEq hev.symm
  have h2 := h1.unique (hasDerivAt_const (r₀ + 1) (1 : ℝ))
  rw [hlaw (r₀ + 1) hr] at h2
  simp only at h2
  rw [h (r₀ + 1) hr] at h2
  have hG := S.hG
  have hM := S.hM
  have hc := S.hc
  have : 0 < S.G * (S.M / 1 ^ n) / (r₀ + 1) ^ 2 / S.c ^ 2 := by
    rw [one_pow, div_one]
    positivity
  linarith

/-- EC-1. For the law holding `𝓜/fⁿ`, with the clock step and the ruler `1/f`: the count closes
(the count in each frame's law, converted to A's units, is the one count) exactly when general
relativity's own vacuum equation `R₀₀ = 0` holds. Both hold exactly for `n = 1`. -/
theorem count_closes_iff_einstein_vacuum (S : Setting) (n : ℕ) (f g : ℝ → ℝ) (r₀ : ℝ)
    (hr₀ : 0 ≤ r₀) (hpos : ∀ r, r₀ < r → 0 < f r) (hstep : ClockStep S f g r₀)
    (hlaw : LawOfGravity S (fun r => S.M / f r ^ n) g r₀) (x : X4) (hx : x ∈ region r₀) :
    CountCloses S f (fun r => S.M / f r ^ n) r₀ ↔
      ricci (roundMetric S.c f (rulerOf f)) x 0 0 = 0 :=
  (countCloses_power_iff S n f r₀ hpos
      (exists_clock_ne_one S n f g r₀ hr₀ hstep hlaw)).trans
    (ricci00_every_power S n f g r₀ hr₀ hpos hstep hlaw x hx).2.symm

/-- EC-2. The hidden static constant, one count `𝓜` in every frame's law: with the clock step and
the ruler `1/f`, the count does not close, and the clock it gives is not a solution of Einstein's
own `R₀₀ = 0`. -/
theorem static_constant_fails_both (S : Setting) (f g : ℝ → ℝ) (r₀ : ℝ) (hr₀ : 0 ≤ r₀)
    (hpos : ∀ r, r₀ < r → 0 < f r) (hstep : ClockStep S f g r₀)
    (hlaw : LawOfGravity S (staticConstant S) g r₀) (x : X4) (hx : x ∈ region r₀) :
    ¬ CountCloses S f (staticConstant S) r₀ ∧
      ricci (roundMetric S.c f (rulerOf f)) x 0 0 ≠ 0 := by
  have hfun : (fun r => S.M / f r ^ 0) = staticConstant S := by
    funext r
    simp [staticConstant]
  have hlaw0 : LawOfGravity S (fun r => S.M / f r ^ 0) g r₀ := by
    rw [hfun]
    exact hlaw
  have hne := exists_clock_ne_one S 0 f g r₀ hr₀ hstep hlaw0
  have hiff := countCloses_power_iff S 0 f r₀ hpos hne
  have hric := (ricci00_every_power S 0 f g r₀ hr₀ hpos hstep hlaw0 x hx).2
  rw [hfun] at hiff
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact absurd (hiff.mp h) (by norm_num)
  · exact absurd (hric.mp h) (by norm_num)

/-- EC-3. The count as each frame reads it, `𝓜/f`, in every frame's law: with the clock step and
the ruler `1/f`, the count closes and Einstein's `R₀₀ = 0` holds. -/
theorem function_keeps_both (S : Setting) (f g : ℝ → ℝ) (r₀ : ℝ) (hr₀ : 0 ≤ r₀)
    (hpos : ∀ r, r₀ < r → 0 < f r) (hstep : ClockStep S f g r₀)
    (hlaw : LawOfGravity S (countRead S f) g r₀) (x : X4) (hx : x ∈ region r₀) :
    CountCloses S f (countRead S f) r₀ ∧
      ricci (roundMetric S.c f (rulerOf f)) x 0 0 = 0 := by
  have hfun : (fun r => S.M / f r ^ 1) = countRead S f := by
    funext r
    simp [countRead]
  have hlaw1 : LawOfGravity S (fun r => S.M / f r ^ 1) g r₀ := by
    rw [hfun]
    exact hlaw
  have hne := exists_clock_ne_one S 1 f g r₀ hr₀ hstep hlaw1
  have hiff := countCloses_power_iff S 1 f r₀ hpos hne
  have hric := (ricci00_every_power S 1 f g r₀ hr₀ hpos hstep hlaw1 x hx).2
  rw [hfun] at hiff
  exact ⟨hiff.mpr rfl, hric.mpr rfl⟩

/-- EC-4. The corrected result (the derivation is OB-6, `oneBody_clock`). With the count as each frame reads it, the clock
`f = √(1 − L/r)` and the ruler `B = 1/f` satisfy every component of Einstein's `R_μν = 0` outside
`L`, and the count closes at every place there. With the hidden static constant in its place, no
clock keeps the count. -/
theorem einstein_corrected (S : Setting) :
    (∀ x ∈ region S.L, ∀ μ ν, ricci (roundMetric S.c (fdrClock S) (fdrB S)) x μ ν = 0) ∧
      CountCloses S (fdrClock S) (countRead S (fdrClock S)) S.L ∧
      ¬ StaticConstantKeepsCount S :=
  ⟨fun x hx μ ν => fdr_ricci_zero S x hx μ ν,
    fun r hr => toA_countRead S (fdrClock S) r (fdrClock_pos S r hr).ne',
    not_staticConstantKeepsCount S⟩

/-! ## Axioms -/

#print axioms exists_clock_ne_one
#print axioms count_closes_iff_einstein_vacuum
#print axioms static_constant_fails_both
#print axioms function_keeps_both
#print axioms einstein_corrected

end Proofs.FieldEquations
