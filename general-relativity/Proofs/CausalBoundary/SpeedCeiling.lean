import Mathlib

/-!
# The causal boundary and the speed ceiling, at one place, for a frame held there

Module `Proofs.CausalBoundary.SpeedCeiling` (CB-1 to CB-6). Imports Mathlib only.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The author (1 December 2026, msg_999), on the question whether "the region with real, single
readings equals the region where its read speeds stay below C": "If it's an easy proof, let's just
do it now."

**The setting (the math is load bearing; this prose is narrative only, msg_993).** At one place,
`F` is the squared clock rate of the frame held there, read against the far frame A, whatever
arrangement of bodies makes it (one body, several, or none). The frame's clock rate is a solution
`f` of `f ^ 2 = F`. A body passing that place with count `e` (its complete count per unit of its
rest energy, kept along its fall: the gravity paper's premise 3, `γ f = e`) is read by the held
frame at the speed `v` of special relativity at one place, `γ ^ 2 (1 - v ^ 2 / c ^ 2) = 1` (law L2,
derived in task SR-1 from the conservation laws and the author's anchor).

**What is proved.**
* CB-1 `real_single_iff`: the clock relation has a real, positive solution, and exactly one,
  exactly when `0 < F`.
* CB-2 `two_imaginary_of_neg`: for `F < 0` its solutions in ℂ are exactly `± i √(-F)`: two, and
  neither is real (the gravity paper's premise 7, as in PROOF-2's T4.9 for a ratio of clocks).
* CB-3 `read_speed`: with `γ f = e` and special relativity at one place, the read speed is
  `v ^ 2 = c ^ 2 (1 - f ^ 2 / e ^ 2)`.
* CB-4 `speed_below_iff`: `c ^ 2 (1 - F / e ^ 2) < c ^ 2` exactly when `0 < F`, for every count
  `e ≠ 0`.
* CB-5 `speed_at_boundary`: where `F = 0` the read speed is `c`, for every count.
* CB-6 `boundary_one_statement` (the headline): at a place, for a frame held there, "its reading
  is real and single" and "every body it reads there moves slower than C" are one statement.

**Scope (rule 9, in so many words).** This is the statement for a frame HELD at the place (a way
of calculating, msg_723 to msg_725, not a requirement that a frame be at rest), for any
arrangement of bodies. It does not cover a frame that is itself moving: by central result 1 the
causal boundary belongs to the frame and changes with its motion (FIELD-1 `BeyondL.lean`); the
moving frame's statement is not proved here. No light cone is used (msg_988).
-/

namespace Proofs.CausalBoundary

open Complex

/-- CB-1. The clock relation `f ^ 2 = F` has a real positive solution, and exactly one, exactly
when `0 < F`. -/
theorem real_single_iff (F : ℝ) : (∃! f : ℝ, 0 < f ∧ f ^ 2 = F) ↔ 0 < F := by
  constructor
  · rintro ⟨f, ⟨hf, hfF⟩, _⟩
    rw [← hfF]
    positivity
  · intro hF
    refine ⟨Real.sqrt F, ⟨Real.sqrt_pos.mpr hF, Real.sq_sqrt hF.le⟩, ?_⟩
    rintro g ⟨hg, hgF⟩
    rw [← hgF, Real.sqrt_sq hg.le]

/-- CB-2. For `F < 0` the solutions of `z ^ 2 = F` in ℂ are exactly `± i √(-F)`, and neither is
real. -/
theorem two_imaginary_of_neg (F : ℝ) (hF : F < 0) :
    (∀ z : ℂ, z ^ 2 = (F : ℂ) ↔ z = I * (Real.sqrt (-F) : ℂ) ∨ z = -(I * (Real.sqrt (-F) : ℂ))) ∧
      (I * (Real.sqrt (-F) : ℂ)).im ≠ 0 := by
  have hpos : 0 < Real.sqrt (-F) := Real.sqrt_pos.mpr (by linarith)
  have hsq : (I * (Real.sqrt (-F) : ℂ)) ^ 2 = (F : ℂ) := by
    rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring
  refine ⟨fun z => ?_, ?_⟩
  · rw [← hsq]
    exact sq_eq_sq_iff_eq_or_eq_neg
  · simp [hpos.ne']

/-- CB-3. With the count `γ f = e` and special relativity at one place,
`γ ^ 2 (1 - v ^ 2 / c ^ 2) = 1`, the speed the held frame reads is
`v ^ 2 = c ^ 2 (1 - f ^ 2 / e ^ 2)`. -/
theorem read_speed (c f e γ v : ℝ) (hc : 0 < c) (hf : f ≠ 0) (he : e ≠ 0)
    (hcount : γ * f = e) (hSR : γ ^ 2 * (1 - v ^ 2 / c ^ 2) = 1) :
    v ^ 2 = c ^ 2 * (1 - f ^ 2 / e ^ 2) := by
  have hγ : γ = e / f := by field_simp; linarith
  rw [hγ] at hSR
  have hc2 : c ^ 2 ≠ 0 := by positivity
  field_simp at hSR ⊢
  nlinarith [hSR]

/-- CB-4. For every count `e ≠ 0`, the read speed `c ^ 2 (1 - F / e ^ 2)` is below `c ^ 2` exactly
when `0 < F`. -/
theorem speed_below_iff (c e F : ℝ) (hc : 0 < c) (he : e ≠ 0) :
    c ^ 2 * (1 - F / e ^ 2) < c ^ 2 ↔ 0 < F := by
  have he2 : 0 < e ^ 2 := by positivity
  have hc2 : 0 < c ^ 2 := by positivity
  constructor
  · intro h
    have h1 : 0 < c ^ 2 * (F / e ^ 2) := by linarith
    have h2 : 0 < F / e ^ 2 := pos_of_mul_pos_right h1 hc2.le
    exact (div_pos_iff_of_pos_right he2).mp h2
  · intro hF
    have : 0 < c ^ 2 * (F / e ^ 2) := by positivity
    linarith

/-- CB-5. Where `F = 0` the read speed is `c`, for every count. -/
theorem speed_at_boundary (c e : ℝ) : c ^ 2 * (1 - (0 : ℝ) / e ^ 2) = c ^ 2 := by
  simp

/-- CB-6, the headline. At one place, for a frame held there and any arrangement of bodies:
the frame's reading is real and single exactly when every body it reads there (every count
`e ≠ 0`) moves slower than `c`; where `F = 0` the read speed is `c`; and where `F < 0` the clock
relation has two solutions, neither real. -/
theorem boundary_one_statement (c F : ℝ) (hc : 0 < c) :
    ((∃! f : ℝ, 0 < f ∧ f ^ 2 = F) ↔ ∀ e : ℝ, e ≠ 0 → c ^ 2 * (1 - F / e ^ 2) < c ^ 2) ∧
      (∀ e : ℝ, c ^ 2 * (1 - (0 : ℝ) / e ^ 2) = c ^ 2) ∧
      (F < 0 → ∀ z : ℂ, z ^ 2 = (F : ℂ) ↔
        z = I * (Real.sqrt (-F) : ℂ) ∨ z = -(I * (Real.sqrt (-F) : ℂ))) := by
  refine ⟨?_, fun e => speed_at_boundary c e, fun hF => (two_imaginary_of_neg F hF).1⟩
  rw [real_single_iff]
  constructor
  · intro hF e he
    exact (speed_below_iff c e F hc he).mpr hF
  · intro h
    exact (speed_below_iff c 1 F hc one_ne_zero).mp (h 1 one_ne_zero)

/-! ## Axioms -/

#print axioms real_single_iff
#print axioms two_imaginary_of_neg
#print axioms read_speed
#print axioms speed_below_iff
#print axioms speed_at_boundary
#print axioms boundary_one_statement

end Proofs.CausalBoundary
