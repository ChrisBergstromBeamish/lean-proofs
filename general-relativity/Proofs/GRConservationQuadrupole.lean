import Mathlib
import Proofs.GRConservation

/-!
# GRC-7: general relativity's closed-surface test passes a clock that no move of the body gives

The clock has a point quadrupole added at a body. "No move of the body gives" is carried in two
forms: at first order for every arrangement (`quadrupole_no_first_order_move`), and exactly for
one body (`quad_one_body_ne_one_body`). "Closed-surface test" names general relativity's test; the
statements carry its local form and the far total, and no closed surface and no integral.

Module `Proofs.GRConservationQuadrupole`. Imports Mathlib and `Proofs.GRConservation`, whose
objects it uses as they are: `E3`, `gridDist`, `pointSum`, `countLength`, `lap3`, `lapBeltrami`,
`heldRulers`, `ray`, `lawSum`, `CountLawOnRay`, `fdrRoot`, `dipole`.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The author (3 December 2026), word for word: "Let's do the proof."

## Why

GRC-4 (`closed_surface_test_passes_without_count`) adds a point dipole at one body to the
f · dr clock of the bodies. The independent review of that module (REV-4, section 4, under
"GRC-4") found that, to first order in `ε`, the dipole clock is the f · dr clock of the same body
moved by `−ε/L_bb` along the axis. In its words: "The stronger fair form uses a term that no move
of a body removes (a point quadrupole)." This module is GRC-4 with that term. Its section 6 makes
the review's finding exact (the dipole term is the first-order change of the one-body clock under
a move of the body) and proves the point of the module (the quadrupole term is the first-order
change under no move).

## The test and the law

* General relativity's second form of its conservation test (comparison side, IMPORT; the object
  under test, a premise of no result here): the total inside every closed surface. In empty
  space its local form is `∇²F = 0` in the grid for the squared clock `F`, with the same total
  far away, `|x| (1 − F) → Σₐ Lₐ`. On the rulers `heldRulers` the local form is `Δ_h f = 0` for
  the clock rate `f = √F`. That this is general relativity's `R₀₀ = 0` in empty space is general
  relativity's own reading (IMPORT, comparison side; the identity `R₀₀ = f Δ_h f` is not
  formalized). It is stated and never assumed.
* The law the test is set against (`CountLawOnRay`, from GRC-4), at each place of a ray: the
  clock step (`hstep`: premise 3, HINT); the law of gravity with the amounts of energy that the
  observer at that place reads, `n = 1` (`hlaw`: CS-P14, HINT); and the clock rate tending to 1
  at infinite distance (`hfar`: D7, DEFINITION).

## The clock

`F_q(y) = 1 − Σₐ Lₐ/|y − xₐ| + ε (3 (y − x_bb)₁² − |y − x_bb|²)/|y − x_bb|⁵`, with
`Lₐ = 2G𝓜ₐ/c²` (`countLength`) and `𝓜ₐ` the amount of energy of body `a`: the f · dr clock of
the bodies (`pointSum`) with a point quadrupole of strength `ε` at the body `bb`, along the first
axis of the grid (`quadrupole`, `quadClock`; clock rate `quadRoot`). A definition: the example on
which the test is tried. The module does not state that any arrangement has this clock.

## What is stated

For every finite arrangement of bodies, every body `bb` and every `ε ≠ 0` (statements 1 and 2,
`quad_held_lapBeltrami` and `exists_quad_held_region` hold for every `ε`):

1. The test's local form passes. `lap3_quadrupole`, `lap3_quadClock`: `∇²F_q = 0` in the grid at
   every place off the bodies.
2. The same far total. `quadClock_far_total`: `|x| (1 − F_q) → Σₐ Lₐ`.
3. The law of gravity with the amounts each observer reads fails.
   `quadrupole_fails_amount_law_on_ray`: for every `T` and every holding acceleration `gHold`,
   the hypotheses of `CountLawOnRay` do not hold together for `√F_q` along the ray from the body
   `bb` along the first axis. On that ray the added term is `2ε/t³` (`quadrupole_ray`). The
   hypotheses are not empty: the f · dr clock meets them on the same ray (GRC-4's
   `fdr_passes_count_on_ray`).
4. The test's local form on the rulers `heldRulers`. `quad_held_lapBeltrami`: `Δ_h √F_q = 0` on
   every open set off the bodies on which `F_q > 0` and the gradient of `F_q` is not zero.
   `exists_quad_held_region`: around every place with those properties there is such a set.
   `quad_one_body_held_region`: for one body and `ε ≠ 0` such a set exists and is not empty.
5. Moving the body.
   * (a) `hasDerivAt_moved_body`: the first-order change of the one-body clock `1 − L/|y − q|`
     when the body is moved from `p` to `q = p + s v` (the derivative in `s` at `s = 0`) is
     `−L (v · (y − p))/|y − p|³`. `dipole_is_first_order_move`: for `L ≠ 0`, GRC-4's dipole term
     `ε (y − p)₁/|y − p|³` is that change for the move `v = −(ε/L) e₁`.
   * (b) `quadrupole_no_first_order_move`: for `ε ≠ 0` there is no `v` and no real `k` with
     `quadrupole ε p y = k (v · (y − p))/|y − p|³` at every place `y ≠ p`.
     `quadrupole_not_change_under_move`: so for no amount `L` and no move `v` is the quadrupole
     term the first-order change of (a).
   * (c) `quad_one_body_ne_one_body`: for `ε ≠ 0`, the one-body quadrupole clock is not the
     one-body clock `1 − L'/|y − p'|` of any amount `L'` at any place `p'`.
6. The bundle `closed_surface_test_passes_quadrupole`, and for one body
   `closed_surface_test_passes_quadrupole_one_body`, with the conjuncts written out for that body.
   `quad_one_body_axis_difference`: a reading that separates the two clocks of one body.

## The premises, at their labels

* General relativity's second test, its local form and the far total: IMPORT, comparison side;
  the object under test.
* The reading of `Δ_h f = 0` as `R₀₀ = 0`: IMPORT, comparison side; general relativity's own
  reading, not formalized, stated and never assumed.
* The clock step `hstep` (premise 3): HINT. The law with the amounts each observer reads, `n = 1`
  (`hlaw`, CS-P14): HINT. The clock rate tending to 1 at infinite distance (`hfar`, D7):
  DEFINITION. They enter statement 3 only: as the hypotheses that do not hold together for `√F_q`,
  and that the f · dr clock meets on the same ray.
* For more than one body the law in `CountLawOnRay` is the sum on rulers carried over from one
  body (UNTRACED), and `published_sum_cannot_give_both` (`Proofs/FieldEquations/TwoBodyCount.lean`)
  shows that this sum parts from the amount of energy of a pair at the order `q₁q₂`. For one body
  nothing here depends on that.
* The rulers `heldRulers` (CS-P15): DERIVED for one body, carried over for several bodies
  (UNTRACED). The operator `lapBeltrami` is mathematics.
* The grid, `lap3`, the quadrupole, and statements 1, 2 and 5: mathematics (definitions,
  derivatives, limits and algebra). They rest on none of the premises above.

## What the module does not show

* No closed surface and no integral is in any statement. The module carries the test's local
  form (`lap3 = 0` at every place off the bodies) and the far total.
* The identity `R₀₀ = f Δ_h f`, and the other components of `R_μν` for this clock.
* Statement 3 is for the amounts of energy of these bodies at these places, along one ray; it
  quantifies over `T` and `gHold` only. It is not proved here that the law with other amounts,
  or with the bodies at other places, fails along the ray. For one body, 5 (c) is the statement
  at every place: `F_q` is no one-body clock, of any amount at any place.
* 5 (b) is about the first-order change. For two or more bodies the exact form (no finite move
  of the body `bb` gives `F_q`) is not proved here; 5 (c) proves it for one body.
* The review's statement that the dipole clock and the clock of the moved body differ at the
  order `ε²` is not formalized here.
* For two or more bodies it is not proved that a set `W` with the hypotheses of statement 4
  exists.
* `quadRoot` is `Real.sqrt` of `F_q`, which Lean sets to 0 where `F_q < 0`. Statement 3 is
  proved from places far along the ray, where `F_q > 0`; statement 4 asks for `F_q > 0` on `W`.
* Clocks that do not change in time only.
-/

open Filter Topology

namespace Proofs.GRConservation

open Proofs.KnownFalse
open Proofs.KnownFalse.HiddenStaticConstant
open Proofs.FieldEquations

/-! ## 1. The clock with a point quadrupole at one body -/

/-- A point quadrupole of strength `ε` at `p`, along the first axis of the grid:
`ε (3 (y − p)₁² − |y − p|²)/|y − p|⁵`. A definition. -/
noncomputable def quadrupole (ε : ℝ) (p : E3) (y : E3) : ℝ :=
  ε * (3 * (y 0 - p 0) ^ 2 - gridDist y p ^ 2) / gridDist y p ^ 5

/-- The clock with a point quadrupole at the body `bb`:
`F_q(y) = 1 − Σₐ Lₐ/|y − xₐ| + ε (3 (y − x_bb)₁² − |y − x_bb|²)/|y − x_bb|⁵`. A definition. -/
noncomputable def quadClock {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (bb : ι)
    (ε : ℝ) (y : E3) : ℝ :=
  pointSum L X y + quadrupole ε (X bb) y

/-- Its clock rate `f = √F_q`, with `Lₐ = 2G𝓜ₐ/c²` (`countLength`). A definition, in the form of
`dipoleRoot`. -/
noncomputable def quadRoot {ι : Type*} [Fintype ι] (c G : ℝ) (Mₐ : ι → ℝ) (X : ι → E3)
    (bb : ι) (ε : ℝ) (y : E3) : ℝ :=
  Real.sqrt (quadClock (countLength c G Mₐ) X bb ε y)

/-! ## 2. The test's local form: `∇²F_q = 0` at every place off the bodies -/

/-- The quadrupole along the grid line `i` through `x`, in the line's variables. -/
theorem line_quadrupole (ε : ℝ) (p x : E3) (i : Fin 3) (s : ℝ) :
    quadrupole ε p (Function.update x i s) =
      ε * (3 * (Function.update x i s 0 - p 0) ^ 2 * ip (p i) (restSq x p i) s ^ 5 -
        ip (p i) (restSq x p i) s ^ 3) := by
  unfold quadrupole gridDist ip
  rw [line_sq]
  rcases eq_or_ne (Real.sqrt (uf (p i) (restSq x p i) s)) 0 with h | h
  · rw [h]
    simp
  · field_simp

/-- The first derivative of the quadrupole along a grid line, in the line's variables: `δ` the
derivative of `(y − p)₁` along the line, `W = (y − p)₁`, `S` the line's own coordinate measured
from `p`, `I = 1/|y − p|`. A definition. -/
noncomputable def quadD1 (ε δ W S I : ℝ) : ℝ :=
  ε * (6 * δ * W * I ^ 5 - 15 * W ^ 2 * S * I ^ 7 + 3 * S * I ^ 5)

/-- The second derivative of the quadrupole along a grid line, in the same variables. A
definition. -/
noncomputable def quadD2 (ε δ W S I : ℝ) : ℝ :=
  ε * (6 * δ ^ 2 * I ^ 5 - 60 * δ * W * S * I ^ 7 - 15 * W ^ 2 * I ^ 7 +
    105 * W ^ 2 * S ^ 2 * I ^ 9 + 3 * I ^ 5 - 15 * S ^ 2 * I ^ 7)

theorem hasDerivAt_quadLine (ε δ : ℝ) (w : ℝ → ℝ) (P Q t : ℝ) (hw : HasDerivAt w δ t)
    (h : 0 < uf P Q t) :
    HasDerivAt (fun s => ε * (3 * w s ^ 2 * ip P Q s ^ 5 - ip P Q s ^ 3))
      (quadD1 ε δ (w t) (t - P) (ip P Q t)) t := by
  have hip := hasDerivAt_ip P Q t h
  have h1 := ((((hw.fun_pow 2).const_mul 3).mul (hip.fun_pow 5)).sub (hip.fun_pow 3)).const_mul ε
  have e2 : (2 : ℕ) - 1 = 1 := rfl
  have e3 : (3 : ℕ) - 1 = 2 := rfl
  have e5 : (5 : ℕ) - 1 = 4 := rfl
  convert h1 using 1
  simp only [quadD1, Nat.cast_ofNat, e2, e3, e5]
  ring

theorem hasDerivAt_quadLine' (ε δ : ℝ) (w : ℝ → ℝ) (P Q t : ℝ) (hw : HasDerivAt w δ t)
    (h : 0 < uf P Q t) :
    HasDerivAt (fun s => quadD1 ε δ (w s) (s - P) (ip P Q s))
      (quadD2 ε δ (w t) (t - P) (ip P Q t)) t := by
  have hip := hasDerivAt_ip P Q t h
  have hid := (hasDerivAt_id' t).sub_const P
  have h1 := (hw.const_mul (6 * δ)).mul (hip.fun_pow 5)
  have h2 := (((hw.fun_pow 2).const_mul 15).mul hid).mul (hip.fun_pow 7)
  have h3 := (hid.const_mul 3).mul (hip.fun_pow 5)
  have h4 := ((h1.sub h2).add h3).const_mul ε
  have e2 : (2 : ℕ) - 1 = 1 := rfl
  have e5 : (5 : ℕ) - 1 = 4 := rfl
  have e7 : (7 : ℕ) - 1 = 6 := rfl
  convert h4 using 1
  · funext s
    simp only [quadD1, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  · simp only [quadD2, Pi.mul_apply, Nat.cast_ofNat, e2, e5, e7]
    ring

/-- The quadrupole along the grid line `i` through `x`: its first derivative near `x i`, and the
derivative of that at `x i`. -/
theorem quadrupole_line_facts (ε : ℝ) (p x : E3) (hx : x ≠ p) (i : Fin 3) :
    (∀ᶠ t in 𝓝 (x i), HasDerivAt (fun s => quadrupole ε p (Function.update x i s))
      (quadD1 ε (if i = 0 then 1 else 0) (Function.update x i t 0 - p 0) (t - p i)
        (ip (p i) (restSq x p i) t)) t) ∧
    HasDerivAt (fun t => quadD1 ε (if i = 0 then 1 else 0) (Function.update x i t 0 - p 0)
        (t - p i) (ip (p i) (restSq x p i) t))
      (quadD2 ε (if i = 0 then 1 else 0) (Function.update x i (x i) 0 - p 0) (x i - p i)
        (ip (p i) (restSq x p i) (x i))) (x i) := by
  have hu : 0 < uf (p i) (restSq x p i) (x i) := by
    rw [uf_self]
    exact gridDist_sq_pos x p hx
  have hline : (fun s => quadrupole ε p (Function.update x i s)) =
      fun s => ε * (3 * (Function.update x i s 0 - p 0) ^ 2 * ip (p i) (restSq x p i) s ^ 5 -
        ip (p i) (restSq x p i) s ^ 3) :=
    funext fun s => line_quadrupole ε p x i s
  rw [hline]
  constructor
  · have hc : Continuous (uf (p i) (restSq x p i)) := by unfold uf; fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hu)] with t ht
    exact hasDerivAt_quadLine ε _ (fun s => Function.update x i s 0 - p 0) (p i) (restSq x p i) t
      (hasDerivAt_update_zero x i (p 0) t) ht
  · exact hasDerivAt_quadLine' ε _ (fun s => Function.update x i s 0 - p 0) (p i)
      (restSq x p i) (x i) (hasDerivAt_update_zero x i (p 0) (x i)) hu

/-- **GRC-7 (1), the quadrupole.** A point quadrupole has
`∇²(ε (3 (x − p)₁² − |x − p|²)/|x − p|⁵) = 0` in the grid, at every place `x ≠ p`. -/
theorem lap3_quadrupole (ε : ℝ) (p x : E3) (hx : x ≠ p) : lap3 (quadrupole ε p) x = 0 := by
  have hd2 : ∀ i, d2 (quadrupole ε p) x i =
      quadD2 ε (if i = 0 then 1 else 0) (Function.update x i (x i) 0 - p 0) (x i - p i)
        (ip (p i) (restSq x p i) (x i)) := by
    intro i
    obtain ⟨h1, h2⟩ := quadrupole_line_facts ε p x hx i
    exact deriv2_of_hasDerivAt h1 h2
  have hw : ∀ i, ip (p i) (restSq x p i) (x i) = (Real.sqrt (∑ j, (x j - p j) ^ 2))⁻¹ :=
    fun i => by unfold ip; rw [uf_self]
  have e0 : (if (0 : Fin 3) = 0 then (1 : ℝ) else 0) = 1 := by simp
  have e1 : (if (1 : Fin 3) = 0 then (1 : ℝ) else 0) = 0 := by simp
  have e2 : (if (2 : Fin 3) = 0 then (1 : ℝ) else 0) = 0 := by simp
  have hpos := gridDist_sq_pos x p hx
  have hsq : Real.sqrt (∑ j, (x j - p j) ^ 2) ^ 2 = ∑ j, (x j - p j) ^ 2 := Real.sq_sqrt hpos.le
  unfold lap3
  simp only [hd2, hw, Function.update_eq_self, quadD2]
  set t := (Real.sqrt (∑ j, (x j - p j) ^ 2))⁻¹ with ht
  have hkey : (∑ j, (x j - p j) ^ 2) * t ^ 2 = 1 := by
    rw [ht, inv_pow, hsq]
    exact mul_inv_cancel₀ hpos.ne'
  rw [Fin.sum_univ_three, e0, e1, e2]
  rw [Fin.sum_univ_three] at hkey
  linear_combination ε * (105 * (x 0 - p 0) ^ 2 * t ^ 7 - 15 * t ^ 5) * hkey

/-- **GRC-7 (1), the test's local form passes.** The quadrupole clock has `∇²F_q = 0` in the grid
at every place off the bodies (CF-7 `lap3_pointSum` for the sum, `lap3_quadrupole` for the
quadrupole). -/
theorem lap3_quadClock {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (bb : ι) (ε : ℝ)
    (x : E3) (hx : ∀ a, x ≠ X a) : lap3 (quadClock L X bb ε) x = 0 := by
  have hd2 : ∀ i, d2 (quadClock L X bb ε) x i =
      d2 (pointSum L X) x i + d2 (quadrupole ε (X bb)) x i := by
    intro i
    obtain ⟨hP1, hP2⟩ := pointSum_line_facts L X x hx i
    obtain ⟨hD1, hD2⟩ := quadrupole_line_facts ε (X bb) x (hx bb) i
    unfold d2
    rw [deriv2_of_hasDerivAt hP1 hP2, deriv2_of_hasDerivAt hD1 hD2]
    exact deriv2_of_hasDerivAt ((hP1.and hD1).mono fun t ht => ht.1.add ht.2) (hP2.add hD2)
  have h1 := lap3_pointSum L X x hx
  have h2 := lap3_quadrupole ε (X bb) x (hx bb)
  unfold lap3 at h1 h2 ⊢
  simp only [hd2, Finset.sum_add_distrib, h1, h2, add_zero]

/-! ## 3. The same test on the rulers `heldRulers` -/

/-- The quadrupole's gradient along each grid direction. A definition. -/
noncomputable def gradQuad (ε : ℝ) (p y : E3) (i : Fin 3) : ℝ :=
  ε * (6 * (if i = 0 then 1 else 0) * (y 0 - p 0) / gridDist y p ^ 5 -
    15 * (y 0 - p 0) ^ 2 * (y i - p i) / gridDist y p ^ 7 +
    3 * (y i - p i) / gridDist y p ^ 5)

theorem hasDerivAt_line_quadrupole (ε : ℝ) (p y : E3) (hy : y ≠ p) (i : Fin 3) :
    HasDerivAt (fun s => quadrupole ε p (Function.update y i s)) (gradQuad ε p y i) (y i) := by
  have h := (quadrupole_line_facts ε p y hy i).1.self_of_nhds
  convert h using 1
  have hw : ip (p i) (restSq y p i) (y i) = (gridDist y p)⁻¹ := by
    unfold ip gridDist
    rw [uf_self]
  rw [hw, Function.update_eq_self]
  unfold gradQuad quadD1
  ring

/-- The quadrupole clock's gradient along each grid direction. A definition. -/
noncomputable def quadGrad {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (bb : ι)
    (ε : ℝ) (y : E3) (j : Fin 3) : ℝ :=
  gradPS L X y j + gradQuad ε (X bb) y j

/-- `quadGrad` is the gradient of the quadrupole clock: at every place `y` off the bodies, the
derivative of `F_q` along the grid direction `i` is `quadGrad L X bb ε y i`. -/
theorem hasDerivAt_line_quadClock {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (bb : ι)
    (ε : ℝ) (y : E3) (hy : ∀ a, y ≠ X a) (i : Fin 3) :
    HasDerivAt (fun s => quadClock L X bb ε (Function.update y i s)) (quadGrad L X bb ε y i)
      (y i) :=
  (hasDerivAt_line_pointSum L X y hy i).add (hasDerivAt_line_quadrupole ε (X bb) y (hy bb) i)

/-- **GRC-7 (4), the test's local form on the rulers `heldRulers`.** On every open set `W` off
the bodies on which `F_q > 0` and the gradient of `F_q` is not zero, `Δ_h f = 0` for `f = √F_q`
(CF-13 `held_lapBeltrami` with `lap3_quadClock`). -/
theorem quad_held_lapBeltrami {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (bb : ι)
    (ε : ℝ) (W : Set E3) (hW : IsOpen W) (hoff : ∀ y ∈ W, ∀ a, y ≠ X a)
    (hpos : ∀ y ∈ W, 0 < quadClock L X bb ε y)
    (hgrad : ∀ y ∈ W, 0 < ∑ j, quadGrad L X bb ε y j ^ 2) (x : E3) (hx : x ∈ W) :
    lapBeltrami (heldRulers (quadClock L X bb ε))
      (fun y => Real.sqrt (quadClock L X bb ε y)) x = 0 := by
  have h := held_lapBeltrami (quadClock L X bb ε) (quadGrad L X bb ε) W hW x hx hpos hgrad
    (fun y hy i => hasDerivAt_line_quadClock L X bb ε y (hoff y hy) i)
  rw [h, lap3_quadClock L X bb ε x (hoff x hx), zero_div, mul_zero]

theorem continuousOn_quadrupole (ε : ℝ) (p : E3) :
    ContinuousOn (quadrupole ε p) {y | y ≠ p} := by
  have hg : Continuous fun y : E3 => gridDist y p := by unfold gridDist; fun_prop
  have hn : Continuous fun y : E3 => ε * (3 * (y 0 - p 0) ^ 2 - gridDist y p ^ 2) := by
    unfold gridDist; fun_prop
  unfold quadrupole
  exact ContinuousOn.div hn.continuousOn (hg.pow 5).continuousOn
    fun y hy => pow_ne_zero 5 (gridDist_pos y p hy).ne'

theorem continuousOn_gradQuad (ε : ℝ) (p : E3) (j : Fin 3) :
    ContinuousOn (fun y => gradQuad ε p y j) {y | y ≠ p} := by
  have hg : Continuous fun y : E3 => gridDist y p := by unfold gridDist; fun_prop
  have hne : ∀ n : ℕ, ∀ y ∈ {y : E3 | y ≠ p}, gridDist y p ^ n ≠ 0 :=
    fun n y hy => pow_ne_zero n (gridDist_pos y p hy).ne'
  have h0 : Continuous fun y : E3 => y 0 - p 0 := by fun_prop
  have hj : Continuous fun y : E3 => y j - p j := by fun_prop
  unfold gradQuad
  generalize (if j = 0 then (1 : ℝ) else 0) = δ
  have n1 : Continuous fun y : E3 => 6 * δ * (y 0 - p 0) := continuous_const.mul h0
  have n2 : Continuous fun y : E3 => 15 * (y 0 - p 0) ^ 2 * (y j - p j) :=
    (continuous_const.mul (h0.pow 2)).mul hj
  have n3 : Continuous fun y : E3 => 3 * (y j - p j) := continuous_const.mul hj
  exact continuousOn_const.mul
    (((n1.continuousOn.div (hg.pow 5).continuousOn (hne 5)).sub
      (n2.continuousOn.div (hg.pow 7).continuousOn (hne 7))).add
      (n3.continuousOn.div (hg.pow 5).continuousOn (hne 5)))

/-- **GRC-7 (4), the set of `quad_held_lapBeltrami`.** Around every place off the bodies where
`F_q > 0` and the gradient of `F_q` is not zero there is an open set, off the bodies, with those
two properties (as CF-15 `exists_held_region` for the sum). -/
theorem exists_quad_held_region {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (bb : ι)
    (ε : ℝ) (x : E3) (hx : ∀ a, x ≠ X a) (hF : 0 < quadClock L X bb ε x)
    (hg : 0 < ∑ j, quadGrad L X bb ε x j ^ 2) :
    ∃ W : Set E3, IsOpen W ∧ x ∈ W ∧ (∀ y ∈ W, ∀ a, y ≠ X a) ∧
      (∀ y ∈ W, 0 < quadClock L X bb ε y) ∧
      ∀ y ∈ W, 0 < ∑ j, quadGrad L X bb ε y j ^ 2 := by
  set U : Set E3 := {y | ∀ a, y ≠ X a} with hUdef
  have hUo : IsOpen U := by
    have : U = (Set.range X)ᶜ := by
      ext y; simp only [hUdef, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_range, not_exists]
      exact forall_congr' fun a => ne_comm
    rw [this]; exact (Set.finite_range X).isClosed.isOpen_compl
  have hsub : U ⊆ {y | y ≠ X bb} := fun y hy => hy bb
  have hcF : ContinuousOn (quadClock L X bb ε) U :=
    (continuousOn_pointSum L X).add ((continuousOn_quadrupole ε (X bb)).mono hsub)
  have hcg : ContinuousOn (fun y => ∑ j, quadGrad L X bb ε y j ^ 2) U :=
    continuousOn_finsetSum _ fun j _ =>
      ((continuousOn_gradPS L X j).add ((continuousOn_gradQuad ε (X bb) j).mono hsub)).pow 2
  have h1 := hcF.isOpen_inter_preimage hUo (isOpen_Ioi (a := (0 : ℝ)))
  have h2 := hcg.isOpen_inter_preimage hUo (isOpen_Ioi (a := (0 : ℝ)))
  exact ⟨(U ∩ quadClock L X bb ε ⁻¹' Set.Ioi 0) ∩
      (U ∩ (fun y => ∑ j, quadGrad L X bb ε y j ^ 2) ⁻¹' Set.Ioi 0),
    h1.inter h2, ⟨⟨hx, hF⟩, ⟨hx, hg⟩⟩, fun y hy => hy.1.1, fun y hy => hy.1.2,
    fun y hy => hy.2.2⟩

/-! ## 4. The same far total -/

theorem abs_quadrupole_le (ε : ℝ) (p x : E3) (hd : 0 < gridDist x p) :
    |quadrupole ε p x| ≤ 2 * |ε| * (gridDist x p)⁻¹ ^ 3 := by
  have hw : (x 0 - p 0) ^ 2 ≤ gridDist x p ^ 2 := by
    unfold gridDist
    rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    exact Finset.single_le_sum (f := fun j => (x j - p j) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ 0)
  have hnum : |3 * (x 0 - p 0) ^ 2 - gridDist x p ^ 2| ≤ 2 * gridDist x p ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x 0 - p 0)]
  unfold quadrupole
  rw [abs_div, abs_mul, abs_of_pos (pow_pos hd 5), div_le_iff₀ (pow_pos hd 5)]
  calc |ε| * |3 * (x 0 - p 0) ^ 2 - gridDist x p ^ 2|
      ≤ |ε| * (2 * gridDist x p ^ 2) := by gcongr
    _ = 2 * |ε| * (gridDist x p)⁻¹ ^ 3 * gridDist x p ^ 5 := by field_simp

theorem tendsto_quadrupole_zero (ε : ℝ) (p : E3) :
    Tendsto (quadrupole ε p) (cocompact E3) (𝓝 0) := by
  have hd := tendsto_gridDist_cocompact p
  have hb : Tendsto (fun x => 2 * |ε| * (gridDist x p)⁻¹ ^ 3) (cocompact E3) (𝓝 0) := by
    have := (hd.inv_tendsto_atTop.pow 3).const_mul (2 * |ε|)
    simpa using this
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hd.eventually_gt_atTop 0] with x hx
  rw [Real.norm_eq_abs]
  exact abs_quadrupole_le ε p x hx

theorem far_quadrupole (ε : ℝ) (p : E3) :
    Tendsto (fun x => gridDist x 0 * quadrupole ε p x) (cocompact E3) (𝓝 0) := by
  have hd := tendsto_gridDist_cocompact p
  have hb : Tendsto (fun x => 2 * |ε| * ((gridDist x p)⁻¹ ^ 2 +
      gridDist p 0 * (gridDist x p)⁻¹ ^ 3)) (cocompact E3) (𝓝 0) := by
    have h1 := hd.inv_tendsto_atTop
    have := ((h1.pow 2).add ((h1.pow 3).const_mul (gridDist p 0))).const_mul (2 * |ε|)
    simpa using this
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hd.eventually_gt_atTop 0] with x hx
  have h0 : 0 ≤ gridDist x 0 := Real.sqrt_nonneg _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  have hq := abs_quadrupole_le ε p x hx
  have htri : gridDist x 0 ≤ gridDist x p + gridDist p 0 := gridDist_triangle x p 0
  calc gridDist x 0 * |quadrupole ε p x|
      ≤ (gridDist x p + gridDist p 0) * (2 * |ε| * (gridDist x p)⁻¹ ^ 3) :=
        mul_le_mul htri hq (abs_nonneg _)
          (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = 2 * |ε| * ((gridDist x p)⁻¹ ^ 2 + gridDist p 0 * (gridDist x p)⁻¹ ^ 3) := by
        field_simp

/-- **GRC-7 (2), the same far total.** Far from every body `|x| (1 − F_q) → Σₐ Lₐ`: the same
total as the sum's (SB-10 `far_total`). -/
theorem quadClock_far_total {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (bb : ι)
    (ε : ℝ) :
    Tendsto (fun x => gridDist x 0 * (1 - quadClock L X bb ε x)) (cocompact E3)
      (𝓝 (∑ a, L a)) := by
  have h := (far_total L X).sub (far_quadrupole ε (X bb))
  rw [sub_zero] at h
  refine (tendsto_congr' ?_).mp h
  filter_upwards with x
  unfold quadClock
  ring

/-! ## 5. The law of gravity with the amounts each observer reads, along the ray -/

theorem ray_ne (p : E3) (t : ℝ) (ht : t ≠ 0) : ray p t ≠ p := by
  intro h
  have h0 := congrFun h 0
  rw [ray_apply_zero] at h0
  exact ht (by linarith)

/-- On the line through `p` along the first axis, at `p + t e₁` with `t ≠ 0`, the quadrupole is
`2ε/|t|³`. -/
theorem quadrupole_ray_ne (ε : ℝ) (p : E3) (t : ℝ) (ht : t ≠ 0) :
    quadrupole ε p (ray p t) = 2 * ε / |t| ^ 3 := by
  have ha : 0 < |t| := abs_pos.mpr ht
  unfold quadrupole
  rw [gridDist_ray, ray_apply_zero, show p 0 + t - p 0 = t by ring, ← sq_abs t]
  field_simp
  ring

/-- On the ray from `p` along the first axis, at `p + t e₁` with `t > 0`, the quadrupole is
`2ε/t³`. -/
theorem quadrupole_ray (ε : ℝ) (p : E3) (t : ℝ) (ht : 0 < t) :
    quadrupole ε p (ray p t) = 2 * ε / t ^ 3 := by
  rw [quadrupole_ray_ne ε p t ht.ne', abs_of_pos ht]

/-- **GRC-7 (3), the law of gravity with the amounts each observer reads fails.** For the
quadrupole clock `f = √F_q` with `ε ≠ 0`, for every `T` and every holding acceleration `gHold`,
the three hypotheses of `CountLawOnRay` do not hold together along the ray from the body `bb`
along the first axis beyond `T`: the clock step (`hstep`); the law of gravity with the amounts of
energy of these bodies at these places as each observer reads them, `n = 1` (`hlaw`); and the
clock rate tending to 1 at infinite distance (`hfar`). -/
theorem quadrupole_fails_amount_law_on_ray {ι : Type*} [Fintype ι] (c G : ℝ)
    (Mₐ : ι → ℝ) (X : ι → E3) (bb : ι) (ε : ℝ) (hε : ε ≠ 0) (T : ℝ)
    (gHold : E3 → E3 →L[ℝ] ℝ) :
    ¬ CountLawOnRay c G Mₐ X (quadRoot c G Mₐ X bb ε) gHold (X bb) T := by
  rintro ⟨hstep, hlaw, hfar⟩
  have hFlim : Tendsto (quadClock (countLength c G Mₐ) X bb ε) (cocompact E3) (𝓝 1) := by
    have := (pointSum_tendsto_one (countLength c G Mₐ) X).add (tendsto_quadrupole_zero ε (X bb))
    rw [add_zero] at this
    exact this
  have hev : ∀ᶠ t in atTop, (∀ a, ray (X bb) t ≠ X a) ∧
      0 < quadClock (countLength c G Mₐ) X bb ε (ray (X bb) t) ∧ T < t ∧ 0 < t :=
    (eventually_ray_off X (X bb)).and
      (((hFlim.comp (tendsto_ray (X bb))).eventually (lt_mem_nhds one_pos)).and
        ((eventually_gt_atTop T).and (eventually_gt_atTop 0)))
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp hev
  have hv : ∀ r, t₀ < r → HasDerivAt (fun r => pointSum (countLength c G Mₐ) X (ray (X bb) r))
      (((2 / c ^ 2) • lawSum G Mₐ X (ray (X bb) r)) (Pi.single 0 1)) r := by
    intro r hr
    obtain ⟨hoff, -, -, -⟩ := ht₀ r hr.le
    have h := (hasFDerivAt_pointSum (countLength c G Mₐ) X (ray (X bb) r) hoff).comp_hasDerivAt
      r (hasDerivAt_ray (X bb) r)
    rw [gradSum_eq_lawSum] at h
    exact h
  have hu : ∀ r, t₀ < r → HasDerivAt (fun r => quadRoot c G Mₐ X bb ε (ray (X bb) r) ^ 2)
      (((2 / c ^ 2) • lawSum G Mₐ X (ray (X bb) r)) (Pi.single 0 1)) r := by
    intro r hr
    obtain ⟨-, hpos, hT, -⟩ := ht₀ r hr.le
    have hf0 : quadRoot c G Mₐ X bb ε (ray (X bb) r) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have h1 := (hstep r hT).comp_hasDerivAt r (hasDerivAt_ray (X bb) r)
    have h2 := h1.mul h1
    convert h2 using 1
    · funext s
      simp only [Function.comp_apply, Pi.mul_apply]
      ring
    · rw [hlaw r hT]
      simp only [Function.comp_apply, smul_apply, smul_eq_mul, pow_one]
      field_simp
      ring
  have hulim : Tendsto (fun r => quadRoot c G Mₐ X bb ε (ray (X bb) r) ^ 2) atTop (𝓝 1) := by
    have := (hfar.comp (tendsto_ray (X bb))).pow 2
    simpa using this
  have hvlim : Tendsto (fun r => pointSum (countLength c G Mₐ) X (ray (X bb) r)) atTop (𝓝 1) :=
    (pointSum_tendsto_one _ X).comp (tendsto_ray (X bb))
  have heq := eqOn_of_hasDerivAt_of_tendsto t₀ 1 _ _ _ hu hv hulim hvlim
  have hr : t₀ < t₀ + 1 := by linarith
  obtain ⟨-, hpos, -, hr0⟩ := ht₀ (t₀ + 1) hr.le
  have h := heq (t₀ + 1) hr
  simp only [quadRoot] at h
  rw [Real.sq_sqrt hpos.le] at h
  unfold quadClock at h
  rw [quadrupole_ray ε (X bb) (t₀ + 1) hr0] at h
  have h3 : 2 * ε / (t₀ + 1) ^ 3 = 0 := by linarith
  rcases div_eq_zero_iff.mp h3 with h4 | h4
  · exact hε (by linarith)
  · exact pow_ne_zero 3 hr0.ne' h4

/-! ## 6. Moving the body: the dipole is a first-order move, the quadrupole is none -/

/-- **GRC-7 (5a), the derivative.** The one-body clock `1 − L/|y − q|` with the body moved from
`p` to `q = p + s v`: its first-order change at a place `y ≠ p`, stated as the derivative in `s`
at `s = 0` (`HasDerivAt`), is `−L (v · (y − p))/|y − p|³`, with `v · (y − p) = Σᵢ vᵢ (y − p)ᵢ`.
The sign: for `L > 0` a move toward `y` lowers the clock at `y`. -/
theorem hasDerivAt_moved_body (L : ℝ) (p v y : E3) (hy : y ≠ p) :
    HasDerivAt (fun s : ℝ => 1 - L / gridDist y (p + s • v))
      (-L * (∑ i, v i * (y i - p i)) / gridDist y p ^ 3) 0 := by
  have hpos := gridDist_sq_pos y p hy
  have hterm : ∀ j : Fin 3, HasDerivAt (fun s : ℝ => (y j - (p j + s * v j)) ^ 2)
      (-2 * (v j * (y j - p j))) 0 := by
    intro j
    have h := ((((hasDerivAt_id' (0 : ℝ)).mul_const (v j)).const_add (p j)).const_sub
      (y j)).fun_pow 2
    convert h using 1
    simp
    ring
  have hsum : HasDerivAt (fun s : ℝ => ∑ j, (y j - (p j + s * v j)) ^ 2)
      (∑ j, -2 * (v j * (y j - p j))) 0 := HasDerivAt.fun_sum fun j _ => hterm j
  have h0 : (∑ j, (y j - (p j + (0 : ℝ) * v j)) ^ 2) = ∑ j, (y j - p j) ^ 2 := by simp
  have hs0 : Real.sqrt (∑ j, (y j - (p j + (0 : ℝ) * v j)) ^ 2) ≠ 0 := by
    rw [h0]
    exact (Real.sqrt_pos.mpr hpos).ne'
  have hsqrt := hsum.sqrt (by rw [h0]; exact hpos.ne')
  have hdiv := ((hasDerivAt_const (0 : ℝ) L).fun_div hsqrt hs0).const_sub 1
  convert hdiv using 1
  · funext s
    simp [gridDist]
  · rw [h0]
    have hd : Real.sqrt (∑ j, (y j - p j) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    unfold gridDist
    rw [← Finset.mul_sum]
    field_simp
    ring

/-- **GRC-7 (5a), the same for the one-body term.** The first-order change of the term
`−L/|y − q|` under the same move is the same `−L (v · (y − p))/|y − p|³`. -/
theorem hasDerivAt_moved_body_term (L : ℝ) (p v y : E3) (hy : y ≠ p) :
    HasDerivAt (fun s : ℝ => -(L / gridDist y (p + s • v)))
      (-L * (∑ i, v i * (y i - p i)) / gridDist y p ^ 3) 0 := by
  have h := (hasDerivAt_moved_body L p v y hy).sub_const 1
  convert h using 1
  funext s
  ring

/-- **GRC-7 (5a), the dipole is that change, as an identity.** For `L ≠ 0` the dipole term
`ε (y − p)₁/|y − p|³` of GRC-4 is `−L (v · (y − p))/|y − p|³` for the move `v = −(ε/L) e₁`
along the first axis. -/
theorem dipole_eq_first_order_move (L ε : ℝ) (hL : L ≠ 0) (p y : E3) :
    dipole ε p y =
      -L * (∑ i, (Pi.single 0 (-(ε / L)) : E3) i * (y i - p i)) / gridDist y p ^ 3 := by
  unfold dipole
  simp [Fin.sum_univ_three]
  field_simp

/-- **GRC-7 (5a), the review's finding made exact.** For `L ≠ 0` and `y ≠ p`, the dipole term of
GRC-4 is the first-order change of the one-body clock `1 − L/|y − q|` when the body is moved
from `p` to `q = p + s v` with `v = −(ε/L) e₁`: the derivative in `s` at `s = 0`. -/
theorem dipole_is_first_order_move (L ε : ℝ) (hL : L ≠ 0) (p y : E3) (hy : y ≠ p) :
    HasDerivAt (fun s : ℝ => 1 - L / gridDist y (p + s • (Pi.single 0 (-(ε / L)) : E3)))
      (dipole ε p y) 0 := by
  rw [dipole_eq_first_order_move L ε hL p y]
  exact hasDerivAt_moved_body L p _ y hy

theorem ray_dot (v p : E3) (t : ℝ) : ∑ i, v i * (ray p t i - p i) = v 0 * t := by
  simp [ray, Fin.sum_univ_three, Function.update_apply]

/-- **GRC-7 (5b), the quadrupole is the first-order change under no move.** For `ε ≠ 0` there is
no `v` and no real `k` with `quadrupole ε p y = k (v · (y − p))/|y − p|³` at every place
`y ≠ p`. (At `p + e₁` and at `p − e₁` the left side is `2ε`; the right side is `k v₁` at the
first and `−k v₁` at the second.) -/
theorem quadrupole_no_first_order_move (ε : ℝ) (hε : ε ≠ 0) (p : E3) :
    ¬ ∃ (v : E3) (k : ℝ), ∀ y, y ≠ p →
      quadrupole ε p y = k * (∑ i, v i * (y i - p i)) / gridDist y p ^ 3 := by
  rintro ⟨v, k, h⟩
  have h1 := h (ray p 1) (ray_ne p 1 one_ne_zero)
  have h2 := h (ray p (-1)) (ray_ne p (-1) (by norm_num))
  rw [quadrupole_ray_ne ε p 1 one_ne_zero, gridDist_ray, ray_dot] at h1
  rw [quadrupole_ray_ne ε p (-1) (by norm_num), gridDist_ray, ray_dot] at h2
  norm_num at h1 h2
  exact hε (by linarith)

/-- **GRC-7 (5b), in the form of (5a).** For `ε ≠ 0` there is no amount `L` and no move `v` for
which the quadrupole term is, at every place `y ≠ p`, the first-order change of the one-body
clock `1 − L/|y − q|` when the body is moved from `p` to `q = p + s v`. -/
theorem quadrupole_not_change_under_move (ε : ℝ) (hε : ε ≠ 0) (p : E3) :
    ¬ ∃ (L : ℝ) (v : E3), ∀ y, y ≠ p →
      HasDerivAt (fun s : ℝ => 1 - L / gridDist y (p + s • v)) (quadrupole ε p y) 0 := by
  rintro ⟨L, v, h⟩
  exact quadrupole_no_first_order_move ε hε p
    ⟨v, -L, fun y hy => (h y hy).unique (hasDerivAt_moved_body L p v y hy)⟩

theorem gridDist_of_sub_eq (x a b d : E3) (lam : ℝ) (h : ∀ j, x j - a j = lam * (b j - d j)) :
    gridDist x a = |lam| * gridDist b d := by
  unfold gridDist
  simp only [h, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq_eq_abs]

theorem gridDist_self (x : E3) : gridDist x x = 0 := by
  simp [gridDist]

/-- The quadrupole reads the same at `p + u` and at `p − u`. -/
theorem quadrupole_reflect (ε : ℝ) (p y y' : E3) (h : ∀ j, y' j - p j = -1 * (y j - p j)) :
    quadrupole ε p y' = quadrupole ε p y := by
  have hg : gridDist y' p = gridDist y p := by
    rw [gridDist_of_sub_eq y' p y p (-1) h]
    simp
  unfold quadrupole
  rw [hg, h 0]
  ring

/-- **GRC-7 (5c), the exact form for one body.** For `ε ≠ 0`, every `L`, every `L'` and every
place `p'`: the one-body quadrupole clock `1 − L/|y − p| + ε (3 (y − p)₁² − |y − p|²)/|y − p|⁵`
differs from the one-body clock `1 − L'/|y − p'|` at some place `y` off `p` and `p'`. -/
theorem quad_one_body_ne_one_body (ε : ℝ) (hε : ε ≠ 0) (L L' : ℝ) (p p' : E3) :
    ¬ ∀ y, y ≠ p → y ≠ p' →
      1 - L / gridDist y p + quadrupole ε p y = 1 - L' / gridDist y p' := by
  intro h
  by_cases hpp : p' = p
  · subst hpp
    have h1 := h (ray p' 1) (ray_ne p' 1 one_ne_zero) (ray_ne p' 1 one_ne_zero)
    have h2 := h (ray p' 2) (ray_ne p' 2 two_ne_zero) (ray_ne p' 2 two_ne_zero)
    rw [quadrupole_ray ε p' 1 one_pos, gridDist_ray] at h1
    rw [quadrupole_ray ε p' 2 two_pos, gridDist_ray] at h2
    norm_num at h1 h2
    exact hε (by linarith)
  · have hm : 0 < gridDist p' p := gridDist_pos p' p hpp
    set m := gridDist p' p with hmdef
    -- the two places `p ± (p' − p)/2`
    set yp : E3 := fun j => p j + 1 / 2 * (p' j - p j) with hyp
    set ym : E3 := fun j => p j - 1 / 2 * (p' j - p j) with hym
    have d1 : gridDist yp p = m / 2 := by
      rw [gridDist_of_sub_eq yp p p' p (1 / 2) (fun j => by simp only [hyp]; ring)]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    have d2' : gridDist ym p = m / 2 := by
      rw [gridDist_of_sub_eq ym p p' p (-(1 / 2)) (fun j => by simp only [hym]; ring)]
      rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    have d3 : gridDist yp p' = m / 2 := by
      rw [gridDist_of_sub_eq yp p' p' p (-(1 / 2)) (fun j => by simp only [hyp]; ring)]
      rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    have d4 : gridDist ym p' = 3 * m / 2 := by
      rw [gridDist_of_sub_eq ym p' p' p (-(3 / 2)) (fun j => by simp only [hym]; ring)]
      rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      ring
    have hq : quadrupole ε p ym = quadrupole ε p yp :=
      quadrupole_reflect ε p yp ym (fun j => by simp only [hyp, hym]; ring)
    have ne_of_dist : ∀ (y a : E3) (r : ℝ), gridDist y a = r → 0 < r → y ≠ a := by
      intro y a r hr hr0 hya
      rw [hya, gridDist_self] at hr
      linarith
    have hP := h yp (ne_of_dist _ _ _ d1 (by linarith)) (ne_of_dist _ _ _ d3 (by linarith))
    have hM := h ym (ne_of_dist _ _ _ d2' (by linarith)) (ne_of_dist _ _ _ d4 (by linarith))
    rw [d1, d3] at hP
    rw [d2', d4, hq] at hM
    have hL' : L' = 0 := by
      have e : L' / (m / 2) = L' / (3 * m / 2) := by linarith
      field_simp at e
      linarith
    subst hL'
    -- two places on the ray from `p`, both off `p'`
    have hray : ∀ t : ℝ, |p' 0 - p 0| < t → L * t ^ 2 = 2 * ε := by
      intro t ht
      have ht0 : 0 < t := lt_of_le_of_lt (abs_nonneg _) ht
      have hne : ray p t ≠ p' := by
        intro hh
        have h0 := congrFun hh 0
        rw [ray_apply_zero] at h0
        have := le_abs_self (p' 0 - p 0)
        linarith
      have ht' := h (ray p t) (ray_ne p t ht0.ne') hne
      rw [quadrupole_ray ε p t ht0, gridDist_ray, abs_of_pos ht0, zero_div, sub_zero] at ht'
      field_simp at ht'
      linarith
    have ha := abs_nonneg (p' 0 - p 0)
    have e1 := hray (|p' 0 - p 0| + 1) (by linarith)
    have e2 := hray (|p' 0 - p 0| + 2) (by linarith)
    have hL : L = 0 := by nlinarith
    rw [hL] at e1
    exact hε (by linarith)

/-! ## 7. The bundle -/

/-- **GRC-7.** For every finite arrangement of bodies with the amounts of energy `𝓜ₐ` at the
places `xₐ`, every body `bb` and every `ε ≠ 0`, with `c ≠ 0`, the quadrupole clock `F_q`:

1. has `∇²F_q = 0` in the grid at every place off the bodies (the test's local form);
2. has the far total `|x| (1 − F_q) → Σₐ Lₐ`, the same as the f · dr clock's;
3. for every `T` and every holding acceleration `gHold` does not meet the hypotheses of
   `CountLawOnRay` (the clock step, the law of gravity with the amounts of energy of these bodies
   at these places as each observer reads them, the clock rate tending to 1 at infinite
   distance) along the ray from the body `bb` along the first axis;
4. has an added term that is `k (v · (y − x_bb))/|y − x_bb|³` at every place off `x_bb` for no
   `v` and no real `k`; that is the form of the first-order change of a one-body clock under a
   move of the body (`hasDerivAt_moved_body`), so the term is such a change under no move;
5. while the f · dr clock meets the hypotheses of 3 on the same ray, for some `T` and `gHold`;
6. and has `Δ_h √F_q = 0` on the rulers `heldRulers`, on every open set off the bodies on which
   `F_q > 0` and the gradient of `F_q` is not zero.

No closed surface and no integral is in the statement: 1 and 6 are the test's local form, 2 is
the far total. Conjunct 5 alone uses `c ≠ 0`. -/
theorem closed_surface_test_passes_quadrupole {ι : Type*} [Fintype ι] (c G : ℝ) (hc : c ≠ 0)
    (Mₐ : ι → ℝ) (X : ι → E3) (bb : ι) (ε : ℝ) (hε : ε ≠ 0) :
    (∀ x, (∀ a, x ≠ X a) → lap3 (quadClock (countLength c G Mₐ) X bb ε) x = 0) ∧
    Tendsto (fun x => gridDist x 0 * (1 - quadClock (countLength c G Mₐ) X bb ε x))
      (cocompact E3) (𝓝 (∑ a, countLength c G Mₐ a)) ∧
    (∀ (T : ℝ) (gHold : E3 → E3 →L[ℝ] ℝ),
      ¬ CountLawOnRay c G Mₐ X (quadRoot c G Mₐ X bb ε) gHold (X bb) T) ∧
    (¬ ∃ (v : E3) (k : ℝ), ∀ y, y ≠ X bb →
      quadrupole ε (X bb) y = k * (∑ i, v i * (y i - X bb i)) / gridDist y (X bb) ^ 3) ∧
    (∃ (T : ℝ) (gHold : E3 → E3 →L[ℝ] ℝ),
      CountLawOnRay c G Mₐ X (fdrRoot c G Mₐ X) gHold (X bb) T) ∧
    (∀ W : Set E3, IsOpen W → (∀ y ∈ W, ∀ a, y ≠ X a) →
      (∀ y ∈ W, 0 < quadClock (countLength c G Mₐ) X bb ε y) →
      (∀ y ∈ W, 0 < ∑ j, quadGrad (countLength c G Mₐ) X bb ε y j ^ 2) →
      ∀ x ∈ W, lapBeltrami (heldRulers (quadClock (countLength c G Mₐ) X bb ε))
        (quadRoot c G Mₐ X bb ε) x = 0) :=
  ⟨fun x hx => lap3_quadClock _ X bb ε x hx,
    quadClock_far_total _ X bb ε,
    fun T gHold => quadrupole_fails_amount_law_on_ray c G Mₐ X bb ε hε T gHold,
    quadrupole_no_first_order_move ε hε (X bb),
    fdr_passes_count_on_ray c G hc Mₐ X (X bb),
    fun W hW hoff hpos hgrad x hx =>
      quad_held_lapBeltrami _ X bb ε W hW hoff hpos hgrad x hx⟩

/-! ## 8. One body -/

/-- The hypotheses of `CountLawOnRay` written out for one body with the amount of energy `M` at
`p`, for a clock rate `f` and a holding acceleration `gHold`, at every place `y = p + t e₁` of the
ray from `p` along the first axis with `t > T`: the clock step, `∇f = gHold/c²`; the law of
gravity with the amount of energy that the observer at `y` reads, `n = 1`,
`gHold = (1/f) (G M/|y − p|³) (y − p)·`; and the clock rate tending to 1 at infinite distance. A
definition; `amountLawOnRayOne_iff` proves that it is `CountLawOnRay` for that one body. -/
def AmountLawOnRayOne (c G M : ℝ) (p : E3) (f : E3 → ℝ) (gHold : E3 → E3 →L[ℝ] ℝ) (T : ℝ) :
    Prop :=
  (∀ t, T < t → HasFDerivAt f ((1 / c ^ 2) • gHold (ray p t)) (ray p t)) ∧
  (∀ t, T < t → gHold (ray p t) =
    (1 / f (ray p t) ^ 1) • (G * M / gridDist (ray p t) p ^ 3) •
      ∑ i, (ray p t i - p i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) ∧
  Tendsto f (cocompact E3) (𝓝 1)

theorem amountLawOnRayOne_iff (c G M : ℝ) (p : E3) (f : E3 → ℝ) (gHold : E3 → E3 →L[ℝ] ℝ)
    (T : ℝ) :
    AmountLawOnRayOne c G M p f gHold T ↔
      CountLawOnRay c G (fun _ : Unit => M) (fun _ : Unit => p) f gHold p T := by
  have hl : ∀ y, lawSum G (fun _ : Unit => M) (fun _ : Unit => p) y =
      (G * M / gridDist y p ^ 3) •
        ∑ i, (y i - p i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i := by
    intro y
    unfold lawSum
    rw [Fintype.sum_unique]
  unfold AmountLawOnRayOne CountLawOnRay
  simp only [hl]

theorem amountLength_unit (c G M : ℝ) :
    countLength c G (fun _ : Unit => M) = fun _ => 2 * G * M / c ^ 2 := rfl

theorem quadClock_unit (L : ℝ) (p : E3) (ε : ℝ) :
    quadClock (fun _ : Unit => L) (fun _ : Unit => p) () ε =
      fun y => 1 - L / gridDist y p + quadrupole ε p y := by
  funext y
  simp [quadClock, pointSum]

theorem quadGrad_unit (L : ℝ) (p : E3) (ε : ℝ) :
    quadGrad (fun _ : Unit => L) (fun _ : Unit => p) () ε =
      fun y j => L * (y j - p j) / gridDist y p ^ 3 + gradQuad ε p y j := by
  funext y j
  simp [quadGrad, gradPS]

/-- The one-body quadrupole clock and the first component of its gradient at the place
`p + t e₁` of the ray, `t > 0`: `(t³ − L t² + 2ε)/t³` and `(L t² − 6ε)/t⁴`. -/
theorem quad_one_body_ray_values (L ε : ℝ) (p : E3) (t : ℝ) (ht : 0 < t) :
    1 - L / gridDist (ray p t) p + quadrupole ε p (ray p t) =
      (t ^ 3 - L * t ^ 2 + 2 * ε) / t ^ 3 ∧
    L * (ray p t 0 - p 0) / gridDist (ray p t) p ^ 3 + gradQuad ε p (ray p t) 0 =
      (L * t ^ 2 - 6 * ε) / t ^ 4 := by
  constructor
  · rw [quadrupole_ray ε p t ht, gridDist_ray, abs_of_pos ht]
    field_simp
  · unfold gradQuad
    rw [gridDist_ray, abs_of_pos ht, ray_apply_zero]
    simp only [↓reduceIte]
    field_simp
    ring

/-- For one body and `ε ≠ 0` there is a place off the body at which the quadrupole clock is
above zero and its gradient is not zero (a place far along the ray). -/
theorem quad_one_body_held_place (L ε : ℝ) (hε : ε ≠ 0) (p : E3) :
    ∃ x : E3, x ≠ p ∧ 0 < 1 - L / gridDist x p + quadrupole ε p x ∧
      0 < ∑ j, (L * (x j - p j) / gridDist x p ^ 3 + gradQuad ε p x j) ^ 2 := by
  have key : ∀ t : ℝ, 1 + |L| + 2 * |ε| ≤ t → L * t ^ 2 ≠ 6 * ε →
      ray p t ≠ p ∧ 0 < 1 - L / gridDist (ray p t) p + quadrupole ε p (ray p t) ∧
      0 < ∑ j, (L * (ray p t j - p j) / gridDist (ray p t) p ^ 3 +
        gradQuad ε p (ray p t) j) ^ 2 := by
    intro t ht hne
    have hL := abs_nonneg L
    have hE := abs_nonneg ε
    have ht0 : 0 < t := by linarith
    obtain ⟨hF, hg⟩ := quad_one_body_ray_values L ε p t ht0
    refine ⟨ray_ne p t ht0.ne', ?_, ?_⟩
    · rw [hF]
      apply div_pos _ (pow_pos ht0 3)
      have h1 : L ≤ |L| := le_abs_self L
      have h2 : -ε ≤ |ε| := neg_le_abs ε
      have h3 : 0 ≤ (t ^ 2 - 1) * (t - |L|) := mul_nonneg (by nlinarith) (by linarith)
      have h4 : L * t ^ 2 ≤ |L| * t ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
      nlinarith
    · have h0 : 0 < (L * (ray p t 0 - p 0) / gridDist (ray p t) p ^ 3 +
          gradQuad ε p (ray p t) 0) ^ 2 := by
        rw [hg]
        have hne' : (L * t ^ 2 - 6 * ε) / t ^ 4 ≠ 0 :=
          div_ne_zero (sub_ne_zero.mpr hne) (pow_pos ht0 4).ne'
        positivity
      exact lt_of_lt_of_le h0 (Finset.single_le_sum
        (f := fun j => (L * (ray p t j - p j) / gridDist (ray p t) p ^ 3 +
          gradQuad ε p (ray p t) j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ 0))
  have hL := abs_nonneg L
  have hE := abs_nonneg ε
  by_cases h : L * (1 + |L| + 2 * |ε|) ^ 2 = 6 * ε
  · have hne : L * (1 + |L| + 2 * |ε| + 1) ^ 2 ≠ 6 * ε := by
      intro h'
      have e : L * (2 * (1 + |L| + 2 * |ε|) + 1) = 0 := by linear_combination h' - h
      have hL0 : L = 0 := by
        rcases mul_eq_zero.mp e with h0 | h0
        · exact h0
        · linarith
      rw [hL0] at h
      exact hε (by linarith)
    exact ⟨_, key _ (by linarith) hne⟩
  · exact ⟨_, key _ le_rfl h⟩

/-- **GRC-7 (4), the set is not empty for one body.** For one body and `ε ≠ 0` there is an open
set, not empty and off the body, on which the one-body quadrupole clock is above zero and its
gradient is not zero. -/
theorem quad_one_body_held_region (L ε : ℝ) (hε : ε ≠ 0) (p : E3) :
    ∃ W : Set E3, IsOpen W ∧ W.Nonempty ∧ (∀ y ∈ W, y ≠ p) ∧
      (∀ y ∈ W, 0 < 1 - L / gridDist y p + quadrupole ε p y) ∧
      ∀ y ∈ W, 0 < ∑ j, (L * (y j - p j) / gridDist y p ^ 3 + gradQuad ε p y j) ^ 2 := by
  obtain ⟨x, hx, hF, hg⟩ := quad_one_body_held_place L ε hε p
  obtain ⟨W, hW, hxW, hoff, hpos, hgrad⟩ :=
    exists_quad_held_region (fun _ : Unit => L) (fun _ : Unit => p) () ε x (fun _ => hx)
      (by rw [quadClock_unit]; exact hF) (by rw [quadGrad_unit]; exact hg)
  rw [quadClock_unit] at hpos
  rw [quadGrad_unit] at hgrad
  exact ⟨W, hW, ⟨x, hxW⟩, fun y hy => hoff y hy (), hpos, hgrad⟩

/-- On the second axis of the grid, at `p + t e₂` with `t > 0`, the distance from `p` is `t` and
the quadrupole is `−ε/t³`. -/
theorem quadrupole_across (ε : ℝ) (p : E3) (t : ℝ) (ht : 0 < t) :
    gridDist (Function.update p 1 (p 1 + t)) p = t ∧
    quadrupole ε p (Function.update p 1 (p 1 + t)) = -ε / t ^ 3 := by
  have hd : gridDist (Function.update p 1 (p 1 + t)) p = t := by
    unfold gridDist
    simp [Fin.sum_univ_three, Function.update_apply, Real.sqrt_sq_eq_abs, abs_of_pos ht]
  refine ⟨hd, ?_⟩
  unfold quadrupole
  rw [hd]
  simp
  field_simp

/-- **A reading that separates the two clocks of one body.** Two places at the same distance
`t > 0` from the body, `p + t e₁` on the first axis and `p + t e₂` on the second. The one-body
f · dr clock `1 − L/|y − p|` is the same at both. The one-body quadrupole clock differs between
them by `3ε/t³`. (At two places on opposite sides of the body, `p + u` and `p − u`, the
quadrupole term is the same: `quadrupole_reflect`.) -/
theorem quad_one_body_axis_difference (L ε : ℝ) (p : E3) (t : ℝ) (ht : 0 < t) :
    gridDist (ray p t) p = t ∧ gridDist (Function.update p 1 (p 1 + t)) p = t ∧
    1 - L / gridDist (ray p t) p = 1 - L / gridDist (Function.update p 1 (p 1 + t)) p ∧
    (1 - L / gridDist (ray p t) p + quadrupole ε p (ray p t)) -
      (1 - L / gridDist (Function.update p 1 (p 1 + t)) p +
        quadrupole ε p (Function.update p 1 (p 1 + t))) = 3 * ε / t ^ 3 := by
  obtain ⟨hd, hq⟩ := quadrupole_across ε p t ht
  have hr : gridDist (ray p t) p = t := by rw [gridDist_ray, abs_of_pos ht]
  refine ⟨hr, hd, by rw [hr, hd], ?_⟩
  rw [hr, hd, hq, quadrupole_ray ε p t ht]
  ring

/-- **GRC-7 for one body.** One body with the amount of energy `M` at the place `p`, `c ≠ 0`,
`L = 2GM/c²`, and `ε ≠ 0`. The clock is
`F_q(y) = 1 − L/|y − p| + ε (3 (y − p)₁² − |y − p|²)/|y − p|⁵`. Then:

1. `∇²F_q = 0` in the grid at every place `x ≠ p` (the test's local form);
2. `|x| (1 − F_q) → L` far away, the same total as for the f · dr clock `1 − L/|y − p|`;
3. for every `T` and every holding acceleration `gHold`, `√F_q` does not meet
   `AmountLawOnRayOne` (the clock step, the law of gravity with the amount of energy that each
   observer reads, the clock rate tending to 1 at infinite distance) on the ray on the first axis;
4. the added term is `k (v · (y − p))/|y − p|³` at every place `y ≠ p` for no `v` and no real
   `k`; that is the form of the first-order change of the one-body clock under a move of the
   body (`hasDerivAt_moved_body`), so the term is such a change under no move
   (`quadrupole_not_change_under_move`);
5. the f · dr clock rate `√(1 − L/|y − p|)` meets `AmountLawOnRayOne` on the same ray, for some
   `T` and `gHold`;
6. on the rulers `heldRulers`, `Δ_h √F_q = 0` on every open set off the body on which `F_q > 0`
   and the gradient of `F_q` is not zero;
7. such a set exists and is not empty;
8. for every amount `L'` and every place `p'`, `F_q` differs from the one-body clock
   `1 − L'/|y − p'|` at some place off `p` and `p'`.

No closed surface and no integral is in the statement: 1 and 6 are the test's local form, 2 is
the far total. Conjunct 5 alone uses `c ≠ 0`. -/
theorem closed_surface_test_passes_quadrupole_one_body (c G : ℝ) (hc : c ≠ 0) (M : ℝ) (p : E3)
    (ε : ℝ) (hε : ε ≠ 0) :
    (∀ x, x ≠ p →
      lap3 (fun y => 1 - 2 * G * M / c ^ 2 / gridDist y p + quadrupole ε p y) x = 0) ∧
    Tendsto (fun x => gridDist x 0 *
        (1 - (1 - 2 * G * M / c ^ 2 / gridDist x p + quadrupole ε p x)))
      (cocompact E3) (𝓝 (2 * G * M / c ^ 2)) ∧
    (∀ (T : ℝ) (gHold : E3 → E3 →L[ℝ] ℝ),
      ¬ AmountLawOnRayOne c G M p
        (fun y => Real.sqrt (1 - 2 * G * M / c ^ 2 / gridDist y p + quadrupole ε p y))
        gHold T) ∧
    (¬ ∃ (v : E3) (k : ℝ), ∀ y, y ≠ p →
      quadrupole ε p y = k * (∑ i, v i * (y i - p i)) / gridDist y p ^ 3) ∧
    (∃ (T : ℝ) (gHold : E3 → E3 →L[ℝ] ℝ),
      AmountLawOnRayOne c G M p
        (fun y => Real.sqrt (1 - 2 * G * M / c ^ 2 / gridDist y p)) gHold T) ∧
    (∀ W : Set E3, IsOpen W → (∀ y ∈ W, y ≠ p) →
      (∀ y ∈ W, 0 < 1 - 2 * G * M / c ^ 2 / gridDist y p + quadrupole ε p y) →
      (∀ y ∈ W, 0 < ∑ j, (2 * G * M / c ^ 2 * (y j - p j) / gridDist y p ^ 3 +
        gradQuad ε p y j) ^ 2) →
      ∀ x ∈ W, lapBeltrami
        (heldRulers (fun y => 1 - 2 * G * M / c ^ 2 / gridDist y p + quadrupole ε p y))
        (fun y => Real.sqrt (1 - 2 * G * M / c ^ 2 / gridDist y p + quadrupole ε p y))
        x = 0) ∧
    (∃ W : Set E3, IsOpen W ∧ W.Nonempty ∧ (∀ y ∈ W, y ≠ p) ∧
      (∀ y ∈ W, 0 < 1 - 2 * G * M / c ^ 2 / gridDist y p + quadrupole ε p y) ∧
      ∀ y ∈ W, 0 < ∑ j, (2 * G * M / c ^ 2 * (y j - p j) / gridDist y p ^ 3 +
        gradQuad ε p y j) ^ 2) ∧
    (∀ (L' : ℝ) (p' : E3), ¬ ∀ y, y ≠ p → y ≠ p' →
      1 - 2 * G * M / c ^ 2 / gridDist y p + quadrupole ε p y = 1 - L' / gridDist y p') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    closed_surface_test_passes_quadrupole c G hc (fun _ : Unit => M) (fun _ : Unit => p) () ε hε
  have hroot : quadRoot c G (fun _ : Unit => M) (fun _ : Unit => p) () ε =
      fun y => Real.sqrt (1 - 2 * G * M / c ^ 2 / gridDist y p + quadrupole ε p y) := by
    funext y
    simp only [quadRoot, amountLength_unit, quadClock_unit]
  have hfdr : fdrRoot c G (fun _ : Unit => M) (fun _ : Unit => p) =
      fun y => Real.sqrt (1 - 2 * G * M / c ^ 2 / gridDist y p) := by
    funext y
    simp [fdrRoot, amountLength_unit, pointSum]
  rw [amountLength_unit, quadClock_unit] at h1 h2 h6
  rw [hroot] at h3 h6
  rw [hfdr] at h5
  rw [quadGrad_unit] at h6
  rw [Fintype.sum_unique] at h2
  refine ⟨fun x hx => h1 x (fun _ => hx), h2,
    fun T gHold h => h3 T gHold ((amountLawOnRayOne_iff c G M p _ gHold T).mp h), h4, ?_,
    fun W hW hoff hpos hgrad x hx => h6 W hW (fun y hy _ => hoff y hy) hpos hgrad x hx,
    quad_one_body_held_region (2 * G * M / c ^ 2) ε hε p,
    fun L' p' => quad_one_body_ne_one_body ε hε (2 * G * M / c ^ 2) L' p p'⟩
  obtain ⟨T, gHold, h⟩ := h5
  exact ⟨T, gHold, (amountLawOnRayOne_iff c G M p _ gHold T).mpr h⟩

/-! ## 9. Added after the review REV-6: the clock of no finite arrangement -/

theorem ray_zero (p : E3) : ray p 0 = p := by
  simp [ray]

theorem continuous_ray (p : E3) : Continuous (ray p) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_ray p t).continuousAt

/-- `t³ · L/|ray p t − q| → 0` as `t → 0⁺`, for every place `q`. -/
theorem tendsto_cube_term (L : ℝ) (p q : E3) :
    Tendsto (fun t : ℝ => t ^ 3 * (L / gridDist (ray p t) q)) (𝓝[>] 0) (𝓝 0) := by
  by_cases h : q = p
  · subst h
    have h1 : Tendsto (fun t : ℝ => L * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun t : ℝ => L * t ^ 2) (𝓝 0) (𝓝 (L * 0 ^ 2)) :=
        (continuous_const.mul (continuous_id.pow 2)).tendsto 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [gridDist_ray, abs_of_pos ht0]
    field_simp
  · have hg : Continuous fun y : E3 => gridDist y q := by unfold gridDist; fun_prop
    have hc : Continuous fun t : ℝ => gridDist (ray p t) q := hg.comp (continuous_ray p)
    have h0 : gridDist (ray p 0) q ≠ 0 := by
      rw [ray_zero]
      exact (gridDist_pos p q (fun e => h e.symm)).ne'
    have h1 : Tendsto (fun t : ℝ => t ^ 3 * (L / gridDist (ray p t) q)) (𝓝 0)
        (𝓝 (0 ^ 3 * (L / gridDist (ray p 0) q))) :=
      ((continuous_id.pow 3).tendsto 0).mul (tendsto_const_nhds.div (hc.tendsto 0) h0)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h1
    exact h1.mono_left nhdsWithin_le_nhds

/-- `t³ · F(ray p t) → 0` as `t → 0⁺` for the f · dr clock `F = 1 − Σ L_b/|y − x_b|` of every
finite arrangement. -/
theorem tendsto_cube_pointSum {κ : Type*} [Fintype κ] (L : κ → ℝ) (X : κ → E3) (p : E3) :
    Tendsto (fun t : ℝ => t ^ 3 * pointSum L X (ray p t)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => t ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => t ^ 3) (𝓝 0) (𝓝 (0 ^ 3)) := (continuous_id.pow 3).tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ => ∑ a, t ^ 3 * (L a / gridDist (ray p t) (X a))) (𝓝[>] 0)
      (𝓝 (∑ _a : κ, (0 : ℝ))) :=
    tendsto_finsetSum Finset.univ fun a _ => tendsto_cube_term (L a) p (X a)
  rw [Finset.sum_const_zero] at h2
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards with t
  unfold pointSum
  rw [mul_sub, mul_one, Finset.mul_sum]

/-- For `ε ≠ 0` the quadrupole clock of any finite arrangement is not the f · dr clock
`1 − Σ L'_b/|y − x'_b|` of any finite arrangement of amounts of energy at any places: the two
differ at some place off the bodies of both. This holds for every number of bodies. -/
theorem quadClock_ne_pointSum {ι κ : Type*} [Fintype ι] [Fintype κ] (L : ι → ℝ) (X : ι → E3)
    (bb : ι) (ε : ℝ) (hε : ε ≠ 0) (L' : κ → ℝ) (X' : κ → E3) :
    ¬ ∀ y, (∀ a, y ≠ X a) → (∀ b, y ≠ X' b) → quadClock L X bb ε y = pointSum L' X' y := by
  intro h
  have hoff : ∀ q : E3, ∀ᶠ t in 𝓝[>] (0 : ℝ), ray (X bb) t ≠ q := by
    intro q
    by_cases hq : q = X bb
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : (0 : ℝ) < t := ht
      rw [hq]
      exact ray_ne (X bb) t ht0.ne'
    · have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ray (X bb) t ≠ q := by
        have hopen : IsOpen {y : E3 | y ≠ q} := isOpen_ne
        have hmem : ray (X bb) 0 ∈ {y : E3 | y ≠ q} := by
          rw [ray_zero]
          exact fun e => hq e.symm
        exact (continuous_ray (X bb)).continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)
      exact h1.filter_mono nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ^ 3 * pointSum L X (ray (X bb) t) + 2 * ε = t ^ 3 * pointSum L' X' (ray (X bb) t) := by
    have hA : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a, ray (X bb) t ≠ X a :=
      Filter.eventually_all.mpr fun a => hoff (X a)
    have hB : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ b, ray (X bb) t ≠ X' b :=
      Filter.eventually_all.mpr fun b => hoff (X' b)
    filter_upwards [hA, hB, self_mem_nhdsWithin] with t hta htb ht
    have ht0 : (0 : ℝ) < t := ht
    have e := h (ray (X bb) t) hta htb
    unfold quadClock at e
    rw [quadrupole_ray ε (X bb) t ht0] at e
    rw [← e]
    field_simp
  have hl : Tendsto (fun t : ℝ => t ^ 3 * pointSum L X (ray (X bb) t) + 2 * ε) (𝓝[>] 0)
      (𝓝 (0 + 2 * ε)) := (tendsto_cube_pointSum L X (X bb)).add tendsto_const_nhds
  have hr := tendsto_cube_pointSum L' X' (X bb)
  have hu := tendsto_nhds_unique (hl.congr' hev) hr
  exact hε (by linarith)

/-! ## Axioms -/

#print axioms line_quadrupole
#print axioms hasDerivAt_quadLine
#print axioms hasDerivAt_quadLine'
#print axioms quadrupole_line_facts
#print axioms lap3_quadrupole
#print axioms lap3_quadClock
#print axioms hasDerivAt_line_quadrupole
#print axioms hasDerivAt_line_quadClock
#print axioms quad_held_lapBeltrami
#print axioms continuousOn_quadrupole
#print axioms continuousOn_gradQuad
#print axioms exists_quad_held_region
#print axioms abs_quadrupole_le
#print axioms tendsto_quadrupole_zero
#print axioms far_quadrupole
#print axioms quadClock_far_total
#print axioms ray_ne
#print axioms quadrupole_ray_ne
#print axioms quadrupole_ray
#print axioms quadrupole_fails_amount_law_on_ray
#print axioms hasDerivAt_moved_body
#print axioms hasDerivAt_moved_body_term
#print axioms dipole_eq_first_order_move
#print axioms dipole_is_first_order_move
#print axioms ray_dot
#print axioms quadrupole_no_first_order_move
#print axioms quadrupole_not_change_under_move
#print axioms gridDist_of_sub_eq
#print axioms gridDist_self
#print axioms quadrupole_reflect
#print axioms quad_one_body_ne_one_body
#print axioms closed_surface_test_passes_quadrupole
#print axioms amountLawOnRayOne_iff
#print axioms amountLength_unit
#print axioms quadClock_unit
#print axioms quadGrad_unit
#print axioms quad_one_body_ray_values
#print axioms quad_one_body_held_place
#print axioms quad_one_body_held_region
#print axioms quadrupole_across
#print axioms quad_one_body_axis_difference
#print axioms closed_surface_test_passes_quadrupole_one_body

#print axioms Proofs.GRConservation.ray_zero
#print axioms Proofs.GRConservation.continuous_ray
#print axioms Proofs.GRConservation.tendsto_cube_term
#print axioms Proofs.GRConservation.tendsto_cube_pointSum
#print axioms Proofs.GRConservation.quadClock_ne_pointSum
end Proofs.GRConservation
