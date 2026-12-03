import Mathlib
import Proofs.FieldEquations.CurvatureForm

/-!
# FIELD-1 · SeveralBodies: the exact sum, the potential energy once, and the parting `q₁q₂`

Module `Proofs.FieldEquations.SeveralBodies` (FIELD-1, piece 3). Imports Mathlib and
`Proofs.FieldEquations.CurvatureForm` (for the grid `E3`, `gridDist` and `pointSum`).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The draft *Curved Space from f · dr*, v5.1, section 13, lines 13− and 14− (red, comparison side)
and 20+ and 21+ (green):
* 13− "For bodies at rest on one line and held apart, the clock rates multiply (Weyl's solutions,
  with each body's rate taken in his coordinates); for two deficits q₁ and q₂:" 14− `F = (1−q₁)(1−q₂)`.
* 20+ `F(x) = 1 − Σₐ Lₐ/|x − xₐ|`, `Lₐ = 2G𝓜ₐ/c²`; 21+ "The squared-clock deficits add, exactly:
  for the same two deficits F = 1 − q₁ − q₂ (Section 4, statement 7)."

## Contents

1. The grid's distance (`gridDist_triangle`), the derivative of the sum (`hasFDerivAt_pointSum`).
2. The exact sum from the addition of the accelerations, with no field equation:
   `sum_from_gradient` (a clock whose gradient is the sum of the point masses' terms, at A's rate
   far away, is the sum, at every place off the masses), `grad_of_frame_law` (each frame's law with
   the masses it reads, `𝓜ₐ/fⁿ`, and the clock step on the ruler along the force give that
   gradient for `f^{n+1}`), `several_bodies_clock` (every `n`; `n = 1`: `F = 1 − Σ Lₐ/|x − xₐ|`).
3. The parting from the multiplied rates: `parting_q1q2`, `fdr_clock_slower`, `parting_numbers`,
   `cancel_point_clock`.
4. CS-A22, the potential energy counted once: `entries_count_once`, `far_total`, `place_of_U`,
   `trap_counts_twice`, `trap_numbers`.
-/

open Filter Topology

namespace Proofs.FieldEquations

open Proofs.KnownFalse
open Proofs.KnownFalse.HiddenStaticConstant

/-! ## 1. The grid -/

theorem gridDist_eq_dist (x a : E3) :
    gridDist x a = dist (WithLp.toLp 2 x) (WithLp.toLp 2 a) := by
  rw [EuclideanSpace.dist_eq]
  simp [gridDist, Real.dist_eq, sq_abs]

theorem gridDist_triangle (x y z : E3) : gridDist x z ≤ gridDist x y + gridDist y z := by
  rw [gridDist_eq_dist, gridDist_eq_dist, gridDist_eq_dist]
  exact dist_triangle _ _ _

theorem gridDist_comm (x y : E3) : gridDist x y = gridDist y x := by
  rw [gridDist_eq_dist, gridDist_eq_dist, dist_comm]

theorem gridDist_pos (x a : E3) (h : x ≠ a) : 0 < gridDist x a :=
  Real.sqrt_pos.mpr (gridDist_sq_pos x a h)

theorem norm_sub_le_gridDist (x a : E3) : ‖x - a‖ ≤ gridDist x a := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs, Pi.sub_apply]
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun j => (x j - a j) ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)

/-- The gradient of a sum of point masses' terms, `Σₐ λₐ (x − xₐ)/|x − xₐ|³`, as a linear map. -/
noncomputable def gradSum {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (x : E3) :
    E3 →L[ℝ] ℝ :=
  ∑ a, (L a / gridDist x (X a) ^ 3) •
    ∑ i, (x i - X a i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i

theorem hasFDerivAt_sqSum (x a : E3) :
    HasFDerivAt (fun y : E3 => ∑ j, (y j - a j) ^ 2)
      (∑ j, (2 * (x j - a j)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) x := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin 3)), HasFDerivAt (fun y : E3 => (y j - a j) ^ 2)
      ((2 * (x j - a j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) x := by
    intro j _
    have := ((hasFDerivAt_apply (𝕜 := ℝ) j x).sub_const (a j)).pow 2
    convert this using 1
    simp
  have := HasFDerivAt.sum h
  convert this using 1
  funext y
  simp

theorem hasFDerivAt_invDist (x a : E3) (h : x ≠ a) :
    HasFDerivAt (fun y => 1 / gridDist y a)
      (-(1 / gridDist x a ^ 3) •
        ∑ i, (x i - a i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x := by
  have hpos := gridDist_sq_pos x a h
  have hs : 0 < Real.sqrt (∑ j, (x j - a j) ^ 2) := Real.sqrt_pos.mpr hpos
  have h1 := (hasFDerivAt_sqSum x a).sqrt hpos.ne'
  have h2 := (hasDerivAt_inv hs.ne').comp_hasFDerivAt x h1
  convert h2 using 1
  · funext y; simp [gridDist]
  · unfold gridDist
    ext v
    simp [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp

/-- The derivative of the sum of step 7 off the masses: `∇F = Σₐ Lₐ (x − xₐ)/|x − xₐ|³`. -/
theorem hasFDerivAt_pointSum {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (x : E3)
    (hx : ∀ a, x ≠ X a) : HasFDerivAt (pointSum L X) (gradSum L X x) x := by
  have h : ∀ a ∈ (Finset.univ : Finset ι), HasFDerivAt (fun y => L a * (1 / gridDist y (X a)))
      (L a • (-(1 / gridDist x (X a) ^ 3) •
        ∑ i, (x i - X a i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)) x :=
    fun a _ => (hasFDerivAt_invDist x (X a) (hx a)).const_mul (L a)
  have hs := (HasFDerivAt.sum h).const_sub 1
  convert hs using 1
  · funext y; simp [pointSum, div_eq_mul_inv]
  · unfold gradSum
    ext v
    simp [Finset.smul_sum, Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    have := gridDist_pos x (X a) (hx a)
    field_simp

/-! ## 2. The exact sum, from the addition of the accelerations -/

theorem pointSum_tendsto_one {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) :
    Tendsto (pointSum L X) (cocompact E3) (𝓝 1) := by
  have hterm : ∀ a, Tendsto (fun x => L a / gridDist x (X a)) (cocompact E3) (𝓝 0) := by
    intro a
    have hd : Tendsto (fun x => gridDist x (X a)) (cocompact E3) atTop := by
      have h1 : Tendsto (fun x : E3 => ‖x‖ - ‖X a‖) (cocompact E3) atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_norm_cocompact_atTop
      refine tendsto_atTop_mono (fun x => ?_) h1
      have := norm_sub_le_gridDist x (X a)
      have := norm_sub_norm_le x (X a)
      linarith
    exact tendsto_const_nhds.div_atTop hd
  have hsum : Tendsto (fun x => ∑ a, L a / gridDist x (X a)) (cocompact E3) (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset ι) fun a _ => hterm a
    simpa using this
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub hsum
  rw [sub_zero] at this
  exact this

/-- **SB-1.** The clock of an arrangement of point masses, with no field equation: a function whose
gradient is, at every place off the masses, the sum of the point masses' terms
`Σₐ λₐ (x − xₐ)/|x − xₐ|³`, and which tends to 1 far away, is `1 − Σₐ λₐ/|x − xₐ|` at every place
off the masses. (The grid minus finitely many points is connected.) -/
theorem sum_from_gradient {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (Q : E3 → ℝ)
    (hgrad : ∀ x, (∀ a, x ≠ X a) → HasFDerivAt Q (gradSum L X x) x)
    (hfar : Tendsto Q (cocompact E3) (𝓝 1)) :
    ∀ x, (∀ a, x ≠ X a) → Q x = pointSum L X x := by
  set U : Set E3 := (Set.range X)ᶜ with hUdef
  have hmem : ∀ y, y ∈ U ↔ ∀ a, y ≠ X a := by
    intro y
    simp only [hUdef, Set.mem_compl_iff, Set.mem_range, not_exists]
    exact forall_congr' fun a => ne_comm
  have hUo : IsOpen U := (Set.finite_range X).isClosed.isOpen_compl
  have hrank : 1 < Module.rank ℝ E3 := by rw [rank_fin_fun]; norm_num
  have hUc : IsPreconnected U :=
    ((Set.countable_range X).isPathConnected_compl_of_one_lt_rank hrank).isConnected.isPreconnected
  set D : E3 → ℝ := fun y => Q y - pointSum L X y with hDdef
  have hD : ∀ y ∈ U, HasFDerivAt D 0 y := fun y hy => by
    have := (hgrad y ((hmem y).mp hy)).sub (hasFDerivAt_pointSum L X y ((hmem y).mp hy))
    rw [sub_self] at this
    exact this
  have hconst : ∀ y ∈ U, ∀ z ∈ U, D y = D z := fun y hy z hz =>
    hUo.is_const_of_fderiv_eq_zero hUc
      (fun w hw => (hD w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hD w hw).fderiv) hy hz
  have hDlim : Tendsto D (cocompact E3) (𝓝 0) := by
    have := hfar.sub (pointSum_tendsto_one L X)
    simpa using this
  intro x hx
  have hxU : x ∈ U := (hmem x).mpr hx
  have hUcc : U ∈ cocompact E3 := (Set.finite_range X).isCompact.compl_mem_cocompact
  have hev : D =ᶠ[cocompact E3] fun _ => D x := by
    filter_upwards [hUcc] with y hy using hconst y hy x hxU
  have hlim : Tendsto D (cocompact E3) (𝓝 (D x)) := (tendsto_congr' hev).mpr tendsto_const_nhds
  have h0 := tendsto_nhds_unique hlim hDlim
  simp only [hDdef] at h0
  linarith

/-- **SB-2.** Each frame's law of gravity with the masses it reads, `𝓜ₐ/fⁿ` (every `n`), the
accelerations of the point masses added, each with the inverse square, and premise 3's clock step
on the ruler along the force (`∇f = g_hold/c²` in the grid), give
`∇(f^{n+1}) = Σₐ ((n+1)G𝓜ₐ/c²) (x − xₐ)/|x − xₐ|³`. For `n = 1`:
`(c²/2)∇F = Σₐ G𝓜ₐ (x − xₐ)/|x − xₐ|³`, the equation of step 7. -/
theorem grad_of_frame_law {ι : Type*} [Fintype ι] (c G : ℝ) (hc : c ≠ 0) (n : ℕ)
    (Mₐ : ι → ℝ) (X : ι → E3) (f : E3 → ℝ) (x : E3) (hfx : f x ≠ 0)
    (gHold : E3 →L[ℝ] ℝ)
    (hstep : HasFDerivAt f ((1 / c ^ 2) • gHold) x)
    (hlaw : gHold = (1 / f x ^ n) • ∑ a, (G * Mₐ a / gridDist x (X a) ^ 3) •
      ∑ i, (x i - X a i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) :
    HasFDerivAt (fun y => f y ^ (n + 1))
      (gradSum (fun a => ((n : ℝ) + 1) * G * Mₐ a / c ^ 2) X x) x := by
  have h := hstep.pow (n + 1)
  convert h using 1
  rw [hlaw]
  unfold gradSum
  ext v
  simp [Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  field_simp

/-- **SB-3.** Statement 7, for every power `n` of the law holding `𝓜ₐ/fⁿ`: with the clock at A's
rate far away, `f^{n+1} = 1 − Σₐ ((n+1)G𝓜ₐ/c²)/|x − xₐ|` at every place off the masses; the
deficits of `f^{n+1}` add exactly. For `n = 1`, the case the update at every step forces (OB-7),
`F = f² = 1 − Σₐ Lₐ/|x − xₐ|`, `Lₐ = 2G𝓜ₐ/c²`: the squared-clock deficits add exactly. -/
theorem several_bodies_clock {ι : Type*} [Fintype ι] (c G : ℝ) (hc : c ≠ 0) (n : ℕ)
    (Mₐ : ι → ℝ) (X : ι → E3) (f : E3 → ℝ) (gHold : E3 → E3 →L[ℝ] ℝ)
    (hpos : ∀ x, (∀ a, x ≠ X a) → f x ≠ 0)
    (hstep : ∀ x, (∀ a, x ≠ X a) → HasFDerivAt f ((1 / c ^ 2) • gHold x) x)
    (hlaw : ∀ x, (∀ a, x ≠ X a) → gHold x = (1 / f x ^ n) •
      ∑ a, (G * Mₐ a / gridDist x (X a) ^ 3) •
        ∑ i, (x i - X a i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)
    (hfar : Tendsto f (cocompact E3) (𝓝 1)) :
    ∀ x, (∀ a, x ≠ X a) →
      f x ^ (n + 1) = pointSum (fun a => ((n : ℝ) + 1) * G * Mₐ a / c ^ 2) X x := by
  apply sum_from_gradient
  · intro x hx
    exact grad_of_frame_law c G hc n Mₐ X f x (hpos x hx) (gHold x) (hstep x hx) (hlaw x hx)
  · simpa using hfar.pow (n + 1)

/-- **SB-4.** For `n = 1`: `F = f² = 1 − Σₐ Lₐ/|x − xₐ|` with `Lₐ = 2G𝓜ₐ/c²`. -/
theorem several_bodies_F {ι : Type*} [Fintype ι] (c G : ℝ) (hc : c ≠ 0)
    (Mₐ : ι → ℝ) (X : ι → E3) (f : E3 → ℝ) (gHold : E3 → E3 →L[ℝ] ℝ)
    (hpos : ∀ x, (∀ a, x ≠ X a) → f x ≠ 0)
    (hstep : ∀ x, (∀ a, x ≠ X a) → HasFDerivAt f ((1 / c ^ 2) • gHold x) x)
    (hlaw : ∀ x, (∀ a, x ≠ X a) → gHold x = (1 / f x ^ 1) •
      ∑ a, (G * Mₐ a / gridDist x (X a) ^ 3) •
        ∑ i, (x i - X a i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)
    (hfar : Tendsto f (cocompact E3) (𝓝 1)) :
    ∀ x, (∀ a, x ≠ X a) → f x ^ 2 = pointSum (fun a => 2 * G * Mₐ a / c ^ 2) X x := by
  intro x hx
  have h := several_bodies_clock c G hc 1 Mₐ X f gHold hpos hstep hlaw hfar x hx
  rw [show (fun a => ((1 : ℕ) + 1 : ℝ) * G * Mₐ a / c ^ 2) = fun a => 2 * G * Mₐ a / c ^ 2 by
    funext a; norm_num] at h
  exact h

/-! ## 3. The parting from the multiplied rates -/

/-- **SB-5.** The exact parting. For the same two deficits, the f · dr clock is `1 − q₁ − q₂` and
the multiplied rates (general relativity's, Weyl's solutions; comparison side) are
`(1 − q₁)(1 − q₂)`: they differ by exactly `q₁q₂`. -/
theorem parting_q1q2 (q₁ q₂ : ℝ) : (1 - q₁) * (1 - q₂) - (1 - q₁ - q₂) = q₁ * q₂ := by ring

/-- **SB-6.** For two positive deficits the f · dr clock is the slower, and the redshift of light
leaving that place is the higher, always. -/
theorem fdr_clock_slower (q₁ q₂ : ℝ) (h₁ : 0 < q₁) (h₂ : 0 < q₂) (hF : 0 < 1 - q₁ - q₂) :
    1 - q₁ - q₂ < (1 - q₁) * (1 - q₂) ∧
      1 / Real.sqrt ((1 - q₁) * (1 - q₂)) < 1 / Real.sqrt (1 - q₁ - q₂) := by
  have hlt : 1 - q₁ - q₂ < (1 - q₁) * (1 - q₂) := by nlinarith [mul_pos h₁ h₂]
  refine ⟨hlt, ?_⟩
  have hs : 0 < Real.sqrt (1 - q₁ - q₂) := Real.sqrt_pos.mpr hF
  exact one_div_lt_one_div_of_lt hs (Real.sqrt_lt_sqrt hF.le hlt)

/-- **SB-7.** The draft's numbers: the deficits `1/4` and `1/12` (the place 4000 of the two-body
example) give `F = 2/3` here and `11/16` for the multiplied rates; the deficits `0.3` and `0.3`
give `0.4` and `0.49`. -/
theorem parting_numbers :
    (1 - (1 / 4 : ℝ) - 1 / 12 = 2 / 3) ∧ ((1 - (1 / 4 : ℝ)) * (1 - 1 / 12) = 11 / 16) ∧
    (1 - (3 / 10 : ℝ) - 3 / 10 = 2 / 5) ∧ ((1 - (3 / 10 : ℝ)) * (1 - 3 / 10) = 49 / 100) := by
  norm_num

/-- **SB-8.** The two-body example of step 7, `L₁ = 1000` at 0 and `L₂ = 500` at 10 000 on one
line. At `x = 10000(2 − √2)` (5857.9) the gravitational forces of the two bodies cancel,
`L₁/x² = L₂/(10000 − x)²`, and the clock is `F = (17 − 2√2)/20` (0.708579): slow by both
deficits, `(2 + √2)/20` and `(1 + √2)/20`. -/
theorem cancel_point_clock :
    let x : ℝ := 10000 * (2 - Real.sqrt 2)
    (1000 : ℝ) / x ^ 2 = 500 / (10000 - x) ^ 2 ∧
      1000 / x = (2 + Real.sqrt 2) / 20 ∧ 500 / (10000 - x) = (1 + Real.sqrt 2) / 20 ∧
      1 - 1000 / x - 500 / (10000 - x) = (17 - 2 * Real.sqrt 2) / 20 := by
  intro x
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hgt : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hx : x ≠ 0 := by simp only [x]; nlinarith
  have hy : 10000 - x ≠ 0 := by simp only [x]; nlinarith
  have hxy : 10000 - x = 10000 * (Real.sqrt 2 - 1) := by simp only [x]; ring
  have hA : 1000 / x = (2 + Real.sqrt 2) / 20 := by
    simp only [x]
    rw [div_eq_div_iff (by nlinarith) (by norm_num)]
    nlinarith
  have hB : 500 / (10000 - x) = (1 + Real.sqrt 2) / 20 := by
    rw [hxy, div_eq_div_iff (by nlinarith) (by norm_num)]
    nlinarith
  refine ⟨?_, hA, hB, ?_⟩
  · rw [hxy]
    simp only [x]
    rw [div_eq_div_iff (by positivity) (by nlinarith)]
    have h4 : Real.sqrt 2 ^ 4 = 4 := by nlinarith
    nlinarith
  · rw [hA, hB]; ring

/-! ## 4. CS-A22: the potential energy of two bodies, counted once -/

/-- **SB-9.** Three entries, three point masses: the two bodies and the potential energy between
them, each with its mass equivalent (`U₁₂/c²` negative for a bound pair). Their lengths add up to
the length of the whole count, `2G(E₁ + E₂ + U₁₂)/c⁴`, with the potential energy in it once. -/
theorem entries_count_once (G c E₁ E₂ U₁₂ : ℝ) :
    2 * G * (E₁ / c ^ 2) / c ^ 2 + 2 * G * (E₂ / c ^ 2) / c ^ 2 + 2 * G * (U₁₂ / c ^ 2) / c ^ 2 =
      2 * G * ((E₁ + E₂ + U₁₂) / c ^ 2) / c ^ 2 := by ring

/-- **SB-10.** Far from every point mass the sum goes over into one point mass with the total
count: `|x| (1 − F(x)) → Σₐ Lₐ`, wherever the entries (the potential energy's included) sit. -/
theorem far_total {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) :
    Tendsto (fun x => gridDist x 0 * (1 - pointSum L X x)) (cocompact E3) (𝓝 (∑ a, L a)) := by
  have hd : ∀ a, Tendsto (fun x => gridDist x (X a)) (cocompact E3) atTop := by
    intro a
    have h1 : Tendsto (fun x : E3 => ‖x‖ - ‖X a‖) (cocompact E3) atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_norm_cocompact_atTop
    refine tendsto_atTop_mono (fun x => ?_) h1
    have := norm_sub_le_gridDist x (X a)
    have := norm_sub_norm_le x (X a)
    linarith
  have hratio : ∀ a, Tendsto (fun x => gridDist x 0 / gridDist x (X a)) (cocompact E3) (𝓝 1) := by
    intro a
    have hsmall : Tendsto (fun x => (gridDist x 0 - gridDist x (X a)) / gridDist x (X a))
        (cocompact E3) (𝓝 0) := by
      have hb : ∀ x, |gridDist x 0 - gridDist x (X a)| ≤ gridDist (X a) 0 := by
        intro x
        rw [abs_le]
        have t1 := gridDist_triangle x (X a) 0
        have t2 := gridDist_triangle x 0 (X a)
        rw [gridDist_comm 0 (X a)] at t2
        constructor <;> linarith
      have hinv := (hd a).inv_tendsto_atTop
      have hlim := hinv.mul_const (gridDist (X a) 0)
      rw [zero_mul] at hlim
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [(hd a).eventually_gt_atTop 0] with x hx
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hx, Pi.inv_apply, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hb x) (inv_nonneg.mpr hx.le)
    have := hsmall.const_add 1
    rw [add_zero] at this
    refine (tendsto_congr' ?_).mp this
    filter_upwards [(hd a).eventually_gt_atTop 0] with x hx
    field_simp
    ring
  have hsum := tendsto_finsetSum (Finset.univ : Finset ι) fun a _ => (hratio a).const_mul (L a)
  simp only [mul_one] at hsum
  refine (tendsto_congr' ?_).mp hsum
  filter_upwards with x
  simp only [pointSum, sub_sub_cancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **SB-11.** Where the potential energy's point mass sits changes the clock only beyond the first
order. Moving the entry `σ` (length `L_σ = 2Gσ/c²`) from the place at distance `s₁` to the place at
distance `s₂` changes `F` by exactly `L_σ (1/s₁ − 1/s₂)`, at most `|L_σ| d/(s₁s₂)` with `d` the
distance between the two places; `σ` is of the size of the product of the two bodies' deficits. -/
theorem place_of_U (Lσ : ℝ) (x p₁ p₂ : E3) (h₁ : x ≠ p₁) (h₂ : x ≠ p₂) :
    (1 - Lσ / gridDist x p₂) - (1 - Lσ / gridDist x p₁) =
        Lσ * (1 / gridDist x p₁ - 1 / gridDist x p₂) ∧
      |Lσ * (1 / gridDist x p₁ - 1 / gridDist x p₂)| ≤
        |Lσ| * gridDist p₁ p₂ / (gridDist x p₁ * gridDist x p₂) := by
  have hs₁ := gridDist_pos x p₁ h₁
  have hs₂ := gridDist_pos x p₂ h₂
  refine ⟨by ring, ?_⟩
  have hdiff : 1 / gridDist x p₁ - 1 / gridDist x p₂ =
      (gridDist x p₂ - gridDist x p₁) / (gridDist x p₁ * gridDist x p₂) := by
    field_simp
  have hb : |gridDist x p₂ - gridDist x p₁| ≤ gridDist p₁ p₂ := by
    rw [abs_le]
    have t1 := gridDist_triangle x p₁ p₂
    have t2 := gridDist_triangle x p₂ p₁
    rw [gridDist_comm p₂ p₁] at t2
    constructor <;> linarith
  rw [hdiff, abs_mul, abs_div, abs_of_pos (mul_pos hs₁ hs₂), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (mul_pos hs₁ hs₂).le)
    (abs_nonneg _)

/-- **SB-12.** The trap of CS-A22: giving each body its own count times the clock rate the other
makes at its place, `m₁√(1 − 2am₂) + m₂√(1 − 2am₁)`, holds the potential energy of the pair twice.
Its first-order coefficient in `a = G/(c²d)` is `−2m₁m₂`, against `−m₁m₂` for the count of the pair,
`B = m₁ + m₂ − a m₁m₂ − ½a²m₁m₂(m₁ + m₂)`. -/
theorem trap_counts_twice (m₁ m₂ : ℝ) :
    HasDerivAt (fun a => m₁ * Real.sqrt (1 - 2 * a * m₂) + m₂ * Real.sqrt (1 - 2 * a * m₁))
      (-2 * (m₁ * m₂)) 0 ∧
    HasDerivAt (fun a => m₁ + m₂ - a * m₁ * m₂ - a ^ 2 * m₁ * m₂ * (m₁ + m₂) / 2)
      (-(m₁ * m₂)) 0 := by
  constructor
  · have hu : ∀ m : ℝ, HasDerivAt (fun a => 1 - 2 * a * m) (-(2 * m)) 0 := by
      intro m
      have := ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * m)).const_sub 1
      convert this using 1
      · funext a; ring
      · ring
    have h1 := ((hu m₂).sqrt (by norm_num)).const_mul m₁
    have h2 := ((hu m₁).sqrt (by norm_num)).const_mul m₂
    convert h1.add h2 using 1
    simp
    ring
  · have := ((((hasDerivAt_id' (0 : ℝ)).mul_const (m₁ * m₂)).const_sub (m₁ + m₂)).sub
      (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (m₁ * m₂ * (m₁ + m₂))).div_const 2))
    convert this using 1
    · funext a; simp only [Pi.sub_apply]; ring
    · simp

/-- **SB-13.** CS-A22's worked case, `m₁ = 500`, `m₂ = 250`, `d = 10 000`, `G = c = 1`
(`a = 10⁻⁴`): the count of the pair through the second order is `737.03125`, and the trap gives
about `724.51`, between `724.5` and `724.52`. -/
theorem trap_numbers :
    let a : ℝ := 1 / 10000
    (500 : ℝ) + 250 - a * 500 * 250 - a ^ 2 * 500 * 250 * (500 + 250) / 2 = 737.03125 ∧
      724.5 < 500 * Real.sqrt (1 - 2 * a * 250) + 250 * Real.sqrt (1 - 2 * a * 500) ∧
      500 * Real.sqrt (1 - 2 * a * 250) + 250 * Real.sqrt (1 - 2 * a * 500) < 724.52 := by
  intro a
  have e1 : (1 : ℝ) - 2 * a * 250 = 19 / 20 := by simp only [a]; norm_num
  have e2 : (1 : ℝ) - 2 * a * 500 = 9 / 10 := by simp only [a]; norm_num
  rw [e1, e2]
  have l1 : (0.97467 : ℝ) < Real.sqrt (19 / 20) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u1 : Real.sqrt (19 / 20) < 0.97468 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have l2 : (0.94868 : ℝ) < Real.sqrt (9 / 10) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u2 : Real.sqrt (9 / 10) < 0.94869 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by simp only [a]; norm_num, by linarith, by linarith⟩

/-! ## Axioms -/

#print axioms gridDist_eq_dist
#print axioms gridDist_triangle
#print axioms gridDist_comm
#print axioms gridDist_pos
#print axioms norm_sub_le_gridDist
#print axioms hasFDerivAt_sqSum
#print axioms hasFDerivAt_invDist
#print axioms hasFDerivAt_pointSum
#print axioms pointSum_tendsto_one
#print axioms sum_from_gradient
#print axioms grad_of_frame_law
#print axioms several_bodies_clock
#print axioms several_bodies_F
#print axioms parting_q1q2
#print axioms fdr_clock_slower
#print axioms parting_numbers
#print axioms cancel_point_clock
#print axioms entries_count_once
#print axioms far_total
#print axioms place_of_U
#print axioms trap_counts_twice
#print axioms trap_numbers

end Proofs.FieldEquations
