import Gemini.A.Defs

/-!
# Gemini · A · Lemmas: general mathematics used by agent A's modules

No claim of the package is stated here; these are mathematical helper facts (calculus on
intervals, square-root and logarithm bounds) used in the proofs. Certified: no `sorry`, no axiom.
-/

open Real Filter Topology MeasureTheory Set

namespace GUT.Lemmas

/-- A function with zero derivative at every point of `Ioi a` is constant there. -/
theorem const_of_hasDerivAt_zero_Ioi {h : ℝ → ℝ} {a : ℝ}
    (hd : ∀ x, a < x → HasDerivAt h 0 x) {x y : ℝ} (hx : a < x) (hy : a < y) : h x = h y := by
  have hdiff : DifferentiableOn ℝ h (Ioi a) := fun z hz => (hd z hz).differentiableAt.differentiableWithinAt
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hdiff
    (fun z hz => (hd z hz).deriv) hx hy

/-- Two-sided bound on a square root from rational squares. -/
theorem abs_sqrt_sub_lt {x v t : ℝ} (ht : 0 < t) (h0 : 0 ≤ v - t) (hlo : (v - t) ^ 2 < x)
    (hhi : x < (v + t) ^ 2) : |Real.sqrt x - v| < t := by
  have h1 : v - t < Real.sqrt x := (Real.lt_sqrt h0).2 hlo
  have h2 : Real.sqrt x < v + t := (Real.sqrt_lt' (by linarith)).2 hhi
  rw [abs_lt]; constructor <;> linarith

/-- Lower and upper bounds of √x from rational squares. -/
theorem sqrt_bounds {x lo hi : ℝ} (h0 : 0 ≤ lo) (hlo : lo ^ 2 < x) (hhi0 : 0 < hi)
    (hhi : x < hi ^ 2) : lo < Real.sqrt x ∧ Real.sqrt x < hi :=
  ⟨(Real.lt_sqrt h0).2 hlo, (Real.sqrt_lt' hhi0).2 hhi⟩

/-- The logarithm series with its remainder (mathlib's `Real.abs_log_sub_add_sum_range_le`),
written as two bounds on log(1 − x). -/
theorem log_one_sub_bounds {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - |x| ^ (n + 1) / (1 - |x|) ≤ Real.log (1 - x) ∧
    Real.log (1 - x) ≤ -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + |x| ^ (n + 1) / (1 - |x|) := by
  have h := Real.abs_log_sub_add_sum_range_le hx n
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- d/ds (1 − L/s) = L/s². -/
theorem hasDerivAt_one_sub_div (L r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun s => 1 - L / s) (L / r ^ 2) r := by
  have h := (((hasDerivAt_id r).inv hr).const_mul L).const_sub 1
  convert h using 1
  · funext t; simp [div_eq_mul_inv]
  · simp; field_simp

/-- d/ds √(1 − L/s) = (L/s²)/(2√(1 − L/s)) on s > L > 0. -/
theorem hasDerivAt_sqrt_one_sub_div (L r : ℝ) (hL : 0 < L) (hr : L < r) :
    HasDerivAt (fun s => Real.sqrt (1 - L / s)) (L / r ^ 2 / (2 * Real.sqrt (1 - L / r))) r := by
  have hr0 : r ≠ 0 := (lt_trans hL hr).ne'
  have hpos : 0 < 1 - L / r := by
    rw [sub_pos, div_lt_one (lt_trans hL hr)]; exact hr
  exact (hasDerivAt_one_sub_div L r hr0).sqrt hpos.ne'

/-- 0 < 1 − L/r < 1 on r > L > 0. -/
theorem one_sub_div_pos {L r : ℝ} (hL : 0 < L) (hr : L < r) : 0 < 1 - L / r := by
  rw [sub_pos, div_lt_one (lt_trans hL hr)]; exact hr

theorem one_sub_div_lt_one {L r : ℝ} (hL : 0 < L) (hr : L < r) : 1 - L / r < 1 := by
  have : 0 < L / r := div_pos hL (lt_trans hL hr)
  linarith

/-- Bounds on log q for q = 2ᵏ(1 − x), |x| < 1: mathlib's log 2 bounds (`Real.log_two_gt_d9`,
`Real.log_two_lt_d9`) and the series of log(1 − x) with its remainder. Used by the generated
numerical checks (`Gemini.A.Numbers`). -/
theorem log_bounds_mul {q x : ℝ} (k : ℕ) (n : ℕ) (hq : q = 2 ^ k * (1 - x)) (hx : |x| < 1) :
    k * 0.6931471803 - (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - |x| ^ (n + 1) / (1 - |x|)
      ≤ Real.log q ∧
    Real.log q ≤ k * 0.6931471808 - (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) +
      |x| ^ (n + 1) / (1 - |x|) := by
  have h1x : 0 < 1 - x := by have := (abs_lt.1 hx).2; linarith
  have hlq : Real.log q = k * Real.log 2 + Real.log (1 - x) := by
    rw [hq, Real.log_mul (by positivity) h1x.ne', Real.log_pow]
  have hb := log_one_sub_bounds hx n
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have e1 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hk
  have e2 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hk
  rw [hlq]
  constructor <;> linarith [hb.1, hb.2]

/-- Bounds on log q for q = (1 − x)/2ᵏ, |x| < 1. -/
theorem log_bounds_div {q x : ℝ} (k : ℕ) (n : ℕ) (hq : q = (1 - x) / 2 ^ k) (hx : |x| < 1) :
    -(k * 0.6931471808) - (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - |x| ^ (n + 1) / (1 - |x|)
      ≤ Real.log q ∧
    Real.log q ≤ -(k * 0.6931471803) - (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) +
      |x| ^ (n + 1) / (1 - |x|) := by
  have h1x : 0 < 1 - x := by have := (abs_lt.1 hx).2; linarith
  have hlq : Real.log q = Real.log (1 - x) - k * Real.log 2 := by
    rw [hq, Real.log_div h1x.ne' (by positivity), Real.log_pow]
  have hb := log_one_sub_bounds hx n
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have e1 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hk
  have e2 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hk
  rw [hlq]
  constructor <;> linarith [hb.1, hb.2]

/-- (y²)^{−3/2} = 1/y³ for y > 0. -/
theorem rpow_neg_three_halves (y : ℝ) (hy : 0 < y) : (y ^ 2) ^ (-(3 : ℝ) / 2) = 1 / y ^ 3 := by
  have h : (y ^ 2) ^ (-(3 : ℝ) / 2) = y ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy.le]; norm_num
  rw [h, Real.rpow_neg hy.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]

/-- The algebra of CS-9.1-3: with v² = c²(1 − F) and dt = dT − v dr/(c²F),
−Fc²dt² + dr²/F = −c²dT² + (dr + v dT)². -/
theorem pg_identity (F c v dT dr : ℝ) (hF : F ≠ 0) (hc : c ≠ 0) (hv2 : v ^ 2 = c ^ 2 * (1 - F)) :
    -F * c ^ 2 * (dT - v * dr / (c ^ 2 * F)) ^ 2 + dr ^ 2 / F = -c ^ 2 * dT ^ 2 + (dr + v * dT) ^ 2 := by
  have key : (-F * c ^ 2 * (dT - v * dr / (c ^ 2 * F)) ^ 2 + dr ^ 2 / F) -
      (-c ^ 2 * dT ^ 2 + (dr + v * dT) ^ 2) =
      -(v ^ 2 - c ^ 2 * (1 - F)) * (dT ^ 2 + dr ^ 2 / (c ^ 2 * F)) := by
    field_simp; ring
  rw [hv2, sub_self, neg_zero, zero_mul] at key
  linarith

/-- The algebra of CS-9.1-5: with q² = e² − F and dt = (dT_e − q dr/(cF))/e,
−Fc²dt² + dr²/F = −c²dT_e² + (dr + cq dT_e)²/e². -/
theorem pg_identity_e (F c e q dTe dr : ℝ) (hF : F ≠ 0) (hc : c ≠ 0) (he : e ≠ 0)
    (hq2 : q ^ 2 = e ^ 2 - F) :
    -F * c ^ 2 * ((dTe - q * dr / (c * F)) / e) ^ 2 + dr ^ 2 / F =
      -c ^ 2 * dTe ^ 2 + (dr + c * q * dTe) ^ 2 / e ^ 2 := by
  have key : (-F * c ^ 2 * ((dTe - q * dr / (c * F)) / e) ^ 2 + dr ^ 2 / F) -
      (-c ^ 2 * dTe ^ 2 + (dr + c * q * dTe) ^ 2 / e ^ 2) =
      (e ^ 2 - F - q ^ 2) * (c ^ 2 * dTe ^ 2 / e ^ 2 + dr ^ 2 / (e ^ 2 * F)) := by
    field_simp; ring
  rw [hq2, sub_self, zero_mul] at key
  linarith

end GUT.Lemmas

/-! ### Axiom audit (generated by reports/scripts/add_print_axioms.py; do not edit) -/
#print axioms GUT.Lemmas.const_of_hasDerivAt_zero_Ioi
#print axioms GUT.Lemmas.abs_sqrt_sub_lt
#print axioms GUT.Lemmas.sqrt_bounds
#print axioms GUT.Lemmas.log_one_sub_bounds
#print axioms GUT.Lemmas.hasDerivAt_one_sub_div
#print axioms GUT.Lemmas.hasDerivAt_sqrt_one_sub_div
#print axioms GUT.Lemmas.one_sub_div_pos
#print axioms GUT.Lemmas.one_sub_div_lt_one
#print axioms GUT.Lemmas.log_bounds_mul
#print axioms GUT.Lemmas.log_bounds_div
#print axioms GUT.Lemmas.rpow_neg_three_halves
#print axioms GUT.Lemmas.pg_identity
#print axioms GUT.Lemmas.pg_identity_e
-- end of axiom audit
