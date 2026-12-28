import Proofs.General.Beyond

/-!
# Events outside the causal boundary (pages 10.3a and 10.3b)

`F(r) = 1 − L/r` is the square of the clock rate. `L` is the radius of the causal boundary.
`H(r) = r + L ln|r/L − 1|`, so light moving outward has `c dt = dr/F = dH`.
-/

namespace Proofs.Derivations.Crossing

open Filter Topology

/-- An intermediate frame cancels, whatever its clock rate, real or imaginary. -/
theorem intermediate_cancels (fA fB fD : ℂ) (hB : fB ≠ 0) : fA / fB * (fB / fD) = fA / fD := by
  field_simp

/-- A negative square has exactly two roots, `+i√(−x)` and `−i√(−x)`. -/
theorem two_solutions (x : ℝ) (hx : x < 0) (z : ℂ) :
    z ^ 2 = (x : ℂ) ↔ z = Complex.I * (Real.sqrt (-x) : ℂ) ∨ z = -(Complex.I * (Real.sqrt (-x) : ℂ))
    := by
  have e : (Complex.I * (Real.sqrt (-x) : ℂ)) ^ 2 = (x : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring
  rw [← e]
  exact sq_eq_sq_iff_eq_or_eq_neg

/-- The worked example: `F(200)/F(1100) = −44` for `L = 1000`. -/
theorem example_factor : (1 - (1000 : ℝ) / 200) / (1 - 1000 / 1100) = -44 := by norm_num

/-- The moving reader has unit length: `b/(e+w)² + 2w/(e+w) = 1` when `w² = e² − b`. -/
theorem moving_reader_unit (e w b : ℝ) (hw : w ^ 2 = e ^ 2 - b) (h : e + w ≠ 0) :
    b * (1 / (e + w)) ^ 2 + 2 * (1 / (e + w)) * w = 1 := by
  field_simp
  linear_combination hw

/-- `H` and its derivative `r/(r − L)`: negative inside, positive outside. -/
noncomputable def H (L r : ℝ) : ℝ := r + L * Real.log (r / L - 1)

theorem hasDerivAt_H (L r : ℝ) (hL : 0 < L) (hr : r ≠ L) :
    HasDerivAt (H L) (r / (r - L)) r := by
  have hL' : L ≠ 0 := hL.ne'
  have h0 : r - L ≠ 0 := sub_ne_zero.mpr hr
  have h1 : r / L - 1 ≠ 0 := by
    intro h
    apply hr
    field_simp at h
    linarith
  have h2 : HasDerivAt (fun s : ℝ => s / L - 1) (1 / L) r :=
    ((hasDerivAt_id r).div_const L).sub_const 1
  have h3 := (hasDerivAt_id r).add ((h2.log h1).const_mul L)
  refine h3.congr_deriv ?_
  have h4 : r / L - 1 = (r - L) / L := by field_simp
  rw [h4]
  field_simp
  ring

/-- A's time along the light, `k [H(a) − H(r)]`, with `k = |f_A| > 0`. -/
noncomputable def T (L k a r : ℝ) : ℝ := k * (H L a - H L r)

theorem hasDerivAt_T (L k a r : ℝ) (hL : 0 < L) (hr : r ≠ L) :
    HasDerivAt (T L k a) (-(k * (r / (r - L)))) r := by
  have h := ((hasDerivAt_H L r hL hr).const_sub (H L a)).const_mul k
  exact h.congr_deriv (by ring)

theorem T_strictMono (L k a : ℝ) (hL : 0 < L) (hk : 0 < k) (ha : 0 < a) :
    StrictMonoOn (T L k a) (Set.Ico a L) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico a L)
  · intro r hr
    exact (hasDerivAt_T L k a r hL hr.2.ne).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ico] at hr
    rw [(hasDerivAt_T L k a r hL hr.2.ne).deriv]
    have h1 : 0 < r := ha.trans hr.1
    have h2 : r - L < 0 := by linarith [hr.2]
    have h3 : r / (r - L) < 0 := div_neg_of_pos_of_neg h1 h2
    nlinarith

theorem T_strictAnti (L k a b : ℝ) (hL : 0 < L) (hk : 0 < k) :
    StrictAntiOn (T L k a) (Set.Ioc L b) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc L b)
  · intro r hr
    exact (hasDerivAt_T L k a r hL hr.1.ne').continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioc] at hr
    rw [(hasDerivAt_T L k a r hL hr.1.ne').deriv]
    have h1 : 0 < r := hL.trans hr.1
    have h3 : 0 < r / (r - L) := div_pos h1 (by linarith [hr.1])
    nlinarith [mul_pos hk h3]

/-- A's time has no upper bound at the boundary, from either side. -/
theorem T_unbounded (L k a : ℝ) (hL : 0 < L) (hk : 0 < k) :
    Tendsto (T L k a) (𝓝[≠] L) atTop := by
  have h1 : Tendsto (fun r : ℝ => r / L - 1) (𝓝[≠] L) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun r : ℝ => r / L - 1) (𝓝 L) (𝓝 (L / L - 1)) :=
        ((continuous_id.div_const L).sub continuous_const).tendsto L
      rw [div_self hL.ne', sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr h
      apply hr
      have h' : r / L - 1 = 0 := h
      field_simp at h'
      simp only [Set.mem_singleton_iff]
      linarith
  have h2 : Tendsto (fun r => L * Real.log (r / L - 1)) (𝓝[≠] L) atBot :=
    (Real.tendsto_log_nhdsNE_zero.comp h1).const_mul_atBot hL
  have h3 : Tendsto (fun r : ℝ => r) (𝓝[≠] L) (𝓝 L) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (H L) (𝓝[≠] L) atBot := h3.add_atBot h2
  have h5 : Tendsto (fun r => H L a - H L r) (𝓝[≠] L) atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp h4)
  exact h5.const_mul_atTop hk

/-- **Two places at one time.** For `0 < a < L < b`, every time `y` that is at least the times at `a`
and at `b` belongs to exactly one place inside, in `[a, L)`, and exactly one place outside, in
`(L, b]`. -/
theorem two_places (L k a b : ℝ) (ha : 0 < a) (haL : a < L) (hLb : L < b) (hk : 0 < k) (y : ℝ)
    (hy : max (T L k a a) (T L k a b) ≤ y) :
    (∃! r, r ∈ Set.Ico a L ∧ T L k a r = y) ∧ (∃! r, r ∈ Set.Ioc L b ∧ T L k a r = y) := by
  have hL : 0 < L := ha.trans haL
  have hu := T_unbounded L k a hL hk
  exact (Proofs.General.Beyond.two_places_one_value haL hLb
    (fun r hr => (hasDerivAt_T L k a r hL hr.2.ne).continuousAt.continuousWithinAt)
    (T_strictMono L k a hL hk ha)
    (hu.mono_left (nhdsWithin_mono _ (fun _ h => ne_of_lt h)))
    (fun r hr => (hasDerivAt_T L k a r hL hr.1.ne').continuousAt.continuousWithinAt)
    (T_strictAnti L k a b hL hk)
    (hu.mono_left (nhdsWithin_mono _ (fun _ h => ne_of_gt h)))).1 y hy

/-- The half-turn. Going round the boundary adds `∓iπL` to the far time and gives A's clock rate
`±ik`, with one sign for both. The product has the same real part, `kπL`, for both signs. -/
theorem half_turn (X L k σ : ℂ) (hσ : σ ^ 2 = 1) :
    (σ * Complex.I * k) * (X - σ * Complex.I * Real.pi * L)
      = k * Real.pi * L + σ * Complex.I * (k * X) := by
  linear_combination (k * Real.pi * L) * (-(Complex.I ^ 2) * hσ - Complex.I_sq)

/-- The line `Y² + 2raY/c² = 1` of the derivation is `F + r F′ = 1`. The signed `F = 1 − L/r` meets
it on both sides. Its size inside, `L/r − 1`, gives `−1`. -/
theorem ruler_line_across (L r : ℝ) (hr : r ≠ 0) :
    (1 - L / r) + r * (L / r ^ 2) = 1 ∧ (L / r - 1) + r * (-(L / r ^ 2)) = -1 := by
  constructor <;> (field_simp; ring)

end Proofs.Derivations.Crossing
