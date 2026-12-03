import Mathlib
import Proofs.HiddenStaticConstant.Basic
import Proofs.HiddenStaticConstant.CountFromConservation

/-!
# PROOF-3 · CountPower: what fixes the power `n` in `g_hold = G M/(fⁿ r²)`

Module `Proofs.HiddenStaticConstant.CountPower`. Imports Mathlib, `Basic`, and
`CountFromConservation` (for the update premise `UpdatedEveryStep`).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The count `M` is the complete count throughout. The routes the sources offer, without a flux:
* CS-A21's own reading, "with `M/fⁿ` in it, the same steps give `f^{n+1} = 1 − (n+1)L/2r`":
  `power_law_clock`, `powClock_admissible`. For every `n`, the clock step with the ruler, the law
  with the count `M/fⁿ`, the far normalization and Newton's law far away are all satisfied. These
  premises leave `n` free.
* The paper's statement 2 (weighing) and statement 6 (the force counted in A's units), through D8:
  `countCloses_power_iff`. Each is the statement `n = 1`.
* The file's CS-A14 (c), from premise 7, a law written with the frame's own readings alone:
  `own_readings_iff`. It holds exactly when `n = 1`.
* The update at every step (the file's section 11; statement 1): `update_power_forces_one`. It
  forces `n = 1` wherever a frame needs a force.
* The clocks that different `n` give differ: `surfaceClock_strictAnti`, strictly decreasing in
  `n`, and at the paper's neutron star, `L/R = 0.3445`: `neutron_star_surface`.
-/

open Real Filter Topology

namespace Proofs.KnownFalse.HiddenStaticConstant

/-- The clock that the law holding the count `M/fⁿ` gives at the surface value `x = L/R`:
`(1 − (n+1) x/2)^{1/(n+1)}`. -/
noncomputable def surfaceClock (n : ℕ) (x : ℝ) : ℝ :=
  (1 - ((n : ℝ) + 1) * x / 2) ^ ((1 : ℝ) / ((n : ℝ) + 1))

/-- The same clock at the distance `r`: `surfaceClock n (L/r)`. -/
noncomputable def powClock (S : Setting) (n : ℕ) (r : ℝ) : ℝ := surfaceClock n (S.L / r)

/-! ## 1. CS-A21's reading: every power satisfies the premises -/

theorem powClock_hasDerivAt (S : Setting) (n : ℕ) (r : ℝ) (hr : ((n : ℝ) + 1) * S.L / 2 < r) :
    HasDerivAt (powClock S n) (S.G * (S.M / powClock S n r ^ n) / r ^ 2 / S.c ^ 2) r := by
  have hL := L_pos S
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hr
  set b : ℝ → ℝ := fun y => 1 - ((n : ℝ) + 1) * (S.L / y) / 2 with hbdef
  have hb : 0 < b r := by
    simp only [hbdef]
    have : ((n : ℝ) + 1) * (S.L / r) / 2 < 1 := by
      rw [show ((n : ℝ) + 1) * (S.L / r) / 2 = ((n : ℝ) + 1) * S.L / 2 / r by ring,
        div_lt_one hr0]
      exact hr
    linarith
  have hbd : HasDerivAt b (((n : ℝ) + 1) * S.L / 2 / r ^ 2) r := by
    have := hasDerivAt_one_sub_div (((n : ℝ) + 1) * S.L / 2) r hr0.ne'
    convert this using 1
    funext y; simp only [hbdef]; ring
  set p : ℝ := (1 : ℝ) / ((n : ℝ) + 1) with hpdef
  have h := hbd.rpow_const (p := p) (Or.inl hb.ne')
  have hfun : powClock S n = fun y => b y ^ p := by
    funext y; simp only [powClock, surfaceClock, hbdef, hpdef]
  rw [hfun]
  convert h using 1
  have hpn : (b r ^ p) ^ n = b r ^ (p * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
  have hp1 : b r ^ (p - 1) = (b r ^ (p * n))⁻¹ := by
    rw [← Real.rpow_neg hb.le]
    congr 1
    simp only [hpdef]
    field_simp
    ring
  have hbp : 0 < b r ^ (p * n) := Real.rpow_pos_of_pos hb _
  rw [hpn, hp1]
  simp only [Setting.L, hpdef]
  have hc := S.hc.ne'
  field_simp

/-- For every power `n`, the clock `(1 − (n+1)L/2r)^{1/(n+1)}` with the law holding `M/fⁿ`
satisfies the clock step with the ruler, a law of gravity, the far normalization and Newton's law
far away, outside `(n+1)L/2`. -/
theorem powClock_admissible (S : Setting) (n : ℕ) :
    (∀ r, ((n : ℝ) + 1) * S.L / 2 < r → 0 < powClock S n r) ∧
    ClockStep S (powClock S n) (fun r => S.G * (S.M / powClock S n r ^ n) / r ^ 2)
      (((n : ℝ) + 1) * S.L / 2) ∧
    LawOfGravity S (fun r => S.M / powClock S n r ^ n)
      (fun r => S.G * (S.M / powClock S n r ^ n) / r ^ 2) (((n : ℝ) + 1) * S.L / 2) ∧
    FarNormalized (powClock S n) ∧
    NewtonFarAway S (fun r => S.G * (S.M / powClock S n r ^ n) / r ^ 2) := by
  have hL := L_pos S
  have hb : Tendsto (fun r : ℝ => 1 - ((n : ℝ) + 1) * (S.L / r) / 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ => S.L / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 := (h1.const_mul ((n : ℝ) + 1)).div_const 2
    simp only [mul_zero, zero_div] at h2
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  have hfar : FarNormalized (powClock S n) := by
    unfold FarNormalized
    have := hb.rpow_const (p := (1 : ℝ) / ((n : ℝ) + 1)) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at this
    refine (tendsto_congr' ?_).mp this
    filter_upwards with r
    simp only [powClock, surfaceClock]
  refine ⟨?_, fun r hr => powClock_hasDerivAt S n r hr, fun r _ => rfl, hfar, ?_⟩
  · intro r hr
    have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hr
    apply Real.rpow_pos_of_pos
    have : ((n : ℝ) + 1) * (S.L / r) / 2 < 1 := by
      rw [show ((n : ℝ) + 1) * (S.L / r) / 2 = ((n : ℝ) + 1) * S.L / 2 / r by ring,
        div_lt_one hr0]
      exact hr
    linarith
  · unfold NewtonFarAway
    have h1 : Tendsto (fun r => S.G * (S.M / powClock S n r ^ n)) atTop
        (𝓝 (S.G * (S.M / 1 ^ n))) :=
      ((tendsto_const_nhds (x := S.M)).div (hfar.pow n) (by simp)).const_mul S.G
    rw [one_pow, div_one] at h1
    refine (tendsto_congr' ?_).mp h1
    filter_upwards [eventually_gt_atTop 0] with r hr
    field_simp

/-- CS-A21's reading, every power: a positive clock satisfying the clock step with the law
holding `M/fⁿ` and the far normalization has `f^{n+1} = 1 − (n+1)L/(2r)`. -/
theorem power_law_clock (S : Setting) (n : ℕ) (r₀ : ℝ) (hr₀ : 0 ≤ r₀) (f g : ℝ → ℝ)
    (hpos : ∀ r, r₀ < r → 0 < f r) (hstep : ClockStep S f g r₀)
    (hlaw : LawOfGravity S (fun r => S.M / f r ^ n) g r₀) (hfar : FarNormalized f) :
    ∀ r, r₀ < r → f r ^ (n + 1) = 1 - ((n : ℝ) + 1) * S.L / (2 * r) := by
  apply eqOn_of_hasDerivAt_of_tendsto r₀ 1 (fun r => f r ^ (n + 1))
    (fun r => 1 - ((n : ℝ) + 1) * S.L / (2 * r)) (fun r => ((n : ℝ) + 1) * S.L / 2 / r ^ 2)
  · intro r hr
    have hfr := (hpos r hr).ne'
    have hr0 : r ≠ 0 := (lt_of_le_of_lt hr₀ hr).ne'
    have h := (hstep r hr).pow (n + 1)
    convert h using 1
    rw [hlaw r hr]
    simp only [Nat.add_sub_cancel, Setting.L]
    push_cast
    have hc := S.hc.ne'
    field_simp
  · intro r hr
    have hr0 : r ≠ 0 := (lt_of_le_of_lt hr₀ hr).ne'
    have := hasDerivAt_one_sub_div (((n : ℝ) + 1) * S.L / 2) r hr0
    convert this using 1
    funext y; ring
  · simpa using hfar.pow (n + 1)
  · have h1 : Tendsto (fun r : ℝ => ((n : ℝ) + 1) * S.L / (2 * r)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

/-! ## 2. The routes that fix `n` -/

/-- Statements 2 (weighing) and 6, through D8: for the law holding `M/fⁿ`, the count closes
exactly when `n = 1`, wherever some frame's clock differs from A's. -/
theorem countCloses_power_iff (S : Setting) (n : ℕ) (f : ℝ → ℝ) (r₀ : ℝ)
    (hpos : ∀ r, r₀ < r → 0 < f r) (hne : ∃ r, r₀ < r ∧ f r ≠ 1) :
    CountCloses S f (fun r => S.M / f r ^ n) r₀ ↔ n = 1 := by
  have hM := S.hM.ne'
  constructor
  · intro h
    obtain ⟨r, hr, hf1⟩ := hne
    have hfr := hpos r hr
    have h1 := h r hr
    simp only [toA] at h1
    have h2 : f r ^ n = f r ^ 1 := by
      field_simp at h1
      rw [pow_one]; linarith
    exact pow_right_injective₀ hfr hf1 h2
  · rintro rfl r hr
    have hfr := (hpos r hr).ne'
    simp only [toA, pow_one]
    field_simp

/-- The file's CS-A14 (c), from premise 7: a law that a frame can write with its own readings
alone — one function `Φ` of the count as the frame reads it, the same for every count and every
frame — is the law holding `M/fⁿ` exactly when `n = 1`. -/
theorem own_readings_iff (G : ℝ) (hG : 0 < G) (n : ℕ) :
    (∃ Φ : ℝ → ℝ → ℝ, ∀ M f r : ℝ, 0 < M → 0 < f → f ≤ 1 → 0 < r →
      G * M / (f ^ n * r ^ 2) = Φ (M / f) r) ↔ n = 1 := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    have h1 := hΦ 2 1 1 (by norm_num) one_pos le_rfl one_pos
    have h2 := hΦ 1 (1 / 2) 1 one_pos (by norm_num) (by norm_num) one_pos
    rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num] at h2
    rw [show (2 : ℝ) / 1 = 2 by norm_num] at h1
    rw [← h1] at h2
    simp only [one_pow, mul_one] at h2
    have h3 : (1 / 2 : ℝ) ^ n = (1 / 2) ^ 1 := by
      have hpos : 0 < (1 / 2 : ℝ) ^ n := by positivity
      field_simp at h2
      have : G * ((1 / 2) ^ n * 2 - 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h4 | h4
      · linarith
      · rw [pow_one]; linarith
    exact pow_right_injective₀ (by norm_num) (by norm_num) h3
  · rintro rfl
    refine ⟨fun x r => G * x / r ^ 2, ?_⟩
    intro M f r _ hf _ hr
    field_simp

/-- The update at every step, for the law holding `M/fⁿ`: wherever a frame needs a force it
forces `n = 1`. -/
theorem update_power_forces_one (S : Setting) (n : ℕ) (f g : ℝ → ℝ) (r₀ : ℝ)
    (hpos : ∀ r, r₀ < r → 0 < f r) (hstep : ClockStep S f g r₀)
    (hupd : UpdatedEveryStep S f g (fun r => S.M / f r ^ n) r₀)
    (hg : ∃ r, r₀ < r ∧ g r ≠ 0) : n = 1 := by
  obtain ⟨r, hr, hgr⟩ := hg
  have hF := hpos r hr
  have hFne := hF.ne'
  have hM := S.hM.ne'
  have hc := S.hc.ne'
  have hd : HasDerivAt (fun x => S.M / f x ^ n)
      (S.M * (-((n : ℝ) * f r ^ (n - 1) * (g r / S.c ^ 2)) / (f r ^ n) ^ 2)) r := by
    have h1 := ((hstep r hr).pow n).inv (pow_ne_zero n hFne)
    have h2 := h1.const_mul S.M
    convert h2 using 1
    funext x; simp [div_eq_mul_inv]
  have heq := (hupd r hr).unique hd
  rcases n with _ | k
  · simp at heq
    rcases heq with ((h | h | h) | h)
    · exact absurd h hM
    · exact absurd h hgr
    · exact absurd h hc
    · exact absurd h hFne
  · simp only [Nat.add_sub_cancel] at heq
    push_cast at heq
    have hFk : f r ^ (k + 1) = f r ^ k * f r := pow_succ _ _
    rw [hFk] at heq
    have hFkpos : 0 < f r ^ k := pow_pos hF k
    field_simp at heq
    have : (k : ℝ) = 0 := by linarith
    have hk : k = 0 := by exact_mod_cast this
    rw [hk]

/-! ## 3. The clocks the powers give differ -/

theorem surface_clock_zero (x : ℝ) : surfaceClock 0 x = 1 - x / 2 := by
  simp [surfaceClock]

theorem surface_clock_one (x : ℝ) : surfaceClock 1 x = Real.sqrt (1 - x) := by
  rw [Real.sqrt_eq_rpow, surfaceClock]
  norm_num

theorem surface_clock_two (x : ℝ) : surfaceClock 2 x = (1 - 3 * x / 2) ^ ((1 : ℝ) / 3) := by
  rw [surfaceClock]
  norm_num

/-- The exact difference of the clocks of `n = 0` and `n = 1` at the surface value `x`:
`(1 − x/2) − √(1 − x) = (x²/4)/((1 − x/2) + √(1 − x)) > 0`. -/
theorem surface_clock_difference (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    surfaceClock 0 x - surfaceClock 1 x =
      (x ^ 2 / 4) / (surfaceClock 0 x + surfaceClock 1 x) ∧
    0 < surfaceClock 0 x - surfaceClock 1 x := by
  rw [surface_clock_zero, surface_clock_one]
  have hs : 0 ≤ Real.sqrt (1 - x) := Real.sqrt_nonneg _
  have hss : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have hden : 0 < 1 - x / 2 + Real.sqrt (1 - x) := by linarith
  constructor
  · rw [eq_div_iff hden.ne']
    nlinarith [hss]
  · have : Real.sqrt (1 - x) < 1 - x / 2 := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    linarith

/-- The paper's neutron star, 1.4 suns and 12 km, `L/R = 0.3445`: the surface clock rates of
`n = 0, 1, 2` and their redshifts, 20.8, 23.5 and 27.4 percent; the clocks of `n = 0` and `n = 1`
differ by 0.0181 to 0.0182. -/
theorem neutron_star_surface :
    (surfaceClock 0 0.3445 = 0.82775) ∧
    (0.80962 < surfaceClock 1 0.3445 ∧ surfaceClock 1 0.3445 < 0.80964) ∧
    (0.7847 < surfaceClock 2 0.3445 ∧ surfaceClock 2 0.3445 < 0.7848) ∧
    (0.0181 < surfaceClock 0 0.3445 - surfaceClock 1 0.3445 ∧
      surfaceClock 0 0.3445 - surfaceClock 1 0.3445 < 0.0182) ∧
    (0.2080 < 1 / surfaceClock 0 0.3445 - 1 ∧ 1 / surfaceClock 0 0.3445 - 1 < 0.2081) ∧
    (0.2350 < 1 / surfaceClock 1 0.3445 - 1 ∧ 1 / surfaceClock 1 0.3445 - 1 < 0.2352) ∧
    (0.2742 < 1 / surfaceClock 2 0.3445 - 1 ∧ 1 / surfaceClock 2 0.3445 - 1 < 0.2744) := by
  have h0 : surfaceClock 0 0.3445 = 0.82775 := by rw [surface_clock_zero]; norm_num
  have h1a : (0.80962 : ℝ) < surfaceClock 1 0.3445 := by
    rw [surface_clock_one, Real.lt_sqrt (by norm_num)]; norm_num
  have h1b : surfaceClock 1 0.3445 < (0.80964 : ℝ) := by
    rw [surface_clock_one, Real.sqrt_lt' (by norm_num)]; norm_num
  have hy : (0 : ℝ) ≤ 1 - 3 * 0.3445 / 2 := by norm_num
  have hcube : (surfaceClock 2 0.3445) ^ 3 = 1 - 3 * 0.3445 / 2 := by
    rw [surface_clock_two, show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hy (by norm_num)
  have h2nn : 0 ≤ surfaceClock 2 0.3445 := by
    rw [surface_clock_two]; exact Real.rpow_nonneg hy _
  have h2a : (0.7847 : ℝ) < surfaceClock 2 0.3445 := by
    by_contra hcon
    have hcon := not_lt.mp hcon
    have := pow_le_pow_left₀ h2nn hcon 3
    rw [hcube] at this
    norm_num at this
  have h2b : surfaceClock 2 0.3445 < (0.7848 : ℝ) := by
    by_contra hcon
    have hcon := not_lt.mp hcon
    have := pow_le_pow_left₀ (by norm_num) hcon 3
    rw [hcube] at this
    norm_num at this
  have hp1 : 0 < surfaceClock 1 0.3445 := by linarith
  have hp2 : 0 < surfaceClock 2 0.3445 := by linarith
  refine ⟨h0, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨by rw [h0]; linarith, by rw [h0]; linarith⟩,
    ⟨by rw [h0]; norm_num, by rw [h0]; norm_num⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := one_div_lt_one_div_of_lt hp1 h1b
    have h' : (1.2350 : ℝ) < 1 / 0.80964 := by norm_num
    linarith
  · have := one_div_lt_one_div_of_lt (by norm_num) h1a
    have h' : (1 : ℝ) / 0.80962 < 1.2352 := by norm_num
    linarith
  · have := one_div_lt_one_div_of_lt hp2 h2b
    have h' : (1.2742 : ℝ) < 1 / 0.7848 := by norm_num
    linarith
  · have := one_div_lt_one_div_of_lt (by norm_num) h2a
    have h' : (1 : ℝ) / 0.7847 < 1.2744 := by norm_num
    linarith

/-- The power `t = n + 1` enters the surface clock as `exp(ln(1 − t y)/t)`, with `y = x/2`; that
exponent strictly decreases in `t` on `(0, 1/y)`. -/
theorem log_ratio_strictAnti (y : ℝ) (hy : 0 < y) :
    StrictAntiOn (fun t => Real.log (1 - t * y) / t) (Set.Ioo 0 (1 / y)) := by
  have hd : ∀ t ∈ Set.Ioo 0 (1 / y), HasDerivAt (fun t => Real.log (1 - t * y) / t)
      ((-y / (1 - t * y) * t - Real.log (1 - t * y)) / t ^ 2) t := by
    intro t ht
    have hty : t * y < 1 := by
      have := ht.2; rw [lt_div_iff₀ hy] at this; linarith
    have hb : 0 < 1 - t * y := by linarith
    have h1 : HasDerivAt (fun t => 1 - t * y) (-y) t := by
      have := ((hasDerivAt_id' t).mul_const y).const_sub 1
      convert this using 1; ring
    have h2 := h1.log hb.ne'
    have h3 := h2.div (hasDerivAt_id' t) ht.1.ne'
    convert h3 using 1
    ring
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 (1 / y))
  · intro t ht
    exact (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioo] at ht
    rw [(hd t ht).deriv]
    have hty : t * y < 1 := by
      have := ht.2; rw [lt_div_iff₀ hy] at this; linarith
    have hb : 0 < 1 - t * y := by linarith
    have hpos : 0 < t * y := mul_pos ht.1 hy
    have hw : Real.log (1 / (1 - t * y)) < 1 / (1 - t * y) - 1 :=
      Real.log_lt_sub_one_of_pos (by positivity) (by
        intro h; rw [div_eq_one_iff_eq hb.ne'] at h; linarith)
    rw [Real.log_div one_ne_zero hb.ne', Real.log_one] at hw
    have hfrac : 1 / (1 - t * y) - 1 = t * y / (1 - t * y) := by field_simp; ring
    rw [hfrac] at hw
    have hnum : -y / (1 - t * y) * t - Real.log (1 - t * y) < 0 := by
      have : -y / (1 - t * y) * t = -(t * y / (1 - t * y)) := by ring
      rw [this]; linarith
    exact div_neg_of_neg_of_pos hnum (pow_pos ht.1 2)

/-- The clocks that different powers give differ: for `n < m`, with `(m+1) x/2 < 1`, the surface
clock of `m` is strictly slower than that of `n`. So the redshift `1/f − 1` strictly increases with
`n`, and one measured surface line, with `x = L/R` known, fixes `n`. -/
theorem surfaceClock_strictAnti (x : ℝ) (hx : 0 < x) (n m : ℕ) (hnm : n < m)
    (hm : ((m : ℝ) + 1) * x / 2 < 1) : surfaceClock m x < surfaceClock n x := by
  have hy : 0 < x / 2 := by positivity
  have hmem : ∀ k : ℕ, k ≤ m → ((k : ℝ) + 1) ∈ Set.Ioo 0 (1 / (x / 2)) := by
    intro k hk
    have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
    refine ⟨by positivity, ?_⟩
    rw [lt_div_iff₀ hy]
    nlinarith
  have hexp : ∀ k : ℕ, k ≤ m → surfaceClock k x =
      Real.exp (Real.log (1 - ((k : ℝ) + 1) * (x / 2)) / ((k : ℝ) + 1)) := by
    intro k hk
    have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
    have hb : 0 < 1 - ((k : ℝ) + 1) * x / 2 := by nlinarith
    rw [surfaceClock, Real.rpow_def_of_pos hb]
    congr 1
    rw [show ((k : ℝ) + 1) * x / 2 = ((k : ℝ) + 1) * (x / 2) by ring]
    field_simp
  rw [hexp m le_rfl, hexp n hnm.le, Real.exp_lt_exp]
  have hlt : ((n : ℝ) + 1) < (m : ℝ) + 1 := by
    have : (n : ℝ) < m := by exact_mod_cast hnm
    linarith
  exact log_ratio_strictAnti (x / 2) hy (hmem n hnm.le) (hmem m le_rfl) hlt

/-- One measured surface line fixes `n`: for a known `x = L/R`, two powers with the same surface
redshift are the same power. -/
theorem redshift_fixes_power (x : ℝ) (hx : 0 < x) (n m : ℕ)
    (hn : ((n : ℝ) + 1) * x / 2 < 1) (hm : ((m : ℝ) + 1) * x / 2 < 1)
    (h : 1 / surfaceClock n x - 1 = 1 / surfaceClock m x - 1) : n = m := by
  have hpos : ∀ k : ℕ, ((k : ℝ) + 1) * x / 2 < 1 → 0 < surfaceClock k x := by
    intro k hk
    exact Real.rpow_pos_of_pos (by linarith) _
  have heq : surfaceClock n x = surfaceClock m x := by
    have h1 : 1 / surfaceClock n x = 1 / surfaceClock m x := by linarith
    have hn' := (hpos n hn).ne'
    have hm' := (hpos m hm).ne'
    field_simp at h1
    linarith
  rcases lt_trichotomy n m with hlt | heq' | hgt
  · have := surfaceClock_strictAnti x hx n m hlt hm
    linarith
  · exact heq'
  · have := surfaceClock_strictAnti x hx m n hgt hn
    linarith

/-! ## Axioms -/

#print axioms powClock_hasDerivAt
#print axioms powClock_admissible
#print axioms power_law_clock
#print axioms countCloses_power_iff
#print axioms own_readings_iff
#print axioms update_power_forces_one
#print axioms surface_clock_zero
#print axioms surface_clock_one
#print axioms surface_clock_two
#print axioms surface_clock_difference
#print axioms neutron_star_surface
#print axioms log_ratio_strictAnti
#print axioms surfaceClock_strictAnti
#print axioms redshift_fixes_power

end Proofs.KnownFalse.HiddenStaticConstant
