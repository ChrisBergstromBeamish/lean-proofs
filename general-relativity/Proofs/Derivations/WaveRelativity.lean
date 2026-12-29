/-
Relativity from the 16D Schrödinger wave equation and the conservation laws.
The page "Deriving Relativity from the Schrödinger Wave Function" of the Relativity section.
-/
import Mathlib

open Filter Topology

namespace Proofs.Derivations.WaveRelativity

/-! ### The clock is the rate of the standing wave -/

/-- For a standing wave of a law `A`, the squared rate is the form over the action. -/
theorem rate_is_the_form {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →ₗ[ℝ] V) {q : V} (hq : q ≠ 0) {ω : ℝ} (h : A q = ω ^ 2 • q) :
    ω ^ 2 = inner ℝ q (A q) / inner ℝ q q := by
  have : inner ℝ q q ≠ 0 := inner_self_ne_zero.2 hq
  rw [h, inner_smul_right, mul_div_assoc, div_self this, mul_one]

/-- The rate of a moving wave is `f Ω γ`: the conserved energy of the conservation test. -/
theorem rate_is_clock_times_gamma {f Ω c k : ℝ} (hΩ : 0 < Ω) :
    f * √(Ω ^ 2 + c ^ 2 * k ^ 2) =
      f * Ω / √(1 - (c * k) ^ 2 / (Ω ^ 2 + c ^ 2 * k ^ 2)) := by
  have hD : 0 < Ω ^ 2 + c ^ 2 * k ^ 2 := by positivity
  have h1 : 1 - (c * k) ^ 2 / (Ω ^ 2 + c ^ 2 * k ^ 2) = Ω ^ 2 / (Ω ^ 2 + c ^ 2 * k ^ 2) := by
    field_simp; ring
  rw [h1, Real.sqrt_div (sq_nonneg Ω), Real.sqrt_sq hΩ.le]
  have hs : √(Ω ^ 2 + c ^ 2 * k ^ 2) ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  field_simp

/-- The phase along the path: `(ω - k v)` squared is `Ω²` times the squared clock of the path. -/
theorem phase_is_the_interval {f Ω c a k ω v : ℝ} (hω : ω ≠ 0) (ha : a ≠ 0)
    (hdisp : ω ^ 2 = f ^ 2 * (Ω ^ 2 + c ^ 2 * k ^ 2 / a ^ 2))
    (hv : v = f ^ 2 * c ^ 2 * k / (a ^ 2 * ω)) :
    c ^ 2 * (ω - k * v) ^ 2 = Ω ^ 2 * (c ^ 2 * f ^ 2 - a ^ 2 * v ^ 2) := by
  have h1 : ω * (ω - k * v) = f ^ 2 * Ω ^ 2 := by
    have : ω * (k * v) = f ^ 2 * (c ^ 2 * k ^ 2 / a ^ 2) := by rw [hv]; field_simp
    linear_combination hdisp - this
  have h2 : ω ^ 2 * (c ^ 2 * f ^ 2 - a ^ 2 * v ^ 2) = c ^ 2 * f ^ 4 * Ω ^ 2 := by
    have : ω ^ 2 * (a ^ 2 * v ^ 2) = f ^ 4 * c ^ 2 * (c ^ 2 * k ^ 2 / a ^ 2) := by
      rw [hv]; field_simp
    linear_combination c ^ 2 * f ^ 2 * hdisp - this
  have hw : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  apply mul_left_cancel₀ hw
  linear_combination c ^ 2 * (ω * (ω - k * v) + f ^ 2 * Ω ^ 2) * h1 - Ω ^ 2 * h2

/-! ### Rulers and the squared clock -/

/-- Rulers stretched by `1/f` along one direction `n`, unchanged across it: the volume is `1/f`. -/
theorem rulers_volume_is_inverse_clock {F : ℝ} (n : Fin 3 → ℝ)
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    (1 + (1 / F - 1) • Matrix.vecMulVec n n).det = 1 / F := by
  simp [Matrix.det_fin_three, Matrix.vecMulVec_apply]
  linear_combination (F⁻¹ - 1) * hn

/-- With `F = 1 - s/r` the flux `r² F'` is the same through every sphere. -/
theorem same_flux_through_every_sphere {s r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r => 1 - s / r) (s / r ^ 2) r ∧ r ^ 2 * (s / r ^ 2) = s := by
  refine ⟨?_, by field_simp⟩
  have := ((hasDerivAt_inv hr).const_mul s).const_sub 1
  simpa [div_eq_mul_inv, neg_mul, mul_neg] using this

/-- The strength: an overlap `π³A²/R` with `A = 1/(4πΛ)` gives the observed `2G/(c⁴R)`
exactly for this one number. -/
theorem strength_of_the_overlap {G c Λ R κ : ℝ} (hΛ : Λ ≠ 0) (hR : R ≠ 0) (hc : c ≠ 0) :
    κ * (Real.pi ^ 3 * (1 / (4 * Real.pi * Λ)) ^ 2 / R) = 2 * G / (c ^ 4 * R) ↔
      κ = 32 * G * Λ ^ 2 / (Real.pi * c ^ 4) := by
  have hp := Real.pi_ne_zero
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · rintro rfl
    field_simp
    ring

/-! ### The Collapse and the motion -/

/-- Two outcomes at `±d` with equal shares and volumes `w₊`, `w₋`: the mean offset. -/
theorem two_outcome_offset {d wp wm : ℝ} (h : wp + wm ≠ 0) :
    (wp / (wp + wm)) * d + (wm / (wp + wm)) * (-d) = d * (wp - wm) / (wp + wm) := by
  field_simp
  ring

/-- The offset over the squared spread tends to the slope of `ln w`. With `w = 1/f` it is
`-(ln f)'`. -/
theorem offset_is_clock_step {w : ℝ → ℝ} {w' x : ℝ} (h : HasDerivAt w w' x) (hw : w x ≠ 0) :
    Tendsto (fun d => d * (w (x + d) - w (x - d)) / (w (x + d) + w (x - d)) / d ^ 2)
      (𝓝[≠] 0) (𝓝 (w' / w x)) := by
  have h1 : HasDerivAt (fun d => w (x + d)) w' 0 := by
    have := HasDerivAt.comp_const_add x 0 (by simpa using h); simpa using this
  have h2 : HasDerivAt (fun d => w (x - d)) (-w') 0 := by
    have := HasDerivAt.comp_const_sub x 0 (by simpa using h); simpa using this
  have hn := (h1.sub h2).tendsto_slope_zero
  have hs : Tendsto (fun d => w (x + d) + w (x - d)) (𝓝[≠] 0) (𝓝 (w x + w x)) := by
    have h3 : ContinuousAt (fun d => w (x + d) + w (x - d)) 0 := h1.continuousAt.add h2.continuousAt
    simpa using h3.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : w x + w x ≠ 0 := by simpa [← two_mul] using hw
  have := hn.div hs h0
  have e : (w' - -w') / (w x + w x) = w' / w x := by field_simp; ring
  rw [e] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd : d ≠ 0 := hd
  simp only [Pi.div_apply, Pi.sub_apply, zero_add, sub_zero, add_zero, sub_self, smul_eq_mul]
  rw [div_div, div_eq_div_iff_comm] <;> field_simp

/-- The spread in one tick `ħ/E`, with the wave law's `D = c²ħ/(2E)`, is `c` times the tick. -/
theorem spread_per_tick {ħ c E : ℝ} (hE : E ≠ 0) :
    2 * (c ^ 2 * ħ / (2 * E)) * (ħ / E) = (c * (ħ / E)) ^ 2 := by
  field_simp

/-! ### What conservation fixes -/

/-- The conservation test fixes the rate of a moving wave. If the rate times `√(1 - ω'²/c²)` is
the rest rate `Ω` (energy `ħω`, speed of the packet `ω'`), and the rate goes up from `Ω`, then
`ω² = Ω² + c² k²`. -/
theorem conservation_fixes_the_rate {ω ω' : ℝ → ℝ} {Ω c : ℝ} (hc : 0 < c) (hΩ : 0 < Ω)
    (hd : ∀ k, 0 < k → HasDerivAt ω (ω' k) k) (hup : ∀ k, 0 < k → Ω < ω k)
    (hpos : ∀ k, 0 < k → 0 < ω' k)
    (htest : ∀ k, 0 < k → ω k ^ 2 * (1 - ω' k ^ 2 / c ^ 2) = Ω ^ 2)
    (h0 : Tendsto ω (𝓝[>] 0) (𝓝 Ω)) : ∀ k, 0 < k → ω k ^ 2 = Ω ^ 2 + c ^ 2 * k ^ 2 := by
  set y : ℝ → ℝ := fun k => √(ω k ^ 2 - Ω ^ 2) - c * k with hy
  have hin : ∀ k, 0 < k → 0 < ω k ^ 2 - Ω ^ 2 := fun k hk => by nlinarith [hup k hk]
  have hder : ∀ k, 0 < k → HasDerivAt y 0 k := by
    intro k hk
    have h1 := (((hd k hk).pow 2).sub_const (Ω ^ 2)).sqrt (hin k hk).ne'
    have h2 := h1.sub ((hasDerivAt_id k).const_mul c)
    refine h2.congr_deriv ?_
    have hs := Real.sqrt_pos.2 (hin k hk)
    have hw : 0 < ω k := hΩ.trans (hup k hk)
    have e : √(ω k ^ 2 - Ω ^ 2) = ω k * ω' k / c := by
      rw [show ω k ^ 2 - Ω ^ 2 = (ω k * ω' k / c) ^ 2 by
        have := htest k hk; field_simp at this ⊢; linarith]
      exact Real.sqrt_sq (by have := hpos k hk; positivity)
    have hω' := (hpos k hk).ne'
    simp only [Pi.pow_apply]
    rw [e]; field_simp; simp
  have hconst : ∀ a, 0 < a → ∀ b, 0 < b → y a = y b := fun a ha b hb =>
    (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun x hx => (hder x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [fderivWithin_of_isOpen isOpen_Ioi hx]
        ext; simpa using (hder x hx).deriv) ha hb
  have hlim : Tendsto y (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun k => √(ω k ^ 2 - Ω ^ 2)) (𝓝[>] 0) (𝓝 (√(Ω ^ 2 - Ω ^ 2))) :=
      ((h0.pow 2).sub_const _).sqrt
    have h2 : Tendsto (fun k : ℝ => c * k) (𝓝[>] 0) (𝓝 (c * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using h1.sub h2
  intro k hk
  have hz : y k = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [self_mem_nhdsWithin] with a ha using hconst k hk a ha
  have : √(ω k ^ 2 - Ω ^ 2) = c * k := by simpa [hy, sub_eq_zero] using hz
  have h2 := Real.sq_sqrt (hin k hk).le
  rw [this] at h2
  linarith

/-- If the offset of the Collapse gives the wave's acceleration at every place, the volume factor
times the clock is the same everywhere. With both `1` far away, `w = 1/f`. -/
theorem volume_factor_is_inverse_clock {w f w' f' : ℝ → ℝ} (hw : ∀ x, HasDerivAt w (w' x) x)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hw0 : ∀ x, w x ≠ 0) (hf0 : ∀ x, f x ≠ 0)
    (h : ∀ x, w' x / w x = -(f' x / f x)) (a b : ℝ) : w a * f a = w b * f b := by
  refine is_const_of_deriv_eq_zero (f := fun x => w x * f x)
    (fun x => ((hw x).mul (hf x)).differentiableAt) (fun x => ?_) a b
  have e := ((hw x).mul (hf x)).deriv
  have := h x
  have h1 := hw0 x
  have h2 := hf0 x
  field_simp at this
  calc deriv (fun x => w x * f x) x = w' x * f x + w x * f' x := e
    _ = 0 := by linarith

/-- Bodies held still in any arrangement. The forces between them are `m a b (x b - x a)` with
`m` symmetric. The sum of `x · F` is minus the sum over pairs of `m a b |x a - x b|²`. For
`m = G E E / (c⁴ d³)` that is the pair energy, and it is what the pushes add. -/
theorem pushes_add_the_pair_energy {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x : ι → V) (m : ι → ι → ℝ) (hm : ∀ a b, m a b = m b a) :
    -∑ a, inner ℝ (x a) (∑ b, m a b • (x b - x a)) =
      (∑ a, ∑ b, m a b * ‖x a - x b‖ ^ 2) / 2 := by
  have h1 : ∑ a, inner ℝ (x a) (∑ b, m a b • (x b - x a)) =
      ∑ a, ∑ b, m a b * inner ℝ (x a) (x b - x a) := by
    simp only [inner_sum, inner_smul_right]
  have h2 : ∑ a, ∑ b, m a b * inner ℝ (x a) (x b - x a) =
      ∑ a, ∑ b, m a b * inner ℝ (x b) (x a - x b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hm]
  have h3 : ∑ a, ∑ b, m a b * ‖x a - x b‖ ^ 2 =
      -(∑ a, ∑ b, m a b * inner ℝ (x a) (x b - x a) +
        ∑ a, ∑ b, m a b * inner ℝ (x b) (x a - x b)) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [h3, ← h2, h1]
  ring

/-! ### The internal directions and the textbook's equations -/

/-- Einstein's equations for empty space with any constant `Λ` need one number for every
direction. Flat outside directions and a curved internal one cannot share it. -/
theorem no_constant_for_all_directions {R Λ : ℝ} (hR : R ≠ 0) :
    ¬ ((0 : ℝ) = Λ ∧ 1 / (2 * R ^ 2) = Λ) := by
  rintro ⟨rfl, h⟩
  have : 1 / (2 * R ^ 2) ≠ 0 := by positivity
  exact this h

end Proofs.Derivations.WaveRelativity
