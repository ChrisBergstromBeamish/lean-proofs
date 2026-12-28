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

/-! ### The internal directions and the textbook's equations -/

/-- Einstein's equations for empty space with any constant `Λ` need one number for every
direction. Flat outside directions and a curved internal one cannot share it. -/
theorem no_constant_for_all_directions {R Λ : ℝ} (hR : R ≠ 0) :
    ¬ ((0 : ℝ) = Λ ∧ 1 / (2 * R ^ 2) = Λ) := by
  rintro ⟨rfl, h⟩
  have : 1 / (2 * R ^ 2) ≠ 0 := by positivity
  exact this h

end Proofs.Derivations.WaveRelativity
