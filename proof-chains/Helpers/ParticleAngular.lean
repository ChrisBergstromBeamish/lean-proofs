import Claims.ParticleRequest

/-!
Requires: the admitted law on the bounded K slice, regular offset kernel
and nonnegative trial density in Probe.angularRequest.
Already proved: Mathlib dominated convergence and interval integration.
Proves here: unit angular mass, continuity through coincidence and reduction
to a first moment. No identification of the trial with physical propagation.
Exports: Probe.angular.
-/
noncomputable section
open MeasureTheory FrameDomain Set
namespace Probe
variable {τ : ℝ} {D : Region} {S : Set (Joint (Fin 2) τ D)}
variable [MeasurableSpace (Allowed S)]

theorem signalContinuous (μ : Measure (Allowed S))
    (hm : Measurable (sep (S := S))) (hp : ∀ᵐ a ∂μ, 0 < sep a)
    (hi : Integrable (fun a => (sep a)⁻¹) μ) : Continuous (signal μ) := by
  unfold signal
  apply continuous_of_dominated (bound := fun a => (sep a)⁻¹)
  · intro t
    exact (measurable_const.max hm).inv.aestronglyMeasurable
  · intro t
    filter_upwards [hp] with a ha
    have ht : 0 < max t (sep a) := ha.trans_le (le_max_right _ _)
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    exact inv_anti₀ ha (le_max_right _ _)
  · exact hi
  · filter_upwards [hp] with a ha
    exact (continuous_id.max continuous_const).inv₀
      (fun t => ne_of_gt (ha.trans_le (le_max_right t _)))

theorem meanId : avg (fun q => q) = 0 := by
  unfold avg
  rw [integral_id]
  norm_num

theorem meanOne : avg (fun _ => 1) = 1 := by
  unfold avg
  rw [intervalIntegral.integral_const]
  norm_num

theorem meanLinear (g f : ℝ → ℝ) (hg : Continuous g) (hf : Continuous f) (ℓ c : ℝ) :
    avg (fun q => g q * (1 + ℓ * (f q - c))) =
      (1 - ℓ*c) * avg g + ℓ * avg (fun q => g q * f q) := by
  have e : (fun q => g q * (1 + ℓ * (f q - c))) =
      (fun q => (1 - ℓ*c)*g q + ℓ*(g q*f q)) := by funext q; ring
  rw [e]
  unfold avg
  have h₁ : Continuous (fun q => (1 - ℓ*c)*g q) := continuous_const.mul hg
  have h₂ : Continuous (fun q => ℓ*(g q*f q)) := continuous_const.mul (hg.mul hf)
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable ..) (h₂.intervalIntegrable ..),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

theorem angular : delta% angularRequest := by
  intro τ D S _ μ d ℓ L hd hm hp hi hn
  have hv := signalContinuous μ hm hp hi
  have hc (r : ℝ) : Continuous (fun q => signal μ (chord d r q)) :=
    hv.comp (show Continuous (fun q : ℝ => chord d r q) by unfold chord; fun_prop)
  have red (r : ℝ) : shift (signal μ) d ℓ r =
      d * (ℓ * avg (fun q => q * signal μ (chord d r q))) := by
    unfold shift odds
    rw [meanLinear (fun q => q) _ continuous_id (hc r) ℓ, meanId]
    ring
  refine ⟨hv, by rw [meanId, mul_zero], ?_, ?_, ?_⟩
  · rw [red]
    simp only [chord, zero_pow (by decide : 2 ≠ 0), zero_add, mul_zero, zero_mul, sub_zero]
    unfold avg
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  · have hj : Continuous (Function.uncurry
        (fun (r q : ℝ) => q * signal μ (chord d r q))) := by
      change Continuous (fun x : ℝ × ℝ => x.2 * signal μ (chord d x.1 x.2))
      exact continuous_snd.mul (hv.comp
        (show Continuous (fun x : ℝ × ℝ => chord d x.1 x.2) by unfold chord; fun_prop))
    have hcint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hj (-1) 1
    rw [funext red]
    exact (continuous_const.mul (continuous_const.mul (hcint.div_const 2))).continuousOn
  · intro r hr
    have mass : avg (odds (signal μ) d ℓ r) = 1 := by
      have h := meanLinear (fun _ => 1) _ continuous_const (hc r) ℓ
        (avg (fun q => signal μ (chord d r q)))
      simp only [one_mul, meanOne] at h
      unfold odds
      rw [h]
      ring
    refine ⟨mass, red r, ?_⟩
    have hw : Continuous (odds (signal μ) d ℓ r) :=
      continuous_const.add (continuous_const.mul ((hc r).sub continuous_const))
    have le : avg (fun q => q * odds (signal μ) d ℓ r q) ≤ avg (odds (signal μ) d ℓ r) := by
      unfold avg
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_id.mul hw).intervalIntegrable ..) (hw.intervalIntegrable ..)
      intro q hq
      exact mul_le_of_le_one_left (hn r hr q hq) hq.2
    rw [mass] at le
    exact mul_le_of_le_one_right hd.le le

end Probe
