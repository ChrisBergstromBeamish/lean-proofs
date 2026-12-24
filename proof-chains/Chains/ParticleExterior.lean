import Helpers.ParticleAngular
import Claims.ExteriorRequest

/-!
Requires: the trial in Probe.exteriorRequest, with the offset separation
bounded by b and b + d inside the admitted range of centre separations.
Already proved: Probe.angular for the identical K slice and centred law.
Proves here: exact exterior moment and strict decrease in axial distance
for particle 1, together with normalization and continuity through zero.
Exports: Probe.exterior. The coefficient is a displacement per trial.
-/
noncomputable section
open MeasureTheory FrameDomain Set
namespace Probe
variable {τ : ℝ} {D : Region} {S : Set (Joint (Fin 2) τ D)}
variable [MeasurableSpace (Allowed S)]

theorem shellOutside (μ : Measure (Allowed S)) [IsProbabilityMeasure μ] {b t : ℝ}
    (hs : ∀ᵐ a ∂μ, sep a ≤ b) (ht : b ≤ t) : signal μ t = t⁻¹ := by
  unfold signal
  calc
    _ = ∫ _a, t⁻¹ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hs] with a ha
      exact congrArg Inv.inv (max_eq_left (ha.trans ht))
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

/-- On the exterior interval the change of variable straightens the chord.
The Jacobian cancels the reciprocal distance before integration. -/
theorem exteriorMoment (μ : Measure (Allowed S)) [IsProbabilityMeasure μ]
    {d b r : ℝ} (hd : 0 < d) (hb : 0 < b) (hr : b + d ≤ r)
    (hs : ∀ᵐ a ∂μ, sep a ≤ b) (hv : Continuous (signal μ)) :
    avg (fun q => q * signal μ (chord d r q)) = d / (3*r^2) := by
  have rp : 0 < r := (add_pos hb hd).trans_le hr
  let g (q : ℝ) := q * signal μ (chord d r q)
  let f (u : ℝ) := u + d/(2*r)*(1-u^2)
  let f' (u : ℝ) := 1 + d/(2*r)*(0-2*u)
  have dg : Continuous g := continuous_id.mul (hv.comp
    (show Continuous (fun q : ℝ => chord d r q) by unfold chord; fun_prop))
  have df (u : ℝ) (_hu : u ∈ uIcc (-1 : ℝ) 1) : HasDerivAt f (f' u) u := by
    convert (hasDerivAt_id' u).add (((hasDerivAt_const u (1 : ℝ)).sub
      ((hasDerivAt_id' u).pow 2)).const_mul (d/(2*r))) using 1
    norm_num [f, f']
  have cf : Continuous f' := by unfold f'; fun_prop
  have sub := intervalIntegral.integral_comp_mul_deriv df cf.continuousOn dg
  rw [show f (-1) = -1 by unfold f; ring, show f 1 = 1 by unfold f; ring] at sub
  change (∫ q in (-1 : ℝ)..1, g q) / 2 = _
  rw [← sub]
  have e : EqOn (fun u => (g ∘ f) u * f' u) (fun u => f u / r) (uIcc (-1 : ℝ) 1) := by
    intro u hu
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    have lower : b ≤ r - d*u := by nlinarith [hu.2]
    have pos := hb.trans_le lower
    have chord_eq : chord d r (f u) = r - d*u := by
      unfold chord
      rw [show r^2 + d^2 - 2*r*d*f u = (r - d*u)^2 by
            unfold f
            field_simp
            ring, Real.sqrt_sq pos.le]
    change f u * signal μ (chord d r (f u)) * f' u = f u / r
    rw [chord_eq, shellOutside μ hs lower]
    unfold f'
    field_simp
    ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_div]
  have c₀ : Continuous (fun u : ℝ => u) := continuous_id
  have c₁ : Continuous (fun u : ℝ => d/(2*r)*(1-u^2)) := by fun_prop
  have c₂ : Continuous (fun u : ℝ => u^2) := by fun_prop
  have c₃ : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
  unfold f
  rw [intervalIntegral.integral_add (c₀.intervalIntegrable ..) (c₁.intervalIntegrable ..),
      integral_id, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (c₃.intervalIntegrable ..) (c₂.intervalIntegrable ..),
      intervalIntegral.integral_const, integral_pow]
  norm_num
  ring

theorem exterior : delta% exteriorRequest := by
  intro τ D S _ μ _ d ℓ b L hd hl hb hL hm hp hi hs hn
  obtain ⟨hv, control, zero, cont, moments⟩ := angular τ D S μ d ℓ L hd hm hp hi hn
  refine ⟨control, fun r hr => (moments r hr).1, zero, cont, ?_⟩
  -- The first exterior separation itself lies in the admitted interval.
  have start : b+d ∈ Ioc 0 L := ⟨add_pos hb hd, hL⟩
  intro r hr
  have rp := start.1.trans_le hr.1
  have inside : r ∈ Icc 0 L := ⟨rp.le, hr.2⟩
  have form : shift (signal μ) d ℓ r = ℓ*d^2/(3*r^2) := by
    rw [(moments r inside).2.1, exteriorMoment μ hd hb hr.1 hs hv]
    ring
  have positive : 0 < shift (signal μ) d ℓ r := by rw [form]; positivity
  have upper := (moments r inside).2.2
  refine ⟨form, positive, upper, ?_⟩
  rw [abs_of_nonneg (by linarith [hr.1] : 0 ≤ r - shift (signal μ) d ℓ r)]
  linarith

end Probe
