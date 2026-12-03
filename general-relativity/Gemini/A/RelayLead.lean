import Gemini.A.Relay

/-!
# Gemini · A · RelayLead (update U.10): W6-6-11, the photon's lead over its source

Certified module. Read through the gravity paper (Section 14) and the photon article (update
U.9, item 2; E-29 closed): the far times of a source of count e moving out from r_s and of the
photon it sends outward there, both to R, grow without bound as r_s → L⁺; their difference, the
photon's lead, tends to the finite (1/c)∫_L^R dr/(w(e + w)), w = √(e² − F), F = 1 − L/r.
Exterior laws only (CS-9.1-1, CS-6-5); no law at r = L is used, the limit is one-sided.
Rule 9, as update U.13 states: the far time from a sending point at L itself is finite on neither
the photon's nor the source's account, which is the paper's own premise 8 ("on that observer's
clock it has no finite time").
-/

open Real Filter Topology MeasureTheory Set

set_option linter.unusedVariables false

namespace GUT.Relay

theorem contAt_F {L r : ℝ} (hr : r ≠ 0) : ContinuousAt (fun s : ℝ => 1 - L / s) r :=
  continuousAt_const.sub (continuousAt_const.div continuousAt_id hr)

/-- W6-6-11 (W6 L237 → new L241; CS L980), class B after update 1 (U.3.2, U.10). -/
theorem W6_6_11 (L e c R : ℝ) (hL : 0 < L) (he : 0 < e) (hc : 0 < c) (hR : L < R)
    (hbound : 1 - L / R < e ^ 2) :
    Tendsto (fun rs : ℝ => ∫ r in rs..R, 1 / (c * (1 - L / r))) (𝓝[>] L) atTop ∧
    Tendsto (fun rs : ℝ => ∫ r in rs..R, e / (c * (1 - L / r) * Real.sqrt (e ^ 2 - (1 - L / r))))
      (𝓝[>] L) atTop ∧
    Tendsto (fun rs : ℝ => ∫ r in rs..R, (e / (c * (1 - L / r) * Real.sqrt (e ^ 2 - (1 - L / r)))
        - 1 / (c * (1 - L / r)))) (𝓝[>] L)
      (𝓝 (∫ r in L..R, 1 / (c * Real.sqrt (e ^ 2 - (1 - L / r)) *
        (e + Real.sqrt (e ^ 2 - (1 - L / r)))))) := by
  have hR0 : 0 < R := lt_trans hL hR
  -- F ≤ F(R) < e² on (0, R]
  have hFle : ∀ r, 0 < r → r ≤ R → 1 - L / r ≤ 1 - L / R := by
    intro r hr hrR
    have : L / R ≤ L / r := div_le_div_of_nonneg_left hL.le hr hrR
    linarith
  have hw : ∀ r, 0 < r → r ≤ R → 0 < e ^ 2 - (1 - L / r) := fun r hr hrR => by
    linarith [hFle r hr hrR]
  -- (i) the far time of the photon from rs to R: closed form
  have hK : ∀ rs, L < rs → rs ≤ R →
      ∫ r in rs..R, 1 / (c * (1 - L / r)) =
        ((R + L * Real.log (R - L)) - (rs + L * Real.log (rs - L))) / c := by
    intro rs hrs hrsR
    have hd : ∀ x ∈ uIcc rs R, HasDerivAt (fun r => (r + L * Real.log (r - L)) / c)
        (1 / (c * (1 - L / x))) x := by
      intro x hx
      rw [uIcc_of_le hrsR] at hx
      have hxL : L < x := lt_of_lt_of_le hrs hx.1
      have hne : x - L ≠ 0 := sub_ne_zero.2 hxL.ne'
      have h1 : HasDerivAt (fun r : ℝ => r - L) 1 x := (hasDerivAt_id' x).sub_const L
      have h := ((hasDerivAt_id' x).add ((h1.log hne).const_mul L)).div_const c
      convert h using 1
      have hx0 : x ≠ 0 := (lt_trans hL hxL).ne'
      have : 1 - L / x ≠ 0 := (Lemmas.one_sub_div_pos hL hxL).ne'
      field_simp
      ring
    have hcont : ContinuousOn (fun r => 1 / (c * (1 - L / r))) (uIcc rs R) := by
      intro x hx
      rw [uIcc_of_le hrsR] at hx
      have hxL : L < x := lt_of_lt_of_le hrs hx.1
      exact (continuousAt_const.div (continuousAt_const.mul (contAt_F (lt_trans hL hxL).ne'))
        (mul_ne_zero hc.ne' (Lemmas.one_sub_div_pos hL hxL).ne')).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    ring
  have hsub : Tendsto (fun rs : ℝ => rs - L) (𝓝[>] L) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have : Tendsto (fun rs : ℝ => rs - L) (𝓝 L) (𝓝 (L - L)) := tendsto_id.sub tendsto_const_nhds
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with rs hrs
      exact sub_pos.2 (show L < rs from hrs)
  have hlog : Tendsto (fun rs => -(L / c) * Real.log (rs - L)) (𝓝[>] L) atTop := by
    have h := (Real.tendsto_log_nhdsGT_zero.comp hsub).const_mul_atBot (div_pos hL hc)
    exact (tendsto_neg_atBot_atTop.comp h).congr (fun rs => by simp)
  have hevR : ∀ᶠ rs in 𝓝[>] L, L < rs ∧ rs ≤ R := by
    filter_upwards [Ioo_mem_nhdsGT hR] with rs hrs
    exact ⟨hrs.1, hrs.2.le⟩
  have h1 : Tendsto (fun rs : ℝ => ∫ r in rs..R, 1 / (c * (1 - L / r))) (𝓝[>] L) atTop := by
    have hconst : Tendsto (fun rs : ℝ => ((R + L * Real.log (R - L)) - rs) / c) (𝓝[>] L)
        (𝓝 (((R + L * Real.log (R - L)) - L) / c)) :=
      ((tendsto_const_nhds.sub tendsto_id).div_const c).mono_left nhdsWithin_le_nhds
    refine (hconst.add_atTop hlog).congr' ?_
    filter_upwards [hevR] with rs hrs
    rw [hK rs hrs.1 hrs.2]
    field_simp
    ring
  -- (ii) the source's far time dominates the photon's
  have hcontI2 : ∀ rs, L < rs → rs ≤ R → ContinuousOn
      (fun r => e / (c * (1 - L / r) * Real.sqrt (e ^ 2 - (1 - L / r)))) (uIcc rs R) := by
    intro rs hrs hrsR x hx
    rw [uIcc_of_le hrsR] at hx
    have hxL : L < x := lt_of_lt_of_le hrs hx.1
    have hx0 : 0 < x := lt_trans hL hxL
    refine (continuousAt_const.div ((continuousAt_const.mul (contAt_F hx0.ne')).mul
      (continuousAt_const.sub (contAt_F hx0.ne')).sqrt) ?_).continuousWithinAt
    exact mul_ne_zero (mul_ne_zero hc.ne' (Lemmas.one_sub_div_pos hL hxL).ne')
      (Real.sqrt_pos.2 (hw x hx0 hx.2)).ne'
  have hcontK : ∀ rs, L < rs → rs ≤ R → ContinuousOn (fun r => 1 / (c * (1 - L / r))) (uIcc rs R) := by
    intro rs hrs hrsR x hx
    rw [uIcc_of_le hrsR] at hx
    have hxL : L < x := lt_of_lt_of_le hrs hx.1
    exact (continuousAt_const.div (continuousAt_const.mul (contAt_F (lt_trans hL hxL).ne'))
      (mul_ne_zero hc.ne' (Lemmas.one_sub_div_pos hL hxL).ne')).continuousWithinAt
  have h2 : Tendsto (fun rs : ℝ => ∫ r in rs..R,
      e / (c * (1 - L / r) * Real.sqrt (e ^ 2 - (1 - L / r)))) (𝓝[>] L) atTop := by
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [hevR] with rs hrs
    apply intervalIntegral.integral_mono_on hrs.2 ((hcontK rs hrs.1 hrs.2).intervalIntegrable)
      ((hcontI2 rs hrs.1 hrs.2).intervalIntegrable)
    intro x hx
    have hxL : L < x := lt_of_lt_of_le hrs.1 hx.1
    have hx0 : 0 < x := lt_trans hL hxL
    have hF0 : 0 < 1 - L / x := Lemmas.one_sub_div_pos hL hxL
    have hwx := hw x hx0 hx.2
    have hs0 : 0 < Real.sqrt (e ^ 2 - (1 - L / x)) := Real.sqrt_pos.2 hwx
    have hse : Real.sqrt (e ^ 2 - (1 - L / x)) ≤ e := by
      rw [Real.sqrt_le_left he.le]; linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hc hF0]
  refine ⟨h1, h2, ?_⟩
  -- (iii) the lead: the difference of the integrands is continuous up to L
  set h : ℝ → ℝ := fun r => 1 / (c * Real.sqrt (e ^ 2 - (1 - L / r)) *
    (e + Real.sqrt (e ^ 2 - (1 - L / r)))) with hh
  have hcontH : ContinuousOn h (uIcc L R) := by
    intro x hx
    rw [uIcc_of_le hR.le] at hx
    have hx0 : 0 < x := lt_of_lt_of_le hL hx.1
    have hs : 0 < Real.sqrt (e ^ 2 - (1 - L / x)) := Real.sqrt_pos.2 (hw x hx0 hx.2)
    refine (continuousAt_const.div ((continuousAt_const.mul
      (continuousAt_const.sub (contAt_F hx0.ne')).sqrt).mul
      (continuousAt_const.add (continuousAt_const.sub (contAt_F hx0.ne')).sqrt)) ?_).continuousWithinAt
    exact mul_ne_zero (mul_ne_zero hc.ne' hs.ne') (add_pos he hs).ne'
  have hprim := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
    (hcontH.integrableOn_compact isCompact_uIcc)
  have htend : Tendsto (fun rs => ∫ r in rs..R, h r) (𝓝[>] L) (𝓝 (∫ r in L..R, h r)) := by
    have hw' := (hprim L left_mem_uIcc).tendsto
    rw [uIcc_of_le hR.le] at hw'
    rw [← nhdsWithin_Ioo_eq_nhdsGT hR]
    exact hw'.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  refine htend.congr' ?_
  filter_upwards [hevR] with rs hrs
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [uIcc_of_le hrs.2] at hx
  have hxL : L < x := lt_of_lt_of_le hrs.1 hx.1
  have hx0 : 0 < x := lt_trans hL hxL
  have hF0 : 0 < 1 - L / x := Lemmas.one_sub_div_pos hL hxL
  have hwx := hw x hx0 hx.2
  set w := Real.sqrt (e ^ 2 - (1 - L / x)) with hwdef
  have hw0 : 0 < w := Real.sqrt_pos.2 hwx
  have hw2 : w ^ 2 = e ^ 2 - (1 - L / x) := Real.sq_sqrt hwx.le
  simp only [hh]
  rw [← hwdef]
  generalize 1 - L / x = F at hF0 hw2 ⊢
  have hstep : e / (c * F * w) - 1 / (c * F) = (e - w) / (c * F * w) := by
    field_simp
  rw [hstep, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (c * w) * hw2

end GUT.Relay

/-! ### Axiom audit (generated by reports/scripts/add_print_axioms.py; do not edit) -/
#print axioms GUT.Relay.contAt_F
#print axioms GUT.Relay.W6_6_11
-- end of axiom audit
