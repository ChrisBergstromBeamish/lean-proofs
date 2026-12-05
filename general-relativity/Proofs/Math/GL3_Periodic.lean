import Mathlib

/-!
# MATH-LIB-1, group GL3: ridge integrals along finitely many periodic curves

Periodization of a
ridge integral into Fourier coefficients over one period; a finite complex measure carried by a
null set whose first derivatives are finite measures is zero; curves have measure zero in
dimension at least two; a continuous periodic function with vanishing Fourier coefficients of
nonzero index is constant; an atom argument; and the assembled statement.

**Where this file comes from.** This file is pure mathematics. It was proved by Codex from
statements frozen by the controller (`reviews\MATH_FOR_CODEX_1.md`, MATH-LIB-1, section 7: the
lemmas GL3.1 to GL3.5 and GL3.F), as the division of the work allows (`CODEX_CLAUDE_DIVISION.md`,
section 2). It was verified by the controller: every statement as frozen
(`theory_repo\tools\verify_codex_lean.py`), compiled by `lake env lean`, and resting on the
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). The Lean writer LEAN-W5 placed
it in the library on 4 December 2026 and changed no statement or proof; it added this paragraph
only. The namespace `MathForCodex1` is kept.
-/

open MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace MathForCodex1

/-- The difference of two translates of a smooth step function extracts one period. -/
private theorem integral_cutoff_eq_period {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ℝ} (hP : 0 < P) {d : ℝ → ℝ} (hd : Continuous d) (hdP : Function.Periodic d P)
    {v : ℝ → E} (hv : Continuous v) (hvP : Function.Periodic v P) :
    (∫ t, (Real.smoothTransition (t - d t) - Real.smoothTransition (t - d t - P)) • v t) =
      ∫ t in (0 : ℝ)..P, v t := by
  obtain ⟨R, hR⟩ := (hdP.isBounded_of_continuous hP.ne' hd).subset_closedBall 0
  have hb (t : ℝ) : |d t| ≤ R := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hR (Set.mem_range_self t)
  let A := -R
  let B := R + P + 1
  let F (t : ℝ) := Real.smoothTransition (t - d t) • v t
  have hF : Continuous F := (Real.smoothTransition.continuous.comp (continuous_id.sub hd)).smul hv
  have lo (t : ℝ) (ht : t ≤ A) : F t = 0 := by
    have := (abs_le.mp (hb t)).1
    simp [F, Real.smoothTransition.zero_of_nonpos (by dsimp [A] at ht; linarith : t - d t ≤ 0)]
  have hi (t : ℝ) (ht : B - P ≤ t) : F t = v t := by
    have := (abs_le.mp (hb t)).2
    simp [F, Real.smoothTransition.one_of_one_le (by dsimp [B] at ht; linarith : 1 ≤ t - d t)]
  have cutoff (t : ℝ) :
      (Real.smoothTransition (t - d t) - Real.smoothTransition (t - d t - P)) • v t =
        F t - F (t - P) := by
    simp only [F, hdP.sub_eq, hvP.sub_eq, sub_smul]
    ring_nf
  simp_rw [cutoff]
  have hAB : A ≤ B := by dsimp [A, B]; linarith [abs_nonneg (d 0), hb 0]
  have hshift : Continuous (fun t : ℝ => F (t - P)) := hF.comp (continuous_id.sub continuous_const)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc A B),
    ← intervalIntegral.integral_of_le hAB]
  · rw [intervalIntegral.integral_sub (hF.intervalIntegrable ..)
      (hshift.intervalIntegrable ..),
      intervalIntegral.integral_comp_sub_right,
      intervalIntegral.integral_interval_sub_interval_comm' (hF.intervalIntegrable ..)
        (hF.intervalIntegrable ..) (hF.intervalIntegrable ..)]
    have hlow : (∫ t in A-P..A, F t) = 0 := by
      rw [← intervalIntegral.integral_zero (a := A-P) (b := A)]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact lo t ht.2
    rw [hlow, sub_zero]
    calc
      _ = ∫ t in B-P..B, v t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        exact hi t ht.1
      _ = ∫ t in 0..P, v t := by
        simpa using hvP.intervalIntegral_add_eq (B - P) 0
  · intro t ht
    by_cases h : t ≤ A
    · rw [lo t h, lo (t-P) (by linarith), sub_self]
    · have h' : B < t := lt_of_not_ge fun htB => ht ⟨lt_of_not_ge h, htB⟩
      rw [hi t (by linarith), hi (t-P) (by linarith), hvP.sub_eq, sub_self]

/-- GL3.1. For finitely many continuous `P`-periodic `x a`, `k a`, `e a` and one `w`, if
`∑_a ∫ φ(t − ⟪w, x a t⟫) (k a t − e a t w) dt = 0` for every smooth `φ` of compact support, then
every Fourier coefficient over one period vanishes:
`∑_a ∫_0^P e^{−2πin(t − ⟪w, x a t⟫)/P} ⟪k a t − e a t w, u⟫ dt = 0` for every `n` and `u`. -/
theorem period_coefficients_eq_zero_of_ridge_integrals {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : ℝ} (hP : 0 < P)
    (x : ι → ℝ → E) (hx : ∀ a, Continuous (x a)) (hxP : ∀ a, Function.Periodic (x a) P)
    (k : ι → ℝ → E) (hk : ∀ a, Continuous (k a)) (hkP : ∀ a, Function.Periodic (k a) P)
    (e : ι → ℝ → ℝ) (he : ∀ a, Continuous (e a)) (heP : ∀ a, Function.Periodic (e a) P)
    (w : E) (hridge : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ a, ∫ t, φ (t - ⟪w, x a t⟫) • (k a t - e a t • w) = 0) :
    ∀ (n : ℤ) (u : E), ∑ a, ∫ t in (0 : ℝ)..P,
      Complex.exp (-(2 * Real.pi * Complex.I * n * ((t - ⟪w, x a t⟫ : ℝ) : ℂ) / P)) *
        ((⟪k a t - e a t • w, u⟫ : ℝ) : ℂ) = 0 := by
  classical
  intro n u
  let d (a : ι) (t : ℝ) := ⟪w, x a t⟫
  let q (a : ι) (t : ℝ) := k a t - e a t • w
  have hd (a : ι) : Continuous (d a) := continuous_const.inner (hx a)
  have hdP (a : ι) : Function.Periodic (d a) P := fun t => by simp only [d, hxP a t]
  have hq (a : ι) : Continuous (q a) := (hk a).sub ((he a).smul continuous_const)
  have hqP (a : ι) : Function.Periodic (q a) P := fun t => by simp only [q, hkP a t, heP a t]
  let wave (s : ℝ) := Complex.exp (-(2 * Real.pi * Complex.I * n * (s : ℂ) / P))
  have hw : ContDiff ℝ ∞ wave := by
    have castSmooth : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    dsimp [wave]
    fun_prop
  have hwP : Function.Periodic wave P := by
    intro t
    dsimp [wave]
    rw [Complex.ofReal_add]
    have hp : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    rw [show -(2 * (Real.pi : ℂ) * Complex.I * n * ((t : ℂ) + P) / P) =
      -(2 * (Real.pi : ℂ) * Complex.I * n * t / P) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
        by push_cast; field_simp; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let Z (a : ι) (t : ℝ) := wave (t - d a t) * (⟪q a t, u⟫ : ℂ)
  have hZ (a : ι) : Continuous (Z a) :=
    (hw.continuous.comp (continuous_id.sub (hd a))).mul
      (Complex.continuous_ofReal.comp ((hq a).inner continuous_const))
  change (∑ a, ∫ t in (0 : ℝ)..P, Z a t) = 0
  have component (L : ℂ →L[ℝ] ℝ) : L (∑ a, ∫ t in (0 : ℝ)..P, Z a t) = 0 := by
    let g (s : ℝ) := L (wave s)
    let β (s : ℝ) := (Real.smoothTransition s - Real.smoothTransition (s - P)) * g s
    have hg : ContDiff ℝ ∞ g := L.contDiff.comp hw
    have hβ : ContDiff ℝ ∞ β :=
      (Real.smoothTransition.contDiff.sub
        (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))).mul hg
    have hβK : HasCompactSupport β := by
      apply HasCompactSupport.intro (K := Set.Icc 0 (P + 1)) isCompact_Icc
      intro t ht
      by_cases ht0 : t ≤ 0
      · simp [β, Real.smoothTransition.zero_of_nonpos ht0,
          Real.smoothTransition.zero_of_nonpos (by linarith : t-P ≤ 0)]
      · have ht1 : P + 1 < t := lt_of_not_ge fun h => ht ⟨le_of_not_ge ht0, h⟩
        simp [β, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t),
          Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t-P)]
    let v (a : ι) (t : ℝ) := g (t - d a t) • q a t
    have hv (a : ι) : Continuous (v a) :=
      (hg.continuous.comp (continuous_id.sub (hd a))).smul (hq a)
    have hvP (a : ι) : Function.Periodic (v a) P := by
      intro t
      simp only [v, hdP a t, hqP a t, add_sub_right_comm t P, g, hwP (t - d a t)]
    have hsum : (∑ a, ∫ t in (0 : ℝ)..P, v a t) = 0 := by
      convert hridge β hβ hβK using 1
      apply Finset.sum_congr rfl
      intro a _
      simpa only [β, v, d, q, mul_smul] using
        (integral_cutoff_eq_period hP (hd a) (hdP a) (hv a) (hvP a)).symm
    let ℓ : E →L[ℝ] ℝ := innerSL ℝ u
    calc
      _ = ∑ a, ∫ t in (0 : ℝ)..P, L (Z a t) := by
        simp only [map_sum, L.intervalIntegral_comp_comm ((hZ _).intervalIntegrable ..)]
      _ = ∑ a, ∫ t in (0 : ℝ)..P, ℓ (v a t) := by
        apply Finset.sum_congr rfl
        intro a _
        apply intervalIntegral.integral_congr
        intro t _
        simp only [Z, v, ℓ, innerSL_apply_apply, real_inner_smul_right, g]
        rw [mul_comm (wave _), ← Complex.real_smul, L.map_smul, smul_eq_mul, mul_comm, real_inner_comm]
      _ = ℓ (∑ a, ∫ t in (0 : ℝ)..P, v a t) := by
        simp only [map_sum, ℓ.intervalIntegral_comp_comm ((hv _).intervalIntegrable ..)]
      _ = 0 := by rw [hsum, map_zero]
  exact Complex.ext (component Complex.reCLM) (component Complex.imCLM)

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

private def ridgePair (y : ι → α → V) (g : ι → α → ℂ) (φ : V → ℝ) (v : V) : ℂ :=
  ∑ a, ∫ s, g a s * (φ (y a s + v) : ℂ) ∂μ

omit [IsFiniteMeasure μ] in
private theorem ridgePair_translate
    {y : ι → α → V} (hy : ∀ a, AEMeasurable (y a) μ)
    {g : ι → α → ℂ} (hg : ∀ a, Integrable (g a) μ)
    {f : ι → V → α → ℂ} (hf : ∀ a u, Integrable (f a u) μ)
    (hgrad : ∀ Ψ : V → ℝ, ContDiff ℝ ∞ Ψ → HasCompactSupport Ψ → ∀ u : V,
      ∑ a, ∫ s, g a s * (fderiv ℝ Ψ (y a s) u : ℂ) ∂μ = ∑ a, ∫ s, f a u s * (Ψ (y a s) : ℂ) ∂μ)
    (z : V) {q : ℝ} (hq : 0 ≤ q) {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) {B : ℝ} (hB : ∀ v, ‖φ v‖ ≤ B) :
    ‖ridgePair (μ := μ) y g φ (q • z) - ridgePair (μ := μ) y g φ 0‖ ≤
      (∑ a, ∫ s, ‖f a z s‖ * B ∂μ) * q := by
  let D (v : V) := fderiv ℝ φ v z
  have hD : Continuous D := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨L, hL⟩ := (hc.fderiv_apply (𝕜 := ℝ) z).exists_bound_of_continuous hD
  have hder (a : ι) (t : ℝ) :
      HasDerivAt (fun r : ℝ ↦ ∫ s, g a s * (φ (y a s + r • z) : ℂ) ∂μ)
        (∫ s, g a s * (D (y a s + t • z) : ℂ) ∂μ) t := by
    have hm (r : ℝ) : AEMeasurable (fun s ↦ y a s + r • z) μ := (hy a).add aemeasurable_const
    have hmeas (r : ℝ) := ((Complex.continuous_ofReal.comp hφ.continuous).measurable.comp_aemeasurable (hm r)).aestronglyMeasurable
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) (bound := fun s ↦ ‖g a s‖ * L)
      (F' := fun r s ↦ g a s * (D (y a s + r • z) : ℂ)) Filter.univ_mem
      (.of_forall (fun r ↦ (hg a).aestronglyMeasurable.mul (hmeas r))) ?_ ?_ ?_ ((hg a).norm.mul_const L) ?_).2
    · exact (hg a).mul_bdd (hmeas t) (.of_forall fun s ↦ by simpa using hB (y a s + t • z))
    · exact (hg a).aestronglyMeasurable.mul (((Complex.continuous_ofReal.comp hD).measurable.comp_aemeasurable (hm t)).aestronglyMeasurable)
    · filter_upwards with s r hr
      simpa only [norm_mul, Complex.norm_real] using mul_le_mul_of_nonneg_left (hL (y a s + r • z)) (norm_nonneg (g a s))
    · filter_upwards with s r hr
      apply HasDerivAt.const_mul
      apply HasDerivAt.ofReal_comp
      have hpath : HasDerivAt (fun b : ℝ ↦ y a s + b • z) z r := by
        simpa using (((hasDerivAt_id r).smul_const z).const_add (y a s))
      exact (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hpath
  let G (t : ℝ) := ∑ a, ∫ s, f a z s * (φ (y a s + t • z) : ℂ) ∂μ
  have dsum (t : ℝ) : HasDerivAt (fun r : ℝ ↦ ridgePair (μ := μ) y g φ (r • z)) (G t) t := by
    let ψ := fun v : V ↦ φ (v + t • z)
    have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.add contDiff_const)
    have hψc : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.addRight _)
    have hψd (v : V) : fderiv ℝ ψ v = fderiv ℝ φ (v + t • z) := by
      simpa [ψ, Function.comp_def] using ((hφ.differentiable (by simp) _).hasFDerivAt.comp v
        ((hasFDerivAt_id v).add_const (t • z))).fderiv
    have H := hgrad ψ hψ hψc z
    simp_rw [hψd] at H
    rw [show G t = _ from H.symm]
    exact HasDerivAt.fun_sum (fun a _ ↦ hder a t)
  have bd (t : ℝ) : ‖G t‖ ≤ ∑ a, ∫ s, ‖f a z s‖ * B ∂μ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    apply norm_integral_le_of_norm_le ((hf a z).norm.mul_const B)
    filter_upwards with s
    simpa only [norm_mul, Complex.norm_real] using
      mul_le_mul_of_nonneg_left (hB (y a s + t • z)) (norm_nonneg (f a z s))
  simpa using norm_image_sub_le_of_norm_deriv_le_segment'
    (fun r _ ↦ (dsum r).hasDerivWithinAt) (fun r _ ↦ bd r) q (Set.right_mem_Icc.mpr hq)

private theorem ridge_null_neighborhoods {S : Set V} (hS : volume S = 0) :
    ∃ O : ℕ → Set V, (∀ n, IsOpen (O n)) ∧ Antitone O ∧
      (∀ n, S ⊆ O n) ∧ volume (⋂ n, O n) = 0 := by
  obtain ⟨b, -, hb, hb0⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ENNReal) < 1)
  choose U hSU hUo hUb using fun n ↦ S.exists_isOpen_lt_of_lt (μ := volume) (b n) (by rw [hS]; exact (hb n).1)
  let O (n : ℕ) := ⋂ j ∈ Finset.range (n+1), U j
  refine ⟨O, fun n ↦ isOpen_biInter_finset fun j _ ↦ hUo j, ?_, ?_, ?_⟩
  · intro m n hmn x hx
    simp only [O, Set.mem_iInter, Finset.mem_range] at hx ⊢
    exact fun j hj ↦ hx j (by omega)
  · intro n x hx
    simp only [O, Set.mem_iInter]
    exact fun j _ ↦ hSU j hx
  · apply nonpos_iff_eq_zero.mp
    apply ge_of_tendsto hb0
    filter_upwards with n
    apply le_trans (measure_mono (Set.iInter_subset O n))
    refine le_trans (measure_mono ?_) (hUb n).le
    intro x hx
    exact Set.mem_iInter₂.mp hx n (Finset.mem_range.mpr (Nat.lt_succ_self _))

private theorem ridge_null_direction {T : Set V} (hT : MeasurableSet T) (h0 : volume T = 0)
    {y : ι → α → V} (hy : ∀ a, AEMeasurable (y a) μ)
    {q : ℕ → ℝ} (hq : ∀ n, q n ≠ 0) :
    ∃ z : V, ∀ n a, ∀ᵐ s ∂μ, y a s + q n • z ∉ T := by
  apply Filter.Eventually.exists (f := ae (volume : Measure V))
  refine ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun a ↦ ?_
  let Y := (hy a).mk (y a)
  have hY : Measurable Y := (hy a).measurable_mk
  have hpair : MeasurableSet {p : α × V | Y p.1 + q n • p.2 ∉ T} :=
    (((hY.comp measurable_fst).add (measurable_const_smul (q n) |>.comp measurable_snd)) hT).compl
  have hv : ∀ᵐ v : V, v ∉ T := by simpa [ae_iff] using h0
  have H := (Measure.ae_ae_comm (μ := μ) (ν := volume) hpair).mp (.of_forall (fun s ↦
    (Measure.quasiMeasurePreserving_smul volume (hq n)).ae
      ((measurePreserving_add_left volume (Y s)).quasiMeasurePreserving.ae hv)))
  filter_upwards [H] with z hz
  filter_upwards [hz, (hy a).ae_eq_mk] with s hs heq
  rwa [heq]

omit [IsFiniteMeasure μ] in
private theorem ridgePair_tendsto
    {y : ι → α → V} (hy : ∀ a, AEMeasurable (y a) μ)
    {g : ι → α → ℂ} (hg : ∀ a, Integrable (g a) μ) (v : V)
    {φ : ℕ → V → ℝ} {ψ : V → ℝ} (hm : ∀ n, Measurable (φ n))
    {B : ℝ} (hB : ∀ n x, ‖φ n x‖ ≤ B) (hlim : ∀ x, Tendsto (fun n ↦ φ n x) atTop (𝓝 (ψ x))) :
    Tendsto (fun n ↦ ridgePair (μ := μ) y g (φ n) v) atTop (𝓝 (ridgePair (μ := μ) y g ψ v)) := by
  apply tendsto_finsetSum
  intro a ha
  have hY : AEMeasurable (fun s ↦ y a s + v) μ := (hy a).add aemeasurable_const
  apply tendsto_integral_of_dominated_convergence (fun s ↦ ‖g a s‖ * B)
  · exact fun n ↦ (hg a).aestronglyMeasurable.mul
      ((Complex.measurable_ofReal.comp (hm n)).comp_aemeasurable hY).aestronglyMeasurable
  · exact (hg a).norm.mul_const _
  · intro n
    filter_upwards with s
    simpa only [norm_mul, Complex.norm_real] using
      mul_le_mul_of_nonneg_left (hB n (y a s + v)) (norm_nonneg (g a s))
  · filter_upwards with s
    exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (hlim _))

private theorem ridgePair_zero_smooth
    {y : ι → α → V} (hy : ∀ a, AEMeasurable (y a) μ)
    (hnull : volume (⋃ a, Set.range (y a)) = 0)
    {g : ι → α → ℂ} (hg : ∀ a, Integrable (g a) μ)
    {f : ι → V → α → ℂ} (hf : ∀ a u, Integrable (f a u) μ)
    (hgrad : ∀ Ψ : V → ℝ, ContDiff ℝ ∞ Ψ → HasCompactSupport Ψ → ∀ u : V,
      ∑ a, ∫ s, g a s * (fderiv ℝ Ψ (y a s) u : ℂ) ∂μ = ∑ a, ∫ s, f a u s * (Ψ (y a s) : ℂ) ∂μ)
    {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∑ a, ∫ s, g a s * (φ (y a s) : ℂ) ∂μ = 0 := by
  obtain ⟨O, hOo, hOm, hSO, hT0⟩ := ridge_null_neighborhoods hnull
  let T := ⋂ n, O n
  have hTm : MeasurableSet T := MeasurableSet.iInter fun n ↦ (hOo n).measurableSet
  obtain ⟨q, -, hq, hq0⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨z, hz⟩ := ridge_null_direction hTm hT0 hy (fun j ↦ (hq j).1.ne')
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hφ.continuous
  let C := ∑ a, ∫ s, ‖f a z s‖ * B ∂μ
  have bound (j : ℕ) : ‖ridgePair (μ := μ) y g φ 0‖ ≤ C * q j := by
    let v := q j • z
    let P (ψ : V → ℝ) := ‖ridgePair (μ := μ) y g ψ v - ridgePair (μ := μ) y g ψ 0‖ ≤ C * q j
    have lim {ψ : ℕ → V → ℝ} {χ : V → ℝ} (hm : ∀ n, Measurable (ψ n))
        (hb : ∀ n x, ‖ψ n x‖ ≤ B) (ht : ∀ x, Tendsto (fun n ↦ ψ n x) atTop (𝓝 (χ x)))
        (hp : ∀ n, P (ψ n)) : P χ :=
      le_of_tendsto ((ridgePair_tendsto hy hg v hm hb ht).sub
        (ridgePair_tendsto hy hg 0 hm hb ht)).norm (.of_forall hp)
    have onOpen (n : ℕ) : P ((O n).indicator φ) := by
      obtain ⟨b, hbS, hbD, hbB⟩ := (hOo n).exists_contDiff_support_eq (n := ⊤)
      have b01 (x : V) : b x ∈ Set.Icc (0 : ℝ) 1 := hbB (Set.mem_range_self x)
      let A (m : ℕ) (x : V) := (1 - (1 - b x)^m) * φ x
      have dA (m : ℕ) : ContDiff ℝ ∞ (A m) :=
        (contDiff_const.sub ((contDiff_const.sub hbD).pow m)).mul hφ
      have bA (m : ℕ) (x : V) : ‖A m x‖ ≤ B := by
        have h1 : 0 ≤ 1 - b x := sub_nonneg.mpr (b01 x).2
        have h2 : 1 - b x ≤ 1 := sub_le_self _ (b01 x).1
        have h3 : 0 ≤ 1 - (1 - b x)^m := sub_nonneg.mpr (pow_le_one₀ h1 h2)
        change ‖(1 - (1 - b x)^m) * φ x‖ ≤ B
        rw [norm_mul, Real.norm_of_nonneg h3]
        exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (pow_nonneg h1 m))).trans (hB x)
      apply lim (ψ := A) (fun m ↦ (dA m).continuous.measurable) bA
      · intro x
        by_cases hx : x ∈ O n
        · have hbx : b x ≠ 0 := by rwa [← Function.mem_support, hbS]
          have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (b01 x).2)
            (sub_lt_self 1 (lt_of_le_of_ne (b01 x).1 (Ne.symm hbx)))
          simpa [A, Set.indicator_of_mem hx] using
            ((tendsto_const_nhds (x := (1 : ℝ))).sub hp).mul (tendsto_const_nhds (x := φ x))
        · have hb0 : b x = 0 := by simpa [← Function.notMem_support, hbS] using hx
          simp [A, hb0, Set.indicator_of_notMem hx]
      · intro m
        exact ridgePair_translate hy hg hf hgrad z (hq j).1.le (dA m) hc.mul_left (bA m)
    have bO (n : ℕ) (x : V) : ‖(O n).indicator φ x‖ ≤ B := by
      by_cases hx : x ∈ O n
      · simpa [hx] using hB x
      · simpa [hx] using (norm_nonneg (φ x)).trans (hB x)
    have hT : P (T.indicator φ) := by
      apply lim (ψ := fun n ↦ (O n).indicator φ)
        (fun n ↦ hφ.continuous.measurable.indicator (hOo n).measurableSet) bO _ onOpen
      intro x
      apply tendsto_const_nhds.congr'
      by_cases hx : x ∈ T
      · filter_upwards with n
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_iInter.mp hx n)]
      · have hex : ∃ n, x ∉ O n := by simpa [T] using hx
        obtain ⟨n, hn⟩ := hex
        filter_upwards [eventually_ge_atTop n] with m hm
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h ↦ hn (hOm hm h))]
    have atv : ridgePair (μ := μ) y g (T.indicator φ) v = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      apply integral_eq_zero_of_ae
      filter_upwards [hz j a] with s hs
      simp [v, Set.indicator_of_notMem hs]
    have at0 : ridgePair (μ := μ) y g (T.indicator φ) 0 = ridgePair (μ := μ) y g φ 0 := by
      apply Finset.sum_congr rfl
      intro a _
      apply integral_congr_ae
      filter_upwards with s
      have hs : y a s ∈ T :=
        Set.mem_iInter.mpr fun n ↦ hSO n (Set.mem_iUnion.mpr ⟨a, Set.mem_range_self s⟩)
      simp [Set.indicator_of_mem hs]
    simpa [P, atv, at0] using hT
  have hzro : ‖ridgePair (μ := μ) y g φ 0‖ ≤ 0 := by
    simpa using ge_of_tendsto ((tendsto_const_nhds (x := C)).mul hq0) (.of_forall bound)
  simpa [ridgePair] using norm_le_zero_iff.mp hzro

omit [IsFiniteMeasure μ] in
private theorem ridge_continuous_of_smooth
    {y : ι → α → V} (hy : ∀ a, AEMeasurable (y a) μ)
    (hyb : ∃ R, ∀ a, ∀ᵐ s ∂μ, ‖y a s‖ ≤ R)
    {g : ι → α → ℂ} (hg : ∀ a, Integrable (g a) μ)
    (hzero : ∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ a, ∫ s, g a s * (φ (y a s) : ℂ) ∂μ = 0) :
    ∀ φ : V → ℝ, Continuous φ → ∑ a, ∫ s, g a s * (φ (y a s) : ℂ) ∂μ = 0 := by
  intro φ hφ
  obtain ⟨R, hR⟩ := hyb
  let b : ContDiffBump (0 : V) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  let ψ (x : V) := b x * φ x
  have hψ : Continuous ψ := b.continuous.mul hφ
  have hψK : HasCompactSupport ψ := b.hasCompactSupport.mul_right
  obtain ⟨B, hB⟩ := hψK.exists_bound_of_continuous hψ
  let ε (n : ℕ) : ℝ := 1 / (n + 1)
  choose F hF hdist hsupp using fun n : ℕ =>
    hψ.exists_contDiff_approx ⊤ (ε := fun _ => ε n) continuous_const
      (fun _ => by dsimp [ε]; positivity)
  have hFb (n : ℕ) (x : V) : ‖F n x‖ ≤ B + 1 := by
    have hε : ε n ≤ 1 := by dsimp [ε]; apply div_le_one_of_le₀ <;> linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      ‖F n x‖ ≤ dist (F n x) (ψ x) + ‖ψ x‖ := by simpa [dist_zero_right] using dist_triangle (F n x) (ψ x) 0
      _ ≤ B + 1 := by linarith [hdist n x, hB x]
  have hFlim (x : V) : Tendsto (fun n => F n x) atTop (𝓝 (ψ x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hdist n x).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have H := ridgePair_tendsto hy hg 0 (fun n => (hF n).continuous.measurable) hFb hFlim
  have hz (n : ℕ) : ridgePair (μ := μ) y g (F n) 0 = 0 := by
    simpa [ridgePair] using hzero (F n) (hF n) (hψK.mono (hsupp n))
  simp only [hz] at H
  have hψ0 := tendsto_nhds_unique H tendsto_const_nhds
  calc
    _ = ridgePair (μ := μ) y g ψ 0 := by
      apply Finset.sum_congr rfl
      intro a _
      apply integral_congr_ae
      filter_upwards [hR a] with s hs
      have hmem : y a s ∈ Metric.closedBall 0 b.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right]
        change ‖y a s‖ ≤ |R| + 1
        linarith [le_abs_self R]
      simp [ψ, b.one_of_mem_closedBall hmem]
    _ = 0 := hψ0

end

/-- GL3.2. Let `μ` be a finite measure, `y a` measurable maps, bounded almost everywhere, into a
finite-dimensional real inner-product space `V`, the union of whose ranges has volume zero, and
`g a`, `f a u` integrable complex coefficients with
`∑_a ∫ g a · DΨ(y a)(u) dμ = ∑_a ∫ f a u · Ψ(y a) dμ` for every smooth `Ψ` of compact support and
every `u` (the first derivatives of the measure `∑_a (y a)_*(g a μ)` are finite measures). Then
`∑_a ∫ g a · Ψ(y a) dμ = 0` and `∑_a ∫ f a u · Ψ(y a) dμ = 0` for every continuous `Ψ` and every
`u`. -/
theorem integral_comp_eq_zero_of_fderiv_measure_of_null {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {ι α : Type*} [Fintype ι] [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (y : ι → α → V) (hy : ∀ a, AEMeasurable (y a) μ)
    (hyb : ∃ R, ∀ a, ∀ᵐ s ∂μ, ‖y a s‖ ≤ R)
    (hnull : volume (⋃ a, Set.range (y a)) = 0)
    (g : ι → α → ℂ) (hg : ∀ a, Integrable (g a) μ)
    (f : ι → V → α → ℂ) (hf : ∀ a u, Integrable (f a u) μ)
    (hgrad : ∀ Ψ : V → ℝ, ContDiff ℝ ∞ Ψ → HasCompactSupport Ψ → ∀ u : V,
      ∑ a, ∫ s, g a s * (fderiv ℝ Ψ (y a s) u : ℂ) ∂μ = ∑ a, ∫ s, f a u s * (Ψ (y a s) : ℂ) ∂μ) :
    ∀ Ψ : V → ℝ, Continuous Ψ →
      (∑ a, ∫ s, g a s * (Ψ (y a s) : ℂ) ∂μ = 0) ∧
        ∀ u : V, ∑ a, ∫ s, f a u s * (Ψ (y a s) : ℂ) ∂μ = 0 := by
  have hs (φ : V → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
      ∑ a, ∫ s, g a s * (φ (y a s) : ℂ) ∂μ = 0 :=
    ridgePair_zero_smooth (y := y) (g := g) (f := f) hy hnull hg hf hgrad hφ hc
  have hG := ridge_continuous_of_smooth (y := y) (g := g) hy hyb hg hs
  intro Ψ hΨ
  refine ⟨hG Ψ hΨ, fun u ↦ ridge_continuous_of_smooth (y := y) (g := fun a ↦ f a u) hy hyb (fun a ↦ hf a u) ?_ Ψ hΨ⟩
  intro φ hφ hc
  exact (hgrad φ hφ hc u).symm.trans (hG (fun v ↦ fderiv ℝ φ v u)
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const))

/-- GL3.3. In a finite-dimensional real inner-product space of dimension at least two, the union
of the ranges of finitely many differentiable curves has volume zero. -/
theorem volume_iUnion_range_eq_zero {ι : Type*} [Finite ι] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (hV : 2 ≤ Module.finrank ℝ V) (x : ι → ℝ → V) (hx : ∀ a, Differentiable ℝ (x a)) :
    volume (⋃ a, Set.range (x a)) = 0 := by
  apply measure_iUnion_null
  intro a
  apply measure_zero_of_dimH_lt (d := (Module.finrank ℝ V : NNReal))
  · simpa using Measure.absolutelyContinuous_isAddHaarMeasure (volume : Measure V)
      (Measure.hausdorffMeasure (Module.finrank ℝ V))
  · have hd := (hx a).dimH_range_le
    rw [Module.finrank_self] at hd
    exact hd.trans_lt (by exact_mod_cast (show 1 < Module.finrank ℝ V from hV))

/-- GL3.4. A continuous `P`-periodic complex function whose Fourier coefficients over one period
vanish at every nonzero index is constant. -/
theorem eq_const_of_fourier_coeff_eq_zero {P : ℝ} (hP : 0 < P) {f : ℝ → ℂ} (hf : Continuous f)
    (hfP : Function.Periodic f P)
    (h : ∀ n : ℤ, n ≠ 0 →
      ∫ t in (0 : ℝ)..P, Complex.exp (-(2 * Real.pi * Complex.I * n * t / P)) * f t = 0) :
    ∀ t, f t = f 0 := by
  let : Fact (0 < P) := ⟨hP⟩
  let F : C(AddCircle P, ℂ) := ⟨hfP.lift, hf.quotient_liftOn' _⟩
  have hz (n : ℤ) (hn : n ≠ 0) : fourierCoeff F n = 0 := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
    have hi : (∫ t in (0 : ℝ)..P, fourier (-n) (t : AddCircle P) • F t) = 0 := by
      convert h n hn using 1
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [fourier_coe_apply, smul_eq_mul]
      change Complex.exp _ * f t = Complex.exp _ * f t
      push_cast
      ring_nf
    rw [hi, smul_zero]
  have hs : Summable (fourierCoeff F) := (hasSum_single 0 hz).summable
  have heq (t : ℝ) : f t = fourierCoeff F 0 := by
    have hsum := has_pointwise_sum_fourier_series_of_summable (f := F) hs (t : AddCircle P)
    have hone := hasSum_single (0 : ℤ) (f := fun n ↦ fourierCoeff F n • fourier n (t : AddCircle P))
      (fun n hn ↦ by rw [hz n hn, zero_smul])
    change F (t : AddCircle P) = fourierCoeff F 0
    simpa [fourier_zero] using hsum.unique hone
  exact fun t ↦ (heq t).trans (heq 0).symm

/-- GL3.5. Let finitely many continuous curves `x a` in a real normed space never meet, and let
`c a` be continuous real functions such that `t ↦ ∑_a c a t · χ(x a t)` is constant for every
continuous `χ`. If `c a t₁ ≠ 0`, some curve `b` stays at the point `x a t₁` on a nonempty open
interval, on which `c b` equals `c a t₁`. -/
theorem exists_interval_eq_of_sum_comp_const {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ι → ℝ → E) (hx : ∀ a, Continuous (x a))
    (hdist : ∀ t : ℝ, ∀ a b : ι, a ≠ b → x a t ≠ x b t)
    (c : ι → ℝ → ℝ) (hc : ∀ a, Continuous (c a))
    (hconst : ∀ χ : E → ℝ, Continuous χ → ∀ t s : ℝ,
      ∑ a, c a t * χ (x a t) = ∑ a, c a s * χ (x a s))
    {a : ι} {t₁ : ℝ} (ha : c a t₁ ≠ 0) :
    ∃ b : ι, ∃ r s : ℝ, r < s ∧ ∀ t ∈ Set.Ioo r s, x b t = x a t₁ ∧ c b t = c a t₁ := by
  classical
  have hsep : ∀ᶠ t in 𝓝 t₁, ∀ b, b ≠ a → x b t₁ ≠ x a t := by
    apply Filter.eventually_all.mpr
    intro b
    by_cases hb : b = a
    · simp [hb]
    · filter_upwards [(hx a).continuousAt.eventually_ne (hdist t₁ a b (Ne.symm hb))] with t ht
      exact fun _ ↦ ht.symm
  have hn : ∀ᶠ t in 𝓝 t₁, c a t ≠ 0 := (hc a).continuousAt.eventually_ne ha
  obtain ⟨r, s, hrs, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hsep.and hn)
  refine ⟨a, r, s, hrs.1.trans hrs.2, ?_⟩
  intro t ht
  let p := x a t
  let S := (Set.range (fun b ↦ x b t) ∪ Set.range (fun b ↦ x b t₁)) \ {p}
  have hS : S.Finite := ((Set.finite_range _).union (Set.finite_range _)).sdiff
  obtain ⟨χ, h0, h1, _⟩ := exists_continuous_zero_one_of_isClosed hS.isClosed
    (isClosed_singleton (x := p)) Set.disjoint_sdiff_left
  have hχ : χ p = 1 := h1 (Set.mem_singleton p)
  have heval (q : ℝ) (hq : q = t ∨ q = t₁) (b : ι) (hb : x b q ≠ p) : χ (x b q) = 0 := by
    apply h0
    refine ⟨?_, hb⟩
    rcases hq with rfl | rfl
    · exact Or.inl ⟨b, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  have hsum (q : ℝ) (hq : q = t ∨ q = t₁) (hs : ∀ b, b ≠ a → x b q ≠ p) :
      ∑ b, c b q * χ (x b q) = c a q * χ (x a q) := by
    apply Finset.sum_eq_single a
    · intro b _ hb
      rw [heval q hq b (hs b hb), mul_zero]
    · simp
  have hid := hconst χ χ.continuous t t₁
  rw [hsum t (Or.inl rfl) (fun b ↦ hdist t b a), hsum t₁ (Or.inr rfl) (hsub ht).1,
    show x a t = p from rfl, hχ, mul_one] at hid
  by_cases heq : x a t₁ = p
  · rw [heq, hχ, mul_one] at hid
    exact ⟨heq.symm, hid⟩
  · rw [heval t₁ (Or.inr rfl) a heq, mul_zero] at hid
    exact ((hsub ht).2 hid).elim

open scoped FourierTransform SchwartzMap

/-- The complex exponential times an affine weight has an analytic period integral along each real line. -/
private theorem analytic_ridge_line {A B C D : ℝ → ℂ} (hA : Continuous A)
    (hB : Continuous B) (hC : Continuous C) (hD : Continuous D) (P z₀ : ℝ) :
    AnalyticAt ℝ (fun z : ℝ ↦ ∫ t in (0:ℝ)..P,
      Complex.exp (A t + (z:ℂ) * B t) * (C t + (z:ℂ) * D t)) z₀ := by
  let F (z : ℂ) (t : ℝ) := Complex.exp (A t + z * B t) * (C t + z * D t)
  let d (z : ℂ) (t : ℝ) := Complex.exp (A t + z * B t) * B t * (C t + z * D t) +
    Complex.exp (A t + z * B t) * D t
  have hd (z : ℂ) (t : ℝ) : HasDerivAt (F · t) (d z t) z := by
    dsimp [F, d]
    convert (((hasDerivAt_id z).mul_const (B t)).const_add (A t)).cexp.mul
      (((hasDerivAt_id z).mul_const (D t)).const_add (C t)) using 1 <;> first | rfl | simp [mul_comm]
  have H : Differentiable ℂ (fun z : ℂ ↦ ∫ t in (0:ℝ)..P, F z t) := by
    intro z
    apply HasFDerivAt.differentiableAt
    apply intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (u := Set.univ) Filter.univ_mem
    · change ContinuousOn (fun x : ℂ × ℝ ↦ _) _
      dsimp [Function.uncurry, F]
      fun_prop
    · exact fun t _ z _ ↦ (hd z t).differentiableAt.differentiableWithinAt
    · simp_rw [fun p : ℂ × ℝ ↦ (hd p.1 p.2).hasFDerivAt.fderiv]
      apply (ContinuousLinearMap.toSpanSingletonLIE ℂ ℂ).continuous.comp_continuousOn
      dsimp [d]
      fun_prop
  exact ((H.analyticAt (z₀ : ℂ)).restrictScalars (𝕜 := ℝ)).comp
    (Complex.ofRealCLM.analyticAt z₀)

/-- Analytic uniqueness on the line through an interior point extends each mode to every parameter. -/
private theorem extend_ridge_modes {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W : Set E} (hW : IsOpen W) (hne : W.Nonempty)
    (x k : ι → ℝ → E) (e : ι → ℝ → ℝ)
    (hx : ∀ a, Continuous (x a)) (hk : ∀ a, Continuous (k a)) (he : ∀ a, Continuous (e a))
    (P : ℝ) (q : ℂ) (u : E)
    (h : ∀ w ∈ W, ∑ a, ∫ t in (0:ℝ)..P, Complex.exp (q * ((t - ⟪w,x a t⟫ : ℝ) : ℂ)) *
      ((⟪k a t - e a t • w,u⟫ : ℝ) : ℂ) = 0) :
    ∀ w, ∑ a, ∫ t in (0:ℝ)..P, Complex.exp (q * ((t - ⟪w,x a t⟫ : ℝ) : ℂ)) *
      ((⟪k a t - e a t • w,u⟫ : ℝ) : ℂ) = 0 := by
  rcases hne with ⟨v,hv⟩
  intro w
  let l (z : ℝ) := v + z • (w-v)
  let G (z : ℝ) := ∑ a, ∫ t in (0:ℝ)..P,
    Complex.exp (q * ((t - ⟪l z,x a t⟫ : ℝ) : ℂ)) * ((⟪k a t - e a t • l z,u⟫ : ℝ) : ℂ)
  have hG : AnalyticOnNhd ℝ G Set.univ := by
    intro z _
    apply Finset.analyticAt_fun_sum
    intro a _
    let A (t : ℝ) := q * ((t - ⟪v, x a t⟫ : ℝ) : ℂ)
    let B (t : ℝ) := -(q * (⟪w-v, x a t⟫ : ℝ))
    let C (t : ℝ) := ((⟪k a t - e a t • v, u⟫ : ℝ) : ℂ)
    let D (t : ℝ) := -((e a t : ℂ) * (⟪w-v, u⟫ : ℝ))
    have H := analytic_ridge_line (A := A) (B := B) (C := C) (D := D)
      (by dsimp [A]; fun_prop) (by dsimp [B]; fun_prop)
      (by dsimp [C]; fun_prop) (by dsimp [D]; fun_prop) P z
    convert H using 1
    funext s
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [l,A,B,C,D]
    simp only [inner_add_left, real_inner_smul_left, inner_sub_left, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_mul]
    congr 2 <;> ring
  have hl : Continuous l := by dsimp [l]; fun_prop
  have hl0 : l 0 ∈ W := by simpa [l] using hv
  have hz : G =ᶠ[𝓝 0] fun _ ↦ (0:ℂ) := by
    filter_upwards [hl.continuousAt (hW.mem_nhds hl0)] with s hs
    exact h (l s) hs
  have H := congrFun (hG.eq_of_eventuallyEq analyticOnNhd_const hz) 1
  have hl1 : l 1 = w := by simp [l]
  simpa only [G, hl1] using H

section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Pair a Fourier transform with a weighted family of curves by interchanging the integrals. -/
private theorem transform_pairing (μ : Measure ℝ) [SFinite μ] (x : ι → ℝ → E)
    (hx : ∀ a, Continuous (x a)) (g : ι → ℝ → ℂ) (hg : ∀ a, Continuous (g a))
    (hgi : ∀ a, Integrable (g a) μ) (p : 𝓢(E, ℂ)) :
    ∑ a, ∫ t, g a t * 𝓕 p (x a t) ∂μ =
      ∫ ξ, (∑ a, ∫ t, g a t * (Real.fourierChar (-⟪ξ, x a t⟫) : ℂ) ∂μ) * p ξ := by
  let F a (t : ℝ) (ξ : E) := g a t * (Real.fourierChar (-⟪ξ, x a t⟫) : ℂ) * p ξ
  have hF (a : ι) : Integrable (Function.uncurry (F a)) (μ.prod volume) := by
    apply ((hgi a).norm.mul_prod p.integrable.norm).mono'
    · apply Continuous.aestronglyMeasurable
      dsimp [F,Function.uncurry]
      fun_prop
    · exact ae_of_all _ fun z ↦ by simp [F,Function.uncurry]
  have heq (a : ι) (ξ : E) : (∫ t, F a t ξ ∂μ) =
      (∫ t, g a t * (Real.fourierChar (-⟪ξ, x a t⟫) : ℂ) ∂μ) * p ξ := integral_mul_const _ _
  simp_rw [Finset.sum_mul, ← heq]
  rw [integral_finsetSum (f := fun a ξ ↦ ∫ t, F a t ξ ∂μ) Finset.univ
    (fun a _ ↦ (hF a).integral_prod_right)]
  apply Finset.sum_congr rfl
  intro a _
  rw [← integral_integral_swap (hF a)]
  apply integral_congr_ae
  exact ae_of_all _ fun t ↦ by
    simp only [SchwartzMap.fourier_coe, Real.fourier_eq, Circle.smul_def, smul_eq_mul]
    simp [F, mul_assoc, integral_const_mul]

/-- Fourier inversion and the transform of a directional derivative give the identity on smooth tests. -/
private theorem gradient_identity_of_modes (μ : Measure ℝ) [SFinite μ] (x : ι → ℝ → E)
    (hx : ∀ a, Continuous (x a)) (g f : ι → ℝ → ℂ)
    (hg : ∀ a, Continuous (g a)) (hf : ∀ a, Continuous (f a))
    (hgi : ∀ a, Integrable (g a) μ) (hfi : ∀ a, Integrable (f a) μ) (u : E)
    (H : ∀ ξ : E, (∑ a, ∫ t, g a t * (Real.fourierChar (-⟪ξ, x a t⟫) : ℂ) ∂μ) *
      (-(2 * Real.pi * Complex.I) * (⟪ξ,u⟫ : ℝ)) =
      ∑ a, ∫ t, f a t * (Real.fourierChar (-⟪ξ, x a t⟫) : ℂ) ∂μ)
    {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hK : HasCompactSupport Ψ) :
    ∑ a, ∫ t, g a t * (fderiv ℝ Ψ (x a t) u : ℂ) ∂μ =
      ∑ a, ∫ t, f a t * (Ψ (x a t) : ℂ) ∂μ := by
  let χ : 𝓢(E, ℂ) := (hK.comp_left (g := Complex.ofReal) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hΨ)
  let p : 𝓢(E, ℂ) := 𝓕⁻ χ
  have hp : 𝓕 p = χ := FourierTransform.fourier_fourierInv_eq χ
  let dp := -(2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · u) p
  have hdp : 𝓕 dp = LineDeriv.lineDerivOp u χ := by
    rw [← hp]
    exact (SchwartzMap.lineDerivOp_fourier_eq p u).symm
  have hdχ (v : E) : (𝓕 dp) v = ((fderiv ℝ Ψ v u : ℝ) : ℂ) := by
    rw [hdp, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ (Complex.ofRealCLM ∘ Ψ) v u = _
    rw [fderiv_comp v Complex.ofRealCLM.differentiableAt (hΨ.differentiable (by simp) v),
      Complex.ofRealCLM.fderiv]
    rfl
  simp_rw [← hdχ]
  change _ = ∑ a, ∫ t, f a t * χ (x a t) ∂μ
  rw [← hp, transform_pairing μ x hx g hg hgi dp, transform_pairing μ x hx f hf hfi p]
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  have ht : Function.HasTemperateGrowth (inner ℝ · u) := ((innerSL ℝ).flip u).hasTemperateGrowth
  simpa [dp, SchwartzMap.smulLeftCLM_apply_apply ht, Complex.real_smul, mul_assoc] using
    congrArg (· * p ξ) (H ξ)

/-- The null-support theorem annihilates both spatially tested time coefficients. -/
private theorem weighted_modes_from_gradient {P : ℝ} (hP : 0 < P)
    (hE : 2 ≤ Module.finrank ℝ E) (x k : ι → ℝ → E) (e : ι → ℝ → ℝ)
    (hx : ∀ a, ContDiff ℝ 1 (x a)) (hk : ∀ a, Continuous (k a)) (he : ∀ a, Continuous (e a))
    {q : ℂ} (hq : q ≠ 0)
    (H : ∀ u ξ : E, (∑ a, ∫ t in Set.Ioc (0:ℝ) P, (Complex.exp (q*t)*(e a t:ℝ)) *
      (Real.fourierChar (-⟪ξ,x a t⟫) : ℂ)) * (-(2*Real.pi*Complex.I)*(⟪ξ,u⟫:ℝ)) =
      ∑ a, ∫ t in Set.Ioc (0:ℝ) P, ((-q)*Complex.exp (q*t)*(⟪k a t,u⟫:ℝ)) *
        (Real.fourierChar (-⟪ξ,x a t⟫) : ℂ))
    {χ : E → ℝ} (hχ : Continuous χ) :
    (∀ u : E, ∑ a, ∫ t in (0:ℝ)..P,
      Complex.exp (q*t) * ((⟪k a t,u⟫ * χ (x a t) : ℝ):ℂ) = 0) ∧
    (∑ a, ∫ t in (0:ℝ)..P,
      Complex.exp (q*t) * ((e a t * χ (x a t) : ℝ):ℂ) = 0) := by
  let μ := volume.restrict (Set.Ioc (0:ℝ) P)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp)
  let g a (t : ℝ) := Complex.exp (q*t)*(e a t:ℝ)
  let f a (u : E) (t : ℝ) := (-q)*Complex.exp (q*t)*(⟪k a t,u⟫:ℝ)
  have hg a : Continuous (g a) := by dsimp [g]; fun_prop
  have hf a u : Continuous (f a u) := by dsimp [f]; fun_prop
  have hb : ∃ R : ℝ, ∀ a, ∀ᵐ t ∂μ, ‖x a t‖ ≤ R := by
    have hb' (a : ι) := (isCompact_Icc (α := ℝ) (a := 0) (b := P)).bddAbove_image
      (hx a).continuous.norm.continuousOn
    choose r hr using hb'
    refine ⟨∑ a, |r a|, fun a ↦ ?_⟩
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    calc
      ‖x a t‖ ≤ r a := hr a ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩
      _ ≤ |r a| := le_abs_self _
      _ ≤ _ := Finset.single_le_sum (fun b _ ↦ abs_nonneg (r b)) (Finset.mem_univ a)
  have hgrad := integral_comp_eq_zero_of_fderiv_measure_of_null μ x
    (fun a ↦ (hx a).continuous.aemeasurable) hb
    (volume_iUnion_range_eq_zero hE x (fun a ↦ (hx a).differentiable_one))
    g (fun a ↦ (hg a).integrableOn_Ioc) f (fun a u ↦ (hf a u).integrableOn_Ioc)
    (fun Ψ hΨ hK u ↦ gradient_identity_of_modes μ x (fun a ↦ (hx a).continuous)
      g (fun a ↦ f a u) hg (fun a ↦ hf a u)
      (fun a ↦ (hg a).integrableOn_Ioc) (fun a ↦ (hf a u).integrableOn_Ioc) u (H u) hΨ hK)
    χ hχ
  constructor
  · intro u
    have eq := hgrad.2 u
    simp only [f, μ, mul_assoc, integral_const_mul, ← Finset.mul_sum] at eq
    simpa only [intervalIntegral.integral_of_le hP.le, Complex.ofReal_mul] using
      (mul_eq_zero.mp eq).resolve_left (neg_ne_zero.mpr hq)
  · simpa only [g, μ, intervalIntegral.integral_of_le hP.le, Complex.ofReal_mul, mul_assoc]
      using hgrad.1
end

/-- Rescaling the ridge parameter expresses each mode as a spatial Fourier identity. -/
private theorem spectral_of_global {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P ρ : ℝ} (hP : 0 < P) (hρ : ρ ≠ 0)
    (x k : ι → ℝ → E) (e : ι → ℝ → ℝ) (hx : ∀ a, Continuous (x a))
    (hk : ∀ a, Continuous (k a)) (he : ∀ a, Continuous (e a)) {q : ℂ}
    (hq : q = -(2 * Real.pi * Complex.I) * (ρ : ℂ)) (u : E)
    (h : ∀ w, ∑ a, ∫ t in (0:ℝ)..P, Complex.exp (q * ((t - ⟪w,x a t⟫ : ℝ) : ℂ)) *
      ((⟪k a t - e a t • w,u⟫ : ℝ) : ℂ) = 0) :
    ∀ ξ : E, (∑ a, ∫ t in Set.Ioc (0:ℝ) P, (Complex.exp (q*t)*(e a t:ℝ)) *
      (Real.fourierChar (-⟪ξ,x a t⟫) : ℂ)) * (-(2*Real.pi*Complex.I)*(⟪ξ,u⟫:ℝ)) =
      ∑ a, ∫ t in Set.Ioc (0:ℝ) P, ((-q)*Complex.exp (q*t)*(⟪k a t,u⟫:ℝ)) *
        (Real.fourierChar (-⟪ξ,x a t⟫) : ℂ) := by
  intro ξ
  let w := (-ρ⁻¹) • ξ
  let C : ℂ := -(2 * Real.pi * Complex.I) * (⟪ξ, u⟫ : ℝ)
  let K (a : ι) (t : ℝ) : ℂ := Real.fourierChar (-⟪ξ, x a t⟫)
  let A (a : ι) (t : ℝ) := Complex.exp (q*t) * (e a t : ℂ) * K a t
  let B (a : ι) (t : ℝ) := (-q) * Complex.exp (q*t) * (⟪k a t,u⟫ : ℂ) * K a t
  let Z (a : ι) (t : ℝ) := Complex.exp (q * ((t - ⟪w,x a t⟫ : ℝ) : ℂ)) *
    ((⟪k a t - e a t • w,u⟫ : ℝ) : ℂ)
  have hA (a : ι) : Continuous (A a) := by dsimp [A, K]; fun_prop
  have hB (a : ι) : Continuous (B a) := by dsimp [B, K]; fun_prop
  have hw (v : E) : ⟪w, v⟫ = -ρ⁻¹ * ⟪ξ, v⟫ := real_inner_smul_left _ _ _
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  have hphase (a : ι) (t : ℝ) : Complex.exp (q * ((t - ⟪w,x a t⟫ : ℝ) : ℂ)) =
      Complex.exp (q*t) * K a t := by
    dsimp only [K]
    rw [Real.fourierChar_apply, ← Complex.exp_add, hw, hq]
    congr 1
    push_cast
    field_simp
    ring
  have hpoint (a : ι) (t : ℝ) : B a t - A a t * C = (-q) * Z a t := by
    dsimp only [Z, A, B, C]
    rw [hphase, inner_sub_left, real_inner_smul_left, hw, hq]
    push_cast
    field_simp
  have H := h w
  simp only [intervalIntegral.integral_of_le hP.le] at H
  change (∑ a, ∫ t in Set.Ioc (0:ℝ) P, A a t) * C = ∑ a, ∫ t in Set.Ioc (0:ℝ) P, B a t
  symm
  apply sub_eq_zero.mp
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ a, ∫ t in Set.Ioc (0:ℝ) P, (-q) * Z a t := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← integral_mul_const, ← integral_sub (hB a).integrableOn_Ioc
        ((hA a).integrableOn_Ioc.mul_const C)]
      simp only [hpoint]
    _ = (-q) * (∑ a, ∫ t in Set.Ioc (0:ℝ) P, Z a t) := by
      simp only [integral_const_mul, Finset.mul_sum]
    _ = 0 := by rw [show (∑ a, ∫ t in Set.Ioc (0:ℝ) P, Z a t) = 0 from H, mul_zero]

/-- Finite summation and Fourier uniqueness make every continuously tested atomic sum constant. -/
private theorem stationary_of_tested_coefficients {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : ℝ} (hP : 0 < P)
    (x : ι → ℝ → E) (hx : ∀ a, Continuous (x a)) (hxP : ∀ a, Function.Periodic (x a) P)
    (hdist : ∀ t : ℝ, ∀ a b : ι, a ≠ b → x a t ≠ x b t)
    (c : ι → ℝ → ℝ) (hc : ∀ a, Continuous (c a)) (hcP : ∀ a, Function.Periodic (c a) P)
    (h : ∀ (n : ℤ), n ≠ 0 → ∀ χ : E → ℝ, Continuous χ →
      ∑ a, ∫ t in (0 : ℝ)..P, Complex.exp (-(2 * Real.pi * Complex.I * n * t / P)) *
        ((c a t * χ (x a t) : ℝ) : ℂ) = 0)
    (a : ι) (t₁ : ℝ) (ha : c a t₁ ≠ 0) :
    ∃ b : ι, ∃ r s : ℝ, r < s ∧ ∀ t ∈ Set.Ioo r s, x b t = x a t₁ ∧ c b t = c a t₁ := by
  apply exists_interval_eq_of_sum_comp_const x hx hdist c hc _ ha
  intro χ hχ t s
  let F (t : ℝ) : ℝ := ∑ b, c b t * χ (x b t)
  have hF : Continuous F := continuous_finsetSum _ fun b _ ↦ (hc b).mul (hχ.comp (hx b))
  have hFP : Function.Periodic (fun t ↦ (F t : ℂ)) P := by
    intro t
    simp only [F, hcP _ t, hxP _ t]
  have hconst := eq_const_of_fourier_coeff_eq_zero hP (Complex.continuous_ofReal.comp hF) hFP
    (fun n hn ↦ by
      let K (t : ℝ) := Complex.exp (-(2 * Real.pi * Complex.I * n * t / P))
      have hK : Continuous K := by unfold K; fun_prop
      change (∫ t in (0 : ℝ)..P, K t * (F t : ℂ)) = 0
      simp only [F, Complex.ofReal_sum, Finset.mul_sum]
      rw [intervalIntegral.integral_finsetSum (f := fun b t ↦ K t * ((c b t * χ (x b t) : ℝ) : ℂ))
        (fun b _ ↦
        (hK.mul (Complex.continuous_ofReal.comp ((hc b).mul (hχ.comp (hx b))))).intervalIntegrable _ _)]
      exact h n hn χ hχ)
  exact Complex.ofReal_injective ((hconst t).trans (hconst s).symm)

/-- GL3.F. Let finitely many continuously differentiable `P`-periodic curves `x a` in a real
inner-product space of finite dimension at least two never meet, `k a`, `e a` be continuous and
`P`-periodic, and let the ridge integrals of GL3.1 vanish for every `w` of a nonempty open set and
every smooth `φ` of compact support. If `⟪k a t₁, u⟫ ≠ 0`, some curve `b` stays at `x a t₁` on a
nonempty open interval on which `⟪k b t, u⟫ = ⟪k a t₁, u⟫`; if `e a t₁ ≠ 0`, some curve `b` stays
at `x a t₁` on a nonempty open interval on which `e b t = e a t₁`. -/
theorem periodic_ridge_integrals_stationary {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : 2 ≤ Module.finrank ℝ E) {P : ℝ} (hP : 0 < P)
    (x : ι → ℝ → E) (hx : ∀ a, ContDiff ℝ 1 (x a)) (hxP : ∀ a, Function.Periodic (x a) P)
    (hdist : ∀ t : ℝ, ∀ a b : ι, a ≠ b → x a t ≠ x b t)
    (k : ι → ℝ → E) (hk : ∀ a, Continuous (k a)) (hkP : ∀ a, Function.Periodic (k a) P)
    (e : ι → ℝ → ℝ) (he : ∀ a, Continuous (e a)) (heP : ∀ a, Function.Periodic (e a) P)
    {W : Set E} (hW : IsOpen W) (hWne : W.Nonempty)
    (hridge : ∀ w ∈ W, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ a, ∫ t, φ (t - ⟪w, x a t⟫) • (k a t - e a t • w) = 0) :
    (∀ (a : ι) (t₁ : ℝ) (u : E), ⟪k a t₁, u⟫ ≠ 0 →
      ∃ b : ι, ∃ r s : ℝ, r < s ∧
        ∀ t ∈ Set.Ioo r s, x b t = x a t₁ ∧ ⟪k b t, u⟫ = ⟪k a t₁, u⟫) ∧
    (∀ (a : ι) (t₁ : ℝ), e a t₁ ≠ 0 →
      ∃ b : ι, ∃ r s : ℝ, r < s ∧ ∀ t ∈ Set.Ioo r s, x b t = x a t₁ ∧ e b t = e a t₁) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hxc a := (hx a).continuous
  have hz (n : ℤ) (hn : n ≠ 0) (χ : E → ℝ) (hχ : Continuous χ) :
      (∀ u : E, ∑ a, ∫ t in (0:ℝ)..P, Complex.exp (-(2 * Real.pi * Complex.I * n * t / P)) *
        ((⟪k a t,u⟫ * χ (x a t) : ℝ):ℂ) = 0) ∧
      (∑ a, ∫ t in (0:ℝ)..P, Complex.exp (-(2 * Real.pi * Complex.I * n * t / P)) *
        ((e a t * χ (x a t) : ℝ):ℂ) = 0) := by
    let rate : ℝ := n/P
    let q := -(2 * Real.pi * Complex.I) * (rate:ℂ)
    have hrate : rate ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hn) hP.ne'
    have hq : q ≠ 0 := by
      dsimp only [q]
      exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero))
        (Complex.ofReal_ne_zero.mpr hrate)
    have hexp (s : ℝ) : q * s = -(2 * Real.pi * Complex.I * n * s / P) := by
      dsimp [q,rate]
      push_cast
      ring
    have hall (u : E) := extend_ridge_modes hW hWne x k e hxc hk he P q u
      (fun w hw ↦ by
        simp only [hexp]
        exact period_coefficients_eq_zero_of_ridge_integrals hP x hxc hxP k hk hkP e he heP w
          (hridge w hw) n u)
    have H := weighted_modes_from_gradient hP hE x k e hx hk he hq
      (fun u ↦ spectral_of_global hP hrate x k e hxc hk he rfl u (hall u)) hχ
    simpa only [hexp] using H
  constructor
  · intro a t₁ u ha
    exact stationary_of_tested_coefficients hP x hxc hxP hdist (fun b t ↦ ⟪k b t,u⟫)
      (fun b ↦ (hk b).inner continuous_const) (fun b t ↦ congrArg (fun v ↦ ⟪v,u⟫) (hkP b t))
      (fun n hn χ hχ ↦ (hz n hn χ hχ).1 u) a t₁ ha
  · intro a t₁ ha
    exact stationary_of_tested_coefficients hP x hxc hxP hdist e he heP
      (fun n hn χ hχ ↦ (hz n hn χ hχ).2) a t₁ ha

end MathForCodex1

#print axioms MathForCodex1.period_coefficients_eq_zero_of_ridge_integrals
#print axioms MathForCodex1.integral_comp_eq_zero_of_fderiv_measure_of_null
#print axioms MathForCodex1.volume_iUnion_range_eq_zero
#print axioms MathForCodex1.eq_const_of_fourier_coeff_eq_zero
#print axioms MathForCodex1.exists_interval_eq_of_sum_comp_const
#print axioms MathForCodex1.periodic_ridge_integrals_stationary
