import Mathlib

/-!
# MATH-LIB-1, group GL1: first-order identities along curves, and their Fourier transforms

Pure mathematics: smooth functions of
compact support are dense in the continuously differentiable ones; a first-order functional
given by finite measures is determined by its values on the exponentials `e^{iℓ}`; the Fourier
transform of a finite measure carried by a bounded set is analytic on the dual; integrals along
finitely many curves of ridge functions `φ(t − ⟪w, x⟫)` vanish for an open set of `w` exactly
when a first-order identity holds.

**Where this file comes from.** This file is pure mathematics. It was proved by Codex from
statements frozen by the controller (`reviews\MATH_FOR_CODEX_1.md`, MATH-LIB-1, section 6: the
lemmas GL1.0, GL1.1, GL1.2, GL1.A and GL1.B), as the division of the work allows
(`CODEX_CLAUDE_DIVISION.md`, section 2). It was verified by the controller: every statement as
frozen (`theory_repo\tools\verify_codex_lean.py`), compiled by `lake env lean`, and resting on the
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). The Lean writer LEAN-W5 placed
it in the library on 4 December 2026 and changed no statement or proof; it added this paragraph
only. The namespace `MathForCodex1` is kept.
-/

open MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace MathForCodex1

section

open scoped Convolution Pointwise
open ContinuousLinearMap

private theorem uniform_bump_approx {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
    [μ.IsAddHaarMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : V → F} (hg : Continuous g) (hgs : HasCompactSupport g)
    (b : ℕ → ContDiffBump (0 : V)) (hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0)) :
    TendstoUniformly (fun n => (b n).normed μ ⋆[lsmul ℝ ℝ, μ] g) g atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp
    (hgs.uniformContinuous_of_continuous hg) (ε / 2) (half_pos hε)
  filter_upwards [hb.eventually (gt_mem_nhds hδ)] with n hn
  intro x
  rw [dist_comm]
  apply lt_of_le_of_lt ((b n).dist_normed_convolution_le hg.aestronglyMeasurable ?_) (half_lt_self hε)
  intro y hy
  exact (hu (lt_trans hy hn)).le

/-- GL1.0. On a finite-dimensional real normed space, every continuously differentiable function
of compact support is the limit of smooth functions supported in one compact set, uniformly
together with the derivative. -/
theorem exists_smooth_tendsto_contDiff_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Ψ : V → ℝ} (hΨ : ContDiff ℝ 1 Ψ) (hΨs : HasCompactSupport Ψ) :
    ∃ K : Set V, IsCompact K ∧ ∃ Ψn : ℕ → V → ℝ, (∀ n, ContDiff ℝ ∞ (Ψn n)) ∧
      (∀ n, tsupport (Ψn n) ⊆ K) ∧ TendstoUniformly Ψn Ψ atTop ∧
      TendstoUniformly (fun n => fderiv ℝ (Ψn n)) (fderiv ℝ Ψ) atTop := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let μ : Measure V := Measure.addHaar
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let b (n : ℕ) : ContDiffBump (0 : V) := ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let K := Metric.closedBall (0 : V) 1 + tsupport Ψ
  have hK : IsCompact K := (isCompact_closedBall _ _).add hΨs
  let Ψn (n : ℕ) := (b n).normed μ ⋆[lsmul ℝ ℝ, μ] Ψ
  refine ⟨K, hK, Ψn, fun n => ?_, fun n => ?_, uniform_bump_approx hΨ.continuous hΨs b hb, ?_⟩
  · exact (b n).hasCompactSupport_normed.contDiff_convolution_left _ (b n).contDiff_normed
      hΨ.continuous.locallyIntegrable
  · apply closure_minimal _ hK.isClosed
    apply (support_convolution_subset _).trans
    apply Set.add_subset_add _ (subset_tsupport Ψ)
    rw [(b n).support_normed_eq]
    apply Metric.ball_subset_closedBall.trans
    apply Metric.closedBall_subset_closedBall
    change 1 / (n + 1 : ℝ) ≤ 1
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  · have heq (n : ℕ) : fderiv ℝ (Ψn n) = (b n).normed μ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ Ψ := by
      funext x
      exact (hΨs.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
        (b n).continuous_normed.locallyIntegrable hΨ x).fderiv
    simpa only [heq] using uniform_bump_approx (μ := μ) (hΨ.continuous_fderiv one_ne_zero)
      (hΨs.fderiv ℝ) b hb

end

section

open MeasureTheory.Measure
open scoped FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private def GLfrequency (ξ : E) : E →L[ℝ] ℝ := (-2 * Real.pi) • innerSL ℝ ξ
private def GLwave (ξ x : E) : ℂ := Complex.exp (Complex.I * (GLfrequency ξ x : ℂ))
private lemma GLwave_norm (ξ x : E) : ‖GLwave ξ x‖ = 1 := by simp [GLwave, Complex.norm_exp]
private lemma GLwave_cont : Continuous (fun p : E × E => GLwave p.1 p.2) := by
  simp only [GLwave, GLfrequency, smul_apply, smul_eq_mul, innerSL_apply_apply]
  fun_prop
private lemma GLfreq_cont : Continuous (fun p : E × E => (GLfrequency p.1 p.2 : ℂ)) := by
  simp only [GLfrequency, smul_apply, smul_eq_mul, innerSL_apply_apply]
  fun_prop
private lemma GLfreq_bound (ξ c : E) : ‖(GLfrequency ξ c : ℂ)‖ ≤ (2 * Real.pi * ‖ξ‖) * ‖c‖ := by
  simp only [GLfrequency, smul_apply, smul_eq_mul, innerSL_apply_apply,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
    abs_of_pos (show 0 < (2:ℝ) by norm_num)]
  rw [mul_assoc]
  nlinarith [abs_real_inner_le_norm ξ c, Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (abs_real_inner_le_norm ξ c))]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
private lemma GLfourier_rep (g : SchwartzMap E ℂ) (x : E) :
    𝓕 (g : E → ℂ) x = ∫ ξ, g ξ * GLwave ξ x := by
  rw [Real.fourier_eq']
  congr 1
  ext ξ
  simp only [GLwave, GLfrequency, smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring_nf
private lemma GLderiv_rep (g : SchwartzMap E ℂ) (x v : E) :
    fderiv ℝ (𝓕 (g : E → ℂ)) x v =
      ∫ ξ, g ξ * (Complex.I * (GLfrequency ξ v : ℂ)) * GLwave ξ x := by
  have hm : Integrable (fun ξ => ‖ξ‖ * ‖g ξ‖) := by simpa using g.integrable_pow_mul volume 1
  have hi : Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) (g : E → ℂ)) := by
    refine (hm.const_mul (2 * Real.pi * ‖innerSL ℝ (E := E)‖)).mono' g.integrable.1.fourierSMulRight ?_
    filter_upwards with ξ
    exact (VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) (g : E → ℂ) ξ).trans_eq (by ring)
  rw [Real.fderiv_fourier g.integrable hm, Real.fourier_continuousLinearMap_apply hi, Real.fourier_eq']
  congr 1
  ext ξ
  simp only [GLwave, GLfrequency, smul_apply, smul_eq_mul, innerSL_apply_apply,
    VectorFourier.fourierSMulRight_apply, Complex.real_smul]
  push_cast
  ring_nf
  rw [innerSL_apply_apply ℝ ξ v]
  ring

private lemma GLpair_schwartz {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (y : ι → α → E) (hy : ∀ a, AEStronglyMeasurable (y a) μ)
    (h₀ h₁ : ι → α → ℂ) (hh₀ : ∀ a, Integrable (h₀ a) μ) (hh₁ : ∀ a, Integrable (h₁ a) μ)
    (c : ι → α → E) (hc : ∀ a, AEStronglyMeasurable (c a) μ)
    (hcb : ∃ M, ∀ a, ∀ᵐ s ∂μ, ‖c a s‖ ≤ M)
    (hFT : ∀ ℓ : E →L[ℝ] ℝ, ∑ a, ∫ s, (h₀ a s + Complex.I * h₁ a s * (ℓ (c a s) : ℂ)) *
      Complex.exp (Complex.I * (ℓ (y a s) : ℂ)) ∂μ = 0)
    (g : SchwartzMap E ℂ) :
    ∑ a, ∫ s, (h₀ a s * 𝓕 (g : E → ℂ) (y a s) +
      h₁ a s * fderiv ℝ (𝓕 (g : E → ℂ)) (y a s) (c a s)) ∂μ = 0 := by
  classical
  obtain ⟨M, hM⟩ := hcb
  let F₀ (a : ι) (p : α × E) := h₀ a p.1 * (g p.2 * GLwave p.2 (y a p.1))
  let F₁ (a : ι) (p : α × E) := h₁ a p.1 * (g p.2 * (Complex.I * (GLfrequency p.2 (c a p.1) : ℂ)) * GLwave p.2 (y a p.1))
  let F (a : ι) (p : α × E) := F₀ a p + F₁ a p
  have hid : AEStronglyMeasurable (fun p : α × E => p.2) (μ.prod volume) :=
    (aestronglyMeasurable_id (μ := (volume : Measure E))).comp_snd
  have hW (a : ι) : AEStronglyMeasurable (fun p : α × E => GLwave p.2 (y a p.1)) (μ.prod volume) :=
    (GLwave_cont (E := E)).comp_aestronglyMeasurable (f := fun p : α × E => (p.2, y a p.1)) (hid.prodMk (hy a).comp_fst)
  have i₀ (a : ι) : Integrable (F₀ a) (μ.prod volume) := by
    apply ((hh₀ a).norm.mul_prod g.integrable.norm).mono'
    · exact (hh₀ a).1.comp_fst.mul (g.integrable.1.comp_snd.mul (hW a))
    · filter_upwards with p
      simp [F₀, GLwave_norm]
  have hm : Integrable (fun ξ => ‖ξ‖ * ‖g ξ‖) := by simpa using g.integrable_pow_mul volume 1
  have i₁ (a : ι) : Integrable (F₁ a) (μ.prod volume) := by
    have hq : AEStronglyMeasurable (fun p : α × E => (GLfrequency p.2 (c a p.1) : ℂ)) (μ.prod volume) :=
      (GLfreq_cont (E := E)).comp_aestronglyMeasurable (f := fun p : α × E => (p.2, c a p.1)) (hid.prodMk (hc a).comp_fst)
    apply (((hh₁ a).norm.mul_prod hm).const_mul (2 * Real.pi * M)).mono'
    · exact (hh₁ a).1.comp_fst.mul ((g.integrable.1.comp_snd.mul (aestronglyMeasurable_const.mul hq)).mul (hW a))
    · filter_upwards [quasiMeasurePreserving_fst.ae (hM a)] with p hp
      simp only [F₁, norm_mul, Complex.norm_I, one_mul, GLwave_norm, mul_one]
      calc
        _ ≤ ‖h₁ a p.1‖ * (‖g p.2‖ * ((2 * Real.pi * ‖p.2‖) * M)) := by
          gcongr
          exact (GLfreq_bound _ _).trans (mul_le_mul_of_nonneg_left hp (by positivity))
        _ = _ := by ring
  have hi (a : ι) : Integrable (F a) (μ.prod volume) := (i₀ a).add (i₁ a)
  calc
    _ = ∑ a, ∫ s, ∫ ξ, F a (s, ξ) ∂volume ∂μ := by
      apply Finset.sum_congr rfl
      intro a _
      apply integral_congr_ae
      filter_upwards [(i₀ a).prod_right_ae, (i₁ a).prod_right_ae] with s hs₀ hs₁
      rw [GLfourier_rep, GLderiv_rep, show (fun ξ => F a (s, ξ)) =
        (fun ξ => F₀ a (s, ξ) + F₁ a (s, ξ)) from rfl, integral_add hs₀ hs₁]
      simp only [F₀, F₁, integral_const_mul]
    _ = ∑ a, ∫ ξ, ∫ s, F a (s, ξ) ∂μ ∂volume :=
      Finset.sum_congr rfl fun a _ => integral_integral_swap (hi a)
    _ = ∫ ξ, ∑ a, ∫ s, F a (s, ξ) ∂μ := (integral_finsetSum _ fun a _ => (hi a).integral_prod_right).symm
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with ξ
      have he (a : ι) : (∫ s, F a (s, ξ) ∂μ) = g ξ * ∫ s,
          (h₀ a s + Complex.I * h₁ a s * (GLfrequency ξ (c a s) : ℂ)) * GLwave ξ (y a s) ∂μ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with s
        dsimp [F, F₀, F₁]
        ring
      simp_rw [he]
      rw [← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (hFT (GLfrequency ξ))

private lemma GLpair_smooth_inner {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (y : ι → α → E) (hy : ∀ a, AEStronglyMeasurable (y a) μ)
    (h₀ h₁ : ι → α → ℂ) (hh₀ : ∀ a, Integrable (h₀ a) μ) (hh₁ : ∀ a, Integrable (h₁ a) μ)
    (c : ι → α → E) (hc : ∀ a, AEStronglyMeasurable (c a) μ)
    (hcb : ∃ M, ∀ a, ∀ᵐ s ∂μ, ‖c a s‖ ≤ M)
    (hFT : ∀ ℓ : E →L[ℝ] ℝ, ∑ a, ∫ s, (h₀ a s + Complex.I * h₁ a s * (ℓ (c a s) : ℂ)) *
      Complex.exp (Complex.I * (ℓ (y a s) : ℂ)) ∂μ = 0)
    (Ψ : E → ℝ) (hs : ContDiff ℝ ∞ Ψ) (hk : HasCompactSupport Ψ) :
    ∑ a, ∫ s, (h₀ a s * (Ψ (y a s) : ℂ) + h₁ a s * (fderiv ℝ Ψ (y a s) (c a s) : ℂ)) ∂μ = 0 := by
  let ψ : SchwartzMap E ℂ := (hk.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hs)
  let g : SchwartzMap E ℂ := 𝓕⁻ ψ
  have hg : 𝓕 (g : E → ℂ) = fun x => (Ψ x : ℂ) := by
    rw [← SchwartzMap.fourier_coe]
    simp only [g, FourierTransform.fourier_fourierInv_eq]
    rfl
  have hd (x v : E) : fderiv ℝ (fun x => (Ψ x : ℂ)) x v = (fderiv ℝ Ψ x v : ℂ) :=
    DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x ((hs.differentiable (by simp) x).hasFDerivAt)).fderiv v
  simpa only [hg, hd] using GLpair_schwartz μ y hy h₀ h₁ hh₀ hh₁ c hc hcb hFT g

end

/-- GL1.1 (uniqueness of the Fourier transform, first order). Let `μ` be a finite measure,
`y a` measurable maps into a finite-dimensional real normed space `V`, `h₀ a`, `h₁ a`
integrable complex coefficients and `c a` measurable maps into `V`, bounded almost everywhere.
If for every continuous linear form `ℓ`,
`∑_a ∫ (h₀ a + i h₁ a ℓ(c a)) e^{iℓ(y a)} dμ = 0`,
then `∑_a ∫ (h₀ a Ψ(y a) + h₁ a DΨ(y a)(c a)) dμ = 0` for every continuously differentiable `Ψ`
of compact support. -/
theorem integral_fderiv_eq_zero_of_fourier_eq_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (y : ι → α → V) (hy : ∀ a, AEStronglyMeasurable (y a) μ)
    (h₀ h₁ : ι → α → ℂ) (hh₀ : ∀ a, Integrable (h₀ a) μ) (hh₁ : ∀ a, Integrable (h₁ a) μ)
    (c : ι → α → V) (hc : ∀ a, AEStronglyMeasurable (c a) μ)
    (hcb : ∃ M, ∀ a, ∀ᵐ s ∂μ, ‖c a s‖ ≤ M)
    (hFT : ∀ ℓ : V →L[ℝ] ℝ, ∑ a, ∫ s, (h₀ a s + Complex.I * h₁ a s * (ℓ (c a s) : ℂ)) *
      Complex.exp (Complex.I * (ℓ (y a s) : ℂ)) ∂μ = 0) :
    ∀ Ψ : V → ℝ, ContDiff ℝ 1 Ψ → HasCompactSupport Ψ →
      ∑ a, ∫ s, (h₀ a s * (Ψ (y a s) : ℂ) + h₁ a s * (fderiv ℝ Ψ (y a s) (c a s) : ℂ)) ∂μ = 0 := by
  have hSmooth (Ψ : V → ℝ) (hs : ContDiff ℝ ∞ Ψ) (hk : HasCompactSupport Ψ) :
      ∑ a, ∫ s, (h₀ a s * (Ψ (y a s) : ℂ) +
        h₁ a s * (fderiv ℝ Ψ (y a s) (c a s) : ℂ)) ∂μ = 0 := by
    let U := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
    let e : V ≃L[ℝ] U := ContinuousLinearEquiv.ofFinrankEq (by simp [U])
    have hc' : ∃ M, ∀ a, ∀ᵐ s ∂μ, ‖e (c a s)‖ ≤ M := by
      obtain ⟨M, hM⟩ := hcb
      refine ⟨‖e.toContinuousLinearMap‖ * M, fun a => ?_⟩
      filter_upwards [hM a] with s hs
      exact (e.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
    have hd (x v : V) : fderiv ℝ (Ψ ∘ e.symm) (e x) (e v) = fderiv ℝ Ψ x v := by
      rw [fderiv_comp (e x) (hs.differentiable (by simp) _) e.symm.differentiableAt,
        e.symm.hasFDerivAt.fderiv]
      simp
    simpa only [Function.comp_apply, e.symm_apply_apply, hd] using
      GLpair_smooth_inner μ (fun a s => e (y a s)) (fun a => e.continuous.comp_aestronglyMeasurable (hy a))
        h₀ h₁ hh₀ hh₁ (fun a s => e (c a s)) (fun a => e.continuous.comp_aestronglyMeasurable (hc a))
        hc' (fun ℓ => hFT (ℓ.comp e.toContinuousLinearMap)) (Ψ ∘ e.symm)
        (hs.comp e.symm.contDiff) (hk.comp_homeomorph e.symm.toHomeomorph)
  intro Ψ hΨ hΨs
  obtain ⟨K, hK, F, hF, hFK, hu, hdu⟩ := exists_smooth_tendsto_contDiff_one hΨ hΨs
  obtain ⟨M, hM⟩ := hcb
  obtain ⟨B, hB⟩ := hΨ.continuous.bounded_above_of_compact_support hΨs
  obtain ⟨D, hD⟩ := (hΨ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hΨs.fderiv (𝕜 := ℝ))
  have haB : ∀ᶠ n in atTop, ∀ x, ‖F n x‖ ≤ B + 1 := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hu 1 zero_lt_one] with n hn x
    exact (norm_le_norm_add_norm_sub (Ψ x) (F n x)).trans
      (add_le_add (hB x) (by simpa [dist_eq_norm] using (hn x).le))
  have haD : ∀ᶠ n in atTop, ∀ x, ‖fderiv ℝ (F n) x‖ ≤ D + 1 := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hdu 1 zero_lt_one] with n hn x
    exact (norm_le_norm_add_norm_sub (fderiv ℝ Ψ x) (fderiv ℝ (F n) x)).trans
      (add_le_add (hD x) (by simpa [dist_eq_norm] using (hn x).le))
  let L (a : ι) (f : V → ℝ) (s : α) : ℂ :=
    h₀ a s * (f (y a s) : ℂ) + h₁ a s * (fderiv ℝ f (y a s) (c a s) : ℂ)
  have hlim (a : ι) : Tendsto (fun n => ∫ s, L a (F n) s ∂μ) atTop (𝓝 (∫ s, L a Ψ s ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun s => ‖h₀ a s‖ * (B + 1) + ‖h₁ a s‖ * ((D + 1) * M))
    · apply Eventually.of_forall
      intro n
      have hv := ((hF n).continuous.comp_aestronglyMeasurable (hy a))
      have hpair := (((hF n).continuous_fderiv (by simp)).comp_aestronglyMeasurable (hy a)).prodMk (hc a)
      have heval : Continuous (fun q : (V →L[ℝ] ℝ) × V => q.1 q.2) := by fun_prop
      exact ((hh₀ a).1.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hv)).add
        ((hh₁ a).1.mul ((Complex.continuous_ofReal.comp heval).comp_aestronglyMeasurable hpair))
    · filter_upwards [haB, haD] with n hn hn'
      filter_upwards [hM a] with s hs
      apply (norm_add_le _ _).trans
      simp only [norm_mul, Complex.norm_real]
      apply add_le_add (mul_le_mul_of_nonneg_left (hn _) (norm_nonneg _))
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact ((fderiv ℝ (F n) (y a s)).le_opNorm (c a s)).trans
        (mul_le_mul (hn' _) hs (norm_nonneg _) ((norm_nonneg _).trans (hn' (y a s))))
    · exact ((hh₀ a).norm.mul_const _).add ((hh₁ a).norm.mul_const _)
    · apply Eventually.of_forall
      intro s
      have heval := ((ContinuousLinearMap.apply ℝ ℝ (c a s)).continuous.tendsto _).comp
        (hdu.tendsto_at (y a s))
      exact (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
        (hu.tendsto_at (y a s)))).add
          (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp heval))
  have hzero (n : ℕ) : ∑ a, ∫ s, L a (F n) s ∂μ = 0 :=
    hSmooth (F n) (hF n) (hK.of_isClosed_subset (isClosed_tsupport _) (hFK n))
  have ht := tendsto_finsetSum Finset.univ fun a _ => hlim a
  exact tendsto_nhds_unique ht ((tendsto_const_nhds (x := (0 : ℂ))).congr (fun n => (hzero n).symm))

/-- GL1.2. For a finite measure `μ`, an integrable complex coefficient `g` and a measurable map `y`
into a real normed space, bounded almost everywhere, `ℓ ↦ ∫ g e^{iℓ(y)} dμ` is analytic at every
continuous linear form `ℓ`. -/
theorem analyticOnNhd_integral_mul_cexp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (y : α → V)
    (hy : AEStronglyMeasurable y μ) (hyb : ∃ R, ∀ᵐ s ∂μ, ‖y s‖ ≤ R) (g : α → ℂ)
    (hg : Integrable g μ) :
    AnalyticOnNhd ℝ
      (fun ℓ : V →L[ℝ] ℝ => ∫ s, g s * Complex.exp (Complex.I * (ℓ (y s) : ℂ)) ∂μ)
      Set.univ := by
  obtain ⟨R, hR⟩ := hyb
  let K := max 1 R
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let p (x : V) : V := (K / max K ‖x‖) • x
  have hden (x : V) : 0 < max K ‖x‖ := hK.trans_le (le_max_left _ _)
  have hp : Continuous p :=
    (continuous_const.div (continuous_const.max continuous_norm) (fun x => (hden x).ne')).smul
      continuous_id
  have hpb (x : V) : ‖p x‖ ≤ K := by
    rw [show ‖p x‖ = |K / max K ‖x‖| * ‖x‖ by exact norm_smul _ _, abs_of_pos (div_pos hK (hden x))]
    calc
      _ ≤ (K / max K ‖x‖) * max K ‖x‖ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (div_pos hK (hden x)).le
      _ = K := div_mul_cancel₀ _ (hden x).ne'
  have hpy : ∀ᵐ s ∂μ, p (y s) = y s := by
    filter_upwards [hR] with s hs
    have hsK : ‖y s‖ ≤ K := hs.trans (le_max_right 1 R)
    simp [p, max_eq_left hsK, hK.ne']
  let v (ℓ : V →L[ℝ] ℝ) (x : V) : ℂ := Complex.I * (ℓ (p x) : ℂ)
  have hv (ℓ : V →L[ℝ] ℝ) (x : V) : ‖v ℓ x‖ ≤ K * ‖ℓ‖ := by
    simpa [v, norm_mul, mul_comm K] using ℓ.le_opNorm_of_le (hpb x)
  let A₀ : (V →L[ℝ] ℝ) →ₗ[ℝ] BoundedContinuousFunction V ℂ :=
    { toFun := fun ℓ => BoundedContinuousFunction.ofNormedAddCommGroup (v ℓ)
        (continuous_const.mul (Complex.continuous_ofReal.comp (ℓ.continuous.comp hp))) _ (hv ℓ)
      map_add' := by
        intro a b
        ext x
        change Complex.I * (((a+b) (p x) : ℝ) : ℂ) =
          Complex.I * (a (p x) : ℂ) + Complex.I * (b (p x) : ℂ)
        simp [mul_add]
      map_smul' := by
        intro c a
        ext x
        change Complex.I * (((c • a) (p x) : ℝ) : ℂ) = c • (Complex.I * (a (p x) : ℂ))
        simp [Complex.real_smul, mul_left_comm] }
  let A := A₀.mkContinuous K (fun ℓ => BoundedContinuousFunction.norm_le_of_nonempty.mpr (hv ℓ))
  have hint (f : BoundedContinuousFunction V ℂ) : Integrable (fun s => g s * f (y s)) μ :=
    hg.mul_bdd (f.continuous.comp_aestronglyMeasurable hy)
      (Eventually.of_forall (fun s => f.norm_coe_le_norm (y s)))
  let T₀ : BoundedContinuousFunction V ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun f => ∫ s, g s * f (y s) ∂μ
      map_add' := by
        intro a b
        change (∫ s, g s * (a (y s) + b (y s)) ∂μ) = _
        simp only [mul_add, integral_add (hint a) (hint b)]
      map_smul' := by
        intro c a
        change (∫ s, g s * (c • a (y s)) ∂μ) = c • ∫ s, g s * a (y s) ∂μ
        simp only [Complex.real_smul, mul_left_comm (g _) (c : ℂ), integral_const_mul] }
  let T := T₀.mkContinuous (∫ s, ‖g s‖ ∂μ) (by
    intro f
    change ‖∫ s, g s * f (y s) ∂μ‖ ≤ _
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le (hg.norm.mul_const ‖f‖)
    exact Eventually.of_forall fun s => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _))
  have eval_exp (f : BoundedContinuousFunction V ℂ) (x : V) :
      (NormedSpace.exp f) x = Complex.exp (f x) := by
    let ev : BoundedContinuousFunction V ℂ →+* ℂ :=
      { toFun := fun b => b x
        map_one' := rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl }
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.map_exp ev (BoundedContinuousFunction.evalCLM ℝ x).continuous _
  intro ℓ _
  have ha := ((T.analyticAt (NormedSpace.exp (A ℓ))).comp
    (NormedSpace.exp_analytic (𝕂 := ℝ) (A ℓ))).comp (A.analyticAt ℓ)
  apply ha.congr
  apply Eventually.of_forall
  intro z
  change (∫ s, g s * (NormedSpace.exp (A z)) (y s) ∂μ) = _
  apply integral_congr_ae
  filter_upwards [hpy] with s hs
  rw [eval_exp]
  change g s * Complex.exp (Complex.I * (z (p (y s)) : ℂ)) = _
  rw [hs]

private theorem exists_common_time_support {ι E : Type*} [Finite ι] [NormedAddCommGroup E]
    {k : ι → ℝ → E} {e : ι → ℝ → ℝ} (hk : ∀ a, HasCompactSupport (k a))
    (he : ∀ a, HasCompactSupport (e a)) :
    ∃ S : Set ℝ, IsCompact S ∧ ∀ a t, t ∉ S → k a t = 0 ∧ e a t = 0 := by
  refine ⟨⋃ a, tsupport (k a) ∪ tsupport (e a), isCompact_iUnion (fun a => (hk a).union (he a)), ?_⟩
  intro a t ht
  have h := fun h => ht (Set.mem_iUnion.mpr ⟨a, h⟩)
  exact ⟨image_eq_zero_of_notMem_tsupport (fun ht => h (Or.inl ht)),
    image_eq_zero_of_notMem_tsupport (fun ht => h (Or.inr ht))⟩

private theorem exists_common_bump {ι F : Type*} [Finite ι] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {S : Set ℝ} (hS : IsCompact S)
    (g : ι → ℝ → F) (hg : ∀ a, Continuous (g a)) :
    ∃ b : ContDiffBump (0 : F), ∀ a t, t ∈ S → (b : F → ℝ) =ᶠ[𝓝 (g a t)] 1 := by
  have hK := isCompact_iUnion fun a => hS.image (hg a)
  obtain ⟨r, hr, hsub⟩ := hK.isBounded.subset_ball_lt 0 0
  let b : ContDiffBump (0 : F) := ⟨r, r + 1, hr, by linarith⟩
  exact ⟨b, fun a t ht => b.eventuallyEq_one_of_mem_ball (hsub (Set.mem_iUnion.mpr
    ⟨a, Set.mem_image_of_mem _ ht⟩))⟩

private theorem ridge_inner_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {x k : ι → ℝ → E} {e : ι → ℝ → ℝ}
    (hx : ∀ a, Continuous (x a)) (hk : ∀ a, Continuous (k a)) (he : ∀ a, Continuous (e a))
    {S : Set ℝ} (hS : IsCompact S) (hout : ∀ a t, t ∉ S → k a t = 0 ∧ e a t = 0)
    (w u : E) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ⟪∑ a, ∫ t, φ (t - ⟪w, x a t⟫) • (k a t - e a t • w), u⟫ =
      ∑ a, ∫ t, (⟪k a t, u⟫ - e a t * ⟪w, u⟫) * φ (t - ⟪w, x a t⟫) := by
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro a _
  let f (t : ℝ) := φ (t - ⟪w, x a t⟫) • (k a t - e a t • w)
  have hf : Integrable f := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hφ.comp (continuous_id.sub (continuous_const.inner (hx a)))).smul
        ((hk a).sub ((he a).smul continuous_const))
    · apply HasCompactSupport.intro hS
      intro t ht
      simp [f, (hout a t ht).1, (hout a t ht).2]
  rw [real_inner_comm, ← integral_inner hf u]
  apply integral_congr_ae
  filter_upwards with t
  simp [f, real_inner_smul_right, inner_sub_right, real_inner_comm u, mul_comm]

private theorem ridge_wave {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {x k : ι → ℝ → E} {e : ι → ℝ → ℝ}
    (hx : ∀ a, Continuous (x a)) (hk : ∀ a, Continuous (k a)) (he : ∀ a, Continuous (e a))
    {S : Set ℝ} (hS : IsCompact S) (hout : ∀ a t, t ∉ S → k a t = 0 ∧ e a t = 0)
    (w u : E) (τ : ℝ)
    (hr : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ a, ∫ t, φ (t - ⟪w, x a t⟫) • (k a t - e a t • w) = 0) :
    ∑ a, ∫ t in S, ((⟪k a t, u⟫ - e a t * ⟪w, u⟫ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((τ * (t - ⟪w, x a t⟫) : ℝ) : ℂ)) = 0 := by
  let r (a : ι) (t : ℝ) := t - ⟪w, x a t⟫
  let d (a : ι) (t : ℝ) := ⟪k a t, u⟫ - e a t * ⟪w, u⟫
  have hrc (a : ι) : Continuous (r a) := continuous_id.sub (continuous_const.inner (hx a))
  obtain ⟨b, hb⟩ := exists_common_bump hS r hrc
  have htest (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
      ∑ a, ∫ t in S, d a t * φ (r a t) = 0 := by
    let ψ := (b : ℝ → ℝ) * φ
    have hz := ridge_inner_sum hx hk he hS hout w u (b.continuous.mul hφ.continuous)
    rw [hr ψ (b.contDiff.mul hφ) b.hasCompactSupport.mul_right, inner_zero_left] at hz
    refine Eq.trans ?_ hz.symm
    apply Finset.sum_congr rfl
    intro a _
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by simp [d, (hout a t ht).1,
      (hout a t ht).2])]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ S
    · change d a t * _ = d a t * (b (r a t) * _)
      rw [show b (r a t) = 1 from (hb a t ht).eq_of_nhds, one_mul]
    · simp [d, (hout a t ht).1, (hout a t ht).2]
  let f (a : ι) (t : ℝ) := (d a t : ℂ) * Complex.exp (Complex.I * ((τ * r a t : ℝ) : ℂ))
  have hf (a : ι) : IntegrableOn (f a) S := by
    apply ContinuousOn.integrableOn_compact hS
    dsimp [f, d, r]
    fun_prop
  change ∑ a, ∫ t in S, f a t = 0
  apply Complex.ext
  · rw [Complex.re_sum, Complex.zero_re]
    change ∑ a, RCLike.re (∫ t in S, f a t) = 0
    simp_rw [← integral_re (hf _)]
    simpa only [f, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re] using
      (htest (fun z => Real.cos (τ * z)) (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  · rw [Complex.im_sum, Complex.zero_im]
    change ∑ a, RCLike.im (∫ t in S, f a t) = 0
    simp_rw [← integral_im (hf _)]
    simpa only [f, RCLike.im_to_complex, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_im] using
      (htest (fun z => Real.sin (τ * z)) (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

private def ridgeLinearForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : E) : (ℝ × E) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ E - (innerSL ℝ w).comp (ContinuousLinearMap.snd ℝ ℝ E)

private theorem ridge_analytic_continuation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {W : Set E} (hW : IsOpen W) (hWne : W.Nonempty)
    {G : ((ℝ × E) →L[ℝ] ℝ) → ℂ} (hG : AnalyticOnNhd ℝ G Set.univ)
    (hcone : ∀ w ∈ W, ∀ τ : ℝ, G (τ • ridgeLinearForm w) = 0) :
    ∀ l, G l = 0 := by
  obtain ⟨w₀, hw₀⟩ := hWne
  let l₀ := ridgeLinearForm w₀
  let τ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))
  let P := ((ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ E))
  let w (l : (ℝ × E) →L[ℝ] ℝ) := (-(τ l)⁻¹) • (InnerProductSpace.toDual ℝ E).symm (P l)
  have ht₀ : τ l₀ = 1 := by simp [τ, l₀, ridgeLinearForm]
  have hP (l : (ℝ × E) →L[ℝ] ℝ) (v : E) :
      ⟪(InnerProductSpace.toDual ℝ E).symm (P l), v⟫ = l (0, v) := by
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have hw₁ : w l₀ = w₀ := by
    apply (InnerProductSpace.toDual ℝ E).injective
    ext v
    change ⟪w l₀, v⟫ = ⟪w₀, v⟫
    change ⟪(-(τ l₀)⁻¹) • _, v⟫ = _
    rw [real_inner_smul_left, hP, ht₀]
    simp [l₀, ridgeLinearForm]
  have ht : τ l₀ ≠ 0 := by simp [ht₀]
  have hw : ContinuousAt w l₀ :=
    ((τ.continuous.continuousAt.inv₀ ht).neg).smul
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp P.continuous).continuousAt
  have hloc : G =ᶠ[𝓝 l₀] 0 := by
    filter_upwards [τ.continuous.continuousAt.eventually_ne ht,
      hw (hW.mem_nhds (hw₁.symm ▸ hw₀))] with l hl hwl
    have rep : l = τ l • ridgeLinearForm (w l) := by
      apply ContinuousLinearMap.ext
      rintro ⟨t,v⟩
      have hz : l (t,v) = t * τ l + l (0,v) := by
        dsimp [τ]
        calc
          l (t,v) = l (t • (1,(0:E)) + (0,v)) := by simp
          _ = _ := by rw [map_add, map_smul]; rfl
      change l (t,v) = τ l * (t - ⟪w l, v⟫)
      rw [hz]
      simp only [w, real_inner_smul_left, hP]
      field_simp
      ring
    exact rep ▸ hcone (w l) hwl (τ l)
  exact fun l => hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ l₀) hloc (Set.mem_univ l)

/-- GL1.A. Let `x a` be finitely many continuous curves in a finite-dimensional real
inner-product space `E`, and `k a : ℝ → E`, `e a : ℝ → ℝ` continuous of compact support. If for
every `w` in a nonempty open set and every smooth `φ` of compact support
`∑_a ∫ φ(t − ⟪w, x a t⟫) (k a t − e a t w) dt = 0`, then for every continuously differentiable
`Ψ` of compact support on `ℝ × E` and every `u`
`∑_a ∫ (∂_tΨ(t, x a t) ⟪k a t, u⟫ + e a t ∂_uΨ(t, x a t)) dt = 0`. -/
theorem integral_fderiv_eq_zero_of_ridge_integrals_on_open {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (x : ι → ℝ → E) (hx : ∀ a, Continuous (x a))
    (k : ι → ℝ → E) (hk : ∀ a, Continuous (k a)) (hks : ∀ a, HasCompactSupport (k a))
    (e : ι → ℝ → ℝ) (he : ∀ a, Continuous (e a)) (hes : ∀ a, HasCompactSupport (e a))
    {W : Set E} (hW : IsOpen W) (hWne : W.Nonempty)
    (hridge : ∀ w ∈ W, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ a, ∫ t, φ (t - ⟪w, x a t⟫) • (k a t - e a t • w) = 0) :
    ∀ Ψ : ℝ × E → ℝ, ContDiff ℝ 1 Ψ → HasCompactSupport Ψ → ∀ u : E,
      ∑ a, ∫ t, (fderiv ℝ Ψ (t, x a t) (1, 0) * ⟪k a t, u⟫ +
        e a t * fderiv ℝ Ψ (t, x a t) (0, u)) = 0 := by
  classical
  intro Ψ hΨ hΨs u
  obtain ⟨S, hS, hout⟩ := exists_common_time_support hks hes
  have hWave (w : E) (hw : w ∈ W) (τ : ℝ) :=
    ridge_wave hx hk he hS hout w u τ (hridge w hw)
  let μ := (volume : Measure ℝ).restrict S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  let y (a : ι) (t : ℝ) := (t, x a t)
  let A (a : ι) (t : ℝ) := ⟪k a t, u⟫
  let c (a : ι) (t : ℝ) : ℝ × E := (A a t, e a t • u)
  have hy (a) : Continuous (y a) := continuous_id.prodMk (hx a)
  have hA (a) : Continuous (A a) := (hk a).inner continuous_const
  have hc (a) : Continuous (c a) := (hA a).prodMk ((he a).smul continuous_const)
  have hbd {f : ℝ → ℝ × E} (hf : Continuous f) :
      ∃ R, ∀ᵐ t ∂μ, ‖f t‖ ≤ R := by
    obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨R, (ae_restrict_mem hS.measurableSet).mono (fun t ht => hR t ht)⟩
  have hcb : ∃ M, ∀ a, ∀ᵐ t ∂μ, ‖c a t‖ ≤ M := by
    choose M hM using fun a => hbd (hc a)
    exact ⟨∑ a, |M a|, fun a => (hM a).mono (fun t ht => ht.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun a => |M a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a))))⟩
  have hint {f : ℝ → ℂ} (hf : Continuous f) : Integrable f μ :=
    ContinuousOn.integrableOn_compact hS hf.continuousOn
  let Q (l : (ℝ × E) →L[ℝ] ℝ) (a : ι) (t : ℝ) :=
    Complex.exp (Complex.I * (l (y a t) : ℂ))
  have hQ (l) (a) : Continuous (Q l a) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (l.continuous.comp (hy a))))
  let G (l : (ℝ × E) →L[ℝ] ℝ) := ∑ a, ∫ t, (l (c a t) : ℂ) * Q l a t ∂μ
  have hcval (l : (ℝ × E) →L[ℝ] ℝ) (a) (t) : l (c a t) =
      A a t * l (1,0) + e a t * l (0,u) := by
    calc
      l (c a t) = l (A a t • ((1:ℝ),(0:E)) + e a t • ((0:ℝ),u)) := by simp [c]
      _ = _ := by rw [map_add, map_smul, map_smul]; rfl
  have hG : AnalyticOnNhd ℝ G Set.univ := by
    apply Finset.analyticOnNhd_fun_sum
    intro a _
    have han (g : ℝ → ℝ) (hg : Continuous g) : AnalyticOnNhd ℝ
        (fun l => ∫ t, (g t : ℂ) * Q l a t ∂μ) Set.univ :=
      analyticOnNhd_integral_mul_cexp μ (y a) (hy a).aestronglyMeasurable (hbd (hy a))
        (fun t => (g t : ℂ)) (hint (Complex.continuous_ofReal.comp hg))
    have hev (z : ℝ × E) : AnalyticOnNhd ℝ (fun l : (ℝ × E) →L[ℝ] ℝ => (l z : ℂ)) Set.univ :=
      by
        let L := Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ z)
        change AnalyticOnNhd ℝ (⇑L) Set.univ
        exact ContinuousLinearMap.analyticOnNhd (𝕜 := ℝ) (E := (ℝ × E) →L[ℝ] ℝ) (F := ℂ) L _
    apply ((hev (1,0)).mul (han (A a) (hA a)) |>.add ((hev (0,u)).mul (han (e a) (he a)))).congr isOpen_univ
    intro l _
    symm
    change (∫ t, (l (c a t) : ℂ) * Q l a t ∂μ) =
      (l (1, 0) : ℂ) * (∫ t, (A a t : ℂ) * Q l a t ∂μ) +
      (l (0, u) : ℂ) * (∫ t, (e a t : ℂ) * Q l a t ∂μ)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add]
    · apply integral_congr_ae
      filter_upwards with t
      rw [hcval]
      push_cast
      ring
    · exact hint (continuous_const.mul ((Complex.continuous_ofReal.comp (hA a)).mul (hQ l a)))
    · exact hint (continuous_const.mul ((Complex.continuous_ofReal.comp (he a)).mul (hQ l a)))
  have hcone (w : E) (hw : w ∈ W) (τ : ℝ) : G (τ • ridgeLinearForm w) = 0 := by
    calc
      G (τ • ridgeLinearForm w) = (τ : ℂ) * ∑ a, ∫ t in S,
          ((A a t - e a t * ⟪w,u⟫ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((τ * (t - ⟪w,x a t⟫) : ℝ) : ℂ)) := by
        rw [Finset.mul_sum]
        unfold G
        apply Finset.sum_congr rfl
        intro a _
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with t
        simp [c, Q, y, ridgeLinearForm, smul_eq_mul, mul_assoc]
      _ = 0 := by rw [hWave w hw τ, mul_zero]
  have hall := ridge_analytic_continuation hW hWne hG hcone
  have hFT (l : (ℝ × E) →L[ℝ] ℝ) :
      ∑ a, ∫ t, ((0 : ℂ) + Complex.I * 1 * (l (c a t) : ℂ)) *
        Complex.exp (Complex.I * (l (y a t) : ℂ)) ∂μ = 0 := by
    simpa only [mul_one, zero_add, mul_assoc, integral_const_mul, ← Finset.mul_sum, mul_zero] using
      congrArg (Complex.I * ·) (hall l)
  have H := integral_fderiv_eq_zero_of_fourier_eq_zero μ y (fun a => (hy a).aestronglyMeasurable)
    (fun _ _ => 0) (fun _ _ => 1) (fun _ => integrable_zero _ _ _) (fun _ => integrable_const _)
    c (fun a => (hc a).aestronglyMeasurable) hcb hFT Ψ hΨ hΨs
  let d (a : ι) (t : ℝ) := fderiv ℝ Ψ (y a t) (1,0) * A a t + e a t * fderiv ℝ Ψ (y a t) (0,u)
  have heq (a) (t) : fderiv ℝ Ψ (y a t) (c a t) = d a t := by
    rw [hcval]
    unfold d
    ring
  have hintd (a) : ∫ t, d a t ∂μ = ∫ t, d a t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    obtain ⟨hk0, he0⟩ := hout a t ht
    simp [d, A, hk0, he0]
  change ∑ a, ∫ t, d a t = 0
  simpa only [zero_mul, zero_add, one_mul, heq, integral_complex_ofReal, hintd, ← Complex.ofReal_sum,
    Complex.ofReal_eq_zero] using H

/-- GL1.B. The converse, for every `w`: under the hypotheses of GL1.A on the curves and on `k`,
`e`, if the first-order identity holds for every continuously differentiable `Ψ` of compact
support, then the ridge integrals vanish for every `w` and every smooth `φ` of compact
support. -/
theorem ridge_integrals_eq_zero_of_integral_fderiv_eq_zero {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (x : ι → ℝ → E) (hx : ∀ a, Continuous (x a))
    (k : ι → ℝ → E) (hk : ∀ a, Continuous (k a)) (hks : ∀ a, HasCompactSupport (k a))
    (e : ι → ℝ → ℝ) (he : ∀ a, Continuous (e a)) (hes : ∀ a, HasCompactSupport (e a))
    (hbal : ∀ Ψ : ℝ × E → ℝ, ContDiff ℝ 1 Ψ → HasCompactSupport Ψ → ∀ u : E,
      ∑ a, ∫ t, (fderiv ℝ Ψ (t, x a t) (1, 0) * ⟪k a t, u⟫ +
        e a t * fderiv ℝ Ψ (t, x a t) (0, u)) = 0) :
    ∀ w : E, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ a, ∫ t, φ (t - ⟪w, x a t⟫) • (k a t - e a t • w) = 0 := by
  classical
  intro w φ hφ _hφs
  obtain ⟨S, hS, hout⟩ := exists_common_time_support hks hes
  obtain ⟨b, hb⟩ := exists_common_bump hS (fun a t => (t, x a t))
    (fun a => continuous_id.prodMk (hx a))
  let L := ridgeLinearForm w
  let P (v : ℝ) := ∫ s in 0..v, φ s
  have hP (v : ℝ) : HasDerivAt P (φ v) v := intervalIntegral.integral_hasDerivAt_right
    (hφ.continuous.intervalIntegrable ..) hφ.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    hφ.continuous.continuousAt
  have hP1 : ContDiff ℝ 1 P := contDiff_one_iff_deriv.mpr
    ⟨fun v => (hP v).differentiableAt, (show deriv P = φ from funext fun v => (hP v).deriv) ▸ hφ.continuous⟩
  let Ψ := (b : ℝ × E → ℝ) * (P ∘ L)
  have hΨ : ContDiff ℝ 1 Ψ := b.contDiff.mul (hP1.comp L.contDiff)
  have hd (a : ι) (t : ℝ) (ht : t ∈ S) : fderiv ℝ Ψ (t, x a t) = φ (L (t, x a t)) • L := by
    have hloc : Ψ =ᶠ[𝓝 (t, x a t)] P ∘ L := by
      filter_upwards [hb a t ht] with z hz
      change b z * _ = _
      change b z = 1 at hz
      rw [hz, one_mul]
    exact hloc.fderiv_eq.trans (((hP _).comp_hasFDerivAt _ L.hasFDerivAt).fderiv)
  apply ext_inner_right ℝ
  intro u
  rw [inner_zero_left, ridge_inner_sum hx hk he hS hout w u hφ.continuous]
  refine Eq.trans ?_ (hbal Ψ hΨ b.hasCompactSupport.mul_right u)
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ S
  · rw [hd a t ht]
    simp [L, ridgeLinearForm]
    ring
  · simp [(hout a t ht).1, (hout a t ht).2]

end MathForCodex1

#print axioms MathForCodex1.exists_smooth_tendsto_contDiff_one
#print axioms MathForCodex1.integral_fderiv_eq_zero_of_fourier_eq_zero
#print axioms MathForCodex1.analyticOnNhd_integral_mul_cexp
#print axioms MathForCodex1.integral_fderiv_eq_zero_of_ridge_integrals_on_open
#print axioms MathForCodex1.ridge_integrals_eq_zero_of_integral_fderiv_eq_zero
