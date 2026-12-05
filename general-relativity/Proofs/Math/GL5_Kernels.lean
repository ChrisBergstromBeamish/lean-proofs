import Mathlib

/-!
# MATH-LIB-1, group GL5: kernels of finite order on the real line

Pure mathematics: finitely many
finite measures on the real line with integrable real densities, their derivatives up to a
finite order, their response to a sinusoid, their Fourier transform, and the uniqueness of
that transform.

**Where this file comes from.** This file is pure mathematics. It was proved by Codex from
statements frozen by the controller (`reviews\MATH_FOR_CODEX_1.md`, MATH-LIB-1, section 3: the
lemmas GL5.1 to GL5.7 and the definitions `kernelResponse`, `kernelFT`, `kernelPairing`,
`hermPart`), as the division of the work allows (`CODEX_CLAUDE_DIVISION.md`, section 2). It was
verified by the controller: every statement and definition as frozen
(`theory_repo\tools\verify_codex_lean.py`), compiled by `lake env lean`, and resting on the
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). The Lean writer LEAN-W5 placed
it in the library on 4 December 2026 and changed no statement, definition or proof; it added this
paragraph only. The namespace `MathForCodex1` is kept.
-/

open MeasureTheory Filter Topology
open scoped ContDiff Matrix ComplexConjugate

noncomputable section

namespace MathForCodex1

/-- The response at `T` of the kernel `∑_{j ≤ J} ∂^j (m j · ρ j)` to a function `f`:
`∑_{j ≤ J} ∫ m j σ · f^{(j)}(T − σ) dρ j(σ)`. -/
def kernelResponse (ρ : ℕ → Measure ℝ) (m : ℕ → ℝ → ℝ) (J : ℕ) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), ∫ σ, m j σ * iteratedDeriv j f (T - σ) ∂(ρ j)

/-- The Fourier transform of that kernel at the real frequency `Ω`:
`∑_{j ≤ J} (iΩ)^j ∫ m j σ · e^{−iΩσ} dρ j(σ)`. -/
def kernelFT (ρ : ℕ → Measure ℝ) (m : ℕ → ℝ → ℝ) (J : ℕ) (Ω : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (J + 1),
    (Complex.I * Ω) ^ j * ∫ σ, (m j σ : ℂ) * Complex.exp (-(Complex.I * Ω * σ)) ∂(ρ j)

/-- The pairing of that kernel, as a distribution, with a function `φ`:
`∑_{j ≤ J} (−1)^j ∫ m j σ · φ^{(j)}(σ) dρ j(σ)`. -/
def kernelPairing (ρ : ℕ → Measure ℝ) (m : ℕ → ℝ → ℝ) (J : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), (-1) ^ j * ∫ σ, m j σ * iteratedDeriv j φ σ ∂(ρ j)

/-- The Hermitian part `(K − Kᴴ)/(2i)` of a square complex matrix. -/
def hermPart {κ : Type*} (K : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  (2 * Complex.I)⁻¹ • (K - Kᴴ)

private theorem hasDerivAt_wave (X : ℂ) (Ω s : ℝ) :
    HasDerivAt (fun t : ℝ => (X * Complex.exp (Complex.I * Ω * t)).re)
      (Complex.I * Ω * X * Complex.exp (Complex.I * Ω * s)).re s := by
  have h := (((hasDerivAt_id (s : ℂ)).const_mul (Complex.I * Ω)).cexp.const_mul X).real_of_complex
  simpa only [id_eq, mul_one, mul_assoc, mul_comm, mul_left_comm] using h

private theorem iteratedDeriv_wave (n : ℕ) (X : ℂ) (Ω : ℝ) :
    iteratedDeriv n (fun s : ℝ => (X * Complex.exp (Complex.I * Ω * s)).re) =
      fun s : ℝ => ((Complex.I * Ω)^n * X * Complex.exp (Complex.I * Ω * s)).re := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using
      (hasDerivAt_wave ((Complex.I * Ω)^n * X) Ω s).deriv

private theorem integrable_modulation {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f μ) (Ω : ℝ) :
    Integrable (fun s : ℝ => (f s : ℂ) * Complex.exp (-(Complex.I * Ω * s))) μ := by
  apply hf.ofReal.mul_bdd (c := 1)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact ae_of_all _ fun s => by simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-- GL5.1. The response of a kernel of finite order to `s ↦ Re(X e^{iΩs})` is
`T ↦ Re(K̂(Ω) X e^{iΩT})`. -/
theorem kernelResponse_re_mul_cexp (ρ : ℕ → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (m : ℕ → ℝ → ℝ) (hm : ∀ j, Integrable (m j) (ρ j)) (J : ℕ) (X : ℂ) (Ω T : ℝ) :
    kernelResponse ρ m J (fun s => (X * Complex.exp (Complex.I * Ω * s)).re) T =
      (kernelFT ρ m J Ω * X * Complex.exp (Complex.I * Ω * T)).re := by
  unfold kernelResponse kernelFT
  rw [Finset.sum_mul, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_wave]
  let c := (Complex.I * Ω)^j * X * Complex.exp (Complex.I * Ω * T)
  let g := fun σ : ℝ => (m j σ : ℂ) * Complex.exp (-(Complex.I * Ω * σ))
  calc
    _ = ∫ σ, (g σ * c).re ∂(ρ j) := by
      apply integral_congr_ae
      filter_upwards with σ
      simp only [g, c, Complex.ofReal_sub, mul_sub, Complex.exp_sub]
      rw [← Complex.re_ofReal_mul]
      congr 1
      rw [Complex.exp_neg, div_eq_mul_inv]
      ring
    _ = ((∫ σ, g σ ∂(ρ j)) * c).re := by
      rw [← integral_mul_const]
      exact integral_re ((integrable_modulation (hm j) Ω).mul_const c)
    _ = _ := by dsimp [c, g]; ring_nf

private theorem integral_wave_harmonic (X : ℂ) {Ω : ℝ} (hΩ : 0 < Ω) (t : ℝ)
    (n : ℕ) (hn : n ≠ 0) :
    ∫ s in t..t + 2 * Real.pi / Ω,
      (X * Complex.exp (Complex.I * (n * Ω : ℝ) * s)).re = 0 := by
  let a : ℂ := Complex.I * (n * Ω : ℝ)
  have ha : a ≠ 0 := by dsimp [a]; push_cast; exact mul_ne_zero Complex.I_ne_zero (mul_ne_zero (by exact_mod_cast hn) (by exact_mod_cast hΩ.ne'))
  have hd (s : ℝ) := hasDerivAt_wave (X / a) (n * Ω) s
  change ∫ s in t..t + 2 * Real.pi / Ω, (X * Complex.exp (a * s)).re = 0
  have hcancel : a * (X / a) = X := by field_simp
  change ∀ s : ℝ, HasDerivAt (fun u : ℝ => (X / a * Complex.exp (a * u)).re)
    (a * (X / a) * Complex.exp (a * s)).re s at hd
  simp only [hcancel] at hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hphase : a * ((t + 2 * Real.pi / Ω : ℝ) : ℂ) =
      a * t + n * (2 * Real.pi * Complex.I) := by
    dsimp [a]
    push_cast
    field_simp [show (Ω : ℂ) ≠ 0 by exact_mod_cast hΩ.ne']
  rw [hphase, Complex.exp_periodic.nat_mul n, sub_self]

private theorem integral_wave (X : ℂ) {Ω : ℝ} (hΩ : 0 < Ω) (t : ℝ) :
    ∫ s in t..t + 2 * Real.pi / Ω, (X * Complex.exp (Complex.I * Ω * s)).re = 0 := by
  simpa using integral_wave_harmonic X hΩ t 1 one_ne_zero

/-- GL5.2. Over one period, `∫ Re(P e^{iΩT}) Re(Q e^{iΩT}) dT = (π/Ω) Re(P Q̄)`. -/
theorem integral_re_mul_cexp_mul_re_mul_cexp (P Q : ℂ) {Ω : ℝ} (hΩ : 0 < Ω) (T₀ : ℝ) :
    ∫ T in T₀..T₀ + 2 * Real.pi / Ω,
        (P * Complex.exp (Complex.I * Ω * T)).re * (Q * Complex.exp (Complex.I * Ω * T)).re =
      Real.pi / Ω * (P * conj Q).re := by
  let E := fun t : ℝ => Complex.exp (Complex.I * Ω * t)
  have prod (s : ℝ) : (P * E s).re * (Q * E s).re =
      (1/2 : ℝ) * ((P * Q * Complex.exp (Complex.I * ((2 * Ω : ℝ) : ℂ) * s)).re +
        (P * conj Q).re) := by
    have hd : Complex.exp (Complex.I * ((2 * Ω : ℝ) : ℂ) * s) = E s * E s := by
      dsimp [E]
      rw [← Complex.exp_add]
      push_cast
      congr 1
      ring
    have hu : E s * conj (E s) = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm]
      simp [E, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    have hc : P * conj Q = (P * E s) * conj (Q * E s) := by
      rw [map_mul]
      calc
        _ = (P * conj Q) * (E s * conj (E s)) := by rw [hu, mul_one]
        _ = _ := by ring
    rw [hd, hc, show P * Q * (E s * E s) = (P * E s) * (Q * E s) by ring]
    generalize P * E s = z
    generalize Q * E s = w
    simp [Complex.mul_re]
    ring
  change ∫ s in T₀..T₀ + 2 * Real.pi / Ω, (P * E s).re * (Q * E s).re = _
  simp_rw [prod]
  have hz := integral_wave_harmonic (P * Q) hΩ T₀ 2 (by decide)
  norm_num only [Nat.cast_ofNat] at hz
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
    hz,
    intervalIntegral.integral_const]
  simp
  ring

private theorem re_hermPart_form {κ : Type*} [Fintype κ] (K : Matrix κ κ ℂ) (X : κ → ℂ) :
    (star X ⬝ᵥ (hermPart K *ᵥ X)).re = (star X ⬝ᵥ (K *ᵥ X)).im := by
  have hc : star X ⬝ᵥ (Kᴴ *ᵥ X) = star (star X ⬝ᵥ (K *ᵥ X)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, Matrix.star_dotProduct]
  rw [hermPart, Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec, dotProduct_sub, hc]
  generalize star X ⬝ᵥ (K *ᵥ X) = z
  simp [smul_eq_mul, Complex.mul_re, Complex.inv_re, Complex.inv_im,
    Complex.sub_re, Complex.sub_im]
  ring

private theorem wave_continuous (X : ℂ) (Ω : ℝ) :
    Continuous (fun t : ℝ => (X * Complex.exp (Complex.I * Ω * t)).re) := by
  fun_prop

/-- GL5.3. For a finite square array of kernels of finite order and the sinusoid
`x_β(s) = Re(X_β e^{iΩs})`, the integral over one period of `∑_α (∑_β k_αβ ∗ x_β) · x_α'` is
`π · Re(Xᴴ A X)`, with `A` the Hermitian part of the matrix of Fourier transforms at `Ω`. -/
theorem period_integral_kernelResponse {κ : Type*} [Fintype κ]
    (ρ : κ → κ → ℕ → Measure ℝ) [∀ α β j, IsFiniteMeasure (ρ α β j)]
    (m : κ → κ → ℕ → ℝ → ℝ) (hm : ∀ α β j, Integrable (m α β j) (ρ α β j)) (J : ℕ)
    (X : κ → ℂ) {Ω : ℝ} (hΩ : 0 < Ω) (T₀ : ℝ) :
    ∫ T in T₀..T₀ + 2 * Real.pi / Ω,
        ∑ α, (∑ β, kernelResponse (ρ α β) (m α β) J
            (fun s => (X β * Complex.exp (Complex.I * Ω * s)).re) T) *
          (Complex.I * Ω * X α * Complex.exp (Complex.I * Ω * T)).re =
      Real.pi *
        (star X ⬝ᵥ (hermPart (Matrix.of fun α β => kernelFT (ρ α β) (m α β) J Ω) *ᵥ X)).re := by
  classical
  let K : Matrix κ κ ℂ := Matrix.of fun α β => kernelFT (ρ α β) (m α β) J Ω
  let Y := K *ᵥ X
  have hresp (α : κ) (T : ℝ) :
      (∑ β, kernelResponse (ρ α β) (m α β) J
          (fun s => (X β * Complex.exp (Complex.I * Ω * s)).re) T) =
        (Y α * Complex.exp (Complex.I * Ω * T)).re := by
    simp only [kernelResponse_re_mul_cexp _ _ (hm _ _) J]
    simp [Y, K, Matrix.mulVec, dotProduct, Finset.sum_mul, Complex.re_sum]
  simp_rw [hresp]
  rw [intervalIntegral.integral_finsetSum]
  rotate_left
  · intro α _
    exact ((wave_continuous (Y α) Ω).mul
      (wave_continuous (Complex.I * Ω * X α) Ω)).intervalIntegrable ..
  simp only [integral_re_mul_cexp_mul_re_mul_cexp _ _ hΩ]
  change _ = Real.pi * (star X ⬝ᵥ (hermPart K *ᵥ X)).re
  rw [re_hermPart_form, dotProduct, Complex.im_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  change Real.pi / Ω * (Y α * conj (Complex.I * Ω * X α)).re =
    Real.pi * (conj (X α) * Y α).im
  simp [Complex.mul_re, Complex.mul_im]
  field_simp
  ring

section

open scoped FourierTransform
open Complex

private def frequencyDensity (ρ : Measure ℝ) (m : ℝ → ℝ) : ℝ → ℂ :=
  VectorFourier.fourierIntegral Real.fourierChar ρ (innerₗ ℝ).flip (fun σ => (m σ : ℂ))

private lemma frequencyDensity_eq (ρ : Measure ℝ) (m : ℝ → ℝ) (ξ : ℝ) :
    frequencyDensity ρ m ξ =
      ∫ σ, (m σ : ℂ) * exp (-(I * (2 * Real.pi * ξ : ℝ) * σ)) ∂ρ := by
  rw [frequencyDensity, Real.vector_fourierIntegral_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with σ
  rw [smul_eq_mul, mul_comm]
  congr 2
  change ((-2 * Real.pi * (σ * ξ) : ℝ) : ℂ) * I = _
  push_cast
  ring

private lemma schwartzMoment (g : SchwartzMap ℝ ℂ) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n • g x) := by
  apply (g.integrable_pow_mul volume n).mono (by fun_prop)
  filter_upwards with x
  simp

private lemma weightedSchwartzMoment (g : SchwartzMap ℝ ℂ) (j : ℕ) :
    Integrable (fun x : ℝ => (-2 * Real.pi * I * x) ^ j * g x) := by
  have h := (schwartzMoment g j).const_mul ((-2 * Real.pi * I) ^ j)
  simpa only [mul_pow, mul_assoc, ← ofReal_pow, real_smul] using h

private lemma frequencyIntegral (ρ : Measure ℝ) [IsFiniteMeasure ρ] (m : ℝ → ℝ)
    (hm : Integrable m ρ) (g : SchwartzMap ℝ ℂ) (j : ℕ) :
    ∫ σ, iteratedDeriv j (𝓕 (g : ℝ → ℂ)) σ * (m σ : ℂ) ∂ρ =
      ∫ ξ, ((-2 * Real.pi * I * ξ) ^ j * g ξ) * frequencyDensity ρ m ξ := by
  rw [Real.iteratedDeriv_fourier (N := ⊤) (fun n _ => schwartzMoment g n) (by simp)]
  exact VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner
    (weightedSchwartzMoment g j) hm.ofReal

private lemma frequencyIntegrable (ρ : Measure ℝ) [IsFiniteMeasure ρ] (m : ℝ → ℝ)
    (hm : Integrable m ρ) (g : SchwartzMap ℝ ℂ) (j : ℕ) :
    Integrable (fun ξ : ℝ => ((-2 * Real.pi * I * ξ) ^ j * g ξ) * frequencyDensity ρ m ξ) := by
  have hct : Continuous (frequencyDensity ρ m) := by
    unfold frequencyDensity
    apply VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    · exact continuous_mul
    · exact hm.ofReal
  apply (weightedSchwartzMoment g j).mul_bdd hct.aestronglyMeasurable
  exact ae_of_all _ (VectorFourier.norm_fourierIntegral_le_integral_norm
      Real.fourierChar ρ (innerₗ ℝ).flip (fun σ => (m σ : ℂ)))

private lemma iteratedDeriv_coeReal {φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ φ) (j : ℕ) :
    iteratedDeriv j (fun x => (φ x : ℂ)) = fun x => ((iteratedDeriv j φ x : ℝ) : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    ext x : 1
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    have hd := hs.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j)
    exact hd.differentiableAt.hasDerivAt.ofReal_comp.deriv

private lemma kernelPairing_spectral (ρ : ℕ → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (m : ℕ → ℝ → ℝ) (hm : ∀ j, Integrable (m j) (ρ j)) (J : ℕ)
    {φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ φ) (g : SchwartzMap ℝ ℂ)
    (hg : 𝓕 (g : ℝ → ℂ) = fun x => (φ x : ℂ)) :
    (kernelPairing ρ m J φ : ℂ) = ∫ ξ, g ξ * kernelFT ρ m J (2 * Real.pi * ξ) := by
  let term (j : ℕ) (ξ : ℝ) : ℂ :=
    ((-2 * Real.pi * I * ξ) ^ j * g ξ) * frequencyDensity (ρ j) (m j) ξ
  have hterm (j : ℕ) :
      ((∫ σ, m j σ * iteratedDeriv j φ σ ∂(ρ j) : ℝ) : ℂ) = ∫ ξ, term j ξ := by
    rw [← frequencyIntegral (ρ j) (m j) (hm j) g j, hg, iteratedDeriv_coeReal hs,
      ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with σ
    simp [mul_comm]
  unfold kernelPairing
  push_cast
  simp_rw [hterm, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun j _ => (frequencyIntegrable (ρ j) (m j) (hm j) g j).const_mul
    ((-1 : ℂ) ^ j))]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [kernelFT, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [frequencyDensity_eq, ← mul_assoc, ← mul_assoc, ← mul_pow]
  push_cast
  ring

/-- GL5.4. Uniqueness of the Fourier transform on kernels of finite order: two kernels with the
same Fourier transform at every real frequency have the same pairing with every smooth function
of compact support. -/
theorem kernelPairing_eq_of_kernelFT_eq
    (ρ₁ ρ₂ : ℕ → Measure ℝ) [∀ j, IsFiniteMeasure (ρ₁ j)] [∀ j, IsFiniteMeasure (ρ₂ j)]
    (m₁ m₂ : ℕ → ℝ → ℝ) (hm₁ : ∀ j, Integrable (m₁ j) (ρ₁ j))
    (hm₂ : ∀ j, Integrable (m₂ j) (ρ₂ j)) (J₁ J₂ : ℕ)
    (h : ∀ Ω : ℝ, kernelFT ρ₁ m₁ J₁ Ω = kernelFT ρ₂ m₂ J₂ Ω) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      kernelPairing ρ₁ m₁ J₁ φ = kernelPairing ρ₂ m₂ J₂ φ := by
  intro φ hs hc
  let ψ : SchwartzMap ℝ ℂ := (hc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hs)
  let g : SchwartzMap ℝ ℂ := 𝓕⁻ ψ
  have hg : 𝓕 (g : ℝ → ℂ) = fun x => (φ x : ℂ) := by
    rw [← SchwartzMap.fourier_coe]
    simp only [g, FourierTransform.fourier_fourierInv_eq]
    rfl
  apply Complex.ofReal_injective
  rw [kernelPairing_spectral ρ₁ m₁ hm₁ J₁ hs g hg,
    kernelPairing_spectral ρ₂ m₂ hm₂ J₂ hs g hg]
  simp_rw [h]

end

private theorem reflected_kernelFT (ρ : ℕ → Measure ℝ) (m : ℕ → ℝ → ℝ) (J : ℕ) (Ω : ℝ) :
    kernelFT (fun j => (ρ j).map (MeasurableEquiv.neg ℝ))
      (fun j x => (-1)^j * m j (-x)) J Ω = conj (kernelFT ρ m J Ω) := by
  simp only [kernelFT, map_sum, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_map_equiv, ← integral_conj]
  simp only [MeasurableEquiv.neg_apply, neg_neg, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, mul_assoc, mul_neg, neg_neg, map_mul,
    Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I, neg_mul]
  rw [integral_const_mul]
  ring

private theorem pairing_congr_of_eventuallyEq (ρ : ℕ → Measure ℝ) (m : ℕ → ℝ → ℝ)
    (J : ℕ) {f g : ℝ → ℝ} (h : ∀ j, ∀ᵐ x ∂ρ j, f =ᶠ[𝓝 x] g) :
    kernelPairing ρ m J f = kernelPairing ρ m J g := by
  unfold kernelPairing
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  apply integral_congr_ae
  filter_upwards [h j] with x hx
  rw [hx.iteratedDeriv_eq j]

private theorem pairing_zero_of_separation
    (ρ₁ ρ₂ : ℕ → Measure ℝ) [∀ j, IsFiniteMeasure (ρ₁ j)] [∀ j, IsFiniteMeasure (ρ₂ j)]
    (m₁ m₂ : ℕ → ℝ → ℝ) (hm₁ : ∀ j, Integrable (m₁ j) (ρ₁ j))
    (hm₂ : ∀ j, Integrable (m₂ j) (ρ₂ j)) (J₁ J₂ : ℕ) {τ₁ τ₂ : ℝ} (hτ : 0 < τ₁ + τ₂)
    (hs₁ : ∀ j, ρ₁ j (Set.Iio τ₁) = 0) (hs₂ : ∀ j, ρ₂ j (Set.Iio τ₂) = 0)
    (h : ∀ Ω : ℝ, kernelFT ρ₁ m₁ J₁ Ω = conj (kernelFT ρ₂ m₂ J₂ Ω))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    kernelPairing ρ₁ m₁ J₁ φ = 0 := by
  let e := MeasurableEquiv.neg ℝ
  let ν := fun j => (ρ₂ j).map e
  let d := fun (j : ℕ) (x : ℝ) => (-1)^j * m₂ j (-x)
  have hd (j) : Integrable (d j) (ν j) := by
    apply (integrable_map_equiv e (d j)).2
    simpa [e, d, Function.comp_def] using (hm₂ j).const_mul ((-1 : ℝ)^j)
  have heq := kernelPairing_eq_of_kernelFT_eq ρ₁ ν m₁ d hm₁ hd J₁ J₂
    (fun Ω => (h Ω).trans (reflected_kernelFT ρ₂ m₂ J₂ Ω).symm)
  obtain ⟨a, ha₁, ha₂⟩ := exists_between (show -τ₂ < τ₁ by linarith)
  obtain ⟨b, hb₁, hb₂⟩ := exists_between ha₂
  obtain ⟨χ, hχ, _, hχ₀, hχ₁⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed
    (n := ⊤) (isClosed_Iic (a := a)) (isClosed_Ici (a := b)) (Set.Iic_disjoint_Ici.mpr hb₁.not_ge)
  have he := heq (φ * χ) (hφ.mul hχ) hφc.mul_right
  calc
    kernelPairing ρ₁ m₁ J₁ φ = kernelPairing ρ₁ m₁ J₁ (φ * χ) := by
      apply pairing_congr_of_eventuallyEq
      intro j
      have hs : ∀ᵐ x ∂ρ₁ j, τ₁ ≤ x := by simpa [ae_iff, Set.Iio] using hs₁ j
      filter_upwards [hs] with x hx
      filter_upwards [lt_mem_nhds (hb₂.trans_le hx)] with y hy
      simp [Pi.mul_apply, (hχ₁ y).mp (show b ≤ y from le_of_lt hy)]
    _ = kernelPairing ν d J₂ (φ * χ) := he
    _ = kernelPairing ν d J₂ 0 := by
      apply pairing_congr_of_eventuallyEq
      intro j
      apply (ae_map_iff e.measurable.aemeasurable ?_).2
      · have hs : ∀ᵐ x ∂ρ₂ j, τ₂ ≤ x := by simpa [ae_iff, Set.Iio] using hs₂ j
        filter_upwards [hs] with x hx
        filter_upwards [gt_mem_nhds (show e x < a by change -x < a; linarith)] with y hy
        simp [Pi.mul_apply, (hχ₀ y).mp (show y ≤ a from le_of_lt hy)]
      · exact isOpen_setOfPred_eventually_nhds.measurableSet
    _ = 0 := by simp [kernelPairing]

private theorem kernelPairing_zero_of_compact_tests (ρ : ℕ → Measure ℝ)
    (m : ℕ → ℝ → ℝ) (hm : ∀ j, Integrable (m j) (ρ j)) (J : ℕ)
    (hz : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → kernelPairing ρ m J φ = 0)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hB : ∀ i : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedDeriv i f x‖ ≤ B) :
    kernelPairing ρ m J f = 0 := by
  choose B hB using hB
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let g := fun (ε : ℝ) => (fun x : ℝ => b (ε * x)) * f
  have hb (ε : ℝ) : ContDiff ℝ ∞ (fun x : ℝ => b (ε * x)) :=
    b.contDiff.comp (contDiff_const.mul contDiff_id)
  have hg (ε : ℝ) : ContDiff ℝ ∞ (g ε) := (hb ε).mul hf
  have hlim (j : ℕ) : Tendsto
      (fun ε => ∫ x, m j x * iteratedDeriv j (g ε) x ∂ρ j) (𝓝 0)
      (𝓝 (∫ x, m j x * iteratedDeriv j f x ∂ρ j)) := by
    obtain ⟨A, hA₀, hA⟩ := b.hasCompactSupport.exists_bound_iteratedFDeriv b.contDiff j
    let C := ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * A * B (j-i)
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖m j x‖ * C)
    · exact .of_forall fun ε => (hm j).aestronglyMeasurable.mul
        ((hg ε).continuous_iteratedDeriv j (mod_cast le_top)).aestronglyMeasurable
    · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with ε hε
      have hε' : ‖ε‖ ≤ 1 := mem_closedBall_zero_iff.mp hε
      apply Eventually.of_forall
      intro x
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      dsimp only [g]
      rw [iteratedDeriv_mul ((hb ε).of_le (mod_cast le_top)).contDiffAt
        (hf.of_le (mod_cast le_top)).contDiffAt]
      apply (norm_sum_le ..).trans
      apply Finset.sum_le_sum
      intro i hi
      rw [iteratedDeriv_comp_const_mul (b.contDiff.of_le (mod_cast le_top)) ε]
      simp only [norm_mul, norm_pow, Real.norm_natCast]
      have hAi : ‖iteratedDeriv i (⇑b) (ε * x)‖ ≤ A := by
        rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hA i (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi) _
      have hscaled : ‖ε‖ ^ i * ‖iteratedDeriv i (⇑b) (ε * x)‖ ≤ A :=
        (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg ε) hε')).trans hAi
      gcongr
      exact hB _ _
    · exact (hm j).norm.mul_const C
    · apply Eventually.of_forall
      intro x
      have hx : Tendsto (fun ε : ℝ => ε * x) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := (𝓝 (0 : ℝ)))).mul_const x
      apply tendsto_const_nhds.congr'
      filter_upwards [hx (Metric.ball_mem_nhds _ b.rIn_pos)] with ε hε
      have he : (fun y : ℝ => b (ε*y)) =ᶠ[𝓝 x] 1 :=
        (b.eventuallyEq_one_of_mem_ball hε).comp_tendsto
          ((continuous_const.mul continuous_id).tendsto x)
      have hgf : g ε =ᶠ[𝓝 x] f := by
        simpa only [g, one_mul] using he.mul (EventuallyEq.rfl : f =ᶠ[𝓝 x] f)
      rw [hgf.iteratedDeriv_eq j]
  have hlim' : Tendsto (fun ε => kernelPairing ρ m J (g ε)) (𝓝 0)
      (𝓝 (kernelPairing ρ m J f)) := by
    unfold kernelPairing
    exact tendsto_finsetSum _ fun j _ => (hlim j).const_mul _
  have hzero : (fun ε => kernelPairing ρ m J (g ε)) =ᶠ[𝓝[≠] 0] 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hz (g ε) (hg ε) (b.hasCompactSupport.comp_smul hε).mul_right
  exact tendsto_nhds_unique (hlim'.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hzero.symm)

private theorem kernelFT_zero_of_pairing_zero_bounded
    (ρ : ℕ → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (m : ℕ → ℝ → ℝ) (hm : ∀ j, Integrable (m j) (ρ j)) (J : ℕ)
    (hz : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      (∀ i : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedDeriv i f x‖ ≤ B) → kernelPairing ρ m J f = 0)
    (Ω : ℝ) : kernelFT ρ m J Ω = 0 := by
  have hRe (X : ℂ) : (kernelFT ρ m J Ω * X).re = 0 := by
    let f := fun s : ℝ => (X * Complex.exp (Complex.I * Ω * s)).re
    have hflip (j : ℕ) (x : ℝ) :
        iteratedDeriv j (fun s => f (-s)) x = (-1 : ℝ)^j * iteratedDeriv j f (-x) :=
      iteratedDeriv_comp_neg j f x
    have hnorm (i : ℕ) : ∃ B : ℝ, ∀ x, ‖iteratedDeriv i (fun s => f (-s)) x‖ ≤ B := by
      refine ⟨‖(Complex.I * Ω)^i * X‖, fun x => ?_⟩
      rw [hflip, norm_mul, norm_pow]
      simp only [norm_neg, norm_one, one_pow, one_mul, f, iteratedDeriv_wave]
      apply (Complex.abs_re_le_norm _).trans
      simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    have hp := hz (fun s => f (-s)) (by
      exact Complex.reCLM.contDiff.comp (f := fun s : ℝ => X * Complex.exp (Complex.I * Ω * (-s : ℝ)))
        (by
          have ho : ContDiff ℝ ∞ (fun s : ℝ => ((-s : ℝ) : ℂ)) :=
            Complex.ofRealCLM.contDiff.comp contDiff_neg
          fun_prop)) hnorm
    have he : kernelPairing ρ m J (fun s => f (-s)) = kernelResponse ρ m J f 0 := by
      unfold kernelPairing kernelResponse
      apply Finset.sum_congr rfl
      intro j _
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [hflip, zero_sub]
      calc
        _ = ((-1 : ℝ) * (-1)) ^ j * (m j x * iteratedDeriv j f (-x)) := by rw [mul_pow]; ring
        _ = _ := by simp
    rw [he] at hp
    simpa only [f, kernelResponse_re_mul_cexp ρ m hm, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one] using hp
  apply Complex.ext
  · simpa using hRe 1
  · simpa using hRe Complex.I

/-- GL5.5. A kernel of finite order carried by `[τ₁, ∞)` whose Fourier transform is, at every real
frequency, the complex conjugate of that of a kernel of finite order carried by `[τ₂, ∞)`, with
`τ₁ + τ₂ > 0`, has Fourier transform zero at every real frequency. -/
theorem kernelFT_eq_zero_of_eq_conj
    (ρ₁ ρ₂ : ℕ → Measure ℝ) [∀ j, IsFiniteMeasure (ρ₁ j)] [∀ j, IsFiniteMeasure (ρ₂ j)]
    (m₁ m₂ : ℕ → ℝ → ℝ) (hm₁ : ∀ j, Integrable (m₁ j) (ρ₁ j))
    (hm₂ : ∀ j, Integrable (m₂ j) (ρ₂ j)) (J₁ J₂ : ℕ) {τ₁ τ₂ : ℝ} (hτ : 0 < τ₁ + τ₂)
    (hs₁ : ∀ j, ρ₁ j (Set.Iio τ₁) = 0) (hs₂ : ∀ j, ρ₂ j (Set.Iio τ₂) = 0)
    (h : ∀ Ω : ℝ, kernelFT ρ₁ m₁ J₁ Ω = conj (kernelFT ρ₂ m₂ J₂ Ω)) :
    ∀ Ω : ℝ, kernelFT ρ₁ m₁ J₁ Ω = 0 := by
  exact kernelFT_zero_of_pairing_zero_bounded ρ₁ m₁ hm₁ J₁
    (kernelPairing_zero_of_compact_tests ρ₁ m₁ hm₁ J₁
      (pairing_zero_of_separation ρ₁ ρ₂ m₁ m₂ hm₁ hm₂ J₁ J₂ hτ hs₁ hs₂ h))

open scoped MatrixOrder ComplexOrder in
/-- GL5.6. If the Hermitian part of a square complex matrix is not zero, some vector `X` has
`Re(Xᴴ A X) ≠ 0` for `A` that Hermitian part. -/
theorem exists_re_hermPart_form_ne_zero {κ : Type*} [Fintype κ] {K : Matrix κ κ ℂ}
    (hK : hermPart K ≠ 0) : ∃ X : κ → ℂ, (star X ⬝ᵥ (hermPart K *ᵥ X)).re ≠ 0 := by
  classical
  by_contra! hz
  apply hK
  have hH : (hermPart K).IsHermitian := by
    change (hermPart K)ᴴ = hermPart K
    have hs : star ((2 * Complex.I)⁻¹) = -((2 * Complex.I)⁻¹) := by
      simp
    rw [hermPart, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, hs, neg_smul, ← smul_neg, neg_sub]
  have hz' (x : κ → ℂ) : star x ⬝ᵥ (hermPart K *ᵥ x) = 0 :=
    Complex.ext (hz x) (hH.im_star_dotProduct_mulVec_self x)
  apply le_antisymm
  · rw [Matrix.le_iff, zero_sub]
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH.neg
    intro x
    simp [Matrix.neg_mulVec, hz' x]
  · apply Matrix.PosSemidef.nonneg
    exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => (hz' x).ge


/-- GL5.7. Add to the responses of GL5.3, taken on `s ↦ ε Re(X_β e^{iΩs})`, a constant `F₀` and a
remainder `r ε` bounded by `|ε| η(ε)` with `η(ε) → 0`; then the integral over one period against
`ε Re(iΩ X_α e^{iΩT})`, divided by `ε²`, tends to `π · Re(Xᴴ A X)` as `ε → 0`, `ε ≠ 0`. -/
theorem period_integral_div_sq_tendsto {κ : Type*} [Fintype κ]
    (ρ : κ → κ → ℕ → Measure ℝ) [∀ α β j, IsFiniteMeasure (ρ α β j)]
    (m : κ → κ → ℕ → ℝ → ℝ) (hm : ∀ α β j, Integrable (m α β j) (ρ α β j)) (J : ℕ)
    (X : κ → ℂ) {Ω : ℝ} (hΩ : 0 < Ω) (T₀ : ℝ) (F₀ : κ → ℝ) (r : ℝ → κ → ℝ → ℝ)
    (hr_int : ∀ ε, ε ≠ 0 → ∀ α, IntervalIntegrable (r ε α) volume T₀ (T₀ + 2 * Real.pi / Ω))
    (η : ℝ → ℝ) (hη : Tendsto η (𝓝[≠] 0) (𝓝 0))
    (hr : ∀ ε, ε ≠ 0 → ∀ α T, |r ε α T| ≤ |ε| * η ε) :
    Tendsto
      (fun ε : ℝ =>
        (∫ T in T₀..T₀ + 2 * Real.pi / Ω,
            ∑ α, (F₀ α + (∑ β, kernelResponse (ρ α β) (m α β) J
                (fun s => ε * (X β * Complex.exp (Complex.I * Ω * s)).re) T) + r ε α T) *
              (ε * (Complex.I * Ω * X α * Complex.exp (Complex.I * Ω * T)).re)) / ε ^ 2)
      (𝓝[≠] 0)
      (𝓝 (Real.pi *
        (star X ⬝ᵥ (hermPart (Matrix.of fun α β => kernelFT (ρ α β) (m α β) J Ω) *ᵥ X)).re)) := by
  classical
  let b := T₀ + 2 * Real.pi / Ω
  let D (α : κ) := Complex.I * Ω * X α
  let d (α : κ) (T : ℝ) := (D α * Complex.exp (Complex.I * Ω * T)).re
  let y (α : κ) (T : ℝ) := ∑ β, kernelResponse (ρ α β) (m α β) J
    (fun s => (X β * Complex.exp (Complex.I * Ω * s)).re) T
  have hd (α : κ) : Continuous (d α) := wave_continuous _ _
  have hd0 (α : κ) : (∫ T in T₀..b, d α T) = 0 := integral_wave (D α) hΩ T₀
  have hdb (α : κ) (T : ℝ) : |d α T| ≤ ‖D α‖ := by
    apply (Complex.abs_re_le_norm _).trans
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hy (α : κ) : Continuous (y α) := by
    dsimp only [y]
    simp_rw [kernelResponse_re_mul_cexp _ _ (hm _ _)]
    exact continuous_finsetSum _ fun β _ => wave_continuous _ _
  have hscale (ε : ℝ) (α : κ) (T : ℝ) :
      (∑ β, kernelResponse (ρ α β) (m α β) J
        (fun s => ε * (X β * Complex.exp (Complex.I * Ω * s)).re) T) = ε * y α T := by
    simp only [y, kernelResponse, iteratedDeriv_const_mul_field, Finset.mul_sum,
      mul_left_comm (m _ _ _ _) ε, integral_const_mul]
  simp_rw [hscale]
  have hl := period_integral_kernelResponse ρ m hm J X hΩ T₀
  change (∫ T in T₀..b, ∑ α, y α T * d α T) = _ at hl
  rw [← hl, intervalIntegral.integral_finsetSum]
  rotate_left
  · intro α _
    exact ((hy α).mul (hd α)).intervalIntegrable ..
  let e (α : κ) (ε T : ℝ) := r ε α T / ε * d α T
  have hei (α : κ) (ε : ℝ) (hε : ε ≠ 0) : IntervalIntegrable (e α ε) volume T₀ b :=
    ((hr_int ε hε α).div_const ε).mul_continuousOn (hd α).continuousOn
  have he0 (α : κ) : Tendsto (fun ε => ∫ T in T₀..b, e α ε T) (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun ε => (η ε * ‖D α‖) * |b - T₀|)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro T _
      change ‖r ε α T / ε * d α T‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_div]
      have hquot : |r ε α T| / |ε| ≤ η ε :=
        (div_le_iff₀ (abs_pos.mpr hε)).mpr (by simpa [mul_comm] using hr ε hε α T)
      exact mul_le_mul hquot (hdb α T) (abs_nonneg _)
        ((div_nonneg (abs_nonneg _) (abs_nonneg _)).trans hquot)
    · simpa using (hη.mul_const ‖D α‖).mul_const (|b - T₀|)
  have hsum := tendsto_finsetSum (Finset.univ : Finset κ) (fun α _ =>
    (tendsto_const_nhds (x := ∫ T in T₀..b, y α T * d α T)).add (he0 α))
  simp only [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  change (∑ α, ((∫ T in T₀..b, y α T * d α T) + ∫ T in T₀..b, e α ε T)) =
    (∫ T in T₀..b, ∑ α, (F₀ α + ε * y α T + r ε α T) * (ε * d α T)) / ε ^ 2
  rw [← intervalIntegral.integral_div]
  simp_rw [Finset.sum_div]
  have hpt (α : κ) (T : ℝ) :
      (F₀ α + ε * y α T + r ε α T) * (ε * d α T) / ε ^ 2 =
        ((F₀ α / ε) * d α T + y α T * d α T) + e α ε T := by
    dsimp [e]
    field_simp
  simp_rw [hpt]
  have hconst (α : κ) : IntervalIntegrable (fun T => F₀ α / ε * d α T) volume T₀ b :=
    ((hd α).intervalIntegrable ..).const_mul _
  have hprod (α : κ) : IntervalIntegrable (fun T => y α T * d α T) volume T₀ b :=
    ((hy α).mul (hd α)).intervalIntegrable ..
  rw [intervalIntegral.integral_finsetSum]
  rotate_left
  · exact fun α _ => ((hconst α).add (hprod α)).add (hei α ε hε)
  apply Finset.sum_congr rfl
  intro α _
  rw [intervalIntegral.integral_add ((hconst α).add (hprod α)) (hei α ε hε),
    intervalIntegral.integral_add (hconst α) (hprod α), intervalIntegral.integral_const_mul, hd0]
  simp

end MathForCodex1

#print axioms MathForCodex1.kernelResponse_re_mul_cexp
#print axioms MathForCodex1.integral_re_mul_cexp_mul_re_mul_cexp
#print axioms MathForCodex1.period_integral_kernelResponse
#print axioms MathForCodex1.kernelPairing_eq_of_kernelFT_eq
#print axioms MathForCodex1.kernelFT_eq_zero_of_eq_conj
#print axioms MathForCodex1.exists_re_hermPart_form_ne_zero
#print axioms MathForCodex1.period_integral_div_sq_tendsto
