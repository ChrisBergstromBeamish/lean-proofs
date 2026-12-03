import Gemini.A.Lemmas

/-!
# Gemini · A · WaveCore (contract D.5): W6 §§1–3, W6-CX-3, W6-11-2

Certified module (no `sorry`, no `axiom`). The definitions (`dx`, `lapC`, `TDSE`, `Ugrav`,
`psiG`, `rhoM`, `PhiA`, `PhiA0`, `Fd`, `hess`) are in `Gemini.A.Defs` (namespace
`GUT.WaveCore`), where agent B's modules also use them.

Premises (contract B.2), each at its label: P-W6-TDSE (IMPORT, quantum mechanics, L2 adopted),
P-W6-REALV (technical hypothesis; E-18, carried by the type of V), P-W6-BORN (IMPORT in W6),
P-W6-SRC (UNTRACED), P-W6-UGRAV and P-W6-NPOIS (IMPORT, Newtonian gravity; the author's words
"The inverse square law is derived from the overlaps, and curvature" are a HINT for them),
P-W6-GAUSS (preparation), P-MATH-ERF (mathematics).

W6 Section 3 from "To achieve full field closure" (W6-3-15) and Sections 4–5 are general
relativity's, kept as the comparison theory (the author's decision, msg_815, EDITS.md §9, the
status note at new W6 L125); none of them is in this module.
-/

open Real Filter Topology MeasureTheory Set ComplexConjugate

set_option linter.unusedVariables false

namespace GUT.WaveCore

/-! ### W6 §1 -/

/-- W6-1-1 (W6 L9–11; CS L712–715), class A, P-W6-BORN (IMPORT): |ψ|² = conj(ψ)·ψ. -/
theorem W6_1_1 (z : ℂ) : ((Complex.normSq z : ℝ) : ℂ) = (starRingEnd ℂ) z * z :=
  Complex.normSq_eq_conj_mul_self

/-- W6-1-4 (W6 L34–36; CS L744–747), class A: (z̄w − z w̄)/(2i) = Im(z̄w), so
j = (ħ/2mi)(ψ*∇ψ − ψ∇ψ*) = (ħ/m) Im(ψ*∇ψ) componentwise. -/
theorem W6_1_4 (z w : ℂ) :
    ((starRingEnd ℂ) z * w - z * (starRingEnd ℂ) w) / (2 * Complex.I)
      = ((((starRingEnd ℂ) z * w).im : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq] <;> ring

/-- conj commutes with the derivative in t. -/
theorem hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (starRingEnd ℂ) (f s)) ((starRingEnd ℂ) f') t :=
  h.star

/-- conj commutes with the Fréchet derivative in x. -/
theorem fderiv_conj_apply {u : E3 → ℂ} {y : E3} (hu : DifferentiableAt ℝ u y) (v : E3) :
    fderiv ℝ (fun y => (starRingEnd ℂ) (u y)) y v = (starRingEnd ℂ) (fderiv ℝ u y v) := by
  have h := (Complex.conjCLE.hasFDerivAt (x := u y)).comp y hu.hasFDerivAt
  rw [show (fun y => (starRingEnd ℂ) (u y)) = (Complex.conjCLE : ℂ → ℂ) ∘ u by rfl, h.fderiv]
  rfl

/-- W6-1-3 (W6 L31; CS L738), class B: ∂ρ/∂t = ψ*(∂ψ/∂t) + (∂ψ*/∂t)ψ for ψ differentiable in t. -/
theorem W6_1_3 (ψ : ℝ → ℂ) (t : ℝ) (hψ : DifferentiableAt ℝ ψ t) :
    deriv (fun s => ((Complex.normSq (ψ s) : ℝ) : ℂ)) t
      = (starRingEnd ℂ) (ψ t) * deriv ψ t + deriv (fun s => (starRingEnd ℂ) (ψ s)) t * ψ t := by
  have hc := hasDerivAt_conj hψ.hasDerivAt
  have hp : HasDerivAt (fun s => (starRingEnd ℂ) (ψ s) * ψ s)
      ((starRingEnd ℂ) (deriv ψ t) * ψ t + (starRingEnd ℂ) (ψ t) * deriv ψ t) t :=
    hc.mul hψ.hasDerivAt
  have he : (fun s => ((Complex.normSq (ψ s) : ℝ) : ℂ)) = fun s => (starRingEnd ℂ) (ψ s) * ψ s := by
    funext s; exact Complex.normSq_eq_conj_mul_self
  rw [he, hp.deriv, hc.deriv]
  ring

/-- The time derivative of |ψ|² (real-valued): 2 Re(ψ̄ ψ̇). -/
theorem hasDerivAt_normSq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => Complex.normSq (f s)) (2 * ((starRingEnd ℂ) (f t) * f').re) t := by
  have hre : HasDerivAt (fun s => (f s).re) f'.re t :=
    (Complex.reCLM.hasFDerivAt (x := f t)).comp_hasDerivAt t h
  have him : HasDerivAt (fun s => (f s).im) f'.im t :=
    (Complex.imCLM.hasFDerivAt (x := f t)).comp_hasDerivAt t h
  have := (hre.mul hre).add (him.mul him)
  convert this using 1
  · funext s; simp [Complex.normSq_apply]
  · simp [Complex.mul_re]; ring

/-- The core of the continuity equation at one point (t, x): with ψ̇ the time derivative of
ψ(·, x) at t, u = ψ(t, ·) differentiable at x with each ∂_k u differentiable at x, and the TDSE
at (t, x) with a real V and ħ ≠ 0: ∂_t|ψ|² + ∇·j = 0 there, j_k = (ħ/m) Im(ψ̄ ∂_kψ). -/
theorem continuity_core (ħ m : ℝ) (hħ : ħ ≠ 0) (hm : 0 < m) (V : ℝ) (f : ℝ → ℂ) (t : ℝ)
    (f' : ℂ) (hf : HasDerivAt f f' t) (u : E3 → ℂ) (x : E3) (hfu : f t = u x)
    (hu : DifferentiableAt ℝ u x) (hdu : ∀ k, DifferentiableAt ℝ (fun y => dx u k y) x)
    (hS : Complex.I * ħ * f' = -(ħ ^ 2 / (2 * m)) * lapC u x + V * u x) :
    deriv (fun s => Complex.normSq (f s)) t +
      ∑ k, fderiv ℝ (fun y => ħ / m * ((starRingEnd ℂ) (u y) * dx u k y).im) x
        (EuclideanSpace.single k 1) = 0 := by
  -- the divergence term
  have hdiv : ∀ k, fderiv ℝ (fun y => ħ / m * ((starRingEnd ℂ) (u y) * dx u k y).im) x
      (EuclideanSpace.single k 1) =
      ħ / m * ((starRingEnd ℂ) (u x) * fderiv ℝ (fun y => dx u k y) x (EuclideanSpace.single k 1)).im := by
    intro k
    have hc : HasFDerivAt (fun y => (starRingEnd ℂ) (u y))
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ u x)) x :=
      (Complex.conjCLE.hasFDerivAt (x := u x)).comp x hu.hasFDerivAt
    have hprod : HasFDerivAt (fun y => (starRingEnd ℂ) (u y) * dx u k y)
        ((starRingEnd ℂ) (u x) • fderiv ℝ (fun y => dx u k y) x +
          dx u k x • (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ u x)) x :=
      hc.mul (hdu k).hasFDerivAt
    have him := (Complex.imCLM.hasFDerivAt (x := (starRingEnd ℂ) (u x) * dx u k x)).comp x hprod
    have hfull := him.const_mul (ħ / m)
    rw [show (fun y => ħ / m * ((starRingEnd ℂ) (u y) * dx u k y).im) =
      fun y => ħ / m * (Complex.imCLM ∘ fun y => (starRingEnd ℂ) (u y) * dx u k y) y from rfl,
      hfull.fderiv]
    show ħ / m * (((starRingEnd ℂ) (u x) • fderiv ℝ (fun y => dx u k y) x +
        dx u k x • (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ u x)) (EuclideanSpace.single k 1)).im = _
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, smul_eq_mul]
    have hk : fderiv ℝ u x (EuclideanSpace.single k 1) = dx u k x := rfl
    rw [hk, Complex.add_im]
    have h0 : (dx u k x * (Complex.conjCLE : ℂ →L[ℝ] ℂ) (dx u k x)).im = 0 := by
      simp [Complex.mul_im]; ring
    rw [h0, add_zero]
  rw [Finset.sum_congr rfl (fun k _ => hdiv k), ← Finset.mul_sum]
  have hsum : ∑ k, ((starRingEnd ℂ) (u x) *
      fderiv ℝ (fun y => dx u k y) x (EuclideanSpace.single k 1)).im =
      ((starRingEnd ℂ) (u x) * lapC u x).im := by
    rw [lapC, Finset.mul_sum, Complex.im_sum]
  rw [hsum, (hasDerivAt_normSq hf).deriv, hfu]
  -- the TDSE, multiplied by ū, in real and imaginary parts
  set z := (starRingEnd ℂ) (u x) * lapC u x
  set w := (starRingEnd ℂ) (u x) * f'
  have hw : Complex.I * ħ * w = ((-(ħ ^ 2 / (2 * m)) : ℝ) : ℂ) * z +
      ((V * Complex.normSq (u x) : ℝ) : ℂ) := by
    have := congrArg (fun q => (starRingEnd ℂ) (u x) * q) hS
    rw [show w = (starRingEnd ℂ) (u x) * f' from rfl, show z = (starRingEnd ℂ) (u x) * lapC u x from rfl]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self]
    linear_combination this
  have him := congrArg Complex.im hw
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im] at him
  have hre : w.re = -(ħ / (2 * m)) * z.im := by
    have hm' : m ≠ 0 := hm.ne'
    have h1 : ħ * w.re = -(ħ ^ 2 / (2 * m)) * z.im := by linarith
    apply mul_left_cancel₀ hħ
    rw [h1]; field_simp
  rw [hre]
  field_simp
  ring

/-- W6-1-5 (W6 L32, L38–40; CS L741, L750–753; RT AA L113, AB L119), class B, P-W6-TDSE (IMPORT)
with a real V (P-W6-REALV, E-18): every ψ ∈ C² solving the TDSE satisfies ∂_tρ + ∇·j = 0
pointwise. Difference from the contract's signature: the hypothesis `hħ : ħ ≠ 0` is added (a
physical constant's nonvanishing, D.0); without it the statement fails (ħ = 0, V = 0 and any
ψ depending on t). -/
theorem W6_1_5 (ħ m : ℝ) (hħ : ħ ≠ 0) (hm : 0 < m) (V : ℝ → E3 → ℝ) (ψ : ℝ → E3 → ℂ)
    (hψ : ContDiff ℝ 2 (fun p : ℝ × E3 => ψ p.1 p.2)) (hS : TDSE ħ m V ψ) (t : ℝ) (x : E3) :
    deriv (fun s => Complex.normSq (ψ s x)) t +
      ∑ k, fderiv ℝ (fun y => ħ / m * ((starRingEnd ℂ) (ψ t y) * dx (ψ t) k y).im) x
        (EuclideanSpace.single k 1) = 0 := by
  have hx : ContDiff ℝ 2 (ψ t) := by
    have : ContDiff ℝ 2 (fun y : E3 => ((t, y) : ℝ × E3)) := contDiff_const.prodMk contDiff_id
    exact hψ.comp this
  have ht : ContDiff ℝ 2 (fun s => ψ s x) := by
    have : ContDiff ℝ 2 (fun s : ℝ => ((s, x) : ℝ × E3)) := contDiff_id.prodMk contDiff_const
    exact hψ.comp this
  have hft : HasDerivAt (fun s => ψ s x) (deriv (fun s => ψ s x) t) t :=
    ((ht.differentiable (by norm_num)) t).hasDerivAt
  have hdx : ∀ k, DifferentiableAt ℝ (fun y => dx (ψ t) k y) x := by
    intro k
    have h3 : ContDiff ℝ 1 (fderiv ℝ (ψ t)) := hx.fderiv_right (by norm_num)
    exact ((h3.clm_apply contDiff_const).differentiable (by norm_num)) x
  exact continuity_core ħ m hħ hm (V t x) (fun s => ψ s x) t _ hft (ψ t) x rfl
    ((hx.differentiable (by norm_num)) x) hdx (hS t x)

/-- W6-CX-3 (W6 L211; CS L961 → new L976), class B: W6-1-5 on an interval between events. The
edited text (U.3.1) places the sentence "The source term ⟨T̂_μν⟩ updates continuously via local
probability currents" inside general relativity's account, the comparison benchmark (L3); the
formal content kept here is the continuity equation between events, the only evolution V6
states. The author's premise has the collapse everywhere at once (the setup above); no collapse
map is used or needed here (E-28 closed, update U.11). Difference from the contract's signature:
`hħ : ħ ≠ 0` is added, as in W6-1-5. -/
theorem W6_CX_3 (ħ m : ℝ) (hħ : ħ ≠ 0) (hm : 0 < m) (V : ℝ → E3 → ℝ) (ψ : ℝ → E3 → ℂ) (t₁ t₂ : ℝ)
    (hψ : ContDiffOn ℝ 2 (fun p : ℝ × E3 => ψ p.1 p.2) (Ioo t₁ t₂ ×ˢ univ))
    (hS : ∀ t ∈ Ioo t₁ t₂, ∀ x, Complex.I * ħ * deriv (fun s => ψ s x) t
      = -(ħ ^ 2 / (2 * m)) * lapC (ψ t) x + V t x * ψ t x) (t : ℝ) (ht : t ∈ Ioo t₁ t₂) (x : E3) :
    deriv (fun s => Complex.normSq (ψ s x)) t +
      ∑ k, fderiv ℝ (fun y => ħ / m * ((starRingEnd ℂ) (ψ t y) * dx (ψ t) k y).im) x
        (EuclideanSpace.single k 1) = 0 := by
  have hopen : IsOpen (Ioo t₁ t₂ ×ˢ (univ : Set E3)) := isOpen_Ioo.prod isOpen_univ
  have hat : ∀ y : E3, ContDiffAt ℝ 2 (fun p : ℝ × E3 => ψ p.1 p.2) (t, y) := fun y =>
    hψ.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ y⟩)
  have hx : ContDiff ℝ 2 (ψ t) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    have : ContDiffAt ℝ 2 (fun y : E3 => ((t, y) : ℝ × E3)) y :=
      (contDiff_const.prodMk contDiff_id).contDiffAt
    exact (hat y).comp y this
  have htd : DifferentiableAt ℝ (fun s => ψ s x) t := by
    have h1 : ContDiffAt ℝ 2 (fun s : ℝ => ((s, x) : ℝ × E3)) t :=
      (contDiff_id.prodMk contDiff_const).contDiffAt
    exact ((hat x).comp t h1).differentiableAt (by norm_num)
  have hdx : ∀ k, DifferentiableAt ℝ (fun y => dx (ψ t) k y) x := by
    intro k
    have h3 : ContDiff ℝ 1 (fderiv ℝ (ψ t)) := hx.fderiv_right (by norm_num)
    exact ((h3.clm_apply contDiff_const).differentiable (by norm_num)) x
  exact continuity_core ħ m hħ hm (V t x) (fun s => ψ s x) t _ htd.hasDerivAt (ψ t) x rfl
    ((hx.differentiable (by norm_num)) x) hdx (hS t ht x)

/-- W6-1-2 (W6 L25–27; CS L729–732), class B, P-W6-TDSE, P-W6-REALV (E-18: V real; carried by
the type of V): every C² solution of the TDSE satisfies the conjugate equation with V. -/
theorem W6_1_2 (ħ m : ℝ) (V : ℝ → E3 → ℝ) (ψ : ℝ → E3 → ℂ)
    (hψ : ContDiff ℝ 2 (fun p : ℝ × E3 => ψ p.1 p.2)) (hS : TDSE ħ m V ψ) (t : ℝ) (x : E3) :
    -Complex.I * ħ * deriv (fun s => (starRingEnd ℂ) (ψ s x)) t
      = -(ħ ^ 2 / (2 * m)) * lapC (fun y => (starRingEnd ℂ) (ψ t y)) x
        + V t x * (starRingEnd ℂ) (ψ t x) := by
  have hx : ContDiff ℝ 2 (ψ t) := by
    have : ContDiff ℝ 2 (fun y : E3 => ((t, y) : ℝ × E3)) := contDiff_const.prodMk contDiff_id
    exact hψ.comp this
  have ht : ContDiff ℝ 2 (fun s => ψ s x) := by
    have : ContDiff ℝ 2 (fun s : ℝ => ((s, x) : ℝ × E3)) := contDiff_id.prodMk contDiff_const
    exact hψ.comp this
  have hxd : Differentiable ℝ (ψ t) := hx.differentiable (by norm_num)
  have hdx : ∀ k, Differentiable ℝ (fun y => dx (ψ t) k y) := by
    intro k
    have h3 : ContDiff ℝ 1 (fderiv ℝ (ψ t)) := hx.fderiv_right (by norm_num)
    exact (h3.clm_apply contDiff_const).differentiable (by norm_num)
  -- conj commutes with ∂_t and with the Laplacian
  have hdt : deriv (fun s => (starRingEnd ℂ) (ψ s x)) t = (starRingEnd ℂ) (deriv (fun s => ψ s x) t) :=
    (hasDerivAt_conj ((ht.differentiable (by norm_num)) t).hasDerivAt).deriv
  have hdxc : ∀ k, (fun y => dx (fun y => (starRingEnd ℂ) (ψ t y)) k y) =
      fun y => (starRingEnd ℂ) (dx (ψ t) k y) := by
    intro k; funext y; exact fderiv_conj_apply (hxd y) _
  have hlap : lapC (fun y => (starRingEnd ℂ) (ψ t y)) x = (starRingEnd ℂ) (lapC (ψ t) x) := by
    unfold lapC
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hdxc k]
    exact fderiv_conj_apply ((hdx k) x) _
  rw [hdt, hlap]
  have h := congrArg (starRingEnd ℂ) (hS t x)
  simp only [map_mul, map_add, map_neg, map_div₀, map_pow, Complex.conj_I, Complex.conj_ofReal,
    map_ofNat] at h
  linear_combination h

/-! ### W6 §2 -/

/-- W6-2-1 (W6 L48–58; CS L761–775), class B, P-W6-SRC (UNTRACED), P-W6-UGRAV (IMPORT): with
ρ_{m,i} = m_i|ψ_i|², the two double integrals are equal (constants out of the integrals; no
integrability is needed for this identity in Lean's integral). -/
theorem W6_2_1 (G m₁ m₂ : ℝ) (ψ₁ ψ₂ : E3 → ℂ) (R : E3) :
    -G * ∫ x, ∫ y, (m₁ * Complex.normSq (ψ₁ x)) * (m₂ * Complex.normSq (ψ₂ y)) / ‖x - y + R‖
      = Ugrav G m₁ m₂ (fun x => Complex.normSq (ψ₁ x)) (fun y => Complex.normSq (ψ₂ y)) R := by
  unfold Ugrav
  have : ∀ x, ∫ y, (m₁ * Complex.normSq (ψ₁ x)) * (m₂ * Complex.normSq (ψ₂ y)) / ‖x - y + R‖
      = (m₁ * m₂) * ∫ y, Complex.normSq (ψ₁ x) * Complex.normSq (ψ₂ y) / ‖x - y + R‖ := by
    intro x
    rw [← integral_const_mul]
    congr 1; funext y; ring
  simp_rw [this]
  rw [integral_const_mul]
  ring

/-! ### W6 §3 -/

/-- psiG² as a Gaussian: (πσ²)^{−3/2} e^{−r²/σ²}. -/
theorem psiG_sq (σ r : ℝ) (hσ : 0 < σ) :
    psiG σ r ^ 2 = (π * σ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-r ^ 2 / σ ^ 2) := by
  unfold psiG
  have hp : 0 < π * σ ^ 2 := by positivity
  rw [mul_pow, ← Real.rpow_natCast ((π * σ ^ 2) ^ (-(3 : ℝ) / 4)) 2, ← Real.rpow_mul hp.le,
    ← Real.exp_nat_mul]
  congr 2
  · norm_num
  · push_cast; field_simp

/-- W6-3-3 (W6 L87–89; CS L812–815), class A, P-W6-GAUSS, P-W6-SRC: m|ψ(r)|² = m(πσ²)^{−3/2}e^{−r²/σ²}. -/
theorem W6_3_3 (m σ r : ℝ) (hσ : 0 < σ) : m * psiG σ r ^ 2 = rhoM m σ r := by
  rw [psiG_sq σ r hσ, rhoM]; ring

/-- W6-3-2 (W6 L83–85; CS L806–809), class B, P-W6-GAUSS: the Gaussian packet is normalized,
∫ |(πσ²)^{−3/4} e^{−|x|²/(2σ²)}|² d³x = 1. -/
theorem W6_3_2 (σ : ℝ) (hσ : 0 < σ) : ∫ x : E3, psiG σ ‖x‖ ^ 2 = 1 := by
  have hb : 0 < 1 / σ ^ 2 := by positivity
  have hp : 0 < π * σ ^ 2 := by positivity
  have hg : ∫ x : E3, Real.exp (-(1 / σ ^ 2) * ‖x‖ ^ 2) = (π * σ ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin,
      show π / (1 / σ ^ 2) = π * σ ^ 2 by field_simp]
    norm_num
  have hpt : (fun x : E3 => psiG σ ‖x‖ ^ 2) =
      fun x => (π * σ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-(1 / σ ^ 2) * ‖x‖ ^ 2) := by
    funext x; rw [psiG_sq σ _ hσ]; congr 2; ring
  rw [hpt, integral_const_mul, hg, ← Real.rpow_add hp]
  norm_num

/-- The derivative of the error function: erf'(x) = (2/√π) e^{−x²} (FTC). -/
theorem hasDerivAt_erf (x : ℝ) : HasDerivAt erf (2 / Real.sqrt π * Real.exp (-x ^ 2)) x := by
  unfold erf
  have hc : Continuous fun t : ℝ => Real.exp (-t ^ 2) :=
    Real.continuous_exp.comp ((continuous_id.pow 2).neg)
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul _

/-- d/ds erf(s/a) = (2/√π) e^{−(s/a)²}/a. -/
theorem hasDerivAt_erf_div (a s : ℝ) :
    HasDerivAt (fun r => erf (r / a)) (2 / Real.sqrt π * Real.exp (-(s / a) ^ 2) / a) s := by
  have h1 : HasDerivAt (fun r : ℝ => r / a) (1 / a) s := (hasDerivAt_id' s).div_const a
  have h : HasDerivAt (fun r => erf (r / a)) (2 / Real.sqrt π * Real.exp (-(s / a) ^ 2) * (1 / a)) s :=
    HasDerivAt.comp (h₂ := erf) (h := fun r : ℝ => r / a) s (hasDerivAt_erf (s / a)) h1
  convert h using 1
  ring

/-- W6-3-9 (inside W6 L109), class B, P-MATH-ERF: −d/dd[−(Gm²/d) erf(d/(2σ))] is the printed F_d. -/
theorem W6_3_9 (G m σ d : ℝ) (hσ : 0 < σ) (hd : 0 < d) :
    -deriv (fun d => -(G * m ^ 2 / d) * erf (d / (2 * σ))) d = Fd G m σ d := by
  have he := hasDerivAt_erf_div (2 * σ) d
  have hi : HasDerivAt (fun d : ℝ => -(G * m ^ 2 / d)) (G * m ^ 2 / d ^ 2) d := by
    have := ((hasDerivAt_id' d).inv hd.ne').const_mul (-(G * m ^ 2))
    convert this using 1
    · funext y; simp [div_eq_mul_inv]
    · field_simp
  have h : HasDerivAt (fun d => -(G * m ^ 2 / d) * erf (d / (2 * σ)))
      (G * m ^ 2 / d ^ 2 * erf (d / (2 * σ)) + -(G * m ^ 2 / d) *
        (2 / Real.sqrt π * Real.exp (-(d / (2 * σ)) ^ 2) / (2 * σ))) d :=
    hi.mul he
  rw [h.deriv]
  unfold Fd
  have hpi : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  rw [show -(d / (2 * σ)) ^ 2 = -d ^ 2 / (4 * σ ^ 2) by ring]
  field_simp
  ring

/-- The radial Laplacian of −(Gm/s)·erf(s/a) at s = r > 0: (4Gm/(√π a³)) e^{−r²/a²}. -/
theorem radialLap_erf_pot (G m a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    radialLap (fun s => -(G * m / s) * erf (s / a)) r =
      4 * G * m / (Real.sqrt π * a ^ 3) * Real.exp (-r ^ 2 / a ^ 2) := by
  have hpi : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  -- first derivative at every s ≠ 0
  have hd1 : ∀ s, s ≠ 0 → HasDerivAt (fun s => -(G * m / s) * erf (s / a))
      (G * m / s ^ 2 * erf (s / a) - G * m / s * (2 / Real.sqrt π * Real.exp (-(s / a) ^ 2) / a)) s := by
    intro s hs
    have he := hasDerivAt_erf_div a s
    have hi : HasDerivAt (fun d : ℝ => -(G * m / d)) (G * m / s ^ 2) s := by
      have := ((hasDerivAt_id' s).inv hs).const_mul (-(G * m))
      convert this using 1
      · funext y; simp [div_eq_mul_inv]
      · field_simp
    have h : HasDerivAt (fun s => -(G * m / s) * erf (s / a))
        (G * m / s ^ 2 * erf (s / a) + -(G * m / s) * (2 / Real.sqrt π * Real.exp (-(s / a) ^ 2) / a)) s :=
      hi.mul he
    convert h using 1
    ring
  have hev : deriv (fun s => -(G * m / s) * erf (s / a)) =ᶠ[𝓝 r]
      (fun s => G * m / s ^ 2 * erf (s / a) - G * m / s * (2 / Real.sqrt π * Real.exp (-(s / a) ^ 2) / a)) := by
    filter_upwards [lt_mem_nhds hr] with s hs
    exact (hd1 s hs.ne').deriv
  -- second derivative at r
  have hd2 : HasDerivAt (fun s => G * m / s ^ 2 * erf (s / a) -
      G * m / s * (2 / Real.sqrt π * Real.exp (-(s / a) ^ 2) / a))
      (-(2 * G * m / r ^ 3) * erf (r / a) + G * m / r ^ 2 * (2 / Real.sqrt π * Real.exp (-(r / a) ^ 2) / a)
        - (-(G * m / r ^ 2) * (2 / Real.sqrt π * Real.exp (-(r / a) ^ 2) / a) +
          G * m / r * (2 / Real.sqrt π * (Real.exp (-(r / a) ^ 2) * (-(2 * (r / a)) / a)) / a))) r := by
    have he := hasDerivAt_erf_div a r
    have hinv2 : HasDerivAt (fun s : ℝ => G * m / s ^ 2) (-(2 * G * m / r ^ 3)) r := by
      have := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')).const_mul (G * m)
      convert this using 1
      · funext y; simp [div_eq_mul_inv]
      · field_simp; ring
    have hinv1 : HasDerivAt (fun s : ℝ => G * m / s) (-(G * m / r ^ 2)) r := by
      have := ((hasDerivAt_id' r).inv hr.ne').const_mul (G * m)
      convert this using 1
      · funext y; simp [div_eq_mul_inv]
      · field_simp
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(s / a) ^ 2))
        (Real.exp (-(r / a) ^ 2) * (-(2 * (r / a)) / a)) r := by
      have h1 : HasDerivAt (fun s : ℝ => -(s / a) ^ 2) (-(2 * (r / a)) / a) r := by
        have := (((hasDerivAt_id' r).div_const a).pow 2).neg
        convert this using 1; push_cast; ring
      exact h1.exp
    have hg : HasDerivAt (fun s : ℝ => 2 / Real.sqrt π * Real.exp (-(s / a) ^ 2) / a)
        (2 / Real.sqrt π * (Real.exp (-(r / a) ^ 2) * (-(2 * (r / a)) / a)) / a) r :=
      (hexp.const_mul _).div_const a
    have h : HasDerivAt (fun s => G * m / s ^ 2 * erf (s / a) -
        G * m / s * (2 / Real.sqrt π * Real.exp (-(s / a) ^ 2) / a))
        (-(2 * G * m / r ^ 3) * erf (r / a) + G * m / r ^ 2 * (2 / Real.sqrt π * Real.exp (-(r / a) ^ 2) / a)
          - (-(G * m / r ^ 2) * (2 / Real.sqrt π * Real.exp (-(r / a) ^ 2) / a) +
            G * m / r * (2 / Real.sqrt π * (Real.exp (-(r / a) ^ 2) * (-(2 * (r / a)) / a)) / a))) r :=
      (hinv2.mul he).sub (hinv1.mul hg)
    exact h
  unfold radialLap
  rw [hev.deriv_eq, hd2.deriv, (hd1 r hr.ne').deriv]
  rw [show -(r / a) ^ 2 = -r ^ 2 / a ^ 2 by ring]
  field_simp
  ring

/-- W6-3-4 (W6 L91–95; CS L818–824; RM L33, L175), class B, PF (E-01), decided: the stated
Φ_a = −(Gm/r)erf(r/(√2σ)) solves Poisson (P-W6-NPOIS, IMPORT) for the density
m(2πσ²)^{−3/2}e^{−r²/(2σ²)}; for the stated ρ_m the potential −(Gm/r)erf(r/σ) solves it. -/
theorem W6_3_4_computed (G m σ r : ℝ) (hσ : 0 < σ) (hr : 0 < r) :
    radialLap (PhiA G m σ) r
        = 4 * π * G * (m * (2 * π * σ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-r ^ 2 / (2 * σ ^ 2))) ∧
      radialLap (fun s => -(G * m / s) * erf (s / σ)) r = 4 * π * G * rhoM m σ r := by
  have hpi := Real.pi_pos
  have hsp : Real.sqrt π ^ 2 = π := Real.sq_sqrt hpi.le
  have hs0 : 0 < Real.sqrt π := Real.sqrt_pos.2 hpi
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · have h := radialLap_erf_pot G m (Real.sqrt 2 * σ) r (by positivity) hr
    rw [show PhiA G m σ = fun s => -(G * m / s) * erf (s / (Real.sqrt 2 * σ)) from rfl, h]
    -- (2πσ²)^{−3/2} = 1/(√2√πσ)³
    have hq : (2 * π * σ ^ 2) ^ (-(3 : ℝ) / 2) = 1 / ((Real.sqrt 2 * Real.sqrt π * σ) ^ 3) := by
      rw [show 2 * π * σ ^ 2 = (Real.sqrt 2 * Real.sqrt π * σ) ^ 2 by
        rw [mul_pow, mul_pow, h2, hsp]]
      exact Lemmas.rpow_neg_three_halves _ (by positivity)
    rw [hq, show -r ^ 2 / (Real.sqrt 2 * σ) ^ 2 = -r ^ 2 / (2 * σ ^ 2) by rw [mul_pow, h2]]
    generalize Real.sqrt π = b at hsp hs0 ⊢
    generalize Real.sqrt 2 = a at h2 hs2 ⊢
    rw [← hsp]
    field_simp
  · rw [radialLap_erf_pot G m σ r hσ hr, rhoM]
    have hq : (π * σ ^ 2) ^ (-(3 : ℝ) / 2) = 1 / ((Real.sqrt π * σ) ^ 3) := by
      rw [show π * σ ^ 2 = (Real.sqrt π * σ) ^ 2 by rw [mul_pow, hsp]]
      exact Lemmas.rpow_neg_three_halves _ (by positivity)
    rw [hq]
    generalize Real.sqrt π = b at hsp hs0 ⊢
    rw [← hsp]
    field_simp

/-- W6-3-4 (PF E-01): the printed relation ∇²Φ_a = 4πGρ_m fails at r = σ. -/
theorem W6_3_4_as_printed_fails (G m σ : ℝ) (hG : 0 < G) (hm : 0 < m) (hσ : 0 < σ) :
    ∃ r > 0, radialLap (PhiA G m σ) r ≠ 4 * π * G * rhoM m σ r := by
  refine ⟨σ, hσ, ?_⟩
  rw [(W6_3_4_computed G m σ σ hσ hσ).1, rhoM]
  have hpi := Real.pi_pos
  have hsp : Real.sqrt π ^ 2 = π := Real.sq_sqrt hpi.le
  have hs0 : 0 < Real.sqrt π := Real.sqrt_pos.2 hpi
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hA : (2 * π * σ ^ 2) ^ (-(3 : ℝ) / 2) = 1 / ((Real.sqrt 2 * Real.sqrt π * σ) ^ 3) := by
    rw [show 2 * π * σ ^ 2 = (Real.sqrt 2 * Real.sqrt π * σ) ^ 2 by rw [mul_pow, mul_pow, h2, hsp]]
    exact Lemmas.rpow_neg_three_halves _ (by positivity)
  have hB : (π * σ ^ 2) ^ (-(3 : ℝ) / 2) = 1 / ((Real.sqrt π * σ) ^ 3) := by
    rw [show π * σ ^ 2 = (Real.sqrt π * σ) ^ 2 by rw [mul_pow, hsp]]
    exact Lemmas.rpow_neg_three_halves _ (by positivity)
  rw [hA, hB, show -σ ^ 2 / (2 * σ ^ 2) = -(1 / 2) by field_simp,
    show -σ ^ 2 / σ ^ 2 = -1 by field_simp]
  have e1 : Real.exp (-1) = Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) := by
    rw [← Real.exp_add]; norm_num
  rw [e1]
  -- E = e^{−1/2} > 1/2, since e^{1/2} < 2 (e < 4)
  have hE : 1 / 2 < Real.exp (-(1 / 2)) := by
    have h5 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h6 := Real.exp_one_lt_d9
    have hlt : Real.exp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith
  generalize Real.exp (-(1 / 2)) = E at hE ⊢
  generalize Real.sqrt π = b at hsp hs0 ⊢
  generalize Real.sqrt 2 = a at h2 hs2 ⊢
  intro h
  -- cancel the common factor: E · a³ = 1, impossible with a > 1 and E > 1/2 (a³ = 2a > 2)
  have hK : 0 < 4 * π * G * m * E / (b * σ) ^ 3 := by
    have : 0 < E := by linarith
    positivity
  have h1 : 4 * π * G * (m * (1 / (a * b * σ) ^ 3) * E) =
      (4 * π * G * m * E / (b * σ) ^ 3) * (1 / a ^ 3) := by
    field_simp
  have h3 : 4 * π * G * (m * (1 / (b * σ) ^ 3) * (E * E)) = (4 * π * G * m * E / (b * σ) ^ 3) * E := by
    field_simp
  rw [h1, h3] at h
  have h4 := mul_left_cancel₀ hK.ne' h
  have ha3 : a ^ 3 = 2 * a := by rw [pow_succ, h2]
  rw [ha3] at h4
  have : E * (2 * a) = 1 := by field_simp at h4; linarith
  nlinarith

/-- W6-3-7 (W6 L103–105; CS L832–835; RM L75, L179), class B: lim_{r→0⁺} Φ_a(r) = −Gm√(2/π)/σ
for the stated Φ_a (strictly finite, bounded inversely by σ); for the stated ρ_m the centre value
would be −2Gm/(√πσ) (E-01). -/
theorem W6_3_7 (G m σ : ℝ) (hσ : 0 < σ) :
    Tendsto (PhiA G m σ) (𝓝[>] 0) (𝓝 (-G * m * Real.sqrt (2 / π) / σ)) := by
  set a := Real.sqrt 2 * σ with ha
  have ha0 : 0 < a := by positivity
  -- erf(r/a)/r → erf'(0)/a = 2/(√π a)
  have hslope : Tendsto (fun r : ℝ => erf (r / a) / r) (𝓝[≠] 0) (𝓝 (2 / Real.sqrt π / a)) := by
    have hd := hasDerivAt_erf_div a 0
    have h := hd.tendsto_slope_zero
    have herf0 : erf 0 = 0 := by simp [erf]
    simp only [zero_add, zero_div] at h
    refine (h.congr ?_).trans ?_
    · intro r; simp [smul_eq_mul, div_eq_inv_mul, herf0]
    · simp
  have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun r hr => (show (0:ℝ) < r from hr).ne'
  have h := (hslope.mono_left (nhdsWithin_mono (0 : ℝ) hsub)).const_mul (-(G * m))
  have hval : -(G * m) * (2 / Real.sqrt π / a) = -G * m * Real.sqrt (2 / π) / σ := by
    rw [ha, Real.sqrt_div' _ Real.pi_pos.le]
    have hpi : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [h22]
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [PhiA, a]
  ring

/-! ### W6 §11 -/

/-- W6-11-2 (W6 L367 → new L371; CS L1074), class B (UD E-42: the integrated identity, the only
one that holds): ∫R²Q d³x = (ħ²/2m)∫|∇R|² d³x with Q = −(ħ²/2m)∇²R/R, under the integrability
hypotheses of whole-space integration by parts (no boundary). -/
theorem W6_11_2 (ħ m : ℝ) (hm : 0 < m) (R : E3 → ℝ) (hR : ContDiff ℝ 2 R) (hpos : ∀ x, 0 < R x)
    (hi : ∀ k : Fin 3,
      Integrable (fun x => R x * fderiv ℝ (fun y => fderiv ℝ R y (EuclideanSpace.single k 1)) x
        (EuclideanSpace.single k 1)) ∧
      Integrable (fun x => fderiv ℝ R x (EuclideanSpace.single k 1) ^ 2) ∧
      Integrable (fun x => R x * fderiv ℝ R x (EuclideanSpace.single k 1))) :
    ∫ x, R x ^ 2 * (-(ħ ^ 2 / (2 * m)) * lap3 R x / R x)
      = ħ ^ 2 / (2 * m) * ∫ x, ∑ k : Fin 3, fderiv ℝ R x (EuclideanSpace.single k 1) ^ 2 := by
  have hRd : Differentiable ℝ R := hR.differentiable (by norm_num)
  have hdR : ∀ k : Fin 3, Differentiable ℝ (fun y => fderiv ℝ R y (EuclideanSpace.single k 1)) := by
    intro k
    have h3 : ContDiff ℝ 1 (fderiv ℝ R) := hR.fderiv_right (by norm_num)
    exact (h3.clm_apply contDiff_const).differentiable (by norm_num)
  have hpt : ∀ x, R x ^ 2 * (-(ħ ^ 2 / (2 * m)) * lap3 R x / R x) =
      -(ħ ^ 2 / (2 * m)) * ∑ k : Fin 3, R x * fderiv ℝ (fun y => fderiv ℝ R y (EuclideanSpace.single k 1)) x
        (EuclideanSpace.single k 1) := by
    intro x
    have := (hpos x).ne'
    rw [show R x ^ 2 * (-(ħ ^ 2 / (2 * m)) * lap3 R x / R x) = -(ħ ^ 2 / (2 * m)) * (R x * lap3 R x) by
      field_simp]
    unfold lap3
    rw [Finset.mul_sum]
  simp_rw [hpt]
  rw [integral_const_mul, integral_finsetSum _ (fun k _ => (hi k).1)]
  have hibp : ∀ k : Fin 3, ∫ x, R x * fderiv ℝ (fun y => fderiv ℝ R y (EuclideanSpace.single k 1)) x
      (EuclideanSpace.single k 1) = -∫ x, fderiv ℝ R x (EuclideanSpace.single k 1) ^ 2 := by
    intro k
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := R) (g := fun y => fderiv ℝ R y (EuclideanSpace.single k 1)) (v := EuclideanSpace.single k 1)
      (μ := volume) (by simpa [sq] using (hi k).2.1) (hi k).1 (hi k).2.2
      (fun x _ => hRd x) (fun x _ => hdR k x)
    rw [h]
    simp [sq]
  rw [Finset.sum_congr rfl (fun k _ => hibp k), integral_finsetSum _ (fun k _ => (hi k).2.1)]
  rw [Finset.sum_neg_distrib]
  ring

end GUT.WaveCore

/-! ### Axiom audit (generated by reports/scripts/add_print_axioms.py; do not edit) -/
#print axioms GUT.WaveCore.W6_1_1
#print axioms GUT.WaveCore.W6_1_4
#print axioms GUT.WaveCore.hasDerivAt_conj
#print axioms GUT.WaveCore.fderiv_conj_apply
#print axioms GUT.WaveCore.W6_1_3
#print axioms GUT.WaveCore.hasDerivAt_normSq
#print axioms GUT.WaveCore.continuity_core
#print axioms GUT.WaveCore.W6_1_5
#print axioms GUT.WaveCore.W6_CX_3
#print axioms GUT.WaveCore.W6_1_2
#print axioms GUT.WaveCore.W6_2_1
#print axioms GUT.WaveCore.psiG_sq
#print axioms GUT.WaveCore.W6_3_3
#print axioms GUT.WaveCore.W6_3_2
#print axioms GUT.WaveCore.hasDerivAt_erf
#print axioms GUT.WaveCore.hasDerivAt_erf_div
#print axioms GUT.WaveCore.W6_3_9
#print axioms GUT.WaveCore.radialLap_erf_pot
#print axioms GUT.WaveCore.W6_3_4_computed
#print axioms GUT.WaveCore.W6_3_4_as_printed_fails
#print axioms GUT.WaveCore.W6_3_7
#print axioms GUT.WaveCore.W6_11_2
-- end of axiom audit
