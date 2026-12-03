import Gemini.A.Defs

/-!
# Gemini · B · Reconstruction (contract D.6): Appendix C (2)

Agent B, prompt 2 (GEM-2B). Certified module: no `sorry`, no `admit`, no `axiom`, no
trust-expanding step; every theorem ends with `#print axioms`.

Source: `lean_package/source_markdown/Appendix_C__GR_Calculations_by_Integrating_Spacetime_Curvature_2.md`
(Appendix C (2); not edited by EDIT-1).

Premises (contract B.2). P-C2-P01 (MATH: a nondegenerate metric and its Levi-Civita connection),
P-C2-P03 (preparation and boundary data), P-C2-P04 (the selected metric family
ds² = −N(ℓ)²c²dt² + dℓ² + r(ℓ)²dΩ², N > 0), P-MATH-COORD (the package's own coordinate formulas,
`Coord` of `Gemini.A.Defs`). **P-C2-P05 is general relativity's comparison input (L3, IMPORT,
"Comparison-only geometric input and boundary", C2 L45)**: C_t = −2m/r³, C_s = −m/r³, m = GM/c²,
outward r' > 0 and N, r' → 1. The theorems C2_R8_1 … C2_R8_3 are therefore statements about the
comparison side; their agreement with the Schwarzschild exterior is a comparison, not a result
(rule 8). **P-C2-P06 is general relativity's, used without adoption (L3-USED, IMPORT)**: metric
proper time read as the clock and geodesics for test bodies and light, "in the stated comparison"
(C2 L46); it enters C2_R7_1, C2_R7_2, C2_R7_4 as the relations it supplies (dτ = N dt for held
clocks, c N dt = dℓ on a radial null curve, the normalization of the radial timelike curve), each
written as a named hypothesis. The package's own clock, ruler and light relations come from the
work integral (Curved Space V3, M2–M3; cross-link CS-6-1, CS-9.1-1), not from P-C2-P06.

C2's own scope statement (C2 L11, L27): "This is a curvature-to-metric calculation, not a
derivation of source curvature from conservation alone."
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Real Filter Topology MeasureTheory Set

namespace GUT.Reconstruction
open Coord

/-! ## Helpers (mathematics, not claims) -/

/-- ∂_μ of a function of the coordinate x₁ alone. -/
theorem pd_comp1 (φ : ℝ → ℝ) (x : X4) (hφ : DifferentiableAt ℝ φ (x 1)) (μ : Fin 4) :
    pd (fun y => φ (y 1)) μ x = if μ = 1 then deriv φ (x 1) else 0 := by
  have h : HasFDerivAt (fun y : X4 => φ (y 1))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ (x 1))).comp
        (ContinuousLinearMap.proj 1)) x :=
    (hφ.hasDerivAt.hasFDerivAt).comp x (hasFDerivAt_apply 1 x)
  rw [pd, h.fderiv]
  simp [Pi.single_apply, eq_comm]

theorem pd_const (a : ℝ) (x : X4) (μ : Fin 4) : pd (fun _ => a) μ x = 0 := by
  simp [pd]

/-- The inverse of a diagonal matrix with nonzero entries. -/
theorem inv_diag4 (v : Fin 4 → ℝ) (hv : ∀ i, v i ≠ 0) :
    (Matrix.diagonal v)⁻¹ = Matrix.diagonal (fun i => (v i)⁻¹) := by
  rw [Matrix.inv_eq_left_inv]
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i; exact inv_mul_cancel₀ (hv i)

/-! ## Class A -/

/-- C2-R7-1 (C2 L277–281; RT C2 L102–104), class A: with dτ = N dt for held clocks (P-C2-P06,
L3-USED) and equal coordinate-time offsets of successive crests on the static route,
dτ_B/dτ_A = N_B/N_A and ν_B/ν_A = N_A/N_B. -/
theorem C2_R7_1 (NA NB dt ν : ℝ) (hA : 0 < NA) (hB : 0 < NB) (hdt : 0 < dt) (hν : 0 < ν) :
    (NB * dt) / (NA * dt) = NB / NA ∧ (ν / (NB * dt)) / (ν / (NA * dt)) = NA / NB := by
  constructor <;> field_simp

/-- C2-R7-4 (C2 L285–287), class A: from the normalization −N²c²ṫ² + ℓ̇² = −c² and ṫ = ε/N²
(P-C2-P06, L3-USED), ℓ̇² = c²(ε²/N² − 1), and the local speed v = ℓ̇N/ε gives ε = N/√(1 − v²/c²). -/
theorem C2_R7_4 (N c ε td ld : ℝ) (hN : 0 < N) (hc : 0 < c) (hε : 0 < ε) (hεN : N < ε)
    (hnorm : -(N ^ 2) * c ^ 2 * td ^ 2 + ld ^ 2 = -(c ^ 2)) (htd : td = ε / N ^ 2) :
    ld ^ 2 = c ^ 2 * (ε ^ 2 / N ^ 2 - 1) ∧
      (0 < ld → ε = N / Real.sqrt (1 - (ld * N / ε) ^ 2 / c ^ 2)) := by
  have hld : ld ^ 2 = c ^ 2 * (ε ^ 2 / N ^ 2 - 1) := by
    subst htd
    have hN2 : N ^ 2 ≠ 0 := by positivity
    field_simp at hnorm ⊢
    linear_combination hnorm
  refine ⟨hld, fun hpos => ?_⟩
  have h1 : 1 - (ld * N / ε) ^ 2 / c ^ 2 = (N / ε) ^ 2 := by
    rw [div_pow, mul_pow, hld]
    field_simp
    ring
  rw [h1, Real.sqrt_sq (div_nonneg hN.le hε.le)]
  field_simp

/-- C2-R8-3 (C2 L293–297; RT C2 L98), class A: the substitution dℓ = dr/r' with
r' = √(1 − 2m/r), and the two component values R_0̂θ̂0̂θ̂ = N'r'/(Nr) = m/r³ (with N = r', N' = m/r²)
and R_θ̂φ̂θ̂φ̂ = (1 − r'²)/r² = 2m/r³. Comparison side (P-C2-P05, L3): the agreement with the
Schwarzschild exterior is a comparison, not a result. -/
theorem C2_R8_3 (m r : ℝ) (hm : 0 < m) (hr : 2 * m < r) :
    let v := Real.sqrt (1 - 2 * m / r)
    v ^ 2 = 1 - 2 * m / r ∧ (1 / v) ^ 2 = 1 / (1 - 2 * m / r) ∧
      (m / r ^ 2) * v / (v * r) = m / r ^ 3 ∧ (1 - v ^ 2) / r ^ 2 = 2 * m / r ^ 3 := by
  intro v
  have hr0 : 0 < r := by linarith
  have hpos : 0 < 1 - 2 * m / r := by
    rw [sub_pos, div_lt_one hr0]; exact hr
  have hv2 : v ^ 2 = 1 - 2 * m / r := Real.sq_sqrt hpos.le
  have hv : 0 < v := Real.sqrt_pos.mpr hpos
  refine ⟨hv2, ?_, ?_, ?_⟩
  · rw [div_pow, hv2, one_pow]
  · field_simp
  · rw [hv2]; field_simp; ring

/-! ## Class B -/

/-- C2-R5-1 (C2 L245–253; RT C2 L44), class B: for C¹ N > 0 and r > 0, the package's coordinate
formula for Γ (P-MATH-COORD) on diag(−N²c², 1, r², r² sin²θ) gives Γ^t_tℓ = N'/N, Γ^ℓ_tt = c²NN',
Γ^θ_θℓ = r'/r and Γ^ℓ_θθ = −rr'. -/
theorem C2_R5_1 (N r : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (hN : ContDiff ℝ 1 N) (hr : ContDiff ℝ 1 r)
    (x : X4) (hNx : 0 < N (x 1)) (hrx : 0 < r (x 1)) (hθ : 0 < x 2 ∧ x 2 < π) :
    let g := staticNl N r c
    let l := x 1
    Γ g x 0 0 1 = deriv N l / N l ∧ Γ g x 1 0 0 = c ^ 2 * N l * deriv N l ∧
      Γ g x 2 2 1 = deriv r l / r l ∧ Γ g x 1 2 2 = -(r l * deriv r l) := by
  intro g l
  simp only [l]
  have hsin : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hNd : DifferentiableAt ℝ N (x 1) := hN.differentiable (by norm_num) _
  have hrd : DifferentiableAt ℝ r (x 1) := hr.differentiable (by norm_num) _
  -- the entries of g as functions of the point
  have g00 : (fun y => g y 0 0) = fun y => (fun s => -(N s) ^ 2 * c ^ 2) (y 1) := by
    funext y; simp [g, staticNl]
  have g11 : (fun y => g y 1 1) = fun _ => (1 : ℝ) := by funext y; simp [g, staticNl]
  have g22 : (fun y => g y 2 2) = fun y => (fun s => r s ^ 2) (y 1) := by
    funext y; simp [g, staticNl]
  have goff : ∀ i j : Fin 4, i ≠ j → (fun y => g y i j) = fun _ => (0 : ℝ) := by
    intro i j hij; funext y; simp [g, staticNl, Matrix.diagonal_apply_ne _ hij]
  have hginv : ginv g x = Matrix.diagonal (fun i => (![-(N (x 1)) ^ 2 * c ^ 2, 1, r (x 1) ^ 2,
      r (x 1) ^ 2 * Real.sin (x 2) ^ 2] i)⁻¹) := by
    simp only [ginv, g, staticNl]
    apply inv_diag4
    intro i; fin_cases i <;> simp [hNx.ne', hrx.ne', hsin.ne', hc.ne']
  have dN2 : deriv (fun s => -(N s) ^ 2 * c ^ 2) (x 1) = -(2 * N (x 1) * deriv N (x 1)) * c ^ 2 := by
    have h : HasDerivAt (fun s => -(N s) ^ 2 * c ^ 2) (-(2 * N (x 1) * deriv N (x 1)) * c ^ 2) (x 1) :=
      ((hNd.hasDerivAt.pow 2).neg.mul_const (c ^ 2)).congr_deriv (by norm_num)
    exact h.deriv
  have dr2 : deriv (fun s => r s ^ 2) (x 1) = 2 * r (x 1) * deriv r (x 1) := by
    have h : HasDerivAt (fun s => r s ^ 2) (2 * r (x 1) * deriv r (x 1)) (x 1) :=
      (hrd.hasDerivAt.pow 2).congr_deriv (by norm_num)
    exact h.deriv
  have hNdiff : DifferentiableAt ℝ (fun s => -(N s) ^ 2 * c ^ 2) (x 1) :=
    ((hNd.pow 2).neg).mul_const _
  have hrdiff : DifferentiableAt ℝ (fun s => r s ^ 2) (x 1) := hrd.pow 2
  have P00 : ∀ μ, pd (fun y => g y 0 0) μ x =
      if μ = 1 then -(2 * N (x 1) * deriv N (x 1)) * c ^ 2 else 0 := by
    intro μ; rw [g00, pd_comp1 _ x hNdiff, dN2]
  have P22 : ∀ μ, pd (fun y => g y 2 2) μ x = if μ = 1 then 2 * r (x 1) * deriv r (x 1) else 0 := by
    intro μ; rw [g22, pd_comp1 _ x hrdiff, dr2]
  have P11 : ∀ μ, pd (fun y => g y 1 1) μ x = 0 := by intro μ; rw [g11, pd_const]
  have Poff : ∀ i j μ, i ≠ j → pd (fun y => g y i j) μ x = 0 := by
    intro i j μ hij; rw [goff i j hij, pd_const]
  have hN0 : N (x 1) ≠ 0 := hNx.ne'
  have hr0 : r (x 1) ≠ 0 := hrx.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Γ, hginv, Fin.sum_univ_four, Matrix.diagonal_apply]
    simp [P00, P11, P22, Poff]
    field_simp
  · simp only [Γ, hginv, Fin.sum_univ_four, Matrix.diagonal_apply]
    simp [P00, P11, P22, Poff]
    ring
  · simp only [Γ, hginv, Fin.sum_univ_four, Matrix.diagonal_apply]
    simp [P00, P11, P22, Poff]
    field_simp
  · simp only [Γ, hginv, Fin.sum_univ_four, Matrix.diagonal_apply]
    simp [P00, P11, P22, Poff]
    ring

/-- C2-R6-2 (C2 L273), class B: for C¹ r(ℓ) with inverse ℓ(r) and r' > 0, dℓ/dr = 1/r'(ℓ(r)),
so B(r) = 1/r'(ℓ) (the link to AB §6.1). -/
theorem C2_R6_2 (r ℓ : ℝ → ℝ) (ρ₀ : ℝ) (hr : ContDiff ℝ 1 r) (hinv : ∀ s, r (ℓ s) = s)
    (hℓ : DifferentiableAt ℝ ℓ ρ₀) (hpos : 0 < deriv r (ℓ ρ₀)) :
    deriv ℓ ρ₀ = 1 / deriv r (ℓ ρ₀) := by
  have h := ((hr.differentiable (by norm_num) (ℓ ρ₀)).hasDerivAt).comp ρ₀ hℓ.hasDerivAt
  have hid : (r ∘ ℓ) = id := funext hinv
  rw [hid] at h
  have h1 := h.unique (hasDerivAt_id ρ₀)
  field_simp
  linarith

/-- C2-R7-2 (C2 L283; RT C2 L104), class B: along an outward radial null curve c N dt = dℓ
(P-C2-P06, L3-USED, as the hypothesis `ht`), Δt = (1/c)∫₀^L dℓ/N. Here L is a proper length, not
2GM/c². -/
theorem C2_R7_2 (N t : ℝ → ℝ) (c L : ℝ) (hc : 0 < c) (hN : Continuous N) (hpos : ∀ l, 0 < N l)
    (ht : ∀ l, HasDerivAt t (1 / (c * N l)) l) :
    t L - t 0 = 1 / c * ∫ l in (0 : ℝ)..L, 1 / N l := by
  have hcont : Continuous fun l => 1 / (c * N l) :=
    continuous_const.div (continuous_const.mul hN) (fun l => (mul_pos hc (hpos l)).ne')
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun l _ => ht l)
    (hcont.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  congr 1; funext l
  have := (hpos l).ne'
  field_simp

/-- C2-R8-1 (C2 L291; RT C2 L94–96; RM L203), class B, comparison side (P-C2-P05, L3): for C² r(ℓ)
with r'' = m/r², r → ∞, r' → 1 and r' > 0: (r')² = 1 − 2m/r, so r' = √(1 − 2m/r). -/
theorem C2_R8_1 (m : ℝ) (hm : 0 < m) (r : ℝ → ℝ) (hr : ContDiff ℝ 2 r) (hpos : ∀ l, 2 * m < r l)
    (hode : ∀ l, deriv (deriv r) l = m / r l ^ 2) (hinf : Tendsto r atTop atTop)
    (hlim : Tendsto (deriv r) atTop (𝓝 1)) (hout : ∀ l, 0 < deriv r l) :
    ∀ l, deriv r l = Real.sqrt (1 - 2 * m / r l) := by
  have hr0 : ∀ l, 0 < r l := fun l => by linarith [hpos l]
  have hd : Differentiable ℝ r := hr.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv r) := by
    have := (contDiff_succ_iff_deriv (n := 1)).mp hr
    exact this.2.2.differentiable (by norm_num)
  -- E = r'² + 2m/r is constant
  let E := fun l => deriv r l ^ 2 + 2 * m / r l
  have hE : ∀ l, HasDerivAt E 0 l := by
    intro l
    have h1 : HasDerivAt (fun l => deriv r l ^ 2) (2 * deriv r l * (m / r l ^ 2)) l := by
      refine ((hd2 l).hasDerivAt.pow 2).congr_deriv ?_
      rw [hode l]; norm_num
    have h2 : HasDerivAt (fun l => 2 * m / r l) (-(2 * m) * deriv r l / r l ^ 2) l := by
      refine ((hasDerivAt_const l (2 * m)).div (hd l).hasDerivAt (hr0 l).ne').congr_deriv ?_
      ring
    convert h1.add h2 using 1
    field_simp [(hr0 l).ne']
    ring
  have hconst : ∀ l, E l = E 0 := fun l =>
    is_const_of_deriv_eq_zero (fun l => (hE l).differentiableAt) (fun l => (hE l).deriv) l 0
  have hElim : Tendsto E atTop (𝓝 1) := by
    have h1 : Tendsto (fun l => deriv r l ^ 2) atTop (𝓝 1) := by simpa using hlim.pow 2
    have h2 : Tendsto (fun l => 2 * m / r l) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp hinf).const_mul (2 * m)
      simpa [div_eq_mul_inv] using this
    simpa using h1.add h2
  have hE1 : E 0 = 1 := by
    have : Tendsto E atTop (𝓝 (E 0)) := by
      rw [show E = fun _ => E 0 from funext hconst]; exact tendsto_const_nhds
    exact tendsto_nhds_unique this hElim
  intro l
  have hl : deriv r l ^ 2 = 1 - 2 * m / r l := by
    have := hconst l; rw [hE1] at this; simp only [E] at this; linarith
  rw [← hl, Real.sqrt_sq (hout l).le]

/-- C2-R8-2 (C2 L293; RT C2 L94), class B, comparison side (P-C2-P05, L3): N and v = r' both
solve y'' + (2m/r³)y = 0; their Wronskian is constant and tends to 0, so N = v = r'. Hypotheses
beyond the contract's signature: `hout` (r' > 0, which P-C2-P05 states: "outward r' > 0"). N' → 0
is the hypothesis `hN'0` (E-22: CURV-P05 states only N, r' → 1). -/
theorem C2_R8_2 (m : ℝ) (hm : 0 < m) (r N : ℝ → ℝ) (hr : ContDiff ℝ 3 r) (hN : ContDiff ℝ 2 N)
    (hpos : ∀ l, 2 * m < r l) (hrode : ∀ l, deriv (deriv r) l = m / r l ^ 2)
    (hNode : ∀ l, deriv (deriv N) l = -(2 * m / r l ^ 3) * N l)
    (hN1 : Tendsto N atTop (𝓝 1)) (hN'0 : Tendsto (deriv N) atTop (𝓝 0))
    (hv1 : Tendsto (deriv r) atTop (𝓝 1)) (hinf : Tendsto r atTop atTop)
    (hout : ∀ l, 0 < deriv r l) :
    ∀ l, N l = deriv r l := by
  have hr0 : ∀ l, 0 < r l := fun l => by linarith [hpos l]
  have hrd : Differentiable ℝ r := hr.differentiable (by norm_num)
  have hrd2 : Differentiable ℝ (deriv r) := by
    have := (contDiff_succ_iff_deriv (n := 2)).mp hr
    exact this.2.2.differentiable (by norm_num)
  have hNd : Differentiable ℝ N := hN.differentiable (by norm_num)
  have hNd2 : Differentiable ℝ (deriv N) := by
    have := (contDiff_succ_iff_deriv (n := 1)).mp hN
    exact this.2.2.differentiable (by norm_num)
  -- W = N'v − Nv' with v' = m/r²
  let W := fun l => deriv N l * deriv r l - N l * (m / r l ^ 2)
  have hW : ∀ l, HasDerivAt W 0 l := by
    intro l
    have h1 : HasDerivAt (fun l => deriv N l * deriv r l)
        (-(2 * m / r l ^ 3) * N l * deriv r l + deriv N l * (m / r l ^ 2)) l := by
      refine ((hNd2 l).hasDerivAt.mul (hrd2 l).hasDerivAt).congr_deriv ?_
      rw [hNode l, hrode l]
    have h2 : HasDerivAt (fun l => N l * (m / r l ^ 2))
        (deriv N l * (m / r l ^ 2) + N l * (-(m * (2 * r l * deriv r l)) / (r l ^ 2) ^ 2)) l := by
      have hq : HasDerivAt (fun l => m / r l ^ 2) (-(m * (2 * r l * deriv r l)) / (r l ^ 2) ^ 2) l := by
        refine ((hasDerivAt_const l m).div ((hrd l).hasDerivAt.pow 2)
          (pow_ne_zero 2 (hr0 l).ne')).congr_deriv ?_
        norm_num
      exact (hNd l).hasDerivAt.mul hq
    convert h1.sub h2 using 1
    have := (hr0 l).ne'
    field_simp
    ring
  have hconst : ∀ l, W l = W 0 := fun l =>
    is_const_of_deriv_eq_zero (fun l => (hW l).differentiableAt) (fun l => (hW l).deriv) l 0
  have hWlim : Tendsto W atTop (𝓝 0) := by
    have h2 : Tendsto (fun l => m / r l ^ 2) atTop (𝓝 0) := by
      have hr2 : Tendsto (fun l => r l ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).comp hinf
      have := (tendsto_inv_atTop_zero.comp hr2).const_mul m
      simpa [div_eq_mul_inv, Function.comp] using this
    have := (hN'0.mul hv1).sub (hN1.mul h2)
    simpa using this
  have hW0 : ∀ l, W l = 0 := by
    have : Tendsto W atTop (𝓝 (W 0)) := by
      rw [show W = fun _ => W 0 from funext hconst]; exact tendsto_const_nhds
    intro l; rw [hconst l]; exact tendsto_nhds_unique this hWlim
  -- the ratio N/v is constant
  let Q := fun l => N l / deriv r l
  have hQ : ∀ l, HasDerivAt Q 0 l := by
    intro l
    have := (hNd l).hasDerivAt.div (hrd2 l).hasDerivAt (hout l).ne'
    convert this using 1
    rw [hrode l]
    have hw := hW0 l
    simp only [W] at hw
    have : deriv N l * deriv r l - N l * (m / r l ^ 2) = 0 := hw
    rw [this, zero_div]
  have hQc : ∀ l, Q l = Q 0 := fun l =>
    is_const_of_deriv_eq_zero (fun l => (hQ l).differentiableAt) (fun l => (hQ l).deriv) l 0
  have hQlim : Tendsto Q atTop (𝓝 1) := by
    have := hN1.div hv1 one_ne_zero
    rw [div_one] at this
    exact this
  have hQ1 : Q 0 = 1 := by
    have : Tendsto Q atTop (𝓝 (Q 0)) := by
      rw [show Q = fun _ => Q 0 from funext hQc]; exact tendsto_const_nhds
    exact tendsto_nhds_unique this hQlim
  intro l
  have := hQc l
  rw [hQ1] at this
  simp only [Q] at this
  field_simp [(hout l).ne'] at this
  linarith

/-- C2-R9-1 (C2 L299–303), class B: for C² N > 0 and a = c²N'/N, the Riccati-type equation
a' = c²C_t − a²/c² with C_t := N''/N, and N(ℓ) = N_A exp[(1/c²)∫₀^ℓ a(s)ds]. -/
theorem C2_R9_1 (N : ℝ → ℝ) (c NA : ℝ) (hc : 0 < c) (hN : ContDiff ℝ 2 N) (hpos : ∀ l, 0 < N l)
    (h0 : N 0 = NA) (l : ℝ) :
    let a := fun s => c ^ 2 * deriv N s / N s
    deriv a l = c ^ 2 * (deriv (deriv N) l / N l) - a l ^ 2 / c ^ 2 ∧
      N l = NA * Real.exp (1 / c ^ 2 * ∫ s in (0 : ℝ)..l, a s) := by
  intro a
  have hNd : Differentiable ℝ N := hN.differentiable (by norm_num)
  have hc1 : ContDiff ℝ 1 (deriv N) := ((contDiff_succ_iff_deriv (n := 1)).mp hN).2.2
  have hNd2 : Differentiable ℝ (deriv N) := hc1.differentiable (by norm_num)
  have hc0 : c ≠ 0 := hc.ne'
  constructor
  · have h : HasDerivAt a ((c ^ 2 * deriv (deriv N) l * N l - c ^ 2 * deriv N l * deriv N l) /
        N l ^ 2) l :=
      ((hNd2 l).hasDerivAt.const_mul (c ^ 2)).div (hNd l).hasDerivAt (hpos l).ne'
    rw [h.deriv]
    have := (hpos l).ne'
    simp only [a]
    field_simp
  · have hlog : ∀ s, HasDerivAt (fun s => c ^ 2 * Real.log (N s)) (a s) s := by
      intro s
      have := ((hNd s).hasDerivAt.log (hpos s).ne').const_mul (c ^ 2)
      convert this using 1
      simp only [a]; ring
    have hacont : Continuous a :=
      (continuous_const.mul hc1.continuous).div hNd.continuous (fun s => (hpos s).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hlog s)
      (hacont.intervalIntegrable _ _)]
    have : 1 / c ^ 2 * (c ^ 2 * Real.log (N l) - c ^ 2 * Real.log (N 0)) =
        Real.log (N l) - Real.log (N 0) := by field_simp
    rw [this, Real.exp_sub, Real.exp_log (hpos l), Real.exp_log (hpos 0), ← h0]
    have := (hpos 0).ne'
    field_simp

/-- C2-R11-1 (C2 L311–313), class B, k > 0: J(s) = sin(√k s)/√k satisfies
J(L) = L − ∫₀^L (L − s)kJ(s)ds. (The Simpson run of the source is a report of a computation and is
not checked here.) -/
theorem C2_R11_1 (k L : ℝ) (hk : 0 < k) :
    let J := fun s => Real.sin (Real.sqrt k * s) / Real.sqrt k
    J L = L - ∫ s in (0 : ℝ)..L, (L - s) * k * J s := by
  intro J
  obtain ⟨w, hw0, rfl⟩ : ∃ w : ℝ, 0 < w ∧ k = w ^ 2 :=
    ⟨Real.sqrt k, Real.sqrt_pos.mpr hk, (Real.sq_sqrt hk.le).symm⟩
  have hJ : ∀ s, J s = Real.sin (w * s) / w := fun s => by simp only [J, Real.sqrt_sq hw0.le]
  simp only [hJ]
  have hF : ∀ s, HasDerivAt (fun s => (s - L) * Real.cos (w * s) - Real.sin (w * s) / w)
      ((L - s) * w ^ 2 * (Real.sin (w * s) / w)) s := by
    intro s
    have h1 : HasDerivAt (fun s => w * s) w s := by simpa using (hasDerivAt_id' s).const_mul w
    have hc := (Real.hasDerivAt_cos (w * s)).comp s h1
    have hs := (Real.hasDerivAt_sin (w * s)).comp s h1
    have hl : HasDerivAt (fun s => s - L) 1 s := (hasDerivAt_id' s).sub_const L
    refine ((hl.mul hc).sub (hs.div_const w)).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
    ring
  have hcont : Continuous fun s => (L - s) * w ^ 2 * (Real.sin (w * s) / w) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s) (hcont.intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, Real.sin_zero, Real.cos_zero, zero_div, zero_mul, mul_one]
  ring

/-- C2-R11-1, k = 0: J(s) = s. -/
theorem C2_R11_1_zero (L : ℝ) : L = L - ∫ s in (0 : ℝ)..L, (L - s) * 0 * s := by simp

/-- C2-R11-1, k < 0: J(s) = sinh(√(−k) s)/√(−k). -/
theorem C2_R11_1_neg (k L : ℝ) (hk : k < 0) :
    let J := fun s => Real.sinh (Real.sqrt (-k) * s) / Real.sqrt (-k)
    J L = L - ∫ s in (0 : ℝ)..L, (L - s) * k * J s := by
  intro J
  have hk' : 0 < -k := by linarith
  obtain ⟨w, hw0, hkw⟩ : ∃ w : ℝ, 0 < w ∧ -k = w ^ 2 :=
    ⟨Real.sqrt (-k), Real.sqrt_pos.mpr hk', (Real.sq_sqrt hk'.le).symm⟩
  have hJ : ∀ s, J s = Real.sinh (w * s) / w := fun s => by
    simp only [J, hkw, Real.sqrt_sq hw0.le]
  simp only [hJ]
  have hk2 : k = -w ^ 2 := by linarith
  have hF : ∀ s, HasDerivAt (fun s => -((L - s) * Real.cosh (w * s) + Real.sinh (w * s) / w))
      ((L - s) * k * (Real.sinh (w * s) / w)) s := by
    intro s
    have h1 : HasDerivAt (fun s => w * s) w s := by simpa using (hasDerivAt_id' s).const_mul w
    have hc := (Real.hasDerivAt_cosh (w * s)).comp s h1
    have hs := (Real.hasDerivAt_sinh (w * s)).comp s h1
    have hl : HasDerivAt (fun s => L - s) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub L
    refine (((hl.mul hc).add (hs.div_const w)).neg).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [hk2]
    field_simp
    ring
  have hcont : Continuous fun s => (L - s) * k * (Real.sinh (w * s) / w) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s) (hcont.intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, zero_mul, Real.sinh_zero, Real.cosh_zero, zero_div, add_zero,
    mul_one, neg_neg]
  ring

end GUT.Reconstruction

#print axioms GUT.Reconstruction.pd_comp1
#print axioms GUT.Reconstruction.pd_const
#print axioms GUT.Reconstruction.inv_diag4
#print axioms GUT.Reconstruction.C2_R7_1
#print axioms GUT.Reconstruction.C2_R7_4
#print axioms GUT.Reconstruction.C2_R8_3
#print axioms GUT.Reconstruction.C2_R5_1
#print axioms GUT.Reconstruction.C2_R6_2
#print axioms GUT.Reconstruction.C2_R7_2
#print axioms GUT.Reconstruction.C2_R8_1
#print axioms GUT.Reconstruction.C2_R8_2
#print axioms GUT.Reconstruction.C2_R9_1
#print axioms GUT.Reconstruction.C2_R11_1
#print axioms GUT.Reconstruction.C2_R11_1_zero
#print axioms GUT.Reconstruction.C2_R11_1_neg
