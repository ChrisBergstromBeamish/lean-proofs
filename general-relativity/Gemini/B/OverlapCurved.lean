import Gemini.A.Defs
import Gemini.B.Data

/-!
# Gemini · B · OverlapCurved (contract D.8): Appendix B

Agent B, prompt 2 (GEM-2B). Certified module: no `sorry`, no `admit`, no `axiom`, no
trust-expanding step; every theorem ends with `#print axioms`.

Source: `edited_2026-11-29/Appendix_B__Gravity_from_Wave-Weighted_Overlap_in_Curved_Space.md` (EDIT-1
changed only L169, the item of AB-10-1, class D; no shift).

Premises (contract B.2): P-AB-GEOM (a prescribed, smooth, positive-definite, time-independent
spatial metric γ_ij; UNTRACED), P-AB-SRC (the response is sourced by μ = Σ_a m_a|ψ_a|²; UNTRACED),
P-AB-HPHI (the functional H_Φ, "an additional physical postulate"; UNTRACED), P-AB-SPH (spherical
symmetry; preparation), P-AB-BOUND (vanishing surface terms; technical, read as the integrability
conditions `IBPClass`), P-AB-SP (the Schrödinger–Poisson dynamics; IMPORT), P-AB-CAL (λ = 4πG fixed
by Newton's G; IMPORT, an anchor), P-AB-ACT (the action S; UNTRACED), P-L1-PROB (normalization;
IMPORT). Each enters as a named hypothesis of the theorem that uses it.

Appendix B's block (msg_825): this module, with `Gemini.A.Defs` and `Gemini.B.Data`, builds on its
own (`lake build Gemini.B.OverlapCurved`); its uncertified goals are in
`Gemini.B.OverlapCurvedTargets`. The shared steps (written once, msg_810): the C¹ regularity of
det γ, γ⁻¹ and √γ; γ^{ij}∂_iΦ∂_jΨ√γ = Σ∂_iΦ·√γγ^{ij}∂_jΨ and its symmetry; whole-space integration by
parts in each coordinate direction; the fundamental lemma for continuous functions on an open set of
ℝ³ and on ℝ × ℝ³; the space slices of functions of (t, x); the product and chain rules for Δ_γ.
Test functions are C^∞, written `ContDiff ℝ (⊤ : ℕ∞)`: at the pinned mathlib a bare `⊤` in
`ContDiff ℝ ⊤` is ω, the analytic class, for which the contract's stationarity hypotheses would hold
vacuously (D31).

The author's words on flux (HINT, 28 November 2026): "What is a flux? Our framework doesn't require
it." The surface integral of AB-6-4 (ii) is formalized as the integral of the radial component over
S_r; its "flux" wording is UNTRACED, and no later claim uses it. AB-9-3's same-time constraint is
the package's own (rule 8, contract B.7): AB L169 as edited names a finite propagation speed as
general relativity's premise, a comparison benchmark, not a requirement here.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Real Filter Topology MeasureTheory Set

namespace GUT.OverlapCurved
open WaveCore

/-- A prescribed spatial metric on a chart of ℝ³ (P-AB-GEOM). -/
structure SpatialMetric where
  γ : E3 → Matrix (Fin 3) (Fin 3) ℝ
  hsmooth : ∀ i j, ContDiff ℝ 1 (fun x => γ x i j)
  hsymm : ∀ x, (γ x).transpose = γ x

/-- ∂_i f at x. -/
noncomputable def pdx (f : E3 → ℝ) (i : Fin 3) (x : E3) : ℝ := fderiv ℝ f x (EuclideanSpace.single i 1)
/-- √γ = √det γ_ij. -/
noncomputable def sqrtg (g : SpatialMetric) (x : E3) : ℝ := Real.sqrt (g.γ x).det
/-- √γ γ^{ij}∂_jΦ. -/
noncomputable def wgrad (g : SpatialMetric) (Φ : E3 → ℝ) (i : Fin 3) (x : E3) : ℝ :=
  sqrtg g x * ∑ j, (g.γ x)⁻¹ i j * pdx Φ j x
/-- Δ_γΦ = (1/√γ)∂_i(√γ γ^{ij}∂_jΦ) (AB L63). -/
noncomputable def lapG (g : SpatialMetric) (Φ : E3 → ℝ) (x : E3) : ℝ :=
  (sqrtg g x)⁻¹ * ∑ i, pdx (wgrad g Φ i) i x
/-- γ^{ij}∂_iΦ∂_jΨ. -/
noncomputable def gradG (g : SpatialMetric) (Φ Ψ : E3 → ℝ) (x : E3) : ℝ :=
  ∑ i, ∑ j, (g.γ x)⁻¹ i j * pdx Φ i x * pdx Ψ j x
/-- Δ_γ on complex-valued ψ, componentwise. -/
noncomputable def lapGC (g : SpatialMetric) (ψ : E3 → ℂ) (x : E3) : ℂ :=
  (lapG g (fun y => (ψ y).re) x : ℂ) + Complex.I * (lapG g (fun y => (ψ y).im) x : ℂ)
/-- dV_γ = √γ d³x. -/
noncomputable def volG (g : SpatialMetric) : Measure E3 :=
  volume.withDensity (fun x => ENNReal.ofReal (sqrtg g x))
/-- H_Φ[Φ; μ] (P-AB-HPHI, AB L49). -/
noncomputable def HPhi (g : SpatialMetric) (lam : ℝ) (μ Φ : E3 → ℝ) : ℝ :=
  ∫ x, (gradG g Φ Φ x / (2 * lam) + μ x * Φ x) * sqrtg g x
/-- P-AB-BOUND read as the integrability conditions of whole-space integration by parts. -/
def IBPClass (g : SpatialMetric) (Φ Ψ : E3 → ℝ) : Prop :=
  ∀ i, Integrable (fun x => Φ x * wgrad g Ψ i x) ∧ Integrable (fun x => pdx Φ i x * wgrad g Ψ i x) ∧
    Integrable (fun x => Φ x * pdx (wgrad g Ψ i) i x)

/-- Helper: a coordinate of E3 is a smooth function. -/
theorem contDiff_coord (i : Fin 3) {n : WithTop ℕ∞} : ContDiff ℝ n (fun q : E3 => q i) :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff

/-- AB §6.1 in the chart (r, θ, φ) = (q 0, q 1, q 2): diag(B(r)², r², r² sin²θ). -/
noncomputable def sphB (B : ℝ → ℝ) (hB : ContDiff ℝ 1 B) : SpatialMetric where
  γ := fun q => Matrix.diagonal ![B (q 0) ^ 2, q 0 ^ 2, q 0 ^ 2 * Real.sin (q 1) ^ 2]
  hsmooth := by
    intro i j
    by_cases hij : i = j
    · subst hij
      fin_cases i
      · simpa using (hB.comp (contDiff_coord 0)).pow 2
      · simpa using (contDiff_coord 0 (n := 1)).pow 2
      · simpa using ((contDiff_coord 0 (n := 1)).pow 2).mul
          ((Real.contDiff_sin.comp (contDiff_coord 1)).pow 2)
    · simp only [Matrix.diagonal_apply_ne _ hij]; exact contDiff_const
  hsymm := fun q => Matrix.diagonal_transpose _

/-! ## Class A -/

/-- AB-1-1 (AB L19, L25), class A: the probability density relative to physical volume,
∫_Ω|ψ|²dV_γ = ∫_Ω √γ|ψ|² d³x. -/
theorem AB_1_1 (g : SpatialMetric) (hpd : ∀ x, (g.γ x).PosDef) (ψ : E3 → ℂ) (Ω : Set E3)
    (hΩ : MeasurableSet Ω) :
    ∫ x in Ω, Complex.normSq (ψ x) ∂(volG g) = ∫ x in Ω, sqrtg g x * Complex.normSq (ψ x) := by
  have hcont : Continuous (sqrtg g) := by
    unfold sqrtg
    refine (Continuous.matrix_det ?_).sqrt
    exact continuous_pi fun i => continuous_pi fun j => (g.hsmooth i j).continuous
  have hmeas : Measurable fun x => (sqrtg g x).toNNReal :=
    (continuous_real_toNNReal.comp hcont).measurable
  have hd : (fun x => ENNReal.ofReal (sqrtg g x)) = fun x => (((sqrtg g x).toNNReal : NNReal) : ENNReal) :=
    rfl
  rw [volG, restrict_withDensity hΩ, hd, integral_withDensity_eq_integral_smul hmeas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [NNReal.smul_def, smul_eq_mul]
  rw [Real.coe_toNNReal (sqrtg g x) (Real.sqrt_nonneg _)]

/-- AB-7-4 (AB L131–133), class A, with λ = 4πG (P-AB-CAL, IMPORT: λ is fixed by the Newtonian
constant G): a = −dΦ/dℓ = −GM/r², F = −GMm/r². -/
theorem AB_7_4 (G M m r dΦdl : ℝ) (hr : 0 < r) (h : dΦdl = 4 * π * G * M / (4 * π * r ^ 2)) :
    -dΦdl = -(G * M / r ^ 2) ∧ m * -dΦdl = -(G * M * m / r ^ 2) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have h' : dΦdl = G * M / r ^ 2 := by rw [h]; field_simp
  constructor
  · rw [h']
  · rw [h']; ring

/-- AB-9-2 (AB L159), class A: for a symmetric bilinear form Q, d/dε ½Q(μ + εν, μ + εν)|₀ = Q(μ, ν)
("without any factor-of-two discrepancy"). -/
theorem AB_9_2 {E : Type*} [AddCommGroup E] [Module ℝ E] (Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hQ : ∀ a b, Q a b = Q b a) (μ ν : E) :
    HasDerivAt (fun ε : ℝ => (1 / 2) * Q (μ + ε • ν) (μ + ε • ν)) (Q μ ν) 0 := by
  have h : (fun ε : ℝ => (1 / 2) * Q (μ + ε • ν) (μ + ε • ν)) =
      fun ε => (1 / 2) * Q μ μ + ε * Q μ ν + ε ^ 2 * ((1 / 2) * Q ν ν) := by
    funext ε
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hQ ν μ]; ring
  rw [h]
  have := (((hasDerivAt_id' (0 : ℝ)).mul_const (Q μ ν)).const_add ((1 / 2) * Q μ μ)).add
    (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const ((1 / 2) * Q ν ν))
  convert this using 1
  simp

/-- AB-11-2 (AB L192–205), class A: every defining equation of AB is dimensionally homogeneous
with the printed assignments (exponent vectors (M, L, T) in ℚ³, generated from AB L196–205 into
`Gemini.B.Data`); m, L, T are the base dimensions. The relations are: ρ = |ψ|²; μ = Σm|ψ|²;
Δ_γΦ = λμ; λ = 4πG; ∇Φ; dΦ/dℓ = λM/(4πr²); M(r) = 4π∫μBs²ds; Q = −(ℏ²/2m)Δ√ρ/√ρ; the three terms
of the Hamilton–Jacobi equation ∂_tS, |∇S|²/(2m), mΦ; and two terms of the action S. -/
theorem AB_11_2 :
    let ψ := BData.ab_dim_psi; let ρ := BData.ab_dim_rho; let μ := BData.ab_dim_mu
    let Φ := BData.ab_dim_Phi; let lam := BData.ab_dim_lam; let G := BData.ab_dim_G
    let S := BData.ab_dim_S; let Q := BData.ab_dim_Q; let gΦ := BData.ab_dim_gradPhi
    let Mr := BData.ab_dim_Mr
    let m : ℚ × ℚ × ℚ := (1, 0, 0); let L : ℚ × ℚ × ℚ := (0, 1, 0); let T : ℚ × ℚ × ℚ := (0, 0, 1)
    ρ = 2 • ψ ∧ μ = m + ρ ∧ Φ - 2 • L = lam + μ ∧ lam = G ∧ gΦ = Φ - L ∧
      Φ - L = lam + Mr - 2 • L ∧ Mr = μ + 3 • L ∧ Mr = m ∧
      Q = 2 • S - m - 2 • L ∧ S - T = Q ∧ 2 • (S - L) - m = Q ∧
      m + Φ = Q ∧ T + 3 • L + (S + 2 • ψ - T) = S ∧ T + 3 • L + (2 • (Φ - L) - lam) = S := by
  intro ψ ρ μ Φ lam G S Q gΦ Mr m L T
  simp only [ψ, ρ, μ, Φ, lam, G, S, Q, gΦ, Mr, m, L, T, BData.ab_dim_psi, BData.ab_dim_rho,
    BData.ab_dim_mu, BData.ab_dim_Phi, BData.ab_dim_lam, BData.ab_dim_G, BData.ab_dim_S,
    BData.ab_dim_Q, BData.ab_dim_gradPhi, BData.ab_dim_Mr, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul]
  norm_num

/-- AB-11-3: the centred difference of AB-8-3's Φ (data of AB L209–211 in `Gemini.B.Data`). -/
def PhiAB (r : ℚ) : ℚ := -BData.ab_GM * (1 / r + BData.ab_b / (2 * r ^ 2))
/-- The centred difference with h = 10⁻⁵ r, divided by B(r) = 1 + b/r. -/
def numForce (r : ℚ) : ℚ :=
  (PhiAB (r + BData.ab_hfac * r) - PhiAB (r - BData.ab_hfac * r)) / (2 * (BData.ab_hfac * r)) /
    (1 + BData.ab_b / r)

/-- AB-11-3 (AB L207–222), class A: in exact rational arithmetic, at the four table radii (AB
L216–219), the centred difference differs from GM/r² by a relative amount < 2·10⁻¹⁰; each printed
"Computed" entry lies within half a unit of its last digit (5·10⁻¹⁰) of the computed value; and each
printed "Analytic" entry within 5·10⁻¹⁰ of GM/r². A numerical check, not a proof over a domain
(AB_8_3 is the general identity). -/
theorem AB_11_3 :
    (∀ r ∈ ({BData.ab_r0, BData.ab_r1, BData.ab_r2, BData.ab_r3} : Finset ℚ),
      |numForce r - BData.ab_GM / r ^ 2| < BData.ab_relTol * (BData.ab_GM / r ^ 2)) ∧
    |numForce BData.ab_r0 - BData.ab_computed0| < BData.ab_printTol ∧
    |numForce BData.ab_r1 - BData.ab_computed1| < BData.ab_printTol ∧
    |numForce BData.ab_r2 - BData.ab_computed2| < BData.ab_printTol ∧
    |numForce BData.ab_r3 - BData.ab_computed3| < BData.ab_printTol ∧
    |BData.ab_analytic0 - BData.ab_GM / BData.ab_r0 ^ 2| < BData.ab_printTol ∧
    |BData.ab_analytic1 - BData.ab_GM / BData.ab_r1 ^ 2| < BData.ab_printTol ∧
    |BData.ab_analytic2 - BData.ab_GM / BData.ab_r2 ^ 2| < BData.ab_printTol ∧
    |BData.ab_analytic3 - BData.ab_GM / BData.ab_r3 ^ 2| < BData.ab_printTol := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  simp only [numForce, PhiAB, BData.ab_GM, BData.ab_b, BData.ab_hfac, BData.ab_r0, BData.ab_r1,
    BData.ab_r2, BData.ab_r3, BData.ab_relTol, BData.ab_printTol, BData.ab_computed0,
    BData.ab_computed1, BData.ab_computed2, BData.ab_computed3, BData.ab_analytic0,
    BData.ab_analytic1, BData.ab_analytic2, BData.ab_analytic3]
  norm_num [abs_lt]

/-- AB-11-3, PF (E-15): the column headed "Computed −dΦ/dℓ" lists positive values, which are
+dΦ/dℓ = GM/r² > 0, while AB-8-1 gives −dΦ/dℓ = −GM/r² < 0: a label inconsistency, not a numerical
failure (the values agree with GM/r², AB_11_3). -/
theorem AB_11_3_label_as_printed_fails :
    (∀ r ∈ ({BData.ab_r0, BData.ab_r1, BData.ab_r2, BData.ab_r3} : Finset ℚ),
      0 < numForce r ∧ -(BData.ab_GM / r ^ 2) < 0) ∧
    0 < BData.ab_computed0 ∧ 0 < BData.ab_computed1 ∧ 0 < BData.ab_computed2 ∧ 0 < BData.ab_computed3 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  simp only [numForce, PhiAB, BData.ab_GM, BData.ab_b, BData.ab_hfac, BData.ab_r0, BData.ab_r1,
    BData.ab_r2, BData.ab_r3, BData.ab_computed0, BData.ab_computed1, BData.ab_computed2,
    BData.ab_computed3]
  norm_num

/-! ## Class B -/

/-- AB-1-2 (AB L27–29), class B: μ = Σ_a m_a|ψ_a|² with ∫ρ_a dV_γ = 1 for each a (P-AB-SRC,
P-L1-PROB) gives ∫μ dV_γ = Σ_a m_a. -/
theorem AB_1_2 {n : ℕ} (g : SpatialMetric) (m : Fin n → ℝ) (ψ : Fin n → E3 → ℂ)
    (hint : ∀ a, Integrable (fun x => Complex.normSq (ψ a x)) (volG g))
    (hn : ∀ a, ∫ x, Complex.normSq (ψ a x) ∂(volG g) = 1) :
    ∫ x, (∑ a, m a * Complex.normSq (ψ a x)) ∂(volG g) = ∑ a, m a := by
  rw [integral_finsetSum _ (fun a _ => (hint a).const_mul (m a))]
  simp only [integral_const_mul, hn, mul_one]

/-- AB-5-4 (AB L83–85), its double-integral step, class B: with Φ_B = −λ∫K μ_B dV_γ, the mutual
energy ∫μ_AΦ_B dV_γ is the stated double integral. (The existence, uniqueness and symmetry of the
Green kernel K_γ under P-AB-DOMAIN are class C-ML, E-49, in `Gemini.B.Targets`.) As formalized the
step is an iterated integral and needs no Fubini exchange: the hypothesis `hint` is not used. -/
theorem AB_5_4_fubini (g : SpatialMetric) (lam mA mB : ℝ) (K : E3 → E3 → ℝ) (ψA ψB : E3 → ℂ)
    (ΦB : E3 → ℝ) (hΦB : ∀ x, ΦB x = -lam * ∫ y, K x y * (mB * Complex.normSq (ψB y)) * sqrtg g y)
    (hint : Integrable (fun p : E3 × E3 => Complex.normSq (ψA p.1) * K p.1 p.2 *
      Complex.normSq (ψB p.2) * sqrtg g p.1 * sqrtg g p.2)) :
    ∫ x, mA * Complex.normSq (ψA x) * ΦB x * sqrtg g x
      = -lam * mA * mB * ∫ x, ∫ y, Complex.normSq (ψA x) * K x y * Complex.normSq (ψB y) *
          sqrtg g x * sqrtg g y := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [hΦB]
  have hc : ∀ (c : ℝ) (F : E3 → ℝ), c * ∫ y, F y = ∫ y, c * F y := fun c F =>
    (integral_const_mul c F).symm
  rw [show mA * Complex.normSq (ψA x) * (-lam * ∫ y, K x y * (mB * Complex.normSq (ψB y)) * sqrtg g y) *
      sqrtg g x = (mA * Complex.normSq (ψA x) * (-lam) * sqrtg g x) *
        ∫ y, K x y * (mB * Complex.normSq (ψB y)) * sqrtg g y by ring, hc, hc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  ring

/-- AB-6-1 (AB L93), class B: det diag(B², r², r²sin²θ) = B²r⁴sin²θ, √γ = Br² sin θ on 0 < θ < π,
and ∫₀^π∫₀^{2π} r² sin θ dφ dθ = 4πr² (r is the areal radius). -/
theorem AB_6_1 (B r θ : ℝ) (hB : 0 < B) (hr : 0 < r) (hθ : 0 < θ ∧ θ < π) :
    (Matrix.diagonal ![B ^ 2, r ^ 2, r ^ 2 * Real.sin θ ^ 2]).det = B ^ 2 * r ^ 4 * Real.sin θ ^ 2 ∧
      Real.sqrt (B ^ 2 * r ^ 4 * Real.sin θ ^ 2) = B * r ^ 2 * Real.sin θ ∧
      ∫ ϑ in (0 : ℝ)..π, ∫ ϕ in (0 : ℝ)..(2 * π), r ^ 2 * Real.sin ϑ = 4 * π * r ^ 2 := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp; ring
  · rw [show B ^ 2 * r ^ 4 * Real.sin θ ^ 2 = (B * r ^ 2 * Real.sin θ) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  · simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin]
    simp; ring

/-- AB-8-1 (AB L139), class B: for continuous B > 0 with ∫_r^∞ B(s)/s² ds finite (the in-domain
condition E-21, `hint`), Φ(r) = −GM∫_r^∞ B(s)s⁻²ds has Φ' = GMB(r)/r², so the physical radial
force per unit mass −dΦ/dℓ = −(1/B)dΦ/dr = −GM/r². -/
theorem AB_8_1 (G M : ℝ) (B : ℝ → ℝ) (hB : Continuous B) (hpos : ∀ s, 0 < B s) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hint : IntegrableOn (fun s => B s / s ^ 2) (Ioi r₀)) (r : ℝ) (hr : r₀ < r) :
    HasDerivAt (fun r => -G * M * ∫ s in Ioi r, B s / s ^ 2) (G * M * B r / r ^ 2) r ∧
      -(1 / B r) * (G * M * B r / r ^ 2) = -(G * M / r ^ 2) := by
  set f := fun s => B s / s ^ 2 with hf
  have hcont : ContinuousOn f (Ioi 0) := by
    intro s hs
    exact (hB.continuousAt.div (continuous_pow 2).continuousAt
      (pow_ne_zero 2 (ne_of_gt hs))).continuousWithinAt
  have hr0 : 0 < r := lt_trans hr₀ hr
  -- near r, ∫_{Ioi u} f = ∫_{Ioi r₀} f − ∫_{r₀}^{u} f
  have hsplit : ∀ u, r₀ ≤ u → ∫ s in Ioi u, f s = (∫ s in Ioi r₀, f s) - ∫ s in r₀..u, f s := by
    intro u hu
    rw [intervalIntegral.integral_of_le hu, ← Set.Ioc_union_Ioi_eq_Ioi hu,
      setIntegral_union (Set.disjoint_left.mpr fun x (hx : x ∈ Ioc r₀ u) (hx' : x ∈ Ioi u) =>
          not_lt.mpr hx.2 hx')
        measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self)
        (hint.mono_set (Set.Ioi_subset_Ioi hu))]
    ring
  have hFTC : HasDerivAt (fun u => ∫ s in r₀..u, f s) (f r) r := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact ContinuousOn.intervalIntegrable_of_Icc hr.le
        (hcont.mono fun s (hs : s ∈ Icc r₀ r) => lt_of_lt_of_le hr₀ hs.1)
    · exact (hcont.mono fun s hs => hs).stronglyMeasurableAtFilter isOpen_Ioi r hr0
    · exact hcont.continuousAt (Ioi_mem_nhds hr0)
  have hev : (fun u => -G * M * ∫ s in Ioi u, f s) =ᶠ[𝓝 r]
      fun u => -G * M * ((∫ s in Ioi r₀, f s) - ∫ s in r₀..u, f s) := by
    filter_upwards [Ioi_mem_nhds hr] with u hu
    rw [hsplit u hu.le]
  refine ⟨?_, ?_⟩
  · have h2 := ((hasDerivAt_const r (∫ s in Ioi r₀, f s)).sub hFTC).const_mul (-G * M)
    have h3 := h2.congr_of_eventuallyEq hev
    convert h3 using 1
    simp only [hf]; ring
  · have := (hpos r).ne'
    have : r ^ 2 ≠ 0 := by positivity
    field_simp

/-- AB-8-2 (AB L143), class B: B = 1 gives Φ(r) = −GM/r, U = −GMm/r and F = −GMm/r². -/
theorem AB_8_2 (G M m r : ℝ) (hr : 0 < r) :
    -G * M * ∫ s in Ioi r, 1 / s ^ 2 = -(G * M / r) ∧
      -deriv (fun r => -(G * M * m / r)) r = -(G * M * m / r ^ 2) := by
  constructor
  · have hI : ∫ s in Ioi r, 1 / s ^ 2 = 0 - (-r⁻¹) := by
      refine integral_Ioi_of_hasDerivAt_of_nonneg' (g := fun s => -s⁻¹) (fun s hs => ?_)
        (fun s hs => by positivity) ?_
      · have hs0 : s ≠ 0 := ne_of_gt (lt_of_lt_of_le hr hs)
        exact (hasDerivAt_inv hs0).neg.congr_deriv (by simp)
      · have h0 : Tendsto (fun s : ℝ => -s⁻¹) atTop (𝓝 (-0)) := tendsto_inv_atTop_zero.neg
        rw [neg_zero] at h0
        exact h0
    rw [hI]; field_simp; ring
  · have h : HasDerivAt (fun r => -(G * M * m / r)) (G * M * m / r ^ 2) r :=
      ((hasDerivAt_const r (G * M * m)).div (hasDerivAt_id' r) hr.ne').neg.congr_deriv
        (by field_simp; ring)
    rw [h.deriv]

/-- AB-8-3 (AB L147–151), class B: for B(r) = 1 + b/r (b > 0, r ≥ r₀ > 0):
Φ = −GM(1/r + b/(2r²)), dΦ/dr = GM(1/r² + b/r³), dΦ/dℓ = GM/r², and
ℓ(r) − ℓ(r₀) = r − r₀ + b ln(r/r₀): inverse-square in the areal radius r. -/
theorem AB_8_3 (G M b r₀ r : ℝ) (hb : 0 < b) (hr₀ : 0 < r₀) (hr : r₀ ≤ r) :
    -G * M * (∫ s in Ioi r, (1 + b / s) / s ^ 2) = -G * M * (1 / r + b / (2 * r ^ 2)) ∧
      deriv (fun r => -G * M * (1 / r + b / (2 * r ^ 2))) r = G * M * (1 / r ^ 2 + b / r ^ 3) ∧
      G * M * (1 / r ^ 2 + b / r ^ 3) / (1 + b / r) = G * M / r ^ 2 ∧
      ∫ s in r₀..r, (1 + b / s) = r - r₀ + b * Real.log (r / r₀) := by
  have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr
  -- the antiderivative of (1 + b/s)/s²
  have hG : ∀ s, 0 < s → HasDerivAt (fun s => -(1 / s + b / (2 * s ^ 2))) ((1 + b / s) / s ^ 2) s := by
    intro s hs
    have h1 := (hasDerivAt_const s (1 : ℝ)).div (hasDerivAt_id' s) hs.ne'
    have h2 := (hasDerivAt_const s b).div ((hasDerivAt_pow 2 s).const_mul 2)
      (by positivity : (2 : ℝ) * s ^ 2 ≠ 0)
    refine (h1.add h2).neg.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hI : ∫ s in Ioi r, (1 + b / s) / s ^ 2 = 0 - (-(1 / r + b / (2 * r ^ 2))) := by
      apply integral_Ioi_of_hasDerivAt_of_nonneg' (g := fun s => -(1 / s + b / (2 * s ^ 2)))
      · intro s hs; exact hG s (lt_of_lt_of_le hr0 hs)
      · intro s hs
        have : 0 < s := lt_trans hr0 hs
        positivity
      · have h1 : Tendsto (fun s : ℝ => 1 / s) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have h2 : Tendsto (fun s : ℝ => b / (2 * s ^ 2)) atTop (𝓝 0) := by
          have hs2 : Tendsto (fun s : ℝ => 2 * s ^ 2) atTop atTop :=
            (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)
          exact tendsto_const_nhds.div_atTop hs2
        simpa using (h1.add h2).neg
    rw [hI]; ring
  · have e : (fun r => -G * M * (1 / r + b / (2 * r ^ 2))) =
        fun x => G * M * -(1 / x + b / (2 * x ^ 2)) := by funext x; ring
    rw [e, ((hG r hr0).const_mul (G * M)).deriv]
    field_simp
  · have : r ^ 3 ≠ 0 := by positivity
    have : r + b ≠ 0 := by linarith
    field_simp
  · have hd : ∀ s ∈ uIcc r₀ r, HasDerivAt (fun s => s + b * Real.log s) (1 + b / s) s := by
      intro s hs
      rw [uIcc_of_le hr] at hs
      have hs0 : s ≠ 0 := ne_of_gt (lt_of_lt_of_le hr₀ hs.1)
      have := (hasDerivAt_id' s).add ((Real.hasDerivAt_log hs0).const_mul b)
      convert this using 1; field_simp
    have hc : ContinuousOn (fun s => 1 + b / s) (uIcc r₀ r) := by
      apply ContinuousOn.add continuousOn_const
      apply ContinuousOn.div continuousOn_const continuousOn_id
      intro s hs; rw [uIcc_of_le hr] at hs; exact ne_of_gt (lt_of_lt_of_le hr₀ hs.1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable),
      Real.log_div hr0.ne' hr₀.ne']
    ring

/-- AB-9-4 (AB L159), class B: with ∫|ψ(t)|²dV_γ = 1 for all t (P-L1-PROB), the double integral
over [t₀, t₁] is t₁ − t₀, which diverges as t₁ − t₀ → ∞. -/
theorem AB_9_4 (g : SpatialMetric) (ψ : ℝ → E3 → ℂ) (t₀ t₁ : ℝ) (h : t₀ ≤ t₁)
    (hn : ∀ t, ∫ x, Complex.normSq (ψ t x) * sqrtg g x = 1) :
    ∫ t in t₀..t₁, ∫ x, Complex.normSq (ψ t x) * sqrtg g x = t₁ - t₀ := by
  simp [hn]

/-- AB-6-3 (AB L101–103), class B: integrating the radial equation from a regular centre
(`hreg`: lim_{r→0}(r²/B)dΦ/dr = 0), dΦ/dℓ = (1/B)dΦ/dr = λM(r)/(4πr²), M(r) = 4π∫₀^r μBs²ds
(P-AB-SPH). -/
theorem AB_6_3 (B μ φ : ℝ → ℝ) (lam : ℝ) (hB : ContDiff ℝ 1 B) (hBpos : ∀ r, 0 < B r) (hμ : Continuous μ)
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0))
    (heq : ∀ r > 0, 1 / (B r * r ^ 2) * deriv (fun s => s ^ 2 / B s * deriv φ s) r = lam * μ r)
    (hreg : Tendsto (fun r => r ^ 2 / B r * deriv φ r) (𝓝[>] 0) (𝓝 0)) (r : ℝ) (hr : 0 < r) :
    1 / B r * deriv φ r = lam * (4 * π * ∫ s in (0 : ℝ)..r, μ s * B s * s ^ 2) / (4 * π * r ^ 2) := by
  set h := fun s => s ^ 2 / B s * deriv φ s with hh
  set f := fun s => lam * (μ s * B s * s ^ 2) with hf
  have hBd : Differentiable ℝ B := hB.differentiable (by norm_num)
  have hφ1 : ContDiffOn ℝ 1 (deriv φ) (Ioi 0) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mp hφ).2.2
  have hdφ : ∀ s, 0 < s → DifferentiableAt ℝ (deriv φ) s := fun s hs =>
    (hφ1.differentiableOn (by norm_num) s hs).differentiableAt (Ioi_mem_nhds hs)
  have hhd : ∀ s, 0 < s → HasDerivAt h (f s) s := by
    intro s hs
    have hdiff : DifferentiableAt ℝ h s := by
      apply DifferentiableAt.mul
      · exact ((differentiableAt_pow 2).div (hBd s) (hBpos s).ne')
      · exact hdφ s hs
    have := hdiff.hasDerivAt
    convert this using 1
    have h1 := heq s hs
    have hB0 := (hBpos s).ne'
    have hs0 : s ^ 2 ≠ 0 := by positivity
    simp only [hf]
    rw [show lam * (μ s * B s * s ^ 2) = (lam * μ s) * (B s * s ^ 2) by ring, ← h1]
    field_simp
  have hfc : Continuous f := by simp only [hf]; fun_prop
  -- h(r) − h(ε) = ∫_ε^r f for 0 < ε ≤ r
  have hint : ∀ ε, 0 < ε → ε ≤ r → h r - h ε = ∫ s in ε..r, f s := by
    intro ε hε hεr
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hhd s (by
      rw [uIcc_of_le hεr] at hs; exact lt_of_lt_of_le hε hs.1)) (hfc.intervalIntegrable _ _)]
  have hprim : Tendsto (fun ε => ∫ s in (0 : ℝ)..ε, f s) (𝓝[>] 0) (𝓝 0) := by
    have := (intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable 0 0)
      (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt).continuousAt
    have h0 : ∫ s in (0 : ℝ)..0, f s = 0 := intervalIntegral.integral_same
    rw [ContinuousAt, h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun ε => h ε + ((∫ s in (0 : ℝ)..r, f s) - ∫ s in (0 : ℝ)..ε, f s)) (𝓝[>] 0)
      (𝓝 (0 + ((∫ s in (0 : ℝ)..r, f s) - 0))) :=
    hreg.add (tendsto_const_nhds.sub hprim)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), h ε + ((∫ s in (0 : ℝ)..r, f s) - ∫ s in (0 : ℝ)..ε, f s) = h r := by
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
    rw [intervalIntegral.integral_interval_sub_left (hfc.intervalIntegrable _ _)
      (hfc.intervalIntegrable _ _), ← hint ε hε.1 hε.2.le]
    ring
  have hr_eq : h r = ∫ s in (0 : ℝ)..r, f s := by
    have := tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)) hlim
    simpa using this
  have hB0 := (hBpos r).ne'
  have hr2 : r ^ 2 ≠ 0 := by positivity
  have hπ := Real.pi_ne_zero
  have hfI : ∫ s in (0 : ℝ)..r, f s = lam * ∫ s in (0 : ℝ)..r, μ s * B s * s ^ 2 := by
    simp only [hf]; exact intervalIntegral.integral_const_mul _ _
  have : deriv φ r = B r / r ^ 2 * h r := by
    simp only [hh]; field_simp
  rw [this, hr_eq, hfI]
  field_simp

/-- AB-6-4 (AB L107–109), class B: outside a compact spherical source M(r) = M is constant (`hM`):
(i) dΦ/dℓ = λM/(4πr²); (ii) the integral of the radial component over S_r (dA = r² sinθ dθ dφ) is
4πr² dΦ/dℓ = λM. The source's "flux" wording for (ii) is UNTRACED (the author's "No flux" words);
no later claim uses (ii). -/
theorem AB_6_4 (B μ φ : ℝ → ℝ) (lam R₀ M : ℝ) (hB : ContDiff ℝ 1 B) (hBpos : ∀ r, 0 < B r)
    (hμ : Continuous μ) (hφ : ContDiffOn ℝ 2 φ (Ioi 0))
    (heq : ∀ r > 0, 1 / (B r * r ^ 2) * deriv (fun s => s ^ 2 / B s * deriv φ s) r = lam * μ r)
    (hreg : Tendsto (fun r => r ^ 2 / B r * deriv φ r) (𝓝[>] 0) (𝓝 0))
    (hM : ∀ r ≥ R₀, 4 * π * ∫ s in (0 : ℝ)..r, μ s * B s * s ^ 2 = M) (r : ℝ) (hr : R₀ ≤ r) (hr0 : 0 < r) :
    1 / B r * deriv φ r = lam * M / (4 * π * r ^ 2) ∧
      ∫ ϑ in (0 : ℝ)..π, ∫ ϕ in (0 : ℝ)..(2 * π), 1 / B r * deriv φ r * (r ^ 2 * Real.sin ϑ) = lam * M := by
  have h1 : 1 / B r * deriv φ r = lam * M / (4 * π * r ^ 2) := by
    rw [AB_6_3 B μ φ lam hB hBpos hμ hφ heq hreg r hr0, hM r hr]
  refine ⟨h1, ?_⟩
  rw [h1]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin]
  have hπ := Real.pi_ne_zero
  have : r ^ 2 ≠ 0 := by positivity
  simp
  field_simp
  ring


/-! ## The shared steps of AB-4-2, 5-1, 5-2, 6-2, 7-1, 9-3 (written once, msg_810) -/

section shared
variable (g : SpatialMetric)

/-- S1 (mathematics): det γ is C¹ (a polynomial in the C¹ entries). -/
theorem det_contDiff : ContDiff ℝ 1 (fun x => (g.γ x).det) := by
  have h00 := g.hsmooth 0 0; have h01 := g.hsmooth 0 1; have h02 := g.hsmooth 0 2
  have h10 := g.hsmooth 1 0; have h11 := g.hsmooth 1 1; have h12 := g.hsmooth 1 2
  have h20 := g.hsmooth 2 0; have h21 := g.hsmooth 2 1; have h22 := g.hsmooth 2 2
  simp only [Matrix.det_fin_three]
  fun_prop

/-- S1: the entries of γ⁻¹ are C¹ wherever det γ ≠ 0 (γ⁻¹ = (det γ)⁻¹ adj γ). -/
theorem inv_entry_contDiffAt (x : E3) (hx : (g.γ x).det ≠ 0) (i j : Fin 3) :
    ContDiffAt ℝ 1 (fun y => (g.γ y)⁻¹ i j) x := by
  have e : (fun y => (g.γ y)⁻¹ i j) = fun y => ((g.γ y).det)⁻¹ * (g.γ y).adjugate i j := by
    funext y; rw [Matrix.inv_def, Ring.inverse_eq_inv]; rfl
  have h00 := g.hsmooth 0 0; have h01 := g.hsmooth 0 1; have h02 := g.hsmooth 0 2
  have h10 := g.hsmooth 1 0; have h11 := g.hsmooth 1 1; have h12 := g.hsmooth 1 2
  have h20 := g.hsmooth 2 0; have h21 := g.hsmooth 2 1; have h22 := g.hsmooth 2 2
  have hadj : ContDiff ℝ 1 (fun y => (g.γ y).adjugate i j) := by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_three] <;> simp <;> fun_prop
  rw [e]
  exact ((det_contDiff g).contDiffAt.inv hx).mul hadj.contDiffAt

/-- S1: √γ is C¹ wherever det γ > 0. -/
theorem sqrtg_contDiffAt (x : E3) (hx : 0 < (g.γ x).det) : ContDiffAt ℝ 1 (sqrtg g) x :=
  (det_contDiff g).contDiffAt.sqrt hx.ne'

theorem pdx_contDiff (Φ : E3 → ℝ) (hΦ : ContDiff ℝ 2 Φ) (j : Fin 3) :
    ContDiff ℝ 1 (fun y => pdx Φ j y) :=
  (hΦ.fderiv_right (by norm_num)).clm_apply contDiff_const

/-- S1: √γγ^{ij}∂_jΦ is C¹ wherever det γ > 0, for C² Φ. -/
theorem wgrad_contDiffAt (Φ : E3 → ℝ) (hΦ : ContDiff ℝ 2 Φ) (x : E3) (hx : 0 < (g.γ x).det) (i : Fin 3) :
    ContDiffAt ℝ 1 (wgrad g Φ i) x := by
  unfold wgrad
  exact (sqrtg_contDiffAt g x hx).mul (ContDiffAt.sum fun j _ =>
    (inv_entry_contDiffAt g x hx.ne' i j).mul (pdx_contDiff Φ hΦ j).contDiffAt)

theorem wgrad_contDiffOn (Φ : E3 → ℝ) (hΦ : ContDiff ℝ 2 Φ) (U : Set E3)
    (hU : ∀ x ∈ U, 0 < (g.γ x).det) (i : Fin 3) : ContDiffOn ℝ 1 (wgrad g Φ i) U :=
  fun x hx => (wgrad_contDiffAt g Φ hΦ x (hU x hx) i).contDiffWithinAt

theorem pdx_wgrad_continuousOn (Φ : E3 → ℝ) (hΦ : ContDiff ℝ 2 Φ) (U : Set E3) (hUo : IsOpen U)
    (hU : ∀ x ∈ U, 0 < (g.γ x).det) (i : Fin 3) : ContinuousOn (fun x => pdx (wgrad g Φ i) i x) U :=
  ((wgrad_contDiffOn g Φ hΦ U hU i).continuousOn_fderiv_of_isOpen hUo le_rfl).clm_apply continuousOn_const

/-- S2: γ^{ij}∂_iΦ∂_jΨ √γ = Σ_i ∂_iΦ (√γγ^{ij}∂_jΨ). -/
theorem gradG_sqrtg (Φ Ψ : E3 → ℝ) (x : E3) :
    gradG g Φ Ψ x * sqrtg g x = ∑ i, pdx Φ i x * wgrad g Ψ i x := by
  simp only [gradG, wgrad, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- S2: γ⁻¹ is symmetric, so gradG is symmetric. -/
theorem gradG_symm (Φ Ψ : E3 → ℝ) (x : E3) : gradG g Φ Ψ x = gradG g Ψ Φ x := by
  have hs : ((g.γ x)⁻¹).transpose = (g.γ x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, g.hsymm x]
  have hs' : ∀ i j, (g.γ x)⁻¹ j i = (g.γ x)⁻¹ i j := fun i j => by
    have := congrFun (congrFun hs i) j; simpa [Matrix.transpose_apply] using this
  simp only [gradG]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs' j i]; ring

/-- S3: Σ_i ∂_i(√γγ^{ij}∂_jΦ) = √γ Δ_γΦ where √γ ≠ 0. -/
theorem div_wgrad (Φ : E3 → ℝ) (x : E3) (hx : sqrtg g x ≠ 0) :
    ∑ i, pdx (wgrad g Φ i) i x = sqrtg g x * lapG g Φ x := by
  unfold lapG; field_simp

/-- S4: a compactly supported continuous δ with support in an open U, times a function continuous
on U, is integrable. -/
theorem cs_mul_integrable (δ w : E3 → ℝ) (U : Set E3) (hU : IsOpen U) (hδ : Continuous δ)
    (hc : HasCompactSupport δ) (hs : tsupport δ ⊆ U) (hw : ContinuousOn w U) :
    Integrable (fun x => δ x * w x) := by
  have hsub : tsupport (fun x => δ x * w x) ⊆ tsupport δ := tsupport_mul_subset_left
  have hco : ContinuousOn (fun x => δ x * w x) U := hδ.continuousOn.mul hw
  have hcont : Continuous (fun x => δ x * w x) :=
    hco.continuous_of_tsupport_subset hU (hsub.trans hs)
  have hcs : HasCompactSupport (fun x => δ x * w x) := hc.mul_right
  exact hcont.integrable_of_hasCompactSupport hcs

/-- S4: the coordinate derivative of a smooth (C^∞) compactly supported δ is continuous, compactly
supported, with support in that of δ. -/
theorem pdx_test (δ : E3 → ℝ) (hδ : ContDiff ℝ (⊤ : ℕ∞) δ) (hc : HasCompactSupport δ) (i : Fin 3) :
    Continuous (fun x => pdx δ i x) ∧ HasCompactSupport (fun x => pdx δ i x) ∧
      tsupport (fun x => pdx δ i x) ⊆ tsupport δ := by
  have hg : (fun T : E3 →L[ℝ] ℝ => T (EuclideanSpace.single i 1)) 0 = 0 := by simp
  have h1 : Continuous (fun x => pdx δ i x) :=
    (hδ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : HasCompactSupport (fun x => pdx δ i x) := by
    have := HasCompactSupport.comp_left (g := fun T : E3 →L[ℝ] ℝ => T (EuclideanSpace.single i 1))
      (hc.fderiv (𝕜 := ℝ)) hg
    exact this
  have h3 : tsupport (fun x => pdx δ i x) ⊆ tsupport δ := by
    have := tsupport_comp_subset (g := fun T : E3 →L[ℝ] ℝ => T (EuclideanSpace.single i 1)) hg
      (fderiv ℝ δ)
    exact this.trans (tsupport_fderiv_subset ℝ)
  exact ⟨h1, h2, h3⟩

/-- S5 (the fundamental lemma, for a function continuous on an open set), with C^∞ test functions
(`ContDiff ℝ (⊤ : ℕ∞)`; at the pinned mathlib a bare `⊤` is ω, the analytic class). -/
theorem eq_zero_of_test (U : Set E3) (hU : IsOpen U) (f : E3 → ℝ) (hf : ContinuousOn f U)
    (h : ∀ δ : E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) δ → HasCompactSupport δ → tsupport δ ⊆ U →
      ∫ x, δ x * f x = 0) :
    ∀ x ∈ U, f x = 0 := by
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (hf.locallyIntegrableOn hU.measurableSet) (fun δ hδ hc hs => by simpa [smul_eq_mul] using h δ hδ hc hs)
  intro x hx
  by_contra hfx
  have hca : ContinuousAt f x := hf.continuousAt (hU.mem_nhds hx)
  have hev : ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ y ∈ U := (hca.eventually_ne hfx).and (hU.mem_nhds hx)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hnull : volume {y | ¬(y ∈ U → f y = 0)} = 0 := ae_iff.mp hae
  have : volume (Metric.ball x ε) = 0 :=
    measure_mono_null (fun y hy => by
      simp only [Set.mem_setOf_eq, Classical.not_imp]
      exact ⟨(hball y hy).2, (hball y hy).1⟩) hnull
  exact (Metric.measure_ball_pos volume x hε).ne' this

end shared

/-! ## AB-5-1 and AB-5-2 -/

/-- AB-5-1 (AB L67–71), class B: with vanishing surface terms (P-AB-BOUND as `IBPClass`) and
Δ_γΦ = λμ: ∫|∇Φ|²_γ dV_γ = −λ∫μΦ dV_γ, so H_Φ = ½∫μΦ dV_γ = −(1/(2λ))∫|∇Φ|²_γ dV_γ. -/
theorem AB_5_1 (g : SpatialMetric) (hpd : ∀ x, (g.γ x).PosDef) (lam : ℝ) (hlam : 0 < lam)
    (μ Φ : E3 → ℝ) (hΦ : ContDiff ℝ 2 Φ) (hP : ∀ x, lapG g Φ x = lam * μ x) (hB : IBPClass g Φ Φ) :
    ∫ x, gradG g Φ Φ x * sqrtg g x = -lam * ∫ x, μ x * Φ x * sqrtg g x ∧
      HPhi g lam μ Φ = 1 / 2 * ∫ x, μ x * Φ x * sqrtg g x ∧
      HPhi g lam μ Φ = -(1 / (2 * lam)) * ∫ x, gradG g Φ Φ x * sqrtg g x := by
  have hdet : ∀ x, 0 < (g.γ x).det := fun x => (hpd x).det_pos
  have hsq : ∀ x, sqrtg g x ≠ 0 := fun x => (Real.sqrt_pos.mpr (hdet x)).ne'
  have hΦd : ∀ x, DifferentiableAt ℝ Φ x := fun x => hΦ.differentiable (by norm_num) x
  have hwd : ∀ i x, DifferentiableAt ℝ (wgrad g Φ i) x := fun i x =>
    (wgrad_contDiffAt g Φ hΦ x (hdet x) i).differentiableAt (by norm_num)
  have hibp : ∀ i, ∫ x, Φ x * pdx (wgrad g Φ i) i x = -∫ x, pdx Φ i x * wgrad g Φ i x := fun i =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hB i).2.1 (hB i).2.2 (hB i).1
      (fun x _ => hΦd x) (fun x _ => hwd i x)
  have hgint : Integrable (fun x => gradG g Φ Φ x * sqrtg g x) := by
    simp_rw [gradG_sqrtg]; exact integrable_finsetSum _ (fun i _ => (hB i).2.1)
  have hg : ∫ x, gradG g Φ Φ x * sqrtg g x = ∑ i, ∫ x, pdx Φ i x * wgrad g Φ i x := by
    simp_rw [gradG_sqrtg]; exact integral_finsetSum _ (fun i _ => (hB i).2.1)
  have pt : ∀ x, μ x * Φ x * sqrtg g x = (1 / lam) * ∑ i, Φ x * pdx (wgrad g Φ i) i x := by
    intro x
    rw [← Finset.mul_sum, div_wgrad g Φ x (hsq x), hP x]
    field_simp
  have hsint : Integrable (fun x => μ x * Φ x * sqrtg g x) := by
    simp_rw [pt]; exact (integrable_finsetSum _ (fun i _ => (hB i).2.2)).const_mul _
  have hs : ∫ x, μ x * Φ x * sqrtg g x = (1 / lam) * ∑ i, ∫ x, Φ x * pdx (wgrad g Φ i) i x := by
    simp_rw [pt]; rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hB i).2.2)]
  have h1 : ∫ x, gradG g Φ Φ x * sqrtg g x = -lam * ∫ x, μ x * Φ x * sqrtg g x := by
    rw [hg, hs]
    simp only [hibp, Finset.sum_neg_distrib]
    field_simp
  have hH : HPhi g lam μ Φ =
      1 / (2 * lam) * (∫ x, gradG g Φ Φ x * sqrtg g x) + ∫ x, μ x * Φ x * sqrtg g x := by
    unfold HPhi
    have e : (fun x => (gradG g Φ Φ x / (2 * lam) + μ x * Φ x) * sqrtg g x) =
        fun x => 1 / (2 * lam) * (gradG g Φ Φ x * sqrtg g x) + μ x * Φ x * sqrtg g x := by
      funext x; ring
    rw [e, integral_add (hgint.const_mul _) hsint, integral_const_mul]
  refine ⟨h1, ?_, ?_⟩
  · rw [hH, h1]; field_simp; ring
  · rw [hH, h1]; field_simp; ring

/-- AB-5-2 (AB L75–77), class B: for μ = μ_A + μ_B and Φ = Φ_A + Φ_B on fixed γ, with the
boundary conditions (`IBPClass`), Green's symmetry ∫μ_AΦ_B dV_γ = ∫μ_BΦ_A dV_γ, the mutual energy
U_AB = ∫μ_AΦ_B dV_γ = −(1/λ)∫γ^{ij}∂_iΦ_A∂_jΦ_B√γ d³x, and H_Φ[μ_A + μ_B] = H_A + H_B + U_AB
(the ½ cancelled in the mutual term). -/
theorem AB_5_2 (g : SpatialMetric) (hpd : ∀ x, (g.γ x).PosDef) (lam : ℝ) (hlam : 0 < lam)
    (μA μB ΦA ΦB : E3 → ℝ) (hA : ContDiff ℝ 2 ΦA) (hB : ContDiff ℝ 2 ΦB)
    (hPA : ∀ x, lapG g ΦA x = lam * μA x) (hPB : ∀ x, lapG g ΦB x = lam * μB x)
    (hIBP : IBPClass g ΦA ΦA ∧ IBPClass g ΦA ΦB ∧ IBPClass g ΦB ΦA ∧ IBPClass g ΦB ΦB) :
    ∫ x, μA x * ΦB x * sqrtg g x = ∫ x, μB x * ΦA x * sqrtg g x ∧
      ∫ x, μA x * ΦB x * sqrtg g x = -(1 / lam) * ∫ x, gradG g ΦA ΦB x * sqrtg g x ∧
      HPhi g lam (μA + μB) (ΦA + ΦB)
        = HPhi g lam μA ΦA + HPhi g lam μB ΦB + ∫ x, μA x * ΦB x * sqrtg g x := by
  obtain ⟨hAA, hAB, hBA, hBB⟩ := hIBP
  have hdet : ∀ x, 0 < (g.γ x).det := fun x => (hpd x).det_pos
  have hsq : ∀ x, sqrtg g x ≠ 0 := fun x => (Real.sqrt_pos.mpr (hdet x)).ne'
  -- the general step: for Φ, Ψ with Δ_γΨ = λν and IBPClass g Φ Ψ,
  -- ∫νΦ√γ = −(1/λ)∫gradG Φ Ψ √γ, with the integrabilities
  have key : ∀ (Φ Ψ ν : E3 → ℝ), ContDiff ℝ 2 Φ → ContDiff ℝ 2 Ψ → (∀ x, lapG g Ψ x = lam * ν x) →
      IBPClass g Φ Ψ →
      Integrable (fun x => ν x * Φ x * sqrtg g x) ∧ Integrable (fun x => gradG g Φ Ψ x * sqrtg g x) ∧
      ∫ x, ν x * Φ x * sqrtg g x = -(1 / lam) * ∫ x, gradG g Φ Ψ x * sqrtg g x := by
    intro Φ Ψ ν hΦ hΨ hP hI
    have hΦd : ∀ x, DifferentiableAt ℝ Φ x := fun x => hΦ.differentiable (by norm_num) x
    have hwd : ∀ i x, DifferentiableAt ℝ (wgrad g Ψ i) x := fun i x =>
      (wgrad_contDiffAt g Ψ hΨ x (hdet x) i).differentiableAt (by norm_num)
    have hibp : ∀ i, ∫ x, Φ x * pdx (wgrad g Ψ i) i x = -∫ x, pdx Φ i x * wgrad g Ψ i x := fun i =>
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hI i).2.1 (hI i).2.2 (hI i).1
        (fun x _ => hΦd x) (fun x _ => hwd i x)
    have pt : ∀ x, ν x * Φ x * sqrtg g x = (1 / lam) * ∑ i, Φ x * pdx (wgrad g Ψ i) i x := by
      intro x
      rw [← Finset.mul_sum, div_wgrad g Ψ x (hsq x), hP x]
      field_simp
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [pt]; exact (integrable_finsetSum _ (fun i _ => (hI i).2.2)).const_mul _
    · simp_rw [gradG_sqrtg]; exact integrable_finsetSum _ (fun i _ => (hI i).2.1)
    · simp_rw [pt, gradG_sqrtg]
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hI i).2.2),
        integral_finsetSum _ (fun i _ => (hI i).2.1)]
      simp only [hibp, Finset.sum_neg_distrib]
      ring
  obtain ⟨iAB, gAB, eAB⟩ := key ΦB ΦA μA hB hA hPA hBA
  obtain ⟨iBA, gBA, eBA⟩ := key ΦA ΦB μB hA hB hPB hAB
  obtain ⟨iAA, gAA, eAA⟩ := key ΦA ΦA μA hA hA hPA hAA
  obtain ⟨iBB, gBB, eBB⟩ := key ΦB ΦB μB hB hB hPB hBB
  have hsymI : ∫ x, gradG g ΦB ΦA x * sqrtg g x = ∫ x, gradG g ΦA ΦB x * sqrtg g x := by
    simp_rw [gradG_symm g ΦB ΦA]
  have h1 : ∫ x, μA x * ΦB x * sqrtg g x = ∫ x, μB x * ΦA x * sqrtg g x := by
    rw [eAB, eBA, hsymI]
  have h2 : ∫ x, μA x * ΦB x * sqrtg g x = -(1 / lam) * ∫ x, gradG g ΦA ΦB x * sqrtg g x := by
    rw [eAB, hsymI]
  refine ⟨h1, h2, ?_⟩
  -- the bilinear expansion of H_Φ
  have hAd : ∀ x, DifferentiableAt ℝ ΦA x := fun x => hA.differentiable (by norm_num) x
  have hBd : ∀ x, DifferentiableAt ℝ ΦB x := fun x => hB.differentiable (by norm_num) x
  have hpdx : ∀ i x, pdx (ΦA + ΦB) i x = pdx ΦA i x + pdx ΦB i x := by
    intro i x; simp only [pdx]; rw [fderiv_add (hAd x) (hBd x)]; rfl
  have hgsum : ∀ x, gradG g (ΦA + ΦB) (ΦA + ΦB) x =
      gradG g ΦA ΦA x + gradG g ΦB ΦB x + 2 * gradG g ΦA ΦB x := by
    intro x
    rw [show 2 * gradG g ΦA ΦB x = gradG g ΦA ΦB x + gradG g ΦB ΦA x by rw [gradG_symm g ΦB ΦA]; ring]
    simp only [gradG, hpdx, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hpt : ∀ x, (gradG g (ΦA + ΦB) (ΦA + ΦB) x / (2 * lam) + (μA + μB) x * (ΦA + ΦB) x) * sqrtg g x =
      ((gradG g ΦA ΦA x / (2 * lam) + μA x * ΦA x) * sqrtg g x +
        (gradG g ΦB ΦB x / (2 * lam) + μB x * ΦB x) * sqrtg g x) +
      ((1 / lam) * (gradG g ΦA ΦB x * sqrtg g x) + μA x * ΦB x * sqrtg g x + μB x * ΦA x * sqrtg g x) := by
    intro x; rw [hgsum]; simp only [Pi.add_apply]; ring
  have iHA : Integrable (fun x => (gradG g ΦA ΦA x / (2 * lam) + μA x * ΦA x) * sqrtg g x) := by
    have := (gAA.const_mul (1 / (2 * lam))).add iAA
    refine this.congr (Filter.Eventually.of_forall fun x => ?_); simp only [Pi.add_apply]; ring
  have iHB : Integrable (fun x => (gradG g ΦB ΦB x / (2 * lam) + μB x * ΦB x) * sqrtg g x) := by
    have := (gBB.const_mul (1 / (2 * lam))).add iBB
    refine this.congr (Filter.Eventually.of_forall fun x => ?_); simp only [Pi.add_apply]; ring
  have hgAB' : Integrable (fun x => gradG g ΦA ΦB x * sqrtg g x) := by
    refine gBA.congr (Filter.Eventually.of_forall fun x => ?_); simp only [gradG_symm g ΦB ΦA]
  unfold HPhi
  simp_rw [hpt]
  have I1 : Integrable (fun x => (gradG g ΦA ΦA x / (2 * lam) + μA x * ΦA x) * sqrtg g x +
      (gradG g ΦB ΦB x / (2 * lam) + μB x * ΦB x) * sqrtg g x) := iHA.add iHB
  have I3 : Integrable (fun x => 1 / lam * (gradG g ΦA ΦB x * sqrtg g x) + μA x * ΦB x * sqrtg g x) :=
    (hgAB'.const_mul (1 / lam)).add iAB
  have I2 : Integrable (fun x => 1 / lam * (gradG g ΦA ΦB x * sqrtg g x) + μA x * ΦB x * sqrtg g x +
      μB x * ΦA x * sqrtg g x) := I3.add iBA
  rw [integral_add I1 I2, integral_add iHA iHB, integral_add I3 iBA,
    integral_add (hgAB'.const_mul (1 / lam)) iAB, integral_const_mul, ← h1, h2]
  ring

/-! ## AB-4-2 -/

theorem pdx_add_smul (Φ δ : E3 → ℝ) (hΦ : Differentiable ℝ Φ) (hδ : Differentiable ℝ δ) (ε : ℝ)
    (i : Fin 3) (x : E3) : pdx (Φ + ε • δ) i x = pdx Φ i x + ε * pdx δ i x := by
  have e : fderiv ℝ (Φ + ε • δ) x = fderiv ℝ Φ x + ε • fderiv ℝ δ x :=
    ((hΦ x).hasFDerivAt.add ((hδ x).hasFDerivAt.const_smul ε)).fderiv
  simp only [pdx, e]
  simp

theorem gradG_add_smul (g : SpatialMetric) (Φ δ : E3 → ℝ) (hΦ : Differentiable ℝ Φ)
    (hδ : Differentiable ℝ δ) (ε : ℝ) (x : E3) :
    gradG g (Φ + ε • δ) (Φ + ε • δ) x =
      gradG g Φ Φ x + ε * (gradG g Φ δ x + gradG g δ Φ x) + ε ^ 2 * gradG g δ δ x := by
  simp only [gradG, pdx_add_smul Φ δ hΦ hδ ε, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- AB-4-2 (AB L61–63), class B: on an open set U with γ positive definite there, if the first
variation of H_Φ (P-AB-HPHI) vanishes for every C^∞ compactly supported δΦ in U, then
Δ_γΦ = λμ on U, with Δ_γΦ = (1/√γ)∂_i(√γγ^{ij}∂_jΦ). Test functions are C^∞ (`ContDiff ℝ (⊤ : ℕ∞)`):
at the pinned mathlib the contract's bare `⊤` is ω, the analytic class, for which the hypothesis
would hold vacuously (D31). -/
theorem AB_4_2 (g : SpatialMetric) (U : Set E3) (hU : IsOpen U) (hpd : ∀ x ∈ U, (g.γ x).PosDef)
    (lam : ℝ) (hlam : 0 < lam) (μ Φ : E3 → ℝ) (hμ : Continuous μ) (hΦ : ContDiff ℝ 2 Φ)
    (hstat : ∀ δΦ : E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) δΦ → HasCompactSupport δΦ → tsupport δΦ ⊆ U →
      HasDerivAt (fun ε : ℝ => ∫ x, ((gradG g (Φ + ε • δΦ) (Φ + ε • δΦ) x / (2 * lam) + μ x * (Φ + ε • δΦ) x)
        - (gradG g Φ Φ x / (2 * lam) + μ x * Φ x)) * sqrtg g x) 0 0) :
    ∀ x ∈ U, lapG g Φ x = lam * μ x := by
  have hdet : ∀ x ∈ U, 0 < (g.γ x).det := fun x hx => (hpd x hx).det_pos
  have hsqc : ContinuousOn (sqrtg g) U := fun x hx =>
    (sqrtg_contDiffAt g x (hdet x hx)).continuousAt.continuousWithinAt
  have hwc : ∀ i, ContinuousOn (wgrad g Φ i) U := fun i => (wgrad_contDiffOn g Φ hΦ U hdet i).continuousOn
  have hdwc : ∀ i, ContinuousOn (fun x => pdx (wgrad g Φ i) i x) U := fun i =>
    pdx_wgrad_continuousOn g Φ hΦ U hU hdet i
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  obtain ⟨f, hf⟩ : ∃ f : E3 → ℝ, f = fun x => μ x * sqrtg g x - (1 / lam) * ∑ i, pdx (wgrad g Φ i) i x :=
    ⟨_, rfl⟩
  have hfc : ContinuousOn f U := by
    rw [hf]
    exact (hμ.continuousOn.mul hsqc).sub
      (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ => hdwc i))
  have hf0 : ∀ x ∈ U, f x = 0 := by
    apply eq_zero_of_test U hU f hfc
    intro δ hδ hc hs
    have hδd : Differentiable ℝ δ := hδ.differentiable (by simp)
    have hδ2 : ContDiff ℝ 2 δ := by exact_mod_cast contDiff_infty.mp hδ 2
    have pt := fun i => pdx_test δ hδ hc i
    have iA : ∀ i, Integrable (fun x => pdx δ i x * wgrad g Φ i x) := fun i =>
      cs_mul_integrable _ _ U hU (pt i).1 (pt i).2.1 ((pt i).2.2.trans hs) (hwc i)
    have iB : ∀ i, Integrable (fun x => pdx δ i x * wgrad g δ i x) := fun i =>
      cs_mul_integrable _ _ U hU (pt i).1 (pt i).2.1 ((pt i).2.2.trans hs)
        (wgrad_contDiffOn g δ hδ2 U hdet i).continuousOn
    have iS : Integrable (fun x => δ x * (μ x * sqrtg g x)) :=
      cs_mul_integrable _ _ U hU hδ.continuous hc hs (hμ.continuousOn.mul hsqc)
    have iD : ∀ i, Integrable (fun x => δ x * pdx (wgrad g Φ i) i x) := fun i =>
      cs_mul_integrable _ _ U hU hδ.continuous hc hs (hdwc i)
    have iW : ∀ i, Integrable (fun x => δ x * wgrad g Φ i x) := fun i =>
      cs_mul_integrable _ _ U hU hδ.continuous hc hs (hwc i)
    have iP : Integrable (fun x => 1 / lam * ∑ i, pdx δ i x * wgrad g Φ i x + δ x * (μ x * sqrtg g x)) :=
      ((integrable_finsetSum _ fun i _ => iA i).const_mul _).add iS
    have iQ : Integrable (fun x => 1 / (2 * lam) * ∑ i, pdx δ i x * wgrad g δ i x) :=
      (integrable_finsetSum _ fun i _ => iB i).const_mul _
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∫ x, (1 / lam * ∑ i, pdx δ i x * wgrad g Φ i x + δ x * (μ x * sqrtg g x)) :=
      ⟨_, rfl⟩
    obtain ⟨Bq, hBq⟩ : ∃ Bq : ℝ, Bq = ∫ x, 1 / (2 * lam) * ∑ i, pdx δ i x * wgrad g δ i x := ⟨_, rfl⟩
    have hexp : (fun ε : ℝ => ∫ x, ((gradG g (Φ + ε • δ) (Φ + ε • δ) x / (2 * lam) + μ x * (Φ + ε • δ) x)
        - (gradG g Φ Φ x / (2 * lam) + μ x * Φ x)) * sqrtg g x) = fun ε => ε * A + ε ^ 2 * Bq := by
      funext ε
      have hpt : ∀ x, ((gradG g (Φ + ε • δ) (Φ + ε • δ) x / (2 * lam) + μ x * (Φ + ε • δ) x)
          - (gradG g Φ Φ x / (2 * lam) + μ x * Φ x)) * sqrtg g x
          = ε * (1 / lam * ∑ i, pdx δ i x * wgrad g Φ i x + δ x * (μ x * sqrtg g x)) +
            ε ^ 2 * (1 / (2 * lam) * ∑ i, pdx δ i x * wgrad g δ i x) := by
        intro x
        rw [gradG_add_smul g Φ δ hΦd hδd ε x]
        have e1 : gradG g Φ δ x * sqrtg g x = ∑ i, pdx δ i x * wgrad g Φ i x := by
          rw [gradG_symm, gradG_sqrtg]
        have e2 : gradG g δ Φ x * sqrtg g x = ∑ i, pdx δ i x * wgrad g Φ i x := gradG_sqrtg g δ Φ x
        have e3 : gradG g δ δ x * sqrtg g x = ∑ i, pdx δ i x * wgrad g δ i x := gradG_sqrtg g δ δ x
        rw [← e2, ← e3]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have e4 : gradG g Φ δ x * sqrtg g x = gradG g δ Φ x * sqrtg g x := by rw [e1, e2]
        linear_combination (ε / (2 * lam)) * e4
      simp_rw [hpt]
      rw [integral_add (iP.const_mul ε) (iQ.const_mul (ε ^ 2)), integral_const_mul, integral_const_mul,
        hA, hBq]
    have hd := hstat δ hδ hc hs
    rw [hexp] at hd
    have hd2 : HasDerivAt (fun ε : ℝ => ε * A + ε ^ 2 * Bq) A 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).mul_const A).add (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const Bq)
      convert this using 1; simp
    have hA0 : A = 0 := hd2.unique hd
    -- integration by parts in each direction
    have hibp : ∀ i, ∫ x, pdx δ i x * wgrad g Φ i x = -∫ x, δ x * pdx (wgrad g Φ i) i x := by
      intro i
      have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (iA i) (iD i) (iW i)
        (fun x _ => hδd x) (fun x hx => ((wgrad_contDiffAt g Φ hΦ x (hdet x (hs hx)) i).differentiableAt
          (by norm_num)))
      simp only [pdx]
      linarith
    have hint : ∫ x, δ x * f x = A := by
      have pte : ∀ x, δ x * f x = δ x * (μ x * sqrtg g x) - 1 / lam * ∑ i, δ x * pdx (wgrad g Φ i) i x := by
        intro x
        simp only [hf, mul_sub, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [pte]
      rw [integral_sub iS ((integrable_finsetSum _ fun i _ => iD i).const_mul _), integral_const_mul,
        integral_finsetSum _ fun i _ => iD i, hA, integral_add ((integrable_finsetSum _ fun i _ => iA i).const_mul _) iS,
        integral_const_mul, integral_finsetSum _ fun i _ => iA i]
      simp only [hibp, Finset.sum_neg_distrib]
      ring
    rw [hint, hA0]
  intro x hx
  have h0 := hf0 x hx
  have hsq : sqrtg g x ≠ 0 := (Real.sqrt_pos.mpr (hdet x hx)).ne'
  simp only [hf] at h0
  rw [div_wgrad g Φ x hsq] at h0
  have : sqrtg g x * (lapG g Φ x - lam * μ x) = 0 := by
    field_simp at h0; linear_combination -h0
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hsq
  · linarith

/-! ## AB-6-2 -/

theorem inv_diag3 (v : Fin 3 → ℝ) (hv : ∀ i, v i ≠ 0) :
    (Matrix.diagonal v)⁻¹ = Matrix.diagonal (fun i => (v i)⁻¹) := by
  rw [Matrix.inv_eq_left_inv]
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i; exact inv_mul_cancel₀ (hv i)

theorem pdx_comp0 (φ : ℝ → ℝ) (y : E3) (hφ : DifferentiableAt ℝ φ (y 0)) (j : Fin 3) :
    pdx (fun y => φ (y 0)) j y = if j = 0 then deriv φ (y 0) else 0 := by
  have h : HasFDerivAt (fun y : E3 => φ (y 0))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ (y 0))).comp (EuclideanSpace.proj 0)) y :=
    hφ.hasDerivAt.hasFDerivAt.comp y (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
  rw [pdx, h.fderiv]
  fin_cases j <;> simp

/-- AB-6-2 (AB L97), class B: for the spherical metric diag(B(r)², r², r²sin²θ) of AB §6.1 in the
chart (r, θ, φ) = (q 0, q 1, q 2) and a radial C² Φ = φ(r), the operator of AB-4-2 reduces to
Δ_γΦ = [1/(Br²)] d/dr[(r²/B) dΦ/dr] (P-AB-SPH). -/
theorem AB_6_2 (B : ℝ → ℝ) (hB : ContDiff ℝ 1 B) (hBpos : ∀ r, 0 < B r) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ 2 φ) (q : E3) (hr : 0 < q 0) (hθ : 0 < q 1 ∧ q 1 < π) :
    lapG (sphB B hB) (fun y => φ (y 0)) q
      = 1 / (B (q 0) * q 0 ^ 2) * deriv (fun s => s ^ 2 / B s * deriv φ s) (q 0) := by
  set gS := sphB B hB with hgS
  obtain ⟨N, hN⟩ : ∃ N : Set E3, N = {y | 0 < y 0} ∩ {y | 0 < Real.sin (y 1)} := ⟨_, rfl⟩
  have hc0 : Continuous fun y : E3 => y 0 := (contDiff_coord 0 (n := 1)).continuous
  have hc1 : Continuous fun y : E3 => y 1 := (contDiff_coord 1 (n := 1)).continuous
  have hNo : IsOpen N := by
    rw [hN]
    exact (isOpen_lt continuous_const hc0).inter (isOpen_lt continuous_const (Real.continuous_sin.comp hc1))
  have hqN : q ∈ N := by
    rw [hN]; exact ⟨hr, Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2⟩
  have hmem : ∀ y ∈ N, 0 < y 0 ∧ 0 < Real.sin (y 1) := by
    intro y hy; rw [hN] at hy; exact ⟨hy.1, hy.2⟩
  have hNq : N ∈ 𝓝 q := hNo.mem_nhds hqN
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hBd : Differentiable ℝ B := hB.differentiable (by norm_num)
  have hdφ : Differentiable ℝ (deriv φ) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hφ).2.2.differentiable (by norm_num)
  have hsq : ∀ y ∈ N, sqrtg gS y = B (y 0) * y 0 ^ 2 * Real.sin (y 1) := by
    intro y hy
    obtain ⟨h0, h1⟩ := hmem y hy
    have hB0 := hBpos (y 0)
    simp only [sqrtg, hgS, sphB, Matrix.det_diagonal, Fin.prod_univ_three]
    rw [show (![B (y 0) ^ 2, y 0 ^ 2, y 0 ^ 2 * Real.sin (y 1) ^ 2] 0) *
        (![B (y 0) ^ 2, y 0 ^ 2, y 0 ^ 2 * Real.sin (y 1) ^ 2] 1) *
        (![B (y 0) ^ 2, y 0 ^ 2, y 0 ^ 2 * Real.sin (y 1) ^ 2] 2) = (B (y 0) * y 0 ^ 2 * Real.sin (y 1)) ^ 2 by
      simp; ring]
    exact Real.sqrt_sq (by positivity)
  have hinv : ∀ y ∈ N, ∀ i j, (gS.γ y)⁻¹ i j =
      if i = j then (![B (y 0) ^ 2, y 0 ^ 2, y 0 ^ 2 * Real.sin (y 1) ^ 2] i)⁻¹ else 0 := by
    intro y hy i j
    obtain ⟨h0, h1⟩ := hmem y hy
    have hB0 := hBpos (y 0)
    simp only [hgS, sphB]
    rw [inv_diag3 _ (by intro k; fin_cases k <;> simp [hB0.ne', h0.ne', h1.ne']), Matrix.diagonal_apply]
  -- the weighted gradient near q
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun s => s ^ 2 / B s * deriv φ s := ⟨_, rfl⟩
  have hw0 : wgrad gS (fun y => φ (y 0)) 0 =ᶠ[𝓝 q] fun y => h (y 0) * Real.sin (y 1) := by
    filter_upwards [hNq] with y hy
    have hB0 := hBpos (y 0)
    simp only [wgrad, hsq y hy, hinv y hy, pdx_comp0 φ y (hφd _), Fin.sum_univ_three]
    simp [hh]
    field_simp
  have hwi : ∀ i : Fin 3, i ≠ 0 → wgrad gS (fun y => φ (y 0)) i =ᶠ[𝓝 q] fun _ => 0 := by
    intro i hi
    filter_upwards [hNq] with y hy
    simp only [wgrad, hinv y hy, pdx_comp0 φ y (hφd _), Fin.sum_univ_three]
    fin_cases i <;> simp_all
  have hhd : DifferentiableAt ℝ h (q 0) := by
    rw [hh]; exact ((differentiableAt_pow 2).div (hBd _) (hBpos _).ne').mul (hdφ _)
  have hF : HasFDerivAt (fun y : E3 => h (y 0) * Real.sin (y 1))
      (h (q 0) • (Real.cos (q 1) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)) +
        Real.sin (q 1) • ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv h (q 0))).comp
          (EuclideanSpace.proj 0))) q := by
    have h1 : HasFDerivAt (fun y : E3 => h (y 0))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv h (q 0))).comp (EuclideanSpace.proj 0)) q :=
      hhd.hasDerivAt.hasFDerivAt.comp q (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
    have hp1 : HasFDerivAt (fun y : E3 => y 1) (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ) q :=
      (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
    have h2 : HasFDerivAt (fun y : E3 => Real.sin (y 1))
        (Real.cos (q 1) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)) q := hp1.sin
    exact h1.mul h2
  have d0 : pdx (wgrad gS (fun y => φ (y 0)) 0) 0 q = deriv h (q 0) * Real.sin (q 1) := by
    rw [pdx, hw0.fderiv_eq, hF.fderiv]
    simp; ring
  have di : ∀ i : Fin 3, i ≠ 0 → pdx (wgrad gS (fun y => φ (y 0)) i) i q = 0 := by
    intro i hi
    rw [pdx, (hwi i hi).fderiv_eq]
    simp
  have hsin : 0 < Real.sin (q 1) := (hmem q hqN).2
  have hB0 := hBpos (q 0)
  unfold lapG
  rw [Fin.sum_univ_three, d0, di 1 (by decide), di 2 (by decide), hsq q hqN, ← hh]
  field_simp
  ring

/-! ## Space-time steps (functions of (t, x) ∈ ℝ × E3), shared by AB-9-1 and AB-9-3 -/

/-- A spatial partial derivative of a jointly differentiable function is the joint derivative
along (0, v). -/
theorem slice_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : ℝ × E3 → F) (t : ℝ)
    (x v : E3) (hG : DifferentiableAt ℝ G (t, x)) :
    fderiv ℝ (fun y => G (t, y)) x v = fderiv ℝ G (t, x) (0, v) := by
  have h : HasFDerivAt (fun y : E3 => (t, y))
      ((0 : E3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E3)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hc : HasFDerivAt (fun y => G (t, y))
      ((fderiv ℝ G (t, x)).comp ((0 : E3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E3))) x :=
    hG.hasFDerivAt.comp x h
  rw [hc.fderiv]
  simp

/-- The action density of AB L157 with respect to dV_γ dt, for one species (contract D.8;
P-AB-ACT). -/
noncomputable def actDens (g : SpatialMetric) (ħ m lam : ℝ) (ψ : ℝ → E3 → ℂ) (Φ : ℝ → E3 → ℝ)
    (t : ℝ) (x : E3) : ℝ :=
  (Complex.I * ħ / 2 * ((starRingEnd ℂ) (ψ t x) * deriv (fun s => ψ s x) t
      - (starRingEnd ℂ) (deriv (fun s => ψ s x) t) * ψ t x)).re
    - ħ ^ 2 / (2 * m) * (gradG g (fun y => (ψ t y).re) (fun y => (ψ t y).re) x
      + gradG g (fun y => (ψ t y).im) (fun y => (ψ t y).im) x)
    - m * Complex.normSq (ψ t x) * Φ t x - gradG g (Φ t) (Φ t) x / (2 * lam)

instance : (volume : Measure (ℝ × E3)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

theorem wgrad_st_contDiff (g : SpatialMetric) (hpd : ∀ x, (g.γ x).PosDef) (Φ : ℝ → E3 → ℝ)
    (hΦ : ContDiff ℝ 2 (fun p : ℝ × E3 => Φ p.1 p.2)) (i : Fin 3) :
    ContDiff ℝ 1 (fun p : ℝ × E3 => wgrad g (Φ p.1) i p.2) := by
  have hdet : ∀ x, 0 < (g.γ x).det := fun x => (hpd x).det_pos
  have hd : Differentiable ℝ (fun p : ℝ × E3 => Φ p.1 p.2) := hΦ.differentiable (by norm_num)
  have hP : ∀ j : Fin 3, ContDiff ℝ 1 (fun p : ℝ × E3 =>
      fderiv ℝ (fun p : ℝ × E3 => Φ p.1 p.2) p (0, EuclideanSpace.single j 1)) := fun j =>
    (hΦ.fderiv_right (by norm_num)).clm_apply contDiff_const
  have e : (fun p : ℝ × E3 => wgrad g (Φ p.1) i p.2) = fun p => sqrtg g p.2 *
      ∑ j, (g.γ p.2)⁻¹ i j * fderiv ℝ (fun p : ℝ × E3 => Φ p.1 p.2) p (0, EuclideanSpace.single j 1) := by
    funext p
    simp only [wgrad, pdx]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact slice_fderiv (fun p : ℝ × E3 => Φ p.1 p.2) p.1 p.2 _ (hd _)
  rw [e, contDiff_iff_contDiffAt]
  intro p
  exact ((sqrtg_contDiffAt g p.2 (hdet p.2)).comp p contDiffAt_snd).mul (ContDiffAt.sum fun j _ =>
    ((inv_entry_contDiffAt g p.2 (hdet p.2).ne' i j).comp p contDiffAt_snd).mul (hP j).contDiffAt)

/-- The fundamental lemma on ℝ × E3 for a continuous function. -/
theorem eq_zero_of_test_st (f : ℝ × E3 → ℝ) (hf : Continuous f)
    (h : ∀ η : ℝ × E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → ∫ p, η p * f p = 0) :
    ∀ p, f p = 0 := by
  have hae := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure (ℝ × E3)))
    (hf.locallyIntegrable.locallyIntegrableOn _) (fun η hη hc _ => by simpa [smul_eq_mul] using h η hη hc)
  have h0 : f =ᵐ[volume] fun _ => (0 : ℝ) := by
    filter_upwards [hae] with p hp using hp (Set.mem_univ p)
  have := (Continuous.ae_eq_iff_eq volume hf continuous_const).mp h0
  intro p; exact congrFun this p

/-- AB-9-3 (AB L159), class B: the Φ-variation of the action S (P-AB-ACT) involves only μ(t) at
the same t and no time derivative of Φ: if the first variation in Φ vanishes for every C^∞
compactly supported δ(t, x), then Δ_γΦ(t) = λμ(t) at every t, with μ = m|ψ|². "Because there is no
Φ̇ term, Φ obeys an instantaneous elliptic constraint on each time slice rather than finite-speed
wave propagation" (AB L159): finite propagation is general relativity's premise (P-L3-RET; AB L169
as edited), a comparison benchmark, not a requirement here (rule 8). That Φ(t) is fixed by μ(t)
needs AB-5-4's uniqueness (C-ML). Test functions are C^∞ (D31). -/
theorem AB_9_3 (g : SpatialMetric) (hpd : ∀ x, (g.γ x).PosDef) (ħ m lam : ℝ) (hm : 0 < m)
    (hlam : 0 < lam) (ψ : ℝ → E3 → ℂ) (Φ : ℝ → E3 → ℝ)
    (hψ : ContDiff ℝ 2 (fun p : ℝ × E3 => ψ p.1 p.2)) (hΦ : ContDiff ℝ 2 (fun p : ℝ × E3 => Φ p.1 p.2))
    (hstatΦ : ∀ δ : ℝ → E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E3 => δ p.1 p.2) →
      HasCompactSupport (fun p : ℝ × E3 => δ p.1 p.2) →
      HasDerivAt (fun ε : ℝ => ∫ p : ℝ × E3, (actDens g ħ m lam ψ (Φ + ε • δ) p.1 p.2
        - actDens g ħ m lam ψ Φ p.1 p.2) * sqrtg g p.2) 0 0) (t : ℝ) (x : E3) :
    lapG g (Φ t) x = lam * (m * Complex.normSq (ψ t x)) := by
  have hdet : ∀ x, 0 < (g.γ x).det := fun x => (hpd x).det_pos
  have hsq : ∀ y, sqrtg g y ≠ 0 := fun y => (Real.sqrt_pos.mpr (hdet y)).ne'
  have hsqc : Continuous (sqrtg g) := (det_contDiff g).continuous.sqrt
  have hnc : Continuous (fun p : ℝ × E3 => Complex.normSq (ψ p.1 p.2)) :=
    Complex.continuous_normSq.comp hψ.continuous
  have hΦd : Differentiable ℝ (fun p : ℝ × E3 => Φ p.1 p.2) := hΦ.differentiable (by norm_num)
  have hW := fun i => wgrad_st_contDiff g hpd Φ hΦ i
  have hWd : ∀ i, Differentiable ℝ (fun p : ℝ × E3 => wgrad g (Φ p.1) i p.2) := fun i =>
    (hW i).differentiable (by norm_num)
  have hDc : ∀ i : Fin 3, Continuous (fun p : ℝ × E3 =>
      fderiv ℝ (fun p : ℝ × E3 => wgrad g (Φ p.1) i p.2) p (0, EuclideanSpace.single i 1)) := fun i =>
    ((hW i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hslW : ∀ (i : Fin 3) (p : ℝ × E3), pdx (wgrad g (Φ p.1) i) i p.2 =
      fderiv ℝ (fun p : ℝ × E3 => wgrad g (Φ p.1) i p.2) p (0, EuclideanSpace.single i 1) := fun i p =>
    slice_fderiv (fun p : ℝ × E3 => wgrad g (Φ p.1) i p.2) p.1 p.2 _ (hWd i _)
  obtain ⟨f, hf⟩ : ∃ f : ℝ × E3 → ℝ, f = fun p => sqrtg g p.2 * (m * Complex.normSq (ψ p.1 p.2)) -
      (1 / lam) * ∑ i, fderiv ℝ (fun p : ℝ × E3 => wgrad g (Φ p.1) i p.2) p (0, EuclideanSpace.single i 1) :=
    ⟨_, rfl⟩
  have hfc : Continuous f := by
    rw [hf]
    exact ((hsqc.comp continuous_snd).mul (continuous_const.mul hnc)).sub
      (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ => hDc i))
  have hf0 : ∀ p, f p = 0 := by
    apply eq_zero_of_test_st f hfc
    intro η hη hc
    set δ : ℝ → E3 → ℝ := fun t y => η (t, y) with hδdef
    have hηd : Differentiable ℝ η := hη.differentiable (by simp)
    have hη2 : ContDiff ℝ 2 η := by exact_mod_cast contDiff_infty.mp hη 2
    have hDη : ∀ i : Fin 3, Continuous (fun p : ℝ × E3 => fderiv ℝ η p (0, EuclideanSpace.single i 1)) ∧
        HasCompactSupport (fun p : ℝ × E3 => fderiv ℝ η p (0, EuclideanSpace.single i 1)) := by
      intro i
      have hg0 : (fun T : ℝ × E3 →L[ℝ] ℝ => T (0, EuclideanSpace.single i 1)) 0 = 0 := by simp
      refine ⟨(hη.continuous_fderiv (by simp)).clm_apply continuous_const, ?_⟩
      have := HasCompactSupport.comp_left (g := fun T : ℝ × E3 →L[ℝ] ℝ => T (0, EuclideanSpace.single i 1))
        (hc.fderiv (𝕜 := ℝ)) hg0
      exact this
    have hslη : ∀ (i : Fin 3) (p : ℝ × E3), pdx (δ p.1) i p.2 = fderiv ℝ η p (0, EuclideanSpace.single i 1) :=
      fun i p => slice_fderiv η p.1 p.2 _ (hηd _)
    have hWδ := fun i => wgrad_st_contDiff g hpd δ hη2 i
    -- integrabilities (compact support times continuous)
    have cs : ∀ w : ℝ × E3 → ℝ, Continuous w → Integrable (fun p => η p * w p) := fun w hw =>
      (hη.continuous.mul hw).integrable_of_hasCompactSupport hc.mul_right
    have csD : ∀ (i : Fin 3) (w : ℝ × E3 → ℝ), Continuous w →
        Integrable (fun p => fderiv ℝ η p (0, EuclideanSpace.single i 1) * w p) := fun i w hw =>
      ((hDη i).1.mul hw).integrable_of_hasCompactSupport (hDη i).2.mul_right
    have iA : ∀ i, Integrable (fun p : ℝ × E3 => fderiv ℝ η p (0, EuclideanSpace.single i 1) *
        wgrad g (Φ p.1) i p.2) := fun i => csD i _ (hW i).continuous
    have iB : ∀ i, Integrable (fun p : ℝ × E3 => fderiv ℝ η p (0, EuclideanSpace.single i 1) *
        wgrad g (δ p.1) i p.2) := fun i => csD i _ (hWδ i).continuous
    have iS : Integrable (fun p : ℝ × E3 => η p * (sqrtg g p.2 * (m * Complex.normSq (ψ p.1 p.2)))) :=
      cs _ ((hsqc.comp continuous_snd).mul (continuous_const.mul hnc))
    have iD : ∀ i, Integrable (fun p : ℝ × E3 => η p *
        fderiv ℝ (fun p : ℝ × E3 => wgrad g (Φ p.1) i p.2) p (0, EuclideanSpace.single i 1)) := fun i =>
      cs _ (hDc i)
    have iW : ∀ i, Integrable (fun p : ℝ × E3 => η p * wgrad g (Φ p.1) i p.2) := fun i =>
      cs _ (hW i).continuous
    have iP : Integrable (fun p : ℝ × E3 => -(η p * (sqrtg g p.2 * (m * Complex.normSq (ψ p.1 p.2)))) -
        1 / lam * ∑ i, fderiv ℝ η p (0, EuclideanSpace.single i 1) * wgrad g (Φ p.1) i p.2) :=
      (show Integrable (fun p : ℝ × E3 => -(η p * (sqrtg g p.2 * (m * Complex.normSq (ψ p.1 p.2)))))
        from iS.neg).sub ((integrable_finsetSum _ fun i _ => iA i).const_mul _)
    have iSn : Integrable (fun p : ℝ × E3 => -(η p * (sqrtg g p.2 * (m * Complex.normSq (ψ p.1 p.2))))) :=
      iS.neg
    have iQ : Integrable (fun p : ℝ × E3 => -(1 / (2 * lam)) *
        ∑ i, fderiv ℝ η p (0, EuclideanSpace.single i 1) * wgrad g (δ p.1) i p.2) :=
      (integrable_finsetSum _ fun i _ => iB i).const_mul _
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∫ p : ℝ × E3, (-(η p * (sqrtg g p.2 * (m * Complex.normSq (ψ p.1 p.2)))) -
        1 / lam * ∑ i, fderiv ℝ η p (0, EuclideanSpace.single i 1) * wgrad g (Φ p.1) i p.2) := ⟨_, rfl⟩
    obtain ⟨Bq, hBq⟩ : ∃ Bq : ℝ, Bq = ∫ p : ℝ × E3, -(1 / (2 * lam)) *
        ∑ i, fderiv ℝ η p (0, EuclideanSpace.single i 1) * wgrad g (δ p.1) i p.2 := ⟨_, rfl⟩
    have hexp : (fun ε : ℝ => ∫ p : ℝ × E3, (actDens g ħ m lam ψ (Φ + ε • δ) p.1 p.2
        - actDens g ħ m lam ψ Φ p.1 p.2) * sqrtg g p.2) = fun ε => ε * A + ε ^ 2 * Bq := by
      funext ε
      have hpt : ∀ p : ℝ × E3, (actDens g ħ m lam ψ (Φ + ε • δ) p.1 p.2 - actDens g ħ m lam ψ Φ p.1 p.2) *
          sqrtg g p.2 = ε * (-(η p * (sqrtg g p.2 * (m * Complex.normSq (ψ p.1 p.2)))) -
            1 / lam * ∑ i, fderiv ℝ η p (0, EuclideanSpace.single i 1) * wgrad g (Φ p.1) i p.2) +
          ε ^ 2 * (-(1 / (2 * lam)) *
            ∑ i, fderiv ℝ η p (0, EuclideanSpace.single i 1) * wgrad g (δ p.1) i p.2) := by
        intro p
        have hΦt : Differentiable ℝ (Φ p.1) := fun y => (hΦd (p.1, y)).comp y
          ((hasFDerivAt_const p.1 y).prodMk (hasFDerivAt_id y)).differentiableAt
        have hδt : Differentiable ℝ (δ p.1) := fun y => (hηd (p.1, y)).comp y
          ((hasFDerivAt_const p.1 y).prodMk (hasFDerivAt_id y)).differentiableAt
        have hsplit : (Φ + ε • δ) p.1 = Φ p.1 + ε • δ p.1 := rfl
        simp only [actDens, hsplit]
        rw [gradG_add_smul g (Φ p.1) (δ p.1) hΦt hδt ε p.2]
        have e1 : gradG g (Φ p.1) (δ p.1) p.2 * sqrtg g p.2 =
            ∑ i, fderiv ℝ η p (0, EuclideanSpace.single i 1) * wgrad g (Φ p.1) i p.2 := by
          rw [gradG_symm, gradG_sqrtg]; simp only [hslη]
        have e2 : gradG g (δ p.1) (Φ p.1) p.2 * sqrtg g p.2 =
            ∑ i, fderiv ℝ η p (0, EuclideanSpace.single i 1) * wgrad g (Φ p.1) i p.2 := by
          rw [gradG_sqrtg]; simp only [hslη]
        have e3 : gradG g (δ p.1) (δ p.1) p.2 * sqrtg g p.2 =
            ∑ i, fderiv ℝ η p (0, EuclideanSpace.single i 1) * wgrad g (δ p.1) i p.2 := by
          rw [gradG_sqrtg]; simp only [hslη]
        rw [← e2, ← e3]
        have e4 : gradG g (Φ p.1) (δ p.1) p.2 * sqrtg g p.2 = gradG g (δ p.1) (Φ p.1) p.2 * sqrtg g p.2 := by
          rw [e1, e2]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hδdef, Prod.mk.eta]
        linear_combination (-(ε / (2 * lam))) * e4
      simp_rw [hpt]
      rw [integral_add (iP.const_mul ε) (iQ.const_mul (ε ^ 2)), integral_const_mul, integral_const_mul,
        hA, hBq]
    have hd := hstatΦ δ hη hc
    rw [hexp] at hd
    have hd2 : HasDerivAt (fun ε : ℝ => ε * A + ε ^ 2 * Bq) A 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).mul_const A).add (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const Bq)
      convert this using 1; simp
    have hA0 : A = 0 := hd2.unique hd
    have hibp : ∀ i, ∫ p : ℝ × E3, fderiv ℝ η p (0, EuclideanSpace.single i 1) * wgrad g (Φ p.1) i p.2 =
        -∫ p : ℝ × E3, η p * fderiv ℝ (fun p : ℝ × E3 => wgrad g (Φ p.1) i p.2) p (0, EuclideanSpace.single i 1) := by
      intro i
      have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (iA i) (iD i) (iW i)
        (fun p _ => hηd p) (fun p _ => hWd i p)
      linarith
    have hint : ∫ p, η p * f p = -A := by
      have pte : ∀ p, η p * f p = η p * (sqrtg g p.2 * (m * Complex.normSq (ψ p.1 p.2))) -
          1 / lam * ∑ i, η p * fderiv ℝ (fun p : ℝ × E3 => wgrad g (Φ p.1) i p.2) p (0, EuclideanSpace.single i 1) := by
        intro p
        simp only [hf, mul_sub, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [pte]
      rw [integral_sub iS ((integrable_finsetSum _ fun i _ => iD i).const_mul _), integral_const_mul,
        integral_finsetSum _ fun i _ => iD i, hA,
        integral_sub iSn ((integrable_finsetSum _ fun i _ => iA i).const_mul _), integral_neg,
        integral_const_mul, integral_finsetSum _ fun i _ => iA i]
      simp only [hibp, Finset.sum_neg_distrib]
      ring
    rw [hint, hA0, neg_zero]
  have h0 := hf0 (t, x)
  simp only [hf] at h0
  have hsum : ∑ i, fderiv ℝ (fun p : ℝ × E3 => wgrad g (Φ p.1) i p.2) (t, x) (0, EuclideanSpace.single i 1) =
      ∑ i, pdx (wgrad g (Φ t) i) i x :=
    Finset.sum_congr rfl fun i _ => (hslW i (t, x)).symm
  rw [hsum, div_wgrad g (Φ t) x (hsq x)] at h0
  have : sqrtg g x * (lapG g (Φ t) x - lam * (m * Complex.normSq (ψ t x))) = 0 := by
    field_simp at h0; linear_combination -h0
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (hsq x)
  · linarith

/-! ## AB-7-1 -/

theorem slice_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}
    (G : ℝ × E3 → F) (hG : ContDiff ℝ n G) (t : ℝ) : ContDiff ℝ n (fun y => G (t, y)) :=
  hG.comp (contDiff_const.prodMk contDiff_id)

theorem dx_re_im (u : E3 → ℂ) (y : E3) (hu : DifferentiableAt ℝ u y) (j : Fin 3) :
    dx u j y = (pdx (fun y => (u y).re) j y : ℂ) + Complex.I * (pdx (fun y => (u y).im) j y : ℂ) := by
  have hre : HasFDerivAt (fun y => (u y).re) (Complex.reCLM.comp (fderiv ℝ u y)) y :=
    Complex.reCLM.hasFDerivAt.comp y hu.hasFDerivAt
  have him : HasFDerivAt (fun y => (u y).im) (Complex.imCLM.comp (fderiv ℝ u y)) y :=
    Complex.imCLM.hasFDerivAt.comp y hu.hasFDerivAt
  simp only [pdx, dx, hre.fderiv, him.fderiv, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    Complex.imCLM_apply]
  rw [mul_comm, Complex.re_add_im]

/-- AB-7-1 (AB L115–119), class B: for C² solutions of iħ∂_tψ = −(ħ²/2m)Δ_γψ + mΦψ with real Φ on
time-independent γ (P-AB-SP, IMPORT), ∂_tρ + (1/√γ)∂_i(√γ jⁱ) = 0 pointwise with
jⁱ = (ħ/m)Im(ψ̄∇ⁱψ); and ∫ρ dV_γ is constant when the boundary integral of j vanishes (`hJ0`,
P-AB-BOUND) and ∂_tρ√γ is dominated (`hdom`). Added hypothesis: ħ ≠ 0 (`hħ`): at ħ = 0 the
statement fails (D33, an uncovered case of the contract's signature, not a property of the
source, which has ħ > 0). -/
theorem AB_7_1 (g : SpatialMetric) (hpd : ∀ x, (g.γ x).PosDef) (ħ m : ℝ) (hm : 0 < m) (hħ : ħ ≠ 0)
    (Φ : ℝ → E3 → ℝ) (ψ : ℝ → E3 → ℂ) (hψ : ContDiff ℝ 2 (fun p : ℝ × E3 => ψ p.1 p.2))
    (hS : ∀ t x, Complex.I * ħ * deriv (fun s => ψ s x) t
      = -(ħ ^ 2 / (2 * m)) * lapGC g (ψ t) x + m * Φ t x * ψ t x) :
    let J := fun (t : ℝ) (i : Fin 3) (y : E3) =>
      sqrtg g y * ∑ j, (g.γ y)⁻¹ i j * (ħ / m * ((starRingEnd ℂ) (ψ t y) * dx (ψ t) j y).im)
    (∀ t x, deriv (fun s => Complex.normSq (ψ s x)) t + (sqrtg g x)⁻¹ * ∑ i, pdx (J t i) i x = 0) ∧
    ((∀ t, ∫ x, ∑ i, pdx (J t i) i x = 0) → (∀ t, Integrable (fun x => ∑ i, pdx (J t i) i x)) →
      (∃ D : E3 → ℝ, Integrable D ∧ ∀ t x, |deriv (fun s => Complex.normSq (ψ s x)) t * sqrtg g x| ≤ D x) →
      ∀ t, HasDerivAt (fun s => ∫ x, Complex.normSq (ψ s x) * sqrtg g x) 0 t) := by
  intro J
  have hdet : ∀ x, 0 < (g.γ x).det := fun x => (hpd x).det_pos
  have hsq : ∀ y, sqrtg g y ≠ 0 := fun y => (Real.sqrt_pos.mpr (hdet y)).ne'
  have hψd : Differentiable ℝ (fun p : ℝ × E3 => ψ p.1 p.2) := hψ.differentiable (by norm_num)
  have hψt : ∀ t, ContDiff ℝ 2 (ψ t) := fun t => slice_contDiff (fun p : ℝ × E3 => ψ p.1 p.2) hψ t
  have hre : ∀ t, ContDiff ℝ 2 (fun y => (ψ t y).re) := fun t => Complex.reCLM.contDiff.comp (hψt t)
  have him : ∀ t, ContDiff ℝ 2 (fun y => (ψ t y).im) := fun t => Complex.imCLM.contDiff.comp (hψt t)
  have hs : ∀ x s, DifferentiableAt ℝ (fun s => ψ s x) s := by
    intro x s
    have h1 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E3)) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s x)
    have h2 := (hψd (s, x)).hasFDerivAt.comp_hasDerivAt s h1
    exact h2.differentiableAt
  -- the current, in real and imaginary parts
  have hJ : ∀ t i, J t i = fun y => ħ / m * ((ψ t y).re * wgrad g (fun y => (ψ t y).im) i y -
      (ψ t y).im * wgrad g (fun y => (ψ t y).re) i y) := by
    intro t i; funext y
    simp only [J, wgrad]
    simp only [dx_re_im (ψ t) y ((hψt t).differentiable (by norm_num) y), Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hdivJ : ∀ t x, (sqrtg g x)⁻¹ * ∑ i, pdx (J t i) i x =
      ħ / m * ((ψ t x).re * lapG g (fun y => (ψ t y).im) x - (ψ t x).im * lapG g (fun y => (ψ t y).re) x) := by
    intro t x
    have hrd : DifferentiableAt ℝ (fun y => (ψ t y).re) x := (hre t).differentiable (by norm_num) x
    have hid : DifferentiableAt ℝ (fun y => (ψ t y).im) x := (him t).differentiable (by norm_num) x
    have hwr : ∀ i, DifferentiableAt ℝ (wgrad g (fun y => (ψ t y).re) i) x := fun i =>
      (wgrad_contDiffAt g _ (hre t) x (hdet x) i).differentiableAt (by norm_num)
    have hwi : ∀ i, DifferentiableAt ℝ (wgrad g (fun y => (ψ t y).im) i) x := fun i =>
      (wgrad_contDiffAt g _ (him t) x (hdet x) i).differentiableAt (by norm_num)
    have hpdJ : ∀ i, pdx (J t i) i x = ħ / m * ((pdx (fun y => (ψ t y).re) i x * wgrad g (fun y => (ψ t y).im) i x
        + (ψ t x).re * pdx (wgrad g (fun y => (ψ t y).im) i) i x) -
        (pdx (fun y => (ψ t y).im) i x * wgrad g (fun y => (ψ t y).re) i x
        + (ψ t x).im * pdx (wgrad g (fun y => (ψ t y).re) i) i x)) := by
      intro i
      rw [hJ t i]
      have h1 : HasFDerivAt (fun y => (ψ t y).re * wgrad g (fun y => (ψ t y).im) i y -
          (ψ t y).im * wgrad g (fun y => (ψ t y).re) i y)
          (((ψ t x).re • fderiv ℝ (wgrad g (fun y => (ψ t y).im) i) x +
            wgrad g (fun y => (ψ t y).im) i x • fderiv ℝ (fun y => (ψ t y).re) x) -
           ((ψ t x).im • fderiv ℝ (wgrad g (fun y => (ψ t y).re) i) x +
            wgrad g (fun y => (ψ t y).re) i x • fderiv ℝ (fun y => (ψ t y).im) x)) x :=
        (hrd.hasFDerivAt.mul (hwi i).hasFDerivAt).sub (hid.hasFDerivAt.mul (hwr i).hasFDerivAt)
      have h2 := h1.const_mul (ħ / m)
      simp only [pdx]
      rw [h2.fderiv]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply, smul_eq_mul]
      ring
    simp only [hpdJ]
    have s1 : ∑ i, pdx (fun y => (ψ t y).re) i x * wgrad g (fun y => (ψ t y).im) i x =
        ∑ i, pdx (fun y => (ψ t y).im) i x * wgrad g (fun y => (ψ t y).re) i x := by
      rw [← gradG_sqrtg, ← gradG_sqrtg, gradG_symm]
    have s2 := div_wgrad g (fun y => (ψ t y).im) x (hsq x)
    have s3 := div_wgrad g (fun y => (ψ t y).re) x (hsq x)
    rw [← Finset.mul_sum]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [s1, s2, s3]
    have h0 := hsq x
    field_simp
    ring
  -- the time derivative of ρ
  have hn_gen : ∀ x s, HasDerivAt (fun s => Complex.normSq (ψ s x))
      (2 * ((ψ s x).re * (deriv (fun s => ψ s x) s).re + (ψ s x).im * (deriv (fun s => ψ s x) s).im)) s := by
    intro x s
    have hd := (hs x s).hasDerivAt
    have hre' : HasDerivAt (fun s => (ψ s x).re) (deriv (fun s => ψ s x) s).re s := by
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd; exact this
    have him' : HasDerivAt (fun s => (ψ s x).im) (deriv (fun s => ψ s x) s).im s := by
      have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hd; exact this
    have h3 := (hre'.mul hre').add (him'.mul him')
    have e : (fun s => Complex.normSq (ψ s x)) =
        fun s => (ψ s x).re * (ψ s x).re + (ψ s x).im * (ψ s x).im := by
      funext s; simp [Complex.normSq_apply]
    rw [e]
    exact h3.congr_deriv (by ring)
  have hdt : ∀ t x, deriv (fun s => Complex.normSq (ψ s x)) t =
      ħ / m * ((ψ t x).im * lapG g (fun y => (ψ t y).re) x - (ψ t x).re * lapG g (fun y => (ψ t y).im) x) := by
    intro t x
    rw [(hn_gen x t).deriv]
    have hSt' : Complex.I * (ħ : ℂ) * deriv (fun s => ψ s x) t =
        ((-(ħ ^ 2 / (2 * m)) : ℝ) : ℂ) * lapGC g (ψ t) x + ((m * Φ t x : ℝ) : ℂ) * ψ t x := by
      rw [hS t x]; push_cast; ring
    have hR := congrArg Complex.re hSt'
    have hI := congrArg Complex.im hSt'
    simp only [lapGC, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      zero_mul, one_mul, mul_zero, sub_zero, zero_sub, zero_add, add_zero] at hR hI
    have hm0 : m ≠ 0 := hm.ne'
    have eR : (deriv (fun s => ψ s x) t).re =
        (-(ħ ^ 2 / (2 * m)) * lapG g (fun y => (ψ t y).im) x + m * Φ t x * (ψ t x).im) / ħ := by
      rw [eq_div_iff hħ]; linarith
    have eI : (deriv (fun s => ψ s x) t).im =
        -((-(ħ ^ 2 / (2 * m)) * lapG g (fun y => (ψ t y).re) x + m * Φ t x * (ψ t x).re) / ħ) := by
      rw [neg_div', eq_div_iff hħ]; linarith
    rw [eR, eI]
    field_simp
    ring
  have part1 : ∀ t x, deriv (fun s => Complex.normSq (ψ s x)) t + (sqrtg g x)⁻¹ * ∑ i, pdx (J t i) i x = 0 := by
    intro t x; rw [hdt, hdivJ]; ring
  refine ⟨part1, fun hJ0 hJint hdomex t => ?_⟩
  obtain ⟨D, hD, hdom⟩ := hdomex
  have hsqc : Continuous (sqrtg g) := (det_contDiff g).continuous.sqrt
  set F : ℝ → E3 → ℝ := fun s x => Complex.normSq (ψ s x) * sqrtg g x with hFdef
  set F' : ℝ → E3 → ℝ := fun s x => deriv (fun s => Complex.normSq (ψ s x)) s * sqrtg g x with hF'def
  have hnorm_d : ∀ x s, HasDerivAt (fun s => Complex.normSq (ψ s x)) (deriv (fun s => Complex.normSq (ψ s x)) s) s :=
    fun x s => (hn_gen x s).differentiableAt.hasDerivAt
  have hFd : ∀ x s, HasDerivAt (fun s => F s x) (F' s x) s := fun x s => (hnorm_d x s).mul_const _
  have hFc : ∀ s, Continuous (F s) := fun s =>
    (Complex.continuous_normSq.comp (hψt s).continuous).mul hsqc
  have hF'eq : ∀ s x, F' s x = -∑ i, pdx (J s i) i x := by
    intro s x
    simp only [hF'def]
    have := part1 s x
    have hs0 := hsq x
    field_simp at this
    linarith
  by_cases hint : Integrable (F t)
  · have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F) (F' := F')
      (x₀ := t) (s := Set.univ) Filter.univ_mem (Filter.Eventually.of_forall fun s => (hFc s).aestronglyMeasurable)
      hint ((hJint t).neg.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun x => (hF'eq t x).symm))
      (Filter.Eventually.of_forall fun x s _ => by simpa [hF'def, Real.norm_eq_abs] using hdom s x) hD
      (Filter.Eventually.of_forall fun x s _ => hFd x s)
    have h0 : ∫ x, F' t x = 0 := by
      simp only [hF'eq, integral_neg, hJ0 t, neg_zero]
    rw [h0] at key
    exact key.2
  · -- not integrable at t, hence at no s (the difference is dominated by |s − t| D)
    have hni : ∀ s, ¬ Integrable (F s) := by
      intro s hs'
      apply hint
      have hb : ∀ x, ‖F t x - F s x‖ ≤ |t - s| * D x := by
        intro x
        have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := fun s => F s x) (s := Set.univ)
          (C := D x) (fun r _ => (hFd x r).differentiableAt)
          (fun r _ => by rw [(hFd x r).deriv]; simpa [hF'def, Real.norm_eq_abs] using hdom r x)
          convex_univ (Set.mem_univ s) (Set.mem_univ t)
        rw [Real.norm_eq_abs] at this ⊢
        calc |F t x - F s x| ≤ D x * ‖t - s‖ := this
          _ = |t - s| * D x := by rw [Real.norm_eq_abs, mul_comm]
      have hdiff : Integrable (fun x => F t x - F s x) :=
        (hD.const_mul |t - s|).mono' ((hFc t).sub (hFc s)).aestronglyMeasurable
          (Filter.Eventually.of_forall hb)
      have := hdiff.add hs'
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp
    have hz : (fun s => ∫ x, Complex.normSq (ψ s x) * sqrtg g x) = fun _ => 0 := by
      funext s; exact integral_undef (hni s)
    rw [hz]
    exact hasDerivAt_const t 0


/-! ## Product and chain rules for Δ_γ (shared by AB-7-2) -/

section rules
variable (g : SpatialMetric)

theorem pdx_mul' (f h : E3 → ℝ) (y : E3) (hf : DifferentiableAt ℝ f y) (hh : DifferentiableAt ℝ h y)
    (j : Fin 3) : pdx (fun y => f y * h y) j y = f y * pdx h j y + h y * pdx f j y := by
  have e : fderiv ℝ (fun y => f y * h y) y = f y • fderiv ℝ h y + h y • fderiv ℝ f y :=
    (hf.hasFDerivAt.mul hh.hasFDerivAt).fderiv
  unfold pdx
  rw [e]
  simp

theorem pdx_comp' (F : ℝ → ℝ) (u : E3 → ℝ) (y : E3) (hF : DifferentiableAt ℝ F (u y))
    (hu : DifferentiableAt ℝ u y) (j : Fin 3) :
    pdx (fun y => F (u y)) j y = deriv F (u y) * pdx u j y := by
  have h : HasFDerivAt (fun y => F (u y))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv F (u y))).comp (fderiv ℝ u y)) y :=
    hF.hasDerivAt.hasFDerivAt.comp y hu.hasFDerivAt
  simp only [pdx, h.fderiv]
  simp [mul_comm]

theorem wgrad_mul (f h : E3 → ℝ) (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) (i : Fin 3) :
    wgrad g (fun y => f y * h y) i = fun y => f y * wgrad g h i y + h y * wgrad g f i y := by
  funext y
  simp only [wgrad, pdx_mul' f h y (hf y) (hh y), Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem wgrad_comp (F : ℝ → ℝ) (u : E3 → ℝ) (hF : Differentiable ℝ F) (hu : Differentiable ℝ u) (i : Fin 3) :
    wgrad g (fun y => F (u y)) i = fun y => deriv F (u y) * wgrad g u i y := by
  funext y
  simp only [wgrad, pdx_comp' F u y (hF _) (hu y), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem gradG_comp_right (f : E3 → ℝ) (F : ℝ → ℝ) (u : E3 → ℝ) (x : E3) (hF : DifferentiableAt ℝ F (u x))
    (hu : DifferentiableAt ℝ u x) :
    gradG g f (fun y => F (u y)) x = deriv F (u x) * gradG g f u x := by
  simp only [gradG, pdx_comp' F u x hF hu, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Δ_γ(fh) = fΔ_γh + hΔ_γf + 2γ^{ij}∂_if∂_jh. -/
theorem lapG_mul (hpd : ∀ x, (g.γ x).PosDef) (f h : E3 → ℝ) (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (x : E3) : lapG g (fun y => f y * h y) x = f x * lapG g h x + h x * lapG g f x + 2 * gradG g f h x := by
  have hdet : ∀ x, 0 < (g.γ x).det := fun x => (hpd x).det_pos
  have hsq : sqrtg g x ≠ 0 := (Real.sqrt_pos.mpr (hdet x)).ne'
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hhd : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hwf : ∀ i, DifferentiableAt ℝ (wgrad g f i) x := fun i =>
    (wgrad_contDiffAt g f hf x (hdet x) i).differentiableAt (by norm_num)
  have hwh : ∀ i, DifferentiableAt ℝ (wgrad g h i) x := fun i =>
    (wgrad_contDiffAt g h hh x (hdet x) i).differentiableAt (by norm_num)
  have hpd' : ∀ i, pdx (wgrad g (fun y => f y * h y) i) i x =
      (f x * pdx (wgrad g h i) i x + wgrad g h i x * pdx f i x) +
      (h x * pdx (wgrad g f i) i x + wgrad g f i x * pdx h i x) := by
    intro i
    rw [wgrad_mul g f h hfd hhd i]
    have e : fderiv ℝ (fun y => f y * wgrad g h i y + h y * wgrad g f i y) x =
        (f x • fderiv ℝ (wgrad g h i) x + wgrad g h i x • fderiv ℝ f x) +
        (h x • fderiv ℝ (wgrad g f i) x + wgrad g f i x • fderiv ℝ h x) :=
      (((hfd x).hasFDerivAt.mul (hwh i).hasFDerivAt).add ((hhd x).hasFDerivAt.mul (hwf i).hasFDerivAt)).fderiv
    unfold pdx
    rw [e]
    simp
  unfold lapG
  simp only [hpd', Finset.sum_add_distrib, ← Finset.mul_sum]
  have s1 : ∑ i, wgrad g h i x * pdx f i x = gradG g f h x * sqrtg g x := by
    rw [gradG_sqrtg]; exact Finset.sum_congr rfl fun i _ => by ring
  have s2 : ∑ i, wgrad g f i x * pdx h i x = gradG g f h x * sqrtg g x := by
    rw [gradG_symm, gradG_sqrtg]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [s1, s2]
  field_simp
  ring

/-- Δ_γ(F ∘ u) = F'(u)Δ_γu + F''(u)γ^{ij}∂_iu∂_ju. -/
theorem lapG_comp (hpd : ∀ x, (g.γ x).PosDef) (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (u : E3 → ℝ)
    (hu : ContDiff ℝ 2 u) (x : E3) :
    lapG g (fun y => F (u y)) x = deriv F (u x) * lapG g u x + deriv (deriv F) (u x) * gradG g u u x := by
  have hdet : ∀ x, 0 < (g.γ x).det := fun x => (hpd x).det_pos
  have hsq : sqrtg g x ≠ 0 := (Real.sqrt_pos.mpr (hdet x)).ne'
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hud : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdF : Differentiable ℝ (deriv F) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hF).2.2.differentiable (by norm_num)
  have hwu : ∀ i, DifferentiableAt ℝ (wgrad g u i) x := fun i =>
    (wgrad_contDiffAt g u hu x (hdet x) i).differentiableAt (by norm_num)
  have hpd' : ∀ i, pdx (wgrad g (fun y => F (u y)) i) i x =
      deriv F (u x) * pdx (wgrad g u i) i x + wgrad g u i x * (deriv (deriv F) (u x) * pdx u i x) := by
    intro i
    rw [wgrad_comp g F u hFd hud i]
    have hc : DifferentiableAt ℝ (fun y => deriv F (u y)) x := (hdF _).comp x (hud x)
    rw [pdx_mul' (fun y => deriv F (u y)) (wgrad g u i) x hc (hwu i),
      pdx_comp' (deriv F) u x (hdF _) (hud x)]
  unfold lapG
  simp only [hpd', Finset.sum_add_distrib, ← Finset.mul_sum]
  have s1 : ∑ i, wgrad g u i x * (deriv (deriv F) (u x) * pdx u i x) =
      deriv (deriv F) (u x) * (gradG g u u x * sqrtg g x) := by
    rw [gradG_sqrtg, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [s1]
  field_simp

end rules

/-! ## AB-7-2 -/

theorem polar_form (r s ħ : ℝ) :
    (r : ℂ) * Complex.exp (Complex.I * s / ħ) = ((r * Real.cos (s / ħ) : ℝ) : ℂ) + ((r * Real.sin (s / ħ) : ℝ) : ℂ) * Complex.I := by
  rw [show Complex.I * (s : ℂ) / (ħ : ℂ) = ((s / ħ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

/-- AB-7-2 (AB L123–125), class B: writing ψ = √ρ e^{iS/ħ} away from nodes (ρ > 0) in a C² solution
of the Schrödinger–Poisson equation (P-AB-SP, IMPORT), the real part divided by ψ is the
Hamilton–Jacobi equation ∂_tS + |∇S|²_γ/(2m) + mΦ + Q = 0 with Q = −(ħ²/(2m))(Δ_γ√ρ/√ρ). -/
theorem AB_7_2 (g : SpatialMetric) (hpd : ∀ x, (g.γ x).PosDef) (ħ m : ℝ) (hħ : 0 < ħ) (hm : 0 < m)
    (Φ : ℝ → E3 → ℝ) (ρ S : ℝ → E3 → ℝ) (hρ : ContDiff ℝ 2 (fun p : ℝ × E3 => ρ p.1 p.2))
    (hS2 : ContDiff ℝ 2 (fun p : ℝ × E3 => S p.1 p.2)) (hpos : ∀ t x, 0 < ρ t x)
    (hS : ∀ t x, Complex.I * ħ * deriv (fun s => (Real.sqrt (ρ s x) : ℂ) * Complex.exp (Complex.I * S s x / ħ)) t
      = -(ħ ^ 2 / (2 * m)) * lapGC g (fun y => (Real.sqrt (ρ t y) : ℂ) * Complex.exp (Complex.I * S t y / ħ)) x
        + m * Φ t x * ((Real.sqrt (ρ t x) : ℂ) * Complex.exp (Complex.I * S t x / ħ))) (t : ℝ) (x : E3) :
    deriv (fun s => S s x) t + gradG g (S t) (S t) x / (2 * m) + m * Φ t x
      - ħ ^ 2 / (2 * m) * (lapG g (fun y => Real.sqrt (ρ t y)) x / Real.sqrt (ρ t x)) = 0 := by
  have hħ0 : ħ ≠ 0 := hħ.ne'
  have hm0 : m ≠ 0 := hm.ne'
  -- the space slice at t
  have hρt : ContDiff ℝ 2 (ρ t) := slice_contDiff (fun p : ℝ × E3 => ρ p.1 p.2) hρ t
  have hSt : ContDiff ℝ 2 (S t) := slice_contDiff (fun p : ℝ × E3 => S p.1 p.2) hS2 t
  obtain ⟨A, hA⟩ : ∃ A : E3 → ℝ, A = fun y => Real.sqrt (ρ t y) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : E3 → ℝ, θ = fun y => S t y / ħ := ⟨_, rfl⟩
  have hAc : ContDiff ℝ 2 A := by
    rw [hA, contDiff_iff_contDiffAt]; intro y; exact hρt.contDiffAt.sqrt (hpos t y).ne'
  have hθc : ContDiff ℝ 2 θ := by rw [hθ]; exact hSt.div_const ħ
  have hAd : Differentiable ℝ A := hAc.differentiable (by norm_num)
  have hθd : Differentiable ℝ θ := hθc.differentiable (by norm_num)
  have hcos : ContDiff ℝ 2 Real.cos := Real.contDiff_cos
  have hsin : ContDiff ℝ 2 Real.sin := Real.contDiff_sin
  have dcos : deriv Real.cos = fun z => -Real.sin z := Real.deriv_cos'
  have dsin : deriv Real.sin = Real.cos := Real.deriv_sin
  have ddcos : deriv (deriv Real.cos) = fun z => -Real.cos z := by
    rw [dcos]; funext z; simp
  have ddsin : deriv (deriv Real.sin) = fun z => -Real.sin z := by rw [dsin, dcos]
  -- the two real parts of ψ(t) and their Laplacians
  have reim : ∀ u v : ℝ, ((u : ℂ) + (v : ℂ) * Complex.I).re = u ∧ ((u : ℂ) + (v : ℂ) * Complex.I).im = v := by
    intro u v; constructor <;> simp
  have hre : (fun y => ((Real.sqrt (ρ t y) : ℂ) * Complex.exp (Complex.I * S t y / ħ)).re) =
      fun y => A y * Real.cos (θ y) := by
    funext y; rw [polar_form, (reim _ _).1, hA, hθ]
  have him : (fun y => ((Real.sqrt (ρ t y) : ℂ) * Complex.exp (Complex.I * S t y / ħ)).im) =
      fun y => A y * Real.sin (θ y) := by
    funext y; rw [polar_form, (reim _ _).2, hA, hθ]
  have L1 : lapG g (fun y => A y * Real.cos (θ y)) x =
      A x * (-Real.sin (θ x) * lapG g θ x + -Real.cos (θ x) * gradG g θ θ x) + Real.cos (θ x) * lapG g A x +
        2 * (-Real.sin (θ x) * gradG g A θ x) := by
    rw [lapG_mul g hpd A (fun y => Real.cos (θ y)) hAc (hcos.comp hθc) x,
      lapG_comp g hpd Real.cos hcos θ hθc x,
      gradG_comp_right g A Real.cos θ x (Real.differentiable_cos _) (hθd x), ddcos, dcos]
  have L2 : lapG g (fun y => A y * Real.sin (θ y)) x =
      A x * (Real.cos (θ x) * lapG g θ x + -Real.sin (θ x) * gradG g θ θ x) + Real.sin (θ x) * lapG g A x +
        2 * (Real.cos (θ x) * gradG g A θ x) := by
    rw [lapG_mul g hpd A (fun y => Real.sin (θ y)) hAc (hsin.comp hθc) x,
      lapG_comp g hpd Real.sin hsin θ hθc x,
      gradG_comp_right g A Real.sin θ x (Real.differentiable_sin _) (hθd x), ddsin, dsin]
  -- gradG of θ = S/ħ
  have hGθ : gradG g θ θ x = gradG g (S t) (S t) x / ħ ^ 2 := by
    have hF : ∀ z, HasDerivAt (fun z : ℝ => z / ħ) (1 / ħ) z := fun z => (hasDerivAt_id' z).div_const ħ
    have e : θ = fun y => (fun z : ℝ => z / ħ) (S t y) := by rw [hθ]
    have hdF : deriv (fun z : ℝ => z / ħ) = fun _ => 1 / ħ := funext fun z => (hF z).deriv
    have hSd : DifferentiableAt ℝ (S t) x := hSt.differentiable (by norm_num) x
    rw [e, gradG_comp_right g _ (fun z : ℝ => z / ħ) (S t) x (hF _).differentiableAt hSd, gradG_symm,
      gradG_comp_right g _ (fun z : ℝ => z / ħ) (S t) x (hF _).differentiableAt hSd, hdF]
    field_simp
  -- the time slice at x
  obtain ⟨a, ha⟩ : ∃ a : ℝ → ℝ, a = fun s => Real.sqrt (ρ s x) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, b = fun s => S s x / ħ := ⟨_, rfl⟩
  have hρd : Differentiable ℝ (fun p : ℝ × E3 => ρ p.1 p.2) := hρ.differentiable (by norm_num)
  have hSd2 : Differentiable ℝ (fun p : ℝ × E3 => S p.1 p.2) := hS2.differentiable (by norm_num)
  have htime : ∀ (G : ℝ × E3 → ℝ), Differentiable ℝ G → DifferentiableAt ℝ (fun s => G (s, x)) t := by
    intro G hG
    have h1 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E3)) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
    exact ((hG (t, x)).hasFDerivAt.comp_hasDerivAt t h1).differentiableAt
  have had : DifferentiableAt ℝ a t := by
    rw [ha]; exact (htime _ hρd).sqrt (hpos t x).ne'
  have hbd : DifferentiableAt ℝ b t := by
    rw [hb]; exact (htime _ hSd2).div_const ħ
  have hpsi : (fun s => (Real.sqrt (ρ s x) : ℂ) * Complex.exp (Complex.I * S s x / ħ)) =
      fun s => ((a s * Real.cos (b s) : ℝ) : ℂ) + ((a s * Real.sin (b s) : ℝ) : ℂ) * Complex.I := by
    funext s; rw [polar_form, ha, hb]
  have hdre : HasDerivAt (fun s => a s * Real.cos (b s))
      (deriv a t * Real.cos (b t) + a t * (-Real.sin (b t) * deriv b t)) t :=
    had.hasDerivAt.mul ((Real.hasDerivAt_cos (b t)).comp t hbd.hasDerivAt |>.congr_deriv (by ring))
  have hdim : HasDerivAt (fun s => a s * Real.sin (b s))
      (deriv a t * Real.sin (b t) + a t * (Real.cos (b t) * deriv b t)) t :=
    had.hasDerivAt.mul ((Real.hasDerivAt_sin (b t)).comp t hbd.hasDerivAt |>.congr_deriv (by ring))
  have hdψ : deriv (fun s => (Real.sqrt (ρ s x) : ℂ) * Complex.exp (Complex.I * S s x / ħ)) t =
      ((deriv a t * Real.cos (b t) + a t * (-Real.sin (b t) * deriv b t) : ℝ) : ℂ) +
      ((deriv a t * Real.sin (b t) + a t * (Real.cos (b t) * deriv b t) : ℝ) : ℂ) * Complex.I := by
    rw [hpsi]
    exact (hdre.ofReal_comp.add (hdim.ofReal_comp.mul_const Complex.I)).deriv
  -- real and imaginary parts of the equation
  have hSt' := hS t x
  rw [hdψ, polar_form] at hSt'
  have hlap : lapGC g (fun y => (Real.sqrt (ρ t y) : ℂ) * Complex.exp (Complex.I * S t y / ħ)) x =
      (lapG g (fun y => A y * Real.cos (θ y)) x : ℂ) + Complex.I * (lapG g (fun y => A y * Real.sin (θ y)) x : ℂ) := by
    simp only [lapGC, hre, him]
  rw [hlap] at hSt'
  have hSt'' : Complex.I * ((ħ * (deriv a t * Real.cos (b t) + a t * (-Real.sin (b t) * deriv b t)) : ℝ) : ℂ) +
      Complex.I * ((ħ * (deriv a t * Real.sin (b t) + a t * (Real.cos (b t) * deriv b t)) : ℝ) : ℂ) * Complex.I =
      ((-(ħ ^ 2 / (2 * m)) * lapG g (fun y => A y * Real.cos (θ y)) x : ℝ) : ℂ) +
      Complex.I * ((-(ħ ^ 2 / (2 * m)) * lapG g (fun y => A y * Real.sin (θ y)) x : ℝ) : ℂ) +
      ((m * Φ t x * (Real.sqrt (ρ t x) * Real.cos (S t x / ħ)) : ℝ) : ℂ) +
      ((m * Φ t x * (Real.sqrt (ρ t x) * Real.sin (S t x / ħ)) : ℝ) : ℂ) * Complex.I := by
    push_cast at hSt' ⊢
    linear_combination hSt'
  have hR := congrArg Complex.re hSt''
  have hI := congrArg Complex.im hSt''
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, zero_sub, mul_one, add_zero,
    zero_add, one_mul, neg_zero] at hR hI
  -- identify the slices at (t, x)
  have hat : a t = A x := by rw [ha, hA]
  have hbt : b t = θ x := by rw [hb, hθ]
  have hdb : deriv b t = deriv (fun s => S s x) t / ħ := by
    rw [hb]; exact (((htime _ hSd2).hasDerivAt.div_const ħ).deriv)
  rw [hat, hbt] at hR hI
  rw [show Real.sqrt (ρ t x) = A x by rw [hA], show S t x / ħ = θ x by rw [hθ]] at hR hI
  rw [L1] at hR
  rw [L2] at hI
  have hsc : Real.cos (θ x) ^ 2 + Real.sin (θ x) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  -- combine: cos·(real part) + sin·(imaginary part)
  have key : -ħ * A x * deriv b t =
      -(ħ ^ 2 / (2 * m)) * (lapG g A x - A x * gradG g θ θ x) + m * Φ t x * A x := by
    linear_combination Real.cos (θ x) * hR + Real.sin (θ x) * hI +
      (-((-ħ * A x * deriv b t) - (-(ħ ^ 2 / (2 * m)) * (lapG g A x - A x * gradG g θ θ x) + m * Φ t x * A x))) * hsc
  have hApos : 0 < A x := by rw [hA]; exact Real.sqrt_pos.mpr (hpos t x)
  have hA0 : A x ≠ 0 := hApos.ne'
  rw [hdb, hGθ] at key
  have key' : ħ ^ 2 / (2 * m) * lapG g A x =
      A x * deriv (fun s => S s x) t + A x * gradG g (S t) (S t) x / (2 * m) + m * Φ t x * A x := by
    have e1 : -ħ * A x * (deriv (fun s => S s x) t / ħ) = -(A x * deriv (fun s => S s x) t) := by
      field_simp
    have e2 : -(ħ ^ 2 / (2 * m)) * (lapG g A x - A x * (gradG g (S t) (S t) x / ħ ^ 2)) =
        -(ħ ^ 2 / (2 * m)) * lapG g A x + A x * gradG g (S t) (S t) x / (2 * m) := by
      field_simp
      ring
    rw [e1, e2] at key
    linarith
  have hAx : Real.sqrt (ρ t x) = A x := by rw [hA]
  rw [hAx, ← hA]
  rw [show ħ ^ 2 / (2 * m) * (lapG g A x / A x) = (ħ ^ 2 / (2 * m) * lapG g A x) / A x by ring, key']
  field_simp
  ring

/-! ## AB-9-1, its Φ-conjunct -/

/-- AB-9-1 (AB L155–159), class B, the first conjunct: varying Φ in the action S (P-AB-ACT) yields
Δ_γΦ = λμ, with μ = m|ψ|², at every (t, x). This is AB_9_3 under AB-9-1's hypotheses (the
ψ-stationarity `hstatψ` is not needed for it). The second conjunct (varying ψ* yields the
Schrödinger–Poisson equation) is a goal in `Gemini.B.OverlapCurvedTargets`. Test functions are C^∞
(D31). -/
theorem AB_9_1_phi (g : SpatialMetric) (hpd : ∀ x, (g.γ x).PosDef) (ħ m lam : ℝ) (hm : 0 < m)
    (hlam : 0 < lam) (ψ : ℝ → E3 → ℂ) (Φ : ℝ → E3 → ℝ)
    (hψ : ContDiff ℝ 2 (fun p : ℝ × E3 => ψ p.1 p.2)) (hΦ : ContDiff ℝ 2 (fun p : ℝ × E3 => Φ p.1 p.2))
    (hstatΦ : ∀ δ : ℝ → E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E3 => δ p.1 p.2) →
      HasCompactSupport (fun p : ℝ × E3 => δ p.1 p.2) →
      HasDerivAt (fun ε : ℝ => ∫ p : ℝ × E3, (actDens g ħ m lam ψ (Φ + ε • δ) p.1 p.2
        - actDens g ħ m lam ψ Φ p.1 p.2) * sqrtg g p.2) 0 0)
    (hstatψ : ∀ δ : ℝ → E3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E3 => δ p.1 p.2) →
      HasCompactSupport (fun p : ℝ × E3 => δ p.1 p.2) →
      HasDerivAt (fun ε : ℝ => ∫ p : ℝ × E3, (actDens g ħ m lam (ψ + ε • δ) Φ p.1 p.2
        - actDens g ħ m lam ψ Φ p.1 p.2) * sqrtg g p.2) 0 0) :
    ∀ t x, lapG g (Φ t) x = lam * (m * Complex.normSq (ψ t x)) :=
  fun t x => AB_9_3 g hpd ħ m lam hm hlam ψ Φ hψ hΦ hstatΦ t x

end GUT.OverlapCurved

#print axioms GUT.OverlapCurved.contDiff_coord
#print axioms GUT.OverlapCurved.AB_1_1
#print axioms GUT.OverlapCurved.AB_7_4
#print axioms GUT.OverlapCurved.AB_9_2
#print axioms GUT.OverlapCurved.AB_11_2
#print axioms GUT.OverlapCurved.AB_11_3
#print axioms GUT.OverlapCurved.AB_11_3_label_as_printed_fails
#print axioms GUT.OverlapCurved.AB_1_2
#print axioms GUT.OverlapCurved.AB_5_4_fubini
#print axioms GUT.OverlapCurved.AB_6_1
#print axioms GUT.OverlapCurved.AB_8_1
#print axioms GUT.OverlapCurved.AB_8_2
#print axioms GUT.OverlapCurved.AB_8_3
#print axioms GUT.OverlapCurved.AB_9_4
#print axioms GUT.OverlapCurved.AB_6_3
#print axioms GUT.OverlapCurved.AB_6_4
#print axioms GUT.OverlapCurved.det_contDiff
#print axioms GUT.OverlapCurved.inv_entry_contDiffAt
#print axioms GUT.OverlapCurved.sqrtg_contDiffAt
#print axioms GUT.OverlapCurved.pdx_contDiff
#print axioms GUT.OverlapCurved.wgrad_contDiffAt
#print axioms GUT.OverlapCurved.wgrad_contDiffOn
#print axioms GUT.OverlapCurved.pdx_wgrad_continuousOn
#print axioms GUT.OverlapCurved.gradG_sqrtg
#print axioms GUT.OverlapCurved.gradG_symm
#print axioms GUT.OverlapCurved.div_wgrad
#print axioms GUT.OverlapCurved.cs_mul_integrable
#print axioms GUT.OverlapCurved.pdx_test
#print axioms GUT.OverlapCurved.eq_zero_of_test
#print axioms GUT.OverlapCurved.AB_5_1
#print axioms GUT.OverlapCurved.AB_5_2
#print axioms GUT.OverlapCurved.pdx_add_smul
#print axioms GUT.OverlapCurved.gradG_add_smul
#print axioms GUT.OverlapCurved.AB_4_2
#print axioms GUT.OverlapCurved.inv_diag3
#print axioms GUT.OverlapCurved.pdx_comp0
#print axioms GUT.OverlapCurved.AB_6_2
#print axioms GUT.OverlapCurved.slice_fderiv
#print axioms GUT.OverlapCurved.wgrad_st_contDiff
#print axioms GUT.OverlapCurved.eq_zero_of_test_st
#print axioms GUT.OverlapCurved.AB_9_3
#print axioms GUT.OverlapCurved.slice_contDiff
#print axioms GUT.OverlapCurved.dx_re_im
#print axioms GUT.OverlapCurved.AB_7_1
#print axioms GUT.OverlapCurved.pdx_mul'
#print axioms GUT.OverlapCurved.pdx_comp'
#print axioms GUT.OverlapCurved.wgrad_mul
#print axioms GUT.OverlapCurved.wgrad_comp
#print axioms GUT.OverlapCurved.gradG_comp_right
#print axioms GUT.OverlapCurved.lapG_mul
#print axioms GUT.OverlapCurved.lapG_comp
#print axioms GUT.OverlapCurved.polar_form
#print axioms GUT.OverlapCurved.AB_7_2
#print axioms GUT.OverlapCurved.AB_9_1_phi
