import Gemini.A.Defs

/-!
# Gemini · B · BornExponent (contract D.7): Appendix A

Agent B, prompt 2 (GEM-2B). Certified module: no `sorry`, no `admit`, no `axiom`, no
trust-expanding step; every theorem ends with `#print axioms`.

Source: `lean_package/source_markdown/Appendix_A__Probability_Density_____Continuity_and_Conservation_Bookkeeping.md`
(not edited by EDIT-1).

AA labels its own premises (AA L17–25); here they are named hypotheses, with the labels of contract
B.2 beside AA's own: P-L1-VOL ("Positive finite integral ∫q d³x is constant along each admitted
evolution", AA "HYPOTHESIS (Untraced / Load-bearing postulate)"; rule 7: UNTRACED) is `hcons`;
P-AA-LOC (q = F(|ψ|) with one universal F; UNTRACED) is the form of the statements, written through
G(r) := F(√r), the function of the intensity; P-AA-SAMPLE (P(B) = Vol_γ(B)/V; UNTRACED);
P-AA-ISO (γ_ij = λ²δ_ij; UNTRACED); P-AA-TRANS (local volume transport, route 3 only; UNTRACED);
P-W6-TDSE (the reference-space Schrödinger equation; AA "IMPORT"); P-L1-PROB (normalization;
IMPORT). The technical conditions of P-AA-TECH are stated in each signature.

The Born rule P(B) = ∫_B|ψ|² is DERIVED in AA on these premises (AA-2-11); in W6 and AB the same
rule is an IMPORT (P-W6-BORN). The contract keeps both and does not choose (B.3).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Real Filter Topology MeasureTheory Set
open scoped Pointwise

namespace GUT.BornExponent
open WaveCore

/-- A normalized free evolution on ℝ×ℝ³ (P-W6-TDSE with U = 0; κ = ħ/m). -/
structure FreeEvolution (κ : ℝ) where
  ψ : ℝ → E3 → ℂ
  hsmooth : ContDiff ℝ 2 (fun p : ℝ × E3 => ψ p.1 p.2)
  heq : ∀ t x, Complex.I * deriv (fun s => ψ s x) t = -(κ / 2) * lapC (ψ t) x
  hnorm : ∀ t, ∫ x, Complex.normSq (ψ t x) = 1

/-- The Gaussian intensity of E2: n_s(x) = a e^{−|x|²/s²}, a = π^{−3/2}s^{−3}. -/
noncomputable def nS (s : ℝ) (x : E3) : ℝ := (π ^ ((3 : ℝ) / 2) * s ^ 3)⁻¹ * Real.exp (-‖x‖ ^ 2 / s ^ 2)
/-- The width along the free Gaussian evolution, s(t)² = s₀² + κ²t²/s₀². -/
noncomputable def sAt (κ s₀ t : ℝ) : ℝ := Real.sqrt (s₀ ^ 2 + κ ^ 2 * t ^ 2 / s₀ ^ 2)
noncomputable def bT (κ s₀ t : ℝ) : ℂ := (s₀ ^ 2 : ℂ) + Complex.I * κ * t
/-- E2, with the principal power (Re b > 0). -/
noncomputable def psiE2 (κ s₀ t : ℝ) (x : E3) : ℂ :=
  ((π * s₀ ^ 2 : ℝ) : ℂ) ^ (-(3 : ℂ) / 4) * ((s₀ ^ 2 : ℂ) / bT κ s₀ t) ^ ((3 : ℂ) / 2) *
    Complex.exp (-((‖x‖ ^ 2 : ℝ) : ℂ) / (2 * bT κ s₀ t))
/-- The plateau preparations of AA-2-8, through their intensity profile p(|x|) = |ψ₀(x)|². -/
structure Plateau (r₀ R₁ R₂ : ℝ) (p : ℝ → ℝ) : Prop where
  hr₀ : 0 < r₀
  h12 : 0 < R₁ ∧ R₁ < R₂
  hp : ContDiff ℝ 1 p
  hin : ∀ ρ ≤ R₁, p ρ = r₀
  hout : ∀ ρ ≥ R₂, p ρ = 0
  hshell : ∀ ρ ∈ Ioo R₁ R₂, deriv p ρ ≠ 0 ∧ 0 < p ρ
  hn : ∫ x : E3, p ‖x‖ = 1

/-! ## Helpers (mathematics, not claims) -/

theorem finrank_E3 : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin

theorem nS_pos (s : ℝ) (hs : 0 < s) (x : E3) : 0 < nS s x := by
  unfold nS; positivity

/-- ∫_{ℝ³} e^{−b|x|²} = (π/b)^{3/2} (mathlib's Gaussian integral at dimension 3). -/
theorem gauss3 (b : ℝ) (hb : 0 < b) : ∫ x : E3, Real.exp (-b * ‖x‖ ^ 2) = (π / b) ^ ((3 : ℝ) / 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_E3]; norm_num

/-! ## Class A -/

/-- AA-2-2 (AA L53), class A: one spreading trajectory visits every width s ≥ s₀ (the explicit
inverse t = s₀√(s² − s₀²)/κ), so a W with W(s(t)) = W(s₀) along every trajectory (P-L1-VOL) is
constant on (0, ∞). -/
theorem AA_2_2 (κ : ℝ) (hκ : 0 < κ) (W : ℝ → ℝ) (hW : ∀ s₀ > 0, ∀ t ≥ 0, W (sAt κ s₀ t) = W s₀) :
    ∀ s₁ > 0, ∀ s₂ > 0, W s₁ = W s₂ := by
  have key : ∀ a > 0, ∀ b, a ≤ b → W b = W a := by
    intro a ha b hab
    have ht : 0 ≤ a * Real.sqrt (b ^ 2 - a ^ 2) / κ := by positivity
    have h := hW a ha _ ht
    have hb2 : 0 ≤ b ^ 2 - a ^ 2 := by nlinarith
    have hs : sAt κ a (a * Real.sqrt (b ^ 2 - a ^ 2) / κ) = b := by
      unfold sAt
      rw [div_pow, mul_pow, Real.sq_sqrt hb2]
      have : a ^ 2 + κ ^ 2 * (a ^ 2 * (b ^ 2 - a ^ 2) / κ ^ 2) / a ^ 2 = b ^ 2 := by
        field_simp; ring
      rw [this, Real.sqrt_sq (by linarith)]
    rw [hs] at h; exact h
  intro s₁ h₁ s₂ h₂
  rcases le_total s₁ s₂ with h | h
  · exact (key s₁ h₁ s₂ h).symm
  · exact key s₂ h₂ s₁ h

/-- AA-2-10 (AA L85–87), class A: the final step. From V[ψ₀] = V (conservation, P-L1-VOL) and
Eq. (E7) with |B| > 0, G(r₀) = Vr₀. Its premise V[ψ(t)] = V needs AA-2-9 (C-ML, E-51): here
V[ψ₀] = V enters as the hypothesis `hcons`, so the claim is certified conditional on it (C.5). -/
theorem AA_2_10 (V Vψ Bvol Gr₀ r₀ : ℝ) (hB : 0 < Bvol) (hcons : Vψ = V)
    (hE7 : Vψ = V + Bvol * (Gr₀ - V * r₀)) : Gr₀ = V * r₀ := by
  have h : Bvol * (Gr₀ - V * r₀) = 0 := by linarith
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · linarith

/-- AA-2-12 (AA L95–97), class A, on the domain q > 0 (E-25, `hq`): under isotropic stretching
(P-AA-ISO) det(λ²I₃) = λ⁶, √det = λ³, λ³ = q ⟺ λ = q^{1/3}, and then γ_ij = q^{2/3}δ_ij. -/
theorem AA_2_12 (lam q : ℝ) (hl : 0 < lam) (hq : 0 < q) :
    Matrix.det (lam ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = lam ^ 6 ∧ Real.sqrt (lam ^ 6) = lam ^ 3 ∧
      (lam ^ 3 = q ↔ lam = q ^ ((1 : ℝ) / 3)) ∧
      (lam = q ^ ((1 : ℝ) / 3) → lam ^ 2 = q ^ ((2 : ℝ) / 3)) := by
  have h13 : (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin]; ring
  · rw [show lam ^ 6 = (lam ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  · constructor
    · rintro rfl
      rw [h13, Real.pow_rpow_inv_natCast hl.le (by norm_num)]
    · rintro rfl
      rw [h13, Real.rpow_inv_natCast_pow hq.le (by norm_num)]
  · rintro rfl
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    norm_num

/-- AA-4-1 (AA L131–133), class A: n_{s₂}((s₂/s₁)x) = (s₁/s₂)³ n_{s₁}(x). -/
theorem AA_4_1 (s₁ s₂ : ℝ) (h₁ : 0 < s₁) (h₂ : 0 < s₂) (x : E3) :
    nS s₂ ((s₂ / s₁) • x) = (s₁ / s₂) ^ 3 * nS s₁ x := by
  unfold nS
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h₂ h₁)]
  have he : -((s₂ / s₁) * ‖x‖) ^ 2 / s₂ ^ 2 = -‖x‖ ^ 2 / s₁ ^ 2 := by
    field_simp
  rw [he]
  have hπ : 0 < π ^ ((3 : ℝ) / 2) := by positivity
  field_simp

/-! ## Class B -/

/-- AA-1-4 (i) (AA L37), class B: on a bounded domain Ω of finite volume, F(A) = b + cA² gives
∫_Ω(b + c|ψ|²) = b|Ω| + c whenever ∫_Ω|ψ|² = 1 (P-L1-PROB). -/
theorem AA_1_4_i (Ω : Set E3) (hΩ : MeasurableSet Ω) (hfin : volume Ω < ⊤) (b c : ℝ) (ψ : E3 → ℂ)
    (hψ : IntegrableOn (fun x => Complex.normSq (ψ x)) Ω) (hn : ∫ x in Ω, Complex.normSq (ψ x) = 1) :
    ∫ x in Ω, (b + c * Complex.normSq (ψ x)) = b * (volume Ω).toReal + c := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hfin.ne
  rw [integral_add (integrable_const b) (hψ.const_mul c), setIntegral_const, integral_const_mul, hn]
  simp [Measure.real, mul_comm]

/-- AA-1-4 (ii) (AA L37), class B: on ℝ³, if F(0) > 0 then V[ψ] = ∞ for every compactly supported
ψ ("finiteness of total volume forces the vacuum condition F(0) = 0"). -/
theorem AA_1_4_ii (F : ℝ → ℝ) (hF : Measurable F) (hF0 : ∀ A, 0 ≤ F A) (h0 : 0 < F 0) (ψ : E3 → ℂ)
    (hψ : HasCompactSupport ψ) : ∫⁻ x, ENNReal.ofReal (F ‖ψ x‖) = ⊤ := by
  set K := tsupport ψ
  have hK : IsCompact K := hψ
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hvolK : volume K < ⊤ := hK.measure_lt_top
  have hcompl : volume Kᶜ = ⊤ := by
    rw [measure_compl hKm hvolK.ne]
    simp [ENNReal.top_sub hvolK.ne]
  have hle : ∫⁻ x in Kᶜ, ENNReal.ofReal (F 0) ≤ ∫⁻ x, ENNReal.ofReal (F ‖ψ x‖) := by
    calc ∫⁻ x in Kᶜ, ENNReal.ofReal (F 0) = ∫⁻ x in Kᶜ, ENNReal.ofReal (F ‖ψ x‖) := by
          refine setLIntegral_congr_fun hKm.compl (fun x hx => ?_)
          rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      _ ≤ ∫⁻ x, ENNReal.ofReal (F ‖ψ x‖) := setLIntegral_le_lintegral _ _
  rw [setLIntegral_const, hcompl, ENNReal.mul_top (ENNReal.ofReal_pos.mpr h0).ne'] at hle
  exact top_le_iff.mp hle

/-- AA-2-11 (AA L91–93), class B: with uniform physical-volume sampling P(B) = Vol_γ(B)/V
(P-AA-SAMPLE) and q = V|ψ|², P(B) = ∫_B|ψ|² (Eq. E10): the Born rule, DERIVED on AA's premises.
Conditional on AA-2-10 for q = V|ψ|² (which is how q enters here). -/
theorem AA_2_11 (V : ℝ) (hV : 0 < V) (ψ : E3 → ℂ) (B : Set E3) :
    (∫ x in B, V * Complex.normSq (ψ x)) / V = ∫ x in B, Complex.normSq (ψ x) := by
  rw [integral_const_mul]; field_simp

/-- AA-3-2 (i) (AA L107), class B: the non-local functional q = V|ψ|⁴/∫|ψ|⁴ conserves the total
volume, ∫q = V. -/
theorem AA_3_2_i (V : ℝ) (ψ : E3 → ℂ) (h4 : Integrable (fun x => Complex.normSq (ψ x) ^ 2))
    (hpos : 0 < ∫ x, Complex.normSq (ψ x) ^ 2) :
    ∫ x, V * Complex.normSq (ψ x) ^ 2 / ∫ y, Complex.normSq (ψ y) ^ 2 = V := by
  rw [integral_div, integral_const_mul]; field_simp

/-- AA-3-7 (AA L127), class B (route 3, P-AA-TRANS): if G(r) − rG'(r) = 0 for every r > 0 (every
peak value is reachable), then G = cr on (0, ∞). -/
theorem AA_3_7 (G : ℝ → ℝ) (hG : ∀ r > 0, DifferentiableAt ℝ G r)
    (h : ∀ r > 0, G r - r * deriv G r = 0) : ∃ c, ∀ r > 0, G r = c * r := by
  refine ⟨G 1, fun r hr => ?_⟩
  have hQd : ∀ s > 0, HasDerivAt (fun s => G s / s) ((deriv G s * s - G s * 1) / s ^ 2) s :=
    fun s hs => (hG s hs).hasDerivAt.div (hasDerivAt_id' s) hs.ne'
  have hconst := IsOpen.is_const_of_deriv_eq_zero (f := fun s => G s / s) isOpen_Ioi
    (convex_Ioi 0).isPreconnected (fun s hs => (hQd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      simp only [Pi.zero_apply]
      rw [(hQd s hs).deriv]
      have := h s hs
      rw [show deriv G s * s - G s * 1 = -(G s - s * deriv G s) by ring, this]
      simp)
    (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (one_pos : (0 : ℝ) < 1))
  have hc : G r / r = G 1 / 1 := hconst
  rw [div_one] at hc
  field_simp at hc
  linarith

/-- AA-4-2 (AA L135–137), class B: Eq. (E17) under P-AA-ISO: for measurable B₁ and
B₂ = (s₂/s₁)B₁, ∫_{B₂}Vn_{s₂} = ∫_{B₁}Vn_{s₁}, without integration to spatial infinity. -/
theorem AA_4_2 (V s₁ s₂ : ℝ) (h₁ : 0 < s₁) (h₂ : 0 < s₂) (B₁ : Set E3) (hB : MeasurableSet B₁) :
    ∫ x in (s₂ / s₁) • B₁, V * nS s₂ x = ∫ x in B₁, V * nS s₁ x := by
  have hR : 0 < s₂ / s₁ := div_pos h₂ h₁
  have h := Measure.setIntegral_comp_smul_of_pos (μ := volume) (fun x => V * nS s₂ x) B₁ hR
  rw [finrank_E3, smul_eq_mul] at h
  beta_reduce at h
  have hL : ∫ x in B₁, V * nS s₂ ((s₂ / s₁) • x) = (s₁ / s₂) ^ 3 * ∫ x in B₁, V * nS s₁ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [AA_4_1 s₁ s₂ h₁ h₂ y]; ring
  rw [hL] at h
  have hR3 : (s₂ / s₁) ^ 3 ≠ 0 := by positivity
  have : ∫ x in (s₂ / s₁) • B₁, V * nS s₂ x =
      (s₂ / s₁) ^ 3 * ((s₁ / s₂) ^ 3 * ∫ x in B₁, V * nS s₁ x) := by
    rw [h]; field_simp
  rw [this]; field_simp

/-- AA-4-3 (AA L139), class B: a time-dependent scaling q = V(t)n keeps the outcome fractions
P(B₂, t₂) = P(B₁, t₁) and moves the proper-volume ratio to V(t₂)/V(t₁). -/
theorem AA_4_3 (V₁ V₂ s₁ s₂ : ℝ) (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (h₁ : 0 < s₁) (h₂ : 0 < s₂)
    (B₁ : Set E3) (hB : MeasurableSet B₁) (hpos : 0 < ∫ x in B₁, nS s₁ x) :
    (∫ x in (s₂ / s₁) • B₁, V₂ * nS s₂ x) / (∫ x in B₁, V₁ * nS s₁ x) = V₂ / V₁ ∧
      (∫ x in (s₂ / s₁) • B₁, V₂ * nS s₂ x) / V₂ = (∫ x in B₁, V₁ * nS s₁ x) / V₁ := by
  have h := AA_4_2 V₂ s₁ s₂ h₁ h₂ B₁ hB
  rw [h, integral_const_mul, integral_const_mul]
  constructor <;> field_simp

/-- AA-2-3 (AA L57), class B: for a monomial F(A) = kA^α (α > 0), i.e. G(r) = kr^{α/2},
∫k n_s^{α/2} d³x = C·s^{3−3α/2} with C > 0, and constancy along the spreading (every width
s ≥ s₀) holds exactly when α = 2. -/
theorem AA_2_3 (k α : ℝ) (hk : 0 < k) (hα : 0 < α) :
    ∃ C > 0, (∀ s > 0, ∫ x, k * nS s x ^ (α / 2) = C * s ^ (3 - 3 * α / 2)) ∧
      ∀ s₀ > 0, ((∀ s ≥ s₀, ∫ x, k * nS s x ^ (α / 2) = ∫ x, k * nS s₀ x ^ (α / 2)) ↔ α = 2) := by
  set C := k * (π ^ ((3 : ℝ) / 2)) ^ (-(α / 2)) * (2 * π / α) ^ ((3 : ℝ) / 2) with hC
  have hCpos : 0 < C := by positivity
  have hint : ∀ s > 0, ∫ x, k * nS s x ^ (α / 2) = C * s ^ (3 - 3 * α / 2) := by
    intro s hs
    have hpt : ∀ x : E3, k * nS s x ^ (α / 2) =
        k * (π ^ ((3 : ℝ) / 2) * s ^ 3)⁻¹ ^ (α / 2) * Real.exp (-(α / (2 * s ^ 2)) * ‖x‖ ^ 2) := by
      intro x
      unfold nS
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
        show -‖x‖ ^ 2 / s ^ 2 * (α / 2) = -(α / (2 * s ^ 2)) * ‖x‖ ^ 2 by ring]
      ring
    simp only [hpt]
    rw [integral_const_mul, gauss3 _ (by positivity)]
    rw [Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) (by positivity)]
    rw [show π / (α / (2 * s ^ 2)) = (2 * π / α) * s ^ 2 by field_simp]
    rw [Real.mul_rpow (by positivity) (by positivity)]
    have e1 : (s ^ 3) ^ (α / 2) = s ^ (3 * α / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num; ring_nf
    have e2 : (s ^ 2) ^ ((3 : ℝ) / 2) = s ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
    rw [e1, e2, hC, Real.rpow_neg (by positivity)]
    rw [show (3 : ℝ) - 3 * α / 2 = 3 + -(3 * α / 2) by ring, Real.rpow_add hs, Real.rpow_neg hs.le]
    have : 0 < s ^ (3 * α / 2) := by positivity
    have : 0 < (π ^ ((3 : ℝ) / 2)) ^ (α / 2) := by positivity
    field_simp
  refine ⟨C, hCpos, hint, fun s₀ hs₀ => ?_⟩
  constructor
  · intro hconst
    have h2 := hconst (2 * s₀) (by linarith)
    rw [hint _ (by linarith), hint _ hs₀, Real.mul_rpow (by norm_num) hs₀.le] at h2
    have hs0e : 0 < s₀ ^ (3 - 3 * α / 2) := by positivity
    have h22 : (2 : ℝ) ^ (3 - 3 * α / 2) = 1 := by
      have : C * s₀ ^ (3 - 3 * α / 2) * ((2 : ℝ) ^ (3 - 3 * α / 2) - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (by positivity)
      · linarith
    have hlog := congrArg Real.log h22
    rw [Real.log_rpow (by norm_num), Real.log_one] at hlog
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rcases mul_eq_zero.mp hlog with h | h
    · linarith
    · linarith
  · rintro rfl s hs
    rw [hint s (by linarith), hint s₀ hs₀]
    norm_num

end GUT.BornExponent

#print axioms GUT.BornExponent.finrank_E3
#print axioms GUT.BornExponent.nS_pos
#print axioms GUT.BornExponent.gauss3
#print axioms GUT.BornExponent.AA_2_2
#print axioms GUT.BornExponent.AA_2_10
#print axioms GUT.BornExponent.AA_2_12
#print axioms GUT.BornExponent.AA_4_1
#print axioms GUT.BornExponent.AA_1_4_i
#print axioms GUT.BornExponent.AA_1_4_ii
#print axioms GUT.BornExponent.AA_2_11
#print axioms GUT.BornExponent.AA_3_2_i
#print axioms GUT.BornExponent.AA_3_7
#print axioms GUT.BornExponent.AA_4_2
#print axioms GUT.BornExponent.AA_4_3
#print axioms GUT.BornExponent.AA_2_3
