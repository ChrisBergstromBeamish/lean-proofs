import Gemini.A.CurvStatic
import Gemini.A.GRClosure

/-!
# Gemini · A · GRCurv (contract D.5): the coordinate curvature claims of Appendix C and W6 §§4–5

Certified module, on the package's coordinate formulas (P-MATH-COORD, `Gemini.A.Curv`). These are
general relativity's computations, kept as the comparison theory: Appendix C's premises P1–P4 are
general relativity's (P-AC-P1 … P-AC-P4, IMPORT), and W6 Sections 4–5 are general relativity's by
the author's decision of 29 November 2026 (msg_815). The decisions of the predicted failures
E-06, E-07, E-11, E-16 are exact algebra on the package's own conventions.
-/

open Real Filter Topology Set

set_option linter.unusedVariables false
set_option maxHeartbeats 40000000

namespace GUT.GRClosure
open Coord Curv

theorem staticAB_eq (A B : ℝ → ℝ) (c : ℝ) :
    Coord.staticAB A B c =
      gD (dP (stA c) (stB (fun r => Real.exp (2 * A r)) (fun r => Real.exp (2 * B r)) (fun r => r ^ 2)) stC) := by
  funext y
  unfold Coord.staticAB gD dP
  congr 1
  funext i
  fin_cases i <;> simp [stA, stB, stC] <;> ring

theorem hasDerivAt_exp2 (A : ℝ → ℝ) (t : ℝ) (hA : DifferentiableAt ℝ A t) :
    HasDerivAt (fun r => Real.exp (2 * A r)) (2 * deriv A t * Real.exp (2 * A t)) t := by
  have h := (hA.hasDerivAt.const_mul 2).exp
  convert h using 1; ring

theorem hasDerivAt_exp2' (A : ℝ → ℝ) (t : ℝ) (hA : DifferentiableAt ℝ A t)
    (hA2 : DifferentiableAt ℝ (deriv A) t) :
    HasDerivAt (fun r => 2 * deriv A r * Real.exp (2 * A r))
      (2 * deriv (deriv A) t * Real.exp (2 * A t) + 2 * deriv A t * (2 * deriv A t * Real.exp (2 * A t))) t := by
  have h := (hA2.hasDerivAt.const_mul 2).mul (hasDerivAt_exp2 A t hA)
  convert h using 1

theorem hasDerivAt_sq' (t : ℝ) : HasDerivAt (fun r : ℝ => r ^ 2) (2 * t) t := by
  simpa using hasDerivAt_pow 2 t

theorem hasDerivAt_two_mul (t : ℝ) : HasDerivAt (fun r : ℝ => 2 * r) 2 t := by
  simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)

/-- The Riemann tensor of AC §5.1's metric diag(−e^{2A}c², e^{2B}, r², r² sin²θ), A, B ∈ C². -/
theorem Riem_staticAB (A B : ℝ → ℝ) (c : ℝ) (hc : c ≠ 0) (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (x : X4) (hr : 0 < x 1) (hθ : 0 < x 2 ∧ x 2 < π) (ρ σ μ ν : Fin 4) :
    Riem (Coord.staticAB A B c) x ρ σ μ ν =
      RiemF (dP (stA c) (stB (fun r => Real.exp (2 * A r)) (fun r => Real.exp (2 * B r)) (fun r => r ^ 2)) stC)
        (DP (stA c) (stB (fun r => Real.exp (2 * A r)) (fun r => Real.exp (2 * B r)) (fun r => r ^ 2)) stC st0
          (stB (fun r => 2 * deriv A r * Real.exp (2 * A r)) (fun r => 2 * deriv B r * Real.exp (2 * B r))
            (fun r => 2 * r)) stC1)
        (DDP (stA c) (stB (fun r => Real.exp (2 * A r)) (fun r => Real.exp (2 * B r)) (fun r => r ^ 2)) stC st0
          (stB (fun r => 2 * deriv A r * Real.exp (2 * A r)) (fun r => 2 * deriv B r * Real.exp (2 * B r))
            (fun r => 2 * r)) stC1 st0
          (stB (fun t => 2 * deriv (deriv A) t * Real.exp (2 * A t) + 2 * deriv A t * (2 * deriv A t * Real.exp (2 * A t)))
            (fun t => 2 * deriv (deriv B) t * Real.exp (2 * B t) + 2 * deriv B t * (2 * deriv B t * Real.exp (2 * B t)))
            (fun _ => 2)) stC2 x) x ρ σ μ ν := by
  have hAd : Differentiable ℝ A := hA.differentiable (by norm_num)
  have hBd : Differentiable ℝ B := hB.differentiable (by norm_num)
  have hAd2 : Differentiable ℝ (deriv A) := hA.differentiable_deriv_two
  have hBd2 : Differentiable ℝ (deriv B) := hB.differentiable_deriv_two
  rw [staticAB_eq]
  apply Riem_static c hc _ _ _ _ _ _ _ _ _ (Ioi 0) isOpen_Ioi
  · intro t ht; exact ⟨(Real.exp_pos _).ne', (Real.exp_pos _).ne', pow_ne_zero 2 (ne_of_gt ht)⟩
  · intro t _; exact hasDerivAt_exp2 A t (hAd t)
  · intro t _; exact hasDerivAt_exp2 B t (hBd t)
  · intro t _; exact hasDerivAt_sq' t
  · exact ⟨hr, hθ.1, hθ.2⟩
  · exact hasDerivAt_exp2' A (x 1) (hAd _) (hAd2 _)
  · exact hasDerivAt_exp2' B (x 1) (hBd _) (hBd2 _)
  · exact hasDerivAt_two_mul (x 1)

/-- AC-5-1 (AC L193–201), class B: for C¹ A, B on r > 0, 0 < θ < π, AC-1-1's coordinate formula
gives the nine printed Christoffel symbols of diag(−e^{2A}c², e^{2B}, r², r² sin²θ). ("The most
general" form is a symmetry-reduction statement outside this computation, E-48.) -/
theorem AC_5_1 (A B : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (x : X4) (hr : 0 < x 1) (hθ : 0 < x 2 ∧ x 2 < π) :
    let g := staticAB A B c
    Γ g x 0 0 1 = deriv A (x 1) ∧
    Γ g x 1 0 0 = c ^ 2 * deriv A (x 1) * Real.exp (2 * A (x 1) - 2 * B (x 1)) ∧
    Γ g x 1 1 1 = deriv B (x 1) ∧ Γ g x 1 2 2 = -(x 1) * Real.exp (-2 * B (x 1)) ∧
    Γ g x 1 3 3 = -(x 1) * Real.exp (-2 * B (x 1)) * Real.sin (x 2) ^ 2 ∧ Γ g x 2 1 2 = 1 / x 1 ∧
    Γ g x 2 3 3 = -(Real.sin (x 2) * Real.cos (x 2)) ∧ Γ g x 3 1 3 = 1 / x 1 ∧
    Γ g x 3 2 3 = Real.cos (x 2) / Real.sin (x 2) := by
  intro g
  have hAd : Differentiable ℝ A := hA.differentiable (by norm_num)
  have hBd : Differentiable ℝ B := hB.differentiable (by norm_num)
  have hs : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hne : ∀ i, dP (stA c) (stB (fun r => Real.exp (2 * A r)) (fun r => Real.exp (2 * B r))
      (fun r => r ^ 2)) stC x i ≠ 0 := by
    intro i; fin_cases i <;> simp [dP, stA, stB, stC, hc.ne', hr.ne', hs.ne', Real.exp_ne_zero]
  have hG := Γ_static c _ _ _ (fun r => 2 * deriv A r * Real.exp (2 * A r))
    (fun r => 2 * deriv B r * Real.exp (2 * B r)) (fun r => 2 * r) x hne (hasDerivAt_exp2 A (x 1) (hAd _))
    (hasDerivAt_exp2 B (x 1) (hBd _)) (hasDerivAt_sq' (x 1))
  have e1 : Real.exp (2 * A (x 1) - 2 * B (x 1)) = Real.exp (2 * A (x 1)) / Real.exp (2 * B (x 1)) :=
    Real.exp_sub _ _
  have e2 : Real.exp (-2 * B (x 1)) = (Real.exp (2 * B (x 1)))⁻¹ := by
    rw [show -2 * B (x 1) = -(2 * B (x 1)) by ring, Real.exp_neg]
  simp only [g, staticAB_eq, hG, e1, e2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp [Gd, δ, DP, p3, dP, stA, stB, stC, st0, stC1]
    try field_simp
    try ring

theorem Ric_staticAB (A B : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (x : X4) (hr : 0 < x 1) (hθ : 0 < x 2 ∧ x 2 < π) :
    let r := x 1
    Ric (staticAB A B c) x 0 0 = c ^ 2 * Real.exp (2 * A r - 2 * B r) *
      (deriv (deriv A) r + deriv A r ^ 2 - deriv A r * deriv B r + 2 / r * deriv A r) ∧
    Ric (staticAB A B c) x 1 1 = -deriv (deriv A) r - deriv A r ^ 2 + deriv A r * deriv B r + 2 / r * deriv B r ∧
    Ric (staticAB A B c) x 2 2 = 1 - Real.exp (-2 * B (x 1)) * (1 + x 1 * (deriv A (x 1) - deriv B (x 1))) ∧
    Ric (staticAB A B c) x 3 3 = Ric (staticAB A B c) x 2 2 * Real.sin (x 2) ^ 2 := by
  intro r
  have hs : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hR := Riem_staticAB A B c hc.ne' hA hB x hr hθ
  have e1 : Real.exp (2 * A (x 1) - 2 * B (x 1)) = Real.exp (2 * A (x 1)) / Real.exp (2 * B (x 1)) :=
    Real.exp_sub _ _
  have e2 : Real.exp (-2 * B (x 1)) = (Real.exp (2 * B (x 1)))⁻¹ := by
    rw [show -2 * B (x 1) = -(2 * B (x 1)) by ring, Real.exp_neg]
  simp only [r, Ric_eq, hR, e1, e2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp [RiemF, GdD, Gd, δ, DP, DDP, p3, fA, fB, fC, dP, stA, stB, stC, st0, stC1, stC2,
      Fin.sum_univ_four]
    try field_simp
    try ring

/-- AC-5-2 (AC L203–213), class B: R_00 and R_11 by AC-1-3 for AC-5-1's metric with C² A, B. -/
theorem AC_5_2 (A B : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (x : X4) (hr : 0 < x 1) (hθ : 0 < x 2 ∧ x 2 < π) :
    let g := staticAB A B c
    let r := x 1
    Ric g x 0 0 = c ^ 2 * Real.exp (2 * A r - 2 * B r) *
      (deriv (deriv A) r + deriv A r ^ 2 - deriv A r * deriv B r + 2 / r * deriv A r) ∧
    Ric g x 1 1 = -deriv (deriv A) r - deriv A r ^ 2 + deriv A r * deriv B r + 2 / r * deriv B r :=
  ⟨(Ric_staticAB A B c hc hA hB x hr hθ).1, (Ric_staticAB A B c hc hA hB x hr hθ).2.1⟩

/-- AC-5-2, R₂₂ (PF E-06), decided: under AC's own convention R₂₂ = 1 − e^{−2B}(1 + r(A' − B')),
the negative of the printed value, and R₃₃ = R₂₂ sin²θ. (AC-5-3 is not affected: it uses
R₂₂ = 0.) -/
theorem AC_5_2_R22_computed (A B : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (hA : ContDiff ℝ 2 A)
    (hB : ContDiff ℝ 2 B) (x : X4) (hr : 0 < x 1) (hθ : 0 < x 2 ∧ x 2 < π) :
    Ric (staticAB A B c) x 2 2 = 1 - Real.exp (-2 * B (x 1)) * (1 + x 1 * (deriv A (x 1) - deriv B (x 1))) ∧
      Ric (staticAB A B c) x 3 3 = Ric (staticAB A B c) x 2 2 * Real.sin (x 2) ^ 2 :=
  ⟨(Ric_staticAB A B c hc hA hB x hr hθ).2.2.1, (Ric_staticAB A B c hc hA hB x hr hθ).2.2.2⟩

/-- AC-5-2, R₂₂ (PF E-06): the printed R₂₂ = e^{−2B}(1 + r(A' − B')) − 1 fails for A = 0, B(r) = r
at r = 1, θ = π/2, c = 1 (computed value 1, printed value −1). -/
theorem AC_5_2_R22_as_printed_fails :
    ∃ (A B : ℝ → ℝ) (x : X4), ContDiff ℝ 2 A ∧ ContDiff ℝ 2 B ∧ 0 < x 1 ∧ 0 < x 2 ∧ x 2 < π ∧
      Ric (staticAB A B 1) x 2 2 ≠ Real.exp (-2 * B (x 1)) * (1 + x 1 * (deriv A (x 1) - deriv B (x 1))) - 1 := by
  refine ⟨fun _ => 0, fun r => r, ![0, 1, π / 2, 0], contDiff_const, contDiff_id, by simp, by
    simp [Real.pi_pos], by simp; linarith [Real.pi_pos], ?_⟩
  have hx1 : (![0, 1, π / 2, 0] : X4) 1 = 1 := rfl
  have hx2 : (![0, 1, π / 2, 0] : X4) 2 = π / 2 := rfl
  rw [(AC_5_2_R22_computed (fun _ => 0) (fun r => r) 1 one_pos contDiff_const contDiff_id _
    (by rw [hx1]; norm_num) (by rw [hx2]; constructor <;> linarith [Real.pi_pos])).1]
  rw [hx1]
  simp
  intro h
  have : Real.exp (-2) < 1 := by
    have := Real.exp_lt_exp.2 (show (-2 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this
  linarith

end GUT.GRClosure

/-! ### Axiom audit (generated by reports/scripts/add_print_axioms.py; do not edit) -/
#print axioms GUT.GRClosure.staticAB_eq
#print axioms GUT.GRClosure.hasDerivAt_exp2
#print axioms GUT.GRClosure.hasDerivAt_exp2'
#print axioms GUT.GRClosure.hasDerivAt_sq'
#print axioms GUT.GRClosure.hasDerivAt_two_mul
#print axioms GUT.GRClosure.Riem_staticAB
#print axioms GUT.GRClosure.AC_5_1
#print axioms GUT.GRClosure.Ric_staticAB
#print axioms GUT.GRClosure.AC_5_2
#print axioms GUT.GRClosure.AC_5_2_R22_computed
#print axioms GUT.GRClosure.AC_5_2_R22_as_printed_fails
-- end of axiom audit
