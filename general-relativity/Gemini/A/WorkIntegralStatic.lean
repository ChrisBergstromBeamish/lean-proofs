import Gemini.A.CurvStatic

/-!
# Gemini · A · WorkIntegralStatic: CS-9.2-1, CS-9.1-5 (slice), W6-9-3 (contract D.2, D.3)

Certified module, on the package's coordinate formulas (P-MATH-COORD) for the static family of
`Gemini.A.CurvStatic`. CS-9.2-1 holds "independent of whether it obeys a particular field
equation" (CS L401–416): no field equation is a premise here.
-/

open Real Filter Topology Set

set_option linter.unusedVariables false
set_option maxHeartbeats 40000000

namespace GUT.WorkIntegral
open Coord Curv

theorem staticNl_eq (N r : ℝ → ℝ) (c : ℝ) :
    Coord.staticNl N r c = gD (dP (stA c) (stB (fun l => N l ^ 2) (fun _ => 1) (fun l => r l ^ 2)) stC) := by
  funext y
  unfold Coord.staticNl gD dP
  congr 1
  funext i
  fin_cases i <;> simp [stA, stB, stC] <;> ring

/-- The static family's data for diag(−N²c², 1, r², r² sin²θ) with N, r ∈ C². -/
theorem Riem_staticNl (N r : ℝ → ℝ) (c : ℝ) (hc : c ≠ 0) (hN : ContDiff ℝ 2 N) (hr : ContDiff ℝ 2 r)
    (x : X4) (hNx : N (x 1) ≠ 0) (hrx : r (x 1) ≠ 0) (hθ : 0 < x 2 ∧ x 2 < π) (ρ σ μ ν : Fin 4) :
    Riem (Coord.staticNl N r c) x ρ σ μ ν =
      RiemF (dP (stA c) (stB (fun l => N l ^ 2) (fun _ => 1) (fun l => r l ^ 2)) stC)
        (DP (stA c) (stB (fun l => N l ^ 2) (fun _ => 1) (fun l => r l ^ 2)) stC st0
          (stB (fun l => 2 * N l * deriv N l) (fun _ => 0) (fun l => 2 * r l * deriv r l)) stC1)
        (DDP (stA c) (stB (fun l => N l ^ 2) (fun _ => 1) (fun l => r l ^ 2)) stC st0
          (stB (fun l => 2 * N l * deriv N l) (fun _ => 0) (fun l => 2 * r l * deriv r l)) stC1 st0
          (stB (fun l => 2 * (deriv N l ^ 2 + N l * deriv (deriv N) l)) (fun _ => 0)
            (fun l => 2 * (deriv r l ^ 2 + r l * deriv (deriv r) l))) stC2 x) x ρ σ μ ν := by
  have hNd : Differentiable ℝ N := hN.differentiable (by norm_num)
  have hrd : Differentiable ℝ r := hr.differentiable (by norm_num)
  have hNd2 : Differentiable ℝ (deriv N) := hN.differentiable_deriv_two
  have hrd2 : Differentiable ℝ (deriv r) := hr.differentiable_deriv_two
  set V : Set ℝ := {t | N t ≠ 0 ∧ r t ≠ 0} with hV
  have hVo : IsOpen V := by
    have e : V = N ⁻¹' {0}ᶜ ∩ r ⁻¹' {0}ᶜ := by ext t; simp [hV]
    rw [e]
    exact (isOpen_compl_singleton.preimage hN.continuous).inter (isOpen_compl_singleton.preimage hr.continuous)
  have hsq : ∀ (f : ℝ → ℝ) (t : ℝ), DifferentiableAt ℝ f t →
      HasDerivAt (fun l => f l ^ 2) (2 * f t * deriv f t) t := by
    intro f t hf
    have h : HasDerivAt (fun l => f l * f l) (deriv f t * f t + f t * deriv f t) t :=
      hf.hasDerivAt.mul hf.hasDerivAt
    have e : (fun l => f l ^ 2) = fun l => f l * f l := by funext l; ring
    rw [e]; convert h using 1; ring
  have hsq1 : ∀ (f : ℝ → ℝ) (t : ℝ), DifferentiableAt ℝ f t → DifferentiableAt ℝ (deriv f) t →
      HasDerivAt (fun l => 2 * f l * deriv f l) (2 * (deriv f t ^ 2 + f t * deriv (deriv f) t)) t := by
    intro f t hf hf2
    have h : HasDerivAt (fun l => 2 * (f l * deriv f l)) (2 * (deriv f t * deriv f t + f t * deriv (deriv f) t)) t :=
      (hf.hasDerivAt.mul hf2.hasDerivAt).const_mul 2
    have e : (fun l => 2 * f l * deriv f l) = fun l => 2 * (f l * deriv f l) := by funext l; ring
    rw [e]; convert h using 1; ring
  rw [staticNl_eq]
  apply Riem_static c hc _ _ _ _ _ _ _ _ _ V hVo
  · intro t ht; exact ⟨pow_ne_zero 2 ht.1, one_ne_zero, pow_ne_zero 2 ht.2⟩
  · intro t _; exact hsq N t (hNd t)
  · intro t _; exact hasDerivAt_const _ _
  · intro t _; exact hsq r t (hrd t)
  · exact ⟨⟨hNx, hrx⟩, hθ.1, hθ.2⟩
  · exact hsq1 N (x 1) (hNd _) (hNd2 _)
  · exact hasDerivAt_const _ _
  · exact hsq1 r (x 1) (hrd _) (hrd2 _)

/-- The orthonormal component for a diagonal metric at a, b. -/
theorem onb_static (c : ℝ) (p q s : ℝ → ℝ) (x : X4) (a b : Fin 4) :
    onb (gD (dP (stA c) (stB p q s) stC)) x a b a b =
      dP (stA c) (stB p q s) stC x a * Riem (gD (dP (stA c) (stB p q s) stC)) x a b a b /
        |dP (stA c) (stB p q s) stC x a * dP (stA c) (stB p q s) stC x b| := by
  unfold onb
  rw [RiemLow_gD]
  have e : |gD (dP (stA c) (stB p q s) stC) x a a * gD (dP (stA c) (stB p q s) stC) x b b *
      gD (dP (stA c) (stB p q s) stC) x a a * gD (dP (stA c) (stB p q s) stC) x b b| =
      (dP (stA c) (stB p q s) stC x a * dP (stA c) (stB p q s) stC x b) ^ 2 := by
    have : gD (dP (stA c) (stB p q s) stC) x a a * gD (dP (stA c) (stB p q s) stC) x b b *
        gD (dP (stA c) (stB p q s) stC) x a a * gD (dP (stA c) (stB p q s) stC) x b b =
        (dP (stA c) (stB p q s) stC x a * dP (stA c) (stB p q s) stC x b) ^ 2 := by
      simp [gD]; ring
    rw [this, abs_of_nonneg (sq_nonneg _)]
  rw [e, Real.sqrt_sq_eq_abs]

/-- CS-9.2-1 (CS L401–416; C2 L88–90, L251–265), class B: for ds² = −N(ℓ)²c²dt² + dℓ² +
r(ℓ)²dΩ² with C² functions N > 0, r > 0, the coordinate Riemann tensor of C2 L165 (= AC L67) in
the static orthonormal frame has R_0̂r̂0̂r̂ = N''/N, R_0̂θ̂0̂θ̂ = R_0̂φ̂0̂φ̂ = N'r'/(Nr),
R_r̂θ̂r̂θ̂ = R_r̂φ̂r̂φ̂ = −r''/r, R_θ̂φ̂θ̂φ̂ = (1 − r'²)/r², and R_abcdR^abcd = 4(a₁² + 2a₂² + 2a₃² + a₄²). -/
theorem CS_9_2_1 (N r : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (hN : ContDiff ℝ 2 N) (hr : ContDiff ℝ 2 r)
    (x : X4) (hNx : 0 < N (x 1)) (hrx : 0 < r (x 1)) (hθ : 0 < x 2 ∧ x 2 < π) :
    let g := Coord.staticNl N r c
    let l := x 1
    Coord.onb g x 0 1 0 1 = deriv (deriv N) l / N l ∧
    Coord.onb g x 0 2 0 2 = deriv N l * deriv r l / (N l * r l) ∧
    Coord.onb g x 0 3 0 3 = deriv N l * deriv r l / (N l * r l) ∧
    Coord.onb g x 1 2 1 2 = -(deriv (deriv r) l) / r l ∧
    Coord.onb g x 1 3 1 3 = -(deriv (deriv r) l) / r l ∧
    Coord.onb g x 2 3 2 3 = (1 - deriv r l ^ 2) / r l ^ 2 ∧
    Coord.kretschmann g x = 4 * ((deriv (deriv N) l / N l) ^ 2 +
      2 * (deriv N l * deriv r l / (N l * r l)) ^ 2 + 2 * (deriv (deriv r) l / r l) ^ 2 +
      ((1 - deriv r l ^ 2) / r l ^ 2) ^ 2) := by
  intro g l
  have hs : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hR := Riem_staticNl N r c hc.ne' hN hr x hNx.ne' hrx.ne' hθ
  have hne : ∀ i, dP (stA c) (stB (fun l => N l ^ 2) (fun _ => 1) (fun l => r l ^ 2)) stC x i ≠ 0 := by
    intro i; fin_cases i <;> simp [dP, stA, stB, stC, hc.ne', hNx.ne', hrx.ne', hs.ne']
  simp only [g, l]
  rw [staticNl_eq] at hR ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [onb_static, hR]
       simp [RiemF, GdD, Gd, δ, DP, DDP, p3, fA, fB, fC, dP, stA, stB, stC, st0, stC1, stC2,
         Fin.sum_univ_four, abs_of_pos hNx, abs_of_pos hrx, abs_of_pos hs, abs_of_pos hc]
       field_simp
       try ring)
    | (rw [kretschmann_gD _ x hne]
       simp only [hR]
       simp [RiemF, GdD, Gd, δ, DP, DDP, p3, fA, fB, fC, dP, stA, stB, stC, st0, stC1, stC2,
         Fin.sum_univ_four]
       field_simp
       ring)

/-- CS-9.1-5, the slice (CS L393–399), class B: the slice dr²/e² + r²dΩ² of CS-9.1-5, written in
(t, ℓ) with r = eℓ as diag(−1, 1, (eℓ)², (eℓ)² sin²θ) (`Coord.staticNl (fun _ => 1) (e·)`), has
angular sectional curvature (1 − e²)/r², r = eℓ: the component R_θ̂φ̂θ̂φ̂ of CS-9.2-1. -/
theorem CS_9_1_5_slice (e : ℝ) (he : 0 < e) (x : X4) (hl : 0 < x 1) (hθ : 0 < x 2 ∧ x 2 < π) :
    Coord.onb (Coord.staticNl (fun _ => 1) (fun l => e * l) 1) x 2 3 2 3
      = (1 - e ^ 2) / (e * x 1) ^ 2 := by
  have h := (CS_9_2_1 (fun _ => 1) (fun l => e * l) 1 one_pos contDiff_const
    (contDiff_const.mul contDiff_id) x one_pos (by positivity) hθ).2.2.2.2.2.1
  have hd : deriv (fun l : ℝ => e * l) = fun _ => e := by
    funext l; simpa using ((hasDerivAt_id' l).const_mul e).deriv
  simp only [hd] at h
  exact h

/-- W6-9-3 (W6 L313 → new L317; CS L1037), class B: the fixed-T slice dr² + r²dΩ² of CS-9.1-3 is
flat: every spatial component R_abcd (a, b, c, d ≠ 0) of diag(−1, 1, r², r² sin²θ) vanishes. -/
theorem W6_9_3 (x : X4) (hr : 0 < x 1) (hθ : 0 < x 2 ∧ x 2 < π) :
    ∀ a b c d : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
      Coord.RiemLow (Coord.staticNl (fun _ => 1) (fun l => l) 1) x a b c d = 0 := by
  have hR := Riem_staticNl (fun _ => 1) (fun l => l) 1 one_ne_zero contDiff_const contDiff_id x
    one_ne_zero hr.ne' hθ
  have hd : deriv (fun l : ℝ => l) = fun _ => 1 := by funext l; simp
  have hdd : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by funext l; simp
  simp only [hd, hdd] at hR
  rw [staticNl_eq] at hR ⊢
  have hs : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  intro a b c d ha hb hc hd'
  rw [RiemLow_gD, hR]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp at ha hb hc hd' <;>
  · simp [RiemF, GdD, Gd, δ, DP, DDP, p3, fA, fB, fC, dP, stA, stB, stC, st0, stC1, stC2,
      Fin.sum_univ_four]
    try field_simp
    try ring_nf
    try simp

end GUT.WorkIntegral

/-! ### Axiom audit (generated by reports/scripts/add_print_axioms.py; do not edit) -/
#print axioms GUT.WorkIntegral.staticNl_eq
#print axioms GUT.WorkIntegral.Riem_staticNl
#print axioms GUT.WorkIntegral.onb_static
#print axioms GUT.WorkIntegral.CS_9_2_1
#print axioms GUT.WorkIntegral.CS_9_1_5_slice
#print axioms GUT.WorkIntegral.W6_9_3
-- end of axiom audit
