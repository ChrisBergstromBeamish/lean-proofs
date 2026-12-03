import Gemini.A.GRCurv

/-!
# Gemini · A · GRCurv2 (contract D.5): AC-5-3, E-17, AC-4-2 (static), FLRW (AC-7-1, AC-7-2), W6-5-1

Certified module, on the package's coordinate formulas. General relativity's computations, kept
as the comparison theory (Appendix C's P1–P4; W6 §§4–5 by msg_815).
-/

open Real Filter Topology Set

set_option linter.unusedVariables false
set_option maxHeartbeats 40000000

namespace GUT.GRClosure
open Coord Curv

/-- AC-5-3 (AC L215–241), class B, general relativity's (P-AC-P2: the vacuum field equations
R_μν = 0 are the hypothesis `hvac`, IMPORT; comparison side): if R_μν = 0 on r > r₀ and A, B → 0
at infinity, then e^{2A} = 1 + C/r and e^{2B} = (1 + C/r)⁻¹ for one constant C; the source fixes
C = −r_s by the Newtonian anchor P-AC-NEWT (IMPORT), which this statement does not need. -/
theorem AC_5_3 (A B : ℝ → ℝ) (c r₀ : ℝ) (hc : 0 < c) (hr₀ : 0 < r₀) (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hvac : ∀ x : X4, r₀ < x 1 → 0 < x 2 → x 2 < π → ∀ μ ν, Ric (staticAB A B c) x μ ν = 0)
    (hflat : Tendsto A atTop (𝓝 0) ∧ Tendsto B atTop (𝓝 0)) :
    ∃ C, ∀ r, r₀ < r → Real.exp (2 * A r) = 1 + C / r ∧ Real.exp (2 * B r) = (1 + C / r)⁻¹ := by
  have hAd : Differentiable ℝ A := hA.differentiable (by norm_num)
  have hBd : Differentiable ℝ B := hB.differentiable (by norm_num)
  have hpt : ∀ r, r₀ < r → (![0, r, π / 2, 0] : X4) 1 = r ∧ r₀ < (![0, r, π / 2, 0] : X4) 1 ∧
      0 < (![0, r, π / 2, 0] : X4) 2 ∧ (![0, r, π / 2, 0] : X4) 2 < π := by
    intro r hr; refine ⟨rfl, hr, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos]
  -- the field equations at r: A' + B' = 0 and e^{2A}(1 + 2rA') = 1 after B = −A
  have hRic : ∀ r, r₀ < r →
      (deriv (deriv A) r + deriv A r ^ 2 - deriv A r * deriv B r + 2 / r * deriv A r = 0) ∧
      (-deriv (deriv A) r - deriv A r ^ 2 + deriv A r * deriv B r + 2 / r * deriv B r = 0) ∧
      (1 - Real.exp (-2 * B r) * (1 + r * (deriv A r - deriv B r)) = 0) := by
    intro r hr
    obtain ⟨h1, h2, h3, h4⟩ := hpt r hr
    have hr0 : 0 < r := lt_trans hr₀ hr
    have hR := Ric_staticAB A B c hc hA hB _ (by rw [h1]; exact hr0) ⟨h3, h4⟩
    have e0 := hvac _ h2 h3 h4 0 0
    have e1 := hvac _ h2 h3 h4 1 1
    have e2 := hvac _ h2 h3 h4 2 2
    rw [hR.1, h1] at e0
    rw [hR.2.1, h1] at e1
    rw [hR.2.2.1, h1] at e2
    refine ⟨?_, e1, e2⟩
    have hpos : 0 < c ^ 2 * Real.exp (2 * A r - 2 * B r) := by positivity
    rcases mul_eq_zero.1 e0 with h | h
    · exact absurd h hpos.ne'
    · exact h
  -- A + B is constant beyond r₀, and its limit is 0
  have hAB : ∀ r, r₀ < r → B r = -A r := by
    have hd : ∀ r, r₀ < r → HasDerivAt (fun s => A s + B s) 0 r := by
      intro r hr
      obtain ⟨h1, h2, -⟩ := hRic r hr
      have hr0 : 0 < r := lt_trans hr₀ hr
      have : deriv A r + deriv B r = 0 := by
        have h2r : 2 / r ≠ 0 := by positivity
        have hs : 2 / r * (deriv A r + deriv B r) = 0 := by linear_combination h1 + h2
        rcases mul_eq_zero.1 hs with h | h
        · exact absurd h h2r
        · exact h
      have := (hAd r).hasDerivAt.add (hBd r).hasDerivAt
      rwa [show deriv A r + deriv B r = 0 from by linarith] at this
    intro r hr
    have hconst : ∀ s, r₀ < s → A s + B s = A r + B r :=
      fun s hs => Lemmas.const_of_hasDerivAt_zero_Ioi hd hs hr
    have hlim : Tendsto (fun s => A s + B s) atTop (𝓝 (0 + 0)) := hflat.1.add hflat.2
    have hlim2 : Tendsto (fun s => A s + B s) atTop (𝓝 (A r + B r)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop r₀] with s hs
      exact (hconst s hs).symm
    have := tendsto_nhds_unique hlim2 hlim
    linarith
  -- r e^{2A} − r has zero derivative beyond r₀
  have hφ : ∀ r, r₀ < r → HasDerivAt (fun s => s * Real.exp (2 * A s) - s) 0 r := by
    intro r hr
    have hr0 : 0 < r := lt_trans hr₀ hr
    obtain ⟨-, -, h3⟩ := hRic r hr
    have hBr : B r = -A r := hAB r hr
    have hB' : deriv B r = -deriv A r := by
      have hev : B =ᶠ[𝓝 r] fun s => -A s := by
        filter_upwards [lt_mem_nhds hr] with s hs using hAB s hs
      rw [hev.deriv_eq]; exact ((hAd r).hasDerivAt.neg).deriv
    rw [hBr, hB'] at h3
    have he : Real.exp (-2 * -A r) = Real.exp (2 * A r) := by ring_nf
    rw [he] at h3
    have h := ((hasDerivAt_id' r).mul (hasDerivAt_exp2 A r (hAd r))).sub (hasDerivAt_id' r)
    convert h using 1
    linarith [h3]
  obtain ⟨C, hC⟩ : ∃ C, ∀ r, r₀ < r → r * Real.exp (2 * A r) - r = C :=
    ⟨(r₀ + 1) * Real.exp (2 * A (r₀ + 1)) - (r₀ + 1), fun r hr =>
      Lemmas.const_of_hasDerivAt_zero_Ioi hφ hr (by linarith)⟩
  refine ⟨C, fun r hr => ?_⟩
  have hr0 : 0 < r := lt_trans hr₀ hr
  have hA2 : Real.exp (2 * A r) = 1 + C / r := by
    have := hC r hr; field_simp; linarith
  refine ⟨hA2, ?_⟩
  rw [hAB r hr, show 2 * -A r = -(2 * A r) by ring, Real.exp_neg, hA2]

/-- E-17 as a statement (contract B.4), general relativity's closure (P-W6-T, P-GR-EFE, P-L1-COV;
comparison): for T^tt = ρ_E/(Ac²) and no other component, ∇_μT^μr reduces to Γ^r_tt T^tt =
ρ_E A'/(2AB), nonzero wherever ρ_E A' ≠ 0, so the pressureless source of W6 §3 does not satisfy
general relativity's own ∇_μT^μν = 0 in this metric. Difference from the contract's signature:
`hc : c ≠ 0` and `hθ : 0 < θ < π` are added (for c = 0 or sin θ = 0 the metric is degenerate,
Lean's inverse is 0 and the identity fails). B needs no derivative here. -/
theorem E17_static_dust (A B : ℝ → ℝ) (c : ℝ) (hc : c ≠ 0) (ρE : ℝ → ℝ) (hA : ContDiff ℝ 1 A)
    (hApos : ∀ s, 0 < A s) (hBpos : ∀ s, 0 < B s) (x : X4) (hr : 0 < x 1) (hθ : 0 < x 2 ∧ x 2 < π) :
    Γ (staticAB' A B c) x 1 0 0 * (ρE (x 1) / (A (x 1) * c ^ 2))
      = ρE (x 1) * deriv A (x 1) / (2 * A (x 1) * B (x 1)) := by
  have hAd : Differentiable ℝ A := hA.differentiable (by norm_num)
  have hs : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have heq : staticAB' A B c = gD (dP (stA c) (stB A B (fun r => r ^ 2)) stC) := by
    funext y; unfold staticAB' gD dP; congr 1; funext i; fin_cases i <;> simp [stA, stB, stC] <;> ring
  set d := dP (stA c) (stB A B (fun r => r ^ 2)) stC with hd
  have hne : ∀ i, d x i ≠ 0 := by
    intro i; fin_cases i <;> simp [hd, dP, stA, stB, stC, hc, (hApos _).ne', (hBpos _).ne', hr.ne', hs.ne']
  rw [heq, Γ_gD d (fun μ i y => pd (fun z => d z i) μ y) hne (fun μ i => rfl)]
  have h0 : pd (fun z => -(c ^ 2 * A (z 1))) 1 x = -(c ^ 2) * deriv A (x 1) := by
    have e : (fun z : X4 => -(c ^ 2 * A (z 1))) =
        fun z => (fun _ : ℝ => -(c ^ 2)) (z 0) * A (z 1) * (fun _ : ℝ => (1 : ℝ)) (z 2) := by
      funext z; ring
    rw [e, pd_prod3 (hasDerivAt_const _ _) (hAd _).hasDerivAt (hasDerivAt_const _ _) 1]
    simp [p3]
  simp only [Gd, δ]
  simp [hd, dP, stA, stB, stC]
  rw [h0]
  have := (hApos (x 1)).ne'; have := (hBpos (x 1)).ne'
  field_simp

/-- AC-4-2 (AC L169–171), class C-ML (E-48), PF (E-11): evidence on one static metric (class B).
For ds² = −N(x)²dt² + δ (K_ij = 0, ³R = 0), the scalar curvature is −2N''/N, while the printed form
gives +2N''/N²: the printed form fails wherever N'' ≠ 0. -/
theorem AC_4_2_as_printed_fails_on_static (N : ℝ → ℝ) (hN : ContDiff ℝ 2 N) (hpos : ∀ s, 0 < N s)
    (x : X4) (hN2 : deriv (deriv N) (x 1) ≠ 0) :
    let g : X4 → Matrix (Fin 4) (Fin 4) ℝ := fun y => Matrix.diagonal ![-(N (y 1)) ^ 2, 1, 1, 1]
    scal g x = -2 * deriv (deriv N) (x 1) / N (x 1) ∧
      scal g x ≠ 2 * deriv (deriv N) (x 1) / N (x 1) ^ 2 := by
  intro g
  have hNd : Differentiable ℝ N := hN.differentiable (by norm_num)
  have hNd2 : Differentiable ℝ (deriv N) := hN.differentiable_deriv_two
  set A : Fin 4 → ℝ → ℝ := fun i _ => ![-1, 1, 1, 1] i with hAdef
  set Bf : Fin 4 → ℝ → ℝ := fun i t => ![N t ^ 2, 1, 1, 1] i with hBdef
  set C : Fin 4 → ℝ → ℝ := fun _ _ => 1 with hCdef
  set Z : Fin 4 → ℝ → ℝ := fun _ _ => 0 with hZ
  set B1 : Fin 4 → ℝ → ℝ := fun i t => ![2 * N t * deriv N t, 0, 0, 0] i with hB1
  set B2 : Fin 4 → ℝ → ℝ := fun i t => ![2 * (deriv N t ^ 2 + N t * deriv (deriv N) t), 0, 0, 0] i with hB2
  have heq : g = gD (dP A Bf C) := by
    funext y; simp only [g, gD, hAdef, hBdef, hCdef]; congr 1; funext i
    fin_cases i <;> simp [dP]
  have hsqN : ∀ t, HasDerivAt (fun l => N l ^ 2) (2 * N t * deriv N t) t := by
    intro t
    have h : HasDerivAt (fun l => N l * N l) (deriv N t * N t + N t * deriv N t) t :=
      (hNd t).hasDerivAt.mul (hNd t).hasDerivAt
    have e : (fun l => N l ^ 2) = fun l => N l * N l := by funext l; ring
    rw [e]; convert h using 1; ring
  have hsqN1 : HasDerivAt (fun l => 2 * N l * deriv N l) (2 * (deriv N (x 1) ^ 2 + N (x 1) * deriv (deriv N) (x 1))) (x 1) := by
    have h : HasDerivAt (fun l => 2 * (N l * deriv N l))
        (2 * (deriv N (x 1) * deriv N (x 1) + N (x 1) * deriv (deriv N) (x 1))) (x 1) :=
      (((hNd _).hasDerivAt).mul ((hNd2 _).hasDerivAt)).const_mul 2
    have e : (fun l => 2 * N l * deriv N l) = fun l => 2 * (N l * deriv N l) := by funext l; ring
    rw [e]; convert h using 1; ring
  have hR := Riem_prod A Bf C Z B1 Z Z B2 Z univ isOpen_univ x (mem_univ x)
    (by intro y _ i; fin_cases i <;> simp [dP, hAdef, hBdef, hCdef, (hpos _).ne'])
    (by intro y _ i; exact hasDerivAt_const _ _)
    (by intro y _ i; fin_cases i
        · exact hsqN _
        all_goals exact hasDerivAt_const _ _)
    (by intro y _ i; exact hasDerivAt_const _ _)
    (by intro i; exact hasDerivAt_const _ _)
    (by intro i; fin_cases i
        · exact hsqN1
        all_goals exact hasDerivAt_const _ _)
    (by intro i; exact hasDerivAt_const _ _)
  have hne : ∀ i, dP A Bf C x i ≠ 0 := by
    intro i; fin_cases i <;> simp [dP, hAdef, hBdef, hCdef, (hpos _).ne']
  have hscal : scal g x = -2 * deriv (deriv N) (x 1) / N (x 1) := by
    rw [heq, scal_gD _ x hne]
    simp only [Ric_eq, hR]
    simp [RiemF, GdD, Gd, δ, DP, DDP, p3, fA, fB, fC, dP, hAdef, hBdef, hCdef, hZ, hB1, hB2,
      Fin.sum_univ_four]
    have := (hpos (x 1)).ne'
    field_simp
    ring
  refine ⟨hscal, ?_⟩
  rw [hscal]
  intro h
  have hN0 := hpos (x 1)
  field_simp at h
  have : deriv (deriv N) (x 1) * (N (x 1) + 1) = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · exact hN2 h1
  · linarith

end GUT.GRClosure

/-! ### Axiom audit (generated by reports/scripts/add_print_axioms.py; do not edit) -/
#print axioms GUT.GRClosure.AC_5_3
#print axioms GUT.GRClosure.E17_static_dust
#print axioms GUT.GRClosure.AC_4_2_as_printed_fails_on_static
-- end of axiom audit
