import Gemini.A.GRCurv

/-!
# Gemini · A · GRCurvFLRW (contract D.5): AC-7-1, AC-7-2, W6-5-1

Certified module, on the package's coordinate formulas. FLRW (P-AC-FLRW) is general relativity's
cosmology, the comparison side; W6-5-1 is general relativity's statement (msg_815).
-/

open Real Filter Topology Set

set_option linter.unusedVariables false
set_option maxHeartbeats 40000000

namespace GUT.GRClosure
open Coord Curv

noncomputable def flA (a : ℝ → ℝ) (c : ℝ) : Fin 4 → ℝ → ℝ := fun i t => ![-(c ^ 2), a t ^ 2, a t ^ 2, a t ^ 2] i
noncomputable def flB (k : ℝ) : Fin 4 → ℝ → ℝ := fun i r => ![1, 1 / (1 - k * r ^ 2), r ^ 2, r ^ 2] i
noncomputable def flA1 (a : ℝ → ℝ) : Fin 4 → ℝ → ℝ :=
  fun i t => ![0, 2 * a t * deriv a t, 2 * a t * deriv a t, 2 * a t * deriv a t] i
noncomputable def flA2 (a : ℝ → ℝ) : Fin 4 → ℝ → ℝ := fun i t =>
  ![0, 2 * (deriv a t ^ 2 + a t * deriv (deriv a) t), 2 * (deriv a t ^ 2 + a t * deriv (deriv a) t),
    2 * (deriv a t ^ 2 + a t * deriv (deriv a) t)] i
noncomputable def flB1 (k : ℝ) : Fin 4 → ℝ → ℝ := fun i r => ![0, 2 * k * r / (1 - k * r ^ 2) ^ 2, 2 * r, 2 * r] i
noncomputable def flB2 (k : ℝ) : Fin 4 → ℝ → ℝ := fun i r =>
  ![0, 2 * k / (1 - k * r ^ 2) ^ 2 + 8 * k ^ 2 * r ^ 2 / (1 - k * r ^ 2) ^ 3, 2, 2] i

theorem flrw_eq (a : ℝ → ℝ) (k c : ℝ) : Coord.flrw a k c = gD (dP (flA a c) (flB k) stC) := by
  funext y
  unfold Coord.flrw gD
  congr 1
  funext i
  fin_cases i <;> simp [dP, flA, flB, stC] <;> ring

theorem Riem_flrw (a : ℝ → ℝ) (k c : ℝ) (hc : c ≠ 0) (ha : ContDiff ℝ 2 a) (x : X4)
    (hpos : a (x 0) ≠ 0) (hk : k * x 1 ^ 2 < 1) (hr : 0 < x 1) (hθ : 0 < x 2 ∧ x 2 < π) (ρ σ μ ν : Fin 4) :
    Riem (Coord.flrw a k c) x ρ σ μ ν =
      RiemF (dP (flA a c) (flB k) stC) (DP (flA a c) (flB k) stC (flA1 a) (flB1 k) stC1)
        (DDP (flA a c) (flB k) stC (flA1 a) (flB1 k) stC1 (flA2 a) (flB2 k) stC2 x) x ρ σ μ ν := by
  have had : Differentiable ℝ a := ha.differentiable (by norm_num)
  have had2 : Differentiable ℝ (deriv a) := ha.differentiable_deriv_two
  set U : Set X4 := {y | a (y 0) ≠ 0 ∧ k * y 1 ^ 2 < 1 ∧ 0 < y 1 ∧ 0 < y 2 ∧ y 2 < π} with hU
  have hUo : IsOpen U := by
    have h0 : Continuous fun y : X4 => y 0 := continuous_apply 0
    have h1 : Continuous fun y : X4 => y 1 := continuous_apply 1
    have h2 : Continuous fun y : X4 => y 2 := continuous_apply 2
    have e : U = (fun y : X4 => a (y 0)) ⁻¹' {0}ᶜ ∩ ({y | k * y 1 ^ 2 < 1} ∩ ({y | 0 < y 1} ∩
        ({y | 0 < y 2} ∩ {y | y 2 < π}))) := by ext y; simp [hU]
    rw [e]
    exact (isOpen_compl_singleton.preimage (ha.continuous.comp h0)).inter
      ((isOpen_lt (continuous_const.mul (h1.pow 2)) continuous_const).inter
        ((isOpen_lt continuous_const h1).inter ((isOpen_lt continuous_const h2).inter
          (isOpen_lt h2 continuous_const))))
  have hsqa : ∀ t, HasDerivAt (fun s => a s ^ 2) (2 * a t * deriv a t) t := by
    intro t
    have h : HasDerivAt (fun s => a s * a s) (deriv a t * a t + a t * deriv a t) t :=
      (had t).hasDerivAt.mul (had t).hasDerivAt
    have e : (fun s => a s ^ 2) = fun s => a s * a s := by funext s; ring
    rw [e]; convert h using 1; ring
  have hsqa1 : HasDerivAt (fun s => 2 * a s * deriv a s)
      (2 * (deriv a (x 0) ^ 2 + a (x 0) * deriv (deriv a) (x 0))) (x 0) := by
    have h : HasDerivAt (fun s => 2 * (a s * deriv a s))
        (2 * (deriv a (x 0) * deriv a (x 0) + a (x 0) * deriv (deriv a) (x 0))) (x 0) :=
      ((had _).hasDerivAt.mul (had2 _).hasDerivAt).const_mul 2
    have e : (fun s => 2 * a s * deriv a s) = fun s => 2 * (a s * deriv a s) := by funext s; ring
    rw [e]; convert h using 1; ring
  have hq : ∀ t : ℝ, HasDerivAt (fun r : ℝ => 1 - k * r ^ 2) (-(2 * k * t)) t := by
    intro t
    have := ((hasDerivAt_sq' t).const_mul k).const_sub 1
    convert this using 1; ring
  have hB : ∀ r : ℝ, k * r ^ 2 < 1 →
      HasDerivAt (fun r => 1 / (1 - k * r ^ 2)) (2 * k * r / (1 - k * r ^ 2) ^ 2) r := by
    intro r hr'
    have hne : 1 - k * r ^ 2 ≠ 0 := by linarith
    have h : HasDerivAt (fun r => (1 - k * r ^ 2)⁻¹) (-(-(2 * k * r)) / (1 - k * r ^ 2) ^ 2) r :=
      (hq r).inv hne
    have e : (fun r : ℝ => 1 / (1 - k * r ^ 2)) = fun r => (1 - k * r ^ 2)⁻¹ := by funext r; simp
    rw [e]; convert h using 1; ring
  have hB1 : HasDerivAt (fun r => 2 * k * r / (1 - k * r ^ 2) ^ 2)
      (2 * k / (1 - k * x 1 ^ 2) ^ 2 + 8 * k ^ 2 * x 1 ^ 2 / (1 - k * x 1 ^ 2) ^ 3) (x 1) := by
    have hne : 1 - k * x 1 ^ 2 ≠ 0 := by linarith
    have h2 : HasDerivAt (fun r : ℝ => (1 - k * r ^ 2) ^ 2) (2 * (1 - k * x 1 ^ 2) * (-(2 * k * x 1))) (x 1) := by
      have := (hq (x 1)).pow 2
      convert this using 1; push_cast; ring
    have hnum : HasDerivAt (fun r : ℝ => 2 * k * r) (2 * k) (x 1) := by
      simpa using (hasDerivAt_id' (x 1)).const_mul (2 * k)
    have h := hnum.div h2 (pow_ne_zero 2 hne)
    convert h using 1
    field_simp
    ring
  rw [flrw_eq]
  apply Riem_prod _ _ _ _ _ _ _ _ _ U hUo x ⟨hpos, hk, hr, hθ.1, hθ.2⟩
  · rintro y ⟨hy0, hyk, hy1, hy2, hy3⟩ i
    have hs : Real.sin (y 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hy2 hy3).ne'
    have hq0 : 1 - k * y 1 ^ 2 ≠ 0 := by linarith
    fin_cases i <;> simp [dP, flA, flB, stC, hc, hy0, hs, hq0, hy1.ne']
  · rintro y - i; fin_cases i
    · exact hasDerivAt_const _ _
    all_goals exact hsqa _
  · rintro y ⟨-, hyk, -, -, -⟩ i; fin_cases i
    · exact hasDerivAt_const _ _
    · exact hB _ hyk
    · exact hasDerivAt_sq' _
    · exact hasDerivAt_sq' _
  · rintro y - i; fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_sin_sq _
  · intro i; fin_cases i
    · exact hasDerivAt_const _ _
    all_goals exact hsqa1
  · intro i; fin_cases i
    · exact hasDerivAt_const _ _
    · exact hB1
    · exact hasDerivAt_two_mul _
    · exact hasDerivAt_two_mul _
  · intro i; fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_sin_cos2 _

theorem Ric00_flrw (a : ℝ → ℝ) (k c : ℝ) (hc : 0 < c) (ha : ContDiff ℝ 2 a) (x : X4)
    (hpos : 0 < a (x 0)) (hk : k * x 1 ^ 2 < 1) (hr : 0 < x 1) (hθ : 0 < x 2 ∧ x 2 < π) :
    Ric (flrw a k c) x 0 0 = -3 * deriv (deriv a) (x 0) / a (x 0) := by
  have hs : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hq0 : 0 < 1 - k * x 1 ^ 2 := by linarith
  have hR := Riem_flrw a k c hc.ne' ha x hpos.ne' hk hr hθ
  simp only [Ric_eq, hR]
  simp [RiemF, GdD, Gd, δ, DP, DDP, p3, fA, fB, fC, dP, flA, flB, stC, flA1, flB1, stC1, flA2, flB2,
    stC2, Fin.sum_univ_four]
  field_simp
  ring

theorem Ric_flrw (a : ℝ → ℝ) (k c : ℝ) (hc : 0 < c) (ha : ContDiff ℝ 2 a) (x : X4)
    (hpos : 0 < a (x 0)) (hk : k * x 1 ^ 2 < 1) (hr : 0 < x 1) (hθ : 0 < x 2 ∧ x 2 < π) :
    let t := x 0
    Ric (flrw a k c) x 0 0 = -3 * deriv (deriv a) t / a t ∧
    ∀ i : Fin 4, i ≠ 0 → Ric (flrw a k c) x i i
      = (a t * deriv (deriv a) t + 2 * deriv a t ^ 2 + 2 * k * c ^ 2) / (c ^ 2 * a t ^ 2) * flrw a k c x i i := by
  intro t
  have hs : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hq0 : 0 < 1 - k * x 1 ^ 2 := by linarith
  have hR := Riem_flrw a k c hc.ne' ha x hpos.ne' hk hr hθ
  refine ⟨?_, ?_⟩
  · simp only [t, Ric_eq, hR]
    simp [RiemF, GdD, Gd, δ, DP, DDP, p3, fA, fB, fC, dP, flA, flB, stC, flA1, flB1, stC1, flA2, flB2,
      stC2, Fin.sum_univ_four]
    field_simp
    ring
  · intro i hi
    have hq1 : 1 - x 1 ^ 2 * k ≠ 0 := (by linarith : (0 : ℝ) < 1 - x 1 ^ 2 * k).ne'
    rw [flrw_eq] at hR ⊢
    simp only [t, Ric_eq, hR]
    fin_cases i
    · exact absurd rfl hi
    all_goals
      simp [RiemF, GdD, Gd, δ, DP, DDP, p3, fA, fB, fC, dP, flA, flB, stC, flA1, flB1, stC1, flA2, flB2,
        stC2, Fin.sum_univ_four, gD]
      field_simp
      ring

/-- AC-7-1 (AC L277–293), class B, general relativity's FLRW (P-AC-FLRW; comparison): R_00 and R
by AC-1-3, for C² a > 0, on kr² < 1. -/
theorem AC_7_1 (a : ℝ → ℝ) (k c : ℝ) (hc : 0 < c) (ha : ContDiff ℝ 2 a) (x : X4)
    (hpos : 0 < a (x 0)) (hk : k * x 1 ^ 2 < 1) (hr : 0 < x 1) (hθ : 0 < x 2 ∧ x 2 < π) :
    Ric (flrw a k c) x 0 0 = -3 * deriv (deriv a) (x 0) / a (x 0) ∧
    scal (flrw a k c) x = 6 * (deriv (deriv a) (x 0) / a (x 0) + deriv a (x 0) ^ 2 / a (x 0) ^ 2
      + k * c ^ 2 / a (x 0) ^ 2) / c ^ 2 := by
  obtain ⟨h0, hi⟩ := Ric_flrw a k c hc ha x hpos hk hr hθ
  refine ⟨h0, ?_⟩
  have hs : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hq0 : 0 < 1 - k * x 1 ^ 2 := by linarith
  have hne : ∀ i, dP (flA a c) (flB k) stC x i ≠ 0 := by
    intro i; fin_cases i <;> simp [dP, flA, flB, stC, hc.ne', hpos.ne', hs.ne', hq0.ne', hr.ne']
  rw [flrw_eq] at hi h0 ⊢
  rw [scal_gD _ x hne, Fin.sum_univ_four, h0, hi 1 (by decide), hi 2 (by decide), hi 3 (by decide)]
  simp [dP, flA, flB, stC, gD]
  field_simp
  ring

/-- AC-7-1, R_ij (PF E-07), decided: R_ij = [(aa'' + 2a'² + 2kc²)/(c²a²)]g_ij; the printed R_ij is a²
times this (it holds if g_ij is read as the comoving metric g_ij/a²). -/
theorem AC_7_1_Rij_computed (a : ℝ → ℝ) (k c : ℝ) (hc : 0 < c) (ha : ContDiff ℝ 2 a) (x : X4)
    (hpos : 0 < a (x 0)) (hk : k * x 1 ^ 2 < 1) (hr : 0 < x 1) (hθ : 0 < x 2 ∧ x 2 < π) :
    ∀ i : Fin 4, i ≠ 0 → Ric (flrw a k c) x i i
      = (a (x 0) * deriv (deriv a) (x 0) + 2 * deriv a (x 0) ^ 2 + 2 * k * c ^ 2) / (c ^ 2 * a (x 0) ^ 2)
        * flrw a k c x i i :=
  (Ric_flrw a k c hc ha x hpos hk hr hθ).2

/-- AC-7-1, R_ij (PF E-07): the printed R₁₁ = (aa'' + 2a'²)g₁₁ (k = 0, c = 1) fails for a(t) = t at
t = 2, r = 1/2, θ = π/2 (computed 2, printed 8). -/
theorem AC_7_1_Rij_as_printed_fails :
    ∃ (a : ℝ → ℝ) (x : X4), ContDiff ℝ 2 a ∧ 0 < a (x 0) ∧ 0 < x 1 ∧ x 1 ^ 2 < 1 ∧ 0 < x 2 ∧ x 2 < π ∧
      Ric (flrw a 0 1) x 1 1 ≠ (a (x 0) * deriv (deriv a) (x 0) + 2 * deriv a (x 0) ^ 2) * flrw a 0 1 x 1 1 := by
  set x : X4 := ![2, 1 / 2, π / 2, 0] with hx
  have hx0 : x 0 = 2 := rfl
  have hx1 : x 1 = 1 / 2 := rfl
  have hx2 : x 2 = π / 2 := rfl
  have hpi := Real.pi_pos
  refine ⟨fun t => t, x, contDiff_id, by rw [hx0]; norm_num, by rw [hx1]; norm_num, by rw [hx1]; norm_num,
    by rw [hx2]; linarith, by rw [hx2]; linarith, ?_⟩
  have h := AC_7_1_Rij_computed (fun t => t) 0 1 one_pos contDiff_id x (by rw [hx0]; norm_num)
    (by rw [hx1]; norm_num) (by rw [hx1]; norm_num) ⟨by rw [hx2]; linarith, by rw [hx2]; linarith⟩ 1 (by decide)
  have hd : deriv (fun t : ℝ => t) = fun _ => 1 := by funext t; simp
  have hdd : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by funext t; simp
  rw [h]
  simp only [hd, hdd, hx0]
  have hg : flrw (fun t => t) 0 1 x 1 1 = 4 := by
    simp [flrw, hx0]; norm_num
  rw [hg]
  norm_num

/-- AC-7-2 (AC L295–303), class B, general relativity's (P-AC-P2: the field equations with Λ, as
the hypothesis `hEFE`; P-AC-FLRW; comparison): the tt and rr components of G + Λg = (8πG/c⁴)T for
FLRW with a perfect fluid give the two Friedmann equations (consistent with the corrected R_ij and
the printed R). -/
theorem AC_7_2 (a : ℝ → ℝ) (k c G Λ ρ P : ℝ) (hc : 0 < c) (ha : ContDiff ℝ 2 a) (x : X4)
    (hpos : 0 < a (x 0)) (hk : k * x 1 ^ 2 < 1) (hr : 0 < x 1) (hθ : 0 < x 2 ∧ x 2 < π)
    (hEFE : ∀ μ ν, Ein (flrw a k c) x μ ν + Λ * flrw a k c x μ ν = 8 * π * G / c ^ 4 *
      ((ρ + P / c ^ 2) * (if μ = 0 ∧ ν = 0 then c ^ 4 else 0) + P * flrw a k c x μ ν)) :
    (deriv a (x 0) / a (x 0)) ^ 2 + k * c ^ 2 / a (x 0) ^ 2 = 8 * π * G / 3 * ρ + Λ * c ^ 2 / 3 ∧
      deriv (deriv a) (x 0) / a (x 0) = -(4 * π * G / 3) * (ρ + 3 * P / c ^ 2) + Λ * c ^ 2 / 3 := by
  obtain ⟨hR0, hRi⟩ := Ric_flrw a k c hc ha x hpos hk hr hθ
  have hS := (AC_7_1 a k c hc ha x hpos hk hr hθ).2
  have hq0 : 0 < 1 - k * x 1 ^ 2 := by linarith
  have hc0 : c ≠ 0 := hc.ne'
  have hA0 : a (x 0) ≠ 0 := hpos.ne'
  have hq : 1 - k * x 1 ^ 2 ≠ 0 := hq0.ne'
  have g00 : flrw a k c x 0 0 = -(c ^ 2) := by simp [flrw]
  have g11 : flrw a k c x 1 1 = a (x 0) ^ 2 / (1 - k * x 1 ^ 2) := by simp [flrw]
  obtain ⟨X, hX⟩ : ∃ X, X = (deriv a (x 0) ^ 2 + k * c ^ 2) / a (x 0) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = deriv (deriv a) (x 0) / a (x 0) := ⟨_, rfl⟩
  have E00 : Ein (flrw a k c) x 0 0 = 3 * X := by
    unfold Ein; rw [hR0, hS, g00, hX]; field_simp; ring
  have E11 : Ein (flrw a k c) x 1 1 = flrw a k c x 1 1 * (-(2 * Y + X) / c ^ 2) := by
    unfold Ein; rw [hRi 1 (by decide), hS, hX, hY]; field_simp; ring
  have e0 := hEFE 0 0
  have e1 := hEFE 1 1
  rw [E00, g00, if_pos (by simp)] at e0
  rw [E11, if_neg (by decide)] at e1
  have hrhs : 8 * π * G / c ^ 4 * ((ρ + P / c ^ 2) * c ^ 4 + P * -c ^ 2) = 8 * π * G * ρ := by
    field_simp; ring
  rw [hrhs] at e0
  have hg : flrw a k c x 1 1 ≠ 0 := by rw [g11]; exact div_ne_zero (pow_ne_zero 2 hA0) hq
  have h1 : -(2 * Y + X) / c ^ 2 + Λ = 8 * π * G / c ^ 4 * P := by
    apply mul_left_cancel₀ hg
    linear_combination e1
  have h1p : -(2 * Y + X) * c ^ 2 + Λ * c ^ 4 = 8 * π * G * P := by
    have := congrArg (fun z => z * c ^ 4) h1
    rw [show (-(2 * Y + X) / c ^ 2 + Λ) * c ^ 4 = -(2 * Y + X) * c ^ 2 + Λ * c ^ 4 by field_simp,
      show 8 * π * G / c ^ 4 * P * c ^ 4 = 8 * π * G * P by field_simp] at this
    exact this
  constructor
  · rw [show (deriv a (x 0) / a (x 0)) ^ 2 + k * c ^ 2 / a (x 0) ^ 2 = X by rw [hX]; field_simp]
    linarith
  · have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc0
    apply mul_right_cancel₀ hc2
    rw [show (-(4 * π * G / 3) * (ρ + 3 * P / c ^ 2) + Λ * c ^ 2 / 3) * c ^ 2 =
      -(4 * π * G / 3) * (ρ * c ^ 2 + 3 * P) + Λ * c ^ 4 / 3 by field_simp]
    rw [← hY]
    linear_combination (-1 / 2 : ℝ) * h1p + (-c ^ 2 / 6) * e0

/-- W6-5-1 (W6 L178 → new L182; CS L922), class B, decided (E-16). General relativity's statement,
the comparison (msg_815): "The emergence of spacetime curvature can also be derived purely from
macroscopic conservation laws". As a pure implication, (∇_μT^μν = 0 and ∇_μG^μν = 0) ⟹ G = κT, it
does not hold: flat FLRW with a(t) = t² has T = 0 (no source) and G₀₀ = 12/t² ≠ 0. Einstein's field
equations are not a consequence of the conservation laws; the derivation W6 shows rests on the added
linear-coupling premise P-W6-LIN and the anchor P-W6-NEWT (W6-5-3, general relativity's premises),
and, as the gravity paper lists them (RP L405–412), on one metric for every observer at every
distance (A1), a source mass defined far away (A17, A18) and changes reaching the other frames at
the speed of light (A4, A9, A10). The counterexample uses the coordinate Einstein tensor directly
(no Bianchi identity is needed, C.5). -/
theorem W6_5_1 (x : X4) (ht : 0 < x 0) (hθ : 0 < x 2 ∧ x 2 < π) (hr : 0 < x 1) :
    Ein (flrw (fun t => t ^ 2) 0 1) x 0 0 ≠ 0 := by
  have hcd : ContDiff ℝ 2 (fun t : ℝ => t ^ 2) := contDiff_id.pow 2
  have hpos : 0 < (fun t : ℝ => t ^ 2) (x 0) := by positivity
  have h := AC_7_1 (fun t => t ^ 2) 0 1 one_pos hcd x hpos (by simp) hr hθ
  have hd : deriv (fun t : ℝ => t ^ 2) = fun t => 2 * t := by funext t; simpa using (hasDerivAt_sq' t).deriv
  have hdd : deriv (fun t : ℝ => 2 * t) = fun _ => 2 := by funext t; simpa using (hasDerivAt_two_mul t).deriv
  simp only [hd, hdd] at h
  have g00 : flrw (fun t => t ^ 2) 0 1 x 0 0 = -1 := by simp [flrw]
  have hx := ht.ne'
  have hE : Ein (flrw (fun t => t ^ 2) 0 1) x 0 0 = 12 / x 0 ^ 2 := by
    unfold Ein
    rw [h.1, h.2, g00]
    field_simp
    ring
  rw [hE]
  positivity

end GUT.GRClosure

/-! ### Axiom audit (generated by reports/scripts/add_print_axioms.py; do not edit) -/
#print axioms GUT.GRClosure.flrw_eq
#print axioms GUT.GRClosure.Riem_flrw
#print axioms GUT.GRClosure.Ric00_flrw
#print axioms GUT.GRClosure.Ric_flrw
#print axioms GUT.GRClosure.AC_7_1
#print axioms GUT.GRClosure.AC_7_1_Rij_computed
#print axioms GUT.GRClosure.AC_7_1_Rij_as_printed_fails
#print axioms GUT.GRClosure.AC_7_2
#print axioms GUT.GRClosure.W6_5_1
-- end of axiom audit
