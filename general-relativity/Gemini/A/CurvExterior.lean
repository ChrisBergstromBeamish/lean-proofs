import Gemini.A.Curv

/-!
# Gemini · A · CurvExterior: the coordinate curvature of `Coord.exterior` (CS-7-2, CS-7-5)

Certified module. The metric of CS-6-5 (W6 L345), diag(−Fc², 1/F, r², r² sin²θ) with
F = 1 − L/r on r > L, written in the product form of `Gemini.A.Curv`.
-/

open Real Filter Topology Set

set_option linter.unusedVariables false

namespace GUT.Curv
open Coord

/-- The factors of `Coord.exterior L c`. -/
noncomputable def exA (c : ℝ) : Fin 4 → ℝ → ℝ := fun i _ => ![-(c ^ 2), 1, 1, 1] i
noncomputable def exB (L : ℝ) : Fin 4 → ℝ → ℝ := fun i r => ![1 - L / r, 1 / (1 - L / r), r ^ 2, r ^ 2] i
noncomputable def exC : Fin 4 → ℝ → ℝ := fun i θ => ![1, 1, 1, Real.sin θ ^ 2] i
noncomputable def ex0 : Fin 4 → ℝ → ℝ := fun _ _ => 0
noncomputable def exB1 (L : ℝ) : Fin 4 → ℝ → ℝ :=
  fun i r => ![L / r ^ 2, -L / (r - L) ^ 2, 2 * r, 2 * r] i
noncomputable def exB2 (L : ℝ) : Fin 4 → ℝ → ℝ :=
  fun i r => ![-(2 * L) / r ^ 3, 2 * L / (r - L) ^ 3, 2, 2] i
noncomputable def exC1 : Fin 4 → ℝ → ℝ := fun i θ => ![0, 0, 0, 2 * Real.sin θ * Real.cos θ] i
noncomputable def exC2 : Fin 4 → ℝ → ℝ :=
  fun i θ => ![0, 0, 0, 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)] i

theorem exterior_eq (L c : ℝ) : Coord.exterior L c = gD (dP (exA c) (exB L) exC) := by
  funext y
  unfold Coord.exterior gD dP
  congr 1
  funext i
  fin_cases i <;> simp [exA, exB, exC] <;> ring

/-- The region r > L, 0 < θ < π. -/
def exU (L : ℝ) : Set X4 := {y | L < y 1 ∧ 0 < y 2 ∧ y 2 < π}

theorem exU_open (L : ℝ) : IsOpen (exU L) := by
  have h1 : Continuous fun y : X4 => y 1 := continuous_apply 1
  have h2 : Continuous fun y : X4 => y 2 := continuous_apply 2
  have e : exU L = {y : X4 | L < y 1} ∩ ({y : X4 | 0 < y 2} ∩ {y : X4 | y 2 < π}) := by
    ext y; simp [exU]
  rw [e]
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt continuous_const h2).inter
    (isOpen_lt h2 continuous_const))

theorem hasDerivAt_one_div_one_sub (L r : ℝ) (hL : 0 < L) (hr : L < r) :
    HasDerivAt (fun r => 1 / (1 - L / r)) (-L / (r - L) ^ 2) r := by
  have hr0 : r ≠ 0 := (lt_trans hL hr).ne'
  have h1 := Lemmas.hasDerivAt_one_sub_div L r hr0
  have h2 : HasDerivAt (fun r => (1 - L / r)⁻¹) (-(L / r ^ 2) / (1 - L / r) ^ 2) r :=
    h1.inv (Lemmas.one_sub_div_pos hL hr).ne'
  have h3 : HasDerivAt (fun r => 1 / (1 - L / r)) (-(L / r ^ 2) / (1 - L / r) ^ 2) r := by
    simp only [one_div]; exact h2
  convert h3 using 1
  have : r - L ≠ 0 := sub_ne_zero.2 hr.ne'
  field_simp

theorem exterior_data (L c : ℝ) (hL : 0 < L) (hc : 0 < c) :
    (∀ y ∈ exU L, ∀ i, dP (exA c) (exB L) exC y i ≠ 0) ∧
    (∀ y ∈ exU L, ∀ i, HasDerivAt (exA c i) (ex0 i (y 0)) (y 0)) ∧
    (∀ y ∈ exU L, ∀ i, HasDerivAt (exB L i) (exB1 L i (y 1)) (y 1)) ∧
    (∀ y ∈ exU L, ∀ i, HasDerivAt (exC i) (exC1 i (y 2)) (y 2)) ∧
    (∀ x ∈ exU L, ∀ i, HasDerivAt (ex0 i) (ex0 i (x 0)) (x 0)) ∧
    (∀ x ∈ exU L, ∀ i, HasDerivAt (exB1 L i) (exB2 L i (x 1)) (x 1)) ∧
    (∀ x ∈ exU L, ∀ i, HasDerivAt (exC1 i) (exC2 i (x 2)) (x 2)) := by
  have hsq : ∀ t : ℝ, HasDerivAt (fun r : ℝ => r ^ 2) (2 * t) t := fun t => by
    simpa using hasDerivAt_pow 2 t
  have hsin2 : ∀ t : ℝ, HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2) (2 * Real.sin t * Real.cos t) t := by
    intro t
    have h := (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_sin t)
    have e : (fun θ : ℝ => Real.sin θ ^ 2) = fun θ => Real.sin θ * Real.sin θ := by funext θ; ring
    rw [e]; convert h using 1; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨hy1, hy2, hy3⟩ i
    have hr0 : 0 < y 1 := lt_trans hL hy1
    have hF := Lemmas.one_sub_div_pos hL hy1
    have hs : 0 < Real.sin (y 2) := Real.sin_pos_of_pos_of_lt_pi hy2 hy3
    fin_cases i
    · show -(c ^ 2) * (1 - L / y 1) * 1 ≠ 0
      have : 0 < c ^ 2 * (1 - L / y 1) := by positivity
      intro h; nlinarith
    · show 1 * (1 / (1 - L / y 1)) * 1 ≠ 0
      have : 0 < 1 / (1 - L / y 1) := by positivity
      intro h; nlinarith
    · show 1 * y 1 ^ 2 * 1 ≠ 0
      positivity
    · show 1 * y 1 ^ 2 * Real.sin (y 2) ^ 2 ≠ 0
      positivity
  · intro y _ i; fin_cases i <;> exact hasDerivAt_const _ _
  · rintro y ⟨hy1, -, -⟩ i
    have hr0 : (y 1) ≠ 0 := (lt_trans hL hy1).ne'
    fin_cases i
    · exact Lemmas.hasDerivAt_one_sub_div L (y 1) hr0
    · exact hasDerivAt_one_div_one_sub L (y 1) hL hy1
    · exact hsq (y 1)
    · exact hsq (y 1)
  · intro y _ i
    fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hsin2 (y 2)
  · intro x _ i; exact hasDerivAt_const _ _
  · rintro x ⟨hx1, -, -⟩ i
    have hr0 : (x 1) ≠ 0 := (lt_trans hL hx1).ne'
    have hrL : x 1 - L ≠ 0 := sub_ne_zero.2 hx1.ne'
    fin_cases i
    · show HasDerivAt (fun r : ℝ => L / r ^ 2) (-(2 * L) / x 1 ^ 3) (x 1)
      have h : HasDerivAt (fun r : ℝ => L * (r ^ 2)⁻¹) (L * (-(2 * x 1) / (x 1 ^ 2) ^ 2)) (x 1) :=
        ((hsq (x 1)).inv (pow_ne_zero 2 hr0)).const_mul L
      have e : (fun r : ℝ => L / r ^ 2) = fun r => L * (r ^ 2)⁻¹ := by funext r; rw [div_eq_mul_inv]
      rw [e]; convert h using 1; field_simp
    · show HasDerivAt (fun r : ℝ => -L / (r - L) ^ 2) (2 * L / (x 1 - L) ^ 3) (x 1)
      have h1 : HasDerivAt (fun r : ℝ => (r - L) ^ 2) (2 * (x 1 - L) * 1) (x 1) :=
        HasDerivAt.comp (h₂ := fun r : ℝ => r ^ 2) (h := fun r : ℝ => r - L) (x 1) (hsq (x 1 - L))
          ((hasDerivAt_id' (x 1)).sub_const L)
      have h : HasDerivAt (fun r : ℝ => -L * ((r - L) ^ 2)⁻¹)
          (-L * (-(2 * (x 1 - L) * 1) / ((x 1 - L) ^ 2) ^ 2)) (x 1) :=
        (h1.inv (pow_ne_zero 2 hrL)).const_mul (-L)
      have e : (fun r : ℝ => -L / (r - L) ^ 2) = fun r => -L * ((r - L) ^ 2)⁻¹ := by
        funext r; rw [div_eq_mul_inv]
      rw [e]; convert h using 1; field_simp
    · show HasDerivAt (fun r : ℝ => 2 * r) 2 (x 1)
      simpa using (hasDerivAt_id' (x 1)).const_mul (2 : ℝ)
    · show HasDerivAt (fun r : ℝ => 2 * r) 2 (x 1)
      simpa using (hasDerivAt_id' (x 1)).const_mul (2 : ℝ)
  · intro x _ i
    fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · show HasDerivAt (fun θ : ℝ => 2 * Real.sin θ * Real.cos θ)
        (2 * (Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2)) (x 2)
      have h := ((Real.hasDerivAt_sin (x 2)).mul (Real.hasDerivAt_cos (x 2))).const_mul (2 : ℝ)
      have e : (fun θ : ℝ => 2 * Real.sin θ * Real.cos θ) = fun θ => 2 * (Real.sin θ * Real.cos θ) := by
        funext θ; ring
      rw [e]; convert h using 1; ring

/-- The Riemann tensor of `Coord.exterior` at x ∈ exU, in closed form. -/
theorem Riem_exterior (L c : ℝ) (hL : 0 < L) (hc : 0 < c) (x : X4) (hx : x ∈ exU L) (ρ σ μ ν : Fin 4) :
    Riem (Coord.exterior L c) x ρ σ μ ν =
      RiemF (dP (exA c) (exB L) exC) (DP (exA c) (exB L) exC ex0 (exB1 L) exC1)
        (DDP (exA c) (exB L) exC ex0 (exB1 L) exC1 ex0 (exB2 L) exC2 x) x ρ σ μ ν := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := exterior_data L c hL hc
  rw [exterior_eq]
  exact Riem_prod _ _ _ _ _ _ _ _ _ (exU L) (exU_open L) x hx h1 h2 h3 h4 (h5 x hx) (h6 x hx) (h7 x hx) ρ σ μ ν

/-- Orthonormal components of a diagonal metric: R_{abab}/|g_aa g_bb|. -/
theorem onb_diag (d : X4 → Fin 4 → ℝ) (x : X4) (a b : Fin 4) :
    onb (gD d) x a b a b = d x a * Riem (gD d) x a b a b / |d x a * d x b| := by
  unfold onb
  rw [RiemLow_gD]
  have e : |gD d x a a * gD d x b b * gD d x a a * gD d x b b| = (d x a * d x b) ^ 2 := by
    have : gD d x a a * gD d x b b * gD d x a a * gD d x b b = (d x a * d x b) ^ 2 := by
      simp [gD]; ring
    rw [this, abs_of_nonneg (sq_nonneg _)]
  rw [e, Real.sqrt_sq_eq_abs]

/-- The closed form at one component, simplified. -/
theorem Riem_exterior_gD (L c : ℝ) (hL : 0 < L) (hc : 0 < c) (x : X4) (hx : x ∈ exU L) (ρ σ μ ν : Fin 4) :
    Riem (gD (dP (exA c) (exB L) exC)) x ρ σ μ ν =
      RiemF (dP (exA c) (exB L) exC) (DP (exA c) (exB L) exC ex0 (exB1 L) exC1)
        (DDP (exA c) (exB L) exC ex0 (exB1 L) exC1 ex0 (exB2 L) exC2 x) x ρ σ μ ν := by
  rw [← exterior_eq]; exact Riem_exterior L c hL hc x hx ρ σ μ ν

end GUT.Curv

/-! ### Axiom audit (generated by reports/scripts/add_print_axioms.py; do not edit) -/
#print axioms GUT.Curv.exterior_eq
#print axioms GUT.Curv.exU_open
#print axioms GUT.Curv.hasDerivAt_one_div_one_sub
#print axioms GUT.Curv.exterior_data
#print axioms GUT.Curv.Riem_exterior
#print axioms GUT.Curv.onb_diag
#print axioms GUT.Curv.Riem_exterior_gD
-- end of axiom audit
