import Mathlib
import Proofs.ConservationDoesNotImplyEinstein
import Proofs.HiddenStaticConstant.Basic
import Proofs.HiddenStaticConstant.FunctionPutBack
import Proofs.HiddenStaticConstant.AgreementIsNotConfirmation
import Proofs.HiddenStaticConstant.CountFromConservation
import Proofs.HiddenStaticConstant.CountPower
import Proofs.HiddenStaticConstant.InverseSquare

/-!
# FIELD-1 · OneBody: one body at rest, outside `L`

Module `Proofs.FieldEquations.OneBody` (FIELD-1, piece 1). Imports Mathlib, PROOF-1's
`Proofs.ConservationDoesNotImplyEinstein` (the standard coordinate definitions of the curvature
of a metric: `pd`, `christoffel`, `riemann`, `ricci`), PROOF-2's `Basic`, `FunctionPutBack` and
`AgreementIsNotConfirmation`, and PROOF-3's `CountFromConservation`, `CountPower` and
`InverseSquare`.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The draft *Curved Space from f · dr*, v5.1, section 13, "Einstein's equations, corrected", lines
17 to 19 (green and grey) and 10+:
* "F = f² = 1 − L/r, dℓ = dr/f";
* "NB = 1 from equating the two integrals of f · dr: the fall toward the body and the push in
  empty space (Section 4, statement 4)";
* "L = 2G𝓜_enc/c², with 𝓜_enc the complete count; the frame held at r reads it as 𝓜_enc/f";
* "Around one point mass the clocks and rulers of f · dr satisfy R_μν = 0: a result there, not
  the start (Section 6, 9b)".

## Contents

1. The curvature of the round still clocks and rulers `ds² = −c²N²dt² + B²dr² + r²dΩ²`, from
   PROOF-1's standard coordinate definitions, for any clock `N` and radial ruler `B`
   (`dℓ = B dr`): `ricci_round` gives every component of `R_μν` in the draft's own curvatures
   `C_r`, `C_θ`, `K_rθ`, `K_θφ` (section 13, "One round body, line by line"). This is mathematics:
   no field equation is used.
2. The ruler from the two integrals of f · dr (section 10, step 3; CS-A19): `log_ratio_eq_integral`,
   `same_work_same_ratio`, `ruler_from_two_integrals`, `clockStep_of_ruler`.
3. The clock, through the update at every step: `law_from_premise1` (the inverse square, PROOF-3's
   `inverse_square_law`), `oneBody_clock` (with PROOF-3's `update_yields_countCloses`),
   `oneBody_power_update` (with PROOF-3's `update_power_forces_one` and `power_law_clock`),
   `L_fixed_by_newton_far`.
4. `R_μν = 0` as a result: `fdr_curvatures`, `fdr_ricci_zero`, and `oneBody_ricci_zero` for the
   clocks and rulers that section 3 derives.
5. Every clock with the ruler `B = 1/f`: `ricci_ruler_one`; and for every power `n` of the law
   holding `𝓜_enc/fⁿ`, `ricci00_every_power`: `R₀₀ = (1 − n)c²(G𝓜_enc/c²)² f²/(f²ⁿ r⁴)`, zero
   exactly when `n = 1`.

The count `Setting.M` is the complete count throughout (the author, msg_826: "make sure we use
the mass equivalent of all sources of potential energy").

No equation of general relativity is a premise of any theorem here. `R_μν` is computed from its
definition; that it is zero is a property of the derived clocks and rulers.
-/

open Filter Topology

namespace Proofs.FieldEquations

open Proofs.KnownFalse
open Proofs.KnownFalse.HiddenStaticConstant

/-! ## 1. The curvature of round still clocks and rulers, from the standard definitions -/

theorem pd_of_hasFDerivAt {f : X4 → ℝ} {f' : X4 →L[ℝ] ℝ} {x : X4} (h : HasFDerivAt f f' x)
    (μ : Fin 4) : pd μ f x = f' (Pi.single μ 1) := by
  unfold pd; rw [h.fderiv]

/-- The partial derivatives of a product of a function of `r = x 1` and a function of
`θ = x 2`. -/
theorem pd_sep {p q : ℝ → ℝ} {p' q' : ℝ} {x : X4} (hp : HasDerivAt p p' (x 1))
    (hq : HasDerivAt q q' (x 2)) (μ : Fin 4) :
    pd μ (fun y => p (y 1) * q (y 2)) x =
      (if μ = 1 then p' * q (x 2) else 0) + (if μ = 2 then p (x 1) * q' else 0) := by
  have h1 : HasFDerivAt (fun y : X4 => p (y 1))
      (p' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) x :=
    hp.comp_hasFDerivAt x (hasFDerivAt_apply 1 x)
  have h2 : HasFDerivAt (fun y : X4 => q (y 2))
      (q' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2) x :=
    hq.comp_hasFDerivAt x (hasFDerivAt_apply 2 x)
  have h := h1.mul h2
  rw [show (fun y : X4 => p (y 1) * q (y 2)) = (fun y => p (y 1)) * (fun y => q (y 2)) from rfl,
    pd_of_hasFDerivAt h]
  fin_cases μ
  all_goals simp
  all_goals ring

/-- The round still clocks and rulers with the clock `N` and the radial ruler `B`
(`dℓ = B dr`), in the coordinates `(t, r, θ, φ) = (x 0, x 1, x 2, x 3)`:
`ds² = −c² N(r)² dt² + B(r)² dr² + r² dθ² + r² sin²θ dφ²`. A definition. -/
noncomputable def roundMetric (c : ℝ) (N B : ℝ → ℝ) : X4 → Matrix (Fin 4) (Fin 4) ℝ :=
  fun x => Matrix.diagonal
    ![-(c ^ 2 * N (x 1) ^ 2), B (x 1) ^ 2, x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2]

/-- The metric's factor in `r`, and its derivative. -/
noncomputable def mP (c : ℝ) (N B : ℝ → ℝ) (b n : Fin 4) (r : ℝ) : ℝ :=
  if b = n then ![-(c ^ 2 * N r ^ 2), B r ^ 2, r ^ 2, r ^ 2] b else 0
noncomputable def mP' (c : ℝ) (N N' B B' : ℝ → ℝ) (b n : Fin 4) (r : ℝ) : ℝ :=
  if b = n then ![-(c ^ 2 * (2 * N r * N' r)), 2 * B r * B' r, 2 * r, 2 * r] b else 0
/-- The metric's factor in `θ`, and its derivative. -/
noncomputable def mQ (b n : Fin 4) (θ : ℝ) : ℝ :=
  if b = 3 ∧ n = 3 then Real.sin θ ^ 2 else 1
noncomputable def mQ' (b n : Fin 4) (θ : ℝ) : ℝ :=
  if b = 3 ∧ n = 3 then 2 * Real.sin θ * Real.cos θ else 0

theorem roundMetric_sep (c : ℝ) (N B : ℝ → ℝ) (y : X4) (b n : Fin 4) :
    roundMetric c N B y b n = mP c N B b n (y 1) * mQ b n (y 2) := by
  unfold roundMetric mP mQ
  rw [Matrix.diagonal_apply]
  fin_cases b <;> fin_cases n <;> simp

theorem hasDerivAt_mP (c : ℝ) (N N' B B' : ℝ → ℝ) (r : ℝ) (hN : HasDerivAt N (N' r) r)
    (hB : HasDerivAt B (B' r) r) (b n : Fin 4) :
    HasDerivAt (mP c N B b n) (mP' c N N' B B' b n r) r := by
  unfold mP mP'
  by_cases h : b = n
  · subst h
    fin_cases b
    · simp only [ite_true]
      refine (((hN.fun_pow 2).const_mul (c ^ 2)).neg).congr_deriv ?_
      simp
    · simp only [ite_true]
      refine (hB.fun_pow 2).congr_deriv ?_
      simp
    · simpa using hasDerivAt_pow 2 r
    · simpa using hasDerivAt_pow 2 r
  · simp only [h, ite_false]
    exact hasDerivAt_const _ _

theorem hasDerivAt_mQ (θ : ℝ) (b n : Fin 4) : HasDerivAt (mQ b n) (mQ' b n θ) θ := by
  unfold mQ mQ'
  by_cases h : b = 3 ∧ n = 3
  · simp only [h, and_self, ite_true]
    have := (Real.hasDerivAt_sin θ).pow 2
    convert this using 1
    ring
  · simp only [h, ite_false]
    exact hasDerivAt_const _ _

/-- The region `r > r₀`, `0 < θ < π`. -/
def region (r₀ : ℝ) : Set X4 := {x | r₀ < x 1 ∧ 0 < x 2 ∧ x 2 < Real.pi}

theorem isOpen_region (r₀ : ℝ) : IsOpen (region r₀) := by
  have h1 : IsOpen {x : X4 | r₀ < x 1} := isOpen_lt continuous_const (continuous_apply 1)
  have h2 : IsOpen {x : X4 | 0 < x 2} := isOpen_lt continuous_const (continuous_apply 2)
  have h3 : IsOpen {x : X4 | x 2 < Real.pi} := isOpen_lt (continuous_apply 2) continuous_const
  exact h1.inter (h2.inter h3)

theorem pd_roundMetric (c : ℝ) (N N' B B' : ℝ → ℝ) (x : X4)
    (hN : HasDerivAt N (N' (x 1)) (x 1)) (hB : HasDerivAt B (B' (x 1)) (x 1)) (μ b n : Fin 4) :
    pd μ (fun y => roundMetric c N B y b n) x =
      (if μ = 1 then mP' c N N' B B' b n (x 1) * mQ b n (x 2) else 0) +
        (if μ = 2 then mP c N B b n (x 1) * mQ' b n (x 2) else 0) := by
  rw [show (fun y => roundMetric c N B y b n) = fun y => mP c N B b n (y 1) * mQ b n (y 2) from
    funext fun y => roundMetric_sep c N B y b n]
  exact pd_sep (hasDerivAt_mP c N N' B B' (x 1) hN hB b n) (hasDerivAt_mQ (x 2) b n) μ

theorem metricInv_round (c : ℝ) (N B : ℝ → ℝ) (x : X4) (hc : c ≠ 0) (hN : N (x 1) ≠ 0)
    (hB : B (x 1) ≠ 0) (hr : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    metricInv (roundMetric c N B) x = Matrix.diagonal
      ![(-(c ^ 2 * N (x 1) ^ 2))⁻¹, (B (x 1) ^ 2)⁻¹, (x 1 ^ 2)⁻¹,
        (x 1 ^ 2 * Real.sin (x 2) ^ 2)⁻¹] := by
  unfold metricInv roundMetric
  apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp <;> field_simp

/-- Indicators of the nonzero Christoffel symbols. -/
def i01 (a m n : Fin 4) : ℝ := if a = 0 ∧ ((m = 0 ∧ n = 1) ∨ (m = 1 ∧ n = 0)) then 1 else 0
def i100 (a m n : Fin 4) : ℝ := if a = 1 ∧ m = 0 ∧ n = 0 then 1 else 0
def i111 (a m n : Fin 4) : ℝ := if a = 1 ∧ m = 1 ∧ n = 1 then 1 else 0
def i122 (a m n : Fin 4) : ℝ := if a = 1 ∧ m = 2 ∧ n = 2 then 1 else 0
def i133 (a m n : Fin 4) : ℝ := if a = 1 ∧ m = 3 ∧ n = 3 then 1 else 0
def i212 (a m n : Fin 4) : ℝ := if a = 2 ∧ ((m = 1 ∧ n = 2) ∨ (m = 2 ∧ n = 1)) then 1 else 0
def i233 (a m n : Fin 4) : ℝ := if a = 2 ∧ m = 3 ∧ n = 3 then 1 else 0
def i313 (a m n : Fin 4) : ℝ := if a = 3 ∧ ((m = 1 ∧ n = 3) ∨ (m = 3 ∧ n = 1)) then 1 else 0
def i323 (a m n : Fin 4) : ℝ := if a = 3 ∧ ((m = 2 ∧ n = 3) ∨ (m = 3 ∧ n = 2)) then 1 else 0

/-- The Christoffel symbols' factor in `r`: `Γ⁰₀₁ = N'/N`, `Γ¹₀₀ = c² N N'/B²`, `Γ¹₁₁ = B'/B`,
`Γ¹₂₂ = −r/B²`, `Γ¹₃₃ = −r sin²θ/B²`, `Γ²₁₂ = Γ³₁₃ = 1/r`, `Γ²₃₃ = −sin θ cos θ`,
`Γ³₂₃ = cot θ`. -/
noncomputable def gP (c : ℝ) (N N' B B' : ℝ → ℝ) (a m n : Fin 4) (r : ℝ) : ℝ :=
  i01 a m n * (N' r / N r) + i100 a m n * (c ^ 2 * N r * N' r / B r ^ 2) +
    i111 a m n * (B' r / B r) + i122 a m n * (-(r / B r ^ 2)) +
    i133 a m n * (-(r / B r ^ 2)) + i212 a m n * r⁻¹ + i233 a m n * 1 + i313 a m n * r⁻¹ +
    i323 a m n * 1

noncomputable def gP' (c : ℝ) (N N' N'' B B' B'' : ℝ → ℝ) (a m n : Fin 4) (r : ℝ) : ℝ :=
  i01 a m n * (N'' r / N r - N' r ^ 2 / N r ^ 2) +
    i100 a m n * (c ^ 2 * ((N' r ^ 2 + N r * N'' r) / B r ^ 2 - 2 * N r * N' r * B' r / B r ^ 3)) +
    i111 a m n * (B'' r / B r - B' r ^ 2 / B r ^ 2) +
    i122 a m n * (-(1 / B r ^ 2) + 2 * r * B' r / B r ^ 3) +
    i133 a m n * (-(1 / B r ^ 2) + 2 * r * B' r / B r ^ 3) +
    i212 a m n * (-(r ^ 2)⁻¹) + i313 a m n * (-(r ^ 2)⁻¹)

/-- The Christoffel symbols' factor in `θ`. -/
noncomputable def gQ (a m n : Fin 4) (θ : ℝ) : ℝ :=
  1 + i133 a m n * (Real.sin θ ^ 2 - 1) + i233 a m n * (-(Real.sin θ * Real.cos θ) - 1) +
    i323 a m n * (Real.cos θ / Real.sin θ - 1)

noncomputable def gQ' (a m n : Fin 4) (θ : ℝ) : ℝ :=
  i133 a m n * (2 * Real.sin θ * Real.cos θ) +
    i233 a m n * (Real.sin θ ^ 2 - Real.cos θ ^ 2) +
    i323 a m n * (-(Real.sin θ ^ 2 + Real.cos θ ^ 2) / Real.sin θ ^ 2)

theorem hasDerivAt_gP (c : ℝ) (N N' N'' B B' B'' : ℝ → ℝ) (r : ℝ)
    (hN : HasDerivAt N (N' r) r) (hN' : HasDerivAt N' (N'' r) r)
    (hB : HasDerivAt B (B' r) r) (hB' : HasDerivAt B' (B'' r) r)
    (hN0 : N r ≠ 0) (hB0 : B r ≠ 0) (hr : r ≠ 0) (a m n : Fin 4) :
    HasDerivAt (gP c N N' B B' a m n) (gP' c N N' N'' B B' B'' a m n r) r := by
  have h1 : HasDerivAt (fun r => N' r / N r) (N'' r / N r - N' r ^ 2 / N r ^ 2) r := by
    have := hN'.div hN hN0
    convert this using 1
    field_simp
  have h2 : HasDerivAt (fun r => c ^ 2 * N r * N' r / B r ^ 2)
      (c ^ 2 * ((N' r ^ 2 + N r * N'' r) / B r ^ 2 - 2 * N r * N' r * B' r / B r ^ 3)) r := by
    have := (((hN.const_mul (c ^ 2)).mul hN').div (hB.fun_pow 2) (pow_ne_zero 2 hB0))
    convert this using 1
    simp only [Pi.mul_apply]
    field_simp
    ring
  have h3 : HasDerivAt (fun r => B' r / B r) (B'' r / B r - B' r ^ 2 / B r ^ 2) r := by
    have := hB'.div hB hB0
    convert this using 1
    field_simp
  have h4 : HasDerivAt (fun r => -(r / B r ^ 2)) (-(1 / B r ^ 2) + 2 * r * B' r / B r ^ 3) r := by
    have := ((hasDerivAt_id' r).div (hB.fun_pow 2) (pow_ne_zero 2 hB0)).neg
    convert this using 1
    field_simp
    ring
  have hinv : HasDerivAt (fun r : ℝ => r⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
  have h := (((((((((h1.const_mul (i01 a m n)).add (h2.const_mul (i100 a m n))).add
    (h3.const_mul (i111 a m n))).add (h4.const_mul (i122 a m n))).add
    (h4.const_mul (i133 a m n))).add (hinv.const_mul (i212 a m n))).add
    ((hasDerivAt_const r (1 : ℝ)).const_mul (i233 a m n))).add
    (hinv.const_mul (i313 a m n))).add ((hasDerivAt_const r (1 : ℝ)).const_mul (i323 a m n)))
  convert h using 1
  · funext x; simp [gP]
  · simp [gP']

theorem hasDerivAt_gQ (θ : ℝ) (hs : Real.sin θ ≠ 0) (a m n : Fin 4) :
    HasDerivAt (gQ a m n) (gQ' a m n θ) θ := by
  have h1 : HasDerivAt (fun θ => Real.sin θ ^ 2 - 1) (2 * Real.sin θ * Real.cos θ) θ := by
    have := ((Real.hasDerivAt_sin θ).pow 2).sub_const 1
    convert this using 1; ring
  have h2 : HasDerivAt (fun θ => -(Real.sin θ * Real.cos θ) - 1)
      (Real.sin θ ^ 2 - Real.cos θ ^ 2) θ := by
    have := (((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).neg).sub_const 1
    convert this using 1; ring
  have h3 : HasDerivAt (fun θ => Real.cos θ / Real.sin θ - 1)
      (-(Real.sin θ ^ 2 + Real.cos θ ^ 2) / Real.sin θ ^ 2) θ := by
    have := ((Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hs).sub_const 1
    convert this using 1; ring
  have h := ((((hasDerivAt_const θ (1 : ℝ)).add (h1.const_mul (i133 a m n))).add
    (h2.const_mul (i233 a m n))).add (h3.const_mul (i323 a m n)))
  convert h using 1
  · funext x; simp [gQ]
  · simp [gQ']

/-- The Christoffel symbols of the round still clocks and rulers, from PROOF-1's definition. -/
theorem christoffel_round (c : ℝ) (N N' B B' : ℝ → ℝ) (x : X4) (hc : c ≠ 0)
    (hN : HasDerivAt N (N' (x 1)) (x 1)) (hB : HasDerivAt B (B' (x 1)) (x 1))
    (hN0 : N (x 1) ≠ 0) (hB0 : B (x 1) ≠ 0) (hr : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (a m n : Fin 4) :
    christoffel (roundMetric c N B) x a m n = gP c N N' B B' a m n (x 1) * gQ a m n (x 2) := by
  unfold christoffel
  simp only [metricInv_round c N B x hc hN0 hB0 hr hs, pd_roundMetric c N N' B B' x hN hB,
    Matrix.diagonal_apply, Fin.sum_univ_four]
  fin_cases a <;> fin_cases m <;> fin_cases n <;>
    simp [gP, gQ, mP, mP', mQ, mQ', i01, i100, i111, i122, i133, i212, i233, i313,
      i323] <;> field_simp

/-- What is assumed of the clock `N` and the radial ruler `B` on `r > r₀ ≥ 0`: each has a first
and a second derivative, and neither is zero. Mathematics: the hypotheses under which the
curvature is defined. -/
structure RoundData (N N' N'' B B' B'' : ℝ → ℝ) (r₀ : ℝ) : Prop where
  nonneg : 0 ≤ r₀
  dN : ∀ r, r₀ < r → HasDerivAt N (N' r) r
  dN' : ∀ r, r₀ < r → HasDerivAt N' (N'' r) r
  dB : ∀ r, r₀ < r → HasDerivAt B (B' r) r
  dB' : ∀ r, r₀ < r → HasDerivAt B' (B'' r) r
  neN : ∀ r, r₀ < r → N r ≠ 0
  neB : ∀ r, r₀ < r → B r ≠ 0

theorem region_facts {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {x : X4} (hx : x ∈ region r₀) :
    r₀ < x 1 ∧ x 1 ≠ 0 ∧ Real.sin (x 2) ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := hx
  exact ⟨h1, (lt_of_le_of_lt hr₀ h1).ne', (Real.sin_pos_of_pos_of_lt_pi h2 h3).ne'⟩

theorem christoffel_round_region (c : ℝ) {N N' N'' B B' B'' : ℝ → ℝ} {r₀ : ℝ}
    (hD : RoundData N N' N'' B B' B'' r₀) (hc : c ≠ 0) (x : X4) (hx : x ∈ region r₀)
    (a m n : Fin 4) :
    christoffel (roundMetric c N B) x a m n = gP c N N' B B' a m n (x 1) * gQ a m n (x 2) := by
  obtain ⟨h1, hr, hs⟩ := region_facts hD.nonneg hx
  exact christoffel_round c N N' B B' x hc (hD.dN _ h1) (hD.dB _ h1) (hD.neN _ h1) (hD.neB _ h1)
    hr hs a m n

theorem pd_christoffel_round (c : ℝ) {N N' N'' B B' B'' : ℝ → ℝ} {r₀ : ℝ}
    (hD : RoundData N N' N'' B B' B'' r₀) (hc : c ≠ 0) (x : X4) (hx : x ∈ region r₀)
    (k a m n : Fin 4) :
    pd k (fun y => christoffel (roundMetric c N B) y a m n) x =
      (if k = 1 then gP' c N N' N'' B B' B'' a m n (x 1) * gQ a m n (x 2) else 0) +
        (if k = 2 then gP c N N' B B' a m n (x 1) * gQ' a m n (x 2) else 0) := by
  obtain ⟨h1, hr, hs⟩ := region_facts hD.nonneg hx
  have heq : (fun y => christoffel (roundMetric c N B) y a m n) =ᶠ[𝓝 x]
      fun y => gP c N N' B B' a m n (y 1) * gQ a m n (y 2) := by
    filter_upwards [(isOpen_region r₀).mem_nhds hx] with y hy
    exact christoffel_round_region c hD hc y hy a m n
  have h := pd_sep (hasDerivAt_gP c N N' N'' B B' B'' (x 1) (hD.dN _ h1) (hD.dN' _ h1)
    (hD.dB _ h1) (hD.dB' _ h1) (hD.neN _ h1) (hD.neB _ h1) hr a m n)
    (hasDerivAt_gQ (x 2) hs a m n) k
  unfold pd at h ⊢
  rw [heq.fderiv_eq]
  exact h

/-- The draft's curvatures (section 13, "One round body, line by line"), with `′ = d/dr` and the
held ruler `dℓ = B dr`: the curvature of the clock rate along the radius,
`C_r = (1/N) d²N/dℓ² = (N'' − N' B'/B)/(N B²)`; across the radius, `C_θ = N_r/(N r B²)`; the
curvature of space in a plane that holds the radius, `K_rθ = B_r/(r B³)`; in the plane of the
sphere, `K_θφ = (1 − 1/B²)/r²`. Definitions. -/
noncomputable def Cr (N N' N'' B B' : ℝ → ℝ) (r : ℝ) : ℝ :=
  (N'' r - N' r * B' r / B r) / (N r * B r ^ 2)
noncomputable def Cth (N N' B : ℝ → ℝ) (r : ℝ) : ℝ := N' r / (N r * r * B r ^ 2)
noncomputable def Krth (B B' : ℝ → ℝ) (r : ℝ) : ℝ := B' r / (r * B r ^ 3)
noncomputable def Kthph (B : ℝ → ℝ) (r : ℝ) : ℝ := (1 - 1 / B r ^ 2) / r ^ 2

/-- **OB-1.** The Ricci tensor of the round still clocks and rulers, from PROOF-1's standard
coordinate definitions, in the draft's curvatures: `R₀₀ = c²N²(C_r + 2C_θ)`,
`R₁₁ = B²(2K_rθ − C_r)`, `R₂₂ = r²(K_θr + K_θφ − C_θ)`, `R₃₃ = r² sin²θ (K_φr + K_φθ − C_φ)`,
and every other component zero. -/
theorem ricci_round (c : ℝ) {N N' N'' B B' B'' : ℝ → ℝ} {r₀ : ℝ}
    (hD : RoundData N N' N'' B B' B'' r₀) (hc : c ≠ 0) (x : X4) (hx : x ∈ region r₀)
    (μ ν : Fin 4) :
    ricci (roundMetric c N B) x μ ν =
      if μ = ν then
        ![c ^ 2 * N (x 1) ^ 2 * (Cr N N' N'' B B' (x 1) + 2 * Cth N N' B (x 1)),
          B (x 1) ^ 2 * (2 * Krth B B' (x 1) - Cr N N' N'' B B' (x 1)),
          x 1 ^ 2 * (Krth B B' (x 1) + Kthph B (x 1) - Cth N N' B (x 1)),
          x 1 ^ 2 * Real.sin (x 2) ^ 2 * (Krth B B' (x 1) + Kthph B (x 1) - Cth N N' B (x 1))] μ
      else 0 := by
  obtain ⟨h1, hr, hs⟩ := region_facts hD.nonneg hx
  have hN0 := hD.neN _ h1
  have hB0 := hD.neB _ h1
  have hpd := pd_christoffel_round c hD hc x hx
  have hch := christoffel_round_region c hD hc x hx
  unfold ricci riemann
  simp only [hpd, hch]
  fin_cases μ <;> fin_cases ν <;>
    simp [Fin.sum_univ_four, gP, gP', gQ, gQ', i01, i100, i111, i122, i133, i212, i233, i313,
      i323, Cr, Cth, Krth, Kthph] <;> (try field_simp) <;> (try ring_nf) <;>
    linear_combination (-(B (x 1) ^ 3 * N (x 1))) * Real.sin_sq_add_cos_sq (x 2)

/-! ## 2. The ruler, from the two integrals of f · dr (section 10, step 3; CS-A19) -/

/-- **OB-2.** Step 1: the work on the current mass. If a body's mass-energy `m` gains at each step
the share `k` of itself (`dm = m k ds`: gravity, or a force in empty space, does work on the mass
as it is at that moment, and `dm = dW/c²`), then `ln(m_b/m_a) = ∫_a^b k`. -/
theorem log_ratio_eq_integral (m k : ℝ → ℝ) (a b : ℝ)
    (hm : ∀ s ∈ Set.uIcc a b, HasDerivAt m (m s * k s) s)
    (hpos : ∀ s ∈ Set.uIcc a b, 0 < m s) (hk : ContinuousOn k (Set.uIcc a b)) :
    Real.log (m b / m a) = ∫ s in a..b, k s := by
  have hd : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun s => Real.log (m s)) (k s) s := by
    intro s hs
    have := (hm s hs).log (hpos s hs).ne'
    convert this using 1
    field_simp [(hpos s hs).ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hk.intervalIntegrable,
    Real.log_div (hpos b Set.right_mem_uIcc).ne' (hpos a Set.left_mem_uIcc).ne']

/-- **OB-3.** The two integrals of f · dr are equal: the fall toward the body and the push in empty
space, with the same work per unit of the current mass-energy at each step and the same start,
give the same mass ratio. -/
theorem same_work_same_ratio (m₁ m₂ k : ℝ → ℝ) (a b : ℝ)
    (h₁ : ∀ s ∈ Set.uIcc a b, HasDerivAt m₁ (m₁ s * k s) s)
    (h₂ : ∀ s ∈ Set.uIcc a b, HasDerivAt m₂ (m₂ s * k s) s)
    (hp₁ : ∀ s ∈ Set.uIcc a b, 0 < m₁ s) (hp₂ : ∀ s ∈ Set.uIcc a b, 0 < m₂ s)
    (hk : ContinuousOn k (Set.uIcc a b)) :
    m₁ b / m₁ a = m₂ b / m₂ a := by
  have e₁ := log_ratio_eq_integral m₁ k a b h₁ hp₁ hk
  have e₂ := log_ratio_eq_integral m₂ k a b h₂ hp₂ hk
  have q₁ : 0 < m₁ b / m₁ a := div_pos (hp₁ b Set.right_mem_uIcc) (hp₁ a Set.left_mem_uIcc)
  have q₂ : 0 < m₂ b / m₂ a := div_pos (hp₂ b Set.right_mem_uIcc) (hp₂ a Set.left_mem_uIcc)
  rw [← Real.exp_log q₁, ← Real.exp_log q₂, e₁, e₂]

/-- **OB-4.** Step 3, at each event (CS-A19): a body let go at rest at infinite distance has
the count `e = γ f = 1` (premise 3), so it passes the observer on a platform at `r` at `γ = 1/f`,
with `v² = c²(1 − f²)`; a push in empty space with the same f · dr gives the same `γ` (OB-3);
special relativity where the falling observer passes the observer on a platform, the falling
observer keeping A's ruler (premise 4), gives the platform's radial ruler `dℓ/dr = B = γ`.
So `B = 1/f`: `dℓ = dr/f`, and `N B = 1` with `N = f`. -/
theorem ruler_from_two_integrals (c : ℝ) (hc : 0 < c) (f γ v B : ℝ → ℝ) (r₀ : ℝ)
    (hf : ∀ r, r₀ < r → 0 < f r)
    (hcount : ∀ r, r₀ < r → γ r * f r = 1)
    (hγv : ∀ r, r₀ < r → γ r ^ 2 * (1 - v r ^ 2 / c ^ 2) = 1)
    (hSR : ∀ r, r₀ < r → B r = γ r) :
    ∀ r, r₀ < r → γ r = 1 / f r ∧ v r ^ 2 = c ^ 2 * (1 - f r ^ 2) ∧ B r = 1 / f r ∧
      f r * B r = 1 := by
  intro r hr
  have hfr := (hf r hr).ne'
  have hγ : γ r = 1 / f r := by field_simp; linarith [hcount r hr]
  have hv := hγv r hr
  rw [hγ] at hv
  have hc2 := (pow_pos hc 2).ne'
  refine ⟨hγ, ?_, by rw [hSR r hr, hγ], by rw [hSR r hr, hγ]; field_simp⟩
  field_simp at hv
  linarith

/-- **OB-5.** Premise 3's clock step `d ln f = g_hold dℓ/c²` on the held ruler `dℓ = B dr`, with
`B = 1/f` from OB-4, is PROOF-2's `ClockStep`: `df/dr = g_hold/c²`. -/
theorem clockStep_of_ruler (S : Setting) (f g B : ℝ → ℝ) (r₀ : ℝ)
    (hpos : ∀ r, r₀ < r → 0 < f r)
    (hlog : ∀ r, r₀ < r → HasDerivAt (fun x => Real.log (f x)) (g r / S.c ^ 2 * B r) r)
    (hB : ∀ r, r₀ < r → B r = 1 / f r) :
    ClockStep S f g r₀ := by
  apply clockStep_of_logStep S f g r₀ hpos
  intro r hr
  rw [← hB r hr]
  exact hlog r hr

/-! ## 3. The clock, through the update at every step -/

/-- **OB-0.** The inverse square in a frame's law, from premise 1 with no flux (PROOF-3's
`inverse_square_law`, the draft's CS-A21). Leave the dependence on distance open, `k`, with
`D(s) = ∫_s^∞ k`: if a round shell's term at `r` outside it is the same for every radius of the
shell (premise 1) and `s D(s) → 1` far away (Newton's law far away), then a law written as
`g_hold = G m k(r)` is the law `G m/r²` of PROOF-2's `LawOfGravity`. -/
theorem law_from_premise1 (S : Setting) (m g D k : ℝ → ℝ) (r₀ : ℝ) (hr₀ : 0 ≤ r₀)
    (hD : ContinuousOn D (Set.Ioi 0)) (hk : ∀ s, 0 < s → HasDerivAt D (-k s) s)
    (hshell : ∀ r a, 0 < a → a < r →
      (1 / 2) * ∫ θ in (0 : ℝ)..Real.pi, D (ringDist r a θ) * Real.sin θ = D r)
    (hfar : Tendsto (fun s => s * D s) atTop (𝓝 1))
    (hlaw : ∀ r, r₀ < r → g r = S.G * m r * k r) :
    LawOfGravity S m g r₀ := by
  intro r hr
  have hr0 : 0 < r := lt_of_le_of_lt hr₀ hr
  rw [hlaw r hr, inverse_square_law D k hD hk hshell hfar r hr0]
  ring

/-- **OB-6.** One body at rest, outside `L`: the clock, the ruler and the count each frame reads,
from the steps of section 10 with no field equation.

Inputs, at their labels: premise 3's count `γ f = 1` for a body let go at rest far away and its
clock step `d ln f = g_hold dℓ/c²`; special relativity at one place (`hγv`, `hSR`, with OB-3 for
the push); a frame's law of gravity holding a count `m` (its inverse square from premise 1,
PROOF-3's `inverse_square_law`); the update at every step (PROOF-3's `UpdatedEveryStep`: the
draft's section 11 and CS-P14, statement 1 applied to the count in the law); the clock at A's rate
far away; Newton's law far away (OBSERVED). Then outside `L`: `F = f² = 1 − L/r`, `dℓ = dr/f`,
`N B = 1`, and the count in the law is `𝓜_enc/f`, the count as the frame reads it. -/
theorem oneBody_clock (S : Setting) (f g m γ v B : ℝ → ℝ)
    (hpos : ∀ r, S.L < r → 0 < f r)
    (hcount : ∀ r, S.L < r → γ r * f r = 1)
    (hγv : ∀ r, S.L < r → γ r ^ 2 * (1 - v r ^ 2 / S.c ^ 2) = 1)
    (hSR : ∀ r, S.L < r → B r = γ r)
    (hlog : ∀ r, S.L < r → HasDerivAt (fun x => Real.log (f x)) (g r / S.c ^ 2 * B r) r)
    (hlaw : LawOfGravity S m g S.L) (hupd : UpdatedEveryStep S f g m S.L)
    (hfar : FarNormalized f) (hN : NewtonFarAway S g) :
    ∀ r, S.L < r → f r ^ 2 = 1 - S.L / r ∧ B r = 1 / f r ∧ f r * B r = 1 ∧
      m r = S.M / f r := by
  have hL := L_pos S
  have hrul := ruler_from_two_integrals S.c S.hc f γ v B S.L hpos hcount hγv hSR
  have hB : ∀ r, S.L < r → B r = 1 / f r := fun r hr => (hrul r hr).2.2.1
  have hstep := clockStep_of_ruler S f g B S.L hpos hlog hB
  have hcl := update_yields_countCloses S f g m S.L hL.le hpos hstep hupd hlaw hfar hN
  have hm := (countCloses_iff_law_holds_countRead S f m S.L (fun r hr => (hpos r hr).ne')).mp hcl
  have hlaw' : LawOfGravity S (countRead S f) g S.L := by
    intro r hr; rw [hlaw r hr, hm r hr]
  have hF := (function_clock S).2 f g hpos hstep hlaw' hfar
  intro r hr
  exact ⟨hF r hr, hB r hr, (hrul r hr).2.2.2, hm r hr⟩

/-- **OB-7.** For the law holding `𝓜_enc/fⁿ`, every `n`: the update at every step forces `n = 1`
wherever a frame needs a force (PROOF-3's `update_power_forces_one`), and then
`F = f² = 1 − L/r` (PROOF-3's `power_law_clock` at `n = 1`). For every `n` the same steps give
`f^{n+1} = 1 − (n+1)L/(2r)` (`power_law_clock`). -/
theorem oneBody_power_update (S : Setting) (n : ℕ) (f g : ℝ → ℝ)
    (hpos : ∀ r, S.L < r → 0 < f r) (hstep : ClockStep S f g S.L)
    (hlaw : LawOfGravity S (fun r => S.M / f r ^ n) g S.L)
    (hupd : UpdatedEveryStep S f g (fun r => S.M / f r ^ n) S.L)
    (hfar : FarNormalized f) (hg : ∃ r, S.L < r ∧ g r ≠ 0) :
    n = 1 ∧ (∀ r, S.L < r → f r ^ (n + 1) = 1 - ((n : ℝ) + 1) * S.L / (2 * r)) ∧
      ∀ r, S.L < r → f r ^ 2 = 1 - S.L / r := by
  have hL := L_pos S
  have hn := update_power_forces_one S n f g S.L hpos hstep hupd hg
  have hpow := power_law_clock S n S.L hL.le f g hpos hstep hlaw hfar
  refine ⟨hn, hpow, ?_⟩
  intro r hr
  have h := hpow r hr
  subst hn
  have hr0 : r ≠ 0 := (hL.trans hr).ne'
  rw [h]
  field_simp
  ring

/-- **OB-8.** `L = 2G𝓜_enc/c²` is fixed by the count that Newton's law far away reads: if the
clock step holds and `f² = 1 − L'/r` outside `r₀`, with Newton's law far away for the count
`𝓜_enc`, then `L' = 2G𝓜_enc/c²`. -/
theorem L_fixed_by_newton_far (S : Setting) (f g : ℝ → ℝ) (r₀ L' : ℝ) (hr₀ : 0 ≤ r₀)
    (hpos : ∀ r, r₀ < r → 0 < f r) (hstep : ClockStep S f g r₀)
    (hF : ∀ r, r₀ < r → f r ^ 2 = 1 - L' / r) (hfar : FarNormalized f)
    (hN : NewtonFarAway S g) : L' = S.L := by
  have hc := S.hc.ne'
  -- `g r² = c² L'/(2 f)` outside `r₀`
  have hg : ∀ r, r₀ < r → g r * r ^ 2 = S.c ^ 2 * L' / (2 * f r) := by
    intro r hr
    have hr0 : r ≠ 0 := (lt_of_le_of_lt hr₀ hr).ne'
    have hfr := (hpos r hr).ne'
    have hd1 : HasDerivAt (fun x => f x ^ 2) (2 * f r * (g r / S.c ^ 2)) r := by
      have := (hstep r hr).pow 2
      convert this using 1
      ring
    have hev : (fun x => f x ^ 2) =ᶠ[𝓝 r] fun x => 1 - L' / x := by
      filter_upwards [Ioi_mem_nhds hr] with x hx using hF x hx
    have hd2 := (hasDerivAt_one_sub_div L' r hr0).congr_of_eventuallyEq hev
    have heq := hd1.unique hd2
    field_simp at heq ⊢
    linarith
  have hlim : Tendsto (fun r => g r * r ^ 2) atTop (𝓝 (S.c ^ 2 * L' / (2 * 1))) := by
    have h := (tendsto_const_nhds (x := S.c ^ 2 * L')).div (hfar.const_mul 2) (by norm_num)
    refine (tendsto_congr' ?_).mp h
    filter_upwards [eventually_gt_atTop r₀] with r hr
    rw [hg r hr]
    rfl
  have huniq := tendsto_nhds_unique hlim hN
  unfold Setting.L
  field_simp at huniq ⊢
  linarith

/-! ## 4. `R_μν = 0`, as a result -/

/-- The derivatives of the f · dr clock `N = √(1 − L/r)` and of its ruler `B = 1/N`, outside
`L`. -/
noncomputable def fdrN' (S : Setting) (r : ℝ) : ℝ := S.L / (2 * r ^ 2 * fdrClock S r)
noncomputable def fdrN'' (S : Setting) (r : ℝ) : ℝ :=
  -(S.L / (r ^ 3 * fdrClock S r)) - S.L ^ 2 / (4 * r ^ 4 * fdrClock S r ^ 3)
noncomputable def fdrB (S : Setting) (r : ℝ) : ℝ := 1 / fdrClock S r
noncomputable def fdrB' (S : Setting) (r : ℝ) : ℝ := -(S.L / (2 * r ^ 2 * fdrClock S r ^ 3))
noncomputable def fdrB'' (S : Setting) (r : ℝ) : ℝ :=
  S.L / (r ^ 3 * fdrClock S r ^ 3) + 3 * S.L ^ 2 / (4 * r ^ 4 * fdrClock S r ^ 5)

theorem fdrClock_pos (S : Setting) (r : ℝ) (hr : S.L < r) : 0 < fdrClock S r := by
  have hr0 : 0 < r := (L_pos S).trans hr
  exact Real.sqrt_pos.mpr (by rw [sub_pos, div_lt_one hr0]; exact hr)

theorem fdrClock_sq (S : Setting) (r : ℝ) (hr : S.L < r) : fdrClock S r ^ 2 = 1 - S.L / r := by
  have hr0 : 0 < r := (L_pos S).trans hr
  exact Real.sq_sqrt (by rw [sub_nonneg, div_le_one hr0]; exact hr.le)

theorem hasDerivAt_fdrN (S : Setting) (r : ℝ) (hr : S.L < r) :
    HasDerivAt (fdrClock S) (fdrN' S r) r := by
  have h := hasDerivAt_fdrClock S r hr
  have hr0 : r ≠ 0 := ((L_pos S).trans hr).ne'
  convert h using 1
  unfold fdrN' fdrClock
  field_simp

theorem hasDerivAt_fdrN' (S : Setting) (r : ℝ) (hr : S.L < r) :
    HasDerivAt (fdrN' S) (fdrN'' S r) r := by
  have hr0 : r ≠ 0 := ((L_pos S).trans hr).ne'
  have hN := fdrClock_pos S r hr
  have hd : HasDerivAt (fun x => 2 * x ^ 2 * fdrClock S x)
      (2 * (2 * r) * fdrClock S r + 2 * r ^ 2 * fdrN' S r) r := by
    have := ((hasDerivAt_pow 2 r).const_mul 2).mul (hasDerivAt_fdrN S r hr)
    convert this using 1
    norm_num
  have h := (hasDerivAt_const r S.L).div hd (by positivity)
  convert h using 1
  · funext x; simp [fdrN']
  · unfold fdrN''
    unfold fdrN'
    field_simp
    ring

theorem hasDerivAt_fdrB (S : Setting) (r : ℝ) (hr : S.L < r) :
    HasDerivAt (fdrB S) (fdrB' S r) r := by
  have hN := fdrClock_pos S r hr
  have h := (hasDerivAt_fdrN S r hr).inv hN.ne'
  convert h using 1
  · funext x; simp [fdrB]
  · unfold fdrB' fdrN'
    have hr0 : r ≠ 0 := ((L_pos S).trans hr).ne'
    field_simp

theorem hasDerivAt_fdrB' (S : Setting) (r : ℝ) (hr : S.L < r) :
    HasDerivAt (fdrB' S) (fdrB'' S r) r := by
  have hr0 : r ≠ 0 := ((L_pos S).trans hr).ne'
  have hN := fdrClock_pos S r hr
  have hd : HasDerivAt (fun x => 2 * x ^ 2 * fdrClock S x ^ 3)
      (2 * (2 * r) * fdrClock S r ^ 3 + 2 * r ^ 2 * (3 * fdrClock S r ^ 2 * fdrN' S r)) r := by
    have := ((hasDerivAt_pow 2 r).const_mul 2).mul ((hasDerivAt_fdrN S r hr).fun_pow 3)
    convert this using 1
    norm_num
  have h := ((hasDerivAt_const r S.L).div hd (by positivity)).neg
  convert h using 1
  · funext x; simp [fdrB']
  · unfold fdrB''
    unfold fdrN'
    field_simp
    ring

theorem fdr_roundData (S : Setting) :
    RoundData (fdrClock S) (fdrN' S) (fdrN'' S) (fdrB S) (fdrB' S) (fdrB'' S) S.L where
  nonneg := (L_pos S).le
  dN := fun r hr => hasDerivAt_fdrN S r hr
  dN' := fun r hr => hasDerivAt_fdrN' S r hr
  dB := fun r hr => hasDerivAt_fdrB S r hr
  dB' := fun r hr => hasDerivAt_fdrB' S r hr
  neN := fun r hr => (fdrClock_pos S r hr).ne'
  neB := fun r hr => by unfold fdrB; exact one_div_ne_zero (fdrClock_pos S r hr).ne'

/-- **OB-9.** The four parts of the curvature of the f · dr clocks and rulers, in the draft's own
variables (section 10, step 6): `C_r = −L/r³`, `C_θ = +L/(2r³)`, `K_rθ = −L/(2r³)`,
`K_θφ = +L/r³`. -/
theorem fdr_curvatures (S : Setting) (r : ℝ) (hr : S.L < r) :
    Cr (fdrClock S) (fdrN' S) (fdrN'' S) (fdrB S) (fdrB' S) r = -S.L / r ^ 3 ∧
    Cth (fdrClock S) (fdrN' S) (fdrB S) r = S.L / (2 * r ^ 3) ∧
    Krth (fdrB S) (fdrB' S) r = -S.L / (2 * r ^ 3) ∧
    Kthph (fdrB S) r = S.L / r ^ 3 := by
  have hr0 : r ≠ 0 := ((L_pos S).trans hr).ne'
  have hN := (fdrClock_pos S r hr).ne'
  have hsq := fdrClock_sq S r hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Cr fdrN'' fdrN' fdrB' fdrB
    field_simp
    ring
  · unfold Cth fdrN' fdrB
    field_simp
  · unfold Krth fdrB' fdrB
    field_simp
  · unfold Kthph fdrB
    rw [one_div_pow, one_div_one_div, hsq]
    field_simp
    ring

/-- **OB-10.** `R_μν = 0` as a result: around one point mass, outside `L`, the clocks and rulers of
f · dr (`N = f = √(1 − L/r)`, `B = 1/f`) have every component of the Ricci tensor zero, computed
from PROOF-1's standard definitions. No field equation was used to obtain them. -/
theorem fdr_ricci_zero (S : Setting) (x : X4) (hx : x ∈ region S.L) (μ ν : Fin 4) :
    ricci (roundMetric S.c (fdrClock S) (fdrB S)) x μ ν = 0 := by
  rw [ricci_round S.c (fdr_roundData S) S.hc.ne' x hx μ ν]
  obtain ⟨h1, _, _⟩ := region_facts (L_pos S).le hx
  obtain ⟨e1, e2, e3, e4⟩ := fdr_curvatures S (x 1) h1
  have z1 : -S.L / x 1 ^ 3 + 2 * (S.L / (2 * x 1 ^ 3)) = 0 := by ring
  have z2 : 2 * (-S.L / (2 * x 1 ^ 3)) - -S.L / x 1 ^ 3 = 0 := by ring
  have z3 : -S.L / (2 * x 1 ^ 3) + S.L / x 1 ^ 3 - S.L / (2 * x 1 ^ 3) = 0 := by ring
  rw [e1, e2, e3, e4, z1, z2, z3]
  split_ifs with h
  · subst h
    fin_cases μ <;> simp
  · rfl

/-- The derived clock is the f · dr clock: a positive `f` with `f² = 1 − L/r` is `√(1 − L/r)`. -/
theorem derived_clock_eq (S : Setting) (f : ℝ → ℝ) (r : ℝ) (hr : S.L < r) (hf : 0 < f r)
    (hF : f r ^ 2 = 1 - S.L / r) : f r = fdrClock S r := by
  unfold fdrClock
  rw [← hF, Real.sqrt_sq hf.le]

/-- **OB-11.** The clocks and rulers that OB-6 derives satisfy `R_μν = 0`: on `r > L` they are
`N = √(1 − L/r)` and `B = 1/N`, whose Ricci tensor vanishes (OB-10). -/
theorem oneBody_ricci_zero (S : Setting) (f g m γ v B : ℝ → ℝ)
    (hpos : ∀ r, S.L < r → 0 < f r)
    (hcount : ∀ r, S.L < r → γ r * f r = 1)
    (hγv : ∀ r, S.L < r → γ r ^ 2 * (1 - v r ^ 2 / S.c ^ 2) = 1)
    (hSR : ∀ r, S.L < r → B r = γ r)
    (hlog : ∀ r, S.L < r → HasDerivAt (fun x => Real.log (f x)) (g r / S.c ^ 2 * B r) r)
    (hlaw : LawOfGravity S m g S.L) (hupd : UpdatedEveryStep S f g m S.L)
    (hfar : FarNormalized f) (hN : NewtonFarAway S g) :
    (∀ r, S.L < r → f r = fdrClock S r ∧ B r = fdrB S r) ∧
      ∀ x ∈ region S.L, ∀ μ ν, ricci (roundMetric S.c (fdrClock S) (fdrB S)) x μ ν = 0 := by
  have h := oneBody_clock S f g m γ v B hpos hcount hγv hSR hlog hlaw hupd hfar hN
  refine ⟨fun r hr => ?_, fun x hx μ ν => fdr_ricci_zero S x hx μ ν⟩
  have hfe := derived_clock_eq S f r hr (hpos r hr) (h r hr).1
  refine ⟨hfe, ?_⟩
  rw [(h r hr).2.1, hfe]
  rfl

/-! ## 5. Every clock with the ruler `B = 1/f`: what holds for every power `n` -/

/-- The ruler `B = 1/f` of OB-4, with its derivatives. -/
noncomputable def rulerOf (f : ℝ → ℝ) (r : ℝ) : ℝ := 1 / f r
noncomputable def rulerOf' (f f' : ℝ → ℝ) (r : ℝ) : ℝ := -(f' r / f r ^ 2)
noncomputable def rulerOf'' (f f' f'' : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(f'' r / f r ^ 2) + 2 * f' r ^ 2 / f r ^ 3

theorem roundData_ruler (f f' f'' : ℝ → ℝ) (r₀ : ℝ) (hr₀ : 0 ≤ r₀)
    (hf : ∀ r, r₀ < r → HasDerivAt f (f' r) r) (hf' : ∀ r, r₀ < r → HasDerivAt f' (f'' r) r)
    (hpos : ∀ r, r₀ < r → 0 < f r) :
    RoundData f f' f'' (rulerOf f) (rulerOf' f f') (rulerOf'' f f' f'') r₀ where
  nonneg := hr₀
  dN := hf
  dN' := hf'
  dB := fun r hr => by
    have h := (hf r hr).inv (hpos r hr).ne'
    convert h using 1
    · funext x; simp [rulerOf]
    · simp [rulerOf']; ring
  dB' := fun r hr => by
    have hfr := (hpos r hr).ne'
    have h := ((hf' r hr).div ((hf r hr).fun_pow 2) (pow_ne_zero 2 hfr)).neg
    convert h using 1
    · funext y; simp [rulerOf']
    · unfold rulerOf''
      field_simp
      ring
  neN := fun r hr => (hpos r hr).ne'
  neB := fun r hr => by unfold rulerOf; exact one_div_ne_zero (hpos r hr).ne'

/-- **OB-12.** For every clock `f` with the ruler `B = 1/f` (OB-4, which holds whatever the law of
gravity), in `F = f²`: `R₀₀ = c² F (F''/2 + F'/r)`, `R₁₁ = −(F''/2 + F'/r)/F`,
`R₂₂ = 1 − F − r F'`, `R₃₃ = sin²θ (1 − F − r F')`, written with `F' = 2ff'` and
`F'' = 2(f'² + f f'')`. -/
theorem ricci_ruler_one (c : ℝ) (hc : c ≠ 0) (f f' f'' : ℝ → ℝ) (r₀ : ℝ) (hr₀ : 0 ≤ r₀)
    (hf : ∀ r, r₀ < r → HasDerivAt f (f' r) r) (hf' : ∀ r, r₀ < r → HasDerivAt f' (f'' r) r)
    (hpos : ∀ r, r₀ < r → 0 < f r) (x : X4) (hx : x ∈ region r₀) (μ ν : Fin 4) :
    ricci (roundMetric c f (rulerOf f)) x μ ν =
      if μ = ν then
        ![c ^ 2 * f (x 1) ^ 2 * ((f' (x 1) ^ 2 + f (x 1) * f'' (x 1)) +
            2 * f (x 1) * f' (x 1) / x 1),
          -((f' (x 1) ^ 2 + f (x 1) * f'' (x 1)) + 2 * f (x 1) * f' (x 1) / x 1) / f (x 1) ^ 2,
          1 - f (x 1) ^ 2 - x 1 * (2 * f (x 1) * f' (x 1)),
          Real.sin (x 2) ^ 2 * (1 - f (x 1) ^ 2 - x 1 * (2 * f (x 1) * f' (x 1)))] μ
      else 0 := by
  have hD := roundData_ruler f f' f'' r₀ hr₀ hf hf' hpos
  rw [ricci_round c hD hc x hx μ ν]
  obtain ⟨h1, hr, _⟩ := region_facts hr₀ hx
  have hfr := (hpos _ h1).ne'
  have z1 : Cr f f' f'' (rulerOf f) (rulerOf' f f') (x 1) + 2 * Cth f f' (rulerOf f) (x 1) =
      (f' (x 1) ^ 2 + f (x 1) * f'' (x 1)) + 2 * f (x 1) * f' (x 1) / x 1 := by
    simp only [Cr, Cth, rulerOf, rulerOf']
    field_simp
    ring
  have z2 : rulerOf f (x 1) ^ 2 * (2 * Krth (rulerOf f) (rulerOf' f f') (x 1) -
      Cr f f' f'' (rulerOf f) (rulerOf' f f') (x 1)) =
      -((f' (x 1) ^ 2 + f (x 1) * f'' (x 1)) + 2 * f (x 1) * f' (x 1) / x 1) / f (x 1) ^ 2 := by
    simp only [Cr, Krth, rulerOf, rulerOf']
    field_simp
    ring
  have z3 : Krth (rulerOf f) (rulerOf' f f') (x 1) + Kthph (rulerOf f) (x 1) -
      Cth f f' (rulerOf f) (x 1) =
      (1 - f (x 1) ^ 2 - x 1 * (2 * f (x 1) * f' (x 1))) / x 1 ^ 2 := by
    simp only [Krth, Kthph, Cth, rulerOf, rulerOf']
    field_simp
    ring
  have z3' : x 1 ^ 2 * ((1 - f (x 1) ^ 2 - x 1 * (2 * f (x 1) * f' (x 1))) / x 1 ^ 2) =
      1 - f (x 1) ^ 2 - x 1 * (2 * f (x 1) * f' (x 1)) := by
    field_simp
  have z4 : x 1 ^ 2 * Real.sin (x 2) ^ 2 *
      ((1 - f (x 1) ^ 2 - x 1 * (2 * f (x 1) * f' (x 1))) / x 1 ^ 2) =
      Real.sin (x 2) ^ 2 * (1 - f (x 1) ^ 2 - x 1 * (2 * f (x 1) * f' (x 1))) := by
    field_simp
  rw [z1, z2, z3, z3', z4]

/-- The clock's derivative `f' = g_hold/c² = G𝓜_enc/(c² fⁿ r²)` when the frame's law holds
`𝓜_enc/fⁿ`, and its derivative. -/
noncomputable def powF1 (S : Setting) (n : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  S.G * S.M / (S.c ^ 2 * (f r ^ n * r ^ 2))
noncomputable def powF2 (S : Setting) (n : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(S.G * S.M / S.c ^ 2) *
    ((n : ℝ) * f r ^ n / f r * powF1 S n f r * r ^ 2 + f r ^ n * (2 * r)) / (f r ^ n * r ^ 2) ^ 2

theorem natCast_mul_pow_pred (n : ℕ) (y : ℝ) (hy : y ≠ 0) :
    (n : ℝ) * y ^ (n - 1) = (n : ℝ) * y ^ n / y := by
  rcases n with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    field_simp

theorem hasDerivAt_powF1 (S : Setting) (n : ℕ) (f : ℝ → ℝ) (r : ℝ) (hr : r ≠ 0)
    (hf : HasDerivAt f (powF1 S n f r) r) (hf0 : f r ≠ 0) :
    HasDerivAt (powF1 S n f) (powF2 S n f r) r := by
  have hc := S.hc.ne'
  have hd : HasDerivAt (fun x => f x ^ n * x ^ 2)
      ((n : ℝ) * f r ^ (n - 1) * powF1 S n f r * r ^ 2 + f r ^ n * (2 * r)) r := by
    have := (hf.pow n).mul (hasDerivAt_pow 2 r)
    convert this using 1
    simp
  have h := ((hasDerivAt_const r (S.G * S.M / S.c ^ 2)).div hd
    (mul_ne_zero (pow_ne_zero n hf0) (pow_ne_zero 2 hr)))
  convert h using 1
  · funext x; simp only [Pi.div_apply]; unfold powF1; rw [div_div]
  · unfold powF2
    rw [natCast_mul_pow_pred n (f r) hf0]
    field_simp
    ring

/-- **OB-13.** What holds for every power `n` (msg_811). For the law holding `𝓜_enc/fⁿ`, the clock
step and the ruler `B = 1/f` of OB-4, the time-time Ricci component of the clock and ruler that
the steps give is `R₀₀ = (1 − n) c² (G𝓜_enc/c²)² f² /(f²ⁿ r⁴)`. It vanishes exactly when `n = 1`:
general relativity's `R₀₀ = 0` in empty space (comparison side) holds for the law with the count
the frame reads and for no other power. -/
theorem ricci00_every_power (S : Setting) (n : ℕ) (f g : ℝ → ℝ) (r₀ : ℝ) (hr₀ : 0 ≤ r₀)
    (hpos : ∀ r, r₀ < r → 0 < f r) (hstep : ClockStep S f g r₀)
    (hlaw : LawOfGravity S (fun r => S.M / f r ^ n) g r₀) (x : X4) (hx : x ∈ region r₀) :
    ricci (roundMetric S.c f (rulerOf f)) x 0 0 =
        (1 - (n : ℝ)) * S.c ^ 2 * (S.G * S.M / S.c ^ 2) ^ 2 * f (x 1) ^ 2 /
          ((f (x 1) ^ n) ^ 2 * x 1 ^ 4) ∧
      (ricci (roundMetric S.c f (rulerOf f)) x 0 0 = 0 ↔ n = 1) := by
  have hc := S.hc.ne'
  have hf : ∀ r, r₀ < r → HasDerivAt f (powF1 S n f r) r := by
    intro r hr
    have h := hstep r hr
    rw [hlaw r hr] at h
    convert h using 1
    unfold powF1
    have := (hpos r hr).ne'
    have hr0 : r ≠ 0 := (lt_of_le_of_lt hr₀ hr).ne'
    field_simp
  have hf' : ∀ r, r₀ < r → HasDerivAt (powF1 S n f) (powF2 S n f r) r := fun r hr =>
    hasDerivAt_powF1 S n f r (lt_of_le_of_lt hr₀ hr).ne' (hf r hr) (hpos r hr).ne'
  have hR := ricci_ruler_one S.c hc f (powF1 S n f) (powF2 S n f) r₀ hr₀ hf hf' hpos x hx 0 0
  obtain ⟨h1, hr, _⟩ := region_facts hr₀ hx
  have hfx := (hpos _ h1).ne'
  have hval : ricci (roundMetric S.c f (rulerOf f)) x 0 0 =
      (1 - (n : ℝ)) * S.c ^ 2 * (S.G * S.M / S.c ^ 2) ^ 2 * f (x 1) ^ 2 /
        ((f (x 1) ^ n) ^ 2 * x 1 ^ 4) := by
    rw [hR]
    simp only [ite_true, Matrix.cons_val_zero]
    unfold powF2 powF1
    field_simp
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  have hG := S.hG
  have hM := S.hM
  have hpos' : 0 < S.c ^ 2 * (S.G * S.M / S.c ^ 2) ^ 2 * f (x 1) ^ 2 /
      ((f (x 1) ^ n) ^ 2 * x 1 ^ 4) := by
    have : 0 < f (x 1) ^ n := pow_pos (hpos _ h1) n
    positivity
  constructor
  · intro h
    have h2 : (1 - (n : ℝ)) * (S.c ^ 2 * (S.G * S.M / S.c ^ 2) ^ 2 * f (x 1) ^ 2 /
        ((f (x 1) ^ n) ^ 2 * x 1 ^ 4)) = 0 := by rw [← h]; ring
    rcases mul_eq_zero.mp h2 with h3 | h3
    · have : (n : ℝ) = 1 := by linarith
      exact_mod_cast this
    · linarith
  · intro hn
    subst hn
    simp

/-! ## Axioms -/

#print axioms pd_of_hasFDerivAt
#print axioms pd_sep
#print axioms roundMetric_sep
#print axioms hasDerivAt_mP
#print axioms hasDerivAt_mQ
#print axioms isOpen_region
#print axioms pd_roundMetric
#print axioms metricInv_round
#print axioms hasDerivAt_gP
#print axioms hasDerivAt_gQ
#print axioms christoffel_round
#print axioms region_facts
#print axioms christoffel_round_region
#print axioms pd_christoffel_round
#print axioms ricci_round
#print axioms log_ratio_eq_integral
#print axioms same_work_same_ratio
#print axioms ruler_from_two_integrals
#print axioms clockStep_of_ruler
#print axioms law_from_premise1
#print axioms oneBody_clock
#print axioms oneBody_power_update
#print axioms L_fixed_by_newton_far
#print axioms fdrClock_pos
#print axioms fdrClock_sq
#print axioms hasDerivAt_fdrN
#print axioms hasDerivAt_fdrN'
#print axioms hasDerivAt_fdrB
#print axioms hasDerivAt_fdrB'
#print axioms fdr_roundData
#print axioms fdr_curvatures
#print axioms fdr_ricci_zero
#print axioms derived_clock_eq
#print axioms oneBody_ricci_zero
#print axioms roundData_ruler
#print axioms ricci_ruler_one
#print axioms natCast_mul_pow_pred
#print axioms hasDerivAt_powF1
#print axioms ricci00_every_power

end Proofs.FieldEquations
