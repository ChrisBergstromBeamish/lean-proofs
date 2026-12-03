import Mathlib
import Proofs.ConservationDoesNotImplyEinstein
import Proofs.FieldEquations.OneBody
import Proofs.FieldEquations.CurvatureForm
import Proofs.FieldEquations.SeveralBodies
import Proofs.EinsteinCorrected
import Proofs.HiddenStaticConstant.Basic
import Proofs.HiddenStaticConstant.Schwarzschild
import Proofs.HiddenStaticConstant.CountFromConservation
import Proofs.HiddenStaticConstant.Damage

/-!
# GRC: general relativity's definition of conservation is incomplete, and it holds where the conservation laws are violated

Module `Proofs.GRConservation`. Imports Mathlib, PROOF-1's
`Proofs.ConservationDoesNotImplyEinstein`, FIELD-1's `OneBody`, `CurvatureForm` and
`SeveralBodies`, `Proofs.EinsteinCorrected`, and PROOF-2's and PROOF-3's `Basic`, `Schwarzschild`,
`CountFromConservation` and `Damage`.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The author (1 December 2026), word for word (HINTS):
* msg_975: "If you recall, when we did the previous proof, GR obeys conservation laws as GR
  defines them, but GR's definition is wrong. I think we need to make that an explicit proof (GR's
  definition of conservation laws is incorrect)? Let's make this an explicit proof. GR's
  definition of conservation laws is incorrect"
* msg_976: "In or AXIOM, we'll define conservation laws properly so that it's clear that GR's
  version of conservation laws is incomplete and violates them. Then, we'll put a top level
  premise that "GR's version of conservation laws is incorrect". I think this is the best way to
  prevent drift."

## The two definitions

* The documents' conservation (axiom A3): the complete count, every energy with the potential
  energies each once, read by each frame in its own units and converted to A's units by the clock
  rate there (statement 1, `toA`), is the one count at every place (D8, `CountCloses`); and the
  forces at one moment add up to zero (T6.5).
* General relativity's (comparison side, IMPORT): `∇_μ T^μν = 0`, with `T` read from the metric
  by Einstein's equations `G = κT` (`GRConserves`, `grSource`); one metric and one clock for every
  observer; gravity's own energy with no place or density (no entry in `T`).

## Contents

1. The round still metric in signed form, `ds² = −c²a dt² + b dr² + r²dΩ²` (`a = N²`, `b = B²`
   for a real clock and ruler; `a, b < 0` carries the continued form inside `L`): its Christoffel
   symbols, Ricci tensor, Einstein tensor and raised Einstein tensor, from PROOF-1's definitions.
2. GRC-1: `covDiv_einsteinUp_still`, `gr_conservation_holds_identically_still`,
   `gr_conservation_holds_identically`, `mixedEinstein_round` (the task's components, through OB-1
   and CF-2), `radial_divergence_identity`.
3. GRC-2: `gr_conservation_passes_where_count_breaks`, `gr_conservation_does_not_close_count`.
4. The continued form inside `L`: `continued_source_zero`.
5. GRC-4 (after msg_979; the statement of the test is this module's, not the author's): `closed_surface_test_passes_without_count`.
6. GRC-3, the headline: `gr_definition_of_conservation_incorrect`.

General relativity's equations are premises of no result here. They appear only as the comparison
(`GRConserves`, `grSource`, `GRConservationClosesCount`, the second test of section 9), stated and
never assumed.
-/

open Filter Topology

namespace Proofs.GRConservation

open Proofs.KnownFalse
open Proofs.KnownFalse.HiddenStaticConstant
open Proofs.FieldEquations

/-! ## 1. Round still clocks and rulers in signed form -/

/-- The round still metric in signed form, `ds² = −c² a(r) dt² + b(r) dr² + r² dθ² +
r² sin²θ dφ²`. With a real clock `N` and a real radial ruler `B`, `a = N²` and `b = B²`
(`roundMetric_eq_stillMetric`); the signed form also carries Schwarzschild's form continued
inside `L`, where `a < 0` and `b < 0`. A definition. -/
noncomputable def stillMetric (c : ℝ) (a b : ℝ → ℝ) : X4 → Matrix (Fin 4) (Fin 4) ℝ :=
  fun x => Matrix.diagonal
    ![-(c ^ 2 * a (x 1)), b (x 1), x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2]

theorem roundMetric_eq_stillMetric (c : ℝ) (N B : ℝ → ℝ) :
    roundMetric c N B = stillMetric c (fun r => N r ^ 2) (fun r => B r ^ 2) := rfl

/-- The metric's factor in `r`, and its derivative. -/
noncomputable def sP (c : ℝ) (a b : ℝ → ℝ) (i n : Fin 4) (r : ℝ) : ℝ :=
  if i = n then ![-(c ^ 2 * a r), b r, r ^ 2, r ^ 2] i else 0

noncomputable def sP' (c : ℝ) (a' b' : ℝ → ℝ) (i n : Fin 4) (r : ℝ) : ℝ :=
  if i = n then ![-(c ^ 2 * a' r), b' r, 2 * r, 2 * r] i else 0

theorem stillMetric_sep (c : ℝ) (a b : ℝ → ℝ) (y : X4) (i n : Fin 4) :
    stillMetric c a b y i n = sP c a b i n (y 1) * mQ i n (y 2) := by
  unfold stillMetric sP mQ
  rw [Matrix.diagonal_apply]
  fin_cases i <;> fin_cases n <;> simp

theorem hasDerivAt_sP (c : ℝ) (a a' b b' : ℝ → ℝ) (r : ℝ) (ha : HasDerivAt a (a' r) r)
    (hb : HasDerivAt b (b' r) r) (i n : Fin 4) :
    HasDerivAt (sP c a b i n) (sP' c a' b' i n r) r := by
  unfold sP sP'
  by_cases h : i = n
  · subst h
    fin_cases i
    · simp only [ite_true]
      refine ((ha.const_mul (c ^ 2)).neg).congr_deriv ?_
      simp
    · simp only [ite_true]
      simpa using hb
    · simpa using hasDerivAt_pow 2 r
    · simpa using hasDerivAt_pow 2 r
  · simp only [h, ite_false]
    exact hasDerivAt_const _ _

theorem pd_stillMetric (c : ℝ) (a a' b b' : ℝ → ℝ) (x : X4)
    (ha : HasDerivAt a (a' (x 1)) (x 1)) (hb : HasDerivAt b (b' (x 1)) (x 1)) (μ i n : Fin 4) :
    pd μ (fun y => stillMetric c a b y i n) x =
      (if μ = 1 then sP' c a' b' i n (x 1) * mQ i n (x 2) else 0) +
        (if μ = 2 then sP c a b i n (x 1) * mQ' i n (x 2) else 0) := by
  rw [show (fun y => stillMetric c a b y i n) = fun y => sP c a b i n (y 1) * mQ i n (y 2) from
    funext fun y => stillMetric_sep c a b y i n]
  exact pd_sep (hasDerivAt_sP c a a' b b' (x 1) ha hb i n) (hasDerivAt_mQ (x 2) i n) μ

theorem metricInv_still (c : ℝ) (a b : ℝ → ℝ) (x : X4) (hc : c ≠ 0) (ha : a (x 1) ≠ 0)
    (hb : b (x 1) ≠ 0) (hr : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    metricInv (stillMetric c a b) x = Matrix.diagonal
      ![(-(c ^ 2 * a (x 1)))⁻¹, (b (x 1))⁻¹, (x 1 ^ 2)⁻¹,
        (x 1 ^ 2 * Real.sin (x 2) ^ 2)⁻¹] := by
  unfold metricInv stillMetric
  apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp <;> field_simp

/-- The Christoffel symbols' factor in `r`: `Γ⁰₀₁ = a'/(2a)`, `Γ¹₀₀ = c² a'/(2b)`,
`Γ¹₁₁ = b'/(2b)`, `Γ¹₂₂ = −r/b`, `Γ¹₃₃ = −r sin²θ/b`, `Γ²₁₂ = Γ³₁₃ = 1/r`,
`Γ²₃₃ = −sin θ cos θ`, `Γ³₂₃ = cot θ` (the factor in `θ` is OB-1's `gQ`). -/
noncomputable def sG (c : ℝ) (a a' b b' : ℝ → ℝ) (i m n : Fin 4) (r : ℝ) : ℝ :=
  i01 i m n * (a' r / (2 * a r)) + i100 i m n * (c ^ 2 * a' r / (2 * b r)) +
    i111 i m n * (b' r / (2 * b r)) + i122 i m n * (-(r / b r)) +
    i133 i m n * (-(r / b r)) + i212 i m n * r⁻¹ + i233 i m n * 1 + i313 i m n * r⁻¹ +
    i323 i m n * 1

noncomputable def sG' (c : ℝ) (a a' a'' b b' b'' : ℝ → ℝ) (i m n : Fin 4) (r : ℝ) : ℝ :=
  i01 i m n * (a'' r / (2 * a r) - a' r ^ 2 / (2 * a r ^ 2)) +
    i100 i m n * (c ^ 2 * (a'' r / (2 * b r) - a' r * b' r / (2 * b r ^ 2))) +
    i111 i m n * (b'' r / (2 * b r) - b' r ^ 2 / (2 * b r ^ 2)) +
    i122 i m n * (-(1 / b r) + r * b' r / b r ^ 2) +
    i133 i m n * (-(1 / b r) + r * b' r / b r ^ 2) +
    i212 i m n * (-(r ^ 2)⁻¹) + i313 i m n * (-(r ^ 2)⁻¹)

theorem hasDerivAt_sG (c : ℝ) (a a' a'' b b' b'' : ℝ → ℝ) (r : ℝ)
    (ha : HasDerivAt a (a' r) r) (ha' : HasDerivAt a' (a'' r) r)
    (hb : HasDerivAt b (b' r) r) (hb' : HasDerivAt b' (b'' r) r)
    (ha0 : a r ≠ 0) (hb0 : b r ≠ 0) (hr : r ≠ 0) (i m n : Fin 4) :
    HasDerivAt (sG c a a' b b' i m n) (sG' c a a' a'' b b' b'' i m n r) r := by
  have h1 : HasDerivAt (fun r => a' r / (2 * a r))
      (a'' r / (2 * a r) - a' r ^ 2 / (2 * a r ^ 2)) r := by
    have := ha'.div (ha.const_mul 2) (mul_ne_zero two_ne_zero ha0)
    convert this using 1
    field_simp
  have h2 : HasDerivAt (fun r => c ^ 2 * a' r / (2 * b r))
      (c ^ 2 * (a'' r / (2 * b r) - a' r * b' r / (2 * b r ^ 2))) r := by
    have := (ha'.const_mul (c ^ 2)).div (hb.const_mul 2) (mul_ne_zero two_ne_zero hb0)
    convert this using 1
    field_simp
  have h3 : HasDerivAt (fun r => b' r / (2 * b r))
      (b'' r / (2 * b r) - b' r ^ 2 / (2 * b r ^ 2)) r := by
    have := hb'.div (hb.const_mul 2) (mul_ne_zero two_ne_zero hb0)
    convert this using 1
    field_simp
  have h4 : HasDerivAt (fun r => -(r / b r)) (-(1 / b r) + r * b' r / b r ^ 2) r := by
    have := ((hasDerivAt_id' r).div hb hb0).neg
    convert this using 1
    field_simp
    ring
  have hinv : HasDerivAt (fun r : ℝ => r⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
  have h := (((((((((h1.const_mul (i01 i m n)).add (h2.const_mul (i100 i m n))).add
    (h3.const_mul (i111 i m n))).add (h4.const_mul (i122 i m n))).add
    (h4.const_mul (i133 i m n))).add (hinv.const_mul (i212 i m n))).add
    ((hasDerivAt_const r (1 : ℝ)).const_mul (i233 i m n))).add
    (hinv.const_mul (i313 i m n))).add ((hasDerivAt_const r (1 : ℝ)).const_mul (i323 i m n)))
  convert h using 1
  · funext x; simp [sG]
  · simp [sG']

/-- The Christoffel symbols of the signed round still metric, from PROOF-1's definition. -/
theorem christoffel_still (c : ℝ) (a a' b b' : ℝ → ℝ) (x : X4) (hc : c ≠ 0)
    (ha : HasDerivAt a (a' (x 1)) (x 1)) (hb : HasDerivAt b (b' (x 1)) (x 1))
    (ha0 : a (x 1) ≠ 0) (hb0 : b (x 1) ≠ 0) (hr : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (i m n : Fin 4) :
    christoffel (stillMetric c a b) x i m n = sG c a a' b b' i m n (x 1) * gQ i m n (x 2) := by
  unfold christoffel
  simp only [metricInv_still c a b x hc ha0 hb0 hr hs, pd_stillMetric c a a' b b' x ha hb,
    Matrix.diagonal_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases m <;> fin_cases n <;>
    simp [sG, gQ, sP, sP', mQ, mQ', i01, i100, i111, i122, i133, i212, i233, i313,
      i323] <;> field_simp

/-- The places `r ∈ D`, `0 < θ < π`. -/
def shellOn (D : Set ℝ) : Set X4 := {x | x 1 ∈ D ∧ 0 < x 2 ∧ x 2 < Real.pi}

theorem isOpen_shellOn {D : Set ℝ} (hD : IsOpen D) : IsOpen (shellOn D) := by
  have h1 : IsOpen {x : X4 | x 1 ∈ D} := hD.preimage (continuous_apply 1)
  have h2 : IsOpen {x : X4 | 0 < x 2} := isOpen_lt continuous_const (continuous_apply 2)
  have h3 : IsOpen {x : X4 | x 2 < Real.pi} := isOpen_lt (continuous_apply 2) continuous_const
  exact h1.inter (h2.inter h3)

theorem region_eq_shellOn (r₀ : ℝ) : region r₀ = shellOn (Set.Ioi r₀) := rfl

/-- What is assumed of `a` and `b` on an open set `D` of radii: each has a first and a second
derivative, neither is zero, and `r ≠ 0`. Mathematics: the hypotheses under which the curvature
is defined. Either sign is allowed. -/
structure StillData (a a' a'' b b' b'' : ℝ → ℝ) (D : Set ℝ) : Prop where
  isOpen : IsOpen D
  ne : ∀ r ∈ D, r ≠ 0
  da : ∀ r ∈ D, HasDerivAt a (a' r) r
  da' : ∀ r ∈ D, HasDerivAt a' (a'' r) r
  db : ∀ r ∈ D, HasDerivAt b (b' r) r
  db' : ∀ r ∈ D, HasDerivAt b' (b'' r) r
  nea : ∀ r ∈ D, a r ≠ 0
  neb : ∀ r ∈ D, b r ≠ 0

theorem shell_facts {D : Set ℝ} {x : X4} (hx : x ∈ shellOn D) :
    x 1 ∈ D ∧ Real.sin (x 2) ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := hx
  exact ⟨h1, (Real.sin_pos_of_pos_of_lt_pi h2 h3).ne'⟩

theorem christoffel_still_shell (c : ℝ) {a a' a'' b b' b'' : ℝ → ℝ} {D : Set ℝ}
    (hD : StillData a a' a'' b b' b'' D) (hc : c ≠ 0) (x : X4) (hx : x ∈ shellOn D)
    (i m n : Fin 4) :
    christoffel (stillMetric c a b) x i m n = sG c a a' b b' i m n (x 1) * gQ i m n (x 2) := by
  obtain ⟨h1, hs⟩ := shell_facts hx
  exact christoffel_still c a a' b b' x hc (hD.da _ h1) (hD.db _ h1) (hD.nea _ h1)
    (hD.neb _ h1) (hD.ne _ h1) hs i m n

theorem pd_christoffel_still (c : ℝ) {a a' a'' b b' b'' : ℝ → ℝ} {D : Set ℝ}
    (hD : StillData a a' a'' b b' b'' D) (hc : c ≠ 0) (x : X4) (hx : x ∈ shellOn D)
    (k i m n : Fin 4) :
    pd k (fun y => christoffel (stillMetric c a b) y i m n) x =
      (if k = 1 then sG' c a a' a'' b b' b'' i m n (x 1) * gQ i m n (x 2) else 0) +
        (if k = 2 then sG c a a' b b' i m n (x 1) * gQ' i m n (x 2) else 0) := by
  obtain ⟨h1, hs⟩ := shell_facts hx
  have heq : (fun y => christoffel (stillMetric c a b) y i m n) =ᶠ[𝓝 x]
      fun y => sG c a a' b b' i m n (y 1) * gQ i m n (y 2) := by
    filter_upwards [(isOpen_shellOn hD.isOpen).mem_nhds hx] with y hy
    exact christoffel_still_shell c hD hc y hy i m n
  have h := pd_sep (hasDerivAt_sG c a a' a'' b b' b'' (x 1) (hD.da _ h1) (hD.da' _ h1)
    (hD.db _ h1) (hD.db' _ h1) (hD.nea _ h1) (hD.neb _ h1) (hD.ne _ h1) i m n)
    (hasDerivAt_gQ (x 2) hs i m n) k
  unfold pd at h ⊢
  rw [heq.fderiv_eq]
  exact h

/-- The Ricci tensor's diagonal, as functions of `r`. -/
noncomputable def sR0 (c : ℝ) (a a' a'' b b' : ℝ → ℝ) (r : ℝ) : ℝ :=
  c ^ 2 * (a'' r / (2 * b r) - a' r * b' r / (4 * b r ^ 2) - a' r ^ 2 / (4 * a r * b r) +
    a' r / (r * b r))

noncomputable def sR1 (a a' a'' b b' : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(a'' r / (2 * a r)) + a' r * b' r / (4 * a r * b r) + a' r ^ 2 / (4 * a r ^ 2) +
    b' r / (r * b r)

noncomputable def sR2 (a a' b b' : ℝ → ℝ) (r : ℝ) : ℝ :=
  r * b' r / (2 * b r ^ 2) - r * a' r / (2 * a r * b r) + 1 - 1 / b r

/-- The Ricci tensor of the signed round still metric, from PROOF-1's standard coordinate
definitions. -/
theorem ricci_still (c : ℝ) {a a' a'' b b' b'' : ℝ → ℝ} {D : Set ℝ}
    (hD : StillData a a' a'' b b' b'' D) (hc : c ≠ 0) (x : X4) (hx : x ∈ shellOn D)
    (μ ν : Fin 4) :
    ricci (stillMetric c a b) x μ ν =
      if μ = ν then
        ![sR0 c a a' a'' b b' (x 1), sR1 a a' a'' b b' (x 1), sR2 a a' b b' (x 1),
          Real.sin (x 2) ^ 2 * sR2 a a' b b' (x 1)] μ
      else 0 := by
  obtain ⟨h1, hs⟩ := shell_facts hx
  have ha0 := hD.nea _ h1
  have hb0 := hD.neb _ h1
  have hr := hD.ne _ h1
  have hpd := pd_christoffel_still c hD hc x hx
  have hch := christoffel_still_shell c hD hc x hx
  unfold ricci riemann
  simp only [hpd, hch]
  fin_cases μ <;> fin_cases ν <;>
    simp [Fin.sum_univ_four, sG, sG', gQ, gQ', i01, i100, i111, i122, i133, i212, i233, i313,
      i323, sR0, sR1, sR2] <;> (try field_simp) <;> (try ring_nf) <;>
    linear_combination (-(2 * b (x 1) ^ 2 * a (x 1))) * Real.sin_sq_add_cos_sq (x 2)

/-! ## 2. Einstein's tensor of the signed round still metric, from the definitions -/

/-- The mixed components of Einstein's tensor, `G^t_t`, `G^r_r` and `G^θ_θ = G^φ_φ`, as
functions of `r`, in the signed form. -/
noncomputable def sGtt (b b' : ℝ → ℝ) (r : ℝ) : ℝ :=
  -1 / r ^ 2 + (1 / b r) * (1 / r ^ 2 - b' r / (r * b r))

noncomputable def sGrr (a a' b : ℝ → ℝ) (r : ℝ) : ℝ :=
  -1 / r ^ 2 + (1 / b r) * (1 / r ^ 2 + a' r / (r * a r))

noncomputable def sGth (a a' a'' b b' : ℝ → ℝ) (r : ℝ) : ℝ :=
  (1 / b r) * (a'' r / (2 * a r) - a' r ^ 2 / (4 * a r ^ 2) - a' r * b' r / (4 * a r * b r) +
    (a' r / (2 * a r) - b' r / (2 * b r)) / r)

/-- The scalar curvature, as a function of `r`. -/
noncomputable def sRs (c : ℝ) (a a' a'' b b' : ℝ → ℝ) (r : ℝ) : ℝ :=
  sR0 c a a' a'' b b' r / (-(c ^ 2 * a r)) + sR1 a a' a'' b b' r / b r +
    2 * (sR2 a a' b b' r / r ^ 2)

theorem scalarCurv_still (c : ℝ) {a a' a'' b b' b'' : ℝ → ℝ} {D : Set ℝ}
    (hD : StillData a a' a'' b b' b'' D) (hc : c ≠ 0) (x : X4) (hx : x ∈ shellOn D) :
    scalarCurv (stillMetric c a b) x = sRs c a a' a'' b b' (x 1) := by
  obtain ⟨h1, hs⟩ := shell_facts hx
  have ha0 := hD.nea _ h1
  have hb0 := hD.neb _ h1
  have hr := hD.ne _ h1
  unfold scalarCurv
  rw [metricInv_still c a b x hc ha0 hb0 hr hs]
  simp only [ricci_still c hD hc x hx, Matrix.diagonal_apply, Fin.sum_univ_four]
  simp [sRs]
  field_simp
  ring

/-- Einstein's tensor `G_μν = R_μν − ½ R g_μν` of the signed round still metric, from PROOF-1's
definitions: on the diagonal `G_μμ = g_μμ G^μ_μ`, and zero off it. -/
theorem einstein_still (c : ℝ) {a a' a'' b b' b'' : ℝ → ℝ} {D : Set ℝ}
    (hD : StillData a a' a'' b b' b'' D) (hc : c ≠ 0) (x : X4) (hx : x ∈ shellOn D)
    (μ ν : Fin 4) :
    einstein (stillMetric c a b) x μ ν =
      if μ = ν then
        ![-(c ^ 2 * a (x 1)) * sGtt b b' (x 1), b (x 1) * sGrr a a' b (x 1),
          x 1 ^ 2 * sGth a a' a'' b b' (x 1),
          x 1 ^ 2 * Real.sin (x 2) ^ 2 * sGth a a' a'' b b' (x 1)] μ
      else 0 := by
  obtain ⟨h1, hs⟩ := shell_facts hx
  have ha0 := hD.nea _ h1
  have hb0 := hD.neb _ h1
  have hr := hD.ne _ h1
  unfold einstein
  rw [scalarCurv_still c hD hc x hx, ricci_still c hD hc x hx]
  fin_cases μ <;> fin_cases ν <;>
    simp [stillMetric, sRs, sR0, sR1, sR2, sGtt, sGrr, sGth] <;> field_simp <;> ring

/-- The raised Einstein tensor `G^μν`, as a function of `(r, θ)`. -/
noncomputable def sEU (c : ℝ) (a a' a'' b b' : ℝ → ℝ) (μ ν : Fin 4) (r θ : ℝ) : ℝ :=
  if μ = ν then
    ![sGtt b b' r / (-(c ^ 2 * a r)), sGrr a a' b r / b r, sGth a a' a'' b b' r / r ^ 2,
      sGth a a' a'' b b' r / (r ^ 2 * Real.sin θ ^ 2)] μ
  else 0

theorem einsteinUp_still (c : ℝ) {a a' a'' b b' b'' : ℝ → ℝ} {D : Set ℝ}
    (hD : StillData a a' a'' b b' b'' D) (hc : c ≠ 0) (x : X4) (hx : x ∈ shellOn D)
    (μ ν : Fin 4) :
    einsteinUp (stillMetric c a b) x μ ν = sEU c a a' a'' b b' μ ν (x 1) (x 2) := by
  obtain ⟨h1, hs⟩ := shell_facts hx
  have ha0 := hD.nea _ h1
  have hb0 := hD.neb _ h1
  have hr := hD.ne _ h1
  unfold einsteinUp
  simp only [Matrix.of_apply, metricInv_still c a b x hc ha0 hb0 hr hs,
    einstein_still c hD hc x hx, Matrix.diagonal_apply]
  fin_cases μ <;> fin_cases ν <;> simp [Fin.sum_univ_four, sEU] <;> (try field_simp) <;>
    (try ring)

theorem stillMetric_diag_ne (c : ℝ) {a a' a'' b b' b'' : ℝ → ℝ} {D : Set ℝ}
    (hD : StillData a a' a'' b b' b'' D) (hc : c ≠ 0) (x : X4) (hx : x ∈ shellOn D)
    (μ : Fin 4) : stillMetric c a b x μ μ ≠ 0 := by
  obtain ⟨h1, hs⟩ := shell_facts hx
  have ha0 := hD.nea _ h1
  have hb0 := hD.neb _ h1
  have hr := hD.ne _ h1
  fin_cases μ <;> simp [stillMetric, hc, ha0, hb0, hr, hs]

/-- The raised tensor as `G_μν / (g_μμ g_νν)`. -/
theorem einsteinUp_still_div (c : ℝ) {a a' a'' b b' b'' : ℝ → ℝ} {D : Set ℝ}
    (hD : StillData a a' a'' b b' b'' D) (hc : c ≠ 0) (x : X4) (hx : x ∈ shellOn D)
    (μ ν : Fin 4) :
    einsteinUp (stillMetric c a b) x μ ν =
      einstein (stillMetric c a b) x μ ν / (stillMetric c a b x μ μ * stillMetric c a b x ν ν) := by
  obtain ⟨h1, hs⟩ := shell_facts hx
  have ha0 := hD.nea _ h1
  have hb0 := hD.neb _ h1
  have hr := hD.ne _ h1
  rw [einsteinUp_still c hD hc x hx, einstein_still c hD hc x hx]
  fin_cases μ <;> fin_cases ν <;> simp [sEU, stillMetric] <;> (try field_simp) <;> (try ring)

/-- Lowering both indices with the diagonal metric: `S_μν = g_μμ g_νν S^μν`. -/
theorem lower_still (c : ℝ) (a b : ℝ → ℝ) (T : X4 → Matrix (Fin 4) (Fin 4) ℝ) (x : X4)
    (μ ν : Fin 4) :
    KnownFalse.lower (stillMetric c a b) T x μ ν =
      stillMetric c a b x μ μ * stillMetric c a b x ν ν * T x μ ν := by
  unfold KnownFalse.lower
  fin_cases μ <;> fin_cases ν <;>
    simp [stillMetric, Matrix.diagonal_apply, Fin.sum_univ_four] <;> (try ring)

/-! ## 3. Partial derivatives used below -/

/-- A function that does not change along the coordinate line `k` through `x` has `∂_k = 0`
there (whether or not it is differentiable). -/
theorem pd_eq_zero_of_line {f : X4 → ℝ} (k : Fin 4) (x : X4)
    (hf : ∀ s : ℝ, f (x + s • Pi.single k 1) = f x) : pd k f x = 0 := by
  unfold pd
  by_cases hd : DifferentiableAt ℝ f x
  · have hl : HasDerivAt (fun s : ℝ => x + s • (Pi.single k 1 : X4)) (Pi.single k 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k 1 : X4)).const_add x
    have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have h2 : (f ∘ fun s : ℝ => x + s • (Pi.single k 1 : X4)) = fun _ => f x := by
      funext s
      exact hf s
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const 0 (f x))
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

theorem pd_congr {f f' : X4 → ℝ} {x : X4} (h : f =ᶠ[𝓝 x] f') (k : Fin 4) :
    pd k f x = pd k f' x := by
  unfold pd
  rw [h.fderiv_eq]

/-- The partial derivatives of a function of `r = x 1` alone. -/
theorem pd_fun_r {p : ℝ → ℝ} {p' : ℝ} {x : X4} (hp : HasDerivAt p p' (x 1)) (k : Fin 4) :
    pd k (fun y => p (y 1)) x = if k = 1 then p' else 0 := by
  have h : HasFDerivAt (fun y : X4 => p (y 1))
      (p' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) x :=
    hp.comp_hasFDerivAt x (hasFDerivAt_apply 1 x)
  rw [pd_of_hasFDerivAt h]
  fin_cases k <;> simp

theorem pd_div_const (μ : Fin 4) (f : X4 → ℝ) (x : X4) (κ : ℝ) :
    pd μ (fun y => f y / κ) x = pd μ f x / κ := by
  unfold pd
  by_cases hd : DifferentiableAt ℝ f x
  · rw [show (fun y => f y / κ) = fun y => κ⁻¹ * f y from funext fun y => by ring,
      fderiv_const_mul hd]
    simp [div_eq_inv_mul]
  · by_cases hκ : κ = 0
    · subst hκ
      simp
    · have hd' : ¬ DifferentiableAt ℝ (fun y => f y / κ) x := by
        intro h
        apply hd
        have := h.const_mul κ
        convert this using 1
        funext y
        field_simp
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd']
      simp

/-! ## 4. The covariant divergence of Einstein's tensor is zero for every clock and ruler -/

/-- `d/dr (G^r_r / b)`, written out. -/
noncomputable def sGU1' (a a' a'' b b' : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 / (r ^ 3 * b r) + b' r / (r ^ 2 * b r ^ 2) - 2 / (r ^ 3 * b r ^ 2) -
    2 * b' r / (r ^ 2 * b r ^ 3) + a'' r / (r * a r * b r ^ 2) -
    a' r / (r ^ 2 * a r * b r ^ 2) - a' r ^ 2 / (r * a r ^ 2 * b r ^ 2) -
    2 * a' r * b' r / (r * a r * b r ^ 3)

theorem hasDerivAt_sGU1 (a a' a'' b b' : ℝ → ℝ) (r : ℝ)
    (ha : HasDerivAt a (a' r) r) (ha' : HasDerivAt a' (a'' r) r) (hb : HasDerivAt b (b' r) r)
    (ha0 : a r ≠ 0) (hb0 : b r ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun r => sGrr a a' b r / b r) (sGU1' a a' a'' b b' r) r := by
  have hr2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have h := (((hasDerivAt_const r (-1 : ℝ)).div hr2 (pow_ne_zero 2 hr)).add
    (((hasDerivAt_const r (1 : ℝ)).div hb hb0).mul
      (((hasDerivAt_const r (1 : ℝ)).div hr2 (pow_ne_zero 2 hr)).add
        (ha'.div ((hasDerivAt_id' r).mul ha) (mul_ne_zero hr ha0))))).div hb hb0
  have hfun : (fun r => sGrr a a' b r / b r) =
      fun y => (-1 / y ^ 2 + 1 / b y * (1 / y ^ 2 + a' y / (y * a y))) / b y := rfl
  rw [hfun]
  convert h using 1
  simp only [Pi.div_apply, Pi.add_apply, Pi.mul_apply]
  unfold sGU1'
  field_simp
  ring

theorem pd_einsteinUp_still (c : ℝ) {a a' a'' b b' b'' : ℝ → ℝ} {D : Set ℝ}
    (hD : StillData a a' a'' b b' b'' D) (hc : c ≠ 0) (x : X4) (hx : x ∈ shellOn D)
    (μ ν : Fin 4) :
    pd μ (fun y => einsteinUp (stillMetric c a b) y μ ν) x =
      if μ = 1 ∧ ν = 1 then sGU1' a a' a'' b b' (x 1) else 0 := by
  obtain ⟨h1, hs⟩ := shell_facts hx
  have heq : (fun y => einsteinUp (stillMetric c a b) y μ ν) =ᶠ[𝓝 x]
      fun y => sEU c a a' a'' b b' μ ν (y 1) (y 2) := by
    filter_upwards [(isOpen_shellOn hD.isOpen).mem_nhds hx] with y hy
    exact einsteinUp_still c hD hc y hy μ ν
  rw [pd_congr heq]
  by_cases h : μ = 1 ∧ ν = 1
  · obtain ⟨rfl, rfl⟩ := h
    have hfun : (fun y : X4 => sEU c a a' a'' b b' 1 1 (y 1) (y 2)) =
        fun y => (fun r => sGrr a a' b r / b r) (y 1) := by
      funext y
      simp [sEU]
    rw [hfun, pd_fun_r (hasDerivAt_sGU1 a a' a'' b b' (x 1) (hD.da _ h1) (hD.da' _ h1)
      (hD.db _ h1) (hD.nea _ h1) (hD.neb _ h1) (hD.ne _ h1))]
    simp
  · rw [if_neg h]
    apply pd_eq_zero_of_line
    intro s
    fin_cases μ <;> fin_cases ν <;> simp [sEU, Pi.single_apply] <;> exact absurd ⟨rfl, rfl⟩ h

/-- **GRC-1 (the identity).** For every signed round still metric, the covariant divergence of
Einstein's tensor, computed from PROOF-1's definitions, is zero at every place of the region:
`∇_μ G^μν = 0`, every component `ν`. Nothing is assumed of `a` and `b` beyond two derivatives
and `a, b ≠ 0`. -/
theorem covDiv_einsteinUp_still (c : ℝ) {a a' a'' b b' b'' : ℝ → ℝ} {D : Set ℝ}
    (hD : StillData a a' a'' b b' b'' D) (hc : c ≠ 0) (x : X4) (hx : x ∈ shellOn D)
    (ν : Fin 4) :
    covDiv (stillMetric c a b) (einsteinUp (stillMetric c a b)) x ν = 0 := by
  obtain ⟨h1, hs⟩ := shell_facts hx
  have ha0 := hD.nea _ h1
  have hb0 := hD.neb _ h1
  have hr := hD.ne _ h1
  unfold covDiv
  simp only [pd_einsteinUp_still c hD hc x hx, christoffel_still_shell c hD hc x hx,
    einsteinUp_still c hD hc x hx]
  fin_cases ν <;>
    simp [Fin.sum_univ_four, sG, gQ, i01, i100, i111, i122, i133, i212, i233, i313, i323, sEU,
      sGU1', sGtt, sGrr, sGth] <;> (try field_simp) <;> (try ring)

/-! ## 5. General relativity's definition of conservation (comparison side, IMPORT) -/

/-- General relativity's source, read from the metric by Einstein's equations `G = κT`:
`T^μν = G^μν/κ`. Comparison side. -/
noncomputable def grSource (κ : ℝ) (g : X4 → Matrix (Fin 4) (Fin 4) ℝ) :
    X4 → Matrix (Fin 4) (Fin 4) ℝ :=
  fun y => Matrix.of fun μ ν => einsteinUp g y μ ν / κ

/-- General relativity's definition of conservation on a set `s`, for the metric `g` and a
source `T`: `T` is read from `g` by Einstein's equations, `G_μν = κ T_μν`, and its covariant
divergence is zero, `∇_μ T^μν = 0` (PROOF-1's `covDiv`). The same metric `g` for every observer;
gravity's own energy has no entry in `T`. Comparison side (IMPORT): stated, never assumed. -/
def GRConserves (κ : ℝ) (g T : X4 → Matrix (Fin 4) (Fin 4) ℝ) (s : Set X4) : Prop :=
  (∀ x ∈ s, ∀ μ ν, einstein g x μ ν = κ * KnownFalse.lower g T x μ ν) ∧
    ∀ x ∈ s, ∀ ν, covDiv g T x ν = 0

theorem covDiv_grSource (κ : ℝ) (g : X4 → Matrix (Fin 4) (Fin 4) ℝ) (x : X4) (ν : Fin 4) :
    covDiv g (grSource κ g) x ν = covDiv g (einsteinUp g) x ν / κ := by
  unfold covDiv grSource
  simp only [Matrix.of_apply, pd_div_const]
  simp only [Fin.sum_univ_four]
  ring

theorem covDiv_congr (g S S' : X4 → Matrix (Fin 4) (Fin 4) ℝ) (x : X4) (h : S =ᶠ[𝓝 x] S')
    (ν : Fin 4) : covDiv g S x ν = covDiv g S' x ν := by
  have hx : S x = S' x := h.eq_of_nhds
  have hpd : ∀ μ, pd μ (fun y => S y μ ν) x = pd μ (fun y => S' y μ ν) x := by
    intro μ
    apply pd_congr
    filter_upwards [h] with y hy
    rw [hy]
  unfold covDiv
  simp only [hpd, hx]

theorem einstein_eq_kappa_lower_grSource (κ c : ℝ) (hκ : κ ≠ 0) (hc : c ≠ 0)
    {a a' a'' b b' b'' : ℝ → ℝ} {D : Set ℝ} (hD : StillData a a' a'' b b' b'' D)
    (x : X4) (hx : x ∈ shellOn D) (μ ν : Fin 4) :
    einstein (stillMetric c a b) x μ ν =
      κ * KnownFalse.lower (stillMetric c a b) (grSource κ (stillMetric c a b)) x μ ν := by
  rw [lower_still]
  simp only [grSource, Matrix.of_apply]
  rw [einsteinUp_still_div c hD hc x hx]
  have h1 := stillMetric_diag_ne c hD hc x hx μ
  have h2 := stillMetric_diag_ne c hD hc x hx ν
  field_simp

/-- Every source read from the metric by `G = κT` is `G/κ`: the source is fixed by the metric. -/
theorem source_read_still (κ c : ℝ) (hκ : κ ≠ 0) (hc : c ≠ 0)
    {a a' a'' b b' b'' : ℝ → ℝ} {D : Set ℝ} (hD : StillData a a' a'' b b' b'' D)
    (T : X4 → Matrix (Fin 4) (Fin 4) ℝ) (x : X4) (hx : x ∈ shellOn D)
    (hT : ∀ μ ν, einstein (stillMetric c a b) x μ ν = κ * KnownFalse.lower (stillMetric c a b) T x μ ν) :
    T x = grSource κ (stillMetric c a b) x := by
  ext μ ν
  have h := hT μ ν
  rw [lower_still] at h
  simp only [grSource, Matrix.of_apply]
  rw [einsteinUp_still_div c hD hc x hx, h]
  have h1 := stillMetric_diag_ne c hD hc x hx μ
  have h2 := stillMetric_diag_ne c hD hc x hx ν
  field_simp

/-- **GRC-1, signed form.** For every signed round still metric and every `κ ≠ 0`: the source
that Einstein's equations read from it, `T = G/κ`, satisfies general relativity's conservation at
every place of the region; and every source read from it by `G = κT` does. General relativity's
conservation puts no condition on `a` or `b`. -/
theorem gr_conservation_holds_identically_still (κ c : ℝ) (hκ : κ ≠ 0) (hc : c ≠ 0)
    {a a' a'' b b' b'' : ℝ → ℝ} {D : Set ℝ} (hD : StillData a a' a'' b b' b'' D) :
    GRConserves κ (stillMetric c a b) (grSource κ (stillMetric c a b)) (shellOn D) ∧
    ∀ T : X4 → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ x ∈ shellOn D, ∀ μ ν,
        einstein (stillMetric c a b) x μ ν = κ * KnownFalse.lower (stillMetric c a b) T x μ ν) →
      GRConserves κ (stillMetric c a b) T (shellOn D) := by
  have hsrc : GRConserves κ (stillMetric c a b) (grSource κ (stillMetric c a b)) (shellOn D) :=
    ⟨fun x hx μ ν => einstein_eq_kappa_lower_grSource κ c hκ hc hD x hx μ ν,
      fun x hx ν => by
        rw [covDiv_grSource, covDiv_einsteinUp_still c hD hc x hx ν, zero_div]⟩
  refine ⟨hsrc, fun T hT => ⟨hT, fun x hx ν => ?_⟩⟩
  have hev : T =ᶠ[𝓝 x] grSource κ (stillMetric c a b) := by
    filter_upwards [(isOpen_shellOn hD.isOpen).mem_nhds hx] with y hy
    exact source_read_still κ c hκ hc hD T y hy (hT y hy)
  rw [covDiv_congr _ _ _ x hev ν]
  exact hsrc.2 x hx ν

/-! ## 6. GRC-1 for the real clock `N` and ruler `B`, tied to OB-1 and CF-2 -/

theorem stillData_of_roundData {N N' N'' B B' B'' : ℝ → ℝ} {r₀ : ℝ}
    (hD : RoundData N N' N'' B B' B'' r₀) :
    StillData (fun r => N r ^ 2) (fun r => 2 * (N r * N' r))
      (fun r => 2 * (N' r * N' r + N r * N'' r)) (fun r => B r ^ 2) (fun r => 2 * (B r * B' r))
      (fun r => 2 * (B' r * B' r + B r * B'' r)) (Set.Ioi r₀) where
  isOpen := isOpen_Ioi
  ne := fun r hr => (lt_of_le_of_lt hD.nonneg hr).ne'
  da := fun r hr => by
    have := (hD.dN r hr).mul (hD.dN r hr)
    convert this using 1
    · funext y; simp only [Pi.mul_apply]; ring
    · ring
  da' := fun r hr => ((hD.dN r hr).mul (hD.dN' r hr)).const_mul 2
  db := fun r hr => by
    have := (hD.dB r hr).mul (hD.dB r hr)
    convert this using 1
    · funext y; simp only [Pi.mul_apply]; ring
    · ring
  db' := fun r hr => ((hD.dB r hr).mul (hD.dB' r hr)).const_mul 2
  nea := fun r hr => pow_ne_zero 2 (hD.neN r hr)
  neb := fun r hr => pow_ne_zero 2 (hD.neB r hr)

/-- **GRC-1.** For every round still clock `N` and radial ruler `B` (`ds² = −c²N²dt² + B²dr² +
r²dΩ²`, each with two derivatives and neither zero, on `r > r₀`) and every `κ ≠ 0`: the source
Einstein's equations read from the metric satisfies general relativity's conservation at every
place, and so does every source read from it by `G = κT`. Its conservation constrains neither the
clock nor the ruler. -/
theorem gr_conservation_holds_identically (κ c : ℝ) (hκ : κ ≠ 0) (hc : c ≠ 0)
    {N N' N'' B B' B'' : ℝ → ℝ} {r₀ : ℝ} (hD : RoundData N N' N'' B B' B'' r₀) :
    GRConserves κ (roundMetric c N B) (grSource κ (roundMetric c N B)) (region r₀) ∧
    ∀ T : X4 → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ x ∈ region r₀, ∀ μ ν,
        einstein (roundMetric c N B) x μ ν = κ * KnownFalse.lower (roundMetric c N B) T x μ ν) →
      GRConserves κ (roundMetric c N B) T (region r₀) :=
  gr_conservation_holds_identically_still κ c hκ hc (stillData_of_roundData hD)

/-- `G^μ_ν = g^μα G_αν`. -/
noncomputable def mixedEinstein (g : X4 → Matrix (Fin 4) (Fin 4) ℝ) (x : X4) (μ ν : Fin 4) :
    ℝ :=
  ∑ α, metricInv g x μ α * einstein g x α ν

/-- The mixed components as the task writes them (IMPORT, general relativity's tensor, checked
symbolically in `check_identity.py`; here computed from PROOF-1's definitions in
`mixedEinstein_round`). -/
noncomputable def grcGtt (B B' : ℝ → ℝ) (r : ℝ) : ℝ :=
  -1 / r ^ 2 + (1 / B r ^ 2) * (1 / r ^ 2 - 2 * B' r / (r * B r))

noncomputable def grcGrr (N N' B : ℝ → ℝ) (r : ℝ) : ℝ :=
  -1 / r ^ 2 + (1 / B r ^ 2) * (1 / r ^ 2 + 2 * N' r / (r * N r))

noncomputable def grcGth (N N' N'' B B' : ℝ → ℝ) (r : ℝ) : ℝ :=
  (1 / B r ^ 2) * (N'' r / N r - N' r * B' r / (N r * B r) + (N' r / N r - B' r / B r) / r)

/-- The same components in the draft's curvatures (OB-1): `G^t_t = −(K_rθ + K_rφ + K_θφ)`,
`G^r_r = 2C_θ − K_θφ`, `G^θ_θ = C_r + C_θ − K_rθ`. -/
theorem grc_components_curvatures (N N' N'' B B' : ℝ → ℝ) (r : ℝ) (hN : N r ≠ 0)
    (hB : B r ≠ 0) (hr : r ≠ 0) :
    grcGtt B B' r = -(2 * Krth B B' r + Kthph B r) ∧
    grcGrr N N' B r = 2 * Cth N N' B r - Kthph B r ∧
    grcGth N N' N'' B B' r = Cr N N' N'' B B' r + Cth N N' B r - Krth B B' r := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [grcGtt, grcGrr, grcGth, Krth, Kthph, Cth, Cr] <;>
    field_simp <;> ring

/-- **GRC-1, the components.** The mixed Einstein tensor of the round still clocks and rulers,
from PROOF-1's definitions through OB-1 (`ricci_round`) and CF-2 (`einstein00_round`), is the
diagonal `(G^t_t, G^r_r, G^θ_θ, G^θ_θ)` of the task. -/
theorem mixedEinstein_round (c : ℝ) {N N' N'' B B' B'' : ℝ → ℝ} {r₀ : ℝ}
    (hD : RoundData N N' N'' B B' B'' r₀) (hc : c ≠ 0) (x : X4) (hx : x ∈ region r₀)
    (μ ν : Fin 4) :
    mixedEinstein (roundMetric c N B) x μ ν =
      if μ = ν then
        ![grcGtt B B' (x 1), grcGrr N N' B (x 1), grcGth N N' N'' B B' (x 1),
          grcGth N N' N'' B B' (x 1)] μ
      else 0 := by
  obtain ⟨h1, hr, hs⟩ := region_facts hD.nonneg hx
  have hN := hD.neN _ h1
  have hB := hD.neB _ h1
  obtain ⟨e1, e2, e3⟩ := grc_components_curvatures N N' N'' B B' (x 1) hN hB hr
  unfold mixedEinstein einstein
  rw [metricInv_round c N B x hc hN hB hr hs, (einstein00_round c hD hc x hx).1]
  simp only [ricci_round c hD hc x hx, Matrix.diagonal_apply, Fin.sum_univ_four]
  rw [e1, e2, e3]
  fin_cases μ <;> fin_cases ν <;> simp [roundMetric] <;> (try field_simp) <;> (try ring)

/-- `d/dr G^r_r`, written out. -/
noncomputable def grcGrr' (N N' N'' B B' : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 / r ^ 3 - 2 * B' r / (B r ^ 3 * r ^ 2) - 2 / (B r ^ 2 * r ^ 3) +
    2 * (N'' r / (B r ^ 2 * r * N r) - 2 * N' r * B' r / (B r ^ 3 * r * N r) -
      N' r / (B r ^ 2 * r ^ 2 * N r) - N' r ^ 2 / (B r ^ 2 * r * N r ^ 2))

theorem hasDerivAt_grcGrr (N N' N'' B B' : ℝ → ℝ) (r : ℝ) (hN : HasDerivAt N (N' r) r)
    (hN' : HasDerivAt N' (N'' r) r) (hB : HasDerivAt B (B' r) r) (hN0 : N r ≠ 0)
    (hB0 : B r ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (grcGrr N N' B) (grcGrr' N N' N'' B B' r) r := by
  have hr2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have hB2 : HasDerivAt (fun y => B y ^ 2) (2 * B r * B' r) r := by
    have := hB.mul hB
    convert this using 1
    · funext y; simp only [Pi.mul_apply]; ring
    · ring
  have h := ((hasDerivAt_const r (-1 : ℝ)).div hr2 (pow_ne_zero 2 hr)).add
    (((hasDerivAt_const r (1 : ℝ)).div hB2 (pow_ne_zero 2 hB0)).mul
      (((hasDerivAt_const r (1 : ℝ)).div hr2 (pow_ne_zero 2 hr)).add
        ((hN'.const_mul 2).div ((hasDerivAt_id' r).mul hN) (mul_ne_zero hr hN0))))
  have hfun : grcGrr N N' B =
      fun y => -1 / y ^ 2 + 1 / B y ^ 2 * (1 / y ^ 2 + 2 * N' y / (y * N y)) := rfl
  rw [hfun]
  convert h using 1
  simp only [Pi.div_apply, Pi.add_apply, Pi.mul_apply]
  unfold grcGrr'
  field_simp
  ring

/-- **GRC-1, the task's identity.** The only component of `∇_μ G^μ_ν` not zero by symmetry,
`ν = r`, is zero for every clock `N` and ruler `B`:
`(G^r_r)′ + (N′/N)(G^r_r − G^t_t) + (2/r)(G^r_r − G^θ_θ) = 0`. -/
theorem radial_divergence_identity (N N' N'' B B' : ℝ → ℝ) (r : ℝ)
    (hN : HasDerivAt N (N' r) r) (hN' : HasDerivAt N' (N'' r) r) (hB : HasDerivAt B (B' r) r)
    (hN0 : N r ≠ 0) (hB0 : B r ≠ 0) (hr : r ≠ 0) :
    deriv (grcGrr N N' B) r + (N' r / N r) * (grcGrr N N' B r - grcGtt B B' r) +
      (2 / r) * (grcGrr N N' B r - grcGth N N' N'' B B' r) = 0 := by
  rw [(hasDerivAt_grcGrr N N' N'' B B' r hN hN' hB hN0 hB0 hr).deriv]
  unfold grcGrr' grcGrr grcGtt grcGth
  field_simp
  ring

/-! ## 7. GRC-2: general relativity's conservation passes where the count breaks -/

/-- The derivatives of the static constant's clock `N = 1 − L/(2r)` (D10):
`N′ = L/(2r²)`, `N″ = −L/r³`. -/
noncomputable def staticN' (S : Setting) (r : ℝ) : ℝ := S.L / (2 * r ^ 2)

noncomputable def staticN'' (S : Setting) (r : ℝ) : ℝ := -(S.L / r ^ 3)

theorem hasDerivAt_staticN (S : Setting) (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (staticClock S) (staticN' S r) r := by
  have h := ((hasDerivAt_id r).const_mul 2).inv (by simp [hr]) |>.const_mul S.L |>.const_sub 1
  convert h using 1
  · funext x; simp [staticClock, div_eq_mul_inv]
  · simp only [id, staticN']
    field_simp <;> ring

theorem hasDerivAt_staticN' (S : Setting) (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (staticN' S) (staticN'' S r) r := by
  have h2 : HasDerivAt (fun y : ℝ => 2 * y ^ 2) (2 * (2 * r)) r := by
    simpa using (hasDerivAt_pow 2 r).const_mul (2 : ℝ)
  have h := (hasDerivAt_const r S.L).div h2 (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr))
  have hfun : staticN' S = fun y => S.L / (2 * y ^ 2) := rfl
  rw [hfun]
  convert h using 1
  simp only [staticN'']
  field_simp
  ring

theorem staticClock_pos (S : Setting) (r : ℝ) (hr : S.L / 2 < r) : 0 < staticClock S r := by
  have hL := L_pos S
  have hr0 : 0 < r := by linarith
  unfold staticClock
  rw [sub_pos, div_lt_one (by positivity)]
  linarith

/-- The static constant's clock with the ruler `B = 1/N` of OB-4, on `r > L/2`. -/
theorem roundData_static (S : Setting) :
    RoundData (staticClock S) (staticN' S) (staticN'' S) (rulerOf (staticClock S))
      (rulerOf' (staticClock S) (staticN' S))
      (rulerOf'' (staticClock S) (staticN' S) (staticN'' S)) (S.L / 2) := by
  have hL := L_pos S
  refine roundData_ruler _ _ _ (S.L / 2) (by positivity) (fun r hr => ?_) (fun r hr => ?_)
    (fun r hr => staticClock_pos S r hr)
  · exact hasDerivAt_staticN S r (by linarith : (0 : ℝ) < r).ne'
  · exact hasDerivAt_staticN' S r (by linarith : (0 : ℝ) < r).ne'

/-- The static constant's clock and its ruler, as one metric. Comparison side. -/
noncomputable abbrev staticMetric (S : Setting) : X4 → Matrix (Fin 4) (Fin 4) ℝ :=
  roundMetric S.c (staticClock S) (rulerOf (staticClock S))

theorem static_L_eq (S : Setting) (r : ℝ) (hr : r ≠ 0) :
    S.L = 2 * r * (1 - staticClock S r) := by
  unfold staticClock
  field_simp <;> ring

/-- The mixed components for the static constant's clock with `B = 1/N`. -/
theorem static_grc (S : Setting) (r : ℝ) (hr : S.L / 2 < r) :
    grcGtt (rulerOf (staticClock S)) (rulerOf' (staticClock S) (staticN' S)) r =
        -(S.L ^ 2 / (4 * r ^ 4)) ∧
    grcGrr (staticClock S) (staticN' S) (rulerOf (staticClock S)) r = -(S.L ^ 2 / (4 * r ^ 4)) ∧
    grcGth (staticClock S) (staticN' S) (staticN'' S) (rulerOf (staticClock S))
        (rulerOf' (staticClock S) (staticN' S)) r = S.L ^ 2 / (4 * r ^ 4) := by
  have hL := L_pos S
  have hr0 : 0 < r := by linarith
  have hr1 := hr0.ne'
  have hN := (staticClock_pos S r hr).ne'
  have hLe := static_L_eq S r hr1
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [grcGtt, grcGrr, grcGth, rulerOf, rulerOf', staticN', staticN''] <;>
    rw [hLe] <;> field_simp <;> ring

/-- **GRC-2 (the source general relativity reads).** For the static constant's clock
`N = 1 − L/(2r)` with the ruler `B = 1/N`, outside `L/2`, the mixed Einstein tensor from PROOF-1's
definitions is `G^t_t = G^r_r = −L²/(4r⁴)`, `G^θ_θ = G^φ_φ = +L²/(4r⁴)`: not zero, in empty space. -/
theorem static_mixedEinstein (S : Setting) (x : X4) (hx : x ∈ region (S.L / 2)) (μ ν : Fin 4) :
    mixedEinstein (staticMetric S) x μ ν =
      if μ = ν then
        ![-(S.L ^ 2 / (4 * x 1 ^ 4)), -(S.L ^ 2 / (4 * x 1 ^ 4)), S.L ^ 2 / (4 * x 1 ^ 4),
          S.L ^ 2 / (4 * x 1 ^ 4)] μ
      else 0 := by
  obtain ⟨e1, e2, e3⟩ := static_grc S (x 1) hx.1
  rw [mixedEinstein_round S.c (roundData_static S) S.hc.ne' x hx μ ν, e1, e2, e3]

/-- The source general relativity reads from the static constant's clock and ruler is not zero
at any place outside `L/2`: `T^00 ≠ 0`. -/
theorem static_source_nonzero (S : Setting) (κ : ℝ) (hκ : κ ≠ 0) (x : X4)
    (hx : x ∈ region (S.L / 2)) : grSource κ (staticMetric S) x 0 0 ≠ 0 := by
  have hL := L_pos S
  have hr0 : 0 < x 1 := by have := hx.1; linarith
  have hN := (staticClock_pos S (x 1) hx.1).ne'
  have hc := S.hc.ne'
  have hD := roundData_static S
  have hup := einsteinUp_still_div S.c (stillData_of_roundData hD) hc x hx 0 0
  have h00 := (einstein00_round S.c hD hc x hx).2
  have hK : 2 * Krth (rulerOf (staticClock S)) (rulerOf' (staticClock S) (staticN' S)) (x 1) +
      Kthph (rulerOf (staticClock S)) (x 1) = S.L ^ 2 / (4 * x 1 ^ 4) := by
    have hLe := static_L_eq S (x 1) hr0.ne'
    have hr1 := hr0.ne'
    simp only [Krth, Kthph, rulerOf, rulerOf', staticN']
    rw [hLe]
    field_simp
    ring
  simp only [staticMetric, grSource, Matrix.of_apply]
  rw [roundMetric_eq_stillMetric, hup, ← roundMetric_eq_stillMetric, h00, hK]
  simp [roundMetric, hc, hN, hκ, hr0.ne', hL.ne']

/-- General relativity's conservation would close the count: whenever round still clocks and
rulers meet its conservation, the count in the frames' law, with premise 3's clock step, closes.
Stated, never assumed; `gr_conservation_does_not_close_count` proves it false. -/
def GRConservationClosesCount (S : Setting) (κ : ℝ) : Prop :=
  ∀ (r₀ : ℝ) (N N' N'' B B' B'' g m : ℝ → ℝ), RoundData N N' N'' B B' B'' r₀ →
    ClockStep S N g r₀ → LawOfGravity S m g r₀ →
    (∃ T, GRConserves κ (roundMetric S.c N B) T (region r₀)) → CountCloses S N m r₀

/-- With the static constant, the count in A's units falls short at every place by exactly
`𝓜 L/(2r)`. -/
theorem static_count_short (S : Setting) (r : ℝ) (hr : 0 < r) :
    toA (staticClock S) r (staticConstant S r) = S.M - S.M * S.L / (2 * r) ∧
      toA (staticClock S) r (staticConstant S r) ≠ S.M := by
  have hL := L_pos S
  have hM := S.hM
  have h1 : toA (staticClock S) r (staticConstant S r) = S.M - S.M * S.L / (2 * r) := by
    unfold toA staticClock staticConstant
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  have : 0 < S.M * S.L / (2 * r) := by positivity
  linarith

/-- **GRC-2 (the conclusion).** General relativity's conservation does not imply that the count
closes. -/
theorem gr_conservation_does_not_close_count (S : Setting) (κ : ℝ) (hκ : κ ≠ 0) :
    ¬ GRConservationClosesCount S κ := by
  intro h
  have hL := L_pos S
  have hstep : ClockStep S (staticClock S) (fun r => S.G * S.M / r ^ 2) (S.L / 2) :=
    fun r hr => hasDerivAt_staticClock S r (by linarith)
  have hlaw : LawOfGravity S (staticConstant S) (fun r => S.G * S.M / r ^ 2) (S.L / 2) :=
    fun r _ => rfl
  have hcons := (gr_conservation_holds_identically κ S.c hκ S.hc.ne' (roundData_static S)).1
  have hcount := h (S.L / 2) _ _ _ _ _ _ _ _ (roundData_static S) hstep hlaw ⟨_, hcons⟩
  have hr : S.L / 2 < S.L := by linarith
  exact (static_count_short S S.L hL).2 (hcount S.L hr)

/-- **GRC-2.** For the hidden static constant's clock `N = 1 − L/(2r)` with the ruler `B = 1/N`,
outside `L/2`: general relativity's conservation holds there (GRC-1); the source it reads there is
not zero (`G^t_t = −L²/(4r⁴)`); the count does not close at any place (short by `𝓜L/(2r)`; T3.8;
EC-2, with `R₀₀ ≠ 0`); so general relativity's conservation does not imply that the count
closes. -/
theorem gr_conservation_passes_where_count_breaks (S : Setting) (κ : ℝ) (hκ : κ ≠ 0) :
    GRConserves κ (staticMetric S) (grSource κ (staticMetric S)) (region (S.L / 2)) ∧
    (∀ x ∈ region (S.L / 2), ∀ μ ν, mixedEinstein (staticMetric S) x μ ν =
      if μ = ν then
        ![-(S.L ^ 2 / (4 * x 1 ^ 4)), -(S.L ^ 2 / (4 * x 1 ^ 4)), S.L ^ 2 / (4 * x 1 ^ 4),
          S.L ^ 2 / (4 * x 1 ^ 4)] μ
      else 0) ∧
    (∀ x ∈ region (S.L / 2), grSource κ (staticMetric S) x 0 0 ≠ 0) ∧
    (∀ r, 0 < r → toA (staticClock S) r (staticConstant S r) = S.M - S.M * S.L / (2 * r) ∧
      toA (staticClock S) r (staticConstant S r) ≠ S.M) ∧
    ¬ StaticConstantKeepsCount S ∧
    (∀ x ∈ region (S.L / 2), ¬ CountCloses S (staticClock S) (staticConstant S) (S.L / 2) ∧
      ricci (staticMetric S) x 0 0 ≠ 0) ∧
    ¬ GRConservationClosesCount S κ := by
  have hL := L_pos S
  refine ⟨(gr_conservation_holds_identically κ S.c hκ S.hc.ne' (roundData_static S)).1,
    fun x hx μ ν => static_mixedEinstein S x hx μ ν, fun x hx => static_source_nonzero S κ hκ x hx,
    fun r hr => static_count_short S r hr, not_staticConstantKeepsCount S, fun x hx => ?_,
    gr_conservation_does_not_close_count S κ hκ⟩
  exact static_constant_fails_both S (staticClock S) (fun r => S.G * S.M / r ^ 2) (S.L / 2)
    (by positivity) (fun r hr => staticClock_pos S r hr)
    (fun r hr => hasDerivAt_staticClock S r (by linarith)) (fun r _ => rfl) x hx

/-! ## 8. Schwarzschild's form continued inside `L`: its source there is zero -/

/-- The derivatives of `F = 1 − L/r` (`schwF`): `F′ = L/r²`, `F″ = −2L/r³`. -/
noncomputable def schwF' (S : Setting) (r : ℝ) : ℝ := S.L / r ^ 2

noncomputable def schwF'' (S : Setting) (r : ℝ) : ℝ := -(2 * S.L / r ^ 3)

/-- Schwarzschild's form, with one constant for every frame, carried to every `r > 0` (the paper's
Section 7, parts 9 and 15 to 17), in four dimensions: `ds² = −c²F dt² + dr²/F + r²dΩ²`,
`F = 1 − L/r`. Comparison side. -/
noncomputable abbrev continuedMetric (S : Setting) : X4 → Matrix (Fin 4) (Fin 4) ℝ :=
  stillMetric S.c (schwF S) (rulerOf (schwF S))

theorem stillData_continued (S : Setting) :
    StillData (schwF S) (schwF' S) (schwF'' S) (rulerOf (schwF S))
      (rulerOf' (schwF S) (schwF' S)) (rulerOf'' (schwF S) (schwF' S) (schwF'' S))
      (Set.Ioo 0 S.L) := by
  have hF : ∀ r ∈ Set.Ioo 0 S.L, schwF S r ≠ 0 := fun r hr => (schwF_neg S r hr.1 hr.2).ne
  have hf : ∀ r ∈ Set.Ioo 0 S.L, HasDerivAt (schwF S) (schwF' S r) r :=
    fun r hr => hasDerivAt_one_sub_div S.L r hr.1.ne'
  have hf' : ∀ r ∈ Set.Ioo 0 S.L, HasDerivAt (schwF' S) (schwF'' S r) r := by
    intro r hr
    have hr0 := hr.1.ne'
    have h := (hasDerivAt_const r S.L).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr0)
    have hfun : schwF' S = fun y => S.L / y ^ 2 := rfl
    rw [hfun]
    convert h using 1
    simp only [schwF'']
    field_simp
    ring
  exact
    { isOpen := isOpen_Ioo
      ne := fun r hr => hr.1.ne'
      da := hf
      da' := hf'
      db := fun r hr => by
        have h := (hf r hr).inv (hF r hr)
        convert h using 1
        · funext x; simp [rulerOf]
        · simp [rulerOf']; ring
      db' := fun r hr => by
        have hfr := hF r hr
        have h := ((hf' r hr).div ((hf r hr).fun_pow 2) (pow_ne_zero 2 hfr)).neg
        convert h using 1
        · funext y; simp [rulerOf']
        · unfold rulerOf''
          field_simp
          ring
      nea := hF
      neb := fun r hr => by unfold rulerOf; exact one_div_ne_zero (hF r hr) }

/-- Inside `L` the continued form's Einstein tensor, from PROOF-1's definitions, is zero at every
place: general relativity reads no source there. -/
theorem continued_einstein_zero (S : Setting) (x : X4) (hx : x ∈ shellOn (Set.Ioo 0 S.L))
    (μ ν : Fin 4) : einstein (continuedMetric S) x μ ν = 0 := by
  obtain ⟨h1, hs⟩ := shell_facts hx
  have hr := h1.1.ne'
  have hF := (schwF_neg S (x 1) h1.1 h1.2).ne
  have hLe : S.L = x 1 * (1 - schwF S (x 1)) := by
    unfold schwF
    field_simp <;> ring
  have e1 : sGtt (rulerOf (schwF S)) (rulerOf' (schwF S) (schwF' S)) (x 1) = 0 := by
    simp only [sGtt, rulerOf, rulerOf', schwF']
    rw [hLe]
    field_simp
    ring
  have e2 : sGrr (schwF S) (schwF' S) (rulerOf (schwF S)) (x 1) = 0 := by
    simp only [sGrr, rulerOf, schwF']
    rw [hLe]
    field_simp
    ring
  have e3 : sGth (schwF S) (schwF' S) (schwF'' S) (rulerOf (schwF S))
      (rulerOf' (schwF S) (schwF' S)) (x 1) = 0 := by
    simp only [sGth, rulerOf, rulerOf', schwF', schwF'']
    rw [hLe]
    field_simp
    ring
  rw [einstein_still S.c (stillData_continued S) S.hc.ne' x hx, e1, e2, e3]
  split_ifs with h
  · subst h
    fin_cases μ <;> simp
  · rfl

/-- **The continued form inside `L`.** Its Einstein tensor is zero there; with the source zero,
general relativity's conservation holds there; and every source read from it by `G = κT` is
zero there. -/
theorem continued_source_zero (S : Setting) (κ : ℝ) (hκ : κ ≠ 0) :
    (∀ x ∈ shellOn (Set.Ioo 0 S.L), ∀ μ ν, einstein (continuedMetric S) x μ ν = 0) ∧
    GRConserves κ (continuedMetric S) 0 (shellOn (Set.Ioo 0 S.L)) ∧
    ∀ T : X4 → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ x ∈ shellOn (Set.Ioo 0 S.L), ∀ μ ν, einstein (continuedMetric S) x μ ν =
        κ * KnownFalse.lower (continuedMetric S) T x μ ν) →
      ∀ x ∈ shellOn (Set.Ioo 0 S.L), T x = 0 := by
  refine ⟨continued_einstein_zero S,
    ⟨fun x hx μ ν => by rw [continued_einstein_zero S x hx, lower_zero, mul_zero],
      fun x _ ν => covDiv_zero _ x ν⟩, fun T hT x hx => ?_⟩
  rw [source_read_still κ S.c hκ S.hc.ne' (stillData_continued S) T x hx (hT x hx)]
  ext μ ν
  simp only [grSource, Matrix.of_apply, Matrix.zero_apply]
  rw [einsteinUp_still_div S.c (stillData_continued S) S.hc.ne' x hx]
  rw [continued_einstein_zero S x hx]
  simp

/-! ## 9. GRC-4: general relativity's second test, the total inside a closed surface

General relativity's second form of its conservation test (comparison side, IMPORT): the
counted force through every closed surface equals the count inside; in empty space, on the held
rulers `h`, `Δ_h f = 0`, which is its `R₀₀ = 0` (CF-13, CF-14); and far away the total
`|x|(1 − F) → Σₐ Lₐ` (SB-10). A closed surface reads only the total inside it. The conservation
laws ask, at each place, that each frame's law hold the counts that frame reads (SB-2 to SB-4).
The clock below, a point dipole at one body, passes the first and fails the second. -/

/-- `Lₐ = 2G𝓜ₐ/c²`, the length of each body's complete count. -/
noncomputable def countLength {ι : Type*} (c G : ℝ) (Mₐ : ι → ℝ) (a : ι) : ℝ :=
  2 * G * Mₐ a / c ^ 2

/-- A point dipole of strength `ε` at `p`, along the first axis of the grid:
`ε (x − p)₁/|x − p|³`. -/
noncomputable def dipole (ε : ℝ) (p : E3) (y : E3) : ℝ := ε * (y 0 - p 0) / gridDist y p ^ 3

/-- The clock with a point dipole at the body `bb`:
`F_d(x) = 1 − Σₐ Lₐ/|x − xₐ| + ε (x − x_bb)₁/|x − x_bb|³`. -/
noncomputable def dipoleClock {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (bb : ι)
    (ε : ℝ) (y : E3) : ℝ :=
  pointSum L X y + dipole ε (X bb) y

/-- Its clock rate `f = √F_d`. -/
noncomputable def dipoleRoot {ι : Type*} [Fintype ι] (c G : ℝ) (Mₐ : ι → ℝ) (X : ι → E3)
    (bb : ι) (ε : ℝ) (y : E3) : ℝ :=
  Real.sqrt (dipoleClock (countLength c G Mₐ) X bb ε y)

/-- The f · dr clock rate `√F`, `F = 1 − Σₐ Lₐ/|x − xₐ|` (SB-4). -/
noncomputable def fdrRoot {ι : Type*} [Fintype ι] (c G : ℝ) (Mₐ : ι → ℝ) (X : ι → E3)
    (y : E3) : ℝ :=
  Real.sqrt (pointSum (countLength c G Mₐ) X y)

theorem update_zero_apply (x : E3) (i : Fin 3) (s : ℝ) :
    Function.update x i s 0 = if i = 0 then s else x 0 := by
  by_cases h : i = 0
  · subst h
    simp
  · simp [Function.update_apply, h, Ne.symm h]

theorem hasDerivAt_update_zero (x : E3) (i : Fin 3) (c t : ℝ) :
    HasDerivAt (fun s => Function.update x i s 0 - c) (if i = 0 then 1 else 0) t := by
  by_cases h : i = 0
  · subst h
    simpa using (hasDerivAt_id' t).sub_const c
  · have hfun : (fun s => Function.update x i s 0 - c) = fun _ => x 0 - c := by
      funext s
      rw [update_zero_apply, if_neg h]
    rw [hfun, if_neg h]
    exact hasDerivAt_const t _

theorem line_dipole (ε : ℝ) (p x : E3) (i : Fin 3) (s : ℝ) :
    dipole ε p (Function.update x i s) =
      ε * (Function.update x i s 0 - p 0) * ip (p i) (restSq x p i) s ^ 3 := by
  unfold dipole gridDist ip
  rw [line_sq, inv_pow, div_eq_mul_inv]

theorem hasDerivAt_dipLine (ε δ : ℝ) (w : ℝ → ℝ) (P Q t : ℝ) (hw : HasDerivAt w δ t)
    (h : 0 < uf P Q t) :
    HasDerivAt (fun s => ε * w s * ip P Q s ^ 3)
      (ε * (δ * ip P Q t ^ 3 - 3 * w t * (t - P) * ip P Q t ^ 5)) t := by
  have hip := hasDerivAt_ip P Q t h
  have h1 := (hw.const_mul ε).mul (hip.fun_pow 3)
  convert h1 using 1
  norm_num
  ring

theorem hasDerivAt_dipLine' (ε δ : ℝ) (w : ℝ → ℝ) (P Q t : ℝ) (hw : HasDerivAt w δ t)
    (h : 0 < uf P Q t) :
    HasDerivAt (fun s => ε * (δ * ip P Q s ^ 3 - 3 * w s * (s - P) * ip P Q s ^ 5))
      (ε * (-6 * δ * (t - P) * ip P Q t ^ 5 - 3 * w t * ip P Q t ^ 5 +
        15 * w t * (t - P) ^ 2 * ip P Q t ^ 7)) t := by
  have hip := hasDerivAt_ip P Q t h
  have h1 := (hip.fun_pow 3).const_mul δ
  have h2 := ((hw.const_mul 3).mul ((hasDerivAt_id' t).sub_const P)).mul (hip.fun_pow 5)
  have h3 := (h1.sub h2).const_mul ε
  have e3 : (3 : ℕ) - 1 = 2 := rfl
  have e5 : (5 : ℕ) - 1 = 4 := rfl
  convert h3 using 1
  simp only [Pi.mul_apply, Pi.sub_apply, Nat.cast_ofNat, e3, e5]
  ring

/-- The dipole along the grid line `i` through `x`: its first derivative near `x i`, and the
derivative of that at `x i`. -/
theorem dipole_line_facts (ε : ℝ) (p x : E3) (hx : x ≠ p) (i : Fin 3) :
    (∀ᶠ t in 𝓝 (x i), HasDerivAt (fun s => dipole ε p (Function.update x i s))
      (ε * ((if i = 0 then 1 else 0) * ip (p i) (restSq x p i) t ^ 3 -
        3 * (Function.update x i t 0 - p 0) * (t - p i) * ip (p i) (restSq x p i) t ^ 5)) t) ∧
    HasDerivAt (fun t => ε * ((if i = 0 then 1 else 0) * ip (p i) (restSq x p i) t ^ 3 -
        3 * (Function.update x i t 0 - p 0) * (t - p i) * ip (p i) (restSq x p i) t ^ 5))
      (ε * (-6 * (if i = 0 then 1 else 0) * (x i - p i) * ip (p i) (restSq x p i) (x i) ^ 5 -
        3 * (Function.update x i (x i) 0 - p 0) * ip (p i) (restSq x p i) (x i) ^ 5 +
        15 * (Function.update x i (x i) 0 - p 0) * (x i - p i) ^ 2 *
          ip (p i) (restSq x p i) (x i) ^ 7)) (x i) := by
  have hu : 0 < uf (p i) (restSq x p i) (x i) := by
    rw [uf_self]
    exact gridDist_sq_pos x p hx
  have hline : (fun s => dipole ε p (Function.update x i s)) =
      fun s => ε * (Function.update x i s 0 - p 0) * ip (p i) (restSq x p i) s ^ 3 :=
    funext fun s => line_dipole ε p x i s
  rw [hline]
  constructor
  · have hc : Continuous (uf (p i) (restSq x p i)) := by unfold uf; fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hu)] with t ht
    exact hasDerivAt_dipLine ε _ (fun s => Function.update x i s 0 - p 0) (p i) (restSq x p i) t
      (hasDerivAt_update_zero x i (p 0) t) ht
  · exact hasDerivAt_dipLine' ε _ (fun s => Function.update x i s 0 - p 0) (p i)
      (restSq x p i) (x i) (hasDerivAt_update_zero x i (p 0) (x i)) hu

/-- The sum of the bodies along the grid line `i` through `x` (as in CF-7). -/
theorem pointSum_line_facts {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (x : E3)
    (hx : ∀ a, x ≠ X a) (i : Fin 3) :
    (∀ᶠ t in 𝓝 (x i), HasDerivAt (fun s => pointSum L X (Function.update x i s))
      (-∑ a, L a * (-(t - X a i) * ip (X a i) (restSq x (X a) i) t ^ 3)) t) ∧
    HasDerivAt (fun t => -∑ a, L a * (-(t - X a i) * ip (X a i) (restSq x (X a) i) t ^ 3))
      (-∑ a, L a * (-(ip (X a i) (restSq x (X a) i) (x i) ^ 3) +
        3 * (x i - X a i) ^ 2 * ip (X a i) (restSq x (X a) i) (x i) ^ 5)) (x i) := by
  have hu : ∀ a, 0 < uf (X a i) (restSq x (X a) i) (x i) := fun a => by
    rw [uf_self]; exact gridDist_sq_pos x (X a) (hx a)
  have hline : (fun s => pointSum L X (Function.update x i s)) =
      fun s => 1 - ∑ a, L a * ip (X a i) (restSq x (X a) i) s :=
    funext fun s => line_pointSum L X x i s
  rw [hline]
  constructor
  · have hev : ∀ᶠ t in 𝓝 (x i), ∀ a, 0 < uf (X a i) (restSq x (X a) i) t := by
      rw [Filter.eventually_all]
      intro a
      have hc : Continuous (uf (X a i) (restSq x (X a) i)) := by unfold uf; fun_prop
      exact hc.continuousAt.eventually (lt_mem_nhds (hu a))
    filter_upwards [hev] with t ht
    have := (HasDerivAt.sum (u := Finset.univ) fun a _ =>
      (hasDerivAt_ip (X a i) (restSq x (X a) i) t (ht a)).const_mul (L a)).const_sub 1
    convert this using 1 <;> (try funext s) <;> simp
  · have := (HasDerivAt.sum (u := Finset.univ) fun a _ =>
      (hasDerivAt_ip' (X a i) (restSq x (X a) i) (x i) (hu a)).const_mul (L a)).neg
    convert this using 1 <;> (try funext s) <;> simp

/-- A point dipole has `∇²(ε (x − p)₁/|x − p|³) = 0` in the grid, off `p`. -/
theorem lap3_dipole (ε : ℝ) (p x : E3) (hx : x ≠ p) : lap3 (dipole ε p) x = 0 := by
  have hd2 : ∀ i, d2 (dipole ε p) x i =
      ε * (-6 * (if i = 0 then 1 else 0) * (x i - p i) * ip (p i) (restSq x p i) (x i) ^ 5 -
        3 * (Function.update x i (x i) 0 - p 0) * ip (p i) (restSq x p i) (x i) ^ 5 +
        15 * (Function.update x i (x i) 0 - p 0) * (x i - p i) ^ 2 *
          ip (p i) (restSq x p i) (x i) ^ 7) := by
    intro i
    obtain ⟨h1, h2⟩ := dipole_line_facts ε p x hx i
    exact deriv2_of_hasDerivAt h1 h2
  have hw : ∀ i, ip (p i) (restSq x p i) (x i) = (Real.sqrt (∑ j, (x j - p j) ^ 2))⁻¹ :=
    fun i => by unfold ip; rw [uf_self]
  have e0 : (if (0 : Fin 3) = 0 then (1 : ℝ) else 0) = 1 := if_pos rfl
  have e1 : (if (1 : Fin 3) = 0 then (1 : ℝ) else 0) = 0 := if_neg (by decide)
  have e2 : (if (2 : Fin 3) = 0 then (1 : ℝ) else 0) = 0 := if_neg (by decide)
  have hpos := gridDist_sq_pos x p hx
  have hsq : Real.sqrt (∑ j, (x j - p j) ^ 2) ^ 2 = ∑ j, (x j - p j) ^ 2 := Real.sq_sqrt hpos.le
  unfold lap3
  simp only [hd2, hw, Function.update_eq_self]
  set t := (Real.sqrt (∑ j, (x j - p j) ^ 2))⁻¹ with ht
  have hkey : (∑ j, (x j - p j) ^ 2) * t ^ 2 = 1 := by
    rw [ht, inv_pow, hsq]
    exact mul_inv_cancel₀ hpos.ne'
  rw [Fin.sum_univ_three, e0, e1, e2]
  rw [Fin.sum_univ_three] at hkey
  linear_combination (15 * ε * (x 0 - p 0) * t ^ 5) * hkey

/-- **GRC-4 (1), the test passes in the grid.** The dipole clock has `∇²F_d = 0` at every place
off the bodies (CF-7 for the sum, `lap3_dipole` for the dipole). -/
theorem lap3_dipoleClock {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (bb : ι) (ε : ℝ)
    (x : E3) (hx : ∀ a, x ≠ X a) : lap3 (dipoleClock L X bb ε) x = 0 := by
  have hd2 : ∀ i, d2 (dipoleClock L X bb ε) x i =
      d2 (pointSum L X) x i + d2 (dipole ε (X bb)) x i := by
    intro i
    obtain ⟨hP1, hP2⟩ := pointSum_line_facts L X x hx i
    obtain ⟨hD1, hD2⟩ := dipole_line_facts ε (X bb) x (hx bb) i
    unfold d2
    rw [deriv2_of_hasDerivAt hP1 hP2, deriv2_of_hasDerivAt hD1 hD2]
    exact deriv2_of_hasDerivAt ((hP1.and hD1).mono fun t ht => ht.1.add ht.2) (hP2.add hD2)
  have h1 := lap3_pointSum L X x hx
  have h2 := lap3_dipole ε (X bb) x (hx bb)
  unfold lap3 at h1 h2 ⊢
  simp only [hd2, Finset.sum_add_distrib, h1, h2, add_zero]

/-- The dipole's gradient along each grid direction. -/
noncomputable def gradDip (ε : ℝ) (p y : E3) (i : Fin 3) : ℝ :=
  ε * ((if i = 0 then 1 else 0) / gridDist y p ^ 3 -
    3 * (y 0 - p 0) * (y i - p i) / gridDist y p ^ 5)

theorem hasDerivAt_line_dipole (ε : ℝ) (p y : E3) (hy : y ≠ p) (i : Fin 3) :
    HasDerivAt (fun s => dipole ε p (Function.update y i s)) (gradDip ε p y i) (y i) := by
  have h := (dipole_line_facts ε p y hy i).1.self_of_nhds
  convert h using 1
  have hw : ip (p i) (restSq y p i) (y i) = (gridDist y p)⁻¹ := by
    unfold ip gridDist
    rw [uf_self]
  rw [hw, Function.update_eq_self]
  unfold gradDip
  ring

/-- The dipole clock's gradient along each grid direction. -/
noncomputable def dipoleGrad {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (bb : ι)
    (ε : ℝ) (y : E3) (j : Fin 3) : ℝ :=
  gradPS L X y j + gradDip ε (X bb) y j

/-- **GRC-4 (1), the test passes on the held rulers.** In every open region free of the bodies
where `F_d > 0` and the force is not zero, `Δ_h f = 0` for `f = √F_d` (CF-13): general
relativity's `R₀₀ = 0` in empty space (IMPORT: the identity `R₀₀ = f Δ_h f` is not formalized). -/
theorem dipole_held_lapBeltrami {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (bb : ι)
    (ε : ℝ) (W : Set E3) (hW : IsOpen W) (hmass : ∀ y ∈ W, ∀ a, y ≠ X a)
    (hpos : ∀ y ∈ W, 0 < dipoleClock L X bb ε y)
    (hforce : ∀ y ∈ W, 0 < ∑ j, dipoleGrad L X bb ε y j ^ 2) (x : E3) (hx : x ∈ W) :
    lapBeltrami (heldRulers (dipoleClock L X bb ε))
      (fun y => Real.sqrt (dipoleClock L X bb ε y)) x = 0 := by
  have h := held_lapBeltrami (dipoleClock L X bb ε) (dipoleGrad L X bb ε) W hW x hx hpos hforce
    (fun y hy i => (hasDerivAt_line_pointSum L X y (hmass y hy) i).add
      (hasDerivAt_line_dipole ε (X bb) y (hmass y hy bb) i))
  rw [h, lap3_dipoleClock L X bb ε x (hmass x hx), zero_div, mul_zero]

theorem tendsto_gridDist_cocompact (p : E3) :
    Tendsto (fun x => gridDist x p) (cocompact E3) atTop := by
  have h1 : Tendsto (fun x : E3 => ‖x‖ - ‖p‖) (cocompact E3) atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_norm_cocompact_atTop
  refine tendsto_atTop_mono (fun x => ?_) h1
  have := norm_sub_le_gridDist x p
  have := norm_sub_norm_le x p
  linarith

theorem abs_dipole_le (ε : ℝ) (p x : E3) (hd : 0 < gridDist x p) :
    |dipole ε p x| ≤ |ε| * (gridDist x p)⁻¹ ^ 2 := by
  have hw : |x 0 - p 0| ≤ gridDist x p := by
    unfold gridDist
    apply Real.abs_le_sqrt
    exact Finset.single_le_sum (f := fun j => (x j - p j) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ 0)
  unfold dipole
  rw [abs_div, abs_mul, abs_of_pos (pow_pos hd 3), div_le_iff₀ (pow_pos hd 3)]
  calc |ε| * |x 0 - p 0| ≤ |ε| * gridDist x p := by gcongr
    _ = |ε| * (gridDist x p)⁻¹ ^ 2 * gridDist x p ^ 3 := by field_simp <;> ring

theorem tendsto_dipole_zero (ε : ℝ) (p : E3) : Tendsto (dipole ε p) (cocompact E3) (𝓝 0) := by
  have hd := tendsto_gridDist_cocompact p
  have hb : Tendsto (fun x => |ε| * (gridDist x p)⁻¹ ^ 2) (cocompact E3) (𝓝 0) := by
    have := (hd.inv_tendsto_atTop.pow 2).const_mul |ε|
    simpa using this
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hd.eventually_gt_atTop 0] with x hx
  rw [Real.norm_eq_abs]
  exact abs_dipole_le ε p x hx

theorem far_dipole (ε : ℝ) (p : E3) :
    Tendsto (fun x => gridDist x 0 * dipole ε p x) (cocompact E3) (𝓝 0) := by
  have hd := tendsto_gridDist_cocompact p
  have hb : Tendsto (fun x => |ε| * ((gridDist x p)⁻¹ + gridDist p 0 * (gridDist x p)⁻¹ ^ 2))
      (cocompact E3) (𝓝 0) := by
    have h1 := hd.inv_tendsto_atTop
    have := (h1.add ((h1.pow 2).const_mul (gridDist p 0))).const_mul |ε|
    simpa using this
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hd.eventually_gt_atTop 0] with x hx
  have h0 : 0 ≤ gridDist x 0 := Real.sqrt_nonneg _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  have hdip := abs_dipole_le ε p x hx
  have htri : gridDist x 0 ≤ gridDist x p + gridDist p 0 := gridDist_triangle x p 0
  calc gridDist x 0 * |dipole ε p x|
      ≤ (gridDist x p + gridDist p 0) * (|ε| * (gridDist x p)⁻¹ ^ 2) :=
        mul_le_mul htri hdip (abs_nonneg _)
          (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = |ε| * ((gridDist x p)⁻¹ + gridDist p 0 * (gridDist x p)⁻¹ ^ 2) := by
        field_simp

/-- **GRC-4 (1), the far count.** Far from every body `|x|(1 − F_d) → Σₐ Lₐ`: the same total as
the sum's (SB-10). -/
theorem dipoleClock_far_total {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (bb : ι)
    (ε : ℝ) :
    Tendsto (fun x => gridDist x 0 * (1 - dipoleClock L X bb ε x)) (cocompact E3)
      (𝓝 (∑ a, L a)) := by
  have h := (far_total L X).sub (far_dipole ε (X bb))
  rw [sub_zero] at h
  refine (tendsto_congr' ?_).mp h
  filter_upwards with x
  unfold dipoleClock
  ring

/-- The ray from `p` along the first grid axis, `p + t e₁`. -/
noncomputable def ray (p : E3) (t : ℝ) : E3 := Function.update p 0 (p 0 + t)

theorem ray_apply_zero (p : E3) (t : ℝ) : ray p t 0 = p 0 + t := by
  simp [ray]

theorem tendsto_ray (p : E3) : Tendsto (ray p) atTop (cocompact E3) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  have h : Tendsto (fun t : ℝ => p 0 + t) atTop atTop :=
    tendsto_atTop_add_const_left _ (p 0) tendsto_id
  refine tendsto_atTop_mono (fun t => ?_) h
  calc p 0 + t ≤ |p 0 + t| := le_abs_self _
    _ = ‖ray p t 0‖ := by rw [ray_apply_zero, Real.norm_eq_abs]
    _ ≤ ‖ray p t‖ := norm_le_pi_norm (ray p t) 0

theorem gridDist_ray (p : E3) (t : ℝ) : gridDist (ray p t) p = |t| := by
  unfold gridDist ray
  simp [Fin.sum_univ_three, Function.update_apply, Real.sqrt_sq_eq_abs]

theorem dipole_ray (ε : ℝ) (p : E3) (t : ℝ) (ht : 0 < t) :
    dipole ε p (ray p t) = ε / t ^ 2 := by
  unfold dipole
  rw [gridDist_ray, abs_of_pos ht, ray_apply_zero]
  field_simp
  ring

theorem hasDerivAt_ray (p : E3) (t : ℝ) : HasDerivAt (ray p) (Pi.single 0 1) t := by
  rw [hasDerivAt_pi]
  intro j
  fin_cases j
  · simpa [ray] using (hasDerivAt_id' t).const_add (p 0)
  · simpa [ray] using hasDerivAt_const t (p 1)
  · simpa [ray] using hasDerivAt_const t (p 2)

/-- The bodies' terms of each frame's law, `Σₐ (G𝓜ₐ/|y − xₐ|³)(y − xₐ)·`, as a linear map
(SB-2's `hlaw` without the factor `1/fⁿ`). -/
noncomputable def lawSum {ι : Type*} [Fintype ι] (G : ℝ) (Mₐ : ι → ℝ) (X : ι → E3) (y : E3) :
    E3 →L[ℝ] ℝ :=
  ∑ a, (G * Mₐ a / gridDist y (X a) ^ 3) •
    ∑ i, (y i - X a i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i

theorem gradSum_eq_lawSum {ι : Type*} [Fintype ι] (c G : ℝ) (Mₐ : ι → ℝ) (X : ι → E3)
    (y : E3) : gradSum (countLength c G Mₐ) X y = (2 / c ^ 2) • lawSum G Mₐ X y := by
  unfold gradSum lawSum countLength
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul]
  congr 1
  ring

/-- SB-4's hypotheses for the clock rate `f`, at every place of the ray from `p` beyond `T`:
premise 3's clock step (`hstep`), each observer's law with the amounts of energy it reads, `𝓜/f`
(`hlaw`), and the clock rate tending to A's at infinite distance (`hfar`). -/
def CountLawOnRay {ι : Type*} [Fintype ι] (c G : ℝ) (Mₐ : ι → ℝ) (X : ι → E3) (f : E3 → ℝ)
    (gHold : E3 → E3 →L[ℝ] ℝ) (p : E3) (T : ℝ) : Prop :=
  (∀ t, T < t → HasFDerivAt f ((1 / c ^ 2) • gHold (ray p t)) (ray p t)) ∧
  (∀ t, T < t → gHold (ray p t) = (1 / f (ray p t) ^ 1) • lawSum G Mₐ X (ray p t)) ∧
  Tendsto f (cocompact E3) (𝓝 1)

/-- SB-4's hypotheses `hstep`, `hlaw` (`n = 1`) and `hfar`, word for word, at every place off
the bodies. -/
def CountLawEverywhere {ι : Type*} [Fintype ι] (c G : ℝ) (Mₐ : ι → ℝ) (X : ι → E3)
    (f : E3 → ℝ) (gHold : E3 → E3 →L[ℝ] ℝ) : Prop :=
  (∀ x, (∀ a, x ≠ X a) → HasFDerivAt f ((1 / c ^ 2) • gHold x) x) ∧
  (∀ x, (∀ a, x ≠ X a) → gHold x = (1 / f x ^ 1) •
      ∑ a, (G * Mₐ a / gridDist x (X a) ^ 3) •
        ∑ i, (x i - X a i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) ∧
  Tendsto f (cocompact E3) (𝓝 1)

theorem eventually_ray_off {ι : Type*} [Fintype ι] (X : ι → E3) (p : E3) :
    ∀ᶠ t in atTop, ∀ a, ray p t ≠ X a := by
  rw [Filter.eventually_all]
  intro a
  have := (tendsto_ray p).eventually (isCompact_singleton (x := X a)).compl_mem_cocompact
  filter_upwards [this] with t ht
  exact ht

/-- **GRC-4 (2), the count fails.** For the dipole clock `f = √F_d` (`ε ≠ 0`) there is no holding
acceleration with which premise 3's clock step and each frame's law with the counts it reads
(`n = 1`) hold along the ray from the body beyond any `T`, with the clock at A's rate far away. -/
theorem dipole_fails_count_on_ray {ι : Type*} [Fintype ι] (c G : ℝ) (hc : c ≠ 0)
    (Mₐ : ι → ℝ) (X : ι → E3) (bb : ι) (ε : ℝ) (hε : ε ≠ 0) (T : ℝ)
    (gHold : E3 → E3 →L[ℝ] ℝ) :
    ¬ CountLawOnRay c G Mₐ X (dipoleRoot c G Mₐ X bb ε) gHold (X bb) T := by
  rintro ⟨hstep, hlaw, hfar⟩
  have hFlim : Tendsto (dipoleClock (countLength c G Mₐ) X bb ε) (cocompact E3) (𝓝 1) := by
    have := (pointSum_tendsto_one (countLength c G Mₐ) X).add (tendsto_dipole_zero ε (X bb))
    rw [add_zero] at this
    exact this
  have hev : ∀ᶠ t in atTop, (∀ a, ray (X bb) t ≠ X a) ∧
      0 < dipoleClock (countLength c G Mₐ) X bb ε (ray (X bb) t) ∧ T < t ∧ 0 < t :=
    (eventually_ray_off X (X bb)).and
      (((hFlim.comp (tendsto_ray (X bb))).eventually (lt_mem_nhds one_pos)).and
        ((eventually_gt_atTop T).and (eventually_gt_atTop 0)))
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp hev
  have hv : ∀ r, t₀ < r → HasDerivAt (fun r => pointSum (countLength c G Mₐ) X (ray (X bb) r))
      (((2 / c ^ 2) • lawSum G Mₐ X (ray (X bb) r)) (Pi.single 0 1)) r := by
    intro r hr
    obtain ⟨hoff, -, -, -⟩ := ht₀ r hr.le
    have h := (hasFDerivAt_pointSum (countLength c G Mₐ) X (ray (X bb) r) hoff).comp_hasDerivAt
      r (hasDerivAt_ray (X bb) r)
    rw [gradSum_eq_lawSum] at h
    exact h
  have hu : ∀ r, t₀ < r → HasDerivAt (fun r => dipoleRoot c G Mₐ X bb ε (ray (X bb) r) ^ 2)
      (((2 / c ^ 2) • lawSum G Mₐ X (ray (X bb) r)) (Pi.single 0 1)) r := by
    intro r hr
    obtain ⟨-, hpos, hT, -⟩ := ht₀ r hr.le
    have hf0 : dipoleRoot c G Mₐ X bb ε (ray (X bb) r) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have h1 := (hstep r hT).comp_hasDerivAt r (hasDerivAt_ray (X bb) r)
    have h2 := h1.mul h1
    convert h2 using 1
    · funext s
      simp only [Function.comp_apply, Pi.mul_apply]
      ring
    · rw [hlaw r hT]
      simp only [Function.comp_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, pow_one]
      field_simp
      ring
  have hulim : Tendsto (fun r => dipoleRoot c G Mₐ X bb ε (ray (X bb) r) ^ 2) atTop (𝓝 1) := by
    have := (hfar.comp (tendsto_ray (X bb))).pow 2
    simpa using this
  have hvlim : Tendsto (fun r => pointSum (countLength c G Mₐ) X (ray (X bb) r)) atTop (𝓝 1) :=
    (pointSum_tendsto_one _ X).comp (tendsto_ray (X bb))
  have heq := eqOn_of_hasDerivAt_of_tendsto t₀ 1 _ _ _ hu hv hulim hvlim
  have hr : t₀ < t₀ + 1 := by linarith
  obtain ⟨-, hpos, -, hr0⟩ := ht₀ (t₀ + 1) hr.le
  have h := heq (t₀ + 1) hr
  simp only [dipoleRoot] at h
  rw [Real.sq_sqrt hpos.le] at h
  unfold dipoleClock at h
  rw [dipole_ray ε (X bb) (t₀ + 1) hr0] at h
  have h3 : ε / (t₀ + 1) ^ 2 = 0 := by linarith
  rcases div_eq_zero_iff.mp h3 with h4 | h4
  · exact hε h4
  · exact pow_ne_zero 2 hr0.ne' h4

/-- **GRC-4 (2), in SB-4's words.** No holding acceleration gives SB-4's `hstep`, `hlaw`
(`n = 1`) and `hfar` for the dipole clock. (Implied by `dipole_fails_count_on_ray`, which asks
for them only along one ray.) -/
theorem dipole_fails_count {ι : Type*} [Fintype ι] (c G : ℝ) (hc : c ≠ 0) (Mₐ : ι → ℝ)
    (X : ι → E3) (bb : ι) (ε : ℝ) (hε : ε ≠ 0) (gHold : E3 → E3 →L[ℝ] ℝ) :
    ¬ CountLawEverywhere c G Mₐ X (dipoleRoot c G Mₐ X bb ε) gHold := by
  rintro ⟨hstep, hlaw, hfar⟩
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (eventually_ray_off X (X bb))
  exact dipole_fails_count_on_ray c G hc Mₐ X bb ε hε T gHold
    ⟨fun t ht => hstep _ (hT t ht.le), fun t ht => hlaw _ (hT t ht.le), hfar⟩

/-- **GRC-4 (3), the count's hypotheses are not empty.** The f · dr clock `√F` meets them along
the same ray, with the holding acceleration `g = c² ∇√F`. -/
theorem fdr_passes_count_on_ray {ι : Type*} [Fintype ι] (c G : ℝ) (hc : c ≠ 0) (Mₐ : ι → ℝ)
    (X : ι → E3) (p : E3) :
    ∃ (T : ℝ) (gHold : E3 → E3 →L[ℝ] ℝ), CountLawOnRay c G Mₐ X (fdrRoot c G Mₐ X) gHold p T := by
  have hev : ∀ᶠ t in atTop, (∀ a, ray p t ≠ X a) ∧
      0 < pointSum (countLength c G Mₐ) X (ray p t) :=
    (eventually_ray_off X p).and
      (((pointSum_tendsto_one (countLength c G Mₐ) X).comp (tendsto_ray p)).eventually
        (lt_mem_nhds one_pos))
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev
  have e : ∀ A : E3 →L[ℝ] ℝ, (1 / c ^ 2) • (c ^ 2 • A) = A := fun A => by
    rw [smul_smul, one_div, inv_mul_cancel₀ (pow_ne_zero 2 hc), one_smul]
  refine ⟨T, fun y => (c ^ 2) • ((1 / (2 * Real.sqrt (pointSum (countLength c G Mₐ) X y))) •
    gradSum (countLength c G Mₐ) X y), fun t ht => ?_, fun t ht => ?_, ?_⟩
  · obtain ⟨hoff, hpos⟩ := hT t ht.le
    have h := (hasFDerivAt_pointSum (countLength c G Mₐ) X (ray p t) hoff).sqrt hpos.ne'
    simp only [e]
    exact h
  · obtain ⟨hoff, hpos⟩ := hT t ht.le
    have hs : Real.sqrt (pointSum (countLength c G Mₐ) X (ray p t)) ≠ 0 :=
      (Real.sqrt_pos.mpr hpos).ne'
    simp only [gradSum_eq_lawSum, smul_smul]
    congr 1
    simp only [fdrRoot, pow_one]
    field_simp
  · have := (pointSum_tendsto_one (countLength c G Mₐ) X).sqrt
    rw [Real.sqrt_one] at this
    exact this

/-- **GRC-4.** General relativity's second test (the total inside every closed surface; `Δ_h f = 0`
in empty space, its `R₀₀ = 0`; the same far total) passes the dipole clock, which no frame's law
with the counts it reads gives; the count's hypotheses are met by the f · dr clock on the same
ray. -/
theorem closed_surface_test_passes_without_count {ι : Type*} [Fintype ι] (c G : ℝ) (hc : c ≠ 0)
    (Mₐ : ι → ℝ) (X : ι → E3) (bb : ι) (ε : ℝ) (hε : ε ≠ 0) :
    (∀ x, (∀ a, x ≠ X a) → lap3 (dipoleClock (countLength c G Mₐ) X bb ε) x = 0) ∧
    (∀ W : Set E3, IsOpen W → (∀ y ∈ W, ∀ a, y ≠ X a) →
      (∀ y ∈ W, 0 < dipoleClock (countLength c G Mₐ) X bb ε y) →
      (∀ y ∈ W, 0 < ∑ j, dipoleGrad (countLength c G Mₐ) X bb ε y j ^ 2) →
      ∀ x ∈ W, lapBeltrami (heldRulers (dipoleClock (countLength c G Mₐ) X bb ε))
        (dipoleRoot c G Mₐ X bb ε) x = 0) ∧
    Tendsto (fun x => gridDist x 0 * (1 - dipoleClock (countLength c G Mₐ) X bb ε x))
      (cocompact E3) (𝓝 (∑ a, countLength c G Mₐ a)) ∧
    (∀ (T : ℝ) (gHold : E3 → E3 →L[ℝ] ℝ),
      ¬ CountLawOnRay c G Mₐ X (dipoleRoot c G Mₐ X bb ε) gHold (X bb) T) ∧
    (∀ gHold : E3 → E3 →L[ℝ] ℝ,
      ¬ CountLawEverywhere c G Mₐ X (dipoleRoot c G Mₐ X bb ε) gHold) ∧
    (∃ (T : ℝ) (gHold : E3 → E3 →L[ℝ] ℝ),
      CountLawOnRay c G Mₐ X (fdrRoot c G Mₐ X) gHold (X bb) T) :=
  ⟨fun x hx => lap3_dipoleClock _ X bb ε x hx,
    fun W hW hmass hpos hforce x hx =>
      dipole_held_lapBeltrami _ X bb ε W hW hmass hpos hforce x hx,
    dipoleClock_far_total _ X bb ε,
    fun T gHold => dipole_fails_count_on_ray c G hc Mₐ X bb ε hε T gHold,
    fun gHold => dipole_fails_count c G hc Mₐ X bb ε hε gHold,
    fdr_passes_count_on_ray c G hc Mₐ X (X bb)⟩

/-! ## 10. GRC-3: the headline -/

/-- **GRC-3, the headline.** General relativity's definition of conservation, zero covariant
divergence of the source that Einstein's equations read from one metric, is incomplete, and it
holds where the conservation laws are violated:

* incomplete. GRC-1: it holds for every round still clock and ruler, and every source read by
  `G = κT` meets it, so it constrains neither. PROOF-1: with the Bianchi identity it does not give
  Einstein's equations.
* violated. GRC-2: it holds for the static constant's clock and ruler, where the source it reads in
  empty space is not zero and the count does not close. T4.8 with the continued form's source:
  inside `L` the continued form's source is zero, so its conservation holds there trivially, and
  the continued form keeps no count, for any ruler. T6.5 and T6.6: with the counts at one moment
  the forces add up to zero, and a force that waits for light changes the momentum at a moment
  (pair forces in a plane: the documents' side, not derived from general relativity's equations).
  GRC-4: its second test, the total inside a closed surface, passes a clock that no frame's law
  with the counts it reads gives, and those laws are met by the f · dr clock. -/
theorem gr_definition_of_conservation_incorrect (S : Setting) (κ : ℝ) (hκ : κ ≠ 0) :
    (∀ (r₀ : ℝ) (N N' N'' B B' B'' : ℝ → ℝ), RoundData N N' N'' B B' B'' r₀ →
      GRConserves κ (roundMetric S.c N B) (grSource κ (roundMetric S.c N B)) (region r₀) ∧
      ∀ T : X4 → Matrix (Fin 4) (Fin 4) ℝ,
        (∀ x ∈ region r₀, ∀ μ ν, einstein (roundMetric S.c N B) x μ ν =
          κ * KnownFalse.lower (roundMetric S.c N B) T x μ ν) →
        GRConserves κ (roundMetric S.c N B) T (region r₀)) ∧
    ¬ ConservationAndBianchiImplyEinstein κ ∧
    ¬ GRConservationClosesCount S κ ∧
    (∀ x ∈ region (S.L / 2), grSource κ (staticMetric S) x 0 0 ≠ 0) ∧
    ((∀ x ∈ shellOn (Set.Ioo 0 S.L), ∀ μ ν, einstein (continuedMetric S) x μ ν = 0) ∧
      GRConserves κ (continuedMetric S) 0 (shellOn (Set.Ioo 0 S.L)) ∧
      ∀ e : ℝ, ¬ ContinuedFormKeepsCount S e) ∧
    (∀ G m₁ m₂ d s : ℝ, 0 < d →
      let x₁ : ℝ × ℝ := (0, 0)
      let xa : ℝ × ℝ := (d, s)
      let xb : ℝ × ℝ := (d, -s)
      let K := G * m₁ * m₂ / d ^ 2
      let q := (1 + s ^ 2 / d ^ 2) ^ (-(3 : ℝ) / 2)
      pairForce G (m₂ / 2) m₁ xa x₁ + pairForce G (m₂ / 2) m₁ xb x₁ = (-(K * q), 0) ∧
      pairForce G m₁ (m₂ / 2) x₁ xa + pairForce G m₁ (m₂ / 2) x₁ xb = (K * q, 0) ∧
      (pairForce G (m₂ / 2) m₁ xa x₁ + pairForce G (m₂ / 2) m₁ xb x₁) +
        (pairForce G m₁ (m₂ / 2) x₁ xa + pairForce G m₁ (m₂ / 2) x₁ xb) = 0) ∧
    (∀ G m₁ m₂ d s : ℝ, 0 < G → 0 < m₁ → 0 < m₂ → 0 < d → s ≠ 0 →
      let x₁ : ℝ × ℝ := (0, 0)
      let xa : ℝ × ℝ := (d, s)
      let xb : ℝ × ℝ := (d, -s)
      let K := G * m₁ * m₂ / d ^ 2
      let q := (1 + s ^ 2 / d ^ 2) ^ (-(3 : ℝ) / 2)
      q < 1 ∧
      pairForce G (m₂ / 2) m₁ xa x₁ + pairForce G (m₂ / 2) m₁ xb x₁ +
          pairForce G m₁ m₂ x₁ (d, 0) = (K * (1 - q), 0) ∧
      K * (1 - q) ≠ 0) ∧
    (∀ (ι : Type) [Fintype ι] (Mₐ : ι → ℝ) (X : ι → E3) (bb : ι) (ε : ℝ), ε ≠ 0 →
      (∀ x, (∀ a, x ≠ X a) → lap3 (dipoleClock (countLength S.c S.G Mₐ) X bb ε) x = 0) ∧
      (∀ W : Set E3, IsOpen W → (∀ y ∈ W, ∀ a, y ≠ X a) →
        (∀ y ∈ W, 0 < dipoleClock (countLength S.c S.G Mₐ) X bb ε y) →
        (∀ y ∈ W, 0 < ∑ j, dipoleGrad (countLength S.c S.G Mₐ) X bb ε y j ^ 2) →
        ∀ x ∈ W, lapBeltrami (heldRulers (dipoleClock (countLength S.c S.G Mₐ) X bb ε))
          (dipoleRoot S.c S.G Mₐ X bb ε) x = 0) ∧
      Tendsto (fun x => gridDist x 0 * (1 - dipoleClock (countLength S.c S.G Mₐ) X bb ε x))
        (cocompact E3) (𝓝 (∑ a, countLength S.c S.G Mₐ a)) ∧
      (∀ (T : ℝ) (gHold : E3 → E3 →L[ℝ] ℝ),
        ¬ CountLawOnRay S.c S.G Mₐ X (dipoleRoot S.c S.G Mₐ X bb ε) gHold (X bb) T) ∧
      (∀ gHold : E3 → E3 →L[ℝ] ℝ,
        ¬ CountLawEverywhere S.c S.G Mₐ X (dipoleRoot S.c S.G Mₐ X bb ε) gHold) ∧
      (∃ (T : ℝ) (gHold : E3 → E3 →L[ℝ] ℝ),
        CountLawOnRay S.c S.G Mₐ X (fdrRoot S.c S.G Mₐ X) gHold (X bb) T)) :=
  ⟨fun _ _ _ _ _ _ _ hD => gr_conservation_holds_identically κ S.c hκ S.hc.ne' hD,
    conservation_and_bianchi_do_not_imply_einstein κ,
    gr_conservation_does_not_close_count S κ hκ,
    fun x hx => static_source_nonzero S κ hκ x hx,
    ⟨(continued_source_zero S κ hκ).1, (continued_source_zero S κ hκ).2.1,
      fun e => schwarzschild_continuation_keeps_no_count S e⟩,
    fun G m₁ m₂ d s hd => forces_at_one_moment_add_to_zero G m₁ m₂ d s hd,
    fun G m₁ m₂ d s hG h₁ h₂ hd hs => delayed_force_changes_momentum G m₁ m₂ d s hG h₁ h₂ hd hs,
    fun _ _ Mₐ X bb ε hε =>
      closed_surface_test_passes_without_count S.c S.G S.hc.ne' Mₐ X bb ε hε⟩

/-! ## Axioms -/

#print axioms roundMetric_eq_stillMetric
#print axioms stillMetric_sep
#print axioms hasDerivAt_sP
#print axioms pd_stillMetric
#print axioms metricInv_still
#print axioms hasDerivAt_sG
#print axioms christoffel_still
#print axioms isOpen_shellOn
#print axioms region_eq_shellOn
#print axioms shell_facts
#print axioms christoffel_still_shell
#print axioms pd_christoffel_still
#print axioms ricci_still
#print axioms scalarCurv_still
#print axioms einstein_still
#print axioms einsteinUp_still
#print axioms stillMetric_diag_ne
#print axioms einsteinUp_still_div
#print axioms lower_still
#print axioms pd_eq_zero_of_line
#print axioms pd_congr
#print axioms pd_fun_r
#print axioms pd_div_const
#print axioms hasDerivAt_sGU1
#print axioms pd_einsteinUp_still
#print axioms covDiv_einsteinUp_still
#print axioms covDiv_grSource
#print axioms covDiv_congr
#print axioms einstein_eq_kappa_lower_grSource
#print axioms source_read_still
#print axioms gr_conservation_holds_identically_still
#print axioms stillData_of_roundData
#print axioms gr_conservation_holds_identically
#print axioms grc_components_curvatures
#print axioms mixedEinstein_round
#print axioms hasDerivAt_grcGrr
#print axioms radial_divergence_identity
#print axioms hasDerivAt_staticN
#print axioms hasDerivAt_staticN'
#print axioms staticClock_pos
#print axioms roundData_static
#print axioms static_L_eq
#print axioms static_grc
#print axioms static_mixedEinstein
#print axioms static_source_nonzero
#print axioms static_count_short
#print axioms gr_conservation_does_not_close_count
#print axioms gr_conservation_passes_where_count_breaks
#print axioms stillData_continued
#print axioms continued_einstein_zero
#print axioms continued_source_zero
#print axioms update_zero_apply
#print axioms hasDerivAt_update_zero
#print axioms line_dipole
#print axioms hasDerivAt_dipLine
#print axioms hasDerivAt_dipLine'
#print axioms dipole_line_facts
#print axioms pointSum_line_facts
#print axioms lap3_dipole
#print axioms lap3_dipoleClock
#print axioms hasDerivAt_line_dipole
#print axioms dipole_held_lapBeltrami
#print axioms tendsto_gridDist_cocompact
#print axioms abs_dipole_le
#print axioms tendsto_dipole_zero
#print axioms far_dipole
#print axioms dipoleClock_far_total
#print axioms ray_apply_zero
#print axioms tendsto_ray
#print axioms gridDist_ray
#print axioms dipole_ray
#print axioms hasDerivAt_ray
#print axioms gradSum_eq_lawSum
#print axioms eventually_ray_off
#print axioms dipole_fails_count_on_ray
#print axioms dipole_fails_count
#print axioms fdr_passes_count_on_ray
#print axioms closed_surface_test_passes_without_count
#print axioms gr_definition_of_conservation_incorrect

end Proofs.GRConservation

