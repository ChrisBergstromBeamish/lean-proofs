import Mathlib
import Proofs.General.DoesNotImply
import Proofs.General.Curvature

/-!
# A general family with a force at every place, as the member of two classes

Module `Proofs.General.Members` (LEAN-D1b, the coordinator's addition of 3 December 2026). Imports
Mathlib, `Proofs.General.DoesNotImply` (`fails_every_kappa_lambda`, `kappa_zero_refutes_class`,
`kappa_zero_refutes_class_lorentzian`, `arrangementMetric`, `covDiv_c_metricInv`) and
`Proofs.General.Curvature` (`still_metric_curvature`, the curvature of `−C²f²dt² + h` for every
clock rate and every rulers). No existing file is changed; no import cycle (both files are
imported here, and neither imports this one).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem; each rests on `propext`, `Classical.choice` and
`Quot.sound` only.

The author (3 December 2026, msg_1187): "I'm nervous about including specific cases. I feel like
this should be a general case."
The author (3 December 2026, msg_1199): "It must cover N bodies of arbitrary shape."

## The family

For every constant `C ≠ 0` and every nonzero continuous linear `ℓ` on the places: the clock rate
`f = exp ∘ ℓ` (`expClock ℓ`) with flat rulers (`flatRulers`), the metric `−C²f² dt² + h`. Its
gradient `∇f = exp(ℓ)·ℓ` is not zero at any place (`t2_member_linear` in `DoesNotImply.lean`): the
family has a force at every place. No numeral picks a member: `ℓ` is every nonzero continuous
linear function on the places (such `ℓ` exist, `exists_clm_ne_zero`), and `C` every nonzero
constant.

## The claims

* `member_einstein`: with `a_i = ℓ(e_i)` the components of the gradient of `ℓ` and
  `|a|² = Σ a_i²`, derived from `still_metric_curvature`: at every point, `G_00 = 0`,
  `G_0i = G_i0 = 0` and `G_ij = |a|² δ_ij − a_i a_j`.
* `member_einstein_not_multiple`: at every point the Einstein tensor is not a multiple of the
  metric.
* `members_fail_every_kappa_lambda`: so `fails_every_kappa_lambda` (REV-8, R8-07) applies to every
  member at every point: for every `c`, the source `c·g⁻¹` has zero covariant divergence and fails
  Einstein's equations for every `κ` and every `Λ` at once, at every point.
* `members_refute_kappa_zero`: for every `Λ`, `G + Λg ≠ 0` at every point, and
  `kappa_zero_refutes_class` and its twin for metrics of signature (−, +, +, +) (REV-8, R8-04)
  apply: PROOF-1's statements with `κ = 0` are refuted by every member of this family, for every
  `Λ`, `Λ = 0` included.

These carry only that the two classes (that of `fails_every_kappa_lambda` and that of
`kappa_zero_refutes_class`) are not empty. The members are not the general statements; the general
statements are in `DoesNotImply.lean`, and section 4 below (REV-10, R10-05; added by LEAN-6E) holds
the class statement for every still arrangement:

* `einstein_multiple_iff`: for every still arrangement of B1's class (`StillArrangement`: every
  clock rate and every rulers of the class) and every place of `V`, the Einstein tensor is a
  multiple of the metric there exactly when
  `E_ij = Ric(h)_ij − (1/f)∇_i∇_j f + (1/f)(Δ_h f) h_ij = 0` for all `i, j`;
* `still_arrangement_fails_every_kappa_lambda`: every still arrangement of the class, at every
  place where some `E_ij ≠ 0`, is in the class of `fails_every_kappa_lambda` there. The family
  above is one instance.

The premise of general relativity these bear on: that a source of zero covariant divergence, with
the contracted Bianchi identity, gives Einstein's equations (T1 of `DoesNotImply.lean`). For every
still arrangement, at every place where `E ≠ 0`, the source `c·g⁻¹`, whose covariant divergence is
zero, fails them for every `κ` and every `Λ` at once, `κ = 0` included.

## Premises, with their labels

* `riemann`, `christoffel`, `ricci`, `scalarCurv`, `einstein`, `metricInv`, `covHess`, `pdS`:
  mathematics, DEFINITION (the author, msg_1223: the mathematical definition of curvature on M3,1).
* `expClock`, `flatRulers`, `arrangementMetric`: DEFINITION.
* `C ≠ 0`, `ℓ ≠ 0`: mathematics (the class of the family).
* Einstein's equations and PROOF-1's statements under test: IMPORT, comparison side, in the
  conclusions only.
* No HINT, no OBSERVED premise.

## What this module does not show

* It does not say which clock rate and rulers an arrangement has (results 6.1 and 6.3).
* The family is a still arrangement with a force at every place, of one direction and with
  `|∇ln f|` the same at every place, flat rulers and no place at infinite distance where `f → 1`:
  it is not N bodies of arbitrary shape. For every still arrangement of B1's class, the Einstein
  tensor at a place is a multiple of the metric exactly when
  `Ric(h)_ij − (1/f)∇_i∇_j f + (1/f)(Δ_h f) h_ij = 0` there (`einstein_multiple_iff`); every still
  arrangement at every place where that tensor is not zero is in the class of
  `fails_every_kappa_lambda` (`still_arrangement_fails_every_kappa_lambda`). For N bodies of
  arbitrary shape that tensor needs their rulers, and which family's rods hold at a place is not
  yet understood for an arbitrary distribution (RULERS_FROM_CYCLES section 7, item 1).
* `flrwT2` is not removed from `DoesNotImply.lean`: that is decided after the review.
-/

open Filter Topology

namespace Proofs.General.Members

open Proofs.KnownFalse
open Proofs.BianchiGeneral
open Proofs.General.DoesNotImply
open Proofs.General.Curvature
open Proofs.FieldEquations

/-! ## 1. The family -/

/-- The clock rate `exp ∘ ℓ`. A definition. -/
noncomputable def expClock (ℓ : E3 →L[ℝ] ℝ) : E3 → ℝ := fun z => Real.exp (ℓ z)

/-- Flat rulers: the identity at every place. A definition. -/
def flatRulers : E3 → Matrix (Fin 3) (Fin 3) ℝ := fun _ => 1

/-- Every member of the family is in the class of `still_metric_curvature`, on all places. -/
theorem stillArrangement_member {C : ℝ} (hC : C ≠ 0) (ℓ : E3 →L[ℝ] ℝ) :
    StillArrangement C (expClock ℓ) flatRulers Set.univ :=
  ⟨hC, isOpen_univ, (Real.contDiff_exp.comp ℓ.contDiff).contDiffOn, fun _ _ => Real.exp_pos _,
    fun _ _ => contDiffOn_const, fun _ _ => Matrix.PosDef.one⟩

/-- The partial derivatives of the clock rate: `∂_b f = f · ℓ(e_b)`. -/
theorem pdS_expClock (ℓ : E3 →L[ℝ] ℝ) (b : Fin 3) :
    pdS b (expClock ℓ) = fun z => ℓ (Pi.single b 1) * expClock ℓ z := by
  funext z
  unfold pdS expClock
  rw [(ℓ.hasFDerivAt (x := z)).exp.fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- The second partial derivatives: `∂_a∂_b f = f · ℓ(e_a) · ℓ(e_b)`. -/
theorem pdS_pdS_expClock (ℓ : E3 →L[ℝ] ℝ) (a b : Fin 3) (z : E3) :
    pdS a (pdS b (expClock ℓ)) z = expClock ℓ z * ℓ (Pi.single a 1) * ℓ (Pi.single b 1) := by
  have hd : DifferentiableAt ℝ (expClock ℓ) z :=
    (Real.differentiable_exp.comp ℓ.differentiable) z
  rw [pdS_expClock, pdS_const_mul hd, pdS_expClock]
  ring

/-- The connection of flat rulers is zero. -/
theorem rulerChr_flat (z : E3) (k i j : Fin 3) : rulerChr flatRulers z k i j = 0 := by
  simp [rulerChr, flatRulers, pdS_const]

/-- The curvature of a constant metric is zero. -/
theorem ricci_const (M : Mat) (x : X4) (μ ν : Fin 4) : ricci (fun _ : X4 => M) x μ ν = 0 := by
  simp [ricci, riemann, christoffel, pd]

/-! ## 2. The Einstein tensor of every member, from `still_metric_curvature` -/

section Member

variable {C : ℝ} (hC : C ≠ 0) (ℓ : E3 →L[ℝ] ℝ)
include hC

/-- The spatial covariant second derivative of the clock rate: `∇_a∇_b f = f · ℓ(e_a) · ℓ(e_b)`. -/
theorem covHess_member (x : X4) (a b : Fin 3) :
    covHess (arrangementMetric C (expClock ℓ) flatRulers) (fun y => expClock ℓ (placeOf y)) x
      a.succ b.succ = expClock ℓ (placeOf x) * ℓ (Pi.single a 1) * ℓ (Pi.single b 1) := by
  rw [(stillArrangement_member hC ℓ).covHess_spatial (Set.mem_univ _) a b, pdS_pdS_expClock]
  simp [rulerChr_flat]

/-- The Ricci components of every member, at every point, derived from `still_metric_curvature`:
`R_00 = C² f² |a|²`, `R_0i = R_i0 = 0`, `R_ij = −a_i a_j`. -/
theorem ricci_member (x : X4) :
    ricci (arrangementMetric C (expClock ℓ) flatRulers) x 0 0 =
      C ^ 2 * expClock ℓ (placeOf x) ^ 2 * ∑ k, ℓ (Pi.single k 1) ^ 2 ∧
    (∀ i : Fin 3, ricci (arrangementMetric C (expClock ℓ) flatRulers) x 0 i.succ = 0) ∧
    (∀ i : Fin 3, ricci (arrangementMetric C (expClock ℓ) flatRulers) x i.succ 0 = 0) ∧
    (∀ i j : Fin 3, ricci (arrangementMetric C (expClock ℓ) flatRulers) x i.succ j.succ =
      -(ℓ (Pi.single i 1) * ℓ (Pi.single j 1))) := by
  have D := stillArrangement_member hC ℓ
  have hx : placeOf x ∈ (Set.univ : Set E3) := Set.mem_univ _
  have hF : expClock ℓ (placeOf x) ≠ 0 := (Real.exp_pos _).ne'
  have hflat : arrangementMetric C (fun _ => (1 : ℝ)) flatRulers =
      fun _ => arrangementMetric C (fun _ => (1 : ℝ)) flatRulers x := by
    funext y
    rfl
  refine ⟨?_, fun i => (still_metric_curvature D hx i i i i).2.2.2.2.1,
    fun i => (still_metric_curvature D hx i i i i).2.2.2.2.2.1, fun i j => ?_⟩
  · rw [(still_metric_curvature D hx 0 0 0 0).2.2.2.1]
    have hinv : ∀ a b : Fin 3,
        metricInv (arrangementMetric C (expClock ℓ) flatRulers) x a.succ b.succ =
          (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
      intro a b
      rw [(still_metric_curvature D hx a b a b).2.2.2.2.2.2.2.1]
      simp [flatRulers]
    simp only [hinv, covHess_member hC ℓ x, Fin.sum_univ_three, Matrix.one_apply]
    simp
    ring
  · rw [(still_metric_curvature D hx i j i j).2.2.2.2.2.2.1, hflat, ricci_const,
      covHess_member hC ℓ x]
    field_simp
    ring

/-- **The Einstein tensor of every member**, at every point, with `a_i = ℓ(e_i)` and
`|a|² = Σ a_i²`: `G_00 = 0`, `G_0i = G_i0 = 0`, and `G_ij = |a|² δ_ij − a_i a_j`. Derived from
`still_metric_curvature` (through `ricci_member`). -/
theorem member_einstein (x : X4) :
    einstein (arrangementMetric C (expClock ℓ) flatRulers) x 0 0 = 0 ∧
    (∀ i : Fin 3, einstein (arrangementMetric C (expClock ℓ) flatRulers) x 0 i.succ = 0) ∧
    (∀ i : Fin 3, einstein (arrangementMetric C (expClock ℓ) flatRulers) x i.succ 0 = 0) ∧
    (∀ i j : Fin 3, einstein (arrangementMetric C (expClock ℓ) flatRulers) x i.succ j.succ =
      (∑ k, ℓ (Pi.single k 1) ^ 2) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j -
        ℓ (Pi.single i 1) * ℓ (Pi.single j 1)) := by
  obtain ⟨r00, r0s, rs0, rss⟩ := ricci_member hC ℓ x
  have hF : expClock ℓ (placeOf x) ≠ 0 := (Real.exp_pos _).ne'
  have hdet : (flatRulers (placeOf x)).det ≠ 0 := by simp [flatRulers]
  have hscal : scalarCurv (arrangementMetric C (expClock ℓ) flatRulers) x =
      -(2 * ∑ k, ℓ (Pi.single k 1) ^ 2) := by
    unfold scalarCurv
    rw [metricInv_arrangement hC hF hdet]
    simp only [Fin.sum_univ_succ (n := 3), blk_zero_zero, blk_zero_succ, blk_succ_zero,
      blk_succ_succ, r00, r0s, rs0, rss, mul_zero, add_zero, flatRulers, inv_one,
      Matrix.one_apply, Fin.sum_univ_three]
    have hC2 : C ^ 2 ≠ 0 := pow_ne_zero _ hC
    simp
    field_simp
    ring
  refine ⟨?_, fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · unfold einstein
    rw [r00, hscal, arrangementMetric_zero_zero]
    ring
  · unfold einstein
    rw [r0s, arrangementMetric_zero_succ]
    ring
  · unfold einstein
    rw [rs0, arrangementMetric_succ_zero]
    ring
  · unfold einstein
    rw [rss, hscal, arrangementMetric_succ_succ]
    simp only [flatRulers]
    ring

/-- **Item 1. At every point, the Einstein tensor of every member is not a multiple of the
metric.** For every `C ≠ 0`, every nonzero continuous linear `ℓ`, every point `x` and every real
`l`, some component has `G_{μν} ≠ l·g_{μν}`. -/
theorem member_einstein_not_multiple (hℓ : ℓ ≠ 0) (x : X4) (l : ℝ) :
    ∃ μ ν, einstein (arrangementMetric C (expClock ℓ) flatRulers) x μ ν ≠
      l * arrangementMetric C (expClock ℓ) flatRulers x μ ν := by
  obtain ⟨g00, -, -, gss⟩ := member_einstein hC ℓ x
  by_contra hall
  simp only [not_exists, ne_eq, not_not] at hall
  have hF : 0 < expClock ℓ (placeOf x) := Real.exp_pos _
  have hl : l = 0 := by
    have e := hall 0 0
    rw [g00, arrangementMetric_zero_zero] at e
    have hC2 : 0 < C ^ 2 * expClock ℓ (placeOf x) ^ 2 := by positivity
    nlinarith [hC2]
  have hdiag : ∀ i : Fin 3,
      (∑ k, ℓ (Pi.single k 1) ^ 2) - ℓ (Pi.single i 1) ^ 2 = 0 := by
    intro i
    have e := hall i.succ i.succ
    rw [gss, hl, zero_mul] at e
    simpa [Matrix.one_apply, sq] using e
  have h0 := hdiag 0
  have h1 := hdiag 1
  have h2 := hdiag 2
  simp only [Fin.sum_univ_three] at h0 h1 h2
  have hall0 : ∀ i : Fin 3, ℓ (Pi.single i 1) = 0 := by
    intro i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (ℓ (Pi.single 0 1)),
      sq_nonneg (ℓ (Pi.single 1 1)), sq_nonneg (ℓ (Pi.single 2 1))]
  apply hℓ
  apply ContinuousLinearMap.coe_injective
  refine (Pi.basisFun ℝ (Fin 3)).ext fun i => ?_
  simp [hall0 i]

end Member

/-! ## 3. The two corollaries -/

/-- **Item 2. `fails_every_kappa_lambda` applies to every member, at every point.** For every
`C ≠ 0`, every nonzero continuous linear `ℓ` and every `c` (zero included): the source `c·g⁻¹` has
zero covariant divergence at every point, and at every point it fails Einstein's equations for
every `κ` and every `Λ` at once. Members only: this carries only that the class of
`fails_every_kappa_lambda` is not empty, at every point, for a family with a force at every
place. -/
theorem members_fail_every_kappa_lambda {C : ℝ} (hC : C ≠ 0) (ℓ : E3 →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (c : ℝ) :
    (∀ x ν, covDiv (arrangementMetric C (expClock ℓ) flatRulers)
      (fun y => c • metricInv (arrangementMetric C (expClock ℓ) flatRulers) y) x ν = 0) ∧
    ∀ x κ Λ, ∃ μ ν, einstein (arrangementMetric C (expClock ℓ) flatRulers) x μ ν ≠
      κ * lower (arrangementMetric C (expClock ℓ) flatRulers)
        (fun y => c • metricInv (arrangementMetric C (expClock ℓ) flatRulers) y) x μ ν -
      Λ * arrangementMetric C (expClock ℓ) flatRulers x μ ν := by
  have H := (stillArrangement_member hC ℓ).metricClass
  exact ⟨fun x ν => covDiv_c_metricInv H c (Set.mem_univ (placeOf x)) ν,
    fun x κ Λ => fails_every_kappa_lambda H c (Set.mem_univ (placeOf x))
      (member_einstein_not_multiple hC ℓ hℓ x) κ Λ⟩

/-- Every member is a smooth metric of signature (−, +, +, +) on every set: PROOF-1's class. -/
theorem member_isLorentzianOn {C : ℝ} (hC : C ≠ 0) (ℓ : E3 →L[ℝ] ℝ) (s : Set X4) :
    IsLorentzianOn s (arrangementMetric C (expClock ℓ) flatRulers) := by
  have H := (stillArrangement_member hC ℓ).metricClass
  have hsm : SmoothOn s (arrangementMetric C (expClock ℓ) flatRulers) := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp only [arrangementMetric_zero_zero]
      exact (contDiff_const.mul ((Real.contDiff_exp.comp
        (ℓ.contDiff.comp contDiff_placeOf)).pow 2)).neg.contDiffOn
    · simp only [arrangementMetric_zero_succ]
      exact contDiffOn_const
    · simp only [arrangementMetric_succ_zero]
      exact contDiffOn_const
    · simp only [arrangementMetric_succ_succ, flatRulers]
      exact contDiffOn_const
  refine ⟨⟨hsm, fun x _ => H.symm x (Set.mem_univ _), fun x _ => H.det_ne x (Set.mem_univ _)⟩,
    fun x _ => ?_⟩
  have hF : 0 < expClock ℓ (placeOf x) := Real.exp_pos _
  have hCF : C * expClock ℓ (placeOf x) ≠ 0 := mul_ne_zero hC hF.ne'
  refine ⟨blk (C * expClock ℓ (placeOf x))⁻¹ 1,
    Matrix.det_ne_zero_of_right_inverse (B := blk (C * expClock ℓ (placeOf x)) 1) ?_, ?_⟩
  · rw [blk_mul, inv_mul_cancel₀ hCF, Matrix.one_mul, blk_one]
  · have hT : (blk (C * expClock ℓ (placeOf x))⁻¹ (1 : Matrix (Fin 3) (Fin 3) ℝ)).transpose =
        blk (C * expClock ℓ (placeOf x))⁻¹ 1 := by
      ext i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
        simp [Matrix.one_apply, eq_comm]
    rw [hT, arrangementMetric_eq_blk, blk_mul, blk_mul]
    simp only [flatRulers, Matrix.mul_one]
    have e : (C * expClock ℓ (placeOf x))⁻¹ * -(C ^ 2 * expClock ℓ (placeOf x) ^ 2) *
        (C * expClock ℓ (placeOf x))⁻¹ = -1 := by
      field_simp
    rw [e]
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [eta, Matrix.diagonal_apply, Matrix.one_apply, Fin.succ_ne_zero, eq_comm]

/-- **Item 3. PROOF-1's statements with `κ = 0` are refuted by every member, for every `Λ`,
`Λ = 0` included.** For every `C ≠ 0`, every nonzero continuous linear `ℓ` and every `Λ`:
`G + Λg ≠ 0` at every point, and `kappa_zero_refutes_class` and its twin for metrics of signature
(−, +, +, +) apply. Members only: this carries only that the class of `kappa_zero_refutes_class`
is not empty for every `Λ`, for a family with a force at every place. -/
theorem members_refute_kappa_zero {C : ℝ} (hC : C ≠ 0) (ℓ : E3 →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (Λ : ℝ) :
    (∀ x, ∃ μ ν, einstein (arrangementMetric C (expClock ℓ) flatRulers) x μ ν +
      Λ * arrangementMetric C (expClock ℓ) flatRulers x μ ν ≠ 0) ∧
    ¬ ConservationAndBianchiImplyEinsteinLambda 0 Λ ∧
    ¬ ConservationAndBianchiImplyEinsteinLorentzian 0 Λ := by
  have hne : ∀ x, ∃ μ ν, einstein (arrangementMetric C (expClock ℓ) flatRulers) x μ ν +
      Λ * arrangementMetric C (expClock ℓ) flatRulers x μ ν ≠ 0 := by
    intro x
    obtain ⟨μ, ν, h⟩ := member_einstein_not_multiple hC ℓ hℓ x (-Λ)
    exact ⟨μ, ν, fun h0 => h (by linarith)⟩
  have hL := member_isLorentzianOn hC ℓ Proofs.KnownFalse.U
  have hU : ∃ x ∈ Proofs.KnownFalse.U, ∃ μ ν,
      einstein (arrangementMetric C (expClock ℓ) flatRulers) x μ ν +
        Λ * arrangementMetric C (expClock ℓ) flatRulers x μ ν ≠ 0 :=
    ⟨_, one_mem_U, hne _⟩
  exact ⟨hne, kappa_zero_refutes_class Λ hL.1 hU, kappa_zero_refutes_class_lorentzian Λ hL hU⟩

/-! ## 4. The class statement for every still arrangement (REV-10, R10-05) -/

/-- **For every still arrangement of the class, at every place: the Einstein tensor is a multiple
of the metric exactly when `E_ij = Ric(h)_ij − (1/f)∇_i∇_j f + (1/f)(Δ_h f) h_ij = 0`** (REV-10,
R10-05; added by LEAN-6E, 3 December 2026). For every `C`, every clock rate `f` and every rulers
`h` of B1's class on `V` (`StillArrangement`), and every point `x` whose place lies in `V`: there
is an `l` with `G_{μν} = l·g_{μν}` for all `μ, ν` exactly when, for all `i, j`,
`Ric(h)_ij − (1/f)∇_i∇_j f + (1/f)(Σ_ab h^{ab}∇_a∇_b f) h_ij = 0` at `x` (then `l = −R(h)/2`).
`Ric(h)` is the library's `ricci` of the rulers with unit clock rate, `∇∇f` the library's `covHess`
of `−C²f²dT² + h`; both from `riemann` (the author, 3 December 2026: the mathematical definition of
curvature on M3,1).

Hypotheses, with their labels: `D` (the class: mathematics; the definitions DEFINITION, the author, 3 December 2026);
`hx` (the place lies in `V`: mathematics). Einstein's tensor is named on the comparison side only
(IMPORT, in the conclusion). Class: every still arrangement of B1's class, every place of `V`; no
body, centre, shape, number of bodies, chosen clock or region is named. -/
theorem einstein_multiple_iff {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V) {x : X4} (hx : placeOf x ∈ V) :
    (∃ l : ℝ, ∀ μ ν : Fin 4,
      einstein (arrangementMetric C f h) x μ ν = l * arrangementMetric C f h x μ ν) ↔
      ∀ i j : Fin 3, ricci (arrangementMetric C (fun _ => 1) h) x i.succ j.succ -
          (f (placeOf x))⁻¹ *
            covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x i.succ j.succ +
          (f (placeOf x))⁻¹ * (∑ a : Fin 3, ∑ b : Fin 3, (h (placeOf x))⁻¹ a b *
            covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x a.succ b.succ) *
            h (placeOf x) i j = 0 := by
  have hF : f (placeOf x) ≠ 0 := D.f_ne hx
  have hC := D.hC
  have h00 : ricci (arrangementMetric C f h) x 0 0 = C ^ 2 * f (placeOf x) *
      ∑ a : Fin 3, ∑ b : Fin 3, (h (placeOf x))⁻¹ a b *
        covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x a.succ b.succ := by
    rw [(still_metric_curvature D hx 0 0 0 0).2.2.2.1]
    simp only [fun a b => (still_metric_curvature D hx a b 0 0).2.2.2.2.2.2.2.1]
  have hscal := (still_metric_curvature D hx 0 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2
  have hss : ∀ i j : Fin 3, ricci (arrangementMetric C f h) x i.succ j.succ =
      ricci (arrangementMetric C (fun _ => 1) h) x i.succ j.succ -
        (f (placeOf x))⁻¹ *
          covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x i.succ j.succ :=
    fun i j => (still_metric_curvature D hx i j 0 0).2.2.2.2.2.2.1
  have e00 : einstein (arrangementMetric C f h) x 0 0 =
      (1 / 2) * C ^ 2 * f (placeOf x) ^ 2 * scalarCurv (arrangementMetric C (fun _ => 1) h) x := by
    unfold einstein
    rw [h00, hscal, arrangementMetric_zero_zero]
    field_simp
    ring
  constructor
  · rintro ⟨l, hl⟩ i j
    have h0 := hl 0 0
    rw [e00, arrangementMetric_zero_zero] at h0
    have hk : C ^ 2 * f (placeOf x) ^ 2 ≠ 0 := by positivity
    have hl' : l = -(1 / 2) * scalarCurv (arrangementMetric C (fun _ => 1) h) x := by
      have : (C ^ 2 * f (placeOf x) ^ 2) *
          (l + (1 / 2) * scalarCurv (arrangementMetric C (fun _ => 1) h) x) = 0 := by
        linear_combination h0
      have := (mul_eq_zero.mp this).resolve_left hk
      linarith
    have hij := hl i.succ j.succ
    unfold einstein at hij
    rw [hss, hscal, arrangementMetric_succ_succ, hl'] at hij
    linear_combination hij
  · intro hE
    refine ⟨-(1 / 2) * scalarCurv (arrangementMetric C (fun _ => 1) h) x, fun μ ν => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
    · rw [e00, arrangementMetric_zero_zero]
      ring
    · unfold einstein
      rw [D.ricci_0s hx j, arrangementMetric_zero_succ]
      ring
    · unfold einstein
      rw [D.ricci_s0 hx i, arrangementMetric_succ_zero]
      ring
    · unfold einstein
      rw [hss, hscal, arrangementMetric_succ_succ]
      linear_combination hE i j

/-- **Every still arrangement of the class, at every place where `E` is not zero, is in the class
of `fails_every_kappa_lambda`** (REV-10, R10-05; added by LEAN-6E, 3 December 2026). For every
still arrangement of B1's class on `V`, every point `x` whose place lies in `V` and at which some
component `E_ij = Ric(h)_ij − (1/f)∇_i∇_j f + (1/f)(Δ_h f) h_ij` is not zero, and every `c`, `κ`,
`Λ`: the source `c·g⁻¹` (zero covariant divergence, `covDiv_c_metricInv`) fails Einstein's
equations at `x` for every `κ` and every `Λ` at once. By `einstein_multiple_iff` and
`fails_every_kappa_lambda`.

Hypotheses, with their labels: `D` (the class: mathematics; DEFINITION, the author, 3 December 2026); `hx`
(mathematics); `hE` (some `E_ij ≠ 0` at `x`: the condition that names the place's membership,
mathematics). Einstein's equations: IMPORT, comparison side, in the conclusion only. With flat
rulers `E_ij = (1/f)(Δf δ_ij − ∂_i∂_j f)`, so (the trace gives `Δf = 3Δf`) `E = 0` exactly where the
second derivative of `f` is zero, and every clock rate that is not affine at a place is a member
there (by hand; no Lean statement here); the family of section 1 is the instance `f = exp∘ℓ`. For N
bodies of arbitrary shape, `E` at a place needs their rulers there. Class: every still arrangement
of B1's class, every place of `V` with `E ≠ 0`, every `c`, `κ`, `Λ`. -/
theorem still_arrangement_fails_every_kappa_lambda {C : ℝ} {f : E3 → ℝ}
    {h : E3 → Matrix (Fin 3) (Fin 3) ℝ} {V : Set E3} (D : StillArrangement C f h V) {x : X4}
    (hx : placeOf x ∈ V)
    (hE : ∃ i j : Fin 3, ricci (arrangementMetric C (fun _ => 1) h) x i.succ j.succ -
          (f (placeOf x))⁻¹ *
            covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x i.succ j.succ +
          (f (placeOf x))⁻¹ * (∑ a : Fin 3, ∑ b : Fin 3, (h (placeOf x))⁻¹ a b *
            covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x a.succ b.succ) *
            h (placeOf x) i j ≠ 0)
    (c κ Λ : ℝ) :
    ∃ μ ν, einstein (arrangementMetric C f h) x μ ν ≠
      κ * lower (arrangementMetric C f h)
        (fun y => c • metricInv (arrangementMetric C f h) y) x μ ν -
      Λ * arrangementMetric C f h x μ ν := by
  have hnp : ∀ l : ℝ, ∃ μ ν, einstein (arrangementMetric C f h) x μ ν ≠
      l * arrangementMetric C f h x μ ν := by
    intro l
    by_contra hall
    push Not at hall
    obtain ⟨i, j, hij⟩ := hE
    exact hij ((einstein_multiple_iff D hx).1 ⟨l, hall⟩ i j)
  exact fails_every_kappa_lambda D.metricClass c hx hnp κ Λ

end Proofs.General.Members

/-! ## 4. The axioms of every theorem -/

#print axioms Proofs.General.Members.stillArrangement_member
#print axioms Proofs.General.Members.pdS_expClock
#print axioms Proofs.General.Members.pdS_pdS_expClock
#print axioms Proofs.General.Members.rulerChr_flat
#print axioms Proofs.General.Members.ricci_const
#print axioms Proofs.General.Members.covHess_member
#print axioms Proofs.General.Members.ricci_member
#print axioms Proofs.General.Members.member_einstein
#print axioms Proofs.General.Members.member_einstein_not_multiple
#print axioms Proofs.General.Members.members_fail_every_kappa_lambda
#print axioms Proofs.General.Members.member_isLorentzianOn
#print axioms Proofs.General.Members.members_refute_kappa_zero
#print axioms Proofs.General.Members.einstein_multiple_iff
#print axioms Proofs.General.Members.still_arrangement_fails_every_kappa_lambda

/-! ## Added 4 December 2026 (REV-12, R12-83): the multiple, when there is one

Added at the end of the file, so that no line above moves. The docstring of
`einstein_multiple_iff` says "(then `l = −R(h)/2`)"; the statement below carries it.
-/

namespace Proofs.General.Members

open Proofs.KnownFalse
open Proofs.BianchiGeneral
open Proofs.General.DoesNotImply
open Proofs.General.Curvature
open Proofs.FieldEquations

/-- **The multiple, when there is one.** For every still arrangement of B1's class and every point
whose place lies in `V`: if `G_{μν} = l·g_{μν}` for all `μ, ν`, then `l = −R(h)/2`, with `R(h)` the
scalar curvature of the same rulers with the clock rate 1 (`scalarCurv` of `ĝ₁`). Labels as
`einstein_multiple_iff`. Member: every point of `V` of every still arrangement at which
`einstein_multiple_iff`'s condition holds gives an `l` (its right side); for every member of the
class at a point where the condition fails, the statement holds with no `l` meeting `hl`. -/
theorem einstein_multiple_value {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V) {x : X4} (hx : placeOf x ∈ V) (l : ℝ)
    (hl : ∀ μ ν : Fin 4,
      einstein (arrangementMetric C f h) x μ ν = l * arrangementMetric C f h x μ ν) :
    l = -(1 / 2) * scalarCurv (arrangementMetric C (fun _ => 1) h) x := by
  have hF : f (placeOf x) ≠ 0 := D.f_ne hx
  have hC := D.hC
  have h00 : ricci (arrangementMetric C f h) x 0 0 = C ^ 2 * f (placeOf x) *
      ∑ a : Fin 3, ∑ b : Fin 3, (h (placeOf x))⁻¹ a b *
        covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x a.succ b.succ := by
    rw [(still_metric_curvature D hx 0 0 0 0).2.2.2.1]
    simp only [fun a b => (still_metric_curvature D hx a b 0 0).2.2.2.2.2.2.2.1]
  have hscal := (still_metric_curvature D hx 0 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2
  have e00 : einstein (arrangementMetric C f h) x 0 0 =
      (1 / 2) * C ^ 2 * f (placeOf x) ^ 2 * scalarCurv (arrangementMetric C (fun _ => 1) h) x := by
    unfold einstein
    rw [h00, hscal, arrangementMetric_zero_zero]
    field_simp
    ring
  have h0 := hl 0 0
  rw [e00, arrangementMetric_zero_zero] at h0
  have hk : C ^ 2 * f (placeOf x) ^ 2 ≠ 0 := by positivity
  have : (C ^ 2 * f (placeOf x) ^ 2) *
      (l + (1 / 2) * scalarCurv (arrangementMetric C (fun _ => 1) h) x) = 0 := by
    linear_combination h0
  have := (mul_eq_zero.mp this).resolve_left hk
  linarith

end Proofs.General.Members

#print axioms Proofs.General.Members.einstein_multiple_value
