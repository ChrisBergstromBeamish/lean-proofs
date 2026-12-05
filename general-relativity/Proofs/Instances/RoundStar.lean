import Mathlib
import Proofs.General.PathConstant
import Proofs.General.Scale
import Proofs.General.CausalBoundary

/-!
# One round star that does not turn: an instance file (Document 9, the worked example)

Module `Proofs.Instances.RoundStar`. An INSTANCE file (series file, section 3): it imports Mathlib
and general files only (`Proofs.General.PathConstant`, `Proofs.General.Scale`,
`Proofs.General.CausalBoundary`, and through them `Proofs.General.FieldEquations`), and each of its
theorems applies a general theorem to the case's data and discharges that theorem's hypotheses. No
physical step is proved here. Every `lemma` is calculus or arithmetic on the case's own functions
(the class of the case, the three properties of a turn, `Δ_h f = 0` outside the content, the
family's speed and its shared time, the positive clock rate on the inner-product space of places,
and the lemma that ties the rulers of the first three theorems to the rulers the sixth derives).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

**The case** (`doc7\derive\ROUND_STAR.md`, sections 1 and 4; checked in `reviews\CHECK-ROUND.md`):
one round arrangement every part of which is still and nothing turns, outside its content. Its
data, each a DEFINITION of the case: the clock rate `f = √(1 − L/s)` (`roundClock`), with `s` the
area radius (`gridRadius`) and `L = 2G𝓜/C²` with `𝓜` the complete amount (A3.1); the rulers
`h = 1 + (1/f² − 1)·n⊗n`, `n = x/s` (`roundRods`: written as a definition so that the first three
theorems can be stated on it; that these are the rulers outside the content is DERIVED, not a datum
of the case: `joined_rods_from_bridge` gives them, with its labels (premise 4, HINT; special
relativity at a place, IMPORT, reduced), `roundStar_joined_rods` (ii) with `roundRods_eq_fallerH`;
`ROUND_STAR.md` 4.4, CHECK-ROUND C13 and C14); the places outside the content
`s > R` (`outsideContent`), with `0 < L ≤ R` so that the clock rate is positive at every place of
that open set. `L ≤ R` is a condition on the clock rate of the case, not a region:
there is no difference between inside and outside L. That `f = √(1 − L/s)` is the clock rate of the case is
`ROUND_STAR.md` 4.2 (the clock step and law (T) on every ball, a physics proof); its uniqueness for
the given amounts inside the spheres has no general Lean statement yet (LO-14), so the clock rate
enters here as the case's datum.

**General theorems applied** (each with its physics proof under the same path in `physics-proofs`;
the general derivations: Document 6, 3.3 (viii), 3.4, 3.5 (i) to (iii), 3.6 (S); `ROUND_STAR.md`
section 3 for GO-1): `free_path`, `light_path`, `conserved_iff_clock_curvature_totals`
(`Proofs/General/FieldEquations.lean`); `path_constant_of_symmetry`, `path_constant_on_interval`
(`Proofs/General/PathConstant.lean`); `lengthOf_between`, `length_between_observers` (`Proofs/General/CausalBoundary.lean`);
`joined_rods_from_bridge` (`Proofs/General/Scale.lean`).

**What this file does not carry** (said in so many words): the case inside its content (the rulers
there wait on GO-2, the Lean of the step's point amount and of the rulers in a grid, not written);
the reading of the constant of a light path as `b = s·sin α/f` (the substitution `h(ξ, P) =
s·|P|·sin α` at a place, mathematics on the case, not stated here); the components of the
curvature, the ratio of frequencies, the own surface and the clock step of the case (further
instance statements of `ROUND_STAR.md` section 5, not written). Which of Einstein's objects it
tests: none. There is no difference between inside and outside L.
-/

open Real
open Proofs.FieldEquations Proofs.General.Curvature Proofs.General.CurvatureAlongPaths
open Proofs.General.FieldEquations

namespace Proofs.Instances.RoundStar

/-- The grid radius `s = √(Σ xⱼ²)`; on the case's rulers it is the area radius (the rulers across
`n` take no factor). A definition of the case. -/
noncomputable def gridRadius (x : E3) : ℝ := Real.sqrt (∑ j, x j ^ 2)

/-- The clock rate of the case outside its content, `f = √(1 − L/s)` (`ROUND_STAR.md` 4.2). A
definition of the case. -/
noncomputable def roundClock (L : ℝ) (x : E3) : ℝ := Real.sqrt (1 - L / gridRadius x)

/-- The rulers of the case outside its content, `h = 1 + (1/f² − 1)·n nᵀ`, `n = x/s`
(`ROUND_STAR.md` 4.4). A definition of the case; `roundRods_eq_fallerH` shows they are the rulers
`joined_rods_from_bridge` derives. -/
noncomputable def roundRods (L : ℝ) (x : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + (1 / roundClock L x ^ 2 - 1) •
    Matrix.vecMulVec (fun i => x i / gridRadius x) (fun j => x j / gridRadius x)

/-- The places outside the content: area radius above `R`, the content's outer area radius. A
definition of the case. -/
def outsideContent (R : ℝ) : Set E3 := {x | R < gridRadius x}

lemma sumSq_contDiff : ContDiff ℝ ⊤ (fun x : E3 => ∑ j, x j ^ 2) :=
  ContDiff.sum fun j _ => (by fun_prop : ContDiff ℝ ⊤ fun x : E3 => x j ^ 2)

lemma coord_contDiff (j : Fin 3) : ContDiff ℝ ⊤ fun x : E3 => x j := by fun_prop

lemma gridRadius_continuous : Continuous gridRadius :=
  Real.continuous_sqrt.comp sumSq_contDiff.continuous

lemma outsideContent_isOpen (R : ℝ) : IsOpen (outsideContent R) :=
  isOpen_lt continuous_const gridRadius_continuous

lemma roundRods_apply (L : ℝ) (x : E3) (i j : Fin 3) :
    roundRods L x i j = (if i = j then 1 else 0) +
      (1 / roundClock L x ^ 2 - 1) * (x i / gridRadius x * (x j / gridRadius x)) := by
  simp [roundRods, Matrix.one_apply, Matrix.vecMulVec_apply]

section Outside

variable {L R : ℝ} (hL : 0 < L) (hLR : L ≤ R)
include hL hLR

omit hL in
lemma gridRadius_gt {x : E3} (hx : x ∈ outsideContent R) : L < gridRadius x :=
  lt_of_le_of_lt hLR hx

lemma gridRadius_pos {x : E3} (hx : x ∈ outsideContent R) : 0 < gridRadius x :=
  hL.trans (gridRadius_gt hLR hx)

lemma sumSq_pos {x : E3} (hx : x ∈ outsideContent R) : 0 < ∑ j, x j ^ 2 := by
  have h := gridRadius_pos hL hLR hx
  unfold gridRadius at h
  exact Real.sqrt_pos.mp h

lemma one_sub_pos {x : E3} (hx : x ∈ outsideContent R) : 0 < 1 - L / gridRadius x := by
  have h1 := gridRadius_pos hL hLR hx
  have h2 := gridRadius_gt hLR hx
  rw [sub_pos, div_lt_one h1]
  exact h2

lemma roundClock_pos {x : E3} (hx : x ∈ outsideContent R) : 0 < roundClock L x :=
  Real.sqrt_pos.mpr (one_sub_pos hL hLR hx)

lemma roundClock_sq {x : E3} (hx : x ∈ outsideContent R) :
    roundClock L x ^ 2 = 1 - L / gridRadius x :=
  Real.sq_sqrt (one_sub_pos hL hLR hx).le

lemma gridRadius_contDiffOn : ContDiffOn ℝ ⊤ gridRadius (outsideContent R) :=
  (sumSq_contDiff.contDiffOn).sqrt fun _ hx => (sumSq_pos hL hLR hx).ne'

lemma roundClock_contDiffOn : ContDiffOn ℝ ⊤ (roundClock L) (outsideContent R) := by
  have h1 : ContDiffOn ℝ ⊤ (fun x => 1 - L / gridRadius x) (outsideContent R) :=
    contDiffOn_const.sub (contDiffOn_const.div (gridRadius_contDiffOn hL hLR)
      fun x hx => (gridRadius_pos hL hLR hx).ne')
  exact h1.sqrt fun x hx => (one_sub_pos hL hLR hx).ne'

lemma roundRods_contDiffOn (i j : Fin 3) :
    ContDiffOn ℝ ⊤ (fun y => roundRods L y i j) (outsideContent R) := by
  have e : (fun y => roundRods L y i j) = fun y => (if i = j then (1 : ℝ) else 0) +
      (1 / roundClock L y ^ 2 - 1) * (y i / gridRadius y * (y j / gridRadius y)) :=
    funext fun y => roundRods_apply L y i j
  rw [e]
  have hf := roundClock_contDiffOn hL hLR
  have hs := gridRadius_contDiffOn hL hLR
  refine contDiffOn_const.add (ContDiffOn.mul ?_ (ContDiffOn.mul ?_ ?_))
  · exact (contDiffOn_const.div (hf.pow 2) fun x hx =>
      pow_ne_zero 2 (roundClock_pos hL hLR hx).ne').sub contDiffOn_const
  · exact (coord_contDiff i).contDiffOn.div hs fun x hx => (gridRadius_pos hL hLR hx).ne'
  · exact (coord_contDiff j).contDiffOn.div hs fun x hx => (gridRadius_pos hL hLR hx).ne'

lemma roundRods_coeff_nonneg {x : E3} (hx : x ∈ outsideContent R) :
    0 ≤ 1 / roundClock L x ^ 2 - 1 := by
  rw [roundClock_sq hL hLR hx, sub_nonneg, le_div_iff₀ (one_sub_pos hL hLR hx), one_mul]
  have := gridRadius_pos hL hLR hx
  have : 0 ≤ L / gridRadius x := by positivity
  linarith

lemma roundRods_posDef {x : E3} (hx : x ∈ outsideContent R) : (roundRods L x).PosDef := by
  unfold roundRods
  have hv := Matrix.posSemidef_vecMulVec_self_star (fun i => x i / gridRadius x)
  simp only [star_trivial] at hv
  exact Matrix.PosDef.one.add_posSemidef (hv.smul (roundRods_coeff_nonneg hL hLR hx))

/-- Calculus: outside the content the case's clock rate and rulers are of the class
`StillArrangement` (three continuous derivatives on the open set, `f > 0`, `h` symmetric positive
definite); `C ≠ 0` (mathematics). -/
lemma roundStar_class {C : ℝ} (hC : C ≠ 0) :
    StillArrangement C (roundClock L) (roundRods L) (outsideContent R) where
  hC := hC
  isOpen := outsideContent_isOpen R
  f_C3 := (roundClock_contDiffOn hL hLR).of_le le_top
  f_pos := fun _ hy => roundClock_pos hL hLR hy
  h_C3 := fun i j => (roundRods_contDiffOn hL hLR i j).of_le le_top
  h_pos := fun _ hy => roundRods_posDef hL hLR hy

end Outside

/-- Calculus: the derivative of `Σ yⱼ²` along `w` is `2 Σ zⱼ wⱼ`. -/
lemma fderiv_sumSq (z w : E3) :
    fderiv ℝ (fun y : E3 => ∑ j, y j ^ 2) z w = 2 * ∑ j, z j * w j := by
  have hline : HasDerivAt (fun t : ℝ => z + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have h1 : HasDerivAt (fun t : ℝ => ∑ j, (z + t • w) j ^ 2)
      (fderiv ℝ (fun y : E3 => ∑ j, y j ^ 2) z w) 0 := by
    have hd : HasFDerivAt (fun y : E3 => ∑ j, y j ^ 2)
        (fderiv ℝ (fun y : E3 => ∑ j, y j ^ 2) z) z :=
      (sumSq_contDiff.differentiable (by simp) z).hasFDerivAt
    exact hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have e : (fun t : ℝ => ∑ j, (z + t • w) j ^ 2) =
      fun t => ∑ j, z j ^ 2 + t * (2 * ∑ j, z j * w j) + t ^ 2 * ∑ j, w j ^ 2 := by
    funext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  have h2 : HasDerivAt (fun t : ℝ => ∑ j, (z + t • w) j ^ 2) (2 * ∑ j, z j * w j) 0 := by
    rw [e]
    have ha := ((hasDerivAt_id (0 : ℝ)).mul_const (2 * ∑ j, z j * w j)).const_add (∑ j, z j ^ 2)
    have hb := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (∑ j, w j ^ 2)
    have hab := ha.add hb
    have e2 : (fun t : ℝ => ∑ j, z j ^ 2 + t * (2 * ∑ j, z j * w j) + t ^ 2 * ∑ j, w j ^ 2) =
        fun t => (∑ j, z j ^ 2 + id t * (2 * ∑ j, z j * w j)) + t ^ 2 * ∑ j, w j ^ 2 := by
      funext t; rfl
    rw [e2]
    convert hab using 1
    simp
  exact h1.unique h2

/-- Calculus: a function of `Σ yⱼ²` has the derivative `Φ′·(2 Σ zⱼ wⱼ)` along `w`. -/
lemma hasFDerivAt_radial (Φ : ℝ → ℝ) {z : E3} (hΦ : DifferentiableAt ℝ Φ (∑ j, z j ^ 2)) :
    HasFDerivAt (fun y : E3 => Φ (∑ j, y j ^ 2))
      (deriv Φ (∑ j, z j ^ 2) • fderiv ℝ (fun y : E3 => ∑ j, y j ^ 2) z) z := by
  have hq : HasFDerivAt (fun y : E3 => ∑ j, y j ^ 2)
      (fderiv ℝ (fun y : E3 => ∑ j, y j ^ 2) z) z :=
    (sumSq_contDiff.differentiable (by simp) z).hasFDerivAt
  exact HasDerivAt.comp_hasFDerivAt (f := fun y : E3 => ∑ j, y j ^ 2) z hΦ.hasDerivAt hq

lemma turn_perp (ω z : E3) : ∑ j, z j * (crossProduct ω (z)) j = 0 := by
  have := dot_cross_self ω z
  simpa [dotProduct] using this

/-- Calculus: a function of `Σ yⱼ²` does not change along the turn `ω ×` at first order. -/
lemma radial_turn_zero (Φ : ℝ → ℝ) {z : E3} (hΦ : DifferentiableAt ℝ Φ (∑ j, z j ^ 2))
    (ω : E3) : ∑ l, (crossProduct ω (z)) l * pdS l (fun y : E3 => Φ (∑ j, y j ^ 2)) z = 0 := by
  rw [← fderiv_eq_sum_pdS, (hasFDerivAt_radial Φ hΦ).fderiv]
  simp [fderiv_sumSq, turn_perp]

/-- Calculus: the turn field `y ↦ ω × y` as a continuous linear map. -/
noncomputable def crossCLM (ω : E3) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap (crossProduct ω)

lemma crossCLM_apply (ω y : E3) : crossCLM ω y = crossProduct ω y := rfl

lemma turn_diff (ω z : E3) (i : Fin 3) : DifferentiableAt ℝ (fun y : E3 => (crossProduct ω (y)) i) z := by
  have : (fun y : E3 => (crossProduct ω (y)) i) = fun y => (ContinuousLinearMap.proj i).comp (crossCLM ω) y :=
    funext fun y => rfl
  rw [this]
  exact ((ContinuousLinearMap.proj i).comp (crossCLM ω)).differentiableAt

lemma turn_pdS (ω z : E3) (i j : Fin 3) :
    pdS j (fun y : E3 => (crossProduct ω (y)) i) z = (crossProduct ω (Pi.single j 1)) i := by
  have : (fun y : E3 => (crossProduct ω (y)) i) = fun y => (ContinuousLinearMap.proj i).comp (crossCLM ω) y :=
    funext fun y => rfl
  unfold pdS
  rw [this, ContinuousLinearMap.fderiv]
  rfl

/-- The case's clock rate as a function of `u = Σ xⱼ²`: `√(1 − L/√u)`. -/
noncomputable def clockOfSq (L u : ℝ) : ℝ := Real.sqrt (1 - L / Real.sqrt u)

/-- The coefficient of the case's rulers as a function of `u = Σ xⱼ²`: `(1/f² − 1)/u`. -/
noncomputable def rodsCoeffOfSq (L u : ℝ) : ℝ := (1 / clockOfSq L u ^ 2 - 1) / u

lemma roundClock_eq (L : ℝ) : roundClock L = fun y => clockOfSq L (∑ j, y j ^ 2) := rfl

lemma roundRods_radial (L : ℝ) (y : E3) (j k : Fin 3) :
    roundRods L y j k = (if j = k then 1 else 0) +
      rodsCoeffOfSq L (∑ i, y i ^ 2) * (y j * y k) := by
  rw [roundRods_apply]
  congr 1
  have hq : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hs : gridRadius y * gridRadius y = ∑ i, y i ^ 2 := Real.mul_self_sqrt hq
  show (1 / roundClock L y ^ 2 - 1) * (y j / gridRadius y * (y k / gridRadius y)) =
    (1 / roundClock L y ^ 2 - 1) / (∑ i, y i ^ 2) * (y j * y k)
  rw [div_mul_div_comm, hs]
  ring

lemma clockOfSq_pos {L u : ℝ} (h1 : 0 < 1 - L / Real.sqrt u) : 0 < clockOfSq L u :=
  Real.sqrt_pos.mpr h1

lemma clockOfSq_diff {L u : ℝ} (hu : 0 < u) (h1 : 0 < 1 - L / Real.sqrt u) :
    DifferentiableAt ℝ (clockOfSq L) u := by
  have hs : DifferentiableAt ℝ (fun u : ℝ => Real.sqrt u) u :=
    differentiableAt_id.sqrt hu.ne'
  exact ((differentiableAt_const _).sub ((differentiableAt_const _).div hs
    (Real.sqrt_pos.mpr hu).ne')).sqrt h1.ne'

lemma rodsCoeffOfSq_diff {L u : ℝ} (hu : 0 < u) (h1 : 0 < 1 - L / Real.sqrt u) :
    DifferentiableAt ℝ (rodsCoeffOfSq L) u := by
  have hc := clockOfSq_diff hu h1
  have hpos := clockOfSq_pos h1
  exact (((differentiableAt_const _).div (hc.pow 2) (pow_ne_zero 2 hpos.ne')).sub
    (differentiableAt_const _)).div differentiableAt_id hu.ne'

section Turn

variable {L R : ℝ} (hL : 0 < L) (hLR : L ≤ R)
include hL hLR

lemma sq_facts {z : E3} (hz : z ∈ outsideContent R) :
    0 < ∑ j, z j ^ 2 ∧ 0 < 1 - L / Real.sqrt (∑ j, z j ^ 2) :=
  ⟨sumSq_pos hL hLR hz, one_sub_pos hL hLR hz⟩

/-- Calculus: the turn about every axis through the centre leaves the case's clock rate unchanged
(`ξ(f) = 0`). -/
lemma turn_clock (ω : E3) {z : E3} (hz : z ∈ outsideContent R) :
    ∑ l, crossProduct ω z l * pdS l (roundClock L) z = 0 := by
  rw [roundClock_eq]
  exact radial_turn_zero (clockOfSq L) (clockOfSq_diff (sq_facts hL hLR hz).1
    (sq_facts hL hLR hz).2) ω

/-- Calculus: the turn about every axis through the centre leaves the case's rulers unchanged (the
nine components of their Lie derivative along it are zero). -/
lemma turn_rods (ω : E3) {z : E3} (hz : z ∈ outsideContent R) (j k : Fin 3) :
    ∑ l, crossProduct ω z l * pdS l (fun y => roundRods L y j k) z +
      ∑ i, roundRods L z i k * pdS j (fun y => crossProduct ω y i) z +
      ∑ i, roundRods L z j i * pdS k (fun y => crossProduct ω y i) z = 0 := by
  have e : (fun y => roundRods L y j k) = fun y => (if j = k then (1 : ℝ) else 0) +
      rodsCoeffOfSq L (∑ i, y i ^ 2) * (y j * y k) :=
    funext fun y => roundRods_radial L y j k
  have hΨ := hasFDerivAt_radial (rodsCoeffOfSq L)
    (rodsCoeffOfSq_diff (sq_facts hL hLR hz).1 (sq_facts hL hLR hz).2)
  have hc := (hasFDerivAt_apply (𝕜 := ℝ) j z).mul (hasFDerivAt_apply (𝕜 := ℝ) k z)
  have hall0 := (hΨ.mul hc).const_add (if j = k then (1 : ℝ) else 0)
  have hall : HasFDerivAt (fun y : E3 => (if j = k then (1 : ℝ) else 0) +
      rodsCoeffOfSq L (∑ i, y i ^ 2) * (y j * y k)) _ z := hall0
  rw [e, ← fderiv_eq_sum_pdS, hall.fderiv]
  simp only [turn_pdS, roundRods_radial]
  simp only [add_apply, smul_apply, fderiv_sumSq,
    turn_perp, smul_eq_mul, mul_zero, add_zero, ContinuousLinearMap.proj_apply]
  set Ψ := rodsCoeffOfSq L (∑ i, z i ^ 2)
  fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_three, cross_apply] <;> ring

end Turn

/-- Calculus: the derivative of `√(1 − L/√u)`. -/
lemma clockOfSq_hasDerivAt {L u : ℝ} (hu : 0 < u) (h1 : 0 < 1 - L / Real.sqrt u) :
    HasDerivAt (clockOfSq L) (L / (4 * clockOfSq L u * (u * Real.sqrt u))) u := by
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hs : HasDerivAt (fun u : ℝ => Real.sqrt u) (1 / (2 * Real.sqrt u)) u :=
    Real.hasDerivAt_sqrt hu.ne'
  have hd : HasDerivAt (fun u : ℝ => 1 - L / Real.sqrt u) _ u :=
    ((hasDerivAt_const u L).div hs hsu.ne').const_sub 1
  have hq : HasDerivAt (fun u : ℝ => Real.sqrt (1 - L / Real.sqrt u)) _ u := hd.sqrt h1.ne'
  unfold clockOfSq
  convert hq using 1
  have hc : 0 < Real.sqrt (1 - L / Real.sqrt u) := Real.sqrt_pos.mpr h1
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  set c := Real.sqrt (1 - L / Real.sqrt u)
  field_simp
  rw [hsq]
  ring

/-- Calculus: the derivative of `1/(u·√u)`. -/
lemma rho_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u : ℝ => (u * Real.sqrt u)⁻¹) (-(3 / 2) / (u * u * Real.sqrt u)) u := by
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hs : HasDerivAt (fun u : ℝ => Real.sqrt u) (1 / (2 * Real.sqrt u)) u :=
    Real.hasDerivAt_sqrt hu.ne'
  have hp : HasDerivAt (fun u : ℝ => u * Real.sqrt u) _ u := (hasDerivAt_id u).mul hs
  have hi : HasDerivAt (fun u : ℝ => (u * Real.sqrt u)⁻¹) _ u := hp.inv (mul_pos hu hsu).ne'
  convert hi using 1
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  simp only [id_eq]
  field_simp
  rw [hsq]
  ring

section Lap

variable {L R : ℝ} (hL : 0 < L) (hLR : L ≤ R)
include hL hLR

/-- Calculus: the partial derivatives of the case's clock rate. -/
lemma pdS_roundClock {w : E3} (hw : w ∈ outsideContent R) (j : Fin 3) :
    pdS j (roundClock L) w = L / (4 * roundClock L w * ((∑ i, w i ^ 2) *
      Real.sqrt (∑ i, w i ^ 2))) * (2 * w j) := by
  obtain ⟨hq, h1⟩ := sq_facts hL hLR hw
  have hd := clockOfSq_hasDerivAt hq h1
  have hr := hasFDerivAt_radial (clockOfSq L) hd.differentiableAt
  rw [roundClock_eq]
  unfold pdS
  rw [hr.fderiv, smul_apply, fderiv_sumSq, hd.deriv]
  simp [Fin.sum_univ_three, Pi.single_apply]

/-- Calculus: the case's rulers carry the unit vector `n = x/s` to `n/f²`. -/
lemma roundRods_mulVec_n {w : E3} (hw : w ∈ outsideContent R) :
    Matrix.mulVec (roundRods L w) (roundClock L w ^ 2 • fun i => w i / gridRadius w) =
      fun i => w i / gridRadius w := by
  have hs := gridRadius_pos hL hLR hw
  have hf := roundClock_pos hL hLR hw
  have hss : gridRadius w ^ 2 = ∑ i, w i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  set s := gridRadius w
  set f := roundClock L w
  have hn : (w 0 / s) ^ 2 + (w 1 / s) ^ 2 + (w 2 / s) ^ 2 = 1 := by
    simp only [Fin.sum_univ_three] at hss
    field_simp
    linarith
  have hc : f ^ 2 * (1 + (1 / f ^ 2 - 1)) = 1 := by field_simp; ring
  ext i
  simp only [Matrix.mulVec, dotProduct, roundRods_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_three]
  fin_cases i
  · simp
    linear_combination (f ^ 2 * (w 0 / s) * (1 / f ^ 2 - 1)) * hn + (w 0 / s) * hc
  · simp
    linear_combination (f ^ 2 * (w 1 / s) * (1 / f ^ 2 - 1)) * hn + (w 1 / s) * hc
  · simp
    linear_combination (f ^ 2 * (w 2 / s) * (1 / f ^ 2 - 1)) * hn + (w 2 / s) * hc

/-- Calculus: the unit vector `n = x/s` has length one on the grid. -/
lemma n_sq_sum {w : E3} (hw : w ∈ outsideContent R) :
    ∑ j, (w j / gridRadius w) ^ 2 = 1 := by
  have hs := gridRadius_pos hL hLR hw
  have hss : gridRadius w ^ 2 = ∑ i, w i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  simp only [div_pow, ← Finset.sum_div, ← hss]
  field_simp

/-- Calculus: the determinant of the case's rulers is `1/f²`. -/
lemma roundRods_det {w : E3} (hw : w ∈ outsideContent R) :
    (roundRods L w).det = 1 / roundClock L w ^ 2 := by
  have hM : roundRods L w = 1 + Matrix.replicateCol Unit
      ((1 / roundClock L w ^ 2 - 1) • fun i => w i / gridRadius w) *
      Matrix.replicateRow Unit (fun j => w j / gridRadius w) := by
    unfold roundRods
    rw [← Matrix.vecMulVec_eq]
    ext a b
    simp [Matrix.vecMulVec_apply]
  rw [hM, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]
  have hn := n_sq_sum hL hLR hw
  simp only [dotProduct, ← pow_two] at hn ⊢
  rw [hn]
  ring

/-- Calculus: the inverse of the case's rulers carries `w` to `f²·w`. -/
lemma roundRods_inv_mulVec {w : E3} (hw : w ∈ outsideContent R) :
    Matrix.mulVec (roundRods L w)⁻¹ w = roundClock L w ^ 2 • w := by
  have hs := gridRadius_pos hL hLR hw
  have hdet : IsUnit (roundRods L w).det :=
    isUnit_iff_ne_zero.2 (roundRods_posDef hL hLR hw).det_pos.ne'
  have hwn : w = gridRadius w • fun i => w i / gridRadius w := by
    ext i; simp; field_simp
  have hmv : Matrix.mulVec (roundRods L w) (roundClock L w ^ 2 • w) = w := by
    calc Matrix.mulVec (roundRods L w) (roundClock L w ^ 2 • w)
        = Matrix.mulVec (roundRods L w)
            (gridRadius w • (roundClock L w ^ 2 • fun i => w i / gridRadius w)) := by
          congr 1
          ext i
          simp only [Pi.smul_apply, smul_eq_mul]
          field_simp
      _ = gridRadius w • Matrix.mulVec (roundRods L w)
            (roundClock L w ^ 2 • fun i => w i / gridRadius w) := Matrix.mulVec_smul _ _ _
      _ = w := by rw [roundRods_mulVec_n hL hLR hw]; exact hwn.symm
  calc Matrix.mulVec (roundRods L w)⁻¹ w
      = Matrix.mulVec (roundRods L w)⁻¹ (Matrix.mulVec (roundRods L w) (roundClock L w ^ 2 • w)) := by
        rw [hmv]
    _ = roundClock L w ^ 2 • w := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Calculus: outside the content the readings vector of the case is `(C²L/2)·x/s³`. -/
lemma readingField_round (C : ℝ) {w : E3} (hw : w ∈ outsideContent R) (i : Fin 3) :
    readingField C (roundClock L) (roundRods L) i w =
      C ^ 2 * L / 2 * (w i * ((∑ j, w j ^ 2) * Real.sqrt (∑ j, w j ^ 2))⁻¹) := by
  obtain ⟨hq, h1⟩ := sq_facts hL hLR hw
  have hf := roundClock_pos hL hLR hw
  have hsq : 0 < Real.sqrt (∑ j, w j ^ 2) := Real.sqrt_pos.mpr hq
  have hdet : Real.sqrt (roundRods L w).det = 1 / roundClock L w := by
    rw [roundRods_det hL hLR hw, show (1 : ℝ) / roundClock L w ^ 2 = (1 / roundClock L w) ^ 2 by
      ring]
    exact Real.sqrt_sq (by positivity)
  have hinv := congrFun (roundRods_inv_mulVec hL hLR hw) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hinv
  unfold readingField
  rw [hdet]
  simp only [pdS_roundClock hL hLR hw]
  have e : ∑ j, (roundRods L w)⁻¹ i j * (L / (4 * roundClock L w * ((∑ i, w i ^ 2) *
      Real.sqrt (∑ i, w i ^ 2))) * (2 * w j)) =
      L / (4 * roundClock L w * ((∑ i, w i ^ 2) * Real.sqrt (∑ i, w i ^ 2))) * 2 *
        ∑ j, (roundRods L w)⁻¹ i j * w j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, hinv]
  field_simp
  ring

/-- Calculus: the divergence of `x/s³` is zero away from the centre. -/
lemma div_inverse_square {z : E3} (hz : z ∈ outsideContent R) (K : ℝ) :
    ∑ i, pdS i (fun w : E3 => K * (w i * ((∑ j, w j ^ 2) * Real.sqrt (∑ j, w j ^ 2))⁻¹)) z
      = 0 := by
  obtain ⟨hq, -⟩ := sq_facts hL hLR hz
  have hρ := rho_hasDerivAt hq
  have hr := hasFDerivAt_radial (fun u : ℝ => (u * Real.sqrt u)⁻¹) hρ.differentiableAt
  have key : ∀ i, pdS i (fun w : E3 => K * (w i * ((∑ j, w j ^ 2) *
      Real.sqrt (∑ j, w j ^ 2))⁻¹)) z =
      K * (z i * (-(3 / 2) / ((∑ j, z j ^ 2) * (∑ j, z j ^ 2) * Real.sqrt (∑ j, z j ^ 2)) *
        (2 * z i)) + ((∑ j, z j ^ 2) * Real.sqrt (∑ j, z j ^ 2))⁻¹) := by
    intro i
    have hp := ((hasFDerivAt_apply (𝕜 := ℝ) i z).mul hr).const_mul K
    have hp' : HasFDerivAt (fun w : E3 => K * (w i * ((∑ j, w j ^ 2) *
        Real.sqrt (∑ j, w j ^ 2))⁻¹)) _ z := hp
    unfold pdS
    rw [hp'.fderiv, hρ.deriv]
    simp only [smul_apply, add_apply,
      ContinuousLinearMap.proj_apply, fderiv_sumSq, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_congr rfl fun i _ => key i]
  have hsq : Real.sqrt (∑ j, z j ^ 2) ^ 2 = ∑ j, z j ^ 2 := Real.sq_sqrt hq.le
  have hs0 : 0 < Real.sqrt (∑ j, z j ^ 2) := Real.sqrt_pos.mpr hq
  set q := ∑ j, z j ^ 2 with hq_def
  set r := Real.sqrt q
  have hsum : ∑ i, K * (z i * (-(3 / 2) / (q * q * r) * (2 * z i)) + (q * r)⁻¹) =
      K * (-(3 / (q * q * r)) * q + 3 * (q * r)⁻¹) := by
    rw [hq_def]
    simp only [Fin.sum_univ_three]
    ring
  rw [hsum]
  field_simp
  ring

/-- Calculus: outside the content the Laplacian of the case's clock rate on its rulers is zero. -/
lemma roundStar_lap_zero {z : E3} (hz : z ∈ outsideContent R) :
    lapRulers (roundRods L) (roundClock L) z = 0 := by
  have D := roundStar_class hL hLR (C := 1) one_ne_zero
  have hdiv := Proofs.General.FieldEquations.divergence_readingField D hz
  have hev : ∀ i, readingField 1 (roundClock L) (roundRods L) i =ᶠ[nhds z]
      fun w : E3 => 1 ^ 2 * L / 2 * (w i * ((∑ j, w j ^ 2) * Real.sqrt (∑ j, w j ^ 2))⁻¹) :=
    fun i => Filter.eventually_of_mem ((outsideContent_isOpen R).mem_nhds hz)
      fun w hw => readingField_round hL hLR 1 hw i
  have hsum : ∑ i, pdS i (readingField 1 (roundClock L) (roundRods L) i) z =
      ∑ i, pdS i (fun w : E3 => 1 ^ 2 * L / 2 *
        (w i * ((∑ j, w j ^ 2) * Real.sqrt (∑ j, w j ^ 2))⁻¹)) z := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold pdS
    rw [(hev i).fderiv_eq]
  rw [hsum, div_inverse_square hL hLR hz] at hdiv
  have hdet : 0 < Real.sqrt (roundRods L z).det :=
    Real.sqrt_pos.mpr (roundRods_posDef hL hLR hz).det_pos
  have h0 : Real.sqrt (roundRods L z).det * lapRulers (roundRods L) (roundClock L) z = 0 := by
    linarith
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h hdet.ne'
  · exact h

end Lap

section Rulers

open Proofs.General.Scale

/-- The Euclidean space of three distance coordinates (the inner-product space of places on which
`joined_rods_from_bridge` is stated). -/
abbrev P3 := EuclideanSpace ℝ (Fin 3)

/-- The clock rate of the case on the inner-product space of places, `√(1 − L/‖y‖)`. -/
noncomputable def clockE (L : ℝ) (y : P3) : ℝ := Real.sqrt (1 - L / ‖y‖)

/-- The family of A let go at rest at infinite distance, moving towards the centre with the
bridge's speed: `v(y) = −(C·√(L/‖y‖)/‖y‖)·y`. -/
noncomputable def familyA (C L : ℝ) (y : P3) : P3 := (-(C * Real.sqrt (L / ‖y‖) / ‖y‖)) • y

/-- The time this family shares with the observers on platforms (the closed form of
`ROUND_STAR.md` 4.4, script `rs2` (k)). -/
noncomputable def sharedTime (C L : ℝ) (y : P3) : ℝ :=
  -(1 / C) * (2 * Real.sqrt (L * ‖y‖) +
    L * Real.log ((Real.sqrt ‖y‖ - Real.sqrt L) / (Real.sqrt ‖y‖ + Real.sqrt L)))

/-- The places outside the content, on the inner-product space of places. -/
def outsideE (R : ℝ) : Set P3 := {y | R < ‖y‖}

lemma norm_toLp (x : E3) : ‖(WithLp.toLp 2 x : P3)‖ = gridRadius x := by
  rw [EuclideanSpace.norm_eq]
  unfold gridRadius
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

lemma clockE_toLp (L : ℝ) (x : E3) : clockE L (WithLp.toLp 2 x) = roundClock L x := by
  unfold clockE roundClock
  rw [norm_toLp]

section Outside

variable {L R : ℝ} (hL : 0 < L) (hLR : L ≤ R)
include hL hLR

omit hL in
lemma norm_gt {y : P3} (hy : y ∈ outsideE R) : L < ‖y‖ := lt_of_le_of_lt hLR hy

lemma clockE_pos : ∀ y ∈ outsideE R, 0 < clockE L y := by
  intro y hy
  have h1 := norm_gt hLR hy
  have h0 : 0 < ‖y‖ := hL.trans h1
  refine Real.sqrt_pos.mpr ?_
  rw [sub_pos, div_lt_one h0]
  exact h1

lemma familyA_normsq (C : ℝ) {y : P3} (hy : y ∈ outsideE R) :
    ‖familyA C L y‖ ^ 2 = C ^ 2 * (L / ‖y‖) := by
  have h0 : 0 < ‖y‖ := hL.trans (norm_gt hLR hy)
  have hq : Real.sqrt (L / ‖y‖) ^ 2 = L / ‖y‖ := Real.sq_sqrt (by positivity)
  unfold familyA
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  rw [hq]
  field_simp

/-- Calculus: the family's speed is the bridge's, with `f_P = 1`. -/
lemma roundFamily_speed (C : ℝ) :
    ∀ y ∈ outsideE R, ‖familyA C L y‖ ^ 2 = C ^ 2 * (1 - (1 / clockE L y)⁻¹ ^ 2) := by
  intro y hy
  have h1 := norm_gt hLR hy
  have h0 : 0 < ‖y‖ := hL.trans h1
  have hpos : 0 ≤ 1 - L / ‖y‖ := by
    rw [sub_nonneg, div_le_one h0]; exact h1.le
  rw [familyA_normsq hL hLR C hy, one_div, inv_inv]
  unfold clockE
  rw [Real.sq_sqrt hpos]
  ring

/-- Calculus: the norm of the places has the derivative `⟪y, ·⟫/‖y‖` away from the centre. -/
lemma hasFDerivAt_norm' {y : P3} (hy : y ∈ outsideE R) :
    HasFDerivAt (fun x : P3 => ‖x‖)
      ((1 / (2 * Real.sqrt (‖y‖ ^ 2))) • (2 • (innerSL ℝ y).comp (ContinuousLinearMap.id ℝ P3)))
      y := by
  have h0 : 0 < ‖y‖ := hL.trans (norm_gt hLR hy)
  have hn2 := (hasFDerivAt_id (𝕜 := ℝ) y).norm_sq
  have h3 := hn2.sqrt (by simp only [id]; positivity)
  have e : (fun x : P3 => ‖x‖) = fun x => Real.sqrt (‖id x‖ ^ 2) := by
    funext x; simp [Real.sqrt_sq (norm_nonneg x)]
  rw [e]
  exact h3

/-- Calculus: the family shares a time with the observers on platforms: the gradient of
`sharedTime` is `v/(C²F)` (`rs2` (k)). -/
lemma roundFamily_time {C : ℝ} (hC : C ≠ 0) :
    ∀ y ∈ outsideE R, HasFDerivAt (sharedTime C L)
      ((C ^ 2 * fallerF C (familyA C L y))⁻¹ • innerSL ℝ (familyA C L y)) y := by
  intro y hy
  have h1 := norm_gt hLR hy
  have h0 : 0 < ‖y‖ := hL.trans h1
  set s := ‖y‖ with hs
  have hsL : Real.sqrt L < Real.sqrt s := Real.sqrt_lt_sqrt hL.le h1
  have ha : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hb : 0 < Real.sqrt s := Real.sqrt_pos.mpr h0
  have ht : HasDerivAt (fun t : ℝ => Real.sqrt t) (1 / (2 * Real.sqrt s)) s :=
    Real.hasDerivAt_sqrt h0.ne'
  have hLt : HasDerivAt (fun t : ℝ => Real.sqrt (L * t)) _ s :=
    ((hasDerivAt_id s).const_mul L).sqrt (by simp only [id]; positivity)
  have hnum : HasDerivAt (fun t : ℝ => Real.sqrt t - Real.sqrt L) _ s := ht.sub_const _
  have hden : HasDerivAt (fun t : ℝ => Real.sqrt t + Real.sqrt L) _ s := ht.add_const _
  have hquot : HasDerivAt (fun t : ℝ => (Real.sqrt t - Real.sqrt L) / (Real.sqrt t + Real.sqrt L))
      _ s := hnum.div hden (by positivity)
  have hqpos : 0 < (Real.sqrt s - Real.sqrt L) / (Real.sqrt s + Real.sqrt L) :=
    div_pos (by linarith) (by positivity)
  have hlog : HasDerivAt
      (fun t : ℝ => Real.log ((Real.sqrt t - Real.sqrt L) / (Real.sqrt t + Real.sqrt L))) _ s :=
    hquot.log hqpos.ne'
  have hg : HasDerivAt (fun t : ℝ => -(1 / C) * (2 * Real.sqrt (L * t) +
      L * Real.log ((Real.sqrt t - Real.sqrt L) / (Real.sqrt t + Real.sqrt L)))) _ s :=
    ((hLt.const_mul 2).add (hlog.const_mul L)).const_mul (-(1 / C))
  have hcomp := hg.comp_hasFDerivAt y (hasFDerivAt_norm' hL hLR hy)
  have hFv : fallerF C (familyA C L y) = 1 - L / s := by
    unfold fallerF
    rw [familyA_normsq hL hLR C hy, ← hs]
    field_simp
  unfold sharedTime
  convert hcomp using 1
  · rfl
  refine ContinuousLinearMap.ext fun u => ?_
  rw [hFv]
  simp only [familyA, smul_apply, innerSL_apply_apply, real_inner_smul_left,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul, id]
  rw [← hs]
  have hsq : Real.sqrt (s ^ 2) = s := Real.sqrt_sq h0.le
  have hLs : Real.sqrt (L * s) = Real.sqrt L * Real.sqrt s := Real.sqrt_mul hL.le s
  have hLds : Real.sqrt (L / s) = Real.sqrt L / Real.sqrt s := Real.sqrt_div hL.le s
  have hL2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
  have hs2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt h0.le
  rw [hsq, hLs, hLds]
  set a := Real.sqrt L
  set b := Real.sqrt s
  rw [← hL2, ← hs2]
  have hab : b - a ≠ 0 := by linarith
  have hab2 : b ^ 2 - a ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- Calculus: the rulers `roundRods L x` of the first three instance theorems are the rulers
`fallerH` that `joined_rods_from_bridge` derives for A's family (CHECK-ROUND C13): for every place
`x` outside the content and every step `ξ`, `h(x)ξ = fallerH(v(x))ξ`. -/
lemma roundRods_eq_fallerH {C : ℝ} (hC : C ≠ 0) {x : E3} (hx : x ∈ outsideContent R) (ξ : E3) :
    WithLp.ofLp (fallerH C (familyA C L (WithLp.toLp 2 x)) (WithLp.toLp 2 ξ)) =
      Matrix.mulVec (roundRods L x) ξ := by
  have hy : (WithLp.toLp 2 x : P3) ∈ outsideE R := by
    show R < ‖(WithLp.toLp 2 x : P3)‖
    rw [norm_toLp]; exact hx
  have hs := gridRadius_pos hL hLR hx
  have h1 := one_sub_pos hL hLR hx
  have hF : fallerF C (familyA C L (WithLp.toLp 2 x)) = 1 - L / gridRadius x := by
    unfold fallerF
    rw [familyA_normsq hL hLR C hy, norm_toLp]
    field_simp
  have hq : Real.sqrt (L / gridRadius x) ^ 2 = L / gridRadius x :=
    Real.sq_sqrt (div_pos hL hs).le
  have hsL : gridRadius x - L ≠ 0 := by linarith [gridRadius_gt hLR hx]
  ext i
  simp only [fallerH]
  rw [hF]
  simp only [familyA, norm_toLp]
  set k := Real.sqrt (L / gridRadius x) with hk
  have hLk : L = k ^ 2 * gridRadius x := by rw [hq]; field_simp
  simp only [real_inner_smul_left, WithLp.ofLp_add,
    WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    roundRods_apply, roundClock_sq hL hLR hx, EuclideanSpace.inner_toLp_toLp, star_trivial,
    Fin.sum_univ_three]
  have hk1 : 1 - k ^ 2 ≠ 0 := by
    intro h0
    apply hsL
    rw [hLk]
    linear_combination (gridRadius x) * h0
  rw [hLk]
  fin_cases i <;> simp <;> field_simp <;> ring

end Outside

end Rulers

/-! ## The instance theorems -/

section Instances

open Proofs.General.PathConstant Proofs.General.Scale

/-- Instance of `free_path` (`Proofs/General/FieldEquations.lean`). The free paths of the round
star outside its content (`ROUND_STAR.md` 4.6 (a); Document 9, 3.5 (i)).

Hypotheses of `free_path` discharged: `D`, the class `StillArrangement C f h V` with the case's
clock rate, rulers and open set, by `roundStar_class` (calculus on the case's functions). The
hypotheses kept: `hC` (`C ≠ 0`, mathematics); `hL`, `0 < L` with `L = 2G𝓜/C²` (DEFINITION of the
case); `hLR`, `L ≤ R`, the case's clock rate positive at every place outside the content (DEFINITION
of the case, a condition on the clock rate; there is no difference between inside and outside L);
`hE`, `hxV`, `hx`, `hv`: the carrier's energy and the path (mathematics). The labels of law (F) are
those of `free_path` (R, HINT; special relativity at a place, IMPORT, reduced; the force on a body
the same whatever else acts, UNTRACED).

Gives: law (F) holds along a path outside the content exactly when it is a straightest path of
`−C²(1 − L/s)dT² + h`; on it the speed's square relative to `C²f²` evolves as stated. -/
theorem roundStar_free_path {C L R : ℝ} (hC : C ≠ 0) (hL : 0 < L) (hLR : L ≤ R)
    {x v : ℝ → E3} {T : ℝ} {acc : E3} {E : ℝ} (hE : E ≠ 0) (hxV : x T ∈ outsideContent R)
    (hx : HasDerivAt x (v T) T) (hv : HasDerivAt v acc T) :
    (HasDerivAt (carrierMomentum C (roundClock L) (roundRods L) E x v)
        (lawForce C (roundClock L) (roundRods L) E (x T) (v T)) T ↔
      acc = straightestAcc C (roundClock L) (roundRods L) T (x T) (v T)) ∧
    (acc = straightestAcc C (roundClock L) (roundRods L) T (x T) (v T) →
      HasDerivAt (fun s => rulerForm (roundRods L) (x s) (v s) - C ^ 2 * roundClock L (x s) ^ 2)
        (4 * (∑ l, v T l * pdS l (roundClock L) (x T)) / roundClock L (x T) *
          (rulerForm (roundRods L) (x T) (v T) - C ^ 2 * roundClock L (x T) ^ 2)) T ∧
      (rulerForm (roundRods L) (x T) (v T) < C ^ 2 * roundClock L (x T) ^ 2 →
        HasDerivAt
          (fun s => roundClock L (x s) ^ 2 /
            Real.sqrt (roundClock L (x s) ^ 2 - rulerForm (roundRods L) (x s) (v s) / C ^ 2))
          0 T)) :=
  free_path (roundStar_class hL hLR hC) hE hxV hx hv

/-- Instance of `light_path` (`Proofs/General/FieldEquations.lean`). The paths of light of the
round star outside its content (`ROUND_STAR.md` 4.6 (a); Document 9, 3.5 (i)).

Hypotheses of `light_path` discharged: `D`, the class, by `roundStar_class` (calculus). Kept:
`hnull`, light at `C` on the clock and rulers of the observer on a platform at its place (SA-6,
DEFINITION); the rest as in `roundStar_free_path` (`hLR`: a condition on the clock rate; there is
no difference between inside and outside L).

Gives: law (F) on a ray outside the content holds exactly when the ray is a null straightest path,
and on such a path `h(v, v) − C²f²` has derivative zero at the moment: integrated along the ray (not
a statement here), the ray stays at the speed `C` of each observer on a platform. -/
theorem roundStar_light_path {C L R : ℝ} (hC : C ≠ 0) (hL : 0 < L) (hLR : L ≤ R)
    {x v : ℝ → E3} {T : ℝ} {acc : E3} {E : ℝ} (hE : E ≠ 0) (hxV : x T ∈ outsideContent R)
    (hx : HasDerivAt x (v T) T) (hv : HasDerivAt v acc T)
    (hnull : rulerForm (roundRods L) (x T) (v T) = C ^ 2 * roundClock L (x T) ^ 2) :
    (HasDerivAt (carrierMomentum C (roundClock L) (roundRods L) E x v)
        (lawForce C (roundClock L) (roundRods L) E (x T) (v T)) T ↔
      acc = straightestAcc C (roundClock L) (roundRods L) T (x T) (v T)) ∧
    (acc = straightestAcc C (roundClock L) (roundRods L) T (x T) (v T) →
      HasDerivAt (fun s => rulerForm (roundRods L) (x s) (v s) - C ^ 2 * roundClock L (x s) ^ 2)
        0 T) :=
  light_path (roundStar_class hL hLR hC) hE hxV hx hv hnull

/-- Instance of `path_constant_of_symmetry` and `path_constant_on_interval`
(`Proofs/General/PathConstant.lean`). The constants of a turn about every axis through the centre
(`ROUND_STAR.md` 4.6 (b), (c); Document 9, 3.5 (ii), (iii)).

For every axis `ω`, with `ξ(y) = ω × y` (the turn about the axis `ω` through the centre; the
three turns `e_a × y` of the page are the instances `ω = e_a`). Hypotheses of the general theorems
discharged: `D`, the class, by `roundStar_class`; `hξd`, `ξ` differentiable, by `turn_diff`; `hξf`,
`ξ(f) = 0`, by `turn_clock`; `hξh`, the nine components of the Lie derivative of the rulers along
`ξ` zero, by `turn_rods` (each calculus on the case's functions, `rs2` (a1), (a2)). Kept: `hF`,
law (F) along the path, with the labels of `path_constant_of_symmetry` (R, HINT; special relativity
at a place, IMPORT, reduced; UNTRACED for the force the same whatever else acts); `hxV`, `hx`: the
path (mathematics); `hLR`: a condition on the clock rate;
there is no difference between inside and outside L.

Gives: (i) along every free path outside the content, of a body or of light, `ξ·p` has derivative
zero at every moment; (ii) on every interval of moments on which the path stays outside the content
with law (F), `ξ·p` has the same value at every moment. With `E` the energy in A's units and
`ξ·p = h(ξ, P)` (`path_constant_of_symmetry`'s reading), and with `h(ω × x, P) = (ω × x)·P =
ω·(x × P)` on the case's rulers (`n` is across `ω × x`: mathematics on the case, not stated here), the
grid vector `x × P` is the same along the path: a reading, not a conjunct. -/
theorem roundStar_turn_constant {C L R : ℝ} (hC : C ≠ 0) (hL : 0 < L) (hLR : L ≤ R) (ω : E3) :
    (∀ {x v : ℝ → E3} {T E : ℝ}, x T ∈ outsideContent R → HasDerivAt x (v T) T →
      HasDerivAt (carrierMomentum C (roundClock L) (roundRods L) E x v)
        (lawForce C (roundClock L) (roundRods L) E (x T) (v T)) T →
      HasDerivAt (fun s => ∑ i, crossProduct ω (x s) i *
        carrierMomentum C (roundClock L) (roundRods L) E x v s i) 0 T) ∧
    (∀ {x v : ℝ → E3} {E a b : ℝ}, (∀ s ∈ Set.Icc a b, x s ∈ outsideContent R) →
      (∀ s ∈ Set.Icc a b, HasDerivAt x (v s) s) →
      (∀ s ∈ Set.Icc a b, HasDerivAt (carrierMomentum C (roundClock L) (roundRods L) E x v)
        (lawForce C (roundClock L) (roundRods L) E (x s) (v s)) s) →
      ∀ s ∈ Set.Icc a b,
        ∑ i, crossProduct ω (x s) i * carrierMomentum C (roundClock L) (roundRods L) E x v s i =
          ∑ i, crossProduct ω (x a) i * carrierMomentum C (roundClock L) (roundRods L) E x v a i) :=
  ⟨fun hxV hx hF => path_constant_of_symmetry (roundStar_class hL hLR hC)
      (fun y => crossProduct ω y) hxV hx (turn_diff ω _) (turn_clock hL hLR ω hxV)
      (turn_rods hL hLR ω hxV) hF,
    fun hxV hx hF => path_constant_on_interval (roundStar_class hL hLR hC)
      (fun y => crossProduct ω y) hxV hx (fun _ _ => turn_diff ω _)
      (fun s hs => turn_clock hL hLR ω (hxV s hs)) (fun s hs => turn_rods hL hLR ω (hxV s hs))
      hF⟩

/-- Instance of `conserved_iff_clock_curvature_totals` (`Proofs/General/FieldEquations.lean`),
its conjunct (iv). Conservation through every box outside the content (`ROUND_STAR.md` 4.5;
Document 9, 3.4).

Hypotheses of the general theorem discharged: `D`, the class, by `roundStar_class`; the equality of
its (iv), `(C²/4πG)∫_B √(det h)·h^{ab}∇_a∇_b f = 𝓜(B)` on every box `B` outside the content, by
`roundStar_lap_zero` (`Δ_h f = 0` outside the content: calculus on the case's functions, through
`divergence_readingField` and the readings vector `(C²L/2)·x/s³`) and `hM`. Kept: `hG` (`G ≠ 0`,
mathematics); `hM`, the totals give the places outside the content nothing (DEFINITION of the case:
every amount is inside the content, `𝓜_in(s) = 𝓜` for `s > R`; A3.1); `hLR`: a condition on the
clock rate; there is no difference between inside and outside L.

Gives: for every observer on a platform and every box outside the content, the amount it reads
inside, converted into A's units, is the complete amount inside (zero): A3.3 through every such
box. -/
theorem roundStar_conserved_outside {C L R G : ℝ} (hC : C ≠ 0) (hL : 0 < L) (hLR : L ≤ R)
    (hG : G ≠ 0) (M : MeasureTheory.SignedMeasure E3)
    (hM : ∀ S : Set E3, S ⊆ outsideContent R → M S = 0) :
    ∀ a b : E3, a ≤ b → Set.Icc a b ⊆ outsideContent R →
      ConservedThroughBox C (roundClock L) (roundRods L) G M a b := by
  refine (conserved_iff_clock_curvature_totals (roundStar_class hL hLR hC) M hG).2.1.mpr ?_
  intro a b _ hB
  have h0 : ∀ x ∈ Set.Icc a b, C ^ 2 / (4 * π * G) *
      (Real.sqrt (roundRods L x).det * lapRulers (roundRods L) (roundClock L) x) = 0 := by
    intro x hx
    rw [roundStar_lap_zero hL hLR (hB hx)]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc h0, MeasureTheory.integral_zero,
    hM _ hB]

/-- Instance of `lengthOf_between` (`Proofs/General/CausalBoundary.lean`). The own lengths of the
observers on platforms (`ROUND_STAR.md` 4.3; Document 9, 3.2 (iii), (iv)).

For every setting `S` (its `G`, `C` and complete amount `𝓜 > 0`; `S.L = 2G𝓜/C²`) and every two
places `x_P`, `x_Q` outside the content, with the case's clock rates `f_P = f(x_P)`, `f_Q = f(x_Q)`.
Hypotheses of the general theorem discharged: `hP`, `f_P·m_P = 𝓜`, and `hQ`, `f_Q·m_Q = 𝓜`, with
`m = 𝓜/f` (A3.3, DEFINITION: each observer on a platform holds the amount as it reads it), by
arithmetic with `f > 0` (`roundClock_pos`, calculus); `hW`, `f_Q/f_P = exp W` with
`W = ln(f_Q/f_P)` (mathematics). Kept: `hLR`, `S.L ≤ R`, a condition on the clock rate;
there is no difference between inside and outside L.

Gives: `Λ_Q = Λ_P·exp(−W)`, and `f_P·Λ_P = f_Q·Λ_Q = L`: each observer on a platform outside the
content has its own length `L/f`, so (arithmetic on `f·Λ = L`, not a conjunct) L is the own length of
A, whose clock rate is 1, and of no observer whose clock rate is not 1. Here `W = ln(f_Q/f_P)` is set
by mathematics: its reading as the integral of f · dr along a path from `P` to `Q`, the amounts read
`m_Q = m_P·exp(−W)` and `Λ = L` exactly where `f = 1` are conjuncts of the headline
`length_between_observers` (CB-L1), of which `lengthOf_between` is a step; they are stated for the
case in `roundStar_own_lengths_along_path`.
The type `Setting` is the one `lengthOf_between` is stated with; it is defined in
`Proofs/HiddenStaticConstant/Basic.lean` (namespace `Proofs.KnownFalse.HiddenStaticConstant`), a
folder the series file lists as never imported and never cited: it is reached through the general
files and named here only because the general theorem is stated with it (LO-17,
`reviews\LEAN-W3_REACH.md`). -/
theorem roundStar_own_lengths (S : Proofs.KnownFalse.HiddenStaticConstant.Setting) {R : ℝ}
    (hLR : S.L ≤ R) {xP xQ : E3} (hP : xP ∈ outsideContent R) (hQ : xQ ∈ outsideContent R) :
    Proofs.General.CausalBoundary.lengthOf S (S.M / roundClock S.L xQ) =
        Proofs.General.CausalBoundary.lengthOf S (S.M / roundClock S.L xP) *
          Real.exp (-Real.log (roundClock S.L xQ / roundClock S.L xP)) ∧
      roundClock S.L xP * Proofs.General.CausalBoundary.lengthOf S (S.M / roundClock S.L xP) =
        S.L ∧
      roundClock S.L xQ * Proofs.General.CausalBoundary.lengthOf S (S.M / roundClock S.L xQ) =
        S.L := by
  have hL : 0 < S.L := by
    unfold Proofs.KnownFalse.HiddenStaticConstant.Setting.L
    have := S.hG; have := S.hM; have := S.hc
    positivity
  have hfP := roundClock_pos hL hLR hP
  have hfQ := roundClock_pos hL hLR hQ
  exact Proofs.General.CausalBoundary.lengthOf_between S (by field_simp) (by field_simp)
    (Real.exp_log (div_pos hfQ hfP)).symm

/-- Instance of `length_between_observers` (`Proofs/General/CausalBoundary.lean`). The amounts
read and the own lengths of the observers on platforms, with `W` the integral of f · dr along a
path (`ROUND_STAR.md` 4.3; Document 9, 3.2 (iii), (iv)).

For every setting `S` (its `G`, `C` and complete amount `𝓜 > 0`; `S.L = 2G𝓜/C²`), every moment `T`
and every path `x` with the velocity `x′` on the interval of labels `[a, b]` that stays outside
the content, from the place `x a` of the observer `P` to the place `x b` of the observer `Q`.
Hypotheses of the general theorem discharged: `hcons`, `f·m = 𝓜` with `m = 𝓜/f` on the places
outside the content (A3.3, DEFINITION), by arithmetic with `f > 0` (`roundClock_pos`); `hstep`, the
clock step `∇f = g/C²` along the path, with `g = C²∇f` the holding acceleration the observers on
platforms read (the clock step, DERIVED in general: `clockStep_from_conservation`; here `g` is
written from the case's clock rate), by the derivative of the case's clock rate (calculus,
`roundClock_contDiffOn`); `hpos`, by `roundClock_pos`; `hk`, the integrand continuous, by the
continuity of the derivative of the case's clock rate on the open set and of `x′` (calculus). Kept:
`hLR`, `S.L ≤ R`, a condition on the clock rate; there is no difference between inside and outside
L; `hxV`, `hx`, `hx'`: the path (mathematics).

Gives the eight conjuncts of `length_between_observers` for the case: `f_Q/f_P = exp(W/C²)`;
`Λ_Q = Λ_P·exp(−W/C²)`; `f_P·Λ_P = f_Q·Λ_Q = L`; `Λ = L` exactly where `f = 1`; `m_Q = m_P·exp(−W/C²)`;
`W/C² = ln f_Q − ln f_P`, the same for every such path; `Λ = L/f` at every place outside the
content. -/
theorem roundStar_own_lengths_along_path (S : Proofs.KnownFalse.HiddenStaticConstant.Setting)
    {R : ℝ} (hLR : S.L ≤ R) (T : ℝ) (x x' : ℝ → E3) (a b : ℝ)
    (hxV : ∀ s ∈ Set.uIcc a b, x s ∈ outsideContent R)
    (hx : ∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s)
    (hx' : ContinuousOn x' (Set.uIcc a b)) :
    let f : ℝ × E3 → ℝ := fun p => roundClock S.L p.2
    let m : ℝ × E3 → ℝ := fun p => S.M / roundClock S.L p.2
    let g : ℝ × E3 → E3 →L[ℝ] ℝ := fun p => S.c ^ 2 • fderiv ℝ (roundClock S.L) p.2
    let D : Set (ℝ × E3) := {p | p.2 ∈ outsideContent R}
    f (T, x b) / f (T, x a) =
        Real.exp (∫ s in a..b, g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s))) ∧
      Proofs.General.CausalBoundary.lengthOf S (m (T, x b)) =
        Proofs.General.CausalBoundary.lengthOf S (m (T, x a)) *
          Real.exp (-∫ s in a..b, g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s))) ∧
      f (T, x a) * Proofs.General.CausalBoundary.lengthOf S (m (T, x a)) = S.L ∧
      f (T, x b) * Proofs.General.CausalBoundary.lengthOf S (m (T, x b)) = S.L ∧
      (∀ p ∈ D, (Proofs.General.CausalBoundary.lengthOf S (m p) = S.L ↔ f p = 1)) ∧
      m (T, x b) = m (T, x a) *
        Real.exp (-∫ s in a..b, g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s))) ∧
      (∫ s in a..b, g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s))) =
        Real.log (f (T, x b)) - Real.log (f (T, x a)) ∧
      ∀ p ∈ D, Proofs.General.CausalBoundary.lengthOf S (m p) = S.L / f p := by
  intro f m g D
  have hL : 0 < S.L := by
    unfold Proofs.KnownFalse.HiddenStaticConstant.Setting.L
    have := S.hG; have := S.hM; have := S.hc
    positivity
  have hc2 : S.c ^ 2 ≠ 0 := pow_ne_zero _ S.hc.ne'
  have hcons : ∀ p ∈ D, f p * m p = S.M := by
    intro p hp
    have := (roundClock_pos hL hLR hp).ne'
    show roundClock S.L p.2 * (S.M / roundClock S.L p.2) = S.M
    field_simp
  have hdiff : ∀ y ∈ outsideContent R, DifferentiableAt ℝ (roundClock S.L) y := fun y hy =>
    ((roundClock_contDiffOn hL hLR).contDiffAt ((outsideContent_isOpen R).mem_nhds hy)).differentiableAt
      (by simp)
  have hstep : ∀ s ∈ Set.uIcc a b,
      HasFDerivAt (fun y => f (T, y)) ((1 / S.c ^ 2) • g (T, x s)) (x s) := by
    intro s hs
    have e : (1 / S.c ^ 2) • g (T, x s) = fderiv ℝ (roundClock S.L) (x s) := by
      show (1 / S.c ^ 2) • (S.c ^ 2 • fderiv ℝ (roundClock S.L) (x s)) = _
      rw [smul_smul, one_div, inv_mul_cancel₀ hc2, one_smul]
    rw [e]
    exact (hdiff _ (hxV s hs)).hasFDerivAt
  have hpos : ∀ s ∈ Set.uIcc a b, 0 < f (T, x s) := fun s hs => roundClock_pos hL hLR (hxV s hs)
  have hxc : ContinuousOn x (Set.uIcc a b) := fun s hs => (hx s hs).continuousAt.continuousWithinAt
  have hfd : ContinuousOn (fun y => fderiv ℝ (roundClock S.L) y) (outsideContent R) :=
    (roundClock_contDiffOn hL hLR).continuousOn_fderiv_of_isOpen (outsideContent_isOpen R)
      (by simp)
  have hfdx : ContinuousOn (fun s => fderiv ℝ (roundClock S.L) (x s)) (Set.uIcc a b) :=
    hfd.comp hxc (fun s hs => hxV s hs)
  have hnum : ContinuousOn (fun s => g (T, x s) (x' s)) (Set.uIcc a b) := by
    have h1 := hfdx.clm_apply hx'
    have e : (fun s => g (T, x s) (x' s)) =
        fun s => S.c ^ 2 * fderiv ℝ (roundClock S.L) (x s) (x' s) := by
      funext s; rfl
    rw [e]
    exact continuousOn_const.mul h1
  have hfc : ContinuousOn (fun s => f (T, x s)) (Set.uIcc a b) :=
    ((roundClock_contDiffOn hL hLR).continuousOn).comp hxc (fun s hs => hxV s hs)
  have hk : ContinuousOn (fun s => g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s))) (Set.uIcc a b) :=
    hnum.div (continuousOn_const.mul hfc) fun s hs => mul_ne_zero hc2 (hpos s hs).ne'
  exact Proofs.General.CausalBoundary.length_between_observers S f m g D hcons T x x' a b
    (hxV a Set.left_mem_uIcc) (hxV b Set.right_mem_uIcc) hx hstep hpos hk

/-- Instance of `joined_rods_from_bridge` (`Proofs/General/Scale.lean`). The rulers outside the
content from the bridge (`ROUND_STAR.md` 4.4; Document 9, 3.3 (i)).

The reference is A (`f_P = 1`) and its family let go at rest at infinite distance, moving towards
the centre (`familyA`), on the Euclidean space of three distance coordinates. Hypotheses of the
general theorem discharged: `hf`, the clock rate positive outside the content, by `clockE_pos`;
`hfP`, `f_P = 1 > 0` (A's units, DEFINITION); `hv`, the family's speed is the bridge's,
`|v|² = C²(1 − f²)`, by `roundFamily_speed`; `hw`, the family shares a time with the observers on
platforms, `∇w = v/(C²F)` with `w = sharedTime`, by `roundFamily_time` (each calculus on the case's
functions, `rs2` (k)). Kept: `hC` (`C ≠ 0`, mathematics); `hLR`: a condition on the clock rate;
there is no difference between inside and outside L. The reading of `fallerH` as the platforms' own
rulers carries the labels of `joined_rods_from_bridge` (premise 4, HINT; special relativity at a
place, IMPORT, reduced).

Gives: (i) at every place outside the content, `F = f² > 0`, the split of the family's line element
into a clock rate and the rulers `fallerH`, and `fallerH = joinedRods (1/f) n` for the direction `n`
of the family's motion: an own step along the force `ds/f` and across it `s·dψ` (the repository's
P2); (ii) `roundRods_eq_fallerH`: for every place `x` outside the content and every step `ξ`,
`h(x)ξ = fallerH(v(x))ξ`, so the rulers of `roundStar_free_path`, `roundStar_light_path` and
`roundStar_turn_constant` are these rulers. -/
theorem roundStar_joined_rods {C L R : ℝ} (hC : C ≠ 0) (hL : 0 < L) (hLR : L ≤ R) :
    (∀ y ∈ outsideE R, 0 < fallerF C (familyA C L y) ∧
      fallerF C (familyA C L y) = (1 / clockE L y)⁻¹ ^ 2 ∧
      (∀ (τ : ℝ) (ξ : P3), -(C ^ 2 * τ ^ 2) + ‖ξ - τ • familyA C L y‖ ^ 2 =
        -(C ^ 2 * fallerF C (familyA C L y) *
          (τ + inner ℝ (familyA C L y) ξ / (C ^ 2 * fallerF C (familyA C L y))) ^ 2) +
          inner ℝ ξ (fallerH C (familyA C L y) ξ)) ∧
      ∀ n : P3, ‖n‖ = 1 → familyA C L y = ‖familyA C L y‖ • n →
        ∀ ξ : P3, fallerH C (familyA C L y) ξ = joinedRods (1 / clockE L y) n ξ) ∧
    ∀ x ∈ outsideContent R, ∀ ξ : E3,
      WithLp.ofLp (fallerH C (familyA C L (WithLp.toLp 2 x)) (WithLp.toLp 2 ξ)) =
        Matrix.mulVec (roundRods L x) ξ := by
  have hb := joined_rods_from_bridge hC (outsideE R) (clockE L) 1 (clockE_pos hL hLR) one_pos
    (familyA C L) (roundFamily_speed hL hLR C) (sharedTime C L) (roundFamily_time hL hLR hC)
  refine ⟨fun y hy => ?_, fun x hx ξ => roundRods_eq_fallerH hL hLR hC hx ξ⟩
  obtain ⟨h1, h2, h3, -, -, -, -, h8⟩ := hb y hy
  exact ⟨h1, h2, h3, h8⟩

end Instances

end Proofs.Instances.RoundStar

/-! ## The axioms of every theorem -/

#print axioms Proofs.Instances.RoundStar.roundStar_free_path
#print axioms Proofs.Instances.RoundStar.roundStar_light_path
#print axioms Proofs.Instances.RoundStar.roundStar_turn_constant
#print axioms Proofs.Instances.RoundStar.roundStar_conserved_outside
#print axioms Proofs.Instances.RoundStar.roundStar_own_lengths
#print axioms Proofs.Instances.RoundStar.roundStar_own_lengths_along_path
#print axioms Proofs.Instances.RoundStar.roundStar_joined_rods
#print axioms Proofs.Instances.RoundStar.roundStar_class
#print axioms Proofs.Instances.RoundStar.roundStar_lap_zero
#print axioms Proofs.Instances.RoundStar.roundRods_eq_fallerH
