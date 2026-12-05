import Mathlib
import Proofs.General.FieldEquationsCompared

/-!
# Instances/FieldEquationsCompared: the round exterior as an instance of the general comparison

Module `Proofs.Instances.FieldEquationsCompared` (Document 7, folder `doc11`; 4 December 2026). An
INSTANCE file (series file, section 3).
The author (4 December 2026): "The case specific lean proof can ONLY use a generic lean proof and show that this is a valid example of the proof"
It imports Mathlib and one general file, `Proofs.General.FieldEquationsCompared` (with `Proofs.General.Members`,
`Proofs.General.FieldEquations` and `Proofs.General.Curvature` through it). Each theorem applies a
general theorem to the case's functions and discharges its hypotheses; the `lemma`s are calculus of
the case's own functions (the derivatives of the round clock rate and rulers on the labels, their
determinant and inverse, the divergence of a radial field). No physical step is proved in this
file.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

## The case (the worked example of the document's 5.2, W6)

One round arrangement every part of which is still, at the places outside all its content: the
labels `w` of three distance coordinates (`E3`; one time coordinate and three distance coordinates,
the specific case the author allows) with `gridRadius w = √(Σ wᵢ²) > r₀ ≥ 0`, the content lying at
`gridRadius ≤ r₀`. The rulers `roundRulers Y`: along the force the own step `ds/Y`, across it the
sphere of area radius `s = gridRadius` with the own area `4πs²`; `Y` is EVERY positive function with
three continuous derivatives (every rulers `Y > 0`, as the stub asks). The clock rate `radialClock F = F ∘
gridRadius`, with `F` positive and three times continuously differentiable, `F′ = Fd`. The amount
inside every ball outside the content is the whole amount `𝓜`, and `m = G𝓜/C²`.

* Ours (A3.3): law (T) on the balls with the clock step, `f·g·s² = G𝓜` with `g = C²Y f′/f`, in the
  case's readings `s²·Y·F′ = m` (`hlaw`).
* The one fixed number (his object (2) put into our derivation; the hypothesis under test): on the
  balls `g·s² = G𝓜`, in the case's readings `s²·Y·F′ = m·F` (`hfix`).

The step from each law on the balls to its form in the case's readings is the case's reading, not a
statement of this file: the holding acceleration that the observer on a platform on the sphere of
area radius `s` reads is `g = C²·Y·F′/F` (the clock step, `clockStep_from_conservation`), the same at
every place of the sphere (the case is round); the sphere's own area is `4πs²` (the case's rulers);
and every ball outside the content holds the whole amount. `hlaw` and `hfix` enter as hypotheses with
these readings; no theorem of this file derives them, and no general theorem on law (T) on regions
(`conserved_iff_clock_curvature_totals`, `law_from_point_amount`) is applied to them.

General results, each with its general derivation: `fixed_number_excludes_empty_time_time` and
`lap_log` (`Proofs/General/FieldEquationsCompared.lean`; the document's 3.5 (iv), F7.5;
`doc11\derive\FIELD_EQUATIONS_COMPARED.md` 5.2 with `reviews\CHECK-COMPARE.md` 7.3);
`ricci_00` (`Proofs/General/Curvature.lean`) with `laplacian_divergence_form`
(`Proofs/General/FieldEquations.lean`): `R₀₀ = C²f·Δ_h f` for every clock rate and every rulers of
the class (Document 6, 3.1). His equation for empty space, used only through its time–time
component `R₀₀ = 0`, and the reading of his time–time component as `−C²f²`: IMPORT, comparison side.

## Not in this file

`round_radial_identity` (the stub's instance of `einstein_along_direction`, LO-3, a specific class,
flagged): not written. No general statement is missing (`einstein_along_direction` is on file);
what it needs is calculus of the case not done here: the Christoffel symbols of the round rulers on
the labels in a neighbourhood (`rulerChr`, from the first derivatives of `roundRulers Y`) and their
first derivatives (from the second derivatives of `Y`), to evaluate the three components of the
curvature `einstein_along_direction` returns.

## Which of Einstein's objects each theorem tests

`round_fixed_number_not_empty`: his object (2), the one fixed number, set beside his object (3)
through one of his ten equations, `R₀₀ = 0`. `round_variable_empty`: our law (T) on the balls, set
beside his time–time equation for empty space. Neither is a result for or against his equations,
and neither says that a solution of his equations breaks the conservation laws. The premise of
general relativity they bear on: that his one fixed number can stand in every observer's law; with
it not even his time–time equation for empty space holds outside the round content, whatever the
rulers.
-/

open Filter Topology
open Proofs.KnownFalse Proofs.General.DoesNotImply Proofs.FieldEquations
open Proofs.General.Curvature Proofs.General.FieldEquations Proofs.General.FieldEquationsCompared
open Matrix

namespace Proofs.Instances.FieldEquationsCompared

/-- The radius of the labels, `s = √(Σ wᵢ²)`: the area radius on the case's rulers. A definition. -/
noncomputable def gridRadius (w : E3) : ℝ := Real.sqrt (∑ i, w i ^ 2)

/-- Round rulers with the factor `Y` along the force: `h = 1 + (1/Y(s)² − 1)·w⊗w/s²`, so that the
own step along the force is `ds/Y` and the sphere of area radius `s` has the own area `4πs²`. A
definition. -/
noncomputable def roundRulers (Y : ℝ → ℝ) (w : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + ((1 / Y (gridRadius w) ^ 2 - 1) / gridRadius w ^ 2) • vecMulVec w w

/-- The clock rate of a round arrangement, `F` of the area radius. A definition. -/
noncomputable def radialClock (F : ℝ → ℝ) (w : E3) : ℝ := F (gridRadius w)

/-- The places outside the content: area radius above `r₀`. A definition. -/
def outsideContent (r₀ : ℝ) : Set E3 := {w | r₀ < gridRadius w}

lemma gridRadius_sq (w : E3) : gridRadius w ^ 2 = ∑ i, w i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (w i))

lemma continuous_gridRadius : Continuous gridRadius :=
  Real.continuous_sqrt.comp (by fun_prop)

lemma isOpen_outsideContent (r₀ : ℝ) : IsOpen (outsideContent r₀) :=
  isOpen_lt continuous_const continuous_gridRadius

lemma contDiff_sumsq : ContDiff ℝ ⊤ (fun w : E3 => ∑ i, w i ^ 2) :=
  by fun_prop

lemma contDiffAt_gridRadius {w : E3} (hw : 0 < gridRadius w) : ContDiffAt ℝ ⊤ gridRadius w := by
  have hs : (∑ i, w i ^ 2) ≠ 0 := by
    intro h0
    have : gridRadius w = 0 := by unfold gridRadius; rw [h0, Real.sqrt_zero]
    linarith
  exact contDiff_sumsq.contDiffAt.sqrt hs

lemma pdS_coord (i k : Fin 3) (z : E3) : pdS k (fun w : E3 => w i) z = if k = i then 1 else 0 := by
  unfold pdS
  have : fderiv ℝ (fun w : E3 => w i) z = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i :=
    (hasFDerivAt_apply i z).fderiv
  rw [this]
  simp [Pi.single_apply, eq_comm]

lemma pdS_comp {G : ℝ → ℝ} {g' : ℝ} {F : E3 → ℝ} {z : E3} (hG : HasDerivAt G g' (F z))
    (hF : DifferentiableAt ℝ F z) (k : Fin 3) : pdS k (fun w => G (F w)) z = g' * pdS k F z := by
  unfold pdS
  have h := hG.comp_hasFDerivAt z hF.hasFDerivAt
  rw [show (fun w => G (F w)) = G ∘ F from rfl, h.fderiv]
  simp

lemma pdS_gridRadius {z : E3} (hz : 0 < gridRadius z) (k : Fin 3) :
    pdS k gridRadius z = z k / gridRadius z := by
  have hs : 0 < ∑ i, z i ^ 2 := by rw [← gridRadius_sq]; positivity
  have hsd : DifferentiableAt ℝ (fun w : E3 => ∑ i, w i ^ 2) z :=
    contDiff_sumsq.contDiffAt.differentiableAt (by simp)
  have e : gridRadius = fun w => Real.sqrt (∑ i, w i ^ 2) := rfl
  rw [e, pdS_comp (F := fun w : E3 => ∑ i, w i ^ 2) (Real.hasDerivAt_sqrt hs.ne') hsd]
  have h2 : pdS k (fun w : E3 => ∑ i, w i ^ 2) z = 2 * z k := by
    rw [pdS_sum (H := fun i (w : E3) => w i ^ 2) Finset.univ
      (fun i _ => (differentiableAt_apply i z).pow 2) k]
    have : ∀ i, pdS k (fun w : E3 => w i ^ 2) z = 2 * z i * (if k = i then 1 else 0) := by
      intro i
      rw [pdS_comp (hasDerivAt_pow 2 (z i)) (differentiableAt_apply i z), pdS_coord]
      simp
    simp only [this]
    simp [Finset.sum_ite_eq]
  rw [h2]
  have hr : 0 < Real.sqrt (∑ i, z i ^ 2) := Real.sqrt_pos.mpr hs
  field_simp

lemma sum_sq_pos {w : E3} (hw : 0 < gridRadius w) : 0 < ∑ i, w i ^ 2 := by
  rw [← gridRadius_sq]; positivity

lemma roundRulers_apply (Y : ℝ → ℝ) (w : E3) (i j : Fin 3) :
    roundRulers Y w i j = (if i = j then 1 else 0) +
      (1 / Y (gridRadius w) ^ 2 - 1) / gridRadius w ^ 2 * (w i * w j) := by
  simp [roundRulers, vecMulVec, Matrix.one_apply]

lemma roundRulers_det (Y : ℝ → ℝ) {w : E3} (hw : 0 < gridRadius w) :
    (roundRulers Y w).det = 1 / Y (gridRadius w) ^ 2 := by
  have h2 := gridRadius_sq w
  simp only [Fin.sum_univ_three] at h2
  have hs : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≠ 0 := by rw [← h2]; positivity
  rw [Matrix.det_fin_three]
  simp only [roundRulers_apply, h2]
  simp
  field_simp
  ring

lemma roundRulers_inv (Y : ℝ → ℝ) {w : E3} (hw : 0 < gridRadius w) (hY : Y (gridRadius w) ≠ 0) :
    (roundRulers Y w)⁻¹ = 1 + ((Y (gridRadius w) ^ 2 - 1) / gridRadius w ^ 2) • vecMulVec w w := by
  apply Matrix.inv_eq_right_inv
  have h2 := gridRadius_sq w
  simp only [Fin.sum_univ_three] at h2
  have hs : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≠ 0 := by rw [← h2]; positivity
  ext i j
  simp only [roundRulers, Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
    vecMulVec, of_apply, Matrix.one_apply, smul_eq_mul, h2]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

lemma roundRulers_posDef (Y : ℝ → ℝ) {w : E3} (hw : 0 < gridRadius w) (hY : Y (gridRadius w) ≠ 0) :
    (roundRulers Y w).PosDef := by
  have h2 := gridRadius_sq w
  simp only [Fin.sum_univ_three] at h2
  have hr : 0 < gridRadius w ^ 2 := by positivity
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · refine IsHermitian.ext fun i j => ?_
    simp [roundRulers, vecMulVec, Matrix.one_apply, mul_comm, eq_comm]
  · simp only [star_trivial]
    have e : v ⬝ᵥ (roundRulers Y w *ᵥ v) = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) +
        (1 / Y (gridRadius w) ^ 2 - 1) / gridRadius w ^ 2 * (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) ^ 2 := by
      simp only [roundRulers, dotProduct, mulVec, Fin.sum_univ_three, Matrix.add_apply,
        Matrix.smul_apply, vecMulVec, of_apply, Matrix.one_apply, smul_eq_mul]
      simp
      ring
    rw [e]
    set p := w 0 * v 0 + w 1 * v 1 + w 2 * v 2 with hp
    set q := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 with hq
    have hq0 : 0 < q := by
      by_contra hneg
      apply hv
      have h0 : q = 0 := le_antisymm (not_lt.mp hneg) (by positivity)
      have a0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have a1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have a2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      funext i; fin_cases i <;> simp [a0, a1, a2]
    have hcs : p ^ 2 ≤ gridRadius w ^ 2 * q := by
      rw [h2, hp, hq]
      nlinarith [sq_nonneg (w 0 * v 1 - w 1 * v 0), sq_nonneg (w 0 * v 2 - w 2 * v 0),
        sq_nonneg (w 1 * v 2 - w 2 * v 1)]
    have e2 : q + (1 / Y (gridRadius w) ^ 2 - 1) / gridRadius w ^ 2 * p ^ 2 =
        (q - p ^ 2 / gridRadius w ^ 2) + p ^ 2 / (Y (gridRadius w) ^ 2 * gridRadius w ^ 2) := by
      field_simp
      ring
    rw [e2]
    have t1 : 0 ≤ q - p ^ 2 / gridRadius w ^ 2 := by
      rw [sub_nonneg, div_le_iff₀ hr]; linarith
    have hY2 : 0 < Y (gridRadius w) ^ 2 := by positivity
    by_cases hp0 : p = 0
    · rw [hp0]; simp; exact hq0
    · have t2 : 0 < p ^ 2 / (Y (gridRadius w) ^ 2 * gridRadius w ^ 2) := by positivity
      linarith

lemma pdS_radialClock {F : ℝ → ℝ} {Fd : ℝ} {z : E3} (hz : 0 < gridRadius z)
    (hF : HasDerivAt F Fd (gridRadius z)) (k : Fin 3) :
    pdS k (radialClock F) z = Fd * (z k / gridRadius z) := by
  have hd : DifferentiableAt ℝ gridRadius z :=
    (contDiffAt_gridRadius hz).differentiableAt (by simp)
  rw [show radialClock F = fun w => F (gridRadius w) from rfl, pdS_comp hF hd, pdS_gridRadius hz]

/-- The divergence of a radial field `w ↦ G(r)·w`. -/
lemma div_radial {Gf : ℝ → ℝ} {Gd : ℝ} {z : E3} (hz : 0 < gridRadius z)
    (hG : HasDerivAt Gf Gd (gridRadius z)) :
    ∑ i, pdS i (fun w => Gf (gridRadius w) * w i) z = gridRadius z * Gd + 3 * Gf (gridRadius z) := by
  have hd : DifferentiableAt ℝ gridRadius z :=
    (contDiffAt_gridRadius hz).differentiableAt (by simp)
  have hGd : DifferentiableAt ℝ (fun w => Gf (gridRadius w)) z := hG.differentiableAt.comp z hd
  have e : ∀ i, pdS i (fun w => Gf (gridRadius w) * w i) z =
      Gf (gridRadius z) + Gd * (z i ^ 2 / gridRadius z) := by
    intro i
    rw [pdS_mul hGd (differentiableAt_apply i z), pdS_coord, pdS_comp hG hd, pdS_gridRadius hz]
    simp
    ring
  simp only [e, Fin.sum_univ_three]
  have h2 := gridRadius_sq z
  simp only [Fin.sum_univ_three] at h2
  have hr : gridRadius z ≠ 0 := hz.ne'
  field_simp
  linear_combination (-Gd) * h2

lemma pos_of_outside {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {w : E3} (hw : w ∈ outsideContent r₀) :
    0 < gridRadius w := lt_of_le_of_lt hr₀ hw

/-- The case is of the class `StillArrangement` on the places outside the content (calculus). -/
lemma round_class {C r₀ : ℝ} {F Y : ℝ → ℝ} (hC : C ≠ 0) (hr₀ : 0 ≤ r₀)
    (hF3 : ContDiffOn ℝ 3 F (Set.Ioi r₀)) (hFpos : ∀ r, r₀ < r → 0 < F r)
    (hY3 : ContDiffOn ℝ 3 Y (Set.Ioi r₀)) (hYpos : ∀ r, r₀ < r → 0 < Y r) :
    StillArrangement C (radialClock F) (roundRulers Y) (outsideContent r₀) where
  hC := hC
  isOpen := isOpen_outsideContent r₀
  f_C3 := fun w hw =>
    ((hF3.contDiffAt (Ioi_mem_nhds hw)).comp w
      ((contDiffAt_gridRadius (pos_of_outside hr₀ hw)).of_le le_top)).contDiffWithinAt
  f_pos := fun w hw => hFpos _ hw
  h_C3 := fun i j w hw => by
    have hw0 := pos_of_outside hr₀ hw
    have hR : ContDiffAt ℝ 3 gridRadius w := (contDiffAt_gridRadius hw0).of_le le_top
    have hYR : ContDiffAt ℝ 3 (fun y => Y (gridRadius y)) w :=
      (hY3.contDiffAt (Ioi_mem_nhds hw)).comp w hR
    have hYne : Y (gridRadius w) ≠ 0 := (hYpos _ hw).ne'
    have e : (fun y => roundRulers Y y i j) = fun y => (if i = j then (1 : ℝ) else 0) +
        (1 / Y (gridRadius y) ^ 2 - 1) / gridRadius y ^ 2 * (y i * y j) := by
      funext y; exact roundRulers_apply Y y i j
    rw [e]
    refine ContDiffAt.contDiffWithinAt ?_
    refine contDiffAt_const.add (ContDiffAt.mul (ContDiffAt.div ?_ (hR.pow 2) (by positivity)) ?_)
    · exact (contDiffAt_const.div (hYR.pow 2) (pow_ne_zero 2 hYne)).sub contDiffAt_const
    · fun_prop
  h_pos := fun w hw => roundRulers_posDef Y (pos_of_outside hr₀ hw) (hYpos _ hw).ne'

lemma sqrt_det_round (Y : ℝ → ℝ) {w : E3} (hw : 0 < gridRadius w) (hY : 0 < Y (gridRadius w)) :
    Real.sqrt (roundRulers Y w).det = 1 / Y (gridRadius w) := by
  rw [roundRulers_det Y hw, show (1 : ℝ) / Y (gridRadius w) ^ 2 = (1 / Y (gridRadius w)) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

/-- The readings field of the round case at a place: `√det h · h⁻¹ df = (Y·F′/r)·w`. -/
lemma field_round {F Y : ℝ → ℝ} {Fd : ℝ} {w : E3} (hw : 0 < gridRadius w) (hY : 0 < Y (gridRadius w))
    (hF : HasDerivAt F Fd (gridRadius w)) (i : Fin 3) :
    Real.sqrt (roundRulers Y w).det * ∑ j, (roundRulers Y w)⁻¹ i j * pdS j (radialClock F) w =
      Y (gridRadius w) * Fd / gridRadius w * w i := by
  rw [sqrt_det_round Y hw hY, roundRulers_inv Y hw hY.ne']
  simp only [pdS_radialClock hw hF]
  have h2 := gridRadius_sq w
  simp only [Fin.sum_univ_three] at h2
  have hr : gridRadius w ≠ 0 := hw.ne'
  have hYn : Y (gridRadius w) ≠ 0 := hY.ne'
  simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, vecMulVec, of_apply,
    Matrix.one_apply, smul_eq_mul]
  fin_cases i
  · simp; field_simp; linear_combination (Fd * w 0 * (1 - Y (gridRadius w) ^ 2)) * h2
  · simp; field_simp; linear_combination (Fd * w 1 * (1 - Y (gridRadius w) ^ 2)) * h2
  · simp; field_simp; linear_combination (Fd * w 2 * (1 - Y (gridRadius w) ^ 2)) * h2

/-- The Laplacian on the rulers of the round case, `Δ_h f = Y·(s·G′ + 3G)` where the readings field
is `G(s)·w`: calculus, through the identity of mathematics `laplacian_divergence_form`. -/
lemma lap_round {C r₀ : ℝ} {F Y Fd Gf : ℝ → ℝ} {Gd : ℝ}
    (D : StillArrangement C (radialClock F) (roundRulers Y) (outsideContent r₀)) (hr₀ : 0 ≤ r₀)
    (hYpos : ∀ r, r₀ < r → 0 < Y r) (hFd : ∀ r, r₀ < r → HasDerivAt F (Fd r) r)
    (hGf : ∀ r, r₀ < r → Y r * Fd r / r = Gf r) {z : E3} (hz : z ∈ outsideContent r₀)
    (hGd : HasDerivAt Gf Gd (gridRadius z)) :
    lapRulers (roundRulers Y) (radialClock F) z =
      Y (gridRadius z) * (gridRadius z * Gd + 3 * Gf (gridRadius z)) := by
  have hz0 := pos_of_outside hr₀ hz
  have hL := (laplacian_divergence_form D hz 0).1
  rw [← hL]
  have hsum : ∀ i, pdS i (fun w => Real.sqrt (roundRulers Y w).det *
      ∑ j, (roundRulers Y w)⁻¹ i j * pdS j (radialClock F) w) z =
      pdS i (fun w => Gf (gridRadius w) * w i) z := by
    intro i
    apply pdS_congr
    filter_upwards [(isOpen_outsideContent r₀).mem_nhds hz] with w hw
    rw [field_round (pos_of_outside hr₀ hw) (hYpos _ hw) (hFd _ hw) i, hGf (gridRadius w) hw]
  simp only [hsum]
  rw [div_radial hz0 hGd, sqrt_det_round Y hz0 (hYpos _ hz)]
  have := (hYpos _ hz).ne'
  field_simp

/-- `|df|²_h` in the round case: `Y²·F′²`. -/
lemma grad_sq_round {F Y : ℝ → ℝ} {Fd : ℝ} {w : E3} (hw : 0 < gridRadius w)
    (hY : 0 < Y (gridRadius w)) (hF : HasDerivAt F Fd (gridRadius w)) :
    ∑ a, ∑ b, (roundRulers Y w)⁻¹ a b * pdS a (radialClock F) w * pdS b (radialClock F) w =
      Y (gridRadius w) ^ 2 * Fd ^ 2 := by
  rw [roundRulers_inv Y hw hY.ne']
  simp only [pdS_radialClock hw hF]
  have h2 := gridRadius_sq w
  simp only [Fin.sum_univ_three] at h2
  have hr : gridRadius w ≠ 0 := hw.ne'
  have key : ∑ a, ∑ b, ((1 : Matrix (Fin 3) (Fin 3) ℝ) +
      ((Y (gridRadius w) ^ 2 - 1) / gridRadius w ^ 2) • vecMulVec w w) a b *
        (Fd * (w a / gridRadius w)) * (Fd * (w b / gridRadius w)) =
      Fd ^ 2 / gridRadius w ^ 2 * ((w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) +
        (Y (gridRadius w) ^ 2 - 1) / gridRadius w ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) ^ 2) := by
    simp [Fin.sum_univ_three, Matrix.one_apply, vecMulVec]
    ring
  rw [key, ← h2]
  field_simp
  ring

lemma hasDerivAt_inv_cube (m : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun y => m / y ^ 3) (-(3 * m) / r ^ 4) r := by
  have h := (hasDerivAt_const r m).div (hasDerivAt_pow 3 r) (pow_ne_zero 3 hr)
  refine h.congr_deriv ?_
  field_simp
  ring

lemma injOn_of_deriv_ne {F Fd : ℝ → ℝ} {r₀ : ℝ} (hFd : ∀ r, r₀ < r → HasDerivAt F (Fd r) r)
    (hne : ∀ r, r₀ < r → Fd r ≠ 0) {a b : ℝ} (ha : r₀ < a) (hb : r₀ < b) (hab : a ≠ b) :
    F a ≠ F b := by
  rcases lt_or_gt_of_ne hab with h | h
  · intro heq
    have hc : ContinuousOn F (Set.Icc a b) := fun x hx =>
      (hFd x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc', hd⟩ := exists_hasDerivAt_eq_slope F Fd h hc
      (fun x hx => hFd x (lt_trans ha hx.1))
    rw [heq, sub_self, zero_div] at hd
    exact hne c (lt_trans ha hc'.1) hd
  · intro heq
    have hc : ContinuousOn F (Set.Icc b a) := fun x hx =>
      (hFd x (lt_of_lt_of_le hb hx.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc', hd⟩ := exists_hasDerivAt_eq_slope F Fd h hc
      (fun x hx => hFd x (lt_trans hb hx.1))
    rw [heq, sub_self, zero_div] at hd
    exact hne c (lt_trans hb hc'.1) hd

/-- Instance of `ricci_00` (`Proofs/General/Curvature.lean`). With `laplacian_divergence_form`
(`Proofs/General/FieldEquations.lean`), the round exterior with our law (T) on the balls (A3.3): for
every `C ≠ 0`, every `r₀ ≥ 0`, every rulers factor `Y > 0` and every clock rate `F > 0` (each with
three continuous derivatives on `s > r₀`) with `s²·Y·F′ = m` at every `s > r₀`: the case is of the
class `StillArrangement` on the places outside the content, `Δ_h f = 0` there, and the time–time
Ricci component of `−C²f²dT² + h` is zero at every moment and every such place, for every rulers
`Y`: his equation for empty space, in its time–time component, holds with ours (the document's W6,
"With ours ... R₀₀ = 0 for every Y"). His equation, and the reading of his time–time component as
`−C²f²`: IMPORT, comparison side.

Hypotheses discharged: the class (calculus, `round_class`); `Δ_h f = 0` (calculus: the readings
field `√det h·h⁻¹df = (Y F′/s)·w = m·w/s³` has divergence zero). Hypotheses of the case, with their
labels: `hlaw`, law (T) on the balls about the centre in the case's readings (A3.3; law (T) DERIVED by
`law_from_point_amount` from H-P, HINT, and the law at infinite distance, OBSERVED); `hF3`, `hY3`,
`hFpos`, `hYpos`, `hFd`: the class (mathematics). A member: `Y = 1`, `F = 1 − m/s` with
`0 < r₀`, `m ≤ r₀` (`member_variable`). -/
theorem round_variable_empty {C m r₀ : ℝ} {F Y Fd : ℝ → ℝ} (hC : C ≠ 0) (hr₀ : 0 ≤ r₀)
    (hF3 : ContDiffOn ℝ 3 F (Set.Ioi r₀)) (hFpos : ∀ r, r₀ < r → 0 < F r)
    (hY3 : ContDiffOn ℝ 3 Y (Set.Ioi r₀)) (hYpos : ∀ r, r₀ < r → 0 < Y r)
    (hFd : ∀ r, r₀ < r → HasDerivAt F (Fd r) r)
    (hlaw : ∀ r, r₀ < r → r ^ 2 * Y r * Fd r = m) :
    StillArrangement C (radialClock F) (roundRulers Y) (outsideContent r₀) ∧
    (∀ z ∈ outsideContent r₀, lapRulers (roundRulers Y) (radialClock F) z = 0) ∧
    ∀ x : X4, placeOf x ∈ outsideContent r₀ →
      ricci (arrangementMetric C (radialClock F) (roundRulers Y)) x 0 0 = 0 := by
  have D := round_class hC hr₀ hF3 hFpos hY3 hYpos
  have hGf : ∀ r, r₀ < r → Y r * Fd r / r = m / r ^ 3 := by
    intro r hr
    have hr0 : r ≠ 0 := (lt_of_le_of_lt hr₀ hr).ne'
    rw [← hlaw r hr]; field_simp
  have hlap : ∀ z ∈ outsideContent r₀, lapRulers (roundRulers Y) (radialClock F) z = 0 := by
    intro z hz
    have hz0 := pos_of_outside hr₀ hz
    rw [lap_round D hr₀ hYpos hFd hGf hz (hasDerivAt_inv_cube m hz0.ne')]
    field_simp
    ring
  refine ⟨D, hlap, fun x hx => ?_⟩
  rw [D.ricci_00 hx]
  have := hlap _ hx
  unfold lapRulers at this
  rw [this, mul_zero]

/-- Instance of `fixed_number_excludes_empty_time_time` (`Proofs/General/FieldEquationsCompared.lean`).
With `lap_log` (the same file) and `ricci_00` (`Proofs/General/Curvature.lean`), the round exterior
with the one fixed number in the law of every observer on the balls (his object (2) put into our
derivation: the hypothesis under test): for every `C ≠ 0`, every `r₀ ≥ 0`, every `m ≠ 0` (`𝓜 ≠ 0`),
every rulers factor `Y > 0` and every clock rate `F > 0` (each with three continuous derivatives on
`s > r₀`) with `s²·Y·F′ = m·F` at every `s > r₀`:

* (i) the case is of the class `StillArrangement` on the places outside the content;
* (ii) `Δ_h ln f = 0` at every place outside the content: hypothesis `hfix` of G-FN is met;
* (iii) on every connected open set of places outside the content that holds two places of
  different area radius, his time–time equation for empty space, `R₀₀ = 0` (IMPORT, comparison
  side), fails at some point
  (G-FN: with (ii) and `R₀₀ = 0` there, the clock rate would be the same at every place of the set;
  it is not, since `F′ ≠ 0`);
* (iv) its value: `R₀₀ = C²·m²·f²/s⁴` at every moment and every place outside the content, not zero
  (the document's W6, `R₀₀ = C²(G𝓜/C²)²f²/r⁴`), for every rulers `Y`.

Hypotheses discharged: the class (calculus); G-FN's `hfix` (calculus with `lap_log`: `Δ_h f = m²F/s⁴`
and `|df|²_h = (mF/s²)²`); G-FN's `hUV`, `hUo`, `hUc` are those of the set in (iii); the clock rate
not the same at two places of different area radius (calculus: `F′ = mF/(s²Y) ≠ 0`, and the mean
value theorem). Hypotheses of the case, with their labels: `hfix`, the one fixed number in the law of the
observers on each ball, in the case's readings (HYPOTHESIS under test; his object (2)); the rest the
class (mathematics). A member: `Y = 1`, `F = exp(−m/s)` with `0 < r₀` (`member_fixed_number`;
the document's "nothing updated" reading). -/
theorem round_fixed_number_not_empty {C m r₀ : ℝ} {F Y Fd : ℝ → ℝ} (hC : C ≠ 0) (hr₀ : 0 ≤ r₀)
    (hF3 : ContDiffOn ℝ 3 F (Set.Ioi r₀)) (hFpos : ∀ r, r₀ < r → 0 < F r)
    (hY3 : ContDiffOn ℝ 3 Y (Set.Ioi r₀)) (hYpos : ∀ r, r₀ < r → 0 < Y r)
    (hFd : ∀ r, r₀ < r → HasDerivAt F (Fd r) r)
    (hfix : ∀ r, r₀ < r → r ^ 2 * Y r * Fd r = m * F r) (hm : m ≠ 0) :
    StillArrangement C (radialClock F) (roundRulers Y) (outsideContent r₀) ∧
    (∀ z ∈ outsideContent r₀,
      lapRulers (roundRulers Y) (fun w => Real.log (radialClock F w)) z = 0) ∧
    (∀ U ⊆ outsideContent r₀, IsOpen U → IsPreconnected U →
      (∃ z ∈ U, ∃ w ∈ U, gridRadius z ≠ gridRadius w) →
      ∃ x : X4, placeOf x ∈ U ∧
        ricci (arrangementMetric C (radialClock F) (roundRulers Y)) x 0 0 ≠ 0) ∧
    ∀ x : X4, placeOf x ∈ outsideContent r₀ →
      ricci (arrangementMetric C (radialClock F) (roundRulers Y)) x 0 0 =
        C ^ 2 * m ^ 2 * radialClock F (placeOf x) ^ 2 / gridRadius (placeOf x) ^ 4 := by
  have D := round_class hC hr₀ hF3 hFpos hY3 hYpos
  have hGf : ∀ r, r₀ < r → Y r * Fd r / r = m * F r / r ^ 3 := by
    intro r hr
    have hr0 : r ≠ 0 := (lt_of_le_of_lt hr₀ hr).ne'
    have e : Y r * Fd r = m * F r / r ^ 2 := by
      rw [← hfix r hr]; field_simp
    rw [e]; field_simp
  -- the Laplacian of the clock rate on the rulers: `m²F/r⁴`
  have hlapf : ∀ z ∈ outsideContent r₀, lapRulers (roundRulers Y) (radialClock F) z =
      m ^ 2 * F (gridRadius z) / gridRadius z ^ 4 := by
    intro z hz
    have hz0 := pos_of_outside hr₀ hz
    set r := gridRadius z with hrdef
    have hr0 : r ≠ 0 := hz0.ne'
    have hGd : HasDerivAt (fun y => m * F y / y ^ 3)
        ((m * Fd r * r ^ 3 - m * F r * (3 * r ^ 2)) / (r ^ 3) ^ 2) r :=
      ((hFd r hz).const_mul m).div (hasDerivAt_pow 3 r) (pow_ne_zero 3 hr0)
    rw [lap_round D hr₀ hYpos hFd hGf hz hGd]
    have e : Y r * Fd r = m * F r / r ^ 2 := by
      rw [← hfix r hz]; field_simp
    have e2 : Y r * (r * ((m * Fd r * r ^ 3 - m * F r * (3 * r ^ 2)) / (r ^ 3) ^ 2) +
        3 * (m * F r / r ^ 3)) = m * (Y r * Fd r) / r ^ 2 := by
      field_simp; ring
    rw [e2, e]
    field_simp
  have hgrad : ∀ z ∈ outsideContent r₀,
      ∑ a, ∑ b, (roundRulers Y z)⁻¹ a b * pdS a (radialClock F) z * pdS b (radialClock F) z =
        (m * F (gridRadius z) / gridRadius z ^ 2) ^ 2 := by
    intro z hz
    have hz0 := pos_of_outside hr₀ hz
    rw [grad_sq_round hz0 (hYpos _ hz) (hFd _ hz)]
    have e : Y (gridRadius z) * Fd (gridRadius z) = m * F (gridRadius z) / gridRadius z ^ 2 := by
      have := hz0.ne'
      rw [← hfix (gridRadius z) hz]; field_simp
    rw [← e]; ring
  have hloglap : ∀ z ∈ outsideContent r₀,
      lapRulers (roundRulers Y) (fun w => Real.log (radialClock F w)) z = 0 := by
    intro z hz
    have hz0 := pos_of_outside hr₀ hz
    rw [lap_log D hz, hlapf z hz, hgrad z hz]
    have hF0 : F (gridRadius z) ≠ 0 := (hFpos _ hz).ne'
    have hr0 : gridRadius z ≠ 0 := hz0.ne'
    show m ^ 2 * F (gridRadius z) / gridRadius z ^ 4 / F (gridRadius z) -
      (m * F (gridRadius z) / gridRadius z ^ 2) ^ 2 / F (gridRadius z) ^ 2 = 0
    field_simp
    ring
  refine ⟨D, hloglap, fun U hUV hUo hUc ⟨z, hz, w, hw, hne⟩ => ?_, fun x hx => ?_⟩
  · by_contra hall
    push Not at hall
    have hconst := (fixed_number_excludes_empty_time_time D hUV hUo hUc
      (fun y hy => hloglap y (hUV hy)) hall).2.2 z hz w hw
    have hFdne : ∀ r, r₀ < r → Fd r ≠ 0 := by
      intro r hr h0
      have := hfix r hr
      rw [h0, mul_zero] at this
      exact (mul_ne_zero hm (hFpos r hr).ne') this.symm
    exact injOn_of_deriv_ne hFd hFdne (hUV hz) (hUV hw) hne hconst
  · rw [D.ricci_00 hx]
    have := hlapf _ hx
    unfold lapRulers at this
    rw [this]
    show C ^ 2 * F (gridRadius (placeOf x)) * (m ^ 2 * F (gridRadius (placeOf x)) /
      gridRadius (placeOf x) ^ 4) = _
    unfold radialClock
    ring


/-- A member of `round_variable_empty`'s hypotheses (calculus): `Y = 1`, `F = 1 − m/s`, `Fd = m/s²`,
for every `m` and `r₀` with `0 < r₀` and `m ≤ r₀`. -/
lemma member_variable (m r₀ : ℝ) (hr₀ : 0 < r₀) (hm : m ≤ r₀) :
    ContDiffOn ℝ 3 (fun r : ℝ => 1 - m / r) (Set.Ioi r₀) ∧ (∀ r, r₀ < r → 0 < 1 - m / r) ∧
    ContDiffOn ℝ 3 (fun _ : ℝ => (1 : ℝ)) (Set.Ioi r₀) ∧ (∀ r, r₀ < r → (0 : ℝ) < 1) ∧
    (∀ r, r₀ < r → HasDerivAt (fun r : ℝ => 1 - m / r) (m / r ^ 2) r) ∧
    (∀ r, r₀ < r → r ^ 2 * 1 * (m / r ^ 2) = m) := by
  refine ⟨contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id
      (fun r hr => (hr₀.trans (Set.mem_Ioi.mp hr)).ne')), fun r hr => ?_, contDiffOn_const,
    fun _ _ => one_pos, fun r hr => ?_, fun r hr => ?_⟩
  · have hr0 : 0 < r := hr₀.trans hr
    have : m / r < 1 := by rw [div_lt_one hr0]; linarith
    linarith
  · have hr0 : r ≠ 0 := (hr₀.trans hr).ne'
    have h := (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_const r m).div (hasDerivAt_id r) hr0)
    refine h.congr_deriv ?_
    simp
    field_simp
  · have hr0 : r ≠ 0 := (hr₀.trans hr).ne'
    field_simp

/-- A member of `round_fixed_number_not_empty`'s hypotheses (calculus): `Y = 1`,
`F = exp(−m/s)`, `Fd = exp(−m/s)·m/s²`, for every `m` and every `r₀ > 0`. -/
lemma member_fixed_number (m r₀ : ℝ) (hr₀ : 0 < r₀) :
    ContDiffOn ℝ 3 (fun r : ℝ => Real.exp (-(m / r))) (Set.Ioi r₀) ∧
    (∀ r, r₀ < r → 0 < Real.exp (-(m / r))) ∧
    ContDiffOn ℝ 3 (fun _ : ℝ => (1 : ℝ)) (Set.Ioi r₀) ∧ (∀ r, r₀ < r → (0 : ℝ) < 1) ∧
    (∀ r, r₀ < r → HasDerivAt (fun r : ℝ => Real.exp (-(m / r)))
      (Real.exp (-(m / r)) * (m / r ^ 2)) r) ∧
    (∀ r, r₀ < r → r ^ 2 * 1 * (Real.exp (-(m / r)) * (m / r ^ 2)) = m * Real.exp (-(m / r))) := by
  refine ⟨(contDiffOn_const.div contDiffOn_id
      (fun r hr => (hr₀.trans (Set.mem_Ioi.mp hr)).ne')).neg.exp, fun r _ => Real.exp_pos _,
    contDiffOn_const, fun _ _ => one_pos, fun r hr => ?_, fun r hr => ?_⟩
  · have hr0 : r ≠ 0 := (hr₀.trans hr).ne'
    have h := (((hasDerivAt_const r m).div (hasDerivAt_id r) hr0).neg).exp
    refine h.congr_deriv ?_
    simp
    field_simp
  · have hr0 : r ≠ 0 := (hr₀.trans hr).ne'
    field_simp

end Proofs.Instances.FieldEquationsCompared

/-! ## The axioms of every theorem -/

#print axioms Proofs.Instances.FieldEquationsCompared.round_variable_empty
#print axioms Proofs.Instances.FieldEquationsCompared.round_fixed_number_not_empty
#print axioms Proofs.Instances.FieldEquationsCompared.member_variable
#print axioms Proofs.Instances.FieldEquationsCompared.member_fixed_number
