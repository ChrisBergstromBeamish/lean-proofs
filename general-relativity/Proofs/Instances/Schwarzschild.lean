import Mathlib
import Proofs.General.DoesNotImply
import Proofs.ConservationGeneral
import Proofs.General.StillSolutions

/-!
# Instances/Schwarzschild: Schwarzschild's solution beside one round still body, as instances of general results

Module `Proofs.Instances.Schwarzschild` (Document 8, folder `doc12`; 4 December 2026). An INSTANCE
file (series file, section 3).
The author (4 December 2026): "The case specific lean proof can ONLY use a generic lean proof and show that this is a valid example of the proof"
It imports Mathlib
and general files only: `Proofs.General.DoesNotImply`, `Proofs.ConservationGeneral`,
`Proofs.General.StillSolutions` (with `Proofs.General.FieldEquations` and
`Proofs.General.Curvature` through it). Each theorem applies a general theorem to the case's
functions and discharges its hypotheses; the `lemma`s are calculus of the case's own functions. No
physical step is proved in this file.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

## The case, and the general results it is an instance of

The case: one round arrangement every part of which is still, at the places outside its content,
written on the labels of three distance coordinates (`E3`; one time coordinate and three distance
coordinates, the specific case the author allows). `gridRadius w = √(Σ wᵢ²)` is the area radius on
the case's rulers. The clock rate `roundClock L = √(1 − L/gridRadius)` and the rulers
`schwRulers L` (along the force `ds/f`, across the force the sphere of area radius `s`) are, with
`α = L` and `R = s`, Schwarzschild's printed (14) read in our variables (his `g₄₄` read as the
clock rate squared and his spatial part as our rulers: IMPORT, comparison side; derivation
`doc12\derive\SCHWARZSCHILD_COMPARED.md` section 4, check `reviews\CHECK-COMPARE-S.md`), and they
are also the round instance of our own clock rate and rulers outside the content (ROUND_STAR 4.2,
4.4; in Lean that clock rate enters `Proofs/Instances/RoundStar.lean` as the case's datum, its
uniqueness for given amounts being LO-14); `L = 2G𝓜/C²` is the length of the amount `𝓜` in A's units. The places named by `L` are named
only as the labels at which this case's clock rate is not positive:
there is no difference between inside and outside L.

General results, each with its general derivation:

* `not_conserved_where_clock_ne_one`, `conservedOn_fixed_iff` (`Proofs/General/DoesNotImply.lean`):
  the one fixed number in every observer's law is conserved exactly where the clock rate is 1
  (Document 2; GR_PROMPT section 2);
* `conservedOn_iff_law_holds_amountRead` (`Proofs/ConservationGeneral.lean`): A3.3, each observer's
  law holds `𝓜/f`;
* `still_solution_amount_over_clock`, `readings_same_around_source`
  (`Proofs/General/StillSolutions.lean`): a still solution of his equation for empty space gives
  every observer on a platform `𝓜/f_p` around the whole source (Document 3, 3.5 (iv);
  `doc3\derive\CE_I.md` 3.6, check `reviews\CHECK-CE-I.md` 3.4);
* `ricci_00` (`Proofs/General/Curvature.lean`) with `laplacian_divergence_form`
  (`Proofs/General/FieldEquations.lean`): `R₀₀ = C²f·Δ_h f` for every clock rate and every rulers of
  the class (Document 6, 3.1).

## Which of Einstein's objects each theorem tests

`round_fixed_number_not_conserved` and `direction2_fixed_number_not_conserved`, with their forms at
every place `round_fixed_number_not_conserved_at_every_place` and
`direction2_fixed_number_not_conserved_at_every_place`, test his object (2), the one fixed number. `schwarzschild_exterior_empty`, `schwarzschild_exterior_totals_converge` and
`schwarzschild_exterior_amount_over_clock` concern object (3), his finished solution, read with its
own clock: it holds the variable `𝓜/f_p` through its totals. None of them is a result for or
against his equations, and none says that a solution of his equations breaks the conservation laws.
The premise of general relativity they bear on: one number for the amount of energy, the same for
every observer (Document 6, E1).
-/

open Filter Topology Real
open Proofs.ConservationGeneral
open Proofs.General.DoesNotImply
open Proofs.KnownFalse
open Proofs.KnownFalse.HiddenStaticConstant
open Proofs.FieldEquations
open Proofs.General.Curvature
open Proofs.General.FieldEquations
open Proofs.General.StillSolutions
open Matrix

namespace Proofs.Instances.Schwarzschild

/-! ## 1. The case's functions (definitions) -/

/-- The radius of the labels, `s = √(Σ wⱼ²)`: the area radius on the case's rulers. A definition. -/
noncomputable def gridRadius (x : E3) : ℝ := Real.sqrt (∑ j, x j ^ 2)

/-- The clock rate of the case outside the content, `√(1 − L/s)`. A definition. -/
noncomputable def roundClock (L : ℝ) (x : E3) : ℝ := Real.sqrt (1 - L / gridRadius x)

/-- The clock rate of Direction 2 with the bridge's rulers, `1 − L/(2s)` (SCHWARZSCHILD_COMPARED,
6.2, reading (A)). A definition. -/
noncomputable def fixedClock (L : ℝ) (x : E3) : ℝ := 1 - L / (2 * gridRadius x)

/-- The places outside the content: area radius above `R`. A definition. -/
def outsideContent (R : ℝ) : Set E3 := {x | R < gridRadius x}

/-- The clock rate as a function of the area radius, `r ↦ √(1 − L/r)`. A definition. -/
noncomputable def schwClockR (L : ℝ) (r : ℝ) : ℝ := Real.sqrt (1 - L / r)

/-- Round rulers with the factor `Y` along the force: `h = 1 + (1/Y(s)² − 1)·w⊗w/s²`, so that the
own step along the force is `ds/Y` and the sphere of area radius `s` has the own area `4πs²`. A
definition. -/
noncomputable def roundRulers (Y : ℝ → ℝ) (w : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + ((1 / Y (gridRadius w) ^ 2 - 1) / gridRadius w ^ 2) • vecMulVec w w

/-- The rulers of the case: the round rulers with `Y = f` (`ds/f` along the force). A definition. -/
noncomputable def schwRulers (L : ℝ) : E3 → Matrix (Fin 3) (Fin 3) ℝ := roundRulers (schwClockR L)

/-- The set the general statement need not cover: the labels with area radius at most `L`, where
the case's clock rate is not positive (there is no difference between inside and outside L). A
definition. -/
def labelsNotCovered (L : ℝ) : Set E3 := {x | gridRadius x ≤ L}

/-! ## 2. Calculus of the case's own functions (helpers) -/

lemma gridRadius_sq (w : E3) : gridRadius w ^ 2 = ∑ i, w i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (w i))

lemma continuous_gridRadius : Continuous gridRadius :=
  Real.continuous_sqrt.comp (by fun_prop)

lemma isOpen_outsideContent (r₀ : ℝ) : IsOpen (outsideContent r₀) :=
  isOpen_lt continuous_const continuous_gridRadius

lemma contDiff_sumsq : ContDiff ℝ ⊤ (fun w : E3 => ∑ i, w i ^ 2) := by
  fun_prop

lemma contDiffAt_gridRadius {w : E3} (hw : 0 < gridRadius w) : ContDiffAt ℝ ⊤ gridRadius w := by
  have hs : (∑ i, w i ^ 2) ≠ 0 := by
    intro h0
    have : gridRadius w = 0 := by unfold gridRadius; rw [h0, Real.sqrt_zero]
    linarith
  exact contDiff_sumsq.contDiffAt.sqrt hs

lemma pdS_coord (i k : Fin 3) (z : E3) : pdS k (fun w : E3 => w i) z = if k = i then 1 else 0 := by
  unfold pdS
  have : fderiv ℝ (fun w : E3 => w i) z =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i :=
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

lemma pdS_radial {F : ℝ → ℝ} {Fd : ℝ} {z : E3} (hz : 0 < gridRadius z)
    (hF : HasDerivAt F Fd (gridRadius z)) (k : Fin 3) :
    pdS k (fun w => F (gridRadius w)) z = Fd * (z k / gridRadius z) := by
  have hd : DifferentiableAt ℝ gridRadius z :=
    (contDiffAt_gridRadius hz).differentiableAt (by simp)
  rw [pdS_comp hF hd, pdS_gridRadius hz]

/-- The divergence of a radial field `w ↦ G(s)·w`. -/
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

/-- The case's clock rate as a function of the area radius. -/
lemma roundClock_eq (L : ℝ) : roundClock L = fun w => schwClockR L (gridRadius w) := rfl

lemma schwClockR_pos {L r : ℝ} (hL : 0 < L) (hr : L < r) : 0 < schwClockR L r := by
  have hr0 : 0 < r := hL.trans hr
  unfold schwClockR
  apply Real.sqrt_pos.mpr
  rw [sub_pos, div_lt_one hr0]
  exact hr

lemma schwClockR_contDiffOn {L : ℝ} (hL : 0 < L) : ContDiffOn ℝ 3 (schwClockR L) (Set.Ioi L) := by
  have hin : ContDiffOn ℝ 3 (fun r : ℝ => 1 - L / r) (Set.Ioi L) :=
    contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id
      (fun r hr => ((hL.trans (Set.mem_Ioi.mp hr))).ne'))
  refine hin.sqrt fun r hr => ?_
  have hr' : L < r := hr
  have hr0 : 0 < r := hL.trans hr'
  have : L / r < 1 := by rw [div_lt_one hr0]; exact hr'
  linarith

lemma schwClockR_hasDerivAt {L r : ℝ} (hL : 0 < L) (hr : L < r) :
    HasDerivAt (schwClockR L) (L / (2 * r ^ 2 * schwClockR L r)) r := by
  have hr0 : 0 < r := hL.trans hr
  have hpos : 0 < 1 - L / r := by
    rw [sub_pos, div_lt_one hr0]; exact hr
  have hin : HasDerivAt (fun y : ℝ => 1 - L / y) (L / r ^ 2) r := by
    have h := (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_const r L).div (hasDerivAt_id r) hr0.ne')
    refine h.congr_deriv ?_
    simp
    field_simp
  have h := (Real.hasDerivAt_sqrt hpos.ne').comp r hin
  refine h.congr_deriv ?_
  unfold schwClockR
  field_simp

/-- The readings field of the round case at a place: `√det h · h⁻¹ df = (Y·F′/s)·w`. -/
lemma field_round {F Y : ℝ → ℝ} {Fd : ℝ} {w : E3} (hw : 0 < gridRadius w)
    (hY : 0 < Y (gridRadius w)) (hF : HasDerivAt F Fd (gridRadius w)) (i : Fin 3) :
    Real.sqrt (roundRulers Y w).det *
        ∑ j, (roundRulers Y w)⁻¹ i j * pdS j (fun w => F (gridRadius w)) w =
      Y (gridRadius w) * Fd / gridRadius w * w i := by
  rw [roundRulers_det Y hw, show (1 : ℝ) / Y (gridRadius w) ^ 2 = (1 / Y (gridRadius w)) ^ 2 by ring,
    Real.sqrt_sq (by positivity), roundRulers_inv Y hw hY.ne']
  simp only [pdS_radial hw hF]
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

lemma hasDerivAt_inv_cube (m : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun y => m / y ^ 3) (-(3 * m) / r ^ 4) r := by
  have h := (hasDerivAt_const r m).div (hasDerivAt_pow 3 r) (pow_ne_zero 3 hr)
  refine h.congr_deriv ?_
  field_simp
  ring

/-- A label not in `labelsNotCovered L` is a place of `outsideContent L` (area radius above `L`;
there is no difference between inside and outside L). -/
lemma outside_of_not_covered {L : ℝ} {x : E3} (hx : x ∉ labelsNotCovered L) :
    x ∈ outsideContent L := by
  simp only [labelsNotCovered, outsideContent, Set.mem_ofPred_eq, not_le] at hx ⊢
  exact hx

/-- Every label with area radius at most `L` lies inside the open box `(−2L, 2L)³` (there is no
difference between inside and outside L). -/
lemma labelsNotCovered_in_box {L : ℝ} (hL : 0 < L) :
    ∀ x ∈ labelsNotCovered L, ∀ i, (fun _ => -(2 * L)) i < x i ∧ x i < (fun _ => 2 * L) i := by
  intro x hx i
  have hx' : gridRadius x ≤ L := hx
  have hi : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have habs : |x i| ≤ gridRadius x := Real.abs_le_sqrt hi
  have := abs_le.mp (habs.trans hx')
  constructor <;> simp <;> linarith [this.1, this.2]

/-! ## 3. The one fixed number and the variable (Document 8, 5.2 (a) and 6.2) -/

/-- Instance of `not_conserved_where_clock_ne_one` (`Proofs/General/DoesNotImply.lean`).
The one fixed number `𝓜` laid in the law of every observer on a platform outside the content of
one round still body (the reading "die eine Konstante α" of Schwarzschild's (14), his object (2),
IMPORT, comparison side), with the clock rate of the case, is not conserved on the places outside
the content (`conservedOn_fixed_iff`: conserved exactly where the clock rate is 1).
Hypotheses discharged: `∃ p ∈ D, f p ≠ 1`, at the place on the first axis at area radius `2R`,
where `√(1 − L/(2R)) < 1` (calculus: `L > 0`). For `R < L` the set also holds labels with
`1 − L/s ≤ 0`, at which Lean's square root gives 0, no clock rate of the case; the statement holds
there too, and it is read as the case for `L ≤ R` (as `round_variable_conserved` asks), where the
place used has `0 < f < 1` (there is no difference between inside and outside L). The setting `S` (with `𝓜 > 0`): DEFINITION. -/
theorem round_fixed_number_not_conserved (S : Setting) {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    ¬ ConservedOn S (stillClock (roundClock L)) (fun _ => S.M)
        (Set.univ ×ˢ outsideContent R) := by
  have hax : gridRadius ![2 * R, 0, 0] = 2 * R := by
    unfold gridRadius
    simp [Fin.sum_univ_three]
    rw [Real.sqrt_sq (by linarith)]
  apply not_conserved_where_clock_ne_one
  refine ⟨((0 : ℝ), ![2 * R, 0, 0]), ?_, ?_⟩
  · refine Set.mem_prod.mpr ⟨Set.mem_univ _, ?_⟩
    show R < gridRadius ![2 * R, 0, 0]
    rw [hax]
    linarith
  · show roundClock L ![2 * R, 0, 0] ≠ 1
    unfold roundClock
    rw [hax]
    have h1 : 1 - L / (2 * R) < 1 := by
      have : 0 < L / (2 * R) := div_pos hL (by linarith)
      linarith
    intro heq
    have h2 : Real.sqrt (1 - L / (2 * R)) < 1 := by
      rcases le_or_gt (1 - L / (2 * R)) 0 with hneg | hpos
      · rw [Real.sqrt_eq_zero'.mpr hneg]; norm_num
      · exact (Real.sqrt_lt' one_pos).mpr (by simpa using h1)
    linarith

/-- Instance of `conservedOn_iff_law_holds_amountRead` (`Proofs/ConservationGeneral.lean`).
With the clock rate of the case outside the content (with `α = L` and `R = s`, the clock rate of
Schwarzschild's (14) read with its own clock: IMPORT, comparison side, for that reading only), every
observer on a platform outside the content holding `𝓜/f` (`amountRead`, A3.3: DEFINITION) is
conservation there. Hypothesis discharged: `f p ≠ 0` on the places outside the content (calculus:
`L ≤ R < s`, so `1 − L/s > 0`; `L ≤ R` is the case's: his (14) read in our variables gives a
positive clock rate only at area radius above `L`, and there is no difference between inside and
outside L). It holds for every clock rate with `f ≠ 0`; it does not itself state
that the observers of his solution hold `𝓜/f`: that they do, through the totals over every box
around the whole source, is `schwarzschild_exterior_amount_over_clock` below. -/
theorem round_variable_conserved (S : Setting) {L R : ℝ} (hL : 0 < L) (hLR : L ≤ R) :
    ConservedOn S (stillClock (roundClock L)) (amountRead S (stillClock (roundClock L)))
        (Set.univ ×ˢ outsideContent R) := by
  have hf : ∀ p ∈ (Set.univ ×ˢ outsideContent R), stillClock (roundClock L) p ≠ 0 := by
    intro p hp
    have hx : R < gridRadius p.2 := (Set.mem_prod.mp hp).2
    have hpos : 0 < gridRadius p.2 := by linarith
    show Real.sqrt (1 - L / gridRadius p.2) ≠ 0
    have hlt : L / gridRadius p.2 < 1 := by rw [div_lt_one hpos]; linarith
    have : 0 < 1 - L / gridRadius p.2 := by linarith
    exact (Real.sqrt_pos.mpr this).ne'
  exact (conservedOn_iff_law_holds_amountRead S _ _ _ hf).mpr (fun _ _ => rfl)

/-- Instance of `not_conserved_where_clock_ne_one` (`Proofs/General/DoesNotImply.lean`).
Direction 2: with his one fixed number `𝓜` in every observer's law (his object (2), put into our
derivation: the hypothesis under test), our derivation gives, with the bridge's rulers, the clock
rate `1 − L/(2s)` outside the content (SCHWARZSCHILD_COMPARED 6.2, reading (A)); on the places
outside the content the amount in every observer's law, `𝓜`, is not conserved. The clock rate
`1 − L/(2s)` is the case's datum here (`fixedClock`): the step that gives it (his number in the law
of the observers on each sphere, `g·s² = G𝓜`, with the clock step and the bridge's rulers `Y = f`)
is SCHWARZSCHILD_COMPARED 6.2's, not a statement of this file; the statement holds for every clock
rate that is not 1 at one place outside the content. The same law with every rulers, against his
time–time equation for empty space: `round_fixed_number_not_empty`
(`Proofs/Instances/FieldEquationsCompared.lean`, with `m = L/2`).
Hypothesis discharged: `∃ p ∈ D, f p ≠ 1`, at the place at area radius `2R`, where
`1 − L/(4R) ≠ 1` (arithmetic: `L > 0`). -/
theorem direction2_fixed_number_not_conserved (S : Setting) {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    ¬ ConservedOn S (stillClock (fixedClock L)) (fun _ => S.M)
        (Set.univ ×ˢ outsideContent R) := by
  have hax : gridRadius ![2 * R, 0, 0] = 2 * R := by
    unfold gridRadius
    simp [Fin.sum_univ_three]
    rw [Real.sqrt_sq (by linarith)]
  apply not_conserved_where_clock_ne_one
  refine ⟨((0 : ℝ), ![2 * R, 0, 0]), ?_, ?_⟩
  · refine Set.mem_prod.mpr ⟨Set.mem_univ _, ?_⟩
    show R < gridRadius ![2 * R, 0, 0]
    rw [hax]
    linarith
  · show fixedClock L ![2 * R, 0, 0] ≠ 1
    unfold fixedClock
    rw [hax]
    have : 0 < L / (2 * (2 * R)) := div_pos hL (by linarith)
    intro heq
    linarith

/-- Instance of `not_conserved_where_clock_ne_one` (`Proofs/General/DoesNotImply.lean`).
The form at every place of `round_fixed_number_not_conserved`: with the one fixed number `𝓜` in the
law of every observer on a platform and the clock rate of the case, the amount is not conserved on
any set of moments and places that holds one place outside the content, at whatever area radius
(with `R = 0`, every place with `s > 0`: at no finite area radius is it conserved). It is the
pointwise form of SCHWARZSCHILD_COMPARED 5.2 (a), "the amount is not conserved on the places outside
the content"; the words "at no finite area radius" are its 6.2's, said there of Direction 2's
clock rates (`direction2_fixed_number_not_conserved_at_every_place`).
Hypothesis discharged: `∃ p ∈ D, f p ≠ 1`, at that place, where `√(1 − L/s) < 1` (calculus: `L > 0`,
`s > R ≥ 0`). For `R < L` the place may have `1 − L/s ≤ 0`, at which Lean's square root gives 0, no
clock rate of the case; the statement holds there too, and at every place with `s > L`, where the
case's clock rate is defined, `0 < f < 1` (there is no difference between inside and outside L). The
setting `S` (with `𝓜 > 0`): DEFINITION. -/
theorem round_fixed_number_not_conserved_at_every_place (S : Setting) {L R : ℝ} (hL : 0 < L)
    (hR : 0 ≤ R) (D : Set (ℝ × E3)) (hD : ∃ p ∈ D, p.2 ∈ outsideContent R) :
    ¬ ConservedOn S (stillClock (roundClock L)) (fun _ => S.M) D := by
  obtain ⟨p, hp, hpo⟩ := hD
  apply not_conserved_where_clock_ne_one
  refine ⟨p, hp, ?_⟩
  show roundClock L p.2 ≠ 1
  have hs : 0 < gridRadius p.2 := lt_of_le_of_lt hR hpo
  unfold roundClock
  have h1 : 1 - L / gridRadius p.2 < 1 := by
    have : 0 < L / gridRadius p.2 := div_pos hL hs
    linarith
  intro heq
  have h2 : Real.sqrt (1 - L / gridRadius p.2) < 1 := by
    rcases le_or_gt (1 - L / gridRadius p.2) 0 with hneg | hpos
    · rw [Real.sqrt_eq_zero'.mpr hneg]; norm_num
    · exact (Real.sqrt_lt' one_pos).mpr (by simpa using h1)
  linarith

/-- Instance of `not_conserved_where_clock_ne_one` (`Proofs/General/DoesNotImply.lean`).
The form at every place of `direction2_fixed_number_not_conserved`: with his one fixed number `𝓜` in
every observer's law and the clock rate `1 − L/(2s)` (SCHWARZSCHILD_COMPARED 6.2, reading (A)), the
amount is not conserved on any set of moments and places that holds one place outside the content,
at whatever area radius ("at no finite area radius").
Hypothesis discharged: `∃ p ∈ D, f p ≠ 1`, at that place, where `1 − L/(2s) ≠ 1` (arithmetic: `L > 0`,
`s > R ≥ 0`). For `R < L/2` the place may have `1 − L/(2s) ≤ 0`, which is not a clock rate (not
positive); the statement holds there too, and at every place with `s > L/2`, `0 < f < 1`
(there is no difference between inside and outside L). -/
theorem direction2_fixed_number_not_conserved_at_every_place (S : Setting) {L R : ℝ} (hL : 0 < L)
    (hR : 0 ≤ R) (D : Set (ℝ × E3)) (hD : ∃ p ∈ D, p.2 ∈ outsideContent R) :
    ¬ ConservedOn S (stillClock (fixedClock L)) (fun _ => S.M) D := by
  obtain ⟨p, hp, hpo⟩ := hD
  apply not_conserved_where_clock_ne_one
  refine ⟨p, hp, ?_⟩
  show fixedClock L p.2 ≠ 1
  have hs : 0 < gridRadius p.2 := lt_of_le_of_lt hR hpo
  unfold fixedClock
  have : 0 < L / (2 * gridRadius p.2) := div_pos hL (by linarith)
  intro heq
  linarith

/-! ## 4. His finished solution read with its own clock (I-1; Document 3, 3.5 (iv)) -/

/-- Instance of `ricci_00` (`Proofs/General/Curvature.lean`). With `laplacian_divergence_form`
(`Proofs/General/FieldEquations.lean`): for every `C ≠ 0` and `L > 0`, the case's clock rate
`√(1 − L/s)` and rulers `schwRulers L` (Schwarzschild's (14) in our variables, IMPORT, comparison
side) are of the class `StillArrangement` on the places with area radius above `L`, and the
time–time Ricci component of `−C²f²dT² + h` is zero at every moment and every such place: his
equation for empty space holds there in its time–time component, with his time–time component read
as `−C²f²` (IMPORT, comparison side). There is no difference between inside and outside L: the
places with area radius at most `L` are named only as the labels at which this clock rate is not
positive.

Hypotheses discharged: the class (calculus: `√(1 − L/s)` and the rulers have three continuous
derivatives where `s > L`; the rulers are symmetric positive definite there); `Δ_h f = 0` there
(calculus: `√det h·h⁻¹df = (Y f′/s)·w = (L/2)·w/s³` with `Y = f` and `f f′ = L/(2s²)`, a field of
divergence zero), so `R₀₀ = C²f·Δ_h f = 0` (`ricci_00`). -/
theorem schwarzschild_exterior_empty {C L : ℝ} (hC : C ≠ 0) (hL : 0 < L) :
    StillArrangement C (roundClock L) (schwRulers L) (outsideContent L) ∧
    ∀ (t₀ : ℝ) (x : E3), x ∉ labelsNotCovered L →
      ricci (arrangementMetric C (roundClock L) (schwRulers L)) (Matrix.vecCons t₀ x) 0 0 = 0 := by
  have hL0 : (0 : ℝ) ≤ L := hL.le
  have hpos : ∀ r, L < r → 0 < schwClockR L r := fun r hr => schwClockR_pos hL hr
  have hC3 := schwClockR_contDiffOn hL
  -- the class
  have D : StillArrangement C (roundClock L) (schwRulers L) (outsideContent L) :=
    { hC := hC
      isOpen := isOpen_outsideContent L
      f_C3 := fun w hw => by
        have h1 : ContDiffAt ℝ 3 (fun y => schwClockR L (gridRadius y)) w :=
          ContDiffAt.comp (g := schwClockR L) (f := gridRadius) w
            (hC3.contDiffAt (Ioi_mem_nhds hw))
            ((contDiffAt_gridRadius (pos_of_outside hL0 hw)).of_le le_top)
        rw [roundClock_eq]
        exact h1.contDiffWithinAt
      f_pos := fun w hw => hpos _ hw
      h_C3 := fun i j w hw => by
        have hw0 := pos_of_outside hL0 hw
        have hR : ContDiffAt ℝ 3 gridRadius w := (contDiffAt_gridRadius hw0).of_le le_top
        have hYR : ContDiffAt ℝ 3 (fun y => schwClockR L (gridRadius y)) w :=
          ContDiffAt.comp (g := schwClockR L) (f := gridRadius) w
            (hC3.contDiffAt (Ioi_mem_nhds hw)) hR
        have hYne : schwClockR L (gridRadius w) ≠ 0 := (hpos _ hw).ne'
        have e : (fun y => schwRulers L y i j) = fun y => (if i = j then (1 : ℝ) else 0) +
            (1 / schwClockR L (gridRadius y) ^ 2 - 1) / gridRadius y ^ 2 * (y i * y j) := by
          funext y; exact roundRulers_apply _ y i j
        rw [e]
        refine ContDiffAt.contDiffWithinAt ?_
        refine contDiffAt_const.add
          (ContDiffAt.mul (ContDiffAt.div ?_ (hR.pow 2) (by positivity)) ?_)
        · exact (contDiffAt_const.div (hYR.pow 2) (pow_ne_zero 2 hYne)).sub contDiffAt_const
        · fun_prop
      h_pos := fun w hw => roundRulers_posDef _ (pos_of_outside hL0 hw) (hpos _ hw).ne' }
  -- `Δ_h f = 0` at every place outside
  have hlap : ∀ z ∈ outsideContent L, lapRulers (schwRulers L) (roundClock L) z = 0 := by
    intro z hz
    have hz0 := pos_of_outside hL0 hz
    have hdiv := (laplacian_divergence_form D hz 0).1
    rw [← hdiv]
    have hsum : ∀ i, pdS i (fun w => Real.sqrt (schwRulers L w).det *
        ∑ j, (schwRulers L w)⁻¹ i j * pdS j (roundClock L) w) z =
        pdS i (fun w => (L / 2) / gridRadius w ^ 3 * w i) z := by
      intro i
      apply pdS_congr
      filter_upwards [(isOpen_outsideContent L).mem_nhds hz] with w hw
      have hw0 := pos_of_outside hL0 hw
      have hwL : L < gridRadius w := hw
      have hd := schwClockR_hasDerivAt hL hwL
      rw [roundClock_eq, schwRulers, field_round hw0 (hpos _ hwL) hd i]
      have hF := (hpos _ hwL).ne'
      have hr := hw0.ne'
      field_simp
    simp only [hsum]
    rw [div_radial hz0 (hasDerivAt_inv_cube (L / 2) hz0.ne')]
    have := hz0.ne'
    field_simp
    ring
  refine ⟨D, fun t₀ x hx => ?_⟩
  have hxU : x ∈ outsideContent L := outside_of_not_covered hx
  have hpl : placeOf (Matrix.vecCons t₀ x) ∈ outsideContent L := by rwa [placeOf_vecCons]
  rw [D.ricci_00 hpl, placeOf_vecCons]
  have := hlap x hxU
  unfold lapRulers at this
  rw [this, mul_zero]

/-- Instance of `readings_same_around_source` (`Proofs/General/StillSolutions.lean`). For every
`C ≠ 0`, `L > 0`, every `G` and every sequence of boxes that holds every label from some step on,
the totals of the converted readings over the faces, divided by `4πG`, converge, to the total over
the box `[−2L, 2L]³` divided by `4πG`: hypothesis (N) of `still_solution_amount_over_clock` is met by
this case with that number as `𝓜` (so (N) is not empty here). Hypotheses discharged: the class and
(E), by `schwarzschild_exterior_empty`; the box `[−2L, 2L]³` holds every label with area radius at
most `L` inside its interior (calculus; there is no difference between inside and outside L: the
box is any box around the labels the statement need not cover). The value of that total, `2πLC²`,
is not computed in this file (the face integrals of the field `(L/2)·w/s³`). -/
theorem schwarzschild_exterior_totals_converge {C L : ℝ} (hC : C ≠ 0) (hL : 0 < L) (G : ℝ)
    (A B : ℕ → E3) (hexh : ∀ x : E3, ∀ᶠ n in atTop, x ∈ Set.Icc (A n) (B n)) :
    Tendsto (fun n => boxReadings C (roundClock L) (schwRulers L) (A n) (B n) / (4 * π * G)) atTop
      (𝓝 (boxReadings C (roundClock L) (schwRulers L) (fun _ => -(2 * L)) (fun _ => 2 * L) /
        (4 * π * G))) := by
  obtain ⟨D, hE⟩ := schwarzschild_exterior_empty hC hL
  have hKU : ∀ x, x ∉ labelsNotCovered L → x ∈ outsideContent L :=
    fun x hx => outside_of_not_covered hx
  have hab : (fun _ : Fin 3 => -(2 * L)) ≤ fun _ => 2 * L := fun i => by simp; linarith
  have hev : ∀ᶠ n in atTop, boxReadings C (roundClock L) (schwRulers L) (A n) (B n) / (4 * π * G) =
      boxReadings C (roundClock L) (schwRulers L) (fun _ => -(2 * L)) (fun _ => 2 * L) /
        (4 * π * G) := by
    filter_upwards [hexh (fun _ => -(2 * L)), hexh (fun _ => 2 * L)] with n hna hnb
    rw [readings_same_around_source D hKU (hE 0) hab (labelsNotCovered_in_box hL) hna.1 hnb.2]
  exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)

/-- Instance of `still_solution_amount_over_clock` (`Proofs/General/StillSolutions.lean`). I-1 of
`reviews\LEAN-OPEN.md`: Schwarzschild's finished solution, read with its own clock, gives every
observer on a platform the amount `𝓜/f_p` around the whole source. For every `C ≠ 0`, `L > 0`,
every moment `t₀`, every `G` and `𝓜`, and every sequence of boxes that holds every label from some
step on, with the case's clock rate `√(1 − L/s)` and rulers `schwRulers L` (his (14) in our
variables, IMPORT, comparison side) and the set `K` of labels with area radius at most `L`: if (N)
the totals over the boxes, divided by `4πG`, tend to `𝓜` (the law of gravity at infinite distance in
the form of totals over boxes: OBSERVED; it is met, with the number of
`schwarzschild_exterior_totals_converge`), then (i) every two boxes whose interiors hold `K` have
the same total, and (ii) for every such box and every observer on a platform with clock rate
`f_p > 0`, `f_p·m_V(p) = 𝓜` and `m_V(p) = 𝓜/f_p`. There is no difference between inside and outside
L: `K` is named only as the labels at which this clock rate is not positive.

Hypotheses discharged: the class and `hKU` (the places outside `K` are the places with area radius
above `L`); (E), the time–time Ricci component zero outside `K` at `t₀`, by
`schwarzschild_exterior_empty` (calculus, `ricci_00`). Kept as a hypothesis: (N), OBSERVED. Which of
Einstein's objects it tests: object (3), his finished solution, and only its totals; it is not a
result for or against his equations. The premise of general relativity it bears on: one fixed
number `𝓜` for every observer; the totals of his own solution give each observer `𝓜/f_p`. What it
does not carry: the value of the total over a box, `2πLC²` (so `𝓜 = LC²/(2G)`, his `α = 2G𝓜/C²`
read through the law at infinite distance): the face integrals of the field `(L/2)·w/s³` are not
computed in this file. -/
theorem schwarzschild_exterior_amount_over_clock {C L : ℝ} (hC : C ≠ 0) (hL : 0 < L) (t₀ G M : ℝ)
    (A B : ℕ → E3) (hexh : ∀ x : E3, ∀ᶠ n in atTop, x ∈ Set.Icc (A n) (B n))
    (hN : Tendsto (fun n => boxReadings C (roundClock L) (schwRulers L) (A n) (B n) / (4 * π * G))
      atTop (𝓝 M)) :
    (∀ a b a' b' : E3, a ≤ b → (∀ x ∈ labelsNotCovered L, ∀ i, a i < x i ∧ x i < b i) →
      a' ≤ b' → (∀ x ∈ labelsNotCovered L, ∀ i, a' i < x i ∧ x i < b' i) →
        boxReadings C (roundClock L) (schwRulers L) a b =
          boxReadings C (roundClock L) (schwRulers L) a' b') ∧
    ∀ a b : E3, a ≤ b → (∀ x ∈ labelsNotCovered L, ∀ i, a i < x i ∧ x i < b i) →
      ∀ fp : ℝ, 0 < fp →
        fp * amountReadBox C (roundClock L) (schwRulers L) G a b fp = M ∧
          amountReadBox C (roundClock L) (schwRulers L) G a b fp = M / fp := by
  obtain ⟨D, hE⟩ := schwarzschild_exterior_empty hC hL
  exact still_solution_amount_over_clock D (fun x hx => outside_of_not_covered hx) t₀ (hE t₀) G M
    A B hexh hN

end Proofs.Instances.Schwarzschild

/-! ## The axioms of every theorem -/

#print axioms Proofs.Instances.Schwarzschild.round_fixed_number_not_conserved
#print axioms Proofs.Instances.Schwarzschild.round_variable_conserved
#print axioms Proofs.Instances.Schwarzschild.direction2_fixed_number_not_conserved
#print axioms Proofs.Instances.Schwarzschild.round_fixed_number_not_conserved_at_every_place
#print axioms Proofs.Instances.Schwarzschild.direction2_fixed_number_not_conserved_at_every_place
#print axioms Proofs.Instances.Schwarzschild.schwarzschild_exterior_empty
#print axioms Proofs.Instances.Schwarzschild.schwarzschild_exterior_totals_converge
#print axioms Proofs.Instances.Schwarzschild.schwarzschild_exterior_amount_over_clock
