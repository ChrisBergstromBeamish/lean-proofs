import Mathlib
import Proofs.General.Curvature
import Proofs.General.CurvatureAlongPaths

/-!
# 6.5 · General/FieldEquations: conservation as a condition on the curvature; the free paths

Module `Proofs.General.FieldEquations` (LEAN-6D, Document 6, result 6.5; stubs.json
"field-equations": "The field equations from the conservation laws: which statement about the
curvature is equivalent to conservation; the free motion of a body at every place"; 3 December
2026). Imports Mathlib, `Proofs.General.Curvature` (B1: the class `StillArrangement`,
`christoffel_blocks`, `ricci_00`, `pdS_hinv`, `rulerChr`, `pdS`) and
`Proofs.General.CurvatureAlongPaths` (`fderiv_eq_sum_pdS`). No existing file is changed.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The author (3 December 2026): "Every lean proof must prove that it is general."

The author (3 December 2026, msg_1190): "Make sure we have the full field equations - everything that Einstein build."

The author (3 December 2026, msg_1223): "It's just the mathematical definition of curvature on m3,1."

## The definition of curvature

The curvature is the mathematical definition of curvature on M3,1 (mathematics, DEFINITION; the
author, msg_1223): `riemann`, with `christoffel`, `ricci` and `scalarCurv`, of the metric
`ĝ = −C²f²dT² + h` that the clock rate `f` and the rulers `h` make (`arrangementMetric`). No other
definition of curvature is used. `lapRulers h f = h^{ab}∇_a∇_b f` is the trace, on the rulers, of
the covariant second derivative of the clock rate (a derivative, not a curvature); B1 gives
`R₀₀ = C² f · h^{ab}∇_a∇_b f` and `Σₙ Cₙ = h^{ab}∇_a∇_b f / f = R₀₀/(C²f²)` (`ricci_00`,
`clock_curv_sum`).

## The claims

* **LAW-2, `conserved_iff_clock_curvature_totals`** (`GR-Dec 3\doc6\derive\LAW_DERIVATION.md`,
  sections 6 to 8). For every arrangement of the class of `still_metric_curvature`, every finite
  signed measure `𝓜` of the totals on the places, every box `B` of labels inside the class's open
  set, every moment and every observer on a platform: (i) the sum over the faces of `B` of
  `C²·√(det h)·h⁻¹df` (the holding accelerations read by the observers on the boundary, each
  converted into A's units, added over the boundary) equals `C²∫_B √(det h)·h^{ab}∇_a∇_b f d³x`;
  (ii) it equals `∫_B (R₀₀/f)·√(det h) d³x`, the time–time curvature total; (iii) Q4: the amount
  every observer reads inside `B`, converted into A's units, minus `𝓜(B)`, is that total over
  `4πG` minus `𝓜(B)`; (iv) conservation through every box in the open set holds exactly when the
  curvature totals `(C²/4πG)∫_B √(det h)·h^{ab}∇_a∇_b f d³x` equal the amount totals `𝓜(B)` on every
  box, and exactly when they are equal on every bounded Borel region whose closure lies in the open
  set. `conserved_iff_ricci_totals` (added by LEAN-6E after REV-10, R10-19) states (iv) with the
  library's `ricci` itself: `(1/4πG)∫ (R₀₀/f)·√(det h) d³x = 𝓜` on every box and on every such
  region.
* **The divergence form of the Laplacian on the rulers, `laplacian_divergence_form`** (LAW-2's new
  step): `(1/√det h)·Σᵢ ∂ᵢ(√det h · Σⱼ hⁱʲ ∂ⱼ f) = h^{ab}∇_a∇_b f`, for every rulers and every clock
  rate of the class, at every place; and so `lapBeltrami h f = h^{ab}∇_a∇_b f`. This closes the item
  that `Curvature.lean` left out (its module text, "What this module does not show", item 5: the
  identity of `h^{ab}∇_a∇_b f` with `lapBeltrami`, CurvatureForm.lean:511). Its step is Jacobi's
  formula for the derivative of the determinant (`pdS_det3`). The same identity was checked
  independently, symbolically, for every rulers (CHECK-DERIV cd1; LAW_DERIVATION law2 (b)).
* **FP-H, `free_path`, with `light_path` as its instance**
  (`GR-Dec 3\doc6\derive\PATHS_DERIVATION.md`, section 7). For every clock rate and every rulers
  of the class, every path and every carrier energy: the carrier's momentum changes as law (F)
  gives exactly when the path is a straightest path of `−C²f²dT² + h` on M3,1 (for light, a null
  one), in both directions; and on such a path the energy factor `γf` stays the same and
  `h(v, v) − C²f²` keeps its sign.

Every other theorem of the module is a step inside these (a lemma that serves a proof is a step
inside it).

## The class

B1's class `StillArrangement C f h V`: a constant `C ≠ 0`; an open set `V` of places; a clock rate
`f`, positive with three continuous derivatives on `V`; rulers `h`, symmetric and positive definite
at every place of `V`, with three continuous derivatives on `V`. Every box `Icc a b ⊆ V` of labels
(`a ≤ b`), every finite signed measure of the totals (every distribution of energy of every form,
negative totals allowed), every moment, every clock rate `f_p > 0` of an observer, every `G ≠ 0`.
No body, centre, number of bodies, chosen clock, power, symmetry of the arrangement or special place
is in a hypothesis. One time coordinate and three distance coordinates: the specific case the
author allows.

## Premises, with their labels

* `riemann`, `christoffel`, `ricci`, `arrangementMetric`, `pdS`, `pd3`, `rulerChr`,
  `lapBeltrami`, `lapRulers`, `readingField`, `boxReadings`, `amountReadBox`: mathematics,
  DEFINITION.
* The reading of `boxReadings`: the observer on a platform at each place of the boundary reads the
  holding acceleration `a`; the clock step `f·a = C²∇_h f` (DERIVED from A3.1 and A3.2,
  `clockStep_from_conservation`, `Proofs\General\Clock.lean`) converts it into A's units; the sum
  of the converted readings over the boundary, areas on the rulers of the places, is the sum over
  the faces of `C²·√(det h)·h⁻¹df` (mathematics). Nothing is said to pass through the boundary.
* `amountReadBox`: the amount the observer at `p` reads inside the box through those readings,
  `m_B(p) = K(B)/(G f_p)` with `K(B)` the sum over the faces over `4π` (LAW_DERIVATION section 6;
  DEFINITION, with A3.2 for the conversion into the observer's units).
* `ConservedThroughBox`: A3.3 for the box, `f_p·m_B(p) = 𝓜(B)` for every observer: DEFINITION
  (axiom A3, item 3, for every closed surface; LAW_DERIVATION section 7).
* The totals `𝓜`: a finite signed measure on the places: DEFINITION (A3 item 1 for a continuum;
  `complete_amount_measure`, `Proofs\General\Source.lean`).
* The class `StillArrangement`: hypotheses of mathematics on `f` and `h`.
* Mathlib (mathematics): calculus; the divergence theorem on boxes
  (`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'`); integrals of continuous
  functions on compact sets.
* Law (F) in `free_path` (one side of its equivalence, not assumed): its part even in the velocity
  DERIVED in PATHS_DERIVATION from A3.1, A3.2, A3.4 and special relativity at a place (IMPORT,
  reduced), for arrangements in which every part is still; that it has no part odd in the velocity
  rests on the premise R (in an arrangement that is the same with every velocity of its entries
  reversed, the reversal of a free path is a free path): HINT.
  The author (3 December 2026, msg_1243): "They just are. Time symmetry I suppose. My gut feeling is that our definition of conservation laws it too narrow and needs to include this case."
  The conservation laws as used do not exclude a part of the force odd in the velocity
  (CHECK-DERIV P-1).
* No HINT, no UNTRACED and no OBSERVED premise is a hypothesis of LAW-2: given the reading
  `amountReadBox`, it is an identity for every clock and every rulers, and conservation is
  equivalent to its vanishing. That reading, the amount inside read through the boundary as
  `K/(G f_p)`, is law (T) read on the boundary (LAW_DERIVATION Step 7), DERIVED by
  `law_from_point_amount` (`Proofs\General\Source.lean`) from the hint H-P (HINT) and D12
  (OBSERVED); so the hint enters through the reading, not through a hypothesis. No statement of
  general relativity is a premise, and nothing is compared with it.

## What this module does not show

* Which `f` and `h` an arrangement has: results 6.1 and 6.3. The rods of the observers on
  platforms follow from f · dr through the bridge (`bridge_between_two_places`) for every family
  of observers in free motion with the bridge's speed and a time shared with the platforms
  (`joined_rods_from_bridge`: `h = 1 + (Γ² − 1) n n` along the family's motion `n`); which family
  carries one flat grid at a place, for an arbitrary distribution, is not yet understood
  (RULERS_FROM_CYCLES section 7, item 1; CHECK-DERIV section 5). At the centre of a body:
  The author (3 December 2026, msg_1227): "You can make a note that we have a manuscript in the works to explain this. We'll release the manuscript in the next 10 days."
* Arrangements that change in time and metrics with a time–space part: outside B1's class; their
  metric is not yet derived (P-09, STUB-AT-ONCE).
* Where the rest-energy equivalent of a potential energy sits: the statement uses totals only.
-/

open Filter Topology Real

namespace Proofs.General.FieldEquations

open Proofs.KnownFalse
open Proofs.BianchiGeneral
open Proofs.General.DoesNotImply
open Proofs.FieldEquations
open Proofs.General.Curvature
open Proofs.General.CurvatureAlongPaths

/-! ## 1. Jacobi's formula for the determinant, and the root of the determinant -/

/-- A step (mathematics, Jacobi's formula for a 3 × 3 matrix): along a parameter `s`, the
derivative of `det M(s)` is `Σₐ Σ_b adj(M)_{ba} · M′_{ab}`. -/
theorem hasDerivAt_det3 {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {M' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hM : ∀ a b, HasDerivAt (fun s => M s a b) (M' a b) t) :
    HasDerivAt (fun s => (M s).det) (∑ a, ∑ b, (M t).adjugate b a * M' a b) t := by
  have e : (fun s => (M s).det) = fun s =>
      M s 0 0 * M s 1 1 * M s 2 2 - M s 0 0 * M s 1 2 * M s 2 1
      - M s 0 1 * M s 1 0 * M s 2 2 + M s 0 1 * M s 1 2 * M s 2 0
      + M s 0 2 * M s 1 0 * M s 2 1 - M s 0 2 * M s 1 1 * M s 2 0 :=
    funext fun s => Matrix.det_fin_three _
  rw [e]
  have H := (((((((hM 0 0).mul (hM 1 1)).mul (hM 2 2)).sub
    (((hM 0 0).mul (hM 1 2)).mul (hM 2 1))).sub
    (((hM 0 1).mul (hM 1 0)).mul (hM 2 2))).add (((hM 0 1).mul (hM 1 2)).mul (hM 2 0))).add
    (((hM 0 2).mul (hM 1 0)).mul (hM 2 1))).sub (((hM 0 2).mul (hM 1 1)).mul (hM 2 0))
  convert H using 1
  simp [Matrix.adjugate_fin_three, Fin.sum_univ_three]
  ring

/-- A step: the partial derivative `∂_c F` is the derivative of `F` along the coordinate line
through `z`. -/
theorem hasDerivAt_line {F : E3 → ℝ} {z : E3} (hF : DifferentiableAt ℝ F z) (c : Fin 3) :
    HasDerivAt (fun t : ℝ => F (z + t • (Pi.single c 1 : E3))) (pdS c F z) 0 := by
  have hl : HasDerivAt (fun t : ℝ => z + t • (Pi.single c 1 : E3)) (Pi.single c 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single c 1 : E3)).const_add z
  have hF' : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • (Pi.single c 1 : E3)) := by
    simpa using hF.hasFDerivAt
  exact hF'.comp_hasDerivAt (0 : ℝ) hl

/-- A step (mathematics, Jacobi's formula): `∂_c det H = Σₐ Σ_b adj(H)_{ba} ∂_c H_{ab}`. -/
theorem pdS_det3 {H : E3 → Matrix (Fin 3) (Fin 3) ℝ} {z : E3}
    (hH : ∀ a b, DifferentiableAt ℝ (fun w => H w a b) z)
    (hd : DifferentiableAt ℝ (fun w => (H w).det) z) (c : Fin 3) :
    pdS c (fun w => (H w).det) z =
      ∑ a, ∑ b, (H z).adjugate b a * pdS c (fun w => H w a b) z := by
  have h1 := hasDerivAt_line hd c
  have h2 := hasDerivAt_det3 (M := fun t => H (z + t • (Pi.single c 1 : E3))) (t := 0)
    (fun a b => hasDerivAt_line (hH a b) c)
  simp only [zero_smul, add_zero] at h2
  exact h1.unique h2

/-- A step: `∂_c √F = ∂_c F / (2√F)` where `F > 0`. -/
theorem pdS_sqrt {F : E3 → ℝ} {z : E3} (hF : DifferentiableAt ℝ F z) (hpos : 0 < F z)
    (c : Fin 3) :
    pdS c (fun w => Real.sqrt (F w)) z = (2 * Real.sqrt (F z))⁻¹ * pdS c F z := by
  have h1 := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt z hF.hasFDerivAt
  have e : (fun w => Real.sqrt (F w)) = (fun x => Real.sqrt x) ∘ F := rfl
  unfold pdS
  rw [e, h1.fderiv]
  simp

/-- **The Laplacian of the clock rate on the rulers**, `h^{ab}∇_a∇_b f`: the trace, on the rulers,
of the covariant second derivative `∇_a∇_b f = ∂_a∂_b f − Γᵐ_{ab}∂_m f` with the connection of the
rulers alone. A definition (mathematics); B1 writes `R₀₀ = C² f · h^{ab}∇_a∇_b f`. -/
noncomputable def lapRulers (h : E3 → Matrix (Fin 3) (Fin 3) ℝ) (f : E3 → ℝ) (z : E3) : ℝ :=
  ∑ a, ∑ b, (h z)⁻¹ a b * (pdS a (pdS b f) z - ∑ m, rulerChr h z m a b * pdS m f z)

/-! ## 2. The divergence form of the Laplacian on the rulers -/

section Steps

variable {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ} {V : Set E3}
variable (D : StillArrangement C f h V)
include D

/-- A step: the inverse rulers are symmetric. -/
theorem hinv_symm {z : E3} (hz : z ∈ V) (a b : Fin 3) : (h z)⁻¹ a b = (h z)⁻¹ b a := by
  simpa using ((D.h_pos z hz).isHermitian.inv).apply b a

theorem diff_det {z : E3} (hz : z ∈ V) : DifferentiableAt ℝ (fun w => (h w).det) z :=
  ((contDiffOn_det3 D.h_C3).contDiffAt (D.isOpen.mem_nhds hz)).differentiableAt (by norm_num)

theorem diff_h {z : E3} (hz : z ∈ V) (a b : Fin 3) : DifferentiableAt ℝ (fun w => h w a b) z :=
  ((D.h_C3 a b).contDiffAt (D.isOpen.mem_nhds hz)).differentiableAt (by norm_num)

/-- A step: the contracted Christoffel symbols of the rulers,
`Σₘ Γᵐ_{mi} = ½ Σₐ Σ_b h^{ba} ∂ᵢ h_{ab}`. -/
theorem rulerChr_contracted {z : E3} (hz : z ∈ V) (i : Fin 3) :
    ∑ m, rulerChr h z m m i =
      (1 / 2) * ∑ a, ∑ b, (h z)⁻¹ b a * pdS i (fun w => h w a b) z := by
  have s01 := hinv_symm D hz 1 0
  have s02 := hinv_symm D hz 2 0
  have s12 := hinv_symm D hz 2 1
  simp only [rulerChr, Fin.sum_univ_three]
  rw [s01, s02, s12]
  ring

/-- A step (with Jacobi's formula): `∂ᵢ √(det h) = √(det h) · Σₘ Γᵐ_{mi}`. -/
theorem pdS_sqrt_det {z : E3} (hz : z ∈ V) (i : Fin 3) :
    pdS i (fun w => Real.sqrt (h w).det) z = Real.sqrt (h z).det * ∑ m, rulerChr h z m m i := by
  have hdpos : 0 < (h z).det := (D.h_pos z hz).det_pos
  have hss : Real.sqrt (h z).det * Real.sqrt (h z).det = (h z).det :=
    Real.mul_self_sqrt hdpos.le
  rw [pdS_sqrt (diff_det D hz) hdpos, pdS_det3 (diff_h D hz) (diff_det D hz),
    rulerChr_contracted D hz]
  have hadj : ∀ a b, (h z).adjugate b a = (h z).det * (h z)⁻¹ b a := by
    intro a b
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hdpos.ne', one_mul]
  simp only [hadj, mul_assoc, ← Finset.mul_sum]
  set sd := Real.sqrt (h z).det
  rw [← hss]
  field_simp

/-- A step: `(1/√det h)·Σᵢ ∂ᵢ(√det h · Σⱼ hⁱʲ ∂ⱼ f) = h^{ab}∇_a∇_b f` at every place of the class.
-/
theorem div_form_eq_lapRulers {z : E3} (hz : z ∈ V) :
    (Real.sqrt (h z).det)⁻¹ * ∑ i, pdS i
      (fun w => Real.sqrt (h w).det * ∑ j, (h w)⁻¹ i j * pdS j f w) z = lapRulers h f z := by
  have hdpos : 0 < (h z).det := (D.h_pos z hz).det_pos
  have hs : Real.sqrt (h z).det ≠ 0 := (Real.sqrt_pos.mpr hdpos).ne'
  have hsd : DifferentiableAt ℝ (fun w => Real.sqrt (h w).det) z :=
    (diff_det D hz).sqrt hdpos.ne'
  have hterm : ∀ i j, DifferentiableAt ℝ (fun w => (h w)⁻¹ i j * pdS j f w) z :=
    fun i j => (D.diff_hinv hz i j).mul (D.diff_pdS_f hz j)
  have hsum : ∀ i, DifferentiableAt ℝ (fun w => ∑ j, (h w)⁻¹ i j * pdS j f w) z :=
    fun i => DifferentiableAt.fun_sum fun j _ => hterm i j
  have step : ∀ i, pdS i (fun w => Real.sqrt (h w).det * ∑ j, (h w)⁻¹ i j * pdS j f w) z =
      Real.sqrt (h z).det * (∑ j, ((h z)⁻¹ i j * pdS i (pdS j f) z +
        pdS j f z * -(∑ a, rulerChr h z i i a * (h z)⁻¹ a j +
          ∑ a, (h z)⁻¹ i a * rulerChr h z j i a)) +
        (∑ j, (h z)⁻¹ i j * pdS j f z) * ∑ m, rulerChr h z m m i) := by
    intro i
    rw [pdS_mul hsd (hsum i), pdS_sum _ (fun j _ => hterm i j), pdS_sqrt_det D hz]
    rw [Finset.sum_congr rfl fun j _ =>
      pdS_mul (F := fun w => (h w)⁻¹ i j) (G := pdS j f) (D.diff_hinv hz i j)
        (D.diff_pdS_f hz j) i]
    simp only [D.pdS_hinv hz]
    ring
  simp only [step]
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  unfold lapRulers
  simp only [Fin.sum_univ_three]
  ring

end Steps

/-- A step: where `F` has a derivative, the derivative along a coordinate line (`pd3`) is the
partial derivative `pdS`. -/
theorem pd3_eq_pdS {F : E3 → ℝ} {y : E3} (hF : DifferentiableAt ℝ F y) (i : Fin 3) :
    pd3 F y i = pdS i F y := by
  have hu := hasDerivAt_update y i (y i)
  have hF' : HasFDerivAt F (fderiv ℝ F y) (Function.update y i (y i)) := by
    simpa using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (y i) hu).deriv

/-- A step: `pd3` sees only a neighbourhood of the place. -/
theorem pd3_congr {F G : E3 → ℝ} {y : E3} (hFG : F =ᶠ[𝓝 y] G) (i : Fin 3) :
    pd3 F y i = pd3 G y i := by
  unfold pd3
  have hc : Continuous fun s : ℝ => Function.update y i s :=
    continuous_const.update i continuous_id
  have h1 : (fun s => F (Function.update y i s)) =ᶠ[𝓝 (y i)]
      fun s => G (Function.update y i s) := by
    have := hc.continuousAt (x := y i)
    rw [ContinuousAt, Function.update_eq_self] at this
    exact this.eventually hFG
  exact h1.deriv_eq

/-- **The divergence form of the Laplacian on the rulers, for every rulers and every clock rate of
the class (LAW-2's new step).** For every arrangement of the class `StillArrangement C f h V`, every
place `z` of `V` and every moment `t`:

* `(1/√det h)·Σᵢ ∂ᵢ(√det h · Σⱼ hⁱʲ ∂ⱼ f) = h^{ab}∇_a∇_b f` (`lapRulers`);
* `lapBeltrami h f z = h^{ab}∇_a∇_b f`: the divergence form `lapBeltrami` (CurvatureForm.lean:511)
  is the trace of the covariant second derivative. This closes the item that `Curvature.lean` left
  out (its module text, "What this module does not show", item 5);
* `Σₐ Σ_b ĝ^{ab}·∇_a∇_b F = h^{ab}∇_a∇_b f` with `ĝ = arrangementMetric C f h`, `F = f ∘ placeOf`
  and `covHess` of `ĝ`: the form in which `still_metric_curvature` writes `R₀₀`;
* `R₀₀ = C² f · h^{ab}∇_a∇_b f` (`ricci_00`, read with `lapRulers`).

Its step is Jacobi's formula for the derivative of the determinant (`pdS_det3`), with the
contracted Christoffel symbols `Σₘ Γᵐ_{mi} = ∂ᵢ ln √det h` (`pdS_sqrt_det`) and the derivative of
the inverse rulers (`pdS_hinv`).

Class: every clock rate and every rulers of B1's class, every place of the open set, every moment.
Labels: mathematics, DEFINITION (the curvature: the author, 3 December 2026); the class: hypotheses of mathematics on
`f` and `h`. -/
theorem laplacian_divergence_form {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V) {z : E3} (hz : z ∈ V) (t : ℝ) :
    (Real.sqrt (h z).det)⁻¹ * ∑ i, pdS i
      (fun w => Real.sqrt (h w).det * ∑ j, (h w)⁻¹ i j * pdS j f w) z = lapRulers h f z ∧
    lapBeltrami h f z = lapRulers h f z ∧
    ∑ a : Fin 3, ∑ b : Fin 3,
        metricInv (arrangementMetric C f h) (Matrix.vecCons t z) a.succ b.succ *
          covHess (arrangementMetric C f h) (fun y => f (placeOf y)) (Matrix.vecCons t z)
            a.succ b.succ = lapRulers h f z ∧
    ricci (arrangementMetric C f h) (Matrix.vecCons t z) 0 0 = C ^ 2 * f z * lapRulers h f z := by
  have hx : placeOf (Matrix.vecCons t z) ∈ V := by rwa [placeOf_vecCons]
  have hdiv := div_form_eq_lapRulers D hz
  refine ⟨hdiv, ?_, ?_, ?_⟩
  · rw [← hdiv]
    unfold lapBeltrami
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdpos : 0 < (h z).det := (D.h_pos z hz).det_pos
    have hsd : DifferentiableAt ℝ (fun w => Real.sqrt (h w).det) z :=
      (diff_det D hz).sqrt hdpos.ne'
    have hX : DifferentiableAt ℝ
        (fun w => Real.sqrt (h w).det * ∑ j, (h w)⁻¹ i j * pdS j f w) z :=
      hsd.mul (DifferentiableAt.fun_sum fun j _ => (D.diff_hinv hz i j).mul (D.diff_pdS_f hz j))
    rw [← pd3_eq_pdS hX i]
    apply pd3_congr
    filter_upwards [D.isOpen.mem_nhds hz] with w hw
    simp only [Matrix.mulVec, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pd3_eq_pdS (D.diff_f hw) j]
  · unfold lapRulers
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [(still_metric_curvature D hx a b a a).2.2.2.2.2.2.2.1, D.covHess_spatial hx,
      placeOf_vecCons]
  · rw [D.ricci_00 hx, placeOf_vecCons]
    rfl

/-! ## 3. The readings on the faces of a box, and the divergence theorem -/

/-- **The readings on the boundary, in labels.** The vector `C²·√(det h)·h⁻¹df` at the place `w`,
component `i`: on the face of a box across the label `i`, it is the holding acceleration read by the
observer on a platform there, converted into A's units by the clock step (`f·a = C²∇_h f`,
`clockStep_from_conservation`), times the area on the rulers per unit of label area. A definition
(mathematics). -/
noncomputable def readingField (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (i : Fin 3) (w : E3) : ℝ :=
  C ^ 2 * (Real.sqrt (h w).det * ∑ j, (h w)⁻¹ i j * pdS j f w)

/-- **The sum of the readings over the faces of the box `Icc a b`** (outward on each face): the
holding accelerations read by the observers on platforms on the boundary, each converted into A's
units, added over the boundary with the areas on the rulers. It is `4π K(B)`, with `K(B)` the
curvature total of LAW_DERIVATION Step 1. A definition (mathematics); the faces are written as
Mathlib's divergence theorem writes them. -/
noncomputable def boxReadings (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (a b : E3) : ℝ :=
  ∑ i : Fin 3, ((∫ y in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
      readingField C f h i (Fin.insertNth i (b i) y)) -
    ∫ y in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
      readingField C f h i (Fin.insertNth i (a i) y))

/-- **The amount the observer on a platform at `p` reads inside the box**, in its own units, through
the readings on the boundary: `m_B(p) = K(B)/(G f_p) = boxReadings/(4π G f_p)` (LAW_DERIVATION
section 6). A definition. Its reading as the amount inside is law (T) on the boundary
(`law_from_point_amount`; H-P, HINT). -/
noncomputable def amountReadBox (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (G : ℝ) (a b : E3) (fp : ℝ) : ℝ :=
  boxReadings C f h a b / (4 * π * G * fp)

/-- **Conservation through the box `Icc a b`** (A3.3 for this closed surface; LAW_DERIVATION section
7): for every observer on a platform, with clock rate `f_p > 0`, the amount it reads inside,
converted into A's units, is the complete amount inside, `f_p·m_B(p) = 𝓜(B)`. A definition.
`f_p` cancels in `f_p·m_B(p)`, so the condition is the same for every observer by construction. -/
def ConservedThroughBox (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ) (G : ℝ)
    (M : MeasureTheory.SignedMeasure E3) (a b : E3) : Prop :=
  ∀ fp : ℝ, 0 < fp → fp * amountReadBox C f h G a b fp = M (Set.Icc a b)

section Box

variable {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ} {V : Set E3}
variable (D : StillArrangement C f h V)
include D

/-- A step: the readings vector has two continuous derivatives on the open set. -/
theorem readingField_contDiffOn (i : Fin 3) : ContDiffOn ℝ 2 (readingField C f h i) V := by
  have hdet : ContDiffOn ℝ 3 (fun w => (h w).det) V := contDiffOn_det3 D.h_C3
  have hs : ContDiffOn ℝ 3 (fun w => Real.sqrt (h w).det) V :=
    hdet.sqrt fun w hw => (D.h_pos w hw).det_pos.ne'
  have hinv : ∀ j, ContDiffOn ℝ 3 (fun w => (h w)⁻¹ i j) V := fun j =>
    contDiffOn_inv3 D.h_C3 (fun _ hw => D.det_ne hw) i j
  have hsum : ContDiffOn ℝ 2 (fun w => ∑ j, (h w)⁻¹ i j * pdS j f w) V :=
    ContDiffOn.sum fun j _ => ((hinv j).of_le (by norm_num)).mul (D.pdS_f_C2 j)
  exact contDiffOn_const.mul ((hs.of_le (by norm_num)).mul hsum)

/-- A step: the divergence of the readings vector is `C²·√(det h)·h^{ab}∇_a∇_b f`. -/
theorem divergence_readingField {z : E3} (hz : z ∈ V) :
    ∑ i, pdS i (readingField C f h i) z = C ^ 2 * (Real.sqrt (h z).det * lapRulers h f z) := by
  have hdpos : 0 < (h z).det := (D.h_pos z hz).det_pos
  have hs : Real.sqrt (h z).det ≠ 0 := (Real.sqrt_pos.mpr hdpos).ne'
  have hsd : DifferentiableAt ℝ (fun w => Real.sqrt (h w).det) z :=
    (diff_det D hz).sqrt hdpos.ne'
  have hX : ∀ i, DifferentiableAt ℝ
      (fun w => Real.sqrt (h w).det * ∑ j, (h w)⁻¹ i j * pdS j f w) z := fun i =>
    hsd.mul (DifferentiableAt.fun_sum fun j _ => (D.diff_hinv hz i j).mul (D.diff_pdS_f hz j))
  have e : ∀ i, pdS i (readingField C f h i) z =
      C ^ 2 * pdS i (fun w => Real.sqrt (h w).det * ∑ j, (h w)⁻¹ i j * pdS j f w) z :=
    fun i => pdS_const_mul (hX i) (C ^ 2) i
  simp only [e, ← Finset.mul_sum]
  rw [← div_form_eq_lapRulers D hz]
  field_simp

/-- A step (the divergence theorem on a box, Mathlib): for every box `Icc a b ⊆ V`, the sum of the
readings over its faces is `C²∫_B √(det h)·h^{ab}∇_a∇_b f d³x`. -/
theorem box_readings_eq {a b : E3} (hab : a ≤ b) (hB : Set.Icc a b ⊆ V) :
    boxReadings C f h a b =
      ∫ x in Set.Icc a b, C ^ 2 * (Real.sqrt (h x).det * lapRulers h f x) := by
  have hcd := readingField_contDiffOn D
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (readingField C f h) (fun i x => fderiv ℝ (readingField C f h i) x) ∅ Set.countable_empty
    (fun i => ((hcd i).continuousOn).mono hB)
    (fun x hx i => by
      have hxV : x ∈ V := hB (Set.pi_univ_Icc a b ▸
        Set.pi_mono (fun j _ => Set.Ioo_subset_Icc_self) hx.1)
      exact (((hcd i).contDiffAt (D.isOpen.mem_nhds hxV)).differentiableAt
        (by norm_num)).hasFDerivAt)
    (by
      refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
      refine continuousOn_finsetSum _ fun i _ => ?_
      exact (((hcd i).continuousOn_fderiv_of_isOpen D.isOpen (by norm_num)).clm_apply
        continuousOn_const).mono hB)
  unfold boxReadings
  rw [← hdiv]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  exact divergence_readingField D (hB hx)

/-- A step: `√(det h)·h^{ab}∇_a∇_b f` is continuous on the open set. -/
theorem continuousOn_curvature_density :
    ContinuousOn (fun x => Real.sqrt (h x).det * lapRulers h f x) V := by
  have hc : ContinuousOn (fun x => ∑ i, pdS i (readingField C f h i) x) V :=
    continuousOn_finsetSum _ fun i _ =>
      ((readingField_contDiffOn D i).continuousOn_fderiv_of_isOpen D.isOpen
        (by norm_num)).clm_apply continuousOn_const
  have hc' : ContinuousOn (fun x => (C ^ 2)⁻¹ * ∑ i, pdS i (readingField C f h i) x) V :=
    continuousOn_const.mul hc
  refine hc'.congr fun x hx => ?_
  have hC := D.hC
  simp only
  rw [divergence_readingField D hx]
  field_simp

end Box

/-! ## 4. From boxes to every bounded Borel region -/

section Regions

open MeasureTheory

/-- A step (mathematics): the σ-algebra of the places is generated by the boxes `Π Icc lᵢ uᵢ`
(`lᵢ ≤ uᵢ`), which form a π-system. -/
theorem measurableSpace_E3_eq_boxes :
    (inferInstance : MeasurableSpace E3) =
      MeasurableSpace.generateFrom (Set.pi Set.univ '' Set.pi Set.univ
        (fun _ : Fin 3 => {S : Set ℝ | ∃ l u : ℝ, l ≤ u ∧ Set.Icc l u = S})) := by
  refine (generateFrom_eq_pi (fun _ => ?_) (fun _ => ?_)).symm
  · rw [← borel_eq_generateFrom_Icc ℝ]
    exact BorelSpace.measurable_eq.symm
  · refine ⟨fun n : ℕ => Set.Icc (-(n : ℝ)) n,
      fun n => ⟨_, _, by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], rfl⟩, ?_⟩
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact Set.mem_iUnion.2 ⟨n, by
      constructor <;> [linarith [neg_abs_le x]; linarith [le_abs_self x]]⟩

/-- A step (mathematics, the uniqueness of measures on a generating π-system, in Dynkin's form):
for every function `ρ` integrable on a box `B₀ = Icc a₀ b₀` and every finite signed measure `M`, if
`∫_B ρ = M(B)` on every box `B ⊆ B₀`, then `∫_S ρ = M(S)` on every Borel set `S ⊆ B₀`. -/
theorem totals_on_regions_of_boxes {ρ : E3 → ℝ} (M : SignedMeasure E3) {a₀ b₀ : E3}
    (hρ : IntegrableOn ρ (Set.Icc a₀ b₀))
    (hbox : ∀ a b : E3, a ≤ b → Set.Icc a b ⊆ Set.Icc a₀ b₀ →
      ∫ x in Set.Icc a b, ρ x = M (Set.Icc a b)) :
    ∀ S : Set E3, MeasurableSet S → S ⊆ Set.Icc a₀ b₀ → ∫ x in S, ρ x = M S := by
  set B₀ := Set.Icc a₀ b₀ with hB₀
  have hB₀m : MeasurableSet B₀ := measurableSet_Icc
  -- every box meets B₀ in a box
  have hboxB : ∀ a b : E3, ∫ x in Set.Icc a b ∩ B₀, ρ x = M (Set.Icc a b ∩ B₀) := by
    intro a b
    rw [hB₀, Set.Icc_inter_Icc]
    by_cases hle : a ⊔ a₀ ≤ b ⊓ b₀
    · exact hbox _ _ hle (Set.Icc_subset_Icc le_sup_right inf_le_right)
    · rw [Set.Icc_eq_empty hle, Measure.restrict_empty, integral_zero_measure,
        VectorMeasure.empty]
  have hB₀eq : ∫ x in B₀, ρ x = M B₀ := by
    have := hboxB a₀ b₀
    rwa [Set.inter_self] at this
  suffices H : ∀ S (hS : MeasurableSet S), ∫ x in S ∩ B₀, ρ x = M (S ∩ B₀) by
    intro S hS hSB
    have := H S hS
    rwa [Set.inter_eq_left.2 hSB] at this
  refine MeasurableSpace.induction_on_inter measurableSpace_E3_eq_boxes
    (IsPiSystem.pi fun _ => isPiSystem_Icc id id) ?_ ?_ ?_ ?_
  · simp
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : ∀ i, ∃ l u : ℝ, l ≤ u ∧ Set.Icc l u = t i := fun i => ht i (Set.mem_univ i)
    choose l u _ hlu using ht'
    have e : Set.pi Set.univ t = Set.Icc l u := by
      rw [← Set.pi_univ_Icc]
      exact congrArg _ (funext fun i => (hlu i).symm)
    rw [e]
    exact hboxB l u
  · intro t htm ht
    have e : tᶜ ∩ B₀ = B₀ \ (t ∩ B₀) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]; tauto
    rw [e, setIntegral_sdiff (htm.inter hB₀m) hρ Set.inter_subset_right,
      VectorMeasure.of_sdiff (htm.inter hB₀m) hB₀m Set.inter_subset_right, ht, hB₀eq]
  · intro g hd hgm hg
    have e : (⋃ i, g i) ∩ B₀ = ⋃ i, (g i ∩ B₀) := Set.iUnion_inter B₀ g
    have hd' : Pairwise (Function.onFun Disjoint fun i => g i ∩ B₀) :=
      fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left
    have hm' : ∀ i, MeasurableSet (g i ∩ B₀) := fun i => (hgm i).inter hB₀m
    rw [e, integral_iUnion hm' hd'
        (hρ.mono_set (Set.iUnion_subset fun i => Set.inter_subset_right)),
      VectorMeasure.of_disjoint_iUnion hm' hd']
    exact tsum_congr hg

/-- A step (mathematics): for every open set `V`, every `ρ` integrable on every box in `V` and
every finite signed measure `M`: if `∫_B ρ = M(B)` on every box `B ⊆ V`, then `∫_S ρ = M(S)` on
every Borel set `S ⊆ V` on which `ρ` is integrable. The proof covers `V` by countably many open
sets, each inside a box in `V` (Lindelöf), and divides `S` into disjoint Borel pieces, one in each.
-/
theorem totals_on_open_of_boxes {ρ : E3 → ℝ} (M : SignedMeasure E3) {V : Set E3}
    (hV : IsOpen V)
    (hρ : ∀ a b : E3, Set.Icc a b ⊆ V → IntegrableOn ρ (Set.Icc a b))
    (hbox : ∀ a b : E3, a ≤ b → Set.Icc a b ⊆ V →
      ∫ x in Set.Icc a b, ρ x = M (Set.Icc a b)) :
    ∀ S : Set E3, MeasurableSet S → S ⊆ V → IntegrableOn ρ S → ∫ x in S, ρ x = M S := by
  intro S hS hSV hρS
  -- inside one box in V
  have hin : ∀ (a b : E3), Set.Icc a b ⊆ V → ∀ T, MeasurableSet T → T ⊆ Set.Icc a b →
      ∫ x in T, ρ x = M T := fun a b hB =>
    totals_on_regions_of_boxes M (hρ a b hB) fun a' b' hab' hsub =>
      hbox a' b' hab' (hsub.trans hB)
  -- the open sets that lie in a box in V cover V
  set 𝒰 : Set (Set E3) := {U | IsOpen U ∧ ∃ a b : E3, U ⊆ Set.Icc a b ∧ Set.Icc a b ⊆ V} with h𝒰
  have hcover : ⋃₀ 𝒰 = V := by
    apply Set.Subset.antisymm
    · rintro x ⟨U, ⟨_, a, b, hU, hB⟩, hx⟩
      exact hB (hU hx)
    · intro x hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV x hx
      have hcb : Metric.closedBall x (ε / 2) ⊆ V :=
        (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
      have e : Metric.closedBall x (ε / 2) =
          Set.Icc (x - fun _ => ε / 2) (x + fun _ => ε / 2) := by
        rw [closedBall_pi x (by positivity), ← Set.pi_univ_Icc]
        refine congrArg _ (funext fun i => ?_)
        rw [Real.closedBall_eq_Icc]
        rfl
      refine ⟨Metric.ball x (ε / 2), ⟨Metric.isOpen_ball, _, _,
        e ▸ Metric.ball_subset_closedBall, e ▸ hcb⟩, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨𝒯, h𝒯c, h𝒯𝒰, h𝒯eq⟩ :=
    TopologicalSpace.isOpen_sUnion_countable 𝒰 fun U hU => hU.1
  rcases 𝒯.eq_empty_or_nonempty with h0 | hne
  · have : S = ∅ := by
      apply Set.eq_empty_of_subset_empty
      rw [← Set.sUnion_empty, ← h0, h𝒯eq, hcover]
      exact hSV
    subst this
    simp
  obtain ⟨g, hg⟩ := h𝒯c.exists_eq_range hne
  have hgU : ∀ n, g n ∈ 𝒰 := fun n => h𝒯𝒰 (hg ▸ Set.mem_range_self n)
  set T : ℕ → Set E3 := fun n => S ∩ g n with hT
  have hTm : ∀ n, MeasurableSet (T n) := fun n => hS.inter (hgU n).1.measurableSet
  have hTU : ⋃ n, T n = S := by
    rw [hT, ← Set.inter_iUnion, ← Set.sUnion_range, ← hg, h𝒯eq, hcover]
    exact Set.inter_eq_left.2 hSV
  have hDm : ∀ n, MeasurableSet (disjointed T n) := MeasurableSet.disjointed hTm
  have hDd : Pairwise (Function.onFun Disjoint (disjointed T)) := disjoint_disjointed T
  have hDU : ⋃ n, disjointed T n = S := (iUnion_disjointed).trans hTU
  have hpiece : ∀ n, ∫ x in disjointed T n, ρ x = M (disjointed T n) := by
    intro n
    obtain ⟨_, a, b, hU, hB⟩ := hgU n
    exact hin a b hB _ (hDm n)
      ((disjointed_subset T n).trans (Set.inter_subset_right.trans hU))
  conv_lhs => rw [← hDU]
  conv_rhs => rw [← hDU]
  rw [integral_iUnion hDm hDd (hDU ▸ hρS), VectorMeasure.of_disjoint_iUnion hDm hDd]
  exact tsum_congr hpiece

end Regions

/-! ## 5. LAW-2, the headline -/

/-- **LAW-2. Conservation through every box holds exactly when the time–time curvature totals equal
the amount totals: for every clock rate and every rulers of the class, every distribution of the
totals, every box, every moment and every observer.**

For every arrangement of the class `StillArrangement C f h V` (`C ≠ 0`; `V` open; `f > 0` and `h`
symmetric positive definite, both with three continuous derivatives on `V`), every finite signed
measure `M` of the totals on the places (`𝓜`: every distribution of energy of every form, negative
totals allowed), every `G ≠ 0`, every box `B = Icc a b ⊆ V` of labels (`a ≤ b`), every moment `t`
and every clock rate `f_p > 0` of an observer on a platform:

* (i) the sum over the faces of `B` of `C²·√(det h)·h⁻¹df` (`boxReadings`: the holding
  accelerations read by the observers on the boundary, each converted into A's units, added over
  the boundary) equals `C²∫_B √(det h)·h^{ab}∇_a∇_b f d³x` (the divergence theorem on boxes, with
  the divergence form of the Laplacian on the rulers, `laplacian_divergence_form`, checked
  independently for every rulers, CHECK-DERIV cd1);
* (ii) it equals `∫_B (R₀₀/f)·√(det h) d³x`, with `R₀₀` the time–time Ricci component of
  `−C²f²dT² + h` at the moment `t`; with `clock_curv_sum` the integrand is `C²·f·Σₙ Cₙ·√(det h)`,
  and with `√(−det ĝ) = C f √(det h)` the total is `C ∫_B Σₙ Cₙ √(−det ĝ) d³x`: the time–time
  curvature on M3,1 summed over the box;
* (iii) Q4: `f_p·m_B(p) − 𝓜(B) = (1/4πG)∫_B (R₀₀/f)·√(det h) d³x − 𝓜(B)`, with `m_B(p)` the amount
  the observer reads inside through the readings on the boundary (`amountReadBox`), in its own
  units: the same number for every observer;
* (iv) conservation through every box in `V` (`ConservedThroughBox`: A3.3 for each box, for every
  observer) holds exactly when, on every box in `V`, the total
  `(C²/4πG)∫_B √(det h)·h^{ab}∇_a∇_b f d³x` (at every place `C²·h^{ab}∇_a∇_b f = R₀₀/f`, the
  time–time Ricci component, `laplacian_divergence_form`; the form with `ricci` itself is
  `conserved_iff_ricci_totals`) equals the amount total `𝓜(B)`;
* (iv), every region: and exactly when the same equality holds on every bounded Borel set `S`
  whose closure lies in `V`: the curvature totals and the amount totals are the same measure on
  `V` (LAW_DERIVATION section 7, "Every region in boxes": the uniqueness of measures on a
  generating π-system, `totals_on_regions_of_boxes`, with a countable cover of `V` by open sets
  each inside a box in `V`, `totals_on_open_of_boxes`).

Class (G3): every clock rate and every rulers of B1's class, every box of labels in the open set,
every finite signed measure of the totals, every moment, every observer on a platform, every
`G ≠ 0`; no body, centre, number of bodies, chosen clock, power, value or special place. Labels:
`boxReadings`, `amountReadBox`, `ConservedThroughBox`: DEFINITION (A3.2, A3.3; the clock step
DERIVED, `clockStep_from_conservation`); the totals `M`: DEFINITION (A3 item 1 for a continuum);
the class: mathematics; the divergence theorem: mathematics (Mathlib). No HINT, no UNTRACED and no
OBSERVED premise is a hypothesis; the hint H-P enters through the reading `amountReadBox` (law (T)
on the boundary, `law_from_point_amount`). The totals are used, never a placement of a potential
energy. -/
theorem conserved_iff_clock_curvature_totals {C : ℝ} {f : E3 → ℝ}
    {h : E3 → Matrix (Fin 3) (Fin 3) ℝ} {V : Set E3} (D : StillArrangement C f h V)
    (M : MeasureTheory.SignedMeasure E3) {G : ℝ} (hG : G ≠ 0) :
    (∀ a b : E3, a ≤ b → Set.Icc a b ⊆ V →
      boxReadings C f h a b =
          ∫ x in Set.Icc a b, C ^ 2 * (Real.sqrt (h x).det * lapRulers h f x) ∧
      (∀ t : ℝ, boxReadings C f h a b = ∫ x in Set.Icc a b,
          ricci (arrangementMetric C f h) (Matrix.vecCons t x) 0 0 / f x * Real.sqrt (h x).det) ∧
      (∀ t fp : ℝ, 0 < fp →
          fp * amountReadBox C f h G a b fp - M (Set.Icc a b) =
            (∫ x in Set.Icc a b, ricci (arrangementMetric C f h) (Matrix.vecCons t x) 0 0 / f x *
              Real.sqrt (h x).det) / (4 * π * G) - M (Set.Icc a b))) ∧
    ((∀ a b : E3, a ≤ b → Set.Icc a b ⊆ V → ConservedThroughBox C f h G M a b) ↔
      ∀ a b : E3, a ≤ b → Set.Icc a b ⊆ V →
        ∫ x in Set.Icc a b, C ^ 2 / (4 * π * G) * (Real.sqrt (h x).det * lapRulers h f x) =
          M (Set.Icc a b)) ∧
    ((∀ a b : E3, a ≤ b → Set.Icc a b ⊆ V → ConservedThroughBox C f h G M a b) ↔
      ∀ S : Set E3, MeasurableSet S → Bornology.IsBounded S → closure S ⊆ V →
        ∫ x in S, C ^ 2 / (4 * π * G) * (Real.sqrt (h x).det * lapRulers h f x) = M S) := by
  have hcurv : ∀ a b : E3, Set.Icc a b ⊆ V → ∀ t : ℝ,
      ∫ x in Set.Icc a b, C ^ 2 * (Real.sqrt (h x).det * lapRulers h f x) =
        ∫ x in Set.Icc a b, ricci (arrangementMetric C f h) (Matrix.vecCons t x) 0 0 / f x *
          Real.sqrt (h x).det := by
    intro a b hB t
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    have hxV := hB hx
    rw [(laplacian_divergence_form D hxV t).2.2.2]
    have hf := D.f_ne hxV
    field_simp
  have hbox : ∀ a b : E3, a ≤ b → Set.Icc a b ⊆ V →
      (ConservedThroughBox C f h G M a b ↔
        ∫ x in Set.Icc a b, C ^ 2 / (4 * π * G) * (Real.sqrt (h x).det * lapRulers h f x) =
          M (Set.Icc a b)) := by
    intro a b hab hB
    have e : ∀ fp : ℝ, 0 < fp → fp * amountReadBox C f h G a b fp =
        ∫ x in Set.Icc a b, C ^ 2 / (4 * π * G) * (Real.sqrt (h x).det * lapRulers h f x) := by
      intro fp hfp
      unfold amountReadBox
      rw [box_readings_eq D hab hB, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul]
      field_simp
    constructor
    · intro hc
      rw [← e 1 one_pos]
      exact hc 1 one_pos
    · intro hc fp hfp
      rw [e fp hfp, hc]
  have hiv : (∀ a b : E3, a ≤ b → Set.Icc a b ⊆ V → ConservedThroughBox C f h G M a b) ↔
      ∀ a b : E3, a ≤ b → Set.Icc a b ⊆ V →
        ∫ x in Set.Icc a b, C ^ 2 / (4 * π * G) * (Real.sqrt (h x).det * lapRulers h f x) =
          M (Set.Icc a b) := by
    constructor
    · intro hc a b hab hB
      exact (hbox a b hab hB).1 (hc a b hab hB)
    · intro hc a b hab hB
      exact (hbox a b hab hB).2 (hc a b hab hB)
  have hρc : ContinuousOn
      (fun x => C ^ 2 / (4 * π * G) * (Real.sqrt (h x).det * lapRulers h f x)) V :=
    continuousOn_const.mul (continuousOn_curvature_density D)
  refine ⟨fun a b hab hB => ⟨box_readings_eq D hab hB, fun t => ?_, fun t fp hfp => ?_⟩, hiv, ?_⟩
  · rw [box_readings_eq D hab hB, hcurv a b hB t]
  · unfold amountReadBox
    rw [box_readings_eq D hab hB, hcurv a b hB t]
    field_simp
  · rw [hiv]
    constructor
    · intro hc S hS hSb hSV
      have hK : IsCompact (closure S) := hSb.isCompact_closure
      exact totals_on_open_of_boxes M D.isOpen
        (fun a b hB => ContinuousOn.integrableOn_compact isCompact_Icc (hρc.mono hB))
        hc S hS (subset_closure.trans hSV)
        ((ContinuousOn.integrableOn_compact hK (hρc.mono hSV)).mono_set subset_closure)
    · intro hc a b _ hB
      exact hc _ measurableSet_Icc (Metric.isBounded_Icc a b)
        (by rw [isClosed_Icc.closure_eq]; exact hB)

/-- **LAW-2 (iv) with the curvature itself** (REV-10, R10-19; added by LEAN-6E, 3 December 2026).
For every arrangement of the class `StillArrangement C f h V`, every finite signed measure `M` of
the totals on the places, every `G ≠ 0` and every moment `t`: conservation through every box in
`V` (`ConservedThroughBox`: A3.3 for each box, for every observer) holds exactly when
`(1/4πG)∫_B (R₀₀/f)·√(det h) d³x = 𝓜(B)` on every box `B` in `V`, and exactly when the same holds
on every bounded Borel set whose closure lies in `V`; `R₀₀` is the time–time component of the
library's `ricci` of `−C²f²dT² + h` (from `riemann`: the author, 3 December 2026, the mathematical
definition of curvature on M3,1). By `laplacian_divergence_form` at every place of `V` and LAW-2
(`conserved_iff_clock_curvature_totals`).

Hypotheses, with their labels: `D` (the class: mathematics); `M` (the totals: DEFINITION, A3 item
1 for a continuum); `hG` (mathematics). `ConservedThroughBox` and `amountReadBox`: DEFINITION
(A3.2, A3.3), with the reading of `amountReadBox` as the amount inside law (T) on the boundary
(`law_from_point_amount`; H-P, HINT), as LAW-2. Class (G3): every clock rate and every rulers of
B1's class, every finite signed measure of the totals, every `G ≠ 0`, every moment, every box and
every bounded Borel region with closure in `V`; no body, centre, number of bodies, chosen clock,
power, value or special place. The totals are used, never a placement of a potential energy. -/
theorem conserved_iff_ricci_totals {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V) (M : MeasureTheory.SignedMeasure E3) {G : ℝ}
    (hG : G ≠ 0) (t : ℝ) :
    ((∀ a b : E3, a ≤ b → Set.Icc a b ⊆ V → ConservedThroughBox C f h G M a b) ↔
      ∀ a b : E3, a ≤ b → Set.Icc a b ⊆ V →
        ∫ x in Set.Icc a b, ricci (arrangementMetric C f h) (Matrix.vecCons t x) 0 0 / f x *
          Real.sqrt (h x).det / (4 * π * G) = M (Set.Icc a b)) ∧
    ((∀ a b : E3, a ≤ b → Set.Icc a b ⊆ V → ConservedThroughBox C f h G M a b) ↔
      ∀ S : Set E3, MeasurableSet S → Bornology.IsBounded S → closure S ⊆ V →
        ∫ x in S, ricci (arrangementMetric C f h) (Matrix.vecCons t x) 0 0 / f x *
          Real.sqrt (h x).det / (4 * π * G) = M S) := by
  have hpt : ∀ x ∈ V, ricci (arrangementMetric C f h) (Matrix.vecCons t x) 0 0 / f x *
      Real.sqrt (h x).det / (4 * π * G) =
        C ^ 2 / (4 * π * G) * (Real.sqrt (h x).det * lapRulers h f x) := by
    intro x hx
    rw [(laplacian_divergence_form D hx t).2.2.2]
    have := D.f_ne hx
    field_simp
  obtain ⟨-, h4, h5⟩ := conserved_iff_clock_curvature_totals D M hG
  constructor
  · rw [h4]
    constructor
    · intro H a b hab hB
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx => hpt x (hB hx)]
      exact H a b hab hB
    · intro H a b hab hB
      rw [← MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx => hpt x (hB hx)]
      exact H a b hab hB
  · rw [h5]
    constructor
    · intro H S hS hSb hSV
      rw [MeasureTheory.setIntegral_congr_fun hS fun x hx => hpt x (hSV (subset_closure hx))]
      exact H S hS hSb hSV
    · intro H S hS hSb hSV
      rw [← MeasureTheory.setIntegral_congr_fun hS fun x hx => hpt x (hSV (subset_closure hx))]
      exact H S hS hSb hSV

/-! ## 6. The free paths: law (F) on a path exactly when it is a straightest path of the metric -/

/-- **The carrier's momentum, lowered on the rulers, in the readings of the observers on platforms
along the path.** For a carrier whose energy in A's units is `E` (`E = f·H`, PATHS_DERIVATION Step
1) and whose path `x` has the velocity `v = dx/dT` on A's time: `p_i = (E/(C²f²))·h_ij v^j`, which
is `(H/C²)·h_ij (v/f)^j` with `H = E/f` and `v/f` the velocity on the platform's own clock. A
definition. -/
noncomputable def carrierMomentum (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (E : ℝ) (x v : ℝ → E3) (s : ℝ) : E3 :=
  fun i => E / (C ^ 2 * f (x s) ^ 2) * ∑ j, h (x s) i j * v s j

/-- **The right side of law (F), in a grid** (PATHS_DERIVATION Step 6, its (L)):
`−(E/f)∂_i f + (E/(2C²f²))·∂_i h_jk v^j v^k`, the rate of `p` that `DP/dτ = −(H/C²)·a` gives, with
`a = C²∇ ln f` (the clock step) and the rulers' own connection. A definition. -/
noncomputable def lawForce (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (E : ℝ) (z w : E3) : E3 :=
  fun i => -(E / f z) * pdS i f z +
    E / (2 * C ^ 2 * f z ^ 2) * ∑ j, ∑ k, pdS i (fun y => h y j k) z * w j * w k

/-- **The straightest-path acceleration of `ĝ = −C²f²dT² + h`, with A's time as the variable along
the path**: `−Γ̂ᵏ_{μν}u^μu^ν + v^k Γ̂⁰_{μν}u^μu^ν` with `u = (1, v)` and `Γ̂` the library's
`christoffel` of `arrangementMetric C f h` (the `1` is `dT/dT`). A definition (mathematics). -/
noncomputable def straightestAcc (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (t : ℝ) (z w : E3) : E3 :=
  fun k => -(∑ μ, ∑ ν, christoffel (arrangementMetric C f h) (Matrix.vecCons t z) k.succ μ ν *
      (Matrix.vecCons 1 w : Fin 4 → ℝ) μ * (Matrix.vecCons 1 w : Fin 4 → ℝ) ν) +
    w k * ∑ μ, ∑ ν, christoffel (arrangementMetric C f h) (Matrix.vecCons t z) 0 μ ν *
      (Matrix.vecCons 1 w : Fin 4 → ℝ) μ * (Matrix.vecCons 1 w : Fin 4 → ℝ) ν

/-- `h(w, w)` on the rulers at the place `z`. A definition. -/
noncomputable def rulerForm (h : E3 → Matrix (Fin 3) (Fin 3) ℝ) (z w : E3) : ℝ :=
  ∑ i, ∑ j, w i * h z i j * w j

/-- A step (mathematics): where the rate of `Q − C²F²` is `4(F′/F)(Q − C²F²)`, the energy factor
`F²/√(F² − Q/C²)` has derivative zero at every moment where `Q < C²F²`. -/
theorem energy_factor_const {F Q : ℝ → ℝ} {T fp q' C : ℝ} (hF : HasDerivAt F fp T)
    (hQ : HasDerivAt Q q' T) (hC : C ≠ 0)
    (hrel : q' - C ^ 2 * (2 * F T * fp) = 4 * fp / F T * (Q T - C ^ 2 * F T ^ 2))
    (hlt : Q T < C ^ 2 * F T ^ 2) :
    HasDerivAt (fun s => F s ^ 2 / Real.sqrt (F s ^ 2 - Q s / C ^ 2)) 0 T := by
  have hC2 : 0 < C ^ 2 := by positivity
  have hRpos : 0 < F T ^ 2 - Q T / C ^ 2 := by
    rw [sub_pos, div_lt_iff₀ hC2]
    linarith
  have hF2 : HasDerivAt (fun s => F s ^ 2) (2 * F T * fp) T := by
    have := hF.fun_mul hF
    convert this using 1
    · funext s; ring
    · ring
  have hR := hF2.fun_sub (hQ.div_const (C ^ 2))
  have hsq := hR.sqrt hRpos.ne'
  have hsR : Real.sqrt (F T ^ 2 - Q T / C ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hRpos).ne'
  refine (hF2.fun_div hsq hsR).congr_deriv ?_
  have hq'v : q' = 4 * fp / F T * (Q T - C ^ 2 * F T ^ 2) + C ^ 2 * (2 * F T * fp) := by
    linarith [hrel]
  have hss := Real.mul_self_sqrt hRpos.le
  generalize hr : Real.sqrt (F T ^ 2 - Q T / C ^ 2) = r at hss hsR ⊢
  rw [hq'v]
  have hRr : F T ^ 2 - Q T / C ^ 2 = r * r := hss.symm
  have hQ' : Q T = C ^ 2 * (F T ^ 2 - r * r) := by
    rw [← hRr]; field_simp; ring
  rw [hQ']
  field_simp
  ring

section Paths

variable {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ} {V : Set E3}
variable (D : StillArrangement C f h V)
include D

/-- A step: the straightest-path acceleration in blocks, from `christoffel_blocks`:
`−(C² f hᵏˡ∂_l f + Γ(h)ᵏ_{ij} wⁱwʲ) + 2 wᵏ (∂_j f wʲ)/f`. -/
theorem straightestAcc_blocks {z : E3} (hz : z ∈ V) (t : ℝ) (w : E3) (k : Fin 3) :
    straightestAcc C f h t z w k =
      -(C ^ 2 * f z * ∑ l, (h z)⁻¹ k l * pdS l f z + ∑ i, ∑ j, rulerChr h z k i j * w i * w j) +
        w k * (2 * ∑ j, pdS j f z / f z * w j) := by
  have hy : placeOf (Matrix.vecCons t z) ∈ V := by rwa [placeOf_vecCons]
  obtain ⟨b000, b00s, b0s0, b0ss, bs00, bs0s, bss0, bsss⟩ :=
    christoffel_blocks D.hC (Matrix.vecCons t z) (D.f_ne hy) (D.det_ne hy) (D.diff_f hy)
  simp only [placeOf_vecCons] at b00s b0s0 bs00 bsss
  unfold straightestAcc
  simp only [Fin.sum_univ_succ (n := 3), b000, b00s, b0s0, b0ss, bs00, bs0s, bss0, bsss,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  simp only [Fin.sum_univ_three]
  ring

/-- A step: `Σ_k h_{ik} Σ_l h^{kl} Z_l = Z_i`. -/
theorem hmul_hinv_sum {z : E3} (hz : z ∈ V) (Z : Fin 3 → ℝ) (i : Fin 3) :
    ∑ k, h z i k * ∑ l, (h z)⁻¹ k l * Z l = Z i := by
  have hm : h z * (h z)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (Ne.isUnit (D.det_ne hz))
  have e : ∀ l, ∑ k, h z i k * (h z)⁻¹ k l = (1 : Matrix (Fin 3) (Fin 3) ℝ) i l := fun l => by
    rw [← hm, Matrix.mul_apply]
  calc ∑ k, h z i k * ∑ l, (h z)⁻¹ k l * Z l
      = ∑ l, (∑ k, h z i k * (h z)⁻¹ k l) * Z l := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    _ = Z i := by simp [e, Matrix.one_apply]

/-- A step: the rulers applied to the straightest-path acceleration,
`h_{ik} aᵏ = −C² f ∂_i f + ½ ∂_i h_{jk} wʲwᵏ − ∂_l h_{ij} wˡwʲ + 2 (∂_l f wˡ/f) h_{ij} wʲ`. -/
theorem h_straightestAcc {z : E3} (hz : z ∈ V) (t : ℝ) (w : E3) (i : Fin 3) :
    ∑ k, h z i k * straightestAcc C f h t z w k =
      -(C ^ 2 * f z * pdS i f z) +
        (1 / 2) * ∑ j, ∑ k, pdS i (fun y => h y j k) z * w j * w k -
        ∑ l, ∑ j, pdS l (fun y => h y i j) z * w l * w j +
        2 * (∑ l, pdS l f z * w l) / f z * ∑ j, h z i j * w j := by
  have hf := D.f_ne hz
  -- the Christoffel sum written with h⁻¹ outside
  set Z : Fin 3 → ℝ := fun l => C ^ 2 * f z * pdS l f z + (1 / 2) * ∑ a, ∑ b,
    (pdS a (fun y => h y l b) z + pdS b (fun y => h y l a) z - pdS l (fun y => h y a b) z) *
      w a * w b with hZ
  have hsA : ∀ k, straightestAcc C f h t z w k =
      -(∑ l, (h z)⁻¹ k l * Z l) + w k * (2 * ∑ j, pdS j f z / f z * w j) := by
    intro k
    rw [straightestAcc_blocks D hz]
    congr 2
    simp only [hZ, rulerChr, Fin.sum_univ_three]
    ring
  simp only [hsA, mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib]
  rw [hmul_hinv_sum D hz Z i]
  have s : ∀ c a b, pdS c (fun y => h y a b) z = pdS c (fun y => h y b a) z :=
    fun c a b => D.pdS_eqOn hz (fun y hy => D.h_symm hy a b) c
  have s01 := fun c => s c 1 0
  have s02 := fun c => s c 2 0
  have s12 := fun c => s c 2 1
  simp only [hZ, Fin.sum_univ_three, s01, s02, s12]
  field_simp
  ring

/-- A step: the rate of the momentum minus the right side of law (F) is `E/(C²f²)` times the
rulers applied to the difference between the path's acceleration and the straightest-path
acceleration. -/
theorem momentum_identity {z : E3} (hz : z ∈ V) (t E : ℝ) (w acc : E3) (i : Fin 3) :
    ((0 * (C ^ 2 * f z ^ 2) - E * (C ^ 2 * (2 * f z * ∑ l, w l * pdS l f z))) /
      (C ^ 2 * f z ^ 2) ^ 2 * ∑ j, h z i j * w j +
      E / (C ^ 2 * f z ^ 2) * ∑ j, ((∑ l, w l * pdS l (fun y => h y i j) z) * w j +
        h z i j * acc j)) - lawForce C f h E z w i =
      E / (C ^ 2 * f z ^ 2) * (∑ k, h z i k * acc k -
        ∑ k, h z i k * straightestAcc C f h t z w k) := by
  have hf := D.f_ne hz
  have hC := D.hC
  rw [h_straightestAcc D hz]
  simp only [lawForce]
  have s : ∀ c a b, pdS c (fun y => h y a b) z = pdS c (fun y => h y b a) z :=
    fun c a b => D.pdS_eqOn hz (fun y hy => D.h_symm hy a b) c
  have s10 := fun c => s c 1 0
  have s20 := fun c => s c 2 0
  have s21 := fun c => s c 2 1
  simp only [Fin.sum_univ_three, s10, s20, s21]
  field_simp
  ring

/-- A step: on a straightest path, the rate of `h(v, v) − C²f²` is `4(∂_l f vˡ/f)(h(v, v) − C²f²)`.
-/
theorem rulerForm_rate {z : E3} (hz : z ∈ V) (w acc : E3)
    (hH : ∀ i, ∑ k, h z i k * acc k = -(C ^ 2 * f z * pdS i f z) +
        (1 / 2) * ∑ j, ∑ k, pdS i (fun y => h y j k) z * w j * w k -
        ∑ l, ∑ j, pdS l (fun y => h y i j) z * w l * w j +
        2 * (∑ l, pdS l f z * w l) / f z * ∑ j, h z i j * w j) :
    (∑ i, ∑ j, ((acc i * h z i j + w i * ∑ l, w l * pdS l (fun y => h y i j) z) * w j +
      w i * h z i j * acc j)) - C ^ 2 * (2 * f z * ∑ l, w l * pdS l f z) =
      4 * (∑ l, w l * pdS l f z) / f z * (rulerForm h z w - C ^ 2 * f z ^ 2) := by
  have hf := D.f_ne hz
  have s : ∀ c a b, pdS c (fun y => h y a b) z = pdS c (fun y => h y b a) z :=
    fun c a b => D.pdS_eqOn hz (fun y hy => D.h_symm hy a b) c
  have hs : ∀ a b, h z a b = h z b a := fun a b => D.h_symm hz a b
  have H0 := hH 0
  have H1 := hH 1
  have H2 := hH 2
  have s10 := fun c => s c 1 0
  have s20 := fun c => s c 2 0
  have s21 := fun c => s c 2 1
  simp only [Fin.sum_univ_three, s10, s20, s21, hs 1 0, hs 2 0, hs 2 1] at H0 H1 H2
  simp only [rulerForm, Fin.sum_univ_three, s10, s20, s21, hs 1 0, hs 2 0, hs 2 1]
  linear_combination (norm := skip) (2 * w 0) * H0 + (2 * w 1) * H1 + (2 * w 2) * H2
  field_simp
  ring

/-- **FP-H. The free paths, for every clock rate and every rulers of the class: on a path, the
carrier's momentum changes as law (F) gives exactly when the path is a straightest path of the
metric `−C²f²dT² + h` on M3,1, timelike for bodies and null for light; in both directions.**

For every arrangement of the class `StillArrangement C f h V`, every path `x` with the velocity `v`
on A's time (`x′(T) = v(T)`) and the acceleration `acc = v′(T)` at the moment `T`, whose place at
`T` lies in `V`, and every carrier energy `E ≠ 0` in A's units (every carrier: a body of any rest
amount, or light):

* (i) the momentum `p = (E/(C²f²))·h·v` (`carrierMomentum`) has at `T` the derivative that law (F)
  gives, `−(E/f)∇f + (E/(2C²f²))(∂_i h_jk vʲvᵏ)_i` (`lawForce`; PATHS_DERIVATION's (L), law (F) read
  in a grid), exactly when `acc = −Γ̂ᵏ_{μν}u^μu^ν + vᵏ Γ̂⁰_{μν}u^μu^ν` with `u = (1, v)`
  (`straightestAcc`): the straightest-path equation of `−C²f²dT² + h` with A's time as the
  variable along the path, written with the library's `christoffel` (and `christoffel_blocks`);
* (ii) on a straightest path, `h(v, v) − C²f²` has the derivative `4(∂_l f vˡ/f)(h(v, v) − C²f²)`:
  the rate is proportional to `h(v, v) − C²f²`, so, integrated along a straightest path (not a
  statement here), a ray (`h(v, v) = C²f²`: light at `C` on the clock and rulers of every observer
  on a platform) stays a ray and a body stays below `C`; and where `h(v, v) < C²f²`, the energy
  factor `f²/√(f² − h(v, v)/C²) = γf` has derivative zero (the bridge's energy law is the time
  part of the straightest-path equation).

`light_path` is the instance `h(v, v) = C²f²`.

Labels. Law (F), `DP/dτ = −(H/C²)·a`: its part even in the velocity is DERIVED in
PATHS_DERIVATION (Steps 1 to 3: the bridge's energy law, `free_amount_constant_from_conservation`
in `Proofs\General\Motion.lean`, and the held box, from A3.1, A3.2, A3.4 and special relativity at
a place, IMPORT reduced by SR-L18 and SR-L19) for arrangements in which every part is still; that it
has no part odd in the velocity rests on a premise of its own, R: in an arrangement that is the same
with every velocity of its entries reversed, the reversal of a free path is a free path (HINT; the
conservation laws as used do not exclude an odd part, CHECK-DERIV P-1).
The author (3 December 2026): "They just are. Time symmetry I suppose. My gut feeling is that our definition of conservation laws it too narrow and needs to include this case."
Law (F) does not follow from the conservation laws alone. In this
theorem law (F) is not assumed: it is one side of the equivalence, and the theorem is mathematics
about the metric for every clock rate and every rulers. `christoffel`, `arrangementMetric`,
`carrierMomentum`, `lawForce`, `straightestAcc`, `rulerForm`: mathematics, DEFINITION; the class
and the path: mathematics. No statement of general relativity is a premise, and nothing is compared
with it: "free particles follow the straightest paths" is not used; here it is a result of law (F)
through this equivalence, and rests on (F)'s labels.

Class (G3): every clock rate and every rulers of B1's class, every path with a velocity and an
acceleration at the moment, every moment, every carrier energy `E ≠ 0`; no body, centre, number of
bodies, chosen clock, power, value or special place. One time coordinate and three distance
coordinates: the specific case the author allows. -/
theorem free_path {x v : ℝ → E3} {T : ℝ} {acc : E3} {E : ℝ} (hE : E ≠ 0) (hxV : x T ∈ V)
    (hx : HasDerivAt x (v T) T) (hv : HasDerivAt v acc T) :
    (HasDerivAt (carrierMomentum C f h E x v) (lawForce C f h E (x T) (v T)) T ↔
      acc = straightestAcc C f h T (x T) (v T)) ∧
    (acc = straightestAcc C f h T (x T) (v T) →
      HasDerivAt (fun s => rulerForm h (x s) (v s) - C ^ 2 * f (x s) ^ 2)
        (4 * (∑ l, v T l * pdS l f (x T)) / f (x T) *
          (rulerForm h (x T) (v T) - C ^ 2 * f (x T) ^ 2)) T ∧
      (rulerForm h (x T) (v T) < C ^ 2 * f (x T) ^ 2 →
        HasDerivAt
          (fun s => f (x s) ^ 2 / Real.sqrt (f (x s) ^ 2 - rulerForm h (x s) (v s) / C ^ 2))
          0 T)) := by
  set z := x T with hz
  set w := v T with hw
  have hf := D.f_ne hxV
  have hC := D.hC
  set fp := ∑ l, w l * pdS l f z with hfp
  have hfd : HasDerivAt (fun s => f (x s)) fp T := by
    have := (D.diff_f hxV).hasFDerivAt.comp_hasDerivAt T hx
    rw [fderiv_eq_sum_pdS] at this
    exact this
  have hhd : ∀ i j, HasDerivAt (fun s => h (x s) i j)
      (∑ l, w l * pdS l (fun y => h y i j) z) T := by
    intro i j
    have := (diff_h D hxV i j).hasFDerivAt.comp_hasDerivAt T hx
    rw [fderiv_eq_sum_pdS] at this
    exact this
  have hvd : ∀ j, HasDerivAt (fun s => v s j) (acc j) T := fun j => hasDerivAt_pi.1 hv j
  have hf2 : HasDerivAt (fun s => f (x s) ^ 2) (2 * f z * fp) T := by
    have := hfd.fun_mul hfd
    convert this using 1
    · funext s; ring
    · ring
  have hden : HasDerivAt (fun s => C ^ 2 * f (x s) ^ 2) (C ^ 2 * (2 * f z * fp)) T :=
    hf2.const_mul (C ^ 2)
  have hdz : C ^ 2 * f z ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hC) (pow_ne_zero _ hf)
  set p' : E3 := fun i => (0 * (C ^ 2 * f z ^ 2) - E * (C ^ 2 * (2 * f z * fp))) /
      (C ^ 2 * f z ^ 2) ^ 2 * ∑ j, h z i j * w j +
      E / (C ^ 2 * f z ^ 2) * ∑ j, ((∑ l, w l * pdS l (fun y => h y i j) z) * w j +
        h z i j * acc j) with hp'
  have hp : HasDerivAt (carrierMomentum C f h E x v) p' T := by
    refine hasDerivAt_pi.2 fun i => ?_
    have h1 := (hasDerivAt_const T E).fun_div hden hdz
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hhd i j).fun_mul (hvd j)
    exact h1.fun_mul h2
  have key : ∀ i, p' i - lawForce C f h E z w i =
      E / (C ^ 2 * f z ^ 2) * (∑ k, h z i k * acc k -
        ∑ k, h z i k * straightestAcc C f h T z w k) :=
    fun i => momentum_identity D hxV T E w acc i
  have hinj : ∀ u : E3, (∀ i, ∑ k, h z i k * u k = 0) → u = 0 := by
    intro u hu
    have h0 : (h z).mulVec u = 0 :=
      funext fun i => by simpa [Matrix.mulVec, dotProduct] using hu i
    have hm : (h z)⁻¹ * h z = 1 := Matrix.nonsing_inv_mul _ (Ne.isUnit (D.det_ne hxV))
    calc u = ((h z)⁻¹ * h z).mulVec u := by rw [hm, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have hcoef : E / (C ^ 2 * f z ^ 2) ≠ 0 := div_ne_zero hE hdz
  have hiff : p' = lawForce C f h E z w ↔ acc = straightestAcc C f h T z w := by
    constructor
    · intro he
      have hz0 : acc - straightestAcc C f h T z w = 0 := by
        apply hinj
        intro i
        have := key i
        rw [he, sub_self] at this
        have h3 := (mul_eq_zero.1 this.symm).resolve_left hcoef
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        exact h3
      exact sub_eq_zero.1 hz0
    · intro he
      funext i
      have := key i
      rw [he, sub_self, mul_zero] at this
      exact sub_eq_zero.1 this
  refine ⟨⟨fun hL => hiff.1 (hp.unique hL), fun he => by rw [← hiff.2 he]; exact hp⟩,
    fun hacc => ?_⟩
  have hH : ∀ i, ∑ k, h z i k * acc k = -(C ^ 2 * f z * pdS i f z) +
        (1 / 2) * ∑ j, ∑ k, pdS i (fun y => h y j k) z * w j * w k -
        ∑ l, ∑ j, pdS l (fun y => h y i j) z * w l * w j +
        2 * (∑ l, pdS l f z * w l) / f z * ∑ j, h z i j * w j := by
    intro i; rw [hacc]; exact h_straightestAcc D hxV T w i
  set q' := ∑ i, ∑ j, ((acc i * h z i j + w i * ∑ l, w l * pdS l (fun y => h y i j) z) * w j +
    w i * h z i j * acc j) with hq'
  have hq : HasDerivAt (fun s => rulerForm h (x s) (v s)) q' T := by
    unfold rulerForm
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    exact ((hvd i).fun_mul (hhd i j)).fun_mul (hvd j)
  have hNval : q' - C ^ 2 * (2 * f z * fp) =
      4 * fp / f z * (rulerForm h z w - C ^ 2 * f z ^ 2) :=
    rulerForm_rate D hxV w acc hH
  have hN : HasDerivAt (fun s => rulerForm h (x s) (v s) - C ^ 2 * f (x s) ^ 2)
      (4 * fp / f z * (rulerForm h z w - C ^ 2 * f z ^ 2)) T := by
    rw [← hNval]
    exact hq.fun_sub hden
  refine ⟨hN, fun hlt => ?_⟩
  exact energy_factor_const hfd hq hC hNval hlt

end Paths

/-- **Light: the instance `h(v, v) = C²f²` of `free_path`** (by substitution; no proof of its own).
For every arrangement of the class, every path and every `E ≠ 0` with `h(v, v) = C²f²` at `T` (light
at `C` on the clock and rulers of the observer on a platform at its place; SA-6, DEFINITION): law
(F) holds on it exactly when it is a straightest path of `−C²f²dT² + h`, and on such a path
`h(v, v) − C²f²` has derivative zero: a null straightest path. Labels as in `free_path`. -/
theorem light_path {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ} {V : Set E3}
    (D : StillArrangement C f h V) {x v : ℝ → E3} {T : ℝ} {acc : E3} {E : ℝ} (hE : E ≠ 0)
    (hxV : x T ∈ V) (hx : HasDerivAt x (v T) T) (hv : HasDerivAt v acc T)
    (hnull : rulerForm h (x T) (v T) = C ^ 2 * f (x T) ^ 2) :
    (HasDerivAt (carrierMomentum C f h E x v) (lawForce C f h E (x T) (v T)) T ↔
      acc = straightestAcc C f h T (x T) (v T)) ∧
    (acc = straightestAcc C f h T (x T) (v T) →
      HasDerivAt (fun s => rulerForm h (x s) (v s) - C ^ 2 * f (x s) ^ 2) 0 T) := by
  obtain ⟨h1, h2⟩ := free_path D hE hxV hx hv
  refine ⟨h1, fun hacc => ?_⟩
  have := (h2 hacc).1
  rwa [hnull, sub_self, mul_zero] at this

end Proofs.General.FieldEquations

/-! ## The axioms of every theorem -/

#print axioms Proofs.General.FieldEquations.hasDerivAt_det3
#print axioms Proofs.General.FieldEquations.hasDerivAt_line
#print axioms Proofs.General.FieldEquations.pdS_det3
#print axioms Proofs.General.FieldEquations.pdS_sqrt
#print axioms Proofs.General.FieldEquations.hinv_symm
#print axioms Proofs.General.FieldEquations.diff_det
#print axioms Proofs.General.FieldEquations.diff_h
#print axioms Proofs.General.FieldEquations.rulerChr_contracted
#print axioms Proofs.General.FieldEquations.pdS_sqrt_det
#print axioms Proofs.General.FieldEquations.div_form_eq_lapRulers
#print axioms Proofs.General.FieldEquations.pd3_eq_pdS
#print axioms Proofs.General.FieldEquations.pd3_congr
#print axioms Proofs.General.FieldEquations.laplacian_divergence_form
#print axioms Proofs.General.FieldEquations.readingField_contDiffOn
#print axioms Proofs.General.FieldEquations.divergence_readingField
#print axioms Proofs.General.FieldEquations.box_readings_eq
#print axioms Proofs.General.FieldEquations.continuousOn_curvature_density
#print axioms Proofs.General.FieldEquations.measurableSpace_E3_eq_boxes
#print axioms Proofs.General.FieldEquations.totals_on_regions_of_boxes
#print axioms Proofs.General.FieldEquations.totals_on_open_of_boxes
#print axioms Proofs.General.FieldEquations.conserved_iff_clock_curvature_totals
#print axioms Proofs.General.FieldEquations.conserved_iff_ricci_totals
#print axioms Proofs.General.FieldEquations.energy_factor_const
#print axioms Proofs.General.FieldEquations.straightestAcc_blocks
#print axioms Proofs.General.FieldEquations.hmul_hinv_sum
#print axioms Proofs.General.FieldEquations.h_straightestAcc
#print axioms Proofs.General.FieldEquations.momentum_identity
#print axioms Proofs.General.FieldEquations.rulerForm_rate
#print axioms Proofs.General.FieldEquations.free_path
#print axioms Proofs.General.FieldEquations.light_path

/-! ## 7. Added 4 December 2026: the β-family of rulers that every closed surface leaves unseen (Document 6, 3.3 (ix))

Added at the end of the file, so that no line above moves. The claim: `beta_family_unseen`, with
the algebra at one place, `betaRulers_facts`. The physics proof is Document 6's section 7.1, step
7. It is placed here, not in `Scale.lean`, because it states the readings of `readingField` and
`amountReadBox`, which are defined in this file, and `Scale.lean` is imported by it. Which of
Einstein's objects it tests: none.
-/

namespace Proofs.General.FieldEquations

open Proofs.KnownFalse
open Proofs.FieldEquations
open Proofs.General.Curvature
open Matrix

/-- **The rulers `h_β = β²h_∥ + βh_⊥` at one place**, with `dF` the differential of the clock rate
there (the direction of the force), `h_∥ = dF⊗dF/(dF·h⁻¹dF)` the part of the rulers along the force and
`h_⊥ = h − h_∥` the rest: `h_β = βh + (β² − β)·dF⊗dF/(dF·h⁻¹dF)`. A definition. -/
noncomputable def betaRulers (β : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (dF : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  β • h + ((β ^ 2 - β) / (dF ⬝ᵥ (h⁻¹ *ᵥ dF))) • vecMulVec dF dF

/-- A step (mathematics, the algebra at one place): for every symmetric positive definite `h`, every
`dF ≠ 0` and every `β > 0`: (i) `det h_β = β⁴·det h`; (ii) `h_β(h⁻¹dF) = β²dF`; (iii)
`h_β⁻¹dF = β⁻²·h⁻¹dF`; (iv) `√(det h_β)·h_β⁻¹dF = √(det h)·h⁻¹dF`; (v) `dF·h_β⁻¹dF = β⁻²·(dF·h⁻¹dF)`; (vi)
for every `ξ` across the force (`ξ·dF = 0`) and every `η`, `ξ·h_β η = β·(ξ·h η)`; (vii) `h_β` is
symmetric and positive definite. -/
theorem betaRulers_facts (β : ℝ) (hβ : 0 < β) (h : Matrix (Fin 3) (Fin 3) ℝ) (hh : h.PosDef)
    (dF : Fin 3 → ℝ) (hd : dF ≠ 0) :
    (betaRulers β h dF).det = β ^ 4 * h.det ∧
    betaRulers β h dF *ᵥ (h⁻¹ *ᵥ dF) = β ^ 2 • dF ∧
    (betaRulers β h dF)⁻¹ *ᵥ dF = (β ^ 2)⁻¹ • (h⁻¹ *ᵥ dF) ∧
    Real.sqrt (betaRulers β h dF).det • ((betaRulers β h dF)⁻¹ *ᵥ dF) =
      Real.sqrt h.det • (h⁻¹ *ᵥ dF) ∧
    dF ⬝ᵥ ((betaRulers β h dF)⁻¹ *ᵥ dF) = (β ^ 2)⁻¹ * (dF ⬝ᵥ (h⁻¹ *ᵥ dF)) ∧
    (∀ ξ η : Fin 3 → ℝ, ξ ⬝ᵥ dF = 0 →
      ξ ⬝ᵥ (betaRulers β h dF *ᵥ η) = β * (ξ ⬝ᵥ (h *ᵥ η))) ∧
    (betaRulers β h dF).PosDef := by
  have hdet : IsUnit h.det := isUnit_iff_ne_zero.2 hh.det_pos.ne'
  have hsym : hᵀ = h := hh.1
  have hvv : ∀ u x : Fin 3 → ℝ, vecMulVec u u *ᵥ x = (u ⬝ᵥ x) • u := by
    intro u x
    ext i
    simp only [mulVec, dotProduct, vecMulVec, of_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hhv : ∀ u v : Fin 3 → ℝ, u ⬝ᵥ (h *ᵥ v) = (h *ᵥ u) ⬝ᵥ v := by
    intro u v
    rw [dotProduct_mulVec, ← vecMul_transpose, hsym]
  set y := h⁻¹ *ᵥ dF with hy
  set s := dF ⬝ᵥ y with hs
  have hhy : h *ᵥ y = dF := by rw [hy, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hnn : ∀ z : Fin 3 → ℝ, 0 ≤ z ⬝ᵥ (h *ᵥ z) := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · have := hh.dotProduct_mulVec_pos hz
      simpa [star_trivial] using this.le
  have hspos : 0 < s := by
    have hy0 : y ≠ 0 := by
      intro h0; apply hd; rw [← hhy, h0, mulVec_zero]
    have := hh.dotProduct_mulVec_pos hy0
    simp only [star_trivial] at this
    rw [hhy, dotProduct_comm] at this
    exact this
  set c := (β ^ 2 - β) / s with hc
  have hcs : c * s = β ^ 2 - β := by rw [hc]; field_simp
  have hB : betaRulers β h dF = β • h + c • vecMulVec dF dF := rfl
  -- (ii)
  have ha : betaRulers β h dF *ᵥ y = β ^ 2 • dF := by
    rw [hB, add_mulVec, smul_mulVec, smul_mulVec, hhy, hvv, ← hs, smul_smul, ← add_smul, hcs]
    congr 1
    ring
  -- the factorization, for (i)
  have hmv : h * vecMulVec y dF = vecMulVec dF dF := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [vecMulVec, of_apply]
    rw [← congrFun hhy i]
    simp only [mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hfac : betaRulers β h dF = h * (β • (1 : Matrix (Fin 3) (Fin 3) ℝ) + c • vecMulVec y dF) := by
    rw [hB, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hmv]
  have hβ0 : β ≠ 0 := hβ.ne'
  have hin : β • (1 : Matrix (Fin 3) (Fin 3) ℝ) + c • vecMulVec y dF =
      β • (1 + replicateCol Unit ((c / β) • y) * replicateRow Unit dF) := by
    rw [← vecMulVec_eq]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec, of_apply,
      Pi.smul_apply]
    field_simp
  have hdetβ : (betaRulers β h dF).det = β ^ 4 * h.det := by
    rw [hfac, det_mul, hin, det_smul, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul,
      smul_eq_mul, Fintype.card_fin]
    rw [show dF ⬝ᵥ y = s from rfl]
    field_simp
    linear_combination h.det * hcs
  have hdu : IsUnit (betaRulers β h dF).det := by
    rw [hdetβ]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero 4 hβ0) hh.det_pos.ne')
  -- (iii)
  have hinv : (betaRulers β h dF)⁻¹ *ᵥ dF = (β ^ 2)⁻¹ • y := by
    have e : (betaRulers β h dF)⁻¹ *ᵥ (betaRulers β h dF *ᵥ y) = y := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hdu, one_mulVec]
    rw [ha, mulVec_smul] at e
    rw [← e, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hβ0), one_smul]
  -- (vi)
  have htan : ∀ ξ η : Fin 3 → ℝ, ξ ⬝ᵥ dF = 0 →
      ξ ⬝ᵥ (betaRulers β h dF *ᵥ η) = β * (ξ ⬝ᵥ (h *ᵥ η)) := by
    intro ξ η hξ
    rw [hB, add_mulVec, smul_mulVec, smul_mulVec, hvv, dotProduct_add, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, hξ]
    simp
  refine ⟨hdetβ, ha, hinv, ?_, ?_, htan, ?_⟩
  · -- (iv)
    rw [hinv, hdetβ, Real.sqrt_mul (by positivity), smul_smul,
      show β ^ 4 = (β ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    congr 1
    field_simp
  · -- (v)
    rw [hinv, dotProduct_smul, smul_eq_mul]
  · -- (vii) symmetric and positive definite
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [hB]
      unfold IsHermitian
      rw [conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_smul, transpose_smul,
        hsym, transpose_vecMulVec]
    · simp only [star_trivial]
      have hp : 0 < x ⬝ᵥ (h *ᵥ x) := by
        simpa [star_trivial] using hh.dotProduct_mulVec_pos hx
      -- Cauchy–Schwarz on the rulers: (dF ⬝ x)² ≤ s (x ⬝ h x)
      have hdx : y ⬝ᵥ (h *ᵥ x) = dF ⬝ᵥ x := by rw [hhv, hhy]
      have hxy : x ⬝ᵥ (h *ᵥ y) = dF ⬝ᵥ x := by rw [hhy, dotProduct_comm]
      have hyy : y ⬝ᵥ (h *ᵥ y) = s := by rw [hhy, dotProduct_comm]
      have hcs2 : (dF ⬝ᵥ x) ^ 2 ≤ s * (x ⬝ᵥ (h *ᵥ x)) := by
        set t := (dF ⬝ᵥ x) / s
        have h0 := hnn (x - t • y)
        rw [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
          smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hdx, hxy, hyy]
          at h0
        simp only [smul_eq_mul] at h0
        have e : t * s = dF ⬝ᵥ x := by simp only [t]; field_simp
        nlinarith [e, hspos]
      rw [hB, add_mulVec, smul_mulVec, smul_mulVec, hvv, dotProduct_add, dotProduct_smul,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm x dF]
      -- β (x h x) + c (dF x)² with c s = β² − β
      have hq : 0 ≤ (dF ⬝ᵥ x) ^ 2 / s := by positivity
      have hq2 : (dF ⬝ᵥ x) ^ 2 / s ≤ x ⬝ᵥ (h *ᵥ x) := by
        rw [div_le_iff₀ hspos]; linarith
      have hc' : c * (dF ⬝ᵥ x * (dF ⬝ᵥ x)) = (β ^ 2 - β) * ((dF ⬝ᵥ x) ^ 2 / s) := by
        rw [hc]; field_simp
      rw [hc']
      by_cases hq0 : (dF ⬝ᵥ x) ^ 2 / s = 0
      · rw [hq0]; nlinarith
      · have hqp : 0 < (dF ⬝ᵥ x) ^ 2 / s := lt_of_le_of_ne hq (Ne.symm hq0)
        nlinarith [mul_pos hβ hqp, mul_nonneg hβ.le (sub_nonneg.2 hq2), sq_nonneg β]


/-- **The β-family of the rulers of an arrangement**: at each place, `betaRulers (β w) (h w) df`
where the force does not vanish, and the arrangement's own rulers `h w` where it does. A
definition. -/
noncomputable def betaFamily (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ) (β : E3 → ℝ)
    (w : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  if (fun j => pdS j f w) = 0 then h w else betaRulers (β w) (h w) (fun j => pdS j f w)

/-- **The β-family: for every arrangement, every rulers and every positive function `β` of the
place, the rulers `h_β = β²h_∥ + βh_⊥` give every reading through every closed box the readings of
`h`, while the areas across the force change by `β` and the accelerometer readings by `1/β`.**

For every `C`, every clock rate `f`, every rulers `h` and every function `β` of the place, on every
set `V` of places where `h` is symmetric positive definite and `β > 0` (`hh`, `hβ`: mathematics),
with `h_β = betaFamily f h β` (`betaRulers` where the force does not vanish, `h` where it does):

* (i) `h_β` is symmetric positive definite at every place of `V`;
* (ii) `√(det h_β)·h_β⁻¹df = √(det h)·h⁻¹df` at every place of `V`: the readings vector
  `readingField` is the same for `h_β` as for `h`;
* (iii) for every box `Icc a b ⊆ V` (`a ≤ b`): the sum of the readings over its faces
  (`boxReadings`) and the amount every observer on a platform reads inside it (`amountReadBox`, for
  every `G` and every clock rate `f_p`) are the same for `h_β` as for `h`;
* (iv) where the force does not vanish: `det h_β = β⁴·det h`; `df·h_β⁻¹df = β⁻²·(df·h⁻¹df)`, so the
  holding acceleration an accelerometer reads, `C²|df|/f` on the rulers, is `1/β` times its value
  under `h`; and for every `ξ` across the force, `ξ·h_β η = β·(ξ·h η)`, so every area on a surface
  of equal clock rate is `β` times its area under `h`.

The clock rate `f` is the same, so every clock rate, every factor `Γ` and every work, each a function
of `f` alone, are the same. So the readings through closed boxes and every quantity of the clock do
not fix the rulers: the whole family, every `β > 0`, leaves them unseen (a general counterexample,
the whole class). Narrower than the derivation, said here in so many words: that `h_β` has the
class's three continuous derivatives where `β` has them and equals `1` near every place where the
force vanishes and at infinite distance (Document 6, 3.3 (ix)) is not in this statement; nor is the
response of a clock to an element. With `n`
distance coordinates the same family has `det h_β = β^(n+1)·det h`; the family that keeps the readings
vector is `β^(n−1)h_∥ + βh_⊥`, with `det = β^(2(n−1))·det h` (`betaRulersN_facts`, the algebra at one
place for every `n`); the boxes of this statement are written for three distance coordinates, the
specific case the author allows.

Class (G3): every clock rate, every rulers, every positive `β`, every box; no body, centre, number of
bodies, chosen clock, power or special place. GENERAL. Which of Einstein's objects it tests: none.
The premise of general relativity it bears on: that only a metric obtained from field equations relates observers at different places (Document
6, E3): the readings through every closed box and every quantity of the clock leave the whole
family `h_β` open, so they do not fix the rulers; what removes the family is the bridge, where it
joins the rulers (`joined_rods_scale_free`).
Gate: G1 Document 6, 3.3 (ix), its part carried by a physics proof; G2 `joined_rods_scale_free`
states the family for the joined rods only, and no theorem states the readings for every rulers;
G3 GENERAL; G4 pass; G5 pass; G6 it weakens nothing on file; G7 needed: without it 3.3 (ix) of
Document 6 has no Lean statement for every rulers; G8 N (one new general proof); G9 its physics
proof is Document 6's section 7.1, step 7, no new physics proof. -/
theorem beta_family_unseen (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (β : E3 → ℝ) (V : Set E3) (hh : ∀ w ∈ V, (h w).PosDef) (hβ : ∀ w ∈ V, 0 < β w) :
    (∀ w ∈ V, (betaFamily f h β w).PosDef) ∧
    (∀ w ∈ V, ∀ i, readingField C f (betaFamily f h β) i w = readingField C f h i w) ∧
    (∀ a b : E3, a ≤ b → Set.Icc a b ⊆ V →
      boxReadings C f (betaFamily f h β) a b = boxReadings C f h a b ∧
      ∀ G fp : ℝ, amountReadBox C f (betaFamily f h β) G a b fp = amountReadBox C f h G a b fp) ∧
    (∀ w ∈ V, (fun j => pdS j f w) ≠ 0 →
      (betaFamily f h β w).det = β w ^ 4 * (h w).det ∧
      (fun j => pdS j f w) ⬝ᵥ ((betaFamily f h β w)⁻¹ *ᵥ fun j => pdS j f w) =
        (β w ^ 2)⁻¹ * ((fun j => pdS j f w) ⬝ᵥ ((h w)⁻¹ *ᵥ fun j => pdS j f w)) ∧
      ∀ ξ η : Fin 3 → ℝ, ξ ⬝ᵥ (fun j => pdS j f w) = 0 →
        ξ ⬝ᵥ (betaFamily f h β w *ᵥ η) = β w * (ξ ⬝ᵥ (h w *ᵥ η))) := by
  have hpt : ∀ w ∈ V, Real.sqrt (betaFamily f h β w).det •
      ((betaFamily f h β w)⁻¹ *ᵥ fun j => pdS j f w) =
        Real.sqrt (h w).det • ((h w)⁻¹ *ᵥ fun j => pdS j f w) := by
    intro w hw
    unfold betaFamily
    split_ifs with hd
    · rfl
    · exact (betaRulers_facts (β w) (hβ w hw) (h w) (hh w hw) _ hd).2.2.2.1
  have hrf : ∀ w ∈ V, ∀ i, readingField C f (betaFamily f h β) i w = readingField C f h i w := by
    intro w hw i
    have e := congrFun (hpt w hw) i
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at e
    unfold readingField
    rw [e]
  refine ⟨fun w hw => ?_, hrf, fun a b hab hV => ?_, fun w hw hd => ?_⟩
  · unfold betaFamily
    split_ifs with hd
    · exact hh w hw
    · exact (betaRulers_facts (β w) (hβ w hw) (h w) (hh w hw) _ hd).2.2.2.2.2.2
  · have hface : ∀ (i : Fin 3) (v : ℝ), v ∈ Set.Icc (a i) (b i) →
        ∀ y ∈ Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i), Fin.insertNth i v y ∈ V := by
      intro i v hv y hy
      exact hV (Fin.insertNth_mem_Icc.2 ⟨hv, hy⟩)
    have hbox : boxReadings C f (betaFamily f h β) a b = boxReadings C f h a b := by
      unfold boxReadings
      refine Finset.sum_congr rfl fun i _ => ?_
      have e1 := MeasureTheory.setIntegral_congr_fun (μ := MeasureTheory.volume)
        (s := Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i)) measurableSet_Icc
        fun y hy => hrf _ (hface i (b i) ⟨hab i, le_rfl⟩ y hy) i
      have e2 := MeasureTheory.setIntegral_congr_fun (μ := MeasureTheory.volume)
        (s := Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i)) measurableSet_Icc
        fun y hy => hrf _ (hface i (a i) ⟨le_rfl, hab i⟩ y hy) i
      rw [e1, e2]
    refine ⟨hbox, fun G fp => ?_⟩
    simp only [amountReadBox, hbox]
  · have hF := betaRulers_facts (β w) (hβ w hw) (h w) (hh w hw) _ hd
    unfold betaFamily
    rw [if_neg hd]
    exact ⟨hF.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1⟩

/-- **The rulers `β^(n−1)·h_∥ + β·h_⊥` at one place, in `n` distance coordinates**:
`βh + (β^(n−1) − β)·dF⊗dF/(dF·h⁻¹dF)`. For `n = 3` it is `betaRulers` (`β²h_∥ + βh_⊥`, by `rfl`). A
definition. -/
noncomputable def betaRulersN {n : ℕ} (β : ℝ) (h : Matrix (Fin n) (Fin n) ℝ) (dF : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  β • h + ((β ^ (n - 1) - β) / (dF ⬝ᵥ (h⁻¹ *ᵥ dF))) • vecMulVec dF dF

/-- **The algebra of the β-family at one place, for every number of distance coordinates** (a step,
mathematics). For every `n`, every symmetric positive definite `h` on `n` coordinates, every
`dF ≠ 0` and every `β > 0`: (i) `det h_β = β^(2(n−1))·det h`; (ii) `h_β(h⁻¹dF) = β^(n−1)·dF`; (iii)
`h_β⁻¹dF = (β^(n−1))⁻¹·h⁻¹dF`; (iv) `√(det h_β)·h_β⁻¹dF = √(det h)·h⁻¹dF`: the readings vector is
the same; (v) `dF·h_β⁻¹dF = (β^(n−1))⁻¹·(dF·h⁻¹dF)`; (vi) for every `ξ` across the force and every
`η`, `ξ·h_β η = β·(ξ·h η)`; (vii) `h_β` is symmetric positive definite. With `n = 3` it is
`betaRulers_facts` (`betaRulersN` is `betaRulers` there, by `rfl`).

Class (G3): every number of distance coordinates, every rulers, every `β > 0`, every direction of
the force. GENERAL. Which of Einstein's objects it tests: none. Gate: G1 Document 6, 3.3 (ix) (with
the author's answer of 3 December 2026 that asks the sketch for any number of dimensions); G2
`betaRulers_facts` is the case of three coordinates; G3
GENERAL; G4 pass; G5 pass; G6 it weakens nothing on file; G7 needed for the `n` of the statement;
G8 one step. -/
theorem betaRulersN_facts {n : ℕ} (β : ℝ) (hβ : 0 < β) (h : Matrix (Fin n) (Fin n) ℝ)
    (hh : h.PosDef) (dF : Fin n → ℝ) (hd : dF ≠ 0) :
    (betaRulersN β h dF).det = β ^ (2 * (n - 1)) * h.det ∧
    betaRulersN β h dF *ᵥ (h⁻¹ *ᵥ dF) = β ^ (n - 1) • dF ∧
    (betaRulersN β h dF)⁻¹ *ᵥ dF = (β ^ (n - 1))⁻¹ • (h⁻¹ *ᵥ dF) ∧
    Real.sqrt (betaRulersN β h dF).det • ((betaRulersN β h dF)⁻¹ *ᵥ dF) =
      Real.sqrt h.det • (h⁻¹ *ᵥ dF) ∧
    dF ⬝ᵥ ((betaRulersN β h dF)⁻¹ *ᵥ dF) = (β ^ (n - 1))⁻¹ * (dF ⬝ᵥ (h⁻¹ *ᵥ dF)) ∧
    (∀ ξ η : Fin n → ℝ, ξ ⬝ᵥ dF = 0 →
      ξ ⬝ᵥ (betaRulersN β h dF *ᵥ η) = β * (ξ ⬝ᵥ (h *ᵥ η))) ∧
    (betaRulersN β h dF).PosDef := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact hd (Subsingleton.elim _ _)
  set p := β ^ (n - 1) with hp
  have hppos : 0 < p := pow_pos hβ _
  have hpn : β ^ n = β * p := by
    rw [hp, ← pow_succ']
    congr 1
    omega
  have hp2 : β ^ (2 * (n - 1)) = p ^ 2 := by rw [hp, ← pow_mul, mul_comm]
  have hdet : IsUnit h.det := isUnit_iff_ne_zero.2 hh.det_pos.ne'
  have hsym : hᵀ = h := hh.1
  have hvv : ∀ u x : Fin n → ℝ, vecMulVec u u *ᵥ x = (u ⬝ᵥ x) • u := by
    intro u x
    ext i
    simp only [mulVec, dotProduct, vecMulVec, of_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hhv : ∀ u v : Fin n → ℝ, u ⬝ᵥ (h *ᵥ v) = (h *ᵥ u) ⬝ᵥ v := by
    intro u v
    rw [dotProduct_mulVec, ← vecMul_transpose, hsym]
  set y := h⁻¹ *ᵥ dF with hy
  set s := dF ⬝ᵥ y with hs
  have hhy : h *ᵥ y = dF := by rw [hy, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hnn : ∀ z : Fin n → ℝ, 0 ≤ z ⬝ᵥ (h *ᵥ z) := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · have := hh.dotProduct_mulVec_pos hz
      simpa [star_trivial] using this.le
  have hspos : 0 < s := by
    have hy0 : y ≠ 0 := by
      intro h0; apply hd; rw [← hhy, h0, mulVec_zero]
    have := hh.dotProduct_mulVec_pos hy0
    simp only [star_trivial] at this
    rw [hhy, dotProduct_comm] at this
    exact this
  set c := (p - β) / s with hc
  have hcs : c * s = p - β := by rw [hc]; field_simp
  have hB : betaRulersN β h dF = β • h + c • vecMulVec dF dF := rfl
  have ha : betaRulersN β h dF *ᵥ y = p • dF := by
    rw [hB, add_mulVec, smul_mulVec, smul_mulVec, hhy, hvv, ← hs, smul_smul, ← add_smul, hcs]
    congr 1
    ring
  have hmv : h * vecMulVec y dF = vecMulVec dF dF := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [vecMulVec, of_apply]
    rw [← congrFun hhy i]
    simp only [mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hfac : betaRulersN β h dF =
      h * (β • (1 : Matrix (Fin n) (Fin n) ℝ) + c • vecMulVec y dF) := by
    rw [hB, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hmv]
  have hβ0 : β ≠ 0 := hβ.ne'
  have hin : β • (1 : Matrix (Fin n) (Fin n) ℝ) + c • vecMulVec y dF =
      β • (1 + replicateCol Unit ((c / β) • y) * replicateRow Unit dF) := by
    rw [← vecMulVec_eq]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec, of_apply,
      Pi.smul_apply]
    field_simp
  have hdetβ : (betaRulersN β h dF).det = β ^ (2 * (n - 1)) * h.det := by
    rw [hfac, det_mul, hin, det_smul, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul,
      smul_eq_mul, Fintype.card_fin]
    rw [show dF ⬝ᵥ y = s from rfl, hpn, hp2]
    clear_value c s p
    have e1 : c / β * s = (p - β) / β := by rw [div_mul_eq_mul_div, hcs]
    rw [e1]
    field_simp
    ring
  have hdu : IsUnit (betaRulersN β h dF).det := by
    rw [hdetβ]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ hβ0) hh.det_pos.ne')
  have hinv : (betaRulersN β h dF)⁻¹ *ᵥ dF = p⁻¹ • y := by
    have e : (betaRulersN β h dF)⁻¹ *ᵥ (betaRulersN β h dF *ᵥ y) = y := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hdu, one_mulVec]
    rw [ha, mulVec_smul] at e
    rw [← e, smul_smul, inv_mul_cancel₀ hppos.ne', one_smul]
  have htan : ∀ ξ η : Fin n → ℝ, ξ ⬝ᵥ dF = 0 →
      ξ ⬝ᵥ (betaRulersN β h dF *ᵥ η) = β * (ξ ⬝ᵥ (h *ᵥ η)) := by
    intro ξ η hξ
    rw [hB, add_mulVec, smul_mulVec, smul_mulVec, hvv, dotProduct_add, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, hξ]
    simp
  refine ⟨hdetβ, ha, hinv, ?_, ?_, htan, ?_⟩
  · rw [hinv, hdetβ, hp2, Real.sqrt_mul (by positivity), smul_smul,
      Real.sqrt_sq hppos.le]
    congr 1
    field_simp
  · rw [hinv, dotProduct_smul, smul_eq_mul]
  · rw [posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [hB]
      unfold IsHermitian
      rw [conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_smul, transpose_smul,
        hsym, transpose_vecMulVec]
    · simp only [star_trivial]
      have hp' : 0 < x ⬝ᵥ (h *ᵥ x) := by
        simpa [star_trivial] using hh.dotProduct_mulVec_pos hx
      have hdx : y ⬝ᵥ (h *ᵥ x) = dF ⬝ᵥ x := by rw [hhv, hhy]
      have hxy : x ⬝ᵥ (h *ᵥ y) = dF ⬝ᵥ x := by rw [hhy, dotProduct_comm]
      have hyy : y ⬝ᵥ (h *ᵥ y) = s := by rw [hhy, dotProduct_comm]
      have hcs2 : (dF ⬝ᵥ x) ^ 2 ≤ s * (x ⬝ᵥ (h *ᵥ x)) := by
        set t := (dF ⬝ᵥ x) / s
        have h0 := hnn (x - t • y)
        rw [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
          smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hdx, hxy, hyy]
          at h0
        simp only [smul_eq_mul] at h0
        have e : t * s = dF ⬝ᵥ x := by simp only [t]; field_simp
        nlinarith [e, hspos]
      rw [hB, add_mulVec, smul_mulVec, smul_mulVec, hvv, dotProduct_add, dotProduct_smul,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm x dF]
      have hq : 0 ≤ (dF ⬝ᵥ x) ^ 2 / s := by positivity
      have hq2 : (dF ⬝ᵥ x) ^ 2 / s ≤ x ⬝ᵥ (h *ᵥ x) := by
        rw [div_le_iff₀ hspos]; linarith
      have hc' : c * (dF ⬝ᵥ x * (dF ⬝ᵥ x)) = (p - β) * ((dF ⬝ᵥ x) ^ 2 / s) := by
        rw [hc]; field_simp
      rw [hc']
      by_cases hq0 : (dF ⬝ᵥ x) ^ 2 / s = 0
      · rw [hq0]; nlinarith
      · have hqp : 0 < (dF ⬝ᵥ x) ^ 2 / s := lt_of_le_of_ne hq (Ne.symm hq0)
        nlinarith [mul_pos hppos hqp, mul_nonneg hβ.le (sub_nonneg.2 hq2)]

/-- For three distance coordinates the family of `betaRulersN` is the library's `betaRulers`
(mathematics, by `rfl`). -/
theorem betaRulersN_three (β : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (dF : Fin 3 → ℝ) :
    betaRulersN β h dF = betaRulers β h dF := rfl

end Proofs.General.FieldEquations

#print axioms Proofs.General.FieldEquations.betaRulers_facts
#print axioms Proofs.General.FieldEquations.beta_family_unseen
#print axioms Proofs.General.FieldEquations.betaRulersN_facts
#print axioms Proofs.General.FieldEquations.betaRulersN_three

/-! ## 8. Added 4 December 2026: the force on every carrier of energy (Document 6, 3.5 (ii))

Added at the end of the file, so that no line above moves. The claim: `force_on_every_carrier`.
The physics proof is `PATHS_DERIVATION.md`, Steps 1 to 4. Which of Einstein's objects it tests:
none; the premise of general relativity it bears on is the postulate of straightest paths.
-/

namespace Proofs.General.FieldEquations

section CarrierForce

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The force on every carrier of energy: what the conservation laws as used fix of it, the class
they leave open, and the force with the reversal premise R.**

At a place of an arrangement that does not change in time, for every space `E` of velocities with
the rulers as its inner product (any number of distance coordinates), every `C ≠ 0`, the holding
acceleration `a = C²∇ln f` that the observer on the platform there reads, the energy `H(v)` of the
carrier as that observer reads it (a body of rest amount `μ > 0`, `H = γμC²`, or light; `H(−v) = H(v)`,
`hHeven`: special relativity at a place, IMPORT, reduced) and every law `F` of the arrangement's
force on the carrier as a function of its velocity (`F := DP/dτ`, DEFINITION):

* (i) along a free path through the place with velocity `v`: if the energy changes at the rate
  `dH/dτ = −(H/C²)·h(a, v)` (`hE`: Step 1, from `γf` the same along a free path,
  `free_amount_constant_from_conservation`, DERIVED from A3.1 and A3.2, with the clock step) and at
  the rate `dH/dτ = h(v, F)` (`hS`: special relativity at a place, `dH = h(v, dP)`, IMPORT, reduced),
  then `h(F(v), v) = −(H/C²)·h(a, v)`: `F = −(H/C²)·a + G` with `h(G(v), v) = 0`;
* (ii) for the box held at rest whose contents move: if the balance of the holder's force
  `(μ_w + H/C²)·a`, the walls' `−μ_w·a` and the mean force on the contents `½[F(v) + F(−v)]` is zero
  at zero size of the box (A3.1, A3.2, A3.4, with the premise that the arrangement's force on a body
  is the same whatever else acts on it, UNTRACED, Document 6's L10; the derivation takes the limit:
  at every size the balance holds with a remainder `ℓ·R(ℓ)` that stays bounded, PATHS_DERIVATION.md
  Step 3 (iv), mathematics; the limit is not in this statement), then `F(v) + F(−v) = −2(H/C²)·a`:
  the even part of the force;
* (iii) on a body at rest on a platform, `F(0) = −(H(0)/C²)·a`, which is `−μ·a` with `H(0) = μC²`
  (the reading of `H` at rest, not a hypothesis of the statement); (ii) at `v = 0` gives it, with no
  continuity of the force (Document 6, 7.1 step 9, uses that the odd part is continuous);
* (iv) a general counterexample, for every space of velocities, every `a`, every carrier and every
  number `k`: the force `−(H/C²)·a + G_k(v)` with `G_k(v) = k·h(a, v)·(H/C³)·(a − (h(a, v)/h(v, v))·v)`
  meets the conclusions of (i) and (ii), its `G_k` is odd in `v`, and `G_k(v) ≠ 0` wherever `k ≠ 0`,
  `H ≠ 0` and `v` is neither across `a` nor along it: the conservation laws as used leave the part of
  the force odd in the velocity open. The whole class they leave open, every `G` odd in `v` with
  `h(G(v), v) = 0` and nothing else, is `force_fixed_iff_odd_across`; with three distance coordinates
  the member Document 6 prints, `k(H/C³)(a × v)`, is in it by substitution (it is odd in `v` and across
  `v`);
* (v) with R (in an arrangement of the reversible class, the reversal of a free path is a free path,
  so `F(−v) = F(v)`: HINT, the author's answer of 3 December 2026, on the law list, Document 6's L9),
  with (ii) at every velocity, `DP/dτ = −(H/C²)·a` for every velocity. No straightest path is assumed.

Class (G3): every space of velocities, every rulers, every holding acceleration, every carrier,
every force law, every `k`; no body, centre, number of bodies, chosen clock, power or special place.
GENERAL. The premise of general relativity it bears on: the straightest paths taken as a postulate,
which carries R silently; here R is a named hypothesis of (v) only, and (iv) shows exactly what is
left open without it. Which of Einstein's objects it tests: none of his equations. Steps 1 and 3
enter as hypotheses (`hE` and the balance of (ii)); this statement does not compose them with
`free_amount_constant_from_conservation` or with the box.

Gate: G1 Document 6, 3.5 (ii) (the functions page's force row); G2 `free_path` takes law (F) as one
side of an equivalence and does not derive it; no theorem states (i) to (v); G3 GENERAL; G4 pass; G5
pass; G6 it weakens nothing on file; G7 needed: without it 3.5 (ii) of Document 6 has no Lean
statement; G8 N (one new general proof); G9 its physics proof is `PATHS_DERIVATION.md`, Steps 1 to 4,
no new physics proof. -/
theorem force_on_every_carrier (C : ℝ) (hC : C ≠ 0) (a : E) (H : E → ℝ) (F : E → E)
    (hHeven : ∀ v, H (-v) = H v) :
    -- (i) the energy along a free path fixes the force along the motion
    (∀ (v : E) (Hp : ℝ → ℝ) (τ₀ : ℝ), Hp τ₀ = H v →
      HasDerivAt Hp (-(H v / C ^ 2) * inner ℝ a v) τ₀ →
      HasDerivAt Hp (inner ℝ v (F v)) τ₀ →
      inner ℝ (F v) v = -(H v / C ^ 2) * inner ℝ a v ∧
      inner ℝ (F v + (H v / C ^ 2) • a) v = 0) ∧
    -- (ii) the held box whose contents move fixes the even part
    (∀ (μw : ℝ) (v : E),
      (μw + H v / C ^ 2) • a + (-(μw • a)) + (1 / 2 : ℝ) • (F v + F (-v)) = 0 →
      F v + F (-v) = -(2 * (H v / C ^ 2)) • a) ∧
    -- (iii) a body at rest on a platform
    ((μw : ℝ) → (μw + H 0 / C ^ 2) • a + (-(μw • a)) + (1 / 2 : ℝ) • (F 0 + F (-0)) = 0 →
      F 0 = -(H 0 / C ^ 2) • a) ∧
    -- (iv) the conservation laws as used leave the part odd in the velocity open
    (∀ k : ℝ, ∀ v : E,
      let G : E → E := fun w => (k * inner ℝ a w * (H w / C ^ 3)) •
        (a - (inner ℝ a w / inner ℝ w w) • w)
      inner ℝ (-(H v / C ^ 2) • a + G v) v = -(H v / C ^ 2) * inner ℝ a v ∧
      (-(H v / C ^ 2) • a + G v) + (-(H (-v) / C ^ 2) • a + G (-v)) =
        -(2 * (H v / C ^ 2)) • a ∧
      G (-v) = -G v ∧
      (k ≠ 0 → H v ≠ 0 → inner ℝ a v ≠ 0 → a - (inner ℝ a v / inner ℝ v v) • v ≠ 0 →
        G v ≠ 0)) ∧
    -- (v) with R, the force for every velocity
    ((∀ v, F (-v) = F v) → (∀ v, F v + F (-v) = -(2 * (H v / C ^ 2)) • a) →
      ∀ v, F v = -(H v / C ^ 2) • a) := by
  refine ⟨fun v Hp τ₀ _ hE hS => ?_, fun μw v hb => ?_, fun μw hb => ?_,
    fun k v => ?_, fun hR hbox v => ?_⟩
  · have e := hE.unique hS
    have e1 : inner ℝ (F v) v = -(H v / C ^ 2) * inner ℝ a v := by
      rw [real_inner_comm]; exact e.symm
    refine ⟨e1, ?_⟩
    rw [inner_add_left, real_inner_smul_left, e1]
    ring
  · have e : (1 / 2 : ℝ) • (F v + F (-v)) + (H v / C ^ 2) • a = 0 := by
      rw [← hb]; module
    have e' := eq_neg_of_add_eq_zero_left e
    calc F v + F (-v) = (2 : ℝ) • ((1 / 2 : ℝ) • (F v + F (-v))) := by module
      _ = -(2 * (H v / C ^ 2)) • a := by rw [e']; module
  · have e : (1 / 2 : ℝ) • (F 0 + F (-0)) + (H 0 / C ^ 2) • a = 0 := by
      calc (1 / 2 : ℝ) • (F 0 + F (-0)) + (H 0 / C ^ 2) • a =
          (μw + H 0 / C ^ 2) • a + (-(μw • a)) + (1 / 2 : ℝ) • (F 0 + F (-0)) := by module
        _ = 0 := hb
    rw [neg_zero] at e
    have e' := eq_neg_of_add_eq_zero_left e
    calc F 0 = (1 / 2 : ℝ) • (F 0 + F 0) := by module
      _ = -(H 0 / C ^ 2) • a := by rw [e']; module
  · intro G
    have hG : inner ℝ (G v) v = 0 := by
      simp only [G]
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left]
      by_cases hv : inner ℝ v v = 0
      · have : v = 0 := inner_self_eq_zero.1 hv
        subst this
        simp
      · field_simp
        ring
    have hodd : G (-v) = -G v := by
      simp only [G]
      rw [inner_neg_right, inner_neg_left, inner_neg_right, hHeven, neg_neg]
      module
    refine ⟨?_, ?_, hodd, fun hk hH ha hperp => ?_⟩
    · rw [inner_add_left, hG, add_zero, real_inner_smul_left]
    · rw [hodd, hHeven]
      rw [show (-(H v / C ^ 2) • a + G v) + (-(H v / C ^ 2) • a + -G v) =
        (-(H v / C ^ 2) • a) + (-(H v / C ^ 2) • a) by abel, ← add_smul]
      congr 1
      ring
    · simp only [G]
      refine smul_ne_zero ?_ hperp
      have hC3 : C ^ 3 ≠ 0 := pow_ne_zero 3 hC
      exact mul_ne_zero (mul_ne_zero hk ha) (div_ne_zero hH hC3)
  · have h := hbox v
    rw [hR v, ← two_smul ℝ (F v)] at h
    have : F v = (1 / 2 : ℝ) • ((2 : ℝ) • F v) := by rw [smul_smul]; norm_num
    rw [this, h, smul_smul]
    congr 1
    ring

/-- **What the energy law and the held box fix of the force, and the whole class they leave open.**
For every space of velocities (the rulers as its inner product; any number of distance coordinates),
every `C`, every holding acceleration `a`, every carrier energy `H` even in the velocity and every
force law `F`: `F` meets, at every velocity, the conclusion of (i) of `force_on_every_carrier`
(`h(F(v), v) = −(H/C²)h(a, v)`) and the conclusion of its (ii) (`F(v) + F(−v) = −2(H/C²)a`) exactly
when `F = −(H/C²)a + G` with `G` odd in the velocity and across it at every velocity
(`h(G(v), v) = 0`). So the class the conservation laws as used leave open is every odd `G` across
the velocity, and nothing else; the family `G_k` of (iv) of `force_on_every_carrier` and, with three
distance coordinates, `k(H/C³)(a × v)` are members of it by substitution.

Hypotheses, with their labels: `hHeven`, special relativity at a place, IMPORT, reduced; the two
left conjuncts are the conclusions of (i) (Step 1, DERIVED from A3.1 and A3.2 with the clock step,
through `free_amount_constant_from_conservation`; `dH = h(v, dP)`, IMPORT, reduced) and of (ii)
(A3.1, A3.2, A3.4 with L10, UNTRACED), each with its labels in `force_on_every_carrier`. Class (G3):
every space of velocities, every `a`, every even `H`, every force law. GENERAL. Which of Einstein's
objects it tests: none of his equations. The premise of general relativity it bears on: the
straightest paths taken as a postulate, which carries R silently (Document 6, E6); without R exactly
this class is left open. Gate: G1 Document 6, 3.5 (ii) ("They leave the part that is odd in the
velocity open") and NU-5; G2 not a substitution of `force_on_every_carrier` (its (iv) is one family
of the right side); G3 GENERAL; G4 pass; G5 pass; G6 it makes "the whole class" of (iv) exact; G7
needed for Document 6's NU-5 class and CHECK-DERIV 4b's "and nothing else"; G8 one new general
proof; G9 PATHS_DERIVATION.md Steps 2 and 3. -/
theorem force_fixed_iff_odd_across (C : ℝ) (a : E) (H : E → ℝ) (F : E → E)
    (hHeven : ∀ v, H (-v) = H v) :
    ((∀ v, inner ℝ (F v) v = -(H v / C ^ 2) * inner ℝ a v) ∧
      (∀ v, F v + F (-v) = -(2 * (H v / C ^ 2)) • a)) ↔
    ∃ G : E → E, (∀ v, G (-v) = -G v) ∧ (∀ v, inner ℝ (G v) v = 0) ∧
      ∀ v, F v = -(H v / C ^ 2) • a + G v := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v => F v + (H v / C ^ 2) • a, fun v => ?_, fun v => ?_, fun v => ?_⟩
    · have e := h2 v
      dsimp only
      rw [hHeven]
      have : F (-v) = -(2 * (H v / C ^ 2)) • a - F v := by rw [← e]; abel
      rw [this]
      module
    · rw [inner_add_left, real_inner_smul_left, h1 v]
      ring
    · module
  · rintro ⟨G, hodd, hacross, hF⟩
    refine ⟨fun v => ?_, fun v => ?_⟩
    · rw [hF v, inner_add_left, hacross v, add_zero, real_inner_smul_left]
    · rw [hF v, hF (-v), hodd v, hHeven]
      module

end CarrierForce

end Proofs.General.FieldEquations

#print axioms Proofs.General.FieldEquations.force_on_every_carrier
#print axioms Proofs.General.FieldEquations.force_fixed_iff_odd_across

/-! ## 9. Added 4 December 2026: light, the time a signal takes (Document 6, 3.5 (iii))

Added at the end of the file, so that no line above moves. The claim: `light_signal_time`. The
physics proof is `PATHS_DERIVATION.md`, Q2. Which of Einstein's objects it tests: none.
-/

namespace Proofs.General.FieldEquations

open Proofs.KnownFalse
open Proofs.FieldEquations
open Proofs.General.Curvature

/-- **Light: the energy and the frequency convert by the bridge's factor; a signal takes
`∫dℓ_h/(C·f)` of A's time; and law (F) on a ray is the momentum equation of that time.**

For every arrangement of the class `StillArrangement C f h V` with `C > 0`, every path `x` with
velocity `v` on A's time lying in `V`, and every energy `E ≠ 0` in A's units (`E = f·H`):

* (i) law (F) holds at `T` (`carrierMomentum` has the derivative `lawForce`) exactly when
  `d/dT[(h v)_i/(C f²)] = (∂_i h)(v, v)/(2C f²) − C·∂_i f/f` at `T`. On a ray, where
  `h(v, v) = C²f²`, `(h v)_i/(C f²)` and the right side are the derivatives of the optical length
  `√(h(v, v))/f` in the velocity and in the place (mathematics; written here as their formulas, not
  derived in this statement), so (i) is the equation of a straightest path of the rulers `h/f²`;
* (ii) on a ray (`h(v, v) = C²f²` at every moment: light at `C` on the clock and rulers of the
  observer on a platform at its place, SA-6, DEFINITION), between every two moments `a`, `b` the
  signal takes `∫_a^b √(h(v, v))/(C·f) dT = b − a` of A's time, and `f_R·(b − a)` on the clock of the
  observer on a platform at `R` (A3.2: durations convert by the clock rate);
* (iii) along a ray, with its entry `f·H` the same at every place (`PATHS_DERIVATION.md` Step 1,
  DERIVED from A3.1 and A3.2) and one constant `h_P ≠ 0` between energy and frequency in own units
  (Planck's relation in own units: a law, not a definition, on the law list; PATHS_DERIVATION.md does
  not use it, Q2, where `H/ν` the same along the ray is a check): `H_Q/H_P = ν_Q/ν_P = f_P/f_Q`, the
  bridge's factor `Γ(P, Q)`. The frequency's conversion with no relation between energy and
  frequency, from the crests as the derivation has it: `ray_frequency_from_crests`.

What this statement does not carry, said in so many words (it is weaker than its derivation here):
that among neighbouring paths with the same ends the ray makes the time `∫dℓ_h/(C·f)` stationary
(the first variation, an integration by parts with the variation zero at the ends); that the two
formulas of (i) are the derivatives of `√(h(v, v))/f`; and that, at the speed of a ray, the
Euler–Lagrange equation of `√(h(v, v))/f` is the equation of a straightest path of the rulers `h/f²`
(the reading "so (i) is the equation of a straightest path" rests on these). All three are
mathematics the derivation uses; none is written in Lean in this run. The statement does not ask
that `v` be the derivative of `x`: it holds for every `v`, and where `v = x′` the integral of (ii) is
`∫dℓ_h/(C·f)` along the path. The energy and the frequency need no R; the ray's path rests
on R (HINT), through law (F).

Class (G3): every clock rate and every rulers of the class, every path, every energy; no body,
centre, number of bodies, chosen clock, power or special place. GENERAL. Which of Einstein's objects
it tests: none. The premise of general relativity it bears on: that light follows the null
straightest paths of the metric as a postulate, which carries the reversal of free paths silently
(Document 6, E6): here the energy and the frequency along a ray convert by the bridge's factor from
A3.1 and A3.2 with no R, the time a signal takes is read on the clocks and rulers of the observers
on platforms, and only the ray's path rests on R, through law (F). Gate: G1 Document 6, 3.5 (iii); G2 `light_path` states the null straightest path and
no time, frequency or optical form; G3 GENERAL; G4 pass; G5 pass; G6 it weakens nothing on file; G7
needed: without it 3.5 (iii) of Document 6 has no Lean statement; G8 N (one new general proof); G9
its physics proof is `PATHS_DERIVATION.md`, Q2, no new physics proof. -/
theorem light_signal_time {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ} {V : Set E3}
    (D : StillArrangement C f h V) (hC0 : 0 < C) {x v : ℝ → E3} {E : ℝ} (hE : E ≠ 0)
    (hxV : ∀ s, x s ∈ V) :
    -- (i) law (F) is the momentum equation of the optical length, written on the null path
    (∀ (T : ℝ),
      HasDerivAt (carrierMomentum C f h E x v) (lawForce C f h E (x T) (v T)) T ↔
      HasDerivAt (fun s => fun i => (∑ j, h (x s) i j * v s j) / (C * f (x s) ^ 2))
        (fun i => (∑ j, ∑ k, pdS i (fun y => h y j k) (x T) * v T j * v T k) /
            (2 * C * f (x T) ^ 2) - C * pdS i f (x T) / f (x T)) T) ∧
    -- (ii) the time a signal takes, of A's time and on the clock of an observer at R
    ((∀ s, rulerForm h (x s) (v s) = C ^ 2 * f (x s) ^ 2) →
      ∀ a b fR : ℝ,
        (∫ s in a..b, Real.sqrt (rulerForm h (x s) (v s)) / (C * f (x s))) = b - a ∧
        fR * ∫ s in a..b, Real.sqrt (rulerForm h (x s) (v s)) / (C * f (x s)) = fR * (b - a)) ∧
    -- (iii) the energy and the frequency along the ray convert by the bridge's factor
    (∀ (fP fQ HP HQ hP : ℝ), 0 < fP → 0 < fQ → HP ≠ 0 → hP ≠ 0 → fP * HP = fQ * HQ →
      HQ / HP = fP / fQ ∧ (HQ / hP) / (HP / hP) = fP / fQ) := by
  have hC : C ≠ 0 := hC0.ne'
  refine ⟨fun T => ?_, fun hnull a b fR => ?_, fun fP fQ HP HQ hP hfP hfQ hHP hhP hE' => ?_⟩
  · have hmom : carrierMomentum C f h E x v =
        fun s => (E / C) • fun i => (∑ j, h (x s) i j * v s j) / (C * f (x s) ^ 2) := by
      funext s i
      have hf := D.f_ne (hxV s)
      simp only [carrierMomentum, Pi.smul_apply, smul_eq_mul]
      field_simp
    have hlaw : lawForce C f h E (x T) (v T) = (E / C) • fun i =>
        (∑ j, ∑ k, pdS i (fun y => h y j k) (x T) * v T j * v T k) /
          (2 * C * f (x T) ^ 2) - C * pdS i f (x T) / f (x T) := by
      funext i
      have hf := D.f_ne (hxV T)
      simp only [lawForce, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [hmom, hlaw]
    have hk : E / C ≠ 0 := div_ne_zero hE hC
    constructor
    · intro h1
      have := h1.const_smul (E / C)⁻¹
      simp only [smul_smul, inv_mul_cancel₀ hk, one_smul] at this
      convert this using 1
      funext s
      simp only [Pi.smul_apply, smul_smul, inv_mul_cancel₀ hk, one_smul]
    · intro h1
      exact h1.const_smul (E / C)
  · have hone : ∀ s, Real.sqrt (rulerForm h (x s) (v s)) / (C * f (x s)) = 1 := by
      intro s
      have hf := D.f_pos (x s) (hxV s)
      rw [hnull s, show C ^ 2 * f (x s) ^ 2 = (C * f (x s)) ^ 2 by ring,
        Real.sqrt_sq (mul_pos hC0 hf).le, div_self (mul_pos hC0 hf).ne']
    simp only [hone, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    exact ⟨trivial, trivial⟩
  · constructor
    · field_simp
      linarith
    · field_simp
      linarith

/-- **The frequency read on platforms converts by the bridge's factor, from the crests
(PATHS_DERIVATION.md, Q2), with no relation between energy and frequency.** For every sequence of
crests leaving the place `P` at A's times `t_P k`, each reaching the place `Q` after the same A's time
`Δ` (`hQ`: in an arrangement that does not change in time, every crest takes the same A's time
between the two places, Q2, DERIVED from the class; with `light_signal_time` (ii) that time is
`∫dℓ/(C·f)` along the ray), and for every two clock rates `f_P, f_Q > 0` (A3.2, DEFINITION: an
interval of A's time `ΔT` is `f·ΔT` on the clock of the observer on a platform there):

* (a) the crests arrive at `Q` with the intervals of A's time with which they left `P`;
* (b) between successive crests the observer at `Q` reads `f_Q·ΔT` and the observer at `P` reads
  `f_P·ΔT`, so the frequencies they read, `ν = 1/(f·ΔT)`, have `ν_Q/ν_P = f_P/f_Q`, the bridge's factor
  `Γ(P, Q)`, and the frequency in A's units, `f·ν`, is the same at the two places (Document 6, 3.5
  (iii)).

Mathematics, given `hQ` and A3.2. Planck's relation is not used. Class (G3): every sequence of crests,
every two clock rates, every A's time between the places. GENERAL. Which of Einstein's objects it
tests: none. The premise of general relativity it bears on is that of `light_signal_time`: that
light follows the null straightest paths of the metric as a postulate (Document 6, E6). Here the
frequency converts by the bridge's factor from the crests (`hQ`, DERIVED from the class) and A3.2,
with no R and no relation between energy and frequency. Gate: G1 Document 6, 3.5 (iii); G2 not on file (the existing (iii) of
`light_signal_time` carries the frequency only with `h_P`); G3 GENERAL; G4 pass; G5 pass; G6 at the
derivation's strength; G7 needed for 3.5 (iii) on the derivation's premises; G8 one new general
proof; G9 PATHS_DERIVATION.md Q2. -/
theorem ray_frequency_from_crests (tP tQ : ℕ → ℝ) (Δ fP fQ : ℝ) (hfP : 0 < fP) (hfQ : 0 < fQ)
    (hQ : ∀ k, tQ k = tP k + Δ) :
    (∀ k, tQ (k + 1) - tQ k = tP (k + 1) - tP k) ∧
    ∀ k, tP (k + 1) - tP k ≠ 0 →
      (1 / (fQ * (tQ (k + 1) - tQ k))) / (1 / (fP * (tP (k + 1) - tP k))) = fP / fQ ∧
      fQ * (1 / (fQ * (tQ (k + 1) - tQ k))) = fP * (1 / (fP * (tP (k + 1) - tP k))) := by
  have ha : ∀ k, tQ (k + 1) - tQ k = tP (k + 1) - tP k := fun k => by rw [hQ, hQ]; ring
  refine ⟨ha, fun k hk => ?_⟩
  rw [ha k]
  constructor
  · field_simp
  · field_simp

end Proofs.General.FieldEquations

#print axioms Proofs.General.FieldEquations.light_signal_time

#print axioms Proofs.General.FieldEquations.ray_frequency_from_crests
