import Mathlib
import Proofs.General.DoesNotImply

/-!
# B1 · General/Curvature: the curvature of `−C²f²dt² + h`, for every clock rate and every rulers

Module `Proofs.General.Curvature` (LEAN-6A, Document 6, item B1 of the audit AUDIT-6-B, section 2.2
item 4, 3 December 2026). Imports Mathlib and `Proofs.General.DoesNotImply` (the metric
`arrangementMetric C f h = −C²f²dt² + h`, `placeOf`, `arrangementMetric_mem_class`), and through it
PROOF-1's coordinate formulas (`Proofs.ConservationDoesNotImplyEinstein`) and the class
`IsC3MetricOn` with its lemmas (`Proofs.BianchiGeneral`). No existing file is changed.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The author (3 December 2026): "Every lean proof must prove that it is general."

## The definition of curvature

The curvature is the mathematical definition of curvature on M3,1: mathematics, DEFINITION (the
author, msg_1223: the mathematical definition of curvature on M3,1; his words: "you can find the
curvature from our previous conversations. It's just the mathematical definition of curvature on
m3,1."). In this module it is `riemann`, with `christoffel`, `ricci` and `scalarCurv`
(ConservationDoesNotImplyEinstein.lean:73, :79, :85, :88), of the metric that the clock rate `f`
and the rulers `h` make. No other definition of curvature is used or introduced:

* `riemannLow` and `curvPlane` are components of `riemann` (its first index lowered; its value on
  a pair of vectors);
* the curvature of the rulers `h` alone is the same definition applied to the metric
  `arrangementMetric C 1 h` (the same rulers with the clock rate `1`), in its spatial components;
* `covHess` is the covariant second derivative of a function, built from `pd` and `christoffel`: a
  derivative, not a curvature;
* the project's variables are named as components of that one curvature: `C_n = R(e₀, n, e₀, n)`
  (`clock_curv`), and the curvature of the plane across `u` is `R(a, b, a, b)` for the
  orthonormal pair `a, b` across `u` (`space_curv_across`). For an orthonormal pair of distance
  vectors, `R(X, Y, X, Y)` is the curvature of their plane. For the pair `(e₀, n)`,
  `g(e₀, e₀) = −1`, so the curvature of the plane of `e₀` and `n`, normalised by
  `g(X,X)g(Y,Y) − g(X,Y)²`, is `−C_n`; the project's `C_n` is the component `R(e₀, n, e₀, n)`.

## The claims (B1)

* `still_metric_curvature`, the headline. For every arrangement of the class and every point whose
  place lies in the class's open set:
  `R_{0i0j} = C² f ∇_i∇_j f` (componentwise); `R⁰_{ijk} = 0` (so `R_{0ijk} = 0`); the spatial
  components `Rᵏ_{ilj}` are those of the rulers `h` alone; `R₀₀ = C² f Δ_h f` with
  `Δ_h f = h^{ab}∇_a∇_b f`; `R_{0i} = R_{i0} = 0`; `R_{ij} = Ric(h)_{ij} − (1/f)∇_i∇_j f`; the
  spatial block of the inverse metric is `h⁻¹`; the spatial Christoffel symbols are those of `h`;
  `Rᵏ_{ij0} = 0` (so, with the two antisymmetries `riemannLow_anti1` and `riemannLow_anti2`, every
  component of the Riemann tensor follows from the headline's); the time row of the inverse metric,
  `g⁰⁰ = −1/(C²f²)` and `g⁰ⁱ = gⁱ⁰ = 0`; and the scalar curvature `R = R(h) − (2/f) Δ_h f`. So the
  headline alone gives every component of the Riemann and Ricci tensors and the scalar curvature.
  The signs are those that the convention of `riemann` gives.
* `clock_curv`: `R(e₀, n, e₀, n) = (1/f) ∇_n∇_n f`, with `e₀ = (1/(C f), 0, 0, 0)` the time
  direction of unit length: the project's `C_n` for an `h`-unit `n`. `g(e₀, e₀) = −1`, so the
  curvature of the plane of `e₀` and `n`, normalised by `g(X,X)g(Y,Y) − g(X,Y)²`, is `−C_n`.
* `clock_curv_sum`, the sum the audit names: for every `h`-orthonormal triple
  `n₁, n₂, n₃`, `C_{n₁} + C_{n₂} + C_{n₃} = Δ_h f / f = R₀₀ / (C² f²)`.
* `space_curv_across`: for every `h`-orthonormal triple `u, a, b`, the curvature of the plane of
  `a` and `b` (across `u`) is `−G_h(u, u)`, with `G_h = Ric(h) − ½ R(h) h` the trace-reversed Ricci
  form of the rulers (a definition of geometry, used as mathematics).

Every other theorem of the module is a step inside these (G7: a lemma that serves a proof is a
step inside it).

## The class

`StillArrangement C f h V`: a constant `C ≠ 0`; an open set `V` of places; a clock rate `f`,
positive with three continuous derivatives on `V`; rulers `h`, symmetric and positive definite at
every place of `V`, with three continuous derivatives on `V`. Every clock rate and every rulers of
this kind, so every arrangement once results 6.1 and 6.3 give its `f` and `h`. No body, centre,
number of bodies, chosen clock, power, symmetry of the arrangement or region named by `L` is in a
hypothesis; there is no difference between inside and outside `L`. One time coordinate and three
distance coordinates: the specific case the author allows. The arrangement does not change in
time (the metric has no time dependence and no time–space part).

## Premises, with their labels

* `riemann`, `christoffel`, `ricci`, `scalarCurv`, `metricInv`, `pd`: mathematics, DEFINITION (the
  author, msg_1223: the mathematical definition of curvature on M3,1).
* `arrangementMetric`, `placeOf`: DEFINITION (DoesNotImply.lean).
* `covHess`, `riemannLow`, `curvPlane`, `pdS`, `blk`, `rulerChr`, `chrAt`, `formT`: DEFINITION
  (mathematics; derivatives, components, and steps).
* The class `StillArrangement`: hypotheses of mathematics on `f` and `h`.
* Mathlib (mathematics): calculus, the symmetry of second derivatives, the inverse of a matrix.
* No HINT, no UNTRACED and no OBSERVED premise. No statement of general relativity is a premise,
  and nothing is compared with it.

## What this module does not show

What the class leaves out, exactly (REV-9, section 3.4):

1. Arrangements that change in time: `f` and `h` depend on the place only. The metric made by the
   clock rate, the rulers and the shared time at every moment is not yet derived (STUB-AT-ONCE).
2. Metrics with a time–space part (`g_{0i} ≠ 0`): energy that moves while the clock rates stay the
   same (a body that turns, a steady current of energy) is outside `arrangementMetric`.
3. Places where `f` or `h` has fewer than three continuous derivatives. The definition of curvature
   needs two; the third is asked because the module calls `IsC3MetricOn` (through `metricClass`)
   in `pdS_hinv`, `ricci_s0` and `riemannLow_anti1`. Whether the class can ask two is not checked.
4. Places where `f ≤ 0` or `h` is not positive definite: outside every `V` of the class. The module
   names no such place.
5. The identity of `h^{ab}∇_a∇_b f` with `lapBeltrami` (below).
6. One time coordinate and three distance coordinates: the specific case the author allows.

Further:

* Which `f` and `h` an arrangement has: results 6.1 and 6.3 (which lengths the rulers give between
  places is BRIDGE_PROOF section 9, item 1; AUDIT-6-B, item 3 of section 4).
* `Δ_h f` is written here as `h^{ab}∇_a∇_b f`. Its identity with the divergence form `lapBeltrami`
  (CurvatureForm.lean:511) needs the derivative of `det h` and is not proved in this module.
* The reading of the curvature between two places through the integral of f · dr along a path: it
  is in `Proofs\General\CurvatureAlongPaths.lean`, which calls the componentwise
  `R_{0i0j} = C² f ∇_i∇_j f` proved here.
-/

open Filter Topology

namespace Proofs.General.Curvature

open Proofs.KnownFalse
open Proofs.BianchiGeneral
open Proofs.General.DoesNotImply
open Proofs.FieldEquations

/-! ## 1. Partial derivatives of functions of the place alone -/

/-- The partial derivative along the distance coordinate `k` of a function of the place. A
definition (mathematics). -/
noncomputable def pdS (k : Fin 3) (F : E3 → ℝ) (z : E3) : ℝ := fderiv ℝ F z (Pi.single k 1)

/-- `placeOf` as a continuous linear map. A definition. -/
noncomputable def placeL : X4 →L[ℝ] E3 :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i.succ

theorem placeOf_vecCons (t : ℝ) (z : E3) : placeOf (Matrix.vecCons t z) = z := by
  funext i
  simp [placeOf]

theorem vecCons_placeOf (x : X4) : Matrix.vecCons (x 0) (placeOf x) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [placeOf]

theorem differentiable_vecCons (t : ℝ) :
    Differentiable ℝ (fun z : E3 => (Matrix.vecCons t z : X4)) := by
  rw [differentiable_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Matrix.cons_val_zero]
    exact differentiable_const t
  · simp only [Matrix.cons_val_succ]
    exact differentiable_apply j

/-- The derivative of a function of the place, read on the coordinates of moments and places:
`∂(E ∘ placeOf) = ∂E ∘ placeOf`, with no hypothesis on `E` (where `E` has no derivative, neither
side has one). -/
theorem fderiv_static (E : E3 → ℝ) (x : X4) :
    fderiv ℝ (fun y => E (placeOf y)) x = (fderiv ℝ E (placeOf x)).comp placeL := by
  by_cases hE : DifferentiableAt ℝ E (placeOf x)
  · exact (hE.hasFDerivAt.comp x placeL.hasFDerivAt).fderiv
  · have hn : ¬ DifferentiableAt ℝ (fun y => E (placeOf y)) x := by
      intro hd
      apply hE
      have hd' : DifferentiableAt ℝ (fun y => E (placeOf y))
          (Matrix.vecCons (x 0) (placeOf x)) := by
        rw [vecCons_placeOf]
        exact hd
      have hc := hd'.comp (placeOf x) ((differentiable_vecCons (x 0)) (placeOf x))
      simpa [Function.comp_def, placeOf_vecCons] using hc
    rw [fderiv_zero_of_not_differentiableAt hE, fderiv_zero_of_not_differentiableAt hn]
    simp

theorem pd_static (E : E3 → ℝ) (x : X4) (μ : Fin 4) :
    pd μ (fun y => E (placeOf y)) x = fderiv ℝ E (placeOf x) (placeOf (Pi.single μ 1)) := by
  unfold pd
  rw [fderiv_static]
  rfl

/-- The derivative in time of a function of the place is zero. -/
theorem pd_static_zero (E : E3 → ℝ) (x : X4) : pd 0 (fun y => E (placeOf y)) x = 0 := by
  rw [pd_static]
  have : placeOf (Pi.single (0 : Fin 4) (1 : ℝ)) = 0 := by
    funext i
    simp [placeOf, Fin.succ_ne_zero]
  rw [this, map_zero]

/-- The derivative along the distance coordinate `k` of a function of the place. -/
theorem pd_static_succ (E : E3 → ℝ) (x : X4) (k : Fin 3) :
    pd k.succ (fun y => E (placeOf y)) x = pdS k E (placeOf x) := by
  rw [pd_static]
  have : placeOf (Pi.single k.succ (1 : ℝ)) = Pi.single k 1 := by
    funext i
    simp [placeOf, Pi.single_apply]
  rw [this]
  rfl

section PdS

variable {F G : E3 → ℝ} {z : E3}

theorem pdS_congr (hFG : F =ᶠ[𝓝 z] G) (k : Fin 3) : pdS k F z = pdS k G z := by
  unfold pdS
  rw [hFG.fderiv_eq]

theorem pdS_add (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) (k : Fin 3) :
    pdS k (fun w => F w + G w) z = pdS k F z + pdS k G z := by
  unfold pdS
  rw [fderiv_fun_add hF hG]
  rfl

theorem pdS_sub (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) (k : Fin 3) :
    pdS k (fun w => F w - G w) z = pdS k F z - pdS k G z := by
  unfold pdS
  rw [fderiv_fun_sub hF hG]
  rfl

theorem pdS_mul (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) (k : Fin 3) :
    pdS k (fun w => F w * G w) z = F z * pdS k G z + G z * pdS k F z := by
  unfold pdS
  rw [fderiv_fun_mul hF hG]
  rfl

theorem pdS_const_mul (hF : DifferentiableAt ℝ F z) (c : ℝ) (k : Fin 3) :
    pdS k (fun w => c * F w) z = c * pdS k F z := by
  unfold pdS
  rw [fderiv_const_mul hF]
  rfl

theorem pdS_neg (k : Fin 3) : pdS k (fun w => -F w) z = -pdS k F z := by
  unfold pdS
  rw [fderiv_fun_neg]
  rfl

theorem pdS_const (c : ℝ) (k : Fin 3) : pdS k (fun _ => c) z = 0 := by
  unfold pdS
  simp

theorem pdS_sum {ι : Type*} (s : Finset ι) {H : ι → E3 → ℝ}
    (hH : ∀ i ∈ s, DifferentiableAt ℝ (H i) z) (k : Fin 3) :
    pdS k (fun w => ∑ i ∈ s, H i w) z = ∑ i ∈ s, pdS k (H i) z := by
  unfold pdS
  rw [fderiv_fun_sum hH]
  simp

theorem pdS_inv (hF : DifferentiableAt ℝ F z) (h0 : F z ≠ 0) (k : Fin 3) :
    pdS k (fun w => (F w)⁻¹) z = -((F z ^ 2)⁻¹ * pdS k F z) := by
  have h1 := (hasDerivAt_inv h0).comp_hasFDerivAt z hF.hasFDerivAt
  have h2 : HasFDerivAt (fun w => (F w)⁻¹) ((-(F z ^ 2)⁻¹) • fderiv ℝ F z) z := h1
  unfold pdS
  rw [h2.fderiv]
  simp

end PdS

/-! ## 2. The metric of a still arrangement in blocks, its inverse and its Christoffel symbols -/

/-- A 4 × 4 matrix in blocks: `a` for time, `B` for the distance coordinates, zero between. A
definition. -/
def blk (a : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) : Mat := Matrix.of fun i j =>
  Fin.cases (motive := fun _ => ℝ) (Fin.cases (motive := fun _ => ℝ) a (fun _ => 0) j)
    (fun i' => Fin.cases (motive := fun _ => ℝ) 0 (fun j' => B i' j') j) i

@[simp] theorem blk_zero_zero (a : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) : blk a B 0 0 = a := rfl

@[simp] theorem blk_zero_succ (a : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    blk a B 0 j.succ = 0 := rfl

@[simp] theorem blk_succ_zero (a : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    blk a B i.succ 0 = 0 := rfl

@[simp] theorem blk_succ_succ (a : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    blk a B i.succ j.succ = B i j := rfl

theorem blk_mul (a a' : ℝ) (B B' : Matrix (Fin 3) (Fin 3) ℝ) :
    blk a B * blk a' B' = blk (a * a') (B * B') := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ (n := 3)]

theorem blk_one : blk 1 1 = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero]
  exact fun h0 => Fin.succ_ne_zero _ h0.symm

theorem blk_inv {a : ℝ} {B : Matrix (Fin 3) (Fin 3) ℝ} (ha : a ≠ 0) (hB : B.det ≠ 0) :
    (blk a B)⁻¹ = blk a⁻¹ B⁻¹ :=
  Matrix.inv_eq_right_inv (by
    rw [blk_mul, mul_inv_cancel₀ ha, Matrix.mul_nonsing_inv _ (Ne.isUnit hB), blk_one])

theorem arrangementMetric_eq_blk (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (y : X4) : arrangementMetric C f h y = blk (-(C ^ 2 * f (placeOf y) ^ 2)) (h (placeOf y)) :=
  rfl

/-- A step: the spatial Christoffel symbols written with the rulers `h` alone (the formula of
`christoffel`, read in the distance coordinates). -/
noncomputable def rulerChr (h : E3 → Matrix (Fin 3) (Fin 3) ℝ) (z : E3) (k i j : Fin 3) : ℝ :=
  (1 / 2) * ∑ l, (h z)⁻¹ k l *
    (pdS i (fun w => h w l j) z + pdS j (fun w => h w l i) z - pdS l (fun w => h w i j) z)

section Blocks

variable {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}

/-- The inverse metric in blocks: `−1/(C²f²)` for time and `h⁻¹` for the distance coordinates. -/
theorem metricInv_arrangement {y : X4} (hC : C ≠ 0) (hf0 : f (placeOf y) ≠ 0)
    (hdet : (h (placeOf y)).det ≠ 0) :
    metricInv (arrangementMetric C f h) y =
      blk (-(C ^ 2 * f (placeOf y) ^ 2))⁻¹ (h (placeOf y))⁻¹ := by
  unfold metricInv
  rw [arrangementMetric_eq_blk]
  exact blk_inv (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hC) (pow_ne_zero _ hf0))) hdet

theorem pd_time_g00 (y : X4) : pd 0 (fun w => -(C ^ 2 * f (placeOf w) ^ 2)) y = 0 :=
  pd_static_zero (fun z => -(C ^ 2 * f z ^ 2)) y

theorem pd_space_g00 (y : X4) (hfd : DifferentiableAt ℝ f (placeOf y)) (k : Fin 3) :
    pd k.succ (fun w => -(C ^ 2 * f (placeOf w) ^ 2)) y =
      -(C ^ 2 * (2 * f (placeOf y) * pdS k f (placeOf y))) := by
  have e := pd_static_succ (fun z => -(C ^ 2 * f z ^ 2)) y k
  have e2 : (fun z => -(C ^ 2 * f z ^ 2)) = fun z => -(C ^ 2 * (f z * f z)) := by
    funext z
    ring
  rw [e, e2, pdS_neg, pdS_const_mul (F := fun z => f z * f z) (hfd.mul hfd), pdS_mul hfd hfd]
  ring

theorem pd_time_h (y : X4) (i j : Fin 3) : pd 0 (fun w => h (placeOf w) i j) y = 0 :=
  pd_static_zero (fun z => h z i j) y

theorem pd_space_h (y : X4) (k i j : Fin 3) :
    pd k.succ (fun w => h (placeOf w) i j) y = pdS k (fun z => h z i j) (placeOf y) :=
  pd_static_succ (fun z => h z i j) y k

/-- **The Christoffel symbols of `−C²f²dt² + h`, in blocks**, at every point whose place has a
nonzero clock rate, an invertible `h`, and a clock rate with a derivative:
`Γ⁰₀₀ = 0`, `Γ⁰₀ⱼ = Γ⁰ⱼ₀ = ∂ⱼf/f`, `Γ⁰ᵢⱼ = 0`, `Γᵏ₀₀ = C² f hᵏˡ∂ₗf`, `Γᵏ₀ⱼ = Γᵏⱼ₀ = 0`, and the
spatial `Γᵏᵢⱼ` are those of `h` alone. -/
theorem christoffel_blocks (hC : C ≠ 0) (y : X4) (hf0 : f (placeOf y) ≠ 0)
    (hdet : (h (placeOf y)).det ≠ 0) (hfd : DifferentiableAt ℝ f (placeOf y)) :
    christoffel (arrangementMetric C f h) y 0 0 0 = 0 ∧
    (∀ j : Fin 3, christoffel (arrangementMetric C f h) y 0 0 j.succ =
      pdS j f (placeOf y) / f (placeOf y)) ∧
    (∀ i : Fin 3, christoffel (arrangementMetric C f h) y 0 i.succ 0 =
      pdS i f (placeOf y) / f (placeOf y)) ∧
    (∀ i j : Fin 3, christoffel (arrangementMetric C f h) y 0 i.succ j.succ = 0) ∧
    (∀ k : Fin 3, christoffel (arrangementMetric C f h) y k.succ 0 0 =
      C ^ 2 * f (placeOf y) * ∑ l, (h (placeOf y))⁻¹ k l * pdS l f (placeOf y)) ∧
    (∀ k j : Fin 3, christoffel (arrangementMetric C f h) y k.succ 0 j.succ = 0) ∧
    (∀ k i : Fin 3, christoffel (arrangementMetric C f h) y k.succ i.succ 0 = 0) ∧
    (∀ k i j : Fin 3, christoffel (arrangementMetric C f h) y k.succ i.succ j.succ =
      rulerChr h (placeOf y) k i j) := by
  have hinv := metricInv_arrangement (f := f) (h := h) (y := y) hC hf0 hdet
  have p00 := pd_time_g00 (C := C) (f := f) y
  have pS := pd_space_g00 (C := C) y hfd
  have h0 := pd_time_h (h := h) y
  have hS := pd_space_h (h := h) y
  have c0 := fun m => pd_const (0 : ℝ) y m
  have hC2 : C ^ 2 ≠ 0 := pow_ne_zero _ hC
  refine ⟨?_, fun j => ?_, fun i => ?_, fun i j => ?_, fun k => ?_, fun k j => ?_, fun k i => ?_,
    fun k i j => ?_⟩ <;>
    simp only [christoffel, hinv, Fin.sum_univ_succ (n := 3), blk_zero_zero, blk_zero_succ,
      blk_succ_zero, blk_succ_succ, arrangementMetric_zero_zero, arrangementMetric_zero_succ,
      arrangementMetric_succ_zero, arrangementMetric_succ_succ, p00, pS, h0, hS, c0, zero_mul,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add, sub_zero, zero_sub, sub_self]
  all_goals first
    | rfl
    | (simp only [neg_neg]
       rw [Finset.mul_sum, Finset.mul_sum]
       exact Finset.sum_congr rfl fun l _ => by ring)
    | (field_simp <;> ring)

end Blocks

/-! ## 3. The Christoffel symbols as functions of the place -/

/-- A step: the Christoffel symbols of `−C²f²dt² + h` at the place `z` (they do not depend on the
moment). -/
noncomputable def chrAt (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ) (z : E3)
    (a m n : Fin 4) : ℝ :=
  christoffel (arrangementMetric C f h) (Matrix.vecCons 0 z) a m n

theorem christoffel_static (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ) (y : X4)
    (a m n : Fin 4) :
    christoffel (arrangementMetric C f h) y a m n = chrAt C f h (placeOf y) a m n := by
  have hP : placeOf (Matrix.vecCons (0 : ℝ) (placeOf y)) = placeOf y := placeOf_vecCons _ _
  have hg : arrangementMetric C f h y = arrangementMetric C f h (Matrix.vecCons 0 (placeOf y)) := by
    rw [arrangementMetric_eq_blk, arrangementMetric_eq_blk, hP]
  have hpd : ∀ μ b c, pd μ (fun w => arrangementMetric C f h w b c) y =
      pd μ (fun w => arrangementMetric C f h w b c) (Matrix.vecCons 0 (placeOf y)) := by
    intro μ b c
    have e1 := pd_static (fun z => blk (-(C ^ 2 * f z ^ 2)) (h z) b c) y μ
    have e2 := pd_static (fun z => blk (-(C ^ 2 * f z ^ 2)) (h z) b c)
      (Matrix.vecCons 0 (placeOf y)) μ
    rw [hP] at e2
    exact e1.trans e2.symm
  unfold chrAt christoffel metricInv
  rw [hg]
  simp only [hpd]

theorem pd_chr_zero (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ) (x : X4)
    (a m n : Fin 4) : pd 0 (fun y => christoffel (arrangementMetric C f h) y a m n) x = 0 := by
  have e : (fun y => christoffel (arrangementMetric C f h) y a m n) =
      fun y => (fun z => chrAt C f h z a m n) (placeOf y) :=
    funext fun y => christoffel_static C f h y a m n
  rw [e]
  exact pd_static_zero (fun z => chrAt C f h z a m n) x

theorem pd_chr_succ (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ) (x : X4)
    (k : Fin 3) (a m n : Fin 4) :
    pd k.succ (fun y => christoffel (arrangementMetric C f h) y a m n) x =
      pdS k (fun z => chrAt C f h z a m n) (placeOf x) := by
  have e : (fun y => christoffel (arrangementMetric C f h) y a m n) =
      fun y => (fun z => chrAt C f h z a m n) (placeOf y) :=
    funext fun y => christoffel_static C f h y a m n
  rw [e]
  exact pd_static_succ (fun z => chrAt C f h z a m n) x k

/-- `R^ρ_{σμμ} = 0` (the definition; no hypothesis). -/
theorem riemann_diag (g : X4 → Mat) (x : X4) (ρ σ μ : Fin 4) : riemann g x ρ σ μ μ = 0 := by
  simp [riemann]

/-! ## 4. The class of B1: a still arrangement on an open set of places -/

/-- **The class of B1.** A constant `C ≠ 0`; an open set `V` of places; a clock rate `f`, positive
and with three continuous derivatives on `V`; rulers `h`, symmetric and positive definite at every
place of `V`, with three continuous derivatives on `V`. Nothing else: no body, centre, number of
bodies, symmetry of the arrangement or region named by `L`.
There is no difference between inside and outside L. What the class leaves out is listed in the module text ("What this module does not
show", items 1 to 6). -/
structure StillArrangement (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (V : Set E3) : Prop where
  hC : C ≠ 0
  isOpen : IsOpen V
  f_C3 : ContDiffOn ℝ 3 f V
  f_pos : ∀ y ∈ V, 0 < f y
  h_C3 : ∀ i j, ContDiffOn ℝ 3 (fun y => h y i j) V
  h_pos : ∀ y ∈ V, (h y).PosDef

theorem contDiffOn_det3 {U : Set E3} {M : E3 → Matrix (Fin 3) (Fin 3) ℝ} {n : WithTop ℕ∞}
    (hM : ∀ i j, ContDiffOn ℝ n (fun x => M x i j) U) :
    ContDiffOn ℝ n (fun x => (M x).det) U := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hM _ _)

theorem contDiffOn_adjugate3 {U : Set E3} {M : E3 → Matrix (Fin 3) (Fin 3) ℝ} {n : WithTop ℕ∞}
    (hM : ∀ i j, ContDiffOn ℝ n (fun x => M x i j) U) (i j : Fin 3) :
    ContDiffOn ℝ n (fun x => (M x).adjugate i j) U := by
  simp only [Matrix.adjugate_apply]
  apply contDiffOn_det3
  intro k l
  simp only [Matrix.updateRow_apply]
  by_cases hk : k = j
  · simp only [hk, ite_true]
    exact contDiffOn_const
  · simp only [hk, ite_false]
    exact hM k l

theorem contDiffOn_inv3 {U : Set E3} {M : E3 → Matrix (Fin 3) (Fin 3) ℝ} {n : WithTop ℕ∞}
    (hM : ∀ i j, ContDiffOn ℝ n (fun x => M x i j) U) (hdet : ∀ x ∈ U, (M x).det ≠ 0)
    (a b : Fin 3) : ContDiffOn ℝ n (fun x => (M x)⁻¹ a b) U := by
  have e : ∀ x, (M x)⁻¹ a b = ((M x).det)⁻¹ * (M x).adjugate a b := fun x => by
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  simp only [e]
  exact ((contDiffOn_det3 hM).inv hdet).mul (contDiffOn_adjugate3 hM a b)

/-- Second partial derivatives along the distance coordinates commute for a function with two
continuous derivatives at `z` (Mathlib's `ContDiffAt.isSymmSndFDerivAt`). -/
theorem pdS_pdS_comm {F : E3 → ℝ} {z : E3} (hF : ContDiffAt ℝ 2 F z) (i j : Fin 3) :
    pdS i (pdS j F) z = pdS j (pdS i F) z := by
  have hs := hF.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have key : ∀ a b : Fin 3,
      pdS a (pdS b F) z = fderiv ℝ (fderiv ℝ F) z (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    show fderiv ℝ (fun y => fderiv ℝ F y (Pi.single b 1)) z (Pi.single a 1) = _
    rw [fderiv_clm_apply (u := fun _ => (Pi.single b 1 : E3)) hd (differentiableAt_const _)]
    simp
  rw [key, key, hs]

namespace StillArrangement

variable {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ} {V : Set E3}
variable (D : StillArrangement C f h V)
include D

theorem f_ne {z : E3} (hz : z ∈ V) : f z ≠ 0 := (D.f_pos z hz).ne'

theorem det_ne {z : E3} (hz : z ∈ V) : (h z).det ≠ 0 := (D.h_pos z hz).det_pos.ne'

theorem h_symm {z : E3} (hz : z ∈ V) (i j : Fin 3) : h z i j = h z j i := by
  simpa using (D.h_pos z hz).isHermitian.apply j i

theorem diff_f {z : E3} (hz : z ∈ V) : DifferentiableAt ℝ f z :=
  (D.f_C3.contDiffAt (D.isOpen.mem_nhds hz)).differentiableAt (by norm_num)

theorem pdS_f_C2 (i : Fin 3) : ContDiffOn ℝ 2 (pdS i f) V := by
  show ContDiffOn ℝ 2 (fun w => fderiv ℝ f w (Pi.single i 1)) V
  exact (D.f_C3.fderiv_of_isOpen D.isOpen (by norm_num)).clm_apply contDiffOn_const

theorem diff_pdS_f {z : E3} (hz : z ∈ V) (i : Fin 3) : DifferentiableAt ℝ (pdS i f) z :=
  ((D.pdS_f_C2 i).contDiffAt (D.isOpen.mem_nhds hz)).differentiableAt (by norm_num)

theorem diff_hinv {z : E3} (hz : z ∈ V) (k l : Fin 3) :
    DifferentiableAt ℝ (fun w => (h w)⁻¹ k l) z :=
  ((contDiffOn_inv3 D.h_C3 (fun _ hw => D.det_ne hw) k l).contDiffAt
    (D.isOpen.mem_nhds hz)).differentiableAt (by norm_num)

theorem metricClass : IsC3MetricOn (placeOf ⁻¹' V) (arrangementMetric C f h) :=
  arrangementMetric_mem_class D.hC D.isOpen D.f_C3 (fun _ hy => D.f_ne hy) D.h_C3 D.h_pos

theorem chrAt_blocks {w : E3} (hw : w ∈ V) :
    chrAt C f h w 0 0 0 = 0 ∧
    (∀ j : Fin 3, chrAt C f h w 0 0 j.succ = pdS j f w / f w) ∧
    (∀ i : Fin 3, chrAt C f h w 0 i.succ 0 = pdS i f w / f w) ∧
    (∀ i j : Fin 3, chrAt C f h w 0 i.succ j.succ = 0) ∧
    (∀ k : Fin 3, chrAt C f h w k.succ 0 0 = C ^ 2 * f w * ∑ l, (h w)⁻¹ k l * pdS l f w) ∧
    (∀ k j : Fin 3, chrAt C f h w k.succ 0 j.succ = 0) ∧
    (∀ k i : Fin 3, chrAt C f h w k.succ i.succ 0 = 0) ∧
    (∀ k i j : Fin 3, chrAt C f h w k.succ i.succ j.succ = rulerChr h w k i j) := by
  have hy : placeOf (Matrix.vecCons (0 : ℝ) w) ∈ V := by rwa [placeOf_vecCons]
  have := christoffel_blocks D.hC _ (D.f_ne hy) (D.det_ne hy) (D.diff_f hy)
  simp only [placeOf_vecCons] at this
  exact this

theorem pdS_eqOn {F G : E3 → ℝ} {z : E3} (hz : z ∈ V) (hFG : ∀ w ∈ V, F w = G w) (k : Fin 3) :
    pdS k F z = pdS k G z :=
  pdS_congr (Filter.eventually_of_mem (D.isOpen.mem_nhds hz) hFG) k

theorem dchr_000 {z : E3} (hz : z ∈ V) (k : Fin 3) :
    pdS k (fun w => chrAt C f h w 0 0 0) z = 0 := by
  rw [D.pdS_eqOn hz (G := fun _ => 0) (fun w hw => (D.chrAt_blocks hw).1), pdS_const]

theorem dchr_0ss {z : E3} (hz : z ∈ V) (i j k : Fin 3) :
    pdS k (fun w => chrAt C f h w 0 i.succ j.succ) z = 0 := by
  rw [D.pdS_eqOn hz (G := fun _ => 0) (fun w hw => (D.chrAt_blocks hw).2.2.2.1 i j), pdS_const]

theorem dchr_s0s {z : E3} (hz : z ∈ V) (i j k : Fin 3) :
    pdS k (fun w => chrAt C f h w i.succ 0 j.succ) z = 0 := by
  rw [D.pdS_eqOn hz (G := fun _ => 0) (fun w hw => (D.chrAt_blocks hw).2.2.2.2.2.1 i j),
    pdS_const]

theorem dchr_ss0 {z : E3} (hz : z ∈ V) (i j k : Fin 3) :
    pdS k (fun w => chrAt C f h w i.succ j.succ 0) z = 0 := by
  rw [D.pdS_eqOn hz (G := fun _ => 0) (fun w hw => (D.chrAt_blocks hw).2.2.2.2.2.2.1 i j),
    pdS_const]

theorem dchr_00s {z : E3} (hz : z ∈ V) (i k : Fin 3) :
    pdS k (fun w => chrAt C f h w 0 0 i.succ) z =
      pdS i f z * -((f z ^ 2)⁻¹ * pdS k f z) + (f z)⁻¹ * pdS k (pdS i f) z := by
  rw [D.pdS_eqOn hz (G := fun w => pdS i f w * (f w)⁻¹)
    (fun w hw => by rw [(D.chrAt_blocks hw).2.1 i, div_eq_mul_inv])]
  rw [pdS_mul (G := fun w => (f w)⁻¹) (D.diff_pdS_f hz i) ((D.diff_f hz).inv (D.f_ne hz)),
    pdS_inv (D.diff_f hz) (D.f_ne hz)]

theorem dchr_0s0 {z : E3} (hz : z ∈ V) (i k : Fin 3) :
    pdS k (fun w => chrAt C f h w 0 i.succ 0) z =
      pdS i f z * -((f z ^ 2)⁻¹ * pdS k f z) + (f z)⁻¹ * pdS k (pdS i f) z := by
  rw [D.pdS_eqOn hz (G := fun w => pdS i f w * (f w)⁻¹)
    (fun w hw => by rw [(D.chrAt_blocks hw).2.2.1 i, div_eq_mul_inv])]
  rw [pdS_mul (G := fun w => (f w)⁻¹) (D.diff_pdS_f hz i) ((D.diff_f hz).inv (D.f_ne hz)),
    pdS_inv (D.diff_f hz) (D.f_ne hz)]

theorem dchr_s00 {z : E3} (hz : z ∈ V) (k c : Fin 3) :
    pdS c (fun w => chrAt C f h w k.succ 0 0) z =
      C ^ 2 * (f z * ∑ l, ((h z)⁻¹ k l * pdS c (pdS l f) z +
          pdS l f z * pdS c (fun w => (h w)⁻¹ k l) z) +
        (∑ l, (h z)⁻¹ k l * pdS l f z) * pdS c f z) := by
  rw [D.pdS_eqOn hz (G := fun w => C ^ 2 * (f w * ∑ l, (h w)⁻¹ k l * pdS l f w))
    (fun w hw => by rw [(D.chrAt_blocks hw).2.2.2.2.1 k, mul_assoc])]
  have hterm : ∀ l, DifferentiableAt ℝ (fun w => (h w)⁻¹ k l * pdS l f w) z :=
    fun l => (D.diff_hinv hz k l).mul (D.diff_pdS_f hz l)
  have hsum : DifferentiableAt ℝ (fun w => ∑ l, (h w)⁻¹ k l * pdS l f w) z :=
    DifferentiableAt.fun_sum fun l _ => hterm l
  rw [pdS_const_mul (F := fun w => f w * ∑ l, (h w)⁻¹ k l * pdS l f w) ((D.diff_f hz).mul hsum),
    pdS_mul (G := fun w => ∑ l, (h w)⁻¹ k l * pdS l f w) (D.diff_f hz) hsum,
    pdS_sum _ (fun l _ => hterm l)]
  rw [Finset.sum_congr rfl fun l _ =>
    pdS_mul (F := fun w => (h w)⁻¹ k l) (G := pdS l f) (D.diff_hinv hz k l) (D.diff_pdS_f hz l) c]

theorem dchr_sss {z : E3} (hz : z ∈ V) (k i j c : Fin 3) :
    pdS c (fun w => chrAt C f h w k.succ i.succ j.succ) z =
      pdS c (fun w => rulerChr h w k i j) z :=
  D.pdS_eqOn hz (fun w hw => (D.chrAt_blocks hw).2.2.2.2.2.2.2 k i j) c

end StillArrangement

/-! ## 5. The covariant second derivative -/

/-- **The covariant second derivative** of a function `F` for the metric `g` (mathematics,
DEFINITION): `∇_μ∇_ν F = ∂_μ∂_ν F − Γ^λ_{μν} ∂_λ F`, built from `pd` and `christoffel`. It is a
derivative of `F`, not a curvature. -/
noncomputable def covHess (g : X4 → Mat) (F : X4 → ℝ) (x : X4) (μ ν : Fin 4) : ℝ :=
  pd μ (fun y => pd ν F y) x - ∑ l, christoffel g x l μ ν * pd l F x

namespace StillArrangement

variable {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ} {V : Set E3}
variable (D : StillArrangement C f h V)
include D

/-- The derivative of the inverse rulers: `∂_c h^{kl} = −(Γᵏ_{ca} h^{al} + h^{ka} Γˡ_{ca})`, read
off the derivative of the inverse metric of the class (`IsC3MetricOn.dinv`). -/
theorem pdS_hinv {z : E3} (hz : z ∈ V) (c k l : Fin 3) :
    pdS c (fun w => (h w)⁻¹ k l) z =
      -(∑ a, rulerChr h z k c a * (h z)⁻¹ a l + ∑ a, (h z)⁻¹ k a * rulerChr h z l c a) := by
  have hxz : placeOf (Matrix.vecCons (0 : ℝ) z) = z := placeOf_vecCons 0 z
  have hx : placeOf (Matrix.vecCons (0 : ℝ) z) ∈ V := by rw [hxz]; exact hz
  have H := D.metricClass
  have e := congrArg (fun M => M k.succ l.succ) (H.dinv hx c.succ)
  have eL : mpd c.succ (metricInv (arrangementMetric C f h)) (Matrix.vecCons 0 z) k.succ l.succ =
      pdS c (fun w => (h w)⁻¹ k l) z := by
    have ev : (fun y => metricInv (arrangementMetric C f h) y k.succ l.succ) =ᶠ[𝓝 (Matrix.vecCons 0 z)]
        fun y => (fun w => (h w)⁻¹ k l) (placeOf y) := by
      filter_upwards [H.isOpen.mem_nhds hx] with y hy
      rw [metricInv_arrangement D.hC (D.f_ne hy) (D.det_ne hy), blk_succ_succ]
    simp only [mpd, Matrix.of_apply]
    rw [Proofs.GRConservation.pd_congr ev, pd_static_succ (fun w => (h w)⁻¹ k l) _ c, hxz]
  rw [eL] at e
  rw [e]
  obtain ⟨_, _, _, _, _, _, bss0, bsss⟩ :=
    christoffel_blocks D.hC _ (D.f_ne hx) (D.det_ne hx) (D.diff_f hx)
  rw [metricInv_arrangement D.hC (D.f_ne hx) (D.det_ne hx)]
  simp only [conn, Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Fin.sum_univ_succ (n := 3), blk_zero_succ, blk_succ_zero, blk_succ_succ, bss0,
    bsss, hxz, zero_mul, mul_zero, zero_add]

/-- The spatial Christoffel symbols are symmetric in their lower indices. -/
theorem rulerChr_symm {z : E3} (hz : z ∈ V) (k i j : Fin 3) :
    rulerChr h z k i j = rulerChr h z k j i := by
  have hs : ∀ c a b, pdS c (fun w => h w a b) z = pdS c (fun w => h w b a) z :=
    fun c a b => D.pdS_eqOn hz (fun w hw => D.h_symm hw a b) c
  unfold rulerChr
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hs l i j]
  ring

/-- The spatial components of the covariant second derivative of the clock rate:
`∇_a∇_b f = ∂_a∂_b f − Γᵐ_{ab} ∂_m f`, with the connection of the rulers `h` alone. -/
theorem covHess_spatial {x : X4} (hx : placeOf x ∈ V) (a b : Fin 3) :
    covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x a.succ b.succ =
      pdS a (pdS b f) (placeOf x) - ∑ m, rulerChr h (placeOf x) m a b * pdS m f (placeOf x) := by
  obtain ⟨_, _, _, b0ss, _, _, _, bsss⟩ :=
    christoffel_blocks D.hC x (D.f_ne hx) (D.det_ne hx) (D.diff_f hx)
  have e1 : (fun y => pd b.succ (fun y' => f (placeOf y')) y) = fun y => pdS b f (placeOf y) :=
    funext fun y => pd_static_succ f y b
  unfold covHess
  rw [e1, pd_static_succ (pdS b f) x a]
  simp only [Fin.sum_univ_succ (n := 3), b0ss, bsss, pd_static_zero f x, pd_static_succ f x,
    zero_mul, zero_add]

theorem covHess_symm {x : X4} (hx : placeOf x ∈ V) (a b : Fin 3) :
    covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x a.succ b.succ =
      covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x b.succ a.succ := by
  rw [D.covHess_spatial hx, D.covHess_spatial hx,
    pdS_pdS_comm ((D.f_C3.contDiffAt (D.isOpen.mem_nhds hx)).of_le (by norm_num)) a b]
  simp only [D.rulerChr_symm hx _ a b]

/-- `R⁰_{i0j} = −(1/f)(∂_j∂_i f − Γˡ_{ji} ∂_l f)`. -/
theorem riem_0s0s {x : X4} (hx : placeOf x ∈ V) (i j : Fin 3) :
    riemann (arrangementMetric C f h) x 0 i.succ 0 j.succ =
      -((f (placeOf x))⁻¹ * (pdS j (pdS i f) (placeOf x) -
        ∑ l, rulerChr h (placeOf x) l j i * pdS l f (placeOf x))) := by
  obtain ⟨b000, b00s, b0s0, b0ss, bs00, bs0s, bss0, bsss⟩ :=
    christoffel_blocks D.hC x (D.f_ne hx) (D.det_ne hx) (D.diff_f hx)
  have hf := D.f_ne hx
  simp only [riemann, pd_chr_zero, pd_chr_succ, D.dchr_00s hx, Fin.sum_univ_succ (n := 3), b000,
    b00s, b0s0, b0ss, bs00, bs0s, bss0, bsss, zero_mul, mul_zero, zero_add, add_zero, zero_sub,
    sub_zero]
  simp only [Fin.sum_univ_three]
  field_simp
  ring

/-- `R⁰_{ijk} = 0`. -/
theorem riem_0sss {x : X4} (hx : placeOf x ∈ V) (i j k : Fin 3) :
    riemann (arrangementMetric C f h) x 0 i.succ j.succ k.succ = 0 := by
  obtain ⟨b000, b00s, b0s0, b0ss, bs00, bs0s, bss0, bsss⟩ :=
    christoffel_blocks D.hC x (D.f_ne hx) (D.det_ne hx) (D.diff_f hx)
  simp only [riemann, pd_chr_succ, D.dchr_0ss hx, Fin.sum_univ_succ (n := 3), b0s0, b0ss, bss0,
    zero_mul, mul_zero, zero_add, add_zero, sub_self, Finset.sum_const_zero]

/-- The spatial components `Rᵏ_{ilj}` are written with the rulers `h` alone. -/
theorem riem_ssss {x : X4} (hx : placeOf x ∈ V) (k i l j : Fin 3) :
    riemann (arrangementMetric C f h) x k.succ i.succ l.succ j.succ =
      pdS l (fun w => rulerChr h w k j i) (placeOf x)
        - pdS j (fun w => rulerChr h w k l i) (placeOf x)
        + ∑ m, rulerChr h (placeOf x) k l m * rulerChr h (placeOf x) m j i
        - ∑ m, rulerChr h (placeOf x) k j m * rulerChr h (placeOf x) m l i := by
  obtain ⟨b000, b00s, b0s0, b0ss, bs00, bs0s, bss0, bsss⟩ :=
    christoffel_blocks D.hC x (D.f_ne hx) (D.det_ne hx) (D.diff_f hx)
  simp only [riemann, pd_chr_succ, D.dchr_sss hx, Fin.sum_univ_succ (n := 3), bss0, bsss,
    zero_mul, zero_add]

/-- `R₀₀ = C² f · h^{ab}(∂_a∂_b f − Γᵐ_{ab}∂_m f)`. -/
theorem ricci_00 {x : X4} (hx : placeOf x ∈ V) :
    ricci (arrangementMetric C f h) x 0 0 = C ^ 2 * f (placeOf x) * ∑ a, ∑ b,
      (h (placeOf x))⁻¹ a b * (pdS a (pdS b f) (placeOf x) -
        ∑ m, rulerChr h (placeOf x) m a b * pdS m f (placeOf x)) := by
  obtain ⟨b000, b00s, b0s0, b0ss, bs00, bs0s, bss0, bsss⟩ :=
    christoffel_blocks D.hC x (D.f_ne hx) (D.det_ne hx) (D.diff_f hx)
  have hf := D.f_ne hx
  unfold ricci
  rw [Fin.sum_univ_succ, riemann_diag, zero_add]
  simp only [riemann, pd_chr_zero, pd_chr_succ, D.dchr_s00 hx, D.pdS_hinv hx,
    Fin.sum_univ_succ (n := 3), b000, b00s, b0s0, b0ss, bs00, bs0s, bss0, bsss, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero]
  simp only [Fin.sum_univ_three]
  field_simp
  ring

/-- `R_{0i} = 0`. -/
theorem ricci_0s {x : X4} (hx : placeOf x ∈ V) (i : Fin 3) :
    ricci (arrangementMetric C f h) x 0 i.succ = 0 := by
  obtain ⟨b000, b00s, b0s0, b0ss, bs00, bs0s, bss0, bsss⟩ :=
    christoffel_blocks D.hC x (D.f_ne hx) (D.det_ne hx) (D.diff_f hx)
  unfold ricci
  simp only [riemann, pd_chr_zero, pd_chr_succ, D.dchr_000 hx, D.dchr_ss0 hx,
    Fin.sum_univ_succ (n := 3), b000, b00s, b0s0, b0ss, bs00, bs0s, bss0, bsss, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, sub_self, Finset.sum_const_zero]

theorem ricci_s0 {x : X4} (hx : placeOf x ∈ V) (i : Fin 3) :
    ricci (arrangementMetric C f h) x i.succ 0 = 0 :=
  (ricci_symm D.metricClass hx i.succ 0).trans (D.ricci_0s hx i)

theorem ricci_ss {x : X4} (hx : placeOf x ∈ V) (i j : Fin 3) :
    ricci (arrangementMetric C f h) x i.succ j.succ =
      riemann (arrangementMetric C f h) x 0 i.succ 0 j.succ +
        ∑ k : Fin 3, riemann (arrangementMetric C f h) x k.succ i.succ k.succ j.succ := by
  unfold ricci
  rw [Fin.sum_univ_succ]

/-- The same rulers with the clock rate `1` everywhere: the class holds. -/
theorem unitClock : StillArrangement C (fun _ => 1) h V :=
  ⟨D.hC, D.isOpen, contDiffOn_const, fun _ _ => one_pos, D.h_C3, D.h_pos⟩

/-- `Rᵏ_{ij0} = 0` (REV-9, R9-07; the same route as `riem_0sss`). With it and the two
antisymmetries `riemannLow_anti1`, `riemannLow_anti2`, every component of the Riemann tensor follows
from the headline's. -/
theorem riem_sss0 {x : X4} (hx : placeOf x ∈ V) (k i j : Fin 3) :
    riemann (arrangementMetric C f h) x k.succ i.succ j.succ 0 = 0 := by
  obtain ⟨b000, b00s, b0s0, b0ss, bs00, bs0s, bss0, bsss⟩ :=
    christoffel_blocks D.hC x (D.f_ne hx) (D.det_ne hx) (D.diff_f hx)
  simp only [riemann, pd_chr_zero, pd_chr_succ, D.dchr_s0s hx, Fin.sum_univ_succ (n := 3), bs0s,
    bss0, b0ss, bs00, zero_mul, mul_zero, add_zero, sub_self, Finset.sum_const_zero]

end StillArrangement

/-! ## 6. B1, the headline -/

/-- **B1. The curvature of `−C²f²dt² + h`, for every clock rate and every rulers.**

The curvature is the mathematical definition of curvature on M3,1 (mathematics, DEFINITION; the
author, 3 December 2026: "It's just the mathematical definition of curvature on m3,1"): `riemann`, with
`christoffel` and `ricci` (ConservationDoesNotImplyEinstein.lean:73, :79, :85), of the metric
`ĝ = arrangementMetric C f h` that the clock rate `f` and the rulers `h` make. No other definition of
curvature is used.

For every arrangement of the class `StillArrangement C f h V` (`C ≠ 0`; `V` open; `f > 0` and `h`
symmetric positive definite, both with three continuous derivatives on `V`) and every point `x`
whose place lies in `V`, with `F = f ∘ placeOf` and `ĝ₁ = arrangementMetric C 1 h` (the same rulers
with the clock rate `1`), for all distance indices `i, j, k, l`:

* `R_{0i0j} = C² f ∇_i∇_j f` (the time–time–space–space components, componentwise);
* `R⁰_{ijk} = 0`, so `R_{0ijk} = ĝ₀₀ R⁰_{ijk} = 0`;
* `Rᵏ_{ilj}` is the same as for `ĝ₁`: the spatial components are the curvature of the rulers `h`
  alone, `Riem(h)`;
* `R₀₀ = C² f Δ_h f`, with `Δ_h f = h^{ab} ∇_a∇_b f` (the inverse metric's spatial block is `h⁻¹`);
* `R_{0i} = R_{i0} = 0`;
* `R_{ij} = Ric(h)_{ij} − (1/f) ∇_i∇_j f`, with `Ric(h)_{ij}` the spatial Ricci components of `ĝ₁`;
* the inverse metric's spatial block is `h⁻¹`, and the spatial Christoffel symbols are those of `ĝ₁`
  (the connection of `h` alone), so `∇_i∇_j f` is the covariant second derivative of `f` on `h`;
* `Rᵏ_{ij0} = 0` (REV-9, R9-07): with the two antisymmetries `riemannLow_anti1` and
  `riemannLow_anti2`, every component of the Riemann tensor follows from the headline's;
* the time row of the inverse metric: `g⁰⁰ = −1/(C²f²)`, `g⁰ⁱ = gⁱ⁰ = 0` (REV-9, R9-08);
* the scalar curvature `R = R(h) − (2/f) h^{ab}∇_a∇_b f = R(h) − (2/f) Δ_h f`, with `R(h)` the
  scalar curvature (`scalarCurv`) of `ĝ₁` (REV-9, R9-08).

So the headline alone gives every component of the Ricci tensor and the scalar curvature, and with
`riemannLow_anti1`, `riemannLow_anti2` every component of the Riemann tensor, for every member.

Class: every clock rate and every rulers of the class, on every open set of places; no body, centre,
number of bodies, symmetry of the arrangement or region named by `L`.
There is no difference between inside and outside L.
One time coordinate and three distance coordinates (the specific case the author allows). What the class leaves out is listed in the module text (items 1 to 6): among
them arrangements that change in time, metrics with a time–space part, and places with fewer than
three continuous derivatives. Labels: `riemann`, `christoffel`, `ricci`, `scalarCurv`, `metricInv`,
`covHess`, `arrangementMetric`: mathematics, DEFINITION; the class: hypotheses of mathematics on `f`
and `h`. Which of Einstein's objects it tests: none; it is mathematics of the metric that the clock
rate and the rulers make, and no premise of general relativity is used. -/
theorem still_metric_curvature {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V) {x : X4} (hx : placeOf x ∈ V) (i j k l : Fin 3) :
    arrangementMetric C f h x 0 0 * riemann (arrangementMetric C f h) x 0 i.succ 0 j.succ =
        C ^ 2 * f (placeOf x) *
          covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x i.succ j.succ ∧
      riemann (arrangementMetric C f h) x 0 i.succ j.succ k.succ = 0 ∧
      riemann (arrangementMetric C f h) x k.succ i.succ l.succ j.succ =
        riemann (arrangementMetric C (fun _ => 1) h) x k.succ i.succ l.succ j.succ ∧
      ricci (arrangementMetric C f h) x 0 0 = C ^ 2 * f (placeOf x) *
        ∑ a : Fin 3, ∑ b : Fin 3, metricInv (arrangementMetric C f h) x a.succ b.succ *
          covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x a.succ b.succ ∧
      ricci (arrangementMetric C f h) x 0 i.succ = 0 ∧
      ricci (arrangementMetric C f h) x i.succ 0 = 0 ∧
      ricci (arrangementMetric C f h) x i.succ j.succ =
        ricci (arrangementMetric C (fun _ => 1) h) x i.succ j.succ -
          (f (placeOf x))⁻¹ *
            covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x i.succ j.succ ∧
      metricInv (arrangementMetric C f h) x i.succ j.succ = (h (placeOf x))⁻¹ i j ∧
      christoffel (arrangementMetric C f h) x k.succ i.succ j.succ =
        christoffel (arrangementMetric C (fun _ => 1) h) x k.succ i.succ j.succ ∧
      riemann (arrangementMetric C f h) x k.succ i.succ j.succ 0 = 0 ∧
      metricInv (arrangementMetric C f h) x 0 0 = -1 / (C ^ 2 * f (placeOf x) ^ 2) ∧
      metricInv (arrangementMetric C f h) x 0 i.succ = 0 ∧
      metricInv (arrangementMetric C f h) x i.succ 0 = 0 ∧
      scalarCurv (arrangementMetric C f h) x =
        scalarCurv (arrangementMetric C (fun _ => 1) h) x - 2 * (f (placeOf x))⁻¹ *
          ∑ a : Fin 3, ∑ b : Fin 3, (h (placeOf x))⁻¹ a b *
            covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x a.succ b.succ := by
  have D1 := D.unitClock
  have hf := D.f_ne hx
  have hC := D.hC
  have hconst : ∀ m : Fin 3, pdS m (fun _ : E3 => (1 : ℝ)) = fun _ => 0 :=
    fun m => funext fun _ => pdS_const 1 m
  have hinv := metricInv_arrangement (C := C) (f := f) (h := h) (y := x) hC hf (D.det_ne hx)
  have hinv1 := metricInv_arrangement (C := C) (f := fun _ => 1) (h := h) (y := x) hC
    one_ne_zero (D.det_ne hx)
  -- the components, for all distance indices
  have hmi : ∀ a b : Fin 3, metricInv (arrangementMetric C f h) x a.succ b.succ =
      (h (placeOf x))⁻¹ a b := fun a b => by rw [hinv, blk_succ_succ]
  have hR00 : ricci (arrangementMetric C f h) x 0 0 = C ^ 2 * f (placeOf x) *
      ∑ a : Fin 3, ∑ b : Fin 3, metricInv (arrangementMetric C f h) x a.succ b.succ *
        covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x a.succ b.succ := by
    rw [D.ricci_00 hx]
    refine congrArg (fun t => C ^ 2 * f (placeOf x) * t) ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hmi, D.covHess_spatial hx]
  have hRss : ∀ i j : Fin 3, ricci (arrangementMetric C f h) x i.succ j.succ =
      ricci (arrangementMetric C (fun _ => 1) h) x i.succ j.succ -
        (f (placeOf x))⁻¹ *
          covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x i.succ j.succ := by
    intro i j
    rw [D.ricci_ss hx, D1.ricci_ss hx, D.riem_0s0s hx, D1.riem_0s0s hx, D.covHess_symm hx i j,
      D.covHess_spatial hx j i]
    simp only [D.riem_ssss hx, D1.riem_ssss hx, hconst, pdS_const, mul_zero, Finset.sum_const_zero,
      sub_zero]
    ring
  -- the scalar curvature (REV-9, R9-08)
  have hscal : scalarCurv (arrangementMetric C f h) x =
      scalarCurv (arrangementMetric C (fun _ => 1) h) x - 2 * (f (placeOf x))⁻¹ *
        ∑ a : Fin 3, ∑ b : Fin 3, (h (placeOf x))⁻¹ a b *
          covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x a.succ b.succ := by
    have h00 : ricci (arrangementMetric C f h) x 0 0 = C ^ 2 * f (placeOf x) *
        ∑ a : Fin 3, ∑ b : Fin 3, (h (placeOf x))⁻¹ a b *
          covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x a.succ b.succ := by
      rw [hR00]
      simp only [hmi]
    have h001 : ricci (arrangementMetric C (fun _ => 1) h) x 0 0 = 0 := by
      rw [D1.ricci_00 hx]
      simp only [hconst, pdS_const, mul_zero, Finset.sum_const_zero, sub_zero]
    unfold scalarCurv
    rw [hinv, hinv1]
    simp only [Fin.sum_univ_succ (n := 3), blk_zero_zero, blk_zero_succ, blk_succ_zero,
      blk_succ_succ, Finset.sum_const_zero, add_zero, zero_add, h00, h001, hRss,
      D.ricci_0s hx, D.ricci_s0 hx, D1.ricci_0s hx, D1.ricci_s0 hx, mul_zero]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have e : ∀ a b : Fin 3, (h (placeOf x))⁻¹ a b * ((f (placeOf x))⁻¹ *
        covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x a.succ b.succ) =
        (f (placeOf x))⁻¹ * ((h (placeOf x))⁻¹ a b *
        covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x a.succ b.succ) :=
      fun a b => by ring
    have e2 : ∀ a b : Fin 3, (-(C ^ 2 * f (placeOf x) ^ 2))⁻¹ * (C ^ 2 * f (placeOf x) *
        ((h (placeOf x))⁻¹ a b *
          covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x a.succ b.succ)) =
        -((f (placeOf x))⁻¹ * ((h (placeOf x))⁻¹ a b *
          covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x a.succ b.succ)) :=
      fun a b => by field_simp
    have e3 : ∀ a b : Fin 3, 2 * (f (placeOf x))⁻¹ * ((h (placeOf x))⁻¹ a b *
          covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x a.succ b.succ) =
        (f (placeOf x))⁻¹ * ((h (placeOf x))⁻¹ a b *
          covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x a.succ b.succ) +
        (f (placeOf x))⁻¹ * ((h (placeOf x))⁻¹ a b *
          covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x a.succ b.succ) :=
      fun a b => by ring
    simp only [e, e2, e3, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    ring
  refine ⟨?_, D.riem_0sss hx i j k, ?_, hR00, D.ricci_0s hx i, D.ricci_s0 hx i, hRss i j, hmi i j,
    ?_, D.riem_sss0 hx k i j, ?_, ?_, ?_, hscal⟩
  · rw [D.riem_0s0s hx, arrangementMetric_zero_zero, D.covHess_symm hx i j,
      D.covHess_spatial hx j i]
    field_simp
  · rw [D.riem_ssss hx, D1.riem_ssss hx]
  · rw [(christoffel_blocks D.hC x hf (D.det_ne hx) (D.diff_f hx)).2.2.2.2.2.2.2 k i j,
      (christoffel_blocks D1.hC x (D1.f_ne hx) (D1.det_ne hx) (D1.diff_f hx)).2.2.2.2.2.2.2 k i j]
  · rw [hinv, blk_zero_zero, ← neg_inv, neg_div, one_div]
  · rw [hinv, blk_zero_succ]
  · rw [hinv, blk_succ_zero]

/-! ## 7. The project's variables, as components of the one curvature -/

/-- The Riemann tensor with its first index lowered, `R_{abcd} = g_{aρ} R^ρ_{bcd}`: components of
`riemann` (not another curvature). -/
noncomputable def riemannLow (g : X4 → Mat) (x : X4) (a b c d : Fin 4) : ℝ :=
  ∑ ρ, g x a ρ * riemann g x ρ b c d

/-- The component `R(X, Y, X, Y)` of `riemann` on the vectors `X` and `Y`; for an orthonormal pair
of distance vectors it is the curvature of their plane (a component of the one curvature, not
another curvature). For a pair with the time direction `e₀`, `g(e₀, e₀) = −1`, and the curvature of
the plane, normalised by `g(X,X)g(Y,Y) − g(X,Y)²`, is minus this component (see `clock_curv`). -/
noncomputable def curvPlane (g : X4 → Mat) (x : X4) (X Y : X4) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, riemannLow g x a b c d * X a * Y b * X c * Y d

/-- An `h`-orthonormal frame gives `h⁻¹`: if `nₐ · h · n_b = δₐ_b` for all `a, b`, then
`Σₐ nₐⁱ nₐʲ = (h⁻¹)ⁱʲ`. Mathematics. -/
theorem frame_sum (H : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → E3)
    (hon : ∀ a b, ∑ i, ∑ j, n a i * H i j * n b j = if a = b then 1 else 0) (i j : Fin 3) :
    ∑ a, n a i * n a j = H⁻¹ i j := by
  set N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i a => n a i with hN
  have h1 : N.transpose * H * N = 1 := by
    ext a b
    rw [Matrix.one_apply, ← hon a b]
    simp only [hN, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h2 : N * (N.transpose * H) = 1 := by
    rw [mul_eq_one_comm]
    exact h1
  have h3 : H⁻¹ = N * N.transpose :=
    Matrix.inv_eq_left_inv (by rw [Matrix.mul_assoc]; exact h2)
  rw [h3]
  simp [hN, Matrix.mul_apply]

namespace StillArrangement

variable {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ} {V : Set E3}
variable (D : StillArrangement C f h V)
include D

/-- **`C_n` is a component of the curvature.** With `e₀` the time direction of unit length,
`e₀ = (1/(C f), 0, 0, 0)`, and any distance vector `n`: `R(e₀, n, e₀, n) = (1/f) ∇_n∇_n f`, the
project's `C_n` for an `h`-unit `n`. `g(e₀, e₀) = −1`, so the curvature of the plane of `e₀` and
`n`, normalised by `g(X,X)g(Y,Y) − g(X,Y)²`, is `−C_n`; the project's `C_n` is the component
`R(e₀, n, e₀, n)`. -/
theorem clock_curv {x : X4} (hx : placeOf x ∈ V) (n : E3) :
    curvPlane (arrangementMetric C f h) x (Pi.single 0 (C * f (placeOf x))⁻¹)
        (Matrix.vecCons 0 n) =
      (f (placeOf x))⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, n i * n j *
        covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x i.succ j.succ := by
  have hf := D.f_ne hx
  have hC := D.hC
  have hR : ∀ i j : Fin 3, riemannLow (arrangementMetric C f h) x 0 i.succ 0 j.succ =
      C ^ 2 * f (placeOf x) *
        covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x i.succ j.succ := by
    intro i j
    rw [← (still_metric_curvature D hx i j i i).1]
    simp only [riemannLow, Fin.sum_univ_succ (n := 3), arrangementMetric_zero_succ, zero_mul,
      Finset.sum_const_zero, add_zero]
  simp only [curvPlane, Fin.sum_univ_succ (n := 3), Pi.single_apply, Fin.succ_ne_zero,
    ite_false, ite_true, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, hR]
  simp only [Fin.sum_univ_three]
  field_simp

/-- **The sum the audit names: `C_{n₁} + C_{n₂} + C_{n₃} = Δ_h f / f`** for every `h`-orthonormal
triple `n₁, n₂, n₃` at the place of `x`, each `C_n = R(e₀, n, e₀, n)` a component of the curvature;
and the sum is `R₀₀ / (C² f²)`. -/
theorem clock_curv_sum {x : X4} (hx : placeOf x ∈ V) (n : Fin 3 → E3)
    (hon : ∀ a b, ∑ i, ∑ j, n a i * h (placeOf x) i j * n b j = if a = b then 1 else 0) :
    ∑ a, curvPlane (arrangementMetric C f h) x (Pi.single 0 (C * f (placeOf x))⁻¹)
        (Matrix.vecCons 0 (n a)) =
      (f (placeOf x))⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3,
        metricInv (arrangementMetric C f h) x i.succ j.succ *
          covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x i.succ j.succ ∧
    ∑ a, curvPlane (arrangementMetric C f h) x (Pi.single 0 (C * f (placeOf x))⁻¹)
        (Matrix.vecCons 0 (n a)) =
      ricci (arrangementMetric C f h) x 0 0 / (C ^ 2 * f (placeOf x) ^ 2) := by
  have hf := D.f_ne hx
  have hC := D.hC
  have hsum : ∑ a, curvPlane (arrangementMetric C f h) x (Pi.single 0 (C * f (placeOf x))⁻¹)
        (Matrix.vecCons 0 (n a)) =
      (f (placeOf x))⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3,
        metricInv (arrangementMetric C f h) x i.succ j.succ *
          covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x i.succ j.succ := by
    simp only [D.clock_curv hx, ← Finset.mul_sum]
    refine congrArg (fun t => (f (placeOf x))⁻¹ * t) ?_
    have e : ∀ i j : Fin 3, metricInv (arrangementMetric C f h) x i.succ j.succ =
        ∑ a, n a i * n a j := by
      intro i j
      rw [metricInv_arrangement D.hC hf (D.det_ne hx), blk_succ_succ,
        frame_sum (h (placeOf x)) n hon i j]
    simp only [e, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  refine ⟨hsum, ?_⟩
  rw [hsum, (still_metric_curvature D hx 0 0 0 0).2.2.2.1]
  field_simp

end StillArrangement

/-! ## 8. The curvature of the plane across a direction -/

/-- `R_{abcd} = −R_{bacd}` for every metric of the class (from `IsC3MetricOn.lowered_curv`). -/
theorem riemannLow_anti1 {U : Set X4} {g : X4 → Mat} (H : IsC3MetricOn U g) {x : X4}
    (hx : x ∈ U) (a b c d : Fin 4) : riemannLow g x a b c d = -riemannLow g x b a c d := by
  have e := congrArg (fun M => M a b) (H.lowered_curv hx c d)
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, curv, Matrix.of_apply,
    Matrix.zero_apply] at e
  have e2 : ∑ ρ, riemann g x ρ a c d * g x ρ b = ∑ ρ, g x b ρ * riemann g x ρ a c d :=
    Finset.sum_congr rfl fun ρ _ => by rw [H.g_apply_symm hx ρ b]; ring
  unfold riemannLow
  linarith

/-- `R_{abcd} = −R_{abdc}` (the definition; no hypothesis). -/
theorem riemannLow_anti2 (g : X4 → Mat) (x : X4) (a b c d : Fin 4) :
    riemannLow g x a b c d = -riemannLow g x a b d c := by
  unfold riemannLow riemann
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ρ _ => by ring

/-- A step: a form of four distance vectors, `T(X, Y, Z, W) = R_{pikj} Xᵖ Yⁱ Zᵏ Wʲ`. -/
noncomputable def formT (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (X Y Z W : E3) : ℝ :=
  ∑ p, ∑ i, ∑ k, ∑ j, R p i k j * X p * Y i * Z k * W j

theorem formT_swap12 (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (X Y Z W : E3) :
    formT R Y X Z W = formT (fun p i k j => R i p k j) X Y Z W := by
  unfold formT
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem formT_swap34 (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (X Y Z W : E3) :
    formT R X Y W Z = formT (fun p i k j => R p i j k) X Y Z W := by
  unfold formT
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem formT_neg (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (X Y Z W : E3) :
    formT (fun p i k j => -R p i k j) X Y Z W = -formT R X Y Z W := by
  unfold formT
  simp only [neg_mul, Finset.sum_neg_distrib]

/-- A step (mathematics): with `h⁻¹ = Σₘ eₘ eₘ`, the contraction `Yⁱ Wʲ (h⁻¹)ᵏᵖ R_{pikj}` is
`Σₘ T(eₘ, Y, eₘ, W)`. -/
theorem formT_contract (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (e : Fin 3 → E3) (Y W : E3) :
    ∑ i, ∑ j, Y i * W j * ∑ k, ∑ p, (∑ m, e m k * e m p) * R p i k j =
      ∑ m, formT R (e m) Y (e m) W := by
  simp only [formT, Fin.sum_univ_three]
  ring

/-- A step (mathematics): a symmetric form is the same read either way. -/
theorem bilin_symm (H : Matrix (Fin 3) (Fin 3) ℝ) (hH : ∀ i j, H i j = H j i) (X Y : E3) :
    ∑ i, ∑ j, X i * H i j * Y j = ∑ i, ∑ j, Y i * H i j * X j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hH j i]; ring

namespace StillArrangement

variable {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ} {V : Set E3}
variable (D : StillArrangement C f h V)
include D

/-- A step: the spatial components raised and lowered with `h`. -/
theorem riemann_raise {x : X4} (hx : placeOf x ∈ V) (k b c d : Fin 3) :
    riemann (arrangementMetric C f h) x k.succ b.succ c.succ d.succ =
      ∑ p, (h (placeOf x))⁻¹ k p *
        riemannLow (arrangementMetric C f h) x p.succ b.succ c.succ d.succ := by
  have hlow : ∀ p, riemannLow (arrangementMetric C f h) x p.succ b.succ c.succ d.succ =
      ∑ q, h (placeOf x) p q * riemann (arrangementMetric C f h) x q.succ b.succ c.succ d.succ := by
    intro p
    simp only [riemannLow, Fin.sum_univ_succ (n := 3), arrangementMetric_succ_zero, zero_mul,
      zero_add, arrangementMetric_succ_succ]
  have hinvh : (h (placeOf x))⁻¹ * h (placeOf x) = 1 :=
    Matrix.nonsing_inv_mul _ (Ne.isUnit (D.det_ne hx))
  simp only [hlow, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ q, ∑ p, (h (placeOf x))⁻¹ k p * (h (placeOf x) p q *
      riemann (arrangementMetric C f h) x q.succ b.succ c.succ d.succ) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) k q *
        riemann (arrangementMetric C f h) x q.succ b.succ c.succ d.succ := by
    intro q
    rw [← hinvh, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [e, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- **`K` across `u` is a component of the curvature: `K(plane across u) = −G_h(u, u)`.** For
every `h`-orthonormal triple `u, a, b` at the place of `x`: the component `R(a, b, a, b)` of the
curvature of `−C²f²dt² + h` (the curvature of the plane of `a` and `b`, across `u`) is minus the
`(u, u)` component of the trace-reversed Ricci form of the rulers,
`G_h(u, u) = uⁱuʲ(Ric(h)_{ij} − ½ R(h) h_{ij})`, with `Ric(h)` and `R(h)` the spatial Ricci components
and the scalar curvature (`ricci`, `scalarCurv`) of `arrangementMetric C 1 h`. -/
theorem space_curv_across {x : X4} (hx : placeOf x ∈ V) (u a b : E3)
    (huu : ∑ i, ∑ j, u i * h (placeOf x) i j * u j = 1)
    (haa : ∑ i, ∑ j, a i * h (placeOf x) i j * a j = 1)
    (hbb : ∑ i, ∑ j, b i * h (placeOf x) i j * b j = 1)
    (hua : ∑ i, ∑ j, u i * h (placeOf x) i j * a j = 0)
    (hub : ∑ i, ∑ j, u i * h (placeOf x) i j * b j = 0)
    (hab : ∑ i, ∑ j, a i * h (placeOf x) i j * b j = 0) :
    curvPlane (arrangementMetric C f h) x (Matrix.vecCons 0 a) (Matrix.vecCons 0 b) =
      -∑ i : Fin 3, ∑ j : Fin 3, u i * u j *
        (ricci (arrangementMetric C (fun _ => 1) h) x i.succ j.succ -
          (1 / 2) * scalarCurv (arrangementMetric C (fun _ => 1) h) x * h (placeOf x) i j) := by
  have D1 := D.unitClock
  have hC := D.hC
  set z := placeOf x with hz
  set R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ :=
    fun p i k j => riemannLow (arrangementMetric C f h) x p.succ i.succ k.succ j.succ with hRdef
  have hA1 : ∀ p i k j, R p i k j = -R i p k j := fun p i k j =>
    riemannLow_anti1 D.metricClass hx _ _ _ _
  have hA2 : ∀ p i k j, R p i k j = -R p i j k := fun p i k j => riemannLow_anti2 _ _ _ _ _ _
  have hT1 : ∀ X Y Z W, formT R Y X Z W = -formT R X Y Z W := by
    intro X Y Z W
    rw [formT_swap12]
    have e : (fun p i k j => R i p k j) = fun p i k j => -R p i k j :=
      funext fun p => funext fun i => funext fun k => funext fun j => by rw [hA1 i p k j]
    rw [e, formT_neg]
  have hT2 : ∀ X Y Z W, formT R X Y W Z = -formT R X Y Z W := by
    intro X Y Z W
    rw [formT_swap34]
    have e : (fun p i k j => R p i j k) = fun p i k j => -R p i k j :=
      funext fun p => funext fun i => funext fun k => funext fun j => by rw [hA2 p i j k]
    rw [e, formT_neg]
  have hself : ∀ X Z W, formT R X X Z W = 0 := fun X Z W => by
    have := hT1 X X Z W
    linarith
  have hpair : ∀ X Y, formT R Y X Y X = formT R X Y X Y := fun X Y => by
    rw [hT1, hT2, neg_neg]
  -- the curvature of the plane of `a` and `b`
  have hK : curvPlane (arrangementMetric C f h) x (Matrix.vecCons 0 a) (Matrix.vecCons 0 b) =
      formT R a b a b := by
    simp only [curvPlane, formT, hRdef, Fin.sum_univ_succ (n := 3), Matrix.cons_val_zero,
      Matrix.cons_val_succ, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  -- the orthonormal frame gives `h⁻¹`
  set e : Fin 3 → E3 := ![u, a, b] with he
  have hsym : ∀ i j, h z i j = h z j i := D.h_symm hx
  have hon : ∀ m m', ∑ i, ∑ j, e m i * h z i j * e m' j = if m = m' then 1 else 0 := by
    have hau := (bilin_symm (h z) hsym u a).symm.trans hua
    have hbu := (bilin_symm (h z) hsym u b).symm.trans hub
    have hba := (bilin_symm (h z) hsym a b).symm.trans hab
    intro m m'
    fin_cases m <;> fin_cases m' <;> simp [he, huu, haa, hbb, hua, hub, hab, hau, hbu, hba]
  have hinv : ∀ k p, (h z)⁻¹ k p = ∑ m, e m k * e m p := fun k p =>
    (frame_sum (h z) e hon k p).symm
  -- the spatial Ricci components of the rulers
  have hconst : ∀ m : Fin 3, pdS m (fun _ : E3 => (1 : ℝ)) = fun _ => 0 :=
    fun m => funext fun _ => pdS_const 1 m
  have hric : ∀ i j, ricci (arrangementMetric C (fun _ => 1) h) x i.succ j.succ =
      ∑ k, ∑ p, (∑ m, e m k * e m p) * R p i k j := by
    intro i j
    rw [D1.ricci_ss hx, D1.riem_0s0s hx]
    simp only [hconst, pdS_const, mul_zero, Finset.sum_const_zero, sub_zero, neg_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← (still_metric_curvature D hx i j k k).2.2.1, D.riemann_raise hx]
    exact Finset.sum_congr rfl fun p _ => by rw [hinv k p]
  have hric00 : ricci (arrangementMetric C (fun _ => 1) h) x 0 0 = 0 := by
    rw [D1.ricci_00 hx]
    simp only [hconst, pdS_const, mul_zero, Finset.sum_const_zero, sub_zero]
  have hscal : scalarCurv (arrangementMetric C (fun _ => 1) h) x =
      ∑ i : Fin 3, ∑ j : Fin 3, (h z)⁻¹ i j *
        ricci (arrangementMetric C (fun _ => 1) h) x i.succ j.succ := by
    unfold scalarCurv
    rw [metricInv_arrangement D1.hC (D1.f_ne hx) (D1.det_ne hx)]
    simp only [Fin.sum_univ_succ (n := 3), blk_zero_zero, blk_zero_succ, blk_succ_zero,
      blk_succ_succ, hric00, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rfl
  -- the `(u, u)` component
  have hGu : ∑ i : Fin 3, ∑ j : Fin 3, u i * u j *
      (ricci (arrangementMetric C (fun _ => 1) h) x i.succ j.succ -
        (1 / 2) * scalarCurv (arrangementMetric C (fun _ => 1) h) x * h z i j) =
      ∑ m, formT R (e m) u (e m) u -
        (1 / 2) * ∑ m', ∑ m, formT R (e m) (e m') (e m) (e m') := by
    have hRic : ∑ i : Fin 3, ∑ j : Fin 3, u i * u j *
        ricci (arrangementMetric C (fun _ => 1) h) x i.succ j.succ =
        ∑ m, formT R (e m) u (e m) u := by
      simp only [hric]
      exact formT_contract R e u u
    have hS : scalarCurv (arrangementMetric C (fun _ => 1) h) x =
        ∑ m', ∑ m, formT R (e m) (e m') (e m) (e m') := by
      rw [hscal]
      calc ∑ i : Fin 3, ∑ j : Fin 3, (h z)⁻¹ i j *
            ricci (arrangementMetric C (fun _ => 1) h) x i.succ j.succ
          = ∑ i : Fin 3, ∑ j : Fin 3, ∑ m', e m' i * e m' j *
            ricci (arrangementMetric C (fun _ => 1) h) x i.succ j.succ := by
            simp only [hinv, Finset.sum_mul]
        _ = ∑ i : Fin 3, ∑ m', ∑ j : Fin 3, e m' i * e m' j *
            ricci (arrangementMetric C (fun _ => 1) h) x i.succ j.succ :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ m', ∑ i : Fin 3, ∑ j : Fin 3, e m' i * e m' j *
            ricci (arrangementMetric C (fun _ => 1) h) x i.succ j.succ := Finset.sum_comm
        _ = ∑ m', ∑ m, formT R (e m) (e m') (e m) (e m') := by
            refine Finset.sum_congr rfl fun m' _ => ?_
            rw [← formT_contract R e (e m') (e m')]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hric i j]
    have hu1 : ∑ i : Fin 3, ∑ j : Fin 3, u i * u j * h z i j = 1 := by
      rw [← huu]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    calc ∑ i : Fin 3, ∑ j : Fin 3, u i * u j *
          (ricci (arrangementMetric C (fun _ => 1) h) x i.succ j.succ -
            (1 / 2) * scalarCurv (arrangementMetric C (fun _ => 1) h) x * h z i j)
        = ∑ i : Fin 3, ∑ j : Fin 3, u i * u j *
            ricci (arrangementMetric C (fun _ => 1) h) x i.succ j.succ -
          (1 / 2) * scalarCurv (arrangementMetric C (fun _ => 1) h) x *
            ∑ i : Fin 3, ∑ j : Fin 3, u i * u j * h z i j := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ m, formT R (e m) u (e m) u -
            (1 / 2) * ∑ m', ∑ m, formT R (e m) (e m') (e m) (e m') := by
          rw [hRic, hS, hu1, mul_one]
  rw [hK, hGu]
  simp only [Fin.sum_univ_three, he, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h1 := hself u u u
  have h2 := hself a a a
  have h3 := hself b b b
  have h4 := hpair a u
  have h5 := hpair b u
  have h6 := hpair b a
  linarith

end StillArrangement

end Proofs.General.Curvature

/-! ## The axioms of every theorem -/

#print axioms Proofs.General.Curvature.placeOf_vecCons
#print axioms Proofs.General.Curvature.vecCons_placeOf
#print axioms Proofs.General.Curvature.differentiable_vecCons
#print axioms Proofs.General.Curvature.fderiv_static
#print axioms Proofs.General.Curvature.pd_static
#print axioms Proofs.General.Curvature.pd_static_zero
#print axioms Proofs.General.Curvature.pd_static_succ
#print axioms Proofs.General.Curvature.pdS_congr
#print axioms Proofs.General.Curvature.pdS_add
#print axioms Proofs.General.Curvature.pdS_sub
#print axioms Proofs.General.Curvature.pdS_mul
#print axioms Proofs.General.Curvature.pdS_const_mul
#print axioms Proofs.General.Curvature.pdS_neg
#print axioms Proofs.General.Curvature.pdS_const
#print axioms Proofs.General.Curvature.pdS_sum
#print axioms Proofs.General.Curvature.pdS_inv
#print axioms Proofs.General.Curvature.blk_zero_zero
#print axioms Proofs.General.Curvature.blk_zero_succ
#print axioms Proofs.General.Curvature.blk_succ_zero
#print axioms Proofs.General.Curvature.blk_succ_succ
#print axioms Proofs.General.Curvature.blk_mul
#print axioms Proofs.General.Curvature.blk_one
#print axioms Proofs.General.Curvature.blk_inv
#print axioms Proofs.General.Curvature.arrangementMetric_eq_blk
#print axioms Proofs.General.Curvature.metricInv_arrangement
#print axioms Proofs.General.Curvature.pd_time_g00
#print axioms Proofs.General.Curvature.pd_space_g00
#print axioms Proofs.General.Curvature.pd_time_h
#print axioms Proofs.General.Curvature.pd_space_h
#print axioms Proofs.General.Curvature.christoffel_blocks
#print axioms Proofs.General.Curvature.christoffel_static
#print axioms Proofs.General.Curvature.pd_chr_zero
#print axioms Proofs.General.Curvature.pd_chr_succ
#print axioms Proofs.General.Curvature.riemann_diag
#print axioms Proofs.General.Curvature.contDiffOn_det3
#print axioms Proofs.General.Curvature.contDiffOn_adjugate3
#print axioms Proofs.General.Curvature.contDiffOn_inv3
#print axioms Proofs.General.Curvature.pdS_pdS_comm
#print axioms Proofs.General.Curvature.StillArrangement.f_ne
#print axioms Proofs.General.Curvature.StillArrangement.det_ne
#print axioms Proofs.General.Curvature.StillArrangement.h_symm
#print axioms Proofs.General.Curvature.StillArrangement.diff_f
#print axioms Proofs.General.Curvature.StillArrangement.pdS_f_C2
#print axioms Proofs.General.Curvature.StillArrangement.diff_pdS_f
#print axioms Proofs.General.Curvature.StillArrangement.diff_hinv
#print axioms Proofs.General.Curvature.StillArrangement.metricClass
#print axioms Proofs.General.Curvature.StillArrangement.chrAt_blocks
#print axioms Proofs.General.Curvature.StillArrangement.pdS_eqOn
#print axioms Proofs.General.Curvature.StillArrangement.dchr_000
#print axioms Proofs.General.Curvature.StillArrangement.dchr_0ss
#print axioms Proofs.General.Curvature.StillArrangement.dchr_s0s
#print axioms Proofs.General.Curvature.StillArrangement.dchr_ss0
#print axioms Proofs.General.Curvature.StillArrangement.dchr_00s
#print axioms Proofs.General.Curvature.StillArrangement.dchr_0s0
#print axioms Proofs.General.Curvature.StillArrangement.dchr_s00
#print axioms Proofs.General.Curvature.StillArrangement.dchr_sss
#print axioms Proofs.General.Curvature.StillArrangement.pdS_hinv
#print axioms Proofs.General.Curvature.StillArrangement.rulerChr_symm
#print axioms Proofs.General.Curvature.StillArrangement.covHess_spatial
#print axioms Proofs.General.Curvature.StillArrangement.covHess_symm
#print axioms Proofs.General.Curvature.StillArrangement.riem_0s0s
#print axioms Proofs.General.Curvature.StillArrangement.riem_0sss
#print axioms Proofs.General.Curvature.StillArrangement.riem_ssss
#print axioms Proofs.General.Curvature.StillArrangement.ricci_00
#print axioms Proofs.General.Curvature.StillArrangement.ricci_0s
#print axioms Proofs.General.Curvature.StillArrangement.ricci_s0
#print axioms Proofs.General.Curvature.StillArrangement.ricci_ss
#print axioms Proofs.General.Curvature.StillArrangement.unitClock
#print axioms Proofs.General.Curvature.StillArrangement.riem_sss0
#print axioms Proofs.General.Curvature.still_metric_curvature
#print axioms Proofs.General.Curvature.frame_sum
#print axioms Proofs.General.Curvature.StillArrangement.clock_curv
#print axioms Proofs.General.Curvature.StillArrangement.clock_curv_sum
#print axioms Proofs.General.Curvature.riemannLow_anti1
#print axioms Proofs.General.Curvature.riemannLow_anti2
#print axioms Proofs.General.Curvature.formT_swap12
#print axioms Proofs.General.Curvature.formT_swap34
#print axioms Proofs.General.Curvature.formT_neg
#print axioms Proofs.General.Curvature.formT_contract
#print axioms Proofs.General.Curvature.bilin_symm
#print axioms Proofs.General.Curvature.StillArrangement.riemann_raise
#print axioms Proofs.General.Curvature.StillArrangement.space_curv_across
