import Mathlib
import Proofs.ConservationDoesNotImplyEinstein
import Proofs.GRConservation

/-!
# O2: general relativity's test for every metric (the contracted Bianchi identity)

Module `Proofs.BianchiGeneral` (GEN-1, Part B; obligation O2 of the audit AUDIT-G). Imports
Mathlib, PROOF-1's `Proofs.ConservationDoesNotImplyEinstein` (the coordinate definitions) and
`Proofs.GRConservation` (`GRConserves`, `grSource`, `covDiv_grSource`, `covDiv_congr`,
`pd_congr`). No existing file is changed.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`.
Its last section prints the axioms of every theorem; each rests on `propext`,
`Classical.choice` and `Quot.sound` only.

## The claim

For every metric `g` on an open set `U` of the coordinate space `X4 = ℝ⁴`, symmetric and
invertible at every point of `U`, whose components have three continuous derivatives on `U`:

1. `∇_μ G^{μν} = 0` at every point of `U` and for every `ν` (`covDiv_einsteinUp_eq_zero`): the
   contracted Bianchi identity, computed from PROOF-1's definitions (`pd`, `metricInv`,
   `christoffel`, `riemann`, `ricci`, `scalarCurv`, `einstein`, `einsteinUp`, `covDiv`);
2. for every `κ ≠ 0`, the source read from the metric, `T = G/κ`, passes general relativity's test
   of conservation on `U` (`GRConserves κ g (grSource κ g) U`), and so does every source read from
   `g` by `G = κT` on `U` (`gr_conserves_every_metric`).

Both together, with every hypothesis written out: `gr_test_passes_every_metric`.

So general relativity's test, with the source read from the metric, puts no condition on the
metric: every metric of the class passes it.

## The class

`IsC3MetricOn U g`: `U` open; every component `g_ij` has three continuous derivatives on `U`;
`g` is symmetric and `det g ≠ 0` at every point of `U`. Nothing else is assumed: no signature,
no symmetry of the arrangement (round, still or any other), no restriction on the coordinates the
components depend on, no region named by `L` or by any other place. PROOF-1's smooth metrics on an
open set are in the class (`IsC3MetricOn.of_isMetricOn`).

## Premises, with their labels

* PROOF-1's coordinate formulas: DEFINITION (mathematics).
* The class `IsC3MetricOn`: DEFINITION.
* `GRConserves` and `grSource`, general relativity's test and its source `G/κ`: IMPORT,
  comparison side, stated and never assumed. Einstein's equations appear only inside
  `GRConserves`; no theorem here assumes them.
* Mathlib (mathematics): the symmetry of second derivatives of a function with two continuous
  derivatives (`ContDiffAt.isSymmSndFDerivAt`); the inverse matrix as `det⁻¹ • adjugate`.
* No HINT and no OBSERVED premise; no premise of the documents' physics is used.

## The route

1. The connection as matrices, `(A_c)^a_m = Γ^a_{cm}`, and the Riemann tensor as
   `F_{μν} = ∂_μA_ν − ∂_νA_μ + A_μA_ν − A_νA_μ` (`curv_eq`).
2. Metric compatibility `∂_c g = A_cᵀ g + g A_c` (`compat`) and the derivative of the inverse
   `∂_c g⁻¹ = −(A_c g⁻¹ + g⁻¹ A_cᵀ)` (`dinv`).
3. The lowered Riemann tensor is antisymmetric in its first two indices (`lowered_curv`,
   `curv_inv_antisymm`), from the symmetry of the second derivatives of `g`.
4. The second Bianchi identity `∇_λR^ρ_{σμν} + ∇_μR^ρ_{σνλ} + ∇_νR^ρ_{σλμ} = 0` (`bianchi`),
   from the symmetry of the second derivatives of the Christoffel symbols and their symmetry in
   the lower indices.
5. The contractions (`contract`, `contract_inv`, `pd_scal`) give the twice-contracted identity
   `∂_λR = 2 g^{σμ} ∇_μR_{σλ}` (`twice`).
6. `∇_μG_{αβ} = ∇_μR_{αβ} − ½(∂_μR) g_{αβ}` (`nabla_ein`); raising both indices commutes with `∇`
   (`raise`); PROOF-1's covariant divergence is the trace of `∇_μ S^{μν}` (`covDiv_eq`).

Mathlib has no coordinate form of the Bianchi identity that applies to these definitions; the
module proves it from them.

## What the module does not show

* It is about general relativity's test (the comparison side) only. It says nothing about the
  documents' conservation (axiom A3), about which metric or which source nature has, or about
  whether `G/κ` is a physical source.
* Metrics whose components do not have three continuous derivatives are outside the class. In
  particular `gr_conservation_holds_identically` (`Proofs.GRConservation`) also covers round,
  still clocks and rulers with two derivatives; for a clock or ruler without three continuous
  derivatives that result is not an instance of this one.
* One coordinate chart: `U` is an open set of `ℝ⁴` (the project's `X4`). Nothing here concerns
  several charts.
-/

open Filter Topology

namespace Proofs.BianchiGeneral

open Proofs.KnownFalse

/-! ## 1. Partial derivatives -/

theorem pd_fun_add {f f' : X4 → ℝ} {x : X4} (hf : DifferentiableAt ℝ f x)
    (hf' : DifferentiableAt ℝ f' x) (k : Fin 4) :
    pd k (fun y => f y + f' y) x = pd k f x + pd k f' x := by
  unfold pd
  rw [fderiv_fun_add hf hf']
  rfl

theorem pd_fun_sub {f f' : X4 → ℝ} {x : X4} (hf : DifferentiableAt ℝ f x)
    (hf' : DifferentiableAt ℝ f' x) (k : Fin 4) :
    pd k (fun y => f y - f' y) x = pd k f x - pd k f' x := by
  unfold pd
  rw [fderiv_fun_sub hf hf']
  rfl

theorem pd_fun_neg (f : X4 → ℝ) (x : X4) (k : Fin 4) :
    pd k (fun y => -f y) x = -pd k f x := by
  unfold pd
  rw [fderiv_fun_neg]
  rfl

theorem pd_fun_mul {f f' : X4 → ℝ} {x : X4} (hf : DifferentiableAt ℝ f x)
    (hf' : DifferentiableAt ℝ f' x) (k : Fin 4) :
    pd k (fun y => f y * f' y) x = f x * pd k f' x + f' x * pd k f x := by
  unfold pd
  rw [fderiv_fun_mul hf hf']
  rfl

theorem pd_const_mul {f : X4 → ℝ} {x : X4} (hf : DifferentiableAt ℝ f x) (c : ℝ) (k : Fin 4) :
    pd k (fun y => c * f y) x = c * pd k f x := by
  unfold pd
  rw [fderiv_const_mul hf]
  rfl

theorem pd_const (c : ℝ) (x : X4) (k : Fin 4) : pd k (fun _ => c) x = 0 := by
  unfold pd
  simp

theorem pd_fun_sum {ι : Type*} (s : Finset ι) {f : ι → X4 → ℝ} {x : X4}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (k : Fin 4) :
    pd k (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, pd k (f i) x := by
  unfold pd
  rw [fderiv_fun_sum hf]
  simp

/-- A partial derivative of a function with `n + 1` continuous derivatives on an open set has `n`
continuous derivatives there. -/
theorem contDiffOn_pd {U : Set X4} (hU : IsOpen U) {f : X4 → ℝ} {m n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ m f U) (hmn : n + 1 ≤ m) (k : Fin 4) : ContDiffOn ℝ n (pd k f) U := by
  show ContDiffOn ℝ n (fun y => fderiv ℝ f y (Pi.single k 1)) U
  exact (hf.fderiv_of_isOpen hU hmn).clm_apply contDiffOn_const

theorem differentiableAt_of_contDiffOn {U : Set X4} (hU : IsOpen U) {f : X4 → ℝ}
    {n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f U) (hn : 1 ≤ n) {x : X4} (hx : x ∈ U) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by
    rintro rfl
    exact absurd hn (by simp))

/-- Second partial derivatives commute for a function with two continuous derivatives at `x`
(Mathlib's `ContDiffAt.isSymmSndFDerivAt`). -/
theorem pd_pd_comm {f : X4 → ℝ} {x : X4} (hf : ContDiffAt ℝ 2 f x) (j k : Fin 4) :
    pd j (pd k f) x = pd k (pd j f) x := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have key : ∀ a b : Fin 4,
      pd a (pd b f) x = fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    show fderiv ℝ (fun y => fderiv ℝ f y (Pi.single b 1)) x (Pi.single a 1) = _
    rw [fderiv_clm_apply (u := fun _ => (Pi.single b 1 : X4)) hd (differentiableAt_const _)]
    simp
  rw [key, key, hs]

/-! ## 2. The inverse metric has as many derivatives as the metric -/

theorem contDiffOn_det {U : Set X4} {M : X4 → Matrix (Fin 4) (Fin 4) ℝ} {n : WithTop ℕ∞}
    (hM : ∀ i j, ContDiffOn ℝ n (fun x => M x i j) U) :
    ContDiffOn ℝ n (fun x => (M x).det) U := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hM _ _)

theorem contDiffOn_adjugate {U : Set X4} {M : X4 → Matrix (Fin 4) (Fin 4) ℝ} {n : WithTop ℕ∞}
    (hM : ∀ i j, ContDiffOn ℝ n (fun x => M x i j) U) (i j : Fin 4) :
    ContDiffOn ℝ n (fun x => (M x).adjugate i j) U := by
  simp only [Matrix.adjugate_apply]
  apply contDiffOn_det
  intro k l
  simp only [Matrix.updateRow_apply]
  by_cases hk : k = j
  · simp only [hk, ite_true]
    exact contDiffOn_const
  · simp only [hk, ite_false]
    exact hM k l

theorem metricInv_apply_eq (g : X4 → Matrix (Fin 4) (Fin 4) ℝ) (x : X4) (a b : Fin 4) :
    metricInv g x a b = ((g x).det)⁻¹ * (g x).adjugate a b := by
  simp [metricInv, Matrix.inv_def, Ring.inverse_eq_inv']

theorem contDiffOn_metricInv {U : Set X4} {g : X4 → Matrix (Fin 4) (Fin 4) ℝ} {n : WithTop ℕ∞}
    (hg : ∀ i j, ContDiffOn ℝ n (fun x => g x i j) U) (hdet : ∀ x ∈ U, (g x).det ≠ 0)
    (a b : Fin 4) : ContDiffOn ℝ n (fun x => metricInv g x a b) U := by
  simp only [metricInv_apply_eq]
  exact ((contDiffOn_det hg).inv hdet).mul (contDiffOn_adjugate hg a b)

/-! ## 3. Entrywise partial derivatives of matrix-valued functions -/

/-- 4 × 4 real matrices. -/
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

/-- The entrywise partial derivative of a matrix-valued function:
`(∂_k M)(x)_{ab} = ∂_k (M_{ab})(x)`. -/
noncomputable def mpd (k : Fin 4) (M : X4 → Mat) (x : X4) : Mat :=
  Matrix.of fun a b => pd k (fun y => M y a b) x

/-- Every entry of `M` is differentiable at `x`. -/
def MDiff (M : X4 → Mat) (x : X4) : Prop :=
  ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x

section MDiffLemmas

variable {M N : X4 → Mat} {x : X4}

theorem MDiff.add (hM : MDiff M x) (hN : MDiff N x) : MDiff (fun y => M y + N y) x :=
  fun a b => (hM a b).add (hN a b)

theorem MDiff.sub (hM : MDiff M x) (hN : MDiff N x) : MDiff (fun y => M y - N y) x :=
  fun a b => (hM a b).sub (hN a b)

theorem MDiff.mul (hM : MDiff M x) (hN : MDiff N x) : MDiff (fun y => M y * N y) x := by
  intro a b
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun l _ => (hM a l).mul (hN l b)

theorem MDiff.transpose (hM : MDiff M x) : MDiff (fun y => (M y).transpose) x :=
  fun a b => hM b a

theorem MDiff.smul {s : X4 → ℝ} (hs : DifferentiableAt ℝ s x) (hM : MDiff M x) :
    MDiff (fun y => s y • M y) x :=
  fun a b => hs.mul (hM a b)

theorem mpd_add (hM : MDiff M x) (hN : MDiff N x) (k : Fin 4) :
    mpd k (fun y => M y + N y) x = mpd k M x + mpd k N x := by
  ext a b
  exact pd_fun_add (hM a b) (hN a b) k

theorem mpd_sub (hM : MDiff M x) (hN : MDiff N x) (k : Fin 4) :
    mpd k (fun y => M y - N y) x = mpd k M x - mpd k N x := by
  ext a b
  exact pd_fun_sub (hM a b) (hN a b) k

theorem mpd_neg (M : X4 → Mat) (x : X4) (k : Fin 4) :
    mpd k (fun y => -M y) x = -mpd k M x := by
  ext a b
  exact pd_fun_neg (fun y => M y a b) x k

theorem mpd_mul (hM : MDiff M x) (hN : MDiff N x) (k : Fin 4) :
    mpd k (fun y => M y * N y) x = mpd k M x * N x + M x * mpd k N x := by
  ext a b
  simp only [mpd, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [pd_fun_sum (f := fun l y => M y a l * N y l b) _ (fun l _ => (hM a l).mul (hN l b)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pd_fun_mul (hM a l) (hN l b)]
  ring

theorem mpd_transpose (M : X4 → Mat) (x : X4) (k : Fin 4) :
    mpd k (fun y => (M y).transpose) x = (mpd k M x).transpose := by
  ext a b
  rfl

theorem mpd_smul {s : X4 → ℝ} (hs : DifferentiableAt ℝ s x) (hM : MDiff M x) (k : Fin 4) :
    mpd k (fun y => s y • M y) x = pd k s x • M x + s x • mpd k M x := by
  ext a b
  simp only [mpd, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [pd_fun_mul hs (hM a b)]
  ring

theorem mpd_congr (h : M =ᶠ[𝓝 x] N) (k : Fin 4) : mpd k M x = mpd k N x := by
  ext a b
  apply Proofs.GRConservation.pd_congr
  filter_upwards [h] with y hy
  rw [hy]

theorem mpd_const (C : Mat) (x : X4) (k : Fin 4) : mpd k (fun _ => C) x = 0 := by
  ext a b
  exact pd_const (C a b) x k

end MDiffLemmas

/-! ## 4. The class of metrics: three continuous derivatives, symmetric, invertible -/

/-- `g` is a metric with three continuous derivatives on `U`: `U` is open, every component
`g_{ij}` has three continuous derivatives on `U`, and at every point of `U` the matrix `g_{ij}` is
symmetric and invertible (`det g ≠ 0`). No signature is assumed, and no symmetry of the
arrangement: the components may depend on all four coordinates. -/
structure IsC3MetricOn (U : Set X4) (g : X4 → Mat) : Prop where
  isOpen : IsOpen U
  contDiffOn : ∀ i j, ContDiffOn ℝ 3 (fun x => g x i j) U
  symm : ∀ x ∈ U, (g x).transpose = g x
  det_ne : ∀ x ∈ U, (g x).det ≠ 0

/-- The connection matrix `(A_c)^a_m = Γ^a_{cm}` at `y`. -/
noncomputable def conn (g : X4 → Mat) (y : X4) (c : Fin 4) : Mat :=
  Matrix.of fun a m => christoffel g y a c m

/-- The curvature matrix `(F_{μν})^ρ_σ = R^ρ_{σμν}` at `y`. -/
noncomputable def curv (g : X4 → Mat) (y : X4) (μ ν : Fin 4) : Mat :=
  Matrix.of fun ρ σ => riemann g y ρ σ μ ν

/-- The bracket of first derivatives in the Christoffel symbols,
`N_c{}_{bm} = ∂_c g_{bm} + ∂_m g_{bc} − ∂_b g_{cm}`. -/
noncomputable def lowN (g : X4 → Mat) (y : X4) (c : Fin 4) : Mat :=
  Matrix.of fun b m =>
    pd c (fun z => g z b m) y + pd m (fun z => g z b c) y - pd b (fun z => g z c m) y

theorem conn_eq (g : X4 → Mat) (y : X4) (c : Fin 4) :
    conn g y c = (1 / 2 : ℝ) • (metricInv g y * lowN g y c) := by
  ext a m
  simp [conn, christoffel, lowN, Matrix.mul_apply]

/-- The Riemann tensor as a matrix: `F_{μν} = ∂_μ A_ν − ∂_ν A_μ + A_μ A_ν − A_ν A_μ`
(PROOF-1's definition, rewritten; no hypothesis). -/
theorem curv_eq (g : X4 → Mat) (y : X4) (μ ν : Fin 4) :
    curv g y μ ν = mpd μ (fun z => conn g z ν) y - mpd ν (fun z => conn g z μ) y
      + conn g y μ * conn g y ν - conn g y ν * conn g y μ := by
  ext ρ σ
  simp [curv, riemann, mpd, conn, Matrix.mul_apply]

/-- `R^ρ_{σμν} = −R^ρ_{σνμ}` (no hypothesis). -/
theorem curv_antisymm (g : X4 → Mat) (y : X4) (μ ν : Fin 4) :
    curv g y μ ν = -curv g y ν μ := by
  ext ρ σ
  simp only [curv, riemann, Matrix.of_apply, Matrix.neg_apply]
  ring

namespace IsC3MetricOn

variable {U : Set X4} {g : X4 → Mat} (H : IsC3MetricOn U g)
include H

/-! ### Smoothness of the derived quantities -/

theorem inv_C3 (a b : Fin 4) : ContDiffOn ℝ 3 (fun x => metricInv g x a b) U :=
  contDiffOn_metricInv H.contDiffOn H.det_ne a b

theorem dg_C2 (k i j : Fin 4) : ContDiffOn ℝ 2 (pd k (fun x => g x i j)) U :=
  contDiffOn_pd H.isOpen (H.contDiffOn i j) (by norm_num) k

theorem chr_C2 (a m n : Fin 4) : ContDiffOn ℝ 2 (fun x => christoffel g x a m n) U := by
  unfold christoffel
  exact contDiffOn_const.mul (ContDiffOn.sum fun b _ =>
    ((H.inv_C3 a b).of_le (by norm_num)).mul
      (((H.dg_C2 _ _ _).add (H.dg_C2 _ _ _)).sub (H.dg_C2 _ _ _)))

theorem dchr_C1 (k a m n : Fin 4) :
    ContDiffOn ℝ 1 (pd k (fun x => christoffel g x a m n)) U :=
  contDiffOn_pd H.isOpen (H.chr_C2 a m n) (by norm_num) k

theorem chr_C1 (a m n : Fin 4) : ContDiffOn ℝ 1 (fun x => christoffel g x a m n) U :=
  (H.chr_C2 a m n).of_le (by norm_num)

theorem riem_C1 (ρ σ μ ν : Fin 4) : ContDiffOn ℝ 1 (fun x => riemann g x ρ σ μ ν) U := by
  unfold riemann
  exact (((H.dchr_C1 _ _ _ _).sub (H.dchr_C1 _ _ _ _)).add
    (ContDiffOn.sum fun l _ => (H.chr_C1 _ _ _).mul (H.chr_C1 _ _ _))).sub
    (ContDiffOn.sum fun l _ => (H.chr_C1 _ _ _).mul (H.chr_C1 _ _ _))

theorem ric_C1 (μ ν : Fin 4) : ContDiffOn ℝ 1 (fun x => ricci g x μ ν) U :=
  ContDiffOn.sum fun _ _ => H.riem_C1 _ _ _ _

theorem scal_C1 : ContDiffOn ℝ 1 (scalarCurv g) U :=
  ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
    ((H.inv_C3 μ ν).of_le (by norm_num)).mul (H.ric_C1 μ ν)

theorem ein_C1 (μ ν : Fin 4) : ContDiffOn ℝ 1 (fun x => einstein g x μ ν) U := by
  unfold einstein
  exact (H.ric_C1 μ ν).sub ((contDiffOn_const.mul H.scal_C1).mul
    ((H.contDiffOn μ ν).of_le (by norm_num)))

/-! ### Differentiability at the points of `U` -/

variable {x : X4}

theorem mdiff_g (hx : x ∈ U) : MDiff g x := fun a b =>
  differentiableAt_of_contDiffOn H.isOpen (H.contDiffOn a b) (by norm_num) hx

theorem mdiff_inv (hx : x ∈ U) : MDiff (metricInv g) x := fun a b =>
  differentiableAt_of_contDiffOn H.isOpen (H.inv_C3 a b) (by norm_num) hx

theorem mdiff_dg (hx : x ∈ U) (k : Fin 4) : MDiff (mpd k g) x := fun a b =>
  differentiableAt_of_contDiffOn H.isOpen (H.dg_C2 k a b) (by norm_num) hx

theorem mdiff_conn (hx : x ∈ U) (c : Fin 4) : MDiff (fun z => conn g z c) x := fun a b =>
  differentiableAt_of_contDiffOn H.isOpen (H.chr_C1 a c b) le_rfl hx

theorem mdiff_dconn (hx : x ∈ U) (k c : Fin 4) :
    MDiff (fun z => mpd k (fun w => conn g w c) z) x := fun a b =>
  differentiableAt_of_contDiffOn H.isOpen (H.dchr_C1 k a c b) le_rfl hx

theorem mdiff_curv (hx : x ∈ U) (μ ν : Fin 4) : MDiff (fun z => curv g z μ ν) x := fun a b =>
  differentiableAt_of_contDiffOn H.isOpen (H.riem_C1 a b μ ν) le_rfl hx

theorem diff_ric (hx : x ∈ U) (μ ν : Fin 4) : DifferentiableAt ℝ (fun z => ricci g z μ ν) x :=
  differentiableAt_of_contDiffOn H.isOpen (H.ric_C1 μ ν) le_rfl hx

theorem diff_riem (hx : x ∈ U) (ρ σ μ ν : Fin 4) :
    DifferentiableAt ℝ (fun z => riemann g z ρ σ μ ν) x :=
  differentiableAt_of_contDiffOn H.isOpen (H.riem_C1 ρ σ μ ν) le_rfl hx

theorem diff_scal (hx : x ∈ U) : DifferentiableAt ℝ (scalarCurv g) x :=
  differentiableAt_of_contDiffOn H.isOpen H.scal_C1 le_rfl hx

theorem diff_ein (hx : x ∈ U) (μ ν : Fin 4) : DifferentiableAt ℝ (fun z => einstein g z μ ν) x :=
  differentiableAt_of_contDiffOn H.isOpen (H.ein_C1 μ ν) le_rfl hx

/-! ### The metric and its inverse at a point of `U` -/

theorem inv_mul (hx : x ∈ U) : metricInv g x * g x = 1 :=
  Matrix.nonsing_inv_mul _ (Ne.isUnit (H.det_ne x hx))

theorem mul_inv (hx : x ∈ U) : g x * metricInv g x = 1 :=
  Matrix.mul_nonsing_inv _ (Ne.isUnit (H.det_ne x hx))

theorem inv_symm (hx : x ∈ U) : (metricInv g x).transpose = metricInv g x := by
  rw [metricInv, Matrix.transpose_nonsing_inv, H.symm x hx]

theorem g_apply_symm (hx : x ∈ U) (a b : Fin 4) : g x a b = g x b a := by
  have h := congrArg (fun M => M b a) (H.symm x hx)
  simpa using h

theorem pd_g_symm (hx : x ∈ U) (k a b : Fin 4) :
    pd k (fun y => g y a b) x = pd k (fun y => g y b a) x := by
  apply Proofs.GRConservation.pd_congr
  filter_upwards [H.isOpen.mem_nhds hx] with y hy
  exact H.g_apply_symm hy a b

/-- The Christoffel symbols are symmetric in their lower indices on `U`. -/
theorem christoffel_symm (hx : x ∈ U) (a m n : Fin 4) :
    christoffel g x a m n = christoffel g x a n m := by
  unfold christoffel
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [H.pd_g_symm hx b m n]
  ring

/-- Metric compatibility on `U`: `∂_c g = A_cᵀ g + g A_c`, that is
`∂_c g_{ab} = Γ^k_{ca} g_{kb} + g_{ak} Γ^k_{cb}`. -/
theorem compat (hx : x ∈ U) (c : Fin 4) :
    mpd c g x = (conn g x c).transpose * g x + g x * conn g x c := by
  have h1 : g x * conn g x c = (1 / 2 : ℝ) • lowN g x c := by
    rw [conn_eq, Matrix.mul_smul, ← Matrix.mul_assoc, H.mul_inv hx, Matrix.one_mul]
  have h2 : (conn g x c).transpose * g x = (g x * conn g x c).transpose := by
    rw [Matrix.transpose_mul, H.symm x hx]
  rw [h2, h1]
  ext a b
  simp only [mpd, lowN, Matrix.of_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.transpose_smul]
  rw [H.pd_g_symm hx c b a, H.pd_g_symm hx a b c, H.pd_g_symm hx b c a]
  ring

/-- The derivative of the inverse metric on `U`: `∂_c g⁻¹ = −(A_c g⁻¹ + g⁻¹ A_cᵀ)`. -/
theorem dinv (hx : x ∈ U) (c : Fin 4) :
    mpd c (metricInv g) x =
      -(conn g x c * metricInv g x + metricInv g x * (conn g x c).transpose) := by
  have hev : (fun z => metricInv g z * g z) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [H.isOpen.mem_nhds hx] with y hy
    exact H.inv_mul hy
  have hprod := mpd_congr hev c
  rw [mpd_const, mpd_mul (H.mdiff_inv hx) (H.mdiff_g hx)] at hprod
  have hdh : mpd c (metricInv g) x = -(metricInv g x * mpd c g x * metricInv g x) := by
    calc mpd c (metricInv g) x = mpd c (metricInv g) x * (g x * metricInv g x) := by
          rw [H.mul_inv hx, Matrix.mul_one]
      _ = (mpd c (metricInv g) x * g x) * metricInv g x := by rw [Matrix.mul_assoc]
      _ = (-(metricInv g x * mpd c g x)) * metricInv g x := by
          rw [eq_neg_of_add_eq_zero_left hprod]
      _ = _ := by rw [Matrix.neg_mul]
  rw [hdh, H.compat hx c]
  have e1 : metricInv g x * ((conn g x c).transpose * g x) * metricInv g x =
      metricInv g x * (conn g x c).transpose := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, H.mul_inv hx, Matrix.mul_one]
  have e2 : metricInv g x * (g x * conn g x c) * metricInv g x =
      conn g x c * metricInv g x := by
    rw [← Matrix.mul_assoc, H.inv_mul hx, Matrix.one_mul]
  rw [Matrix.mul_add, Matrix.add_mul, e1, e2, add_comm]

/-- Second partial derivatives of the metric commute on `U`. -/
theorem ddg_comm (hx : x ∈ U) (μ ν : Fin 4) : mpd μ (mpd ν g) x = mpd ν (mpd μ g) x := by
  ext a b
  simp only [mpd, Matrix.of_apply]
  exact pd_pd_comm (((H.contDiffOn a b).contDiffAt (H.isOpen.mem_nhds hx)).of_le (by norm_num))
    μ ν

/-- The Riemann tensor with its first index lowered is antisymmetric in its first two indices:
`g F_{μν} + F_{μν}ᵀ g = 0`, that is `R_{κσμν} = −R_{σκμν}`, at every point of `U`. -/
theorem lowered_curv (hx : x ∈ U) (μ ν : Fin 4) :
    g x * curv g x μ ν + (curv g x μ ν).transpose * g x = 0 := by
  have hP : ∀ a b, mpd a (fun z => g z * conn g z b) x =
      mpd a g x * conn g x b + g x * mpd a (fun z => conn g z b) x :=
    fun a b => mpd_mul (H.mdiff_g hx) (H.mdiff_conn hx b) a
  have hD : ∀ a b, mpd a (fun z => g z * conn g z b) x
      + (mpd a (fun z => g z * conn g z b) x).transpose = mpd a (mpd b g) x := by
    intro a b
    have hm := (H.mdiff_g hx).mul (H.mdiff_conn hx b)
    rw [← mpd_transpose, ← mpd_add hm hm.transpose]
    apply mpd_congr
    filter_upwards [H.isOpen.mem_nhds hx] with y hy
    rw [H.compat hy b, Matrix.transpose_mul, H.symm y hy, add_comm]
  have hGdA : ∀ a b, g x * mpd a (fun z => conn g z b) x =
      mpd a (fun z => g z * conn g z b) x - mpd a g x * conn g x b := by
    intro a b
    rw [hP a b]
    abel
  have eGF : g x * curv g x μ ν =
      mpd μ (fun z => g z * conn g z ν) x - mpd ν (fun z => g z * conn g z μ) x
        - (conn g x μ).transpose * g x * conn g x ν
        + (conn g x ν).transpose * g x * conn g x μ := by
    rw [curv_eq, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_sub, hGdA, hGdA, H.compat hx μ,
      H.compat hx ν]
    noncomm_ring
  have eFG : (curv g x μ ν).transpose * g x = (g x * curv g x μ ν).transpose := by
    rw [Matrix.transpose_mul, H.symm x hx]
  have h1 : (mpd μ (fun z => g z * conn g z ν) x).transpose =
      mpd μ (mpd ν g) x - mpd μ (fun z => g z * conn g z ν) x := by
    rw [← hD μ ν]
    abel
  have h2 : (mpd ν (fun z => g z * conn g z μ) x).transpose =
      mpd ν (mpd μ g) x - mpd ν (fun z => g z * conn g z μ) x := by
    rw [← hD ν μ]
    abel
  rw [eFG, eGF]
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, H.symm x hx]
  rw [h1, h2, H.ddg_comm hx ν μ]
  noncomm_ring

/-- The Riemann tensor with its first index raised back after lowering is antisymmetric:
`(F_{μν} g⁻¹)ᵀ = −F_{μν} g⁻¹`, that is `R^{ρσ}{}_{μν} = −R^{σρ}{}_{μν}`, at every point of `U`. -/
theorem curv_inv_antisymm (hx : x ∈ U) (μ ν : Fin 4) :
    (curv g x μ ν * metricInv g x).transpose = -(curv g x μ ν * metricInv g x) := by
  have hL := H.lowered_curv hx μ ν
  have hFtG : (curv g x μ ν).transpose * g x = -(g x * curv g x μ ν) :=
    eq_neg_of_add_eq_zero_right hL
  rw [Matrix.transpose_mul, H.inv_symm hx]
  calc metricInv g x * (curv g x μ ν).transpose
      = metricInv g x * (curv g x μ ν).transpose * (g x * metricInv g x) := by
        rw [H.mul_inv hx, Matrix.mul_one]
    _ = metricInv g x * ((curv g x μ ν).transpose * g x) * metricInv g x := by
        simp only [Matrix.mul_assoc]
    _ = metricInv g x * (-(g x * curv g x μ ν)) * metricInv g x := by rw [hFtG]
    _ = -((metricInv g x * g x) * curv g x μ ν * metricInv g x) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(curv g x μ ν * metricInv g x) := by rw [H.inv_mul hx, Matrix.one_mul]

/-! ### The second Bianchi identity at a point of `U` -/

/-- Second partial derivatives of the Christoffel symbols commute on `U`. -/
theorem ddconn_comm (hx : x ∈ U) (j k c : Fin 4) :
    mpd j (fun z => mpd k (fun w => conn g w c) z) x =
      mpd k (fun z => mpd j (fun w => conn g w c) z) x := by
  ext a m
  simp only [mpd, conn, Matrix.of_apply]
  exact pd_pd_comm ((H.chr_C2 a c m).contDiffAt (H.isOpen.mem_nhds hx)) j k

/-- The derivative of the curvature matrix,
`∂_λ F_{μν} = ∂_λ∂_μ A_ν − ∂_λ∂_ν A_μ + ∂_λ(A_μ A_ν) − ∂_λ(A_ν A_μ)`. -/
theorem dcurv (hx : x ∈ U) (l μ ν : Fin 4) :
    mpd l (fun z => curv g z μ ν) x =
      mpd l (fun z => mpd μ (fun w => conn g w ν) z) x
        - mpd l (fun z => mpd ν (fun w => conn g w μ) z) x
        + (mpd l (fun z => conn g z μ) x * conn g x ν
            + conn g x μ * mpd l (fun z => conn g z ν) x)
        - (mpd l (fun z => conn g z ν) x * conn g x μ
            + conn g x ν * mpd l (fun z => conn g z μ) x) := by
  have e : (fun z => curv g z μ ν) = fun z => mpd μ (fun w => conn g w ν) z
      - mpd ν (fun w => conn g w μ) z + conn g z μ * conn g z ν - conn g z ν * conn g z μ :=
    funext fun z => curv_eq g z μ ν
  have d1 := H.mdiff_dconn hx μ ν
  have d2 := H.mdiff_dconn hx ν μ
  have c1 := H.mdiff_conn hx μ
  have c2 := H.mdiff_conn hx ν
  rw [e, mpd_sub ((d1.sub d2).add (c1.mul c2)) (c2.mul c1), mpd_add (d1.sub d2) (c1.mul c2),
    mpd_sub d1 d2, mpd_mul c1 c2, mpd_mul c2 c1]

/-- The cyclic identity for the matrix part of the covariant derivative,
`Σ_cyc (∂_λ F_{μν} + [A_λ, F_{μν}]) = 0`. -/
theorem bianchi_matrix (hx : x ∈ U) (l μ ν : Fin 4) :
    (mpd l (fun z => curv g z μ ν) x + conn g x l * curv g x μ ν - curv g x μ ν * conn g x l)
      + (mpd μ (fun z => curv g z ν l) x + conn g x μ * curv g x ν l
          - curv g x ν l * conn g x μ)
      + (mpd ν (fun z => curv g z l μ) x + conn g x ν * curv g x l μ
          - curv g x l μ * conn g x ν) = 0 := by
  rw [H.dcurv hx l μ ν, H.dcurv hx μ ν l, H.dcurv hx ν l μ, curv_eq g x μ ν, curv_eq g x ν l,
    curv_eq g x l μ, H.ddconn_comm hx μ l ν, H.ddconn_comm hx ν l μ, H.ddconn_comm hx ν μ l]
  noncomm_ring

end IsC3MetricOn

/-- The covariant derivative of the Riemann tensor, as a matrix in its first two indices:
`(∇_λ R)^ρ_{σμν} = ∂_λ R^ρ_{σμν} + Γ^ρ_{λκ} R^κ_{σμν} − Γ^κ_{λσ} R^ρ_{κμν}
− Γ^κ_{λμ} R^ρ_{σκν} − Γ^κ_{λν} R^ρ_{σμκ}`. -/
noncomputable def nablaCurv (g : X4 → Mat) (x : X4) (l μ ν : Fin 4) : Mat :=
  mpd l (fun z => curv g z μ ν) x + conn g x l * curv g x μ ν - curv g x μ ν * conn g x l
    - ∑ k, christoffel g x k l μ • curv g x k ν - ∑ k, christoffel g x k l ν • curv g x μ k

namespace IsC3MetricOn

variable {U : Set X4} {g : X4 → Mat} (H : IsC3MetricOn U g)
include H

variable {x : X4}

/-- **The second Bianchi identity** at every point of `U`:
`∇_λ R^ρ_{σμν} + ∇_μ R^ρ_{σνλ} + ∇_ν R^ρ_{σλμ} = 0`. -/
theorem bianchi (hx : x ∈ U) (l μ ν : Fin 4) :
    nablaCurv g x l μ ν + nablaCurv g x μ ν l + nablaCurv g x ν l μ = 0 := by
  have hG := H.bianchi_matrix hx l μ ν
  have hS : (∑ k, christoffel g x k l μ • curv g x k ν + ∑ k, christoffel g x k l ν • curv g x μ k)
      + (∑ k, christoffel g x k μ ν • curv g x k l + ∑ k, christoffel g x k μ l • curv g x ν k)
      + (∑ k, christoffel g x k ν l • curv g x k μ
          + ∑ k, christoffel g x k ν μ • curv g x l k) = 0 := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro k _
    rw [H.christoffel_symm hx k μ l, H.christoffel_symm hx k ν l, H.christoffel_symm hx k ν μ,
      curv_antisymm g x ν k, curv_antisymm g x μ k, curv_antisymm g x l k]
    simp only [smul_neg]
    abel
  unfold nablaCurv
  calc _ = ((mpd l (fun z => curv g z μ ν) x + conn g x l * curv g x μ ν
          - curv g x μ ν * conn g x l)
        + (mpd μ (fun z => curv g z ν l) x + conn g x μ * curv g x ν l
          - curv g x ν l * conn g x μ)
        + (mpd ν (fun z => curv g z l μ) x + conn g x ν * curv g x l μ
          - curv g x l μ * conn g x ν))
        - ((∑ k, christoffel g x k l μ • curv g x k ν
            + ∑ k, christoffel g x k l ν • curv g x μ k)
          + (∑ k, christoffel g x k μ ν • curv g x k l
            + ∑ k, christoffel g x k μ l • curv g x ν k)
          + (∑ k, christoffel g x k ν l • curv g x k μ
            + ∑ k, christoffel g x k ν μ • curv g x l k)) := by abel
    _ = 0 := by rw [hG, hS, sub_zero]

end IsC3MetricOn

/-- `∇_λ R^ρ_{σμν} = −∇_λ R^ρ_{σνμ}` (no hypothesis). -/
theorem nablaCurv_antisymm (g : X4 → Mat) (x : X4) (l μ ν : Fin 4) :
    nablaCurv g x l μ ν = -nablaCurv g x l ν μ := by
  have hd : mpd l (fun z => curv g z μ ν) x = -mpd l (fun z => curv g z ν μ) x := by
    rw [← mpd_neg]
    congr 1
    funext z
    exact curv_antisymm g z μ ν
  have s1 : ∑ k, christoffel g x k l ν • curv g x μ k =
      -∑ k, christoffel g x k l ν • curv g x k μ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [curv_antisymm g x μ k, smul_neg]
  have s2 : ∑ k, christoffel g x k l μ • curv g x ν k =
      -∑ k, christoffel g x k l μ • curv g x k ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [curv_antisymm g x ν k, smul_neg]
  unfold nablaCurv
  rw [hd, s1, s2, curv_antisymm g x μ ν]
  simp only [Matrix.mul_neg, Matrix.neg_mul]
  abel

/-- The Ricci tensor as a matrix, `(Ric)_{ab} = R_{ab}`. -/
noncomputable def ricM (g : X4 → Mat) (z : X4) : Mat := Matrix.of fun a b => ricci g z a b

/-- The Einstein tensor as a matrix, `(G)_{ab} = G_{ab}`. -/
noncomputable def einM (g : X4 → Mat) (z : X4) : Mat := Matrix.of fun a b => einstein g z a b

/-- The covariant derivative of a (0,2) tensor `T`,
`(∇_k T)_{ab} = ∂_k T_{ab} − Γ^c_{ka} T_{cb} − Γ^c_{kb} T_{ac}`. -/
noncomputable def nabla02 (g : X4 → Mat) (k : Fin 4) (T : X4 → Mat) (x : X4) : Mat :=
  mpd k T x - (conn g x k).transpose * T x - T x * conn g x k

/-- The covariant derivative of a (2,0) tensor `S`,
`(∇_k S)^{ab} = ∂_k S^{ab} + Γ^a_{kc} S^{cb} + Γ^b_{kc} S^{ac}`. -/
noncomputable def nabla20 (g : X4 → Mat) (k : Fin 4) (S : X4 → Mat) (x : X4) : Mat :=
  mpd k S x + conn g x k * S x + S x * (conn g x k).transpose

/-- PROOF-1's covariant divergence is the trace of `∇_μ S^{μν}` (no hypothesis). -/
theorem covDiv_eq (g S : X4 → Mat) (x : X4) (ν : Fin 4) :
    covDiv g S x ν = ∑ μ, nabla20 g μ S x μ ν := by
  simp only [covDiv, nabla20, mpd, conn, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.transpose_apply, Fin.sum_univ_four]
  ring

/-- `G_{ab} = R_{ab} − ½ R g_{ab}` as matrices (no hypothesis). -/
theorem einM_eq (g : X4 → Mat) (z : X4) :
    einM g z = ricM g z - ((1 / 2 : ℝ) * scalarCurv g z) • g z := by
  ext a b
  simp only [einM, ricM, einstein, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]

/-- `G^{μν} = g^{μα} G_{αβ} g^{νβ}` as matrices (no hypothesis). -/
theorem einsteinUp_eq (g : X4 → Mat) (z : X4) :
    einsteinUp g z = metricInv g z * einM g z * (metricInv g z).transpose := by
  ext μ ν
  simp only [einsteinUp, einM, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_four]
  ring

/-- A transposition step used for `nablaCurv_inv_antisymm`. -/
theorem transpose_form {dK K A S1 S2 : Mat} (h1 : dK.transpose = -dK) (h2 : K.transpose = -K)
    (h3 : S1.transpose = -S1) (h4 : S2.transpose = -S2) :
    (dK + K * A.transpose + A * K - S1 - S2).transpose =
      -(dK + K * A.transpose + A * K - S1 - S2) := by
  rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h1, h2, h3, h4]
  simp only [Matrix.mul_neg, Matrix.neg_mul]
  abel

theorem sum_smul_antisymm {c : Fin 4 → ℝ} {K : Fin 4 → Mat} (hK : ∀ k, (K k).transpose = -K k) :
    (∑ k, c k • K k).transpose = -∑ k, c k • K k := by
  rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_smul, hK, smul_neg]

namespace IsC3MetricOn

variable {U : Set X4} {g : X4 → Mat} (H : IsC3MetricOn U g)
include H

variable {x : X4}

theorem inv_apply_symm (hx : x ∈ U) (a b : Fin 4) : metricInv g x a b = metricInv g x b a := by
  have h := congrArg (fun M => M b a) (H.inv_symm hx)
  simpa using h

/-- First contraction of the covariant derivative of the Riemann tensor:
`Σ_μ ∇_λ R^μ_{σμν} = ∇_λ R_{σν}`. -/
theorem contract (hx : x ∈ U) (l ν σ : Fin 4) :
    ∑ μ, nablaCurv g x l μ ν μ σ = nabla02 g l (ricM g) x σ ν := by
  have hpd : pd l (fun z => ricci g z σ ν) x = ∑ μ, pd l (fun z => riemann g z μ σ μ ν) x := by
    simp only [ricci]
    exact pd_fun_sum (f := fun a z => riemann g z a σ a ν) _
      (fun a _ => H.diff_riem hx _ _ _ _) l
  simp only [nablaCurv, nabla02, ricM, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, mpd,
    Matrix.of_apply, curv, conn]
  rw [hpd]
  simp only [ricci, Fin.sum_univ_four]
  ring

/-- `(∇_μ R_{νλ} g⁻¹)ᵀ = −∇_μ R_{νλ} g⁻¹`: the raised covariant derivative of the curvature is
antisymmetric in its two matrix indices at every point of `U`. -/
theorem nablaCurv_inv_antisymm (hx : x ∈ U) (m n l : Fin 4) :
    (nablaCurv g x m n l * metricInv g x).transpose = -(nablaCurv g x m n l * metricInv g x) := by
  have hdK : mpd m (fun z => curv g z n l * metricInv g z) x =
      mpd m (fun z => curv g z n l) x * metricInv g x + curv g x n l * mpd m (metricInv g) x :=
    mpd_mul (H.mdiff_curv hx n l) (H.mdiff_inv hx) m
  have hdKt : (mpd m (fun z => curv g z n l * metricInv g z) x).transpose =
      -mpd m (fun z => curv g z n l * metricInv g z) x := by
    rw [← mpd_transpose, ← mpd_neg]
    apply mpd_congr
    filter_upwards [H.isOpen.mem_nhds hx] with y hy
    exact H.curv_inv_antisymm hy n l
  have hdF : mpd m (fun z => curv g z n l) x * metricInv g x =
      mpd m (fun z => curv g z n l * metricInv g z) x - curv g x n l * mpd m (metricInv g) x := by
    rw [hdK]
    abel
  have e1 : nablaCurv g x m n l * metricInv g x =
      mpd m (fun z => curv g z n l * metricInv g z) x
        + (curv g x n l * metricInv g x) * (conn g x m).transpose
        + conn g x m * (curv g x n l * metricInv g x)
        - ∑ k, christoffel g x k m n • (curv g x k l * metricInv g x)
        - ∑ k, christoffel g x k m l • (curv g x n k * metricInv g x) := by
    unfold nablaCurv
    simp only [sub_mul, add_mul, Finset.sum_mul, smul_mul_assoc]
    rw [hdF, H.dinv hx m]
    simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.mul_assoc]
    abel
  rw [e1]
  exact transpose_form hdKt (H.curv_inv_antisymm hx n l)
    (sum_smul_antisymm fun k => H.curv_inv_antisymm hx k l)
    (sum_smul_antisymm fun k => H.curv_inv_antisymm hx n k)

/-- The contraction with the inverse metric:
`g^{σν} Σ_μ ∇_μ R^μ_{σνλ} = −g^{σμ} ∇_μ R_{σλ}`. -/
theorem contract_inv (hx : x ∈ U) (l : Fin 4) :
    ∑ σ, ∑ ν, metricInv g x σ ν * ∑ μ, nablaCurv g x μ ν l μ σ =
      -∑ μ, ∑ σ, metricInv g x σ μ * nabla02 g μ (ricM g) x σ l := by
  have hA : ∀ μ ν, (nablaCurv g x μ ν l * metricInv g x) μ ν =
      -(nablaCurv g x μ ν l * metricInv g x) ν μ := by
    intro μ ν
    have h := congrArg (fun M => M ν μ) (H.nablaCurv_inv_antisymm hx μ ν l)
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hC : ∀ μ σ, ∑ ν, nablaCurv g x μ ν l ν σ = nabla02 g μ (ricM g) x σ l :=
    fun μ σ => H.contract hx μ l σ
  calc ∑ σ, ∑ ν, metricInv g x σ ν * ∑ μ, nablaCurv g x μ ν l μ σ
      = ∑ μ, ∑ ν, (nablaCurv g x μ ν l * metricInv g x) μ ν := by
        simp only [Matrix.mul_apply, Fin.sum_univ_four]
        ring
    _ = ∑ μ, ∑ ν, -(nablaCurv g x μ ν l * metricInv g x) ν μ :=
        Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => hA μ ν
    _ = -∑ μ, ∑ σ, (∑ ν, nablaCurv g x μ ν l ν σ) * metricInv g x σ μ := by
        simp only [Matrix.mul_apply, Fin.sum_univ_four]
        ring
    _ = -∑ μ, ∑ σ, metricInv g x σ μ * nabla02 g μ (ricM g) x σ l := by
        refine congrArg (fun t => -t) ?_
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [hC, mul_comm]

/-- The derivative of the scalar curvature: `∂_λ R = g^{σν} ∇_λ R_{σν}`. -/
theorem pd_scal (hx : x ∈ U) (l : Fin 4) :
    pd l (scalarCurv g) x = ∑ σ, ∑ ν, metricInv g x σ ν * nabla02 g l (ricM g) x σ ν := by
  have e : pd l (scalarCurv g) x = ∑ μ, ∑ ν, (metricInv g x μ ν * pd l (fun z => ricci g z μ ν) x
      + ricci g x μ ν * pd l (fun z => metricInv g z μ ν) x) := by
    show pd l (fun z => ∑ μ, ∑ ν, metricInv g z μ ν * ricci g z μ ν) x = _
    rw [pd_fun_sum (f := fun μ z => ∑ ν, metricInv g z μ ν * ricci g z μ ν) _
      (fun μ _ => DifferentiableAt.fun_sum fun ν _ => (H.mdiff_inv hx μ ν).mul (H.diff_ric hx μ ν))]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [pd_fun_sum (f := fun ν z => metricInv g z μ ν * ricci g z μ ν) _
      (fun ν _ => (H.mdiff_inv hx μ ν).mul (H.diff_ric hx μ ν))]
    refine Finset.sum_congr rfl fun ν _ => ?_
    exact pd_fun_mul (H.mdiff_inv hx μ ν) (H.diff_ric hx μ ν) l
  have hdh : ∀ μ ν, pd l (fun z => metricInv g z μ ν) x =
      (-(conn g x l * metricInv g x + metricInv g x * (conn g x l).transpose)) μ ν := by
    intro μ ν
    rw [← H.dinv hx l]
    rfl
  rw [e]
  simp only [hdh, nabla02, ricM, mpd, Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, conn]
  simp only [Fin.sum_univ_four]
  ring

/-- **The twice-contracted Bianchi identity**: `∂_λ R = 2 g^{σμ} ∇_μ R_{σλ}` at every point of
`U`. -/
theorem twice (hx : x ∈ U) (l : Fin 4) :
    pd l (scalarCurv g) x = 2 * ∑ μ, ∑ σ, metricInv g x σ μ * nabla02 g μ (ricM g) x σ l := by
  have hE : ∀ σ ν, nabla02 g l (ricM g) x σ ν =
      nabla02 g ν (ricM g) x σ l - ∑ μ, nablaCurv g x μ ν l μ σ := by
    intro σ ν
    have hB : ∑ μ, (nablaCurv g x l μ ν μ σ + nablaCurv g x μ ν l μ σ
        + nablaCurv g x ν l μ μ σ) = 0 := by
      apply Finset.sum_eq_zero
      intro μ _
      have h := congrArg (fun M => M μ σ) (H.bianchi hx l μ ν)
      simpa only [Matrix.add_apply, Matrix.zero_apply] using h
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hB
    have h3 : ∑ μ, nablaCurv g x ν l μ μ σ = -nabla02 g ν (ricM g) x σ l := by
      rw [← H.contract hx ν l σ, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [nablaCurv_antisymm g x ν l μ, Matrix.neg_apply]
    rw [H.contract hx l ν σ, h3] at hB
    linear_combination hB
  calc pd l (scalarCurv g) x
      = ∑ σ, ∑ ν, metricInv g x σ ν * nabla02 g l (ricM g) x σ ν := H.pd_scal hx l
    _ = ∑ σ, ∑ ν, metricInv g x σ ν * nabla02 g ν (ricM g) x σ l
        - ∑ σ, ∑ ν, metricInv g x σ ν * ∑ μ, nablaCurv g x μ ν l μ σ := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [hE σ ν, mul_sub]
    _ = ∑ μ, ∑ σ, metricInv g x σ μ * nabla02 g μ (ricM g) x σ l
        + ∑ μ, ∑ σ, metricInv g x σ μ * nabla02 g μ (ricM g) x σ l := by
        rw [H.contract_inv hx l, sub_neg_eq_add,
          Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun σ ν => metricInv g x σ ν * nabla02 g ν (ricM g) x σ l)]
    _ = _ := by ring

/-- `∇_μ G_{αβ} = ∇_μ R_{αβ} − ½ (∂_μ R) g_{αβ}` at every point of `U` (metric compatibility). -/
theorem nabla_ein (hx : x ∈ U) (μ : Fin 4) :
    nabla02 g μ (einM g) x =
      nabla02 g μ (ricM g) x - ((1 / 2 : ℝ) * pd μ (scalarCurv g) x) • g x := by
  have e : einM g = fun z => ricM g z - ((1 / 2 : ℝ) * scalarCurv g z) • g z := funext (einM_eq g)
  have hR : MDiff (ricM g) x := fun a b => H.diff_ric hx a b
  have hs : DifferentiableAt ℝ (fun z => (1 / 2 : ℝ) * scalarCurv g z) x :=
    (H.diff_scal hx).const_mul _
  unfold nabla02
  rw [e]
  beta_reduce
  rw [mpd_sub hR (MDiff.smul hs (H.mdiff_g hx)), mpd_smul hs (H.mdiff_g hx),
    pd_const_mul (H.diff_scal hx), H.compat hx μ]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
  abel

/-- Raising both indices commutes with the covariant derivative on `U`:
`∇_μ (g⁻¹ T g⁻¹ᵀ) = g⁻¹ (∇_μ T) g⁻¹ᵀ`. -/
theorem raise (hx : x ∈ U) {T : X4 → Mat} (hT : MDiff T x) (μ : Fin 4) :
    nabla20 g μ (fun z => metricInv g z * T z * (metricInv g z).transpose) x =
      metricInv g x * nabla02 g μ T x * (metricInv g x).transpose := by
  have hi := H.mdiff_inv hx
  unfold nabla20 nabla02
  beta_reduce
  rw [mpd_mul (hi.mul hT) hi.transpose, mpd_mul hi hT, mpd_transpose, H.dinv hx μ]
  simp only [Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-! ## 5. The contracted Bianchi identity for every metric of the class -/

/-- **O2, the contracted Bianchi identity.** For every metric `g` with three continuous
derivatives on an open set `U` (symmetric and invertible at every point of `U`; any signature;
components depending on all four coordinates), the covariant divergence of the raised Einstein
tensor, computed from PROOF-1's definitions, is zero at every point of `U` and for every
component: `∇_μ G^{μν} = 0`. -/
theorem covDiv_einsteinUp_eq_zero (hx : x ∈ U) (ν : Fin 4) :
    covDiv g (einsteinUp g) x ν = 0 := by
  have hS : einsteinUp g = fun z => metricInv g z * einM g z * (metricInv g z).transpose :=
    funext (einsteinUp_eq g)
  have hE : MDiff (einM g) x := fun a b => H.diff_ein hx a b
  rw [covDiv_eq, hS]
  simp only [H.raise hx hE, H.nabla_ein hx]
  have e : ∀ μ, metricInv g x * (nabla02 g μ (ricM g) x
      - ((1 / 2 : ℝ) * pd μ (scalarCurv g) x) • g x) * (metricInv g x).transpose
      = metricInv g x * nabla02 g μ (ricM g) x * (metricInv g x).transpose
        - ((1 / 2 : ℝ) * pd μ (scalarCurv g) x) • (metricInv g x).transpose := by
    intro μ
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, H.inv_mul hx, Matrix.smul_mul,
      Matrix.one_mul]
  simp only [e]
  have hD : ∀ β, ∑ μ, ∑ α, metricInv g x μ α * nabla02 g μ (ricM g) x α β =
      (1 / 2) * pd β (scalarCurv g) x := by
    intro β
    rw [H.twice hx β]
    have hs : ∑ μ, ∑ α, metricInv g x μ α * nabla02 g μ (ricM g) x α β =
        ∑ μ, ∑ σ, metricInv g x σ μ * nabla02 g μ (ricM g) x σ β :=
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => by
        rw [H.inv_apply_symm hx μ α]
    rw [hs]
    ring
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_sub_distrib]
  have e2 : ∑ μ, ∑ β, (∑ α, metricInv g x μ α * nabla02 g μ (ricM g) x α β) * metricInv g x ν β
      = ∑ β, metricInv g x ν β * ∑ μ, ∑ α, metricInv g x μ α * nabla02 g μ (ricM g) x α β := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    ring
  rw [e2]
  simp only [hD]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro β _
  ring

end IsC3MetricOn

/-! ## 6. General relativity's test passes for every metric of the class (comparison side) -/

theorem lower_eq (g T : X4 → Mat) (x : X4) (μ ν : Fin 4) :
    Proofs.KnownFalse.lower g T x μ ν = (g x * T x * (g x).transpose) μ ν := by
  simp only [Proofs.KnownFalse.lower, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  ring

theorem grSource_eq (κ : ℝ) (g : X4 → Mat) (z : X4) :
    Proofs.GRConservation.grSource κ g z =
      (1 / κ) • (metricInv g z * einM g z * (metricInv g z).transpose) := by
  ext μ ν
  simp only [Proofs.GRConservation.grSource, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    einsteinUp_eq]
  ring

namespace IsC3MetricOn

variable {U : Set X4} {g : X4 → Mat} (H : IsC3MetricOn U g)
include H

variable {x : X4}

/-- The source `T = G/κ` satisfies Einstein's equations `G_{μν} = κ T_{μν}` at every point of
`U`, for every `κ ≠ 0`. -/
theorem einstein_eq_kappa_lower_grSource {κ : ℝ} (hκ : κ ≠ 0) (hx : x ∈ U) (μ ν : Fin 4) :
    einstein g x μ ν =
      κ * Proofs.KnownFalse.lower g (Proofs.GRConservation.grSource κ g) x μ ν := by
  have hm : g x * ((1 / κ) • (metricInv g x * einM g x * (metricInv g x).transpose))
      * (g x).transpose = (1 / κ) • einM g x := by
    have h1 : g x * (metricInv g x * einM g x * (metricInv g x).transpose) * (g x).transpose
        = einM g x := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, H.mul_inv hx, Matrix.one_mul, Matrix.mul_assoc,
        ← Matrix.transpose_mul, H.mul_inv hx, Matrix.transpose_one, Matrix.mul_one]
    rw [Matrix.mul_smul, Matrix.smul_mul, h1]
  rw [lower_eq, grSource_eq, hm, Matrix.smul_apply, smul_eq_mul]
  simp only [einM, Matrix.of_apply]
  field_simp

/-- Every source read from the metric by Einstein's equations `G_{μν} = κ T_{μν}` at a point of
`U` is `G/κ` there: the source is fixed by the metric. -/
theorem source_read {κ : ℝ} (hκ : κ ≠ 0) (hx : x ∈ U) (T : X4 → Mat)
    (hT : ∀ μ ν, einstein g x μ ν = κ * Proofs.KnownFalse.lower g T x μ ν) :
    T x = Proofs.GRConservation.grSource κ g x := by
  have hE : einM g x = κ • (g x * T x * (g x).transpose) := by
    ext μ ν
    rw [Matrix.smul_apply, smul_eq_mul, ← lower_eq]
    exact hT μ ν
  have hm : metricInv g x * (g x * T x * (g x).transpose) * (metricInv g x).transpose = T x := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, H.inv_mul hx, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.transpose_mul, H.inv_mul hx, Matrix.transpose_one, Matrix.mul_one]
  rw [grSource_eq, hE, Matrix.mul_smul, Matrix.smul_mul, hm, smul_smul, one_div,
    inv_mul_cancel₀ hκ, one_smul]

/-- **O2, general relativity's test for every metric.** For every metric `g` with three
continuous derivatives on an open set `U` (symmetric and invertible at every point of `U`) and
every `κ ≠ 0`: the source Einstein's equations read from the metric, `T = G/κ`, passes general
relativity's test of conservation (`GRConserves`: `G_{μν} = κ T_{μν}` and `∇_μ T^{μν} = 0`) at
every point of `U`; and so does every source read from the metric by `G = κT` on `U`. The test
puts no condition on a metric of the class. -/
theorem gr_conserves_every_metric {κ : ℝ} (hκ : κ ≠ 0) :
    Proofs.GRConservation.GRConserves κ g (Proofs.GRConservation.grSource κ g) U ∧
    ∀ T : X4 → Mat,
      (∀ x ∈ U, ∀ μ ν, einstein g x μ ν = κ * Proofs.KnownFalse.lower g T x μ ν) →
      Proofs.GRConservation.GRConserves κ g T U := by
  have hsrc : Proofs.GRConservation.GRConserves κ g (Proofs.GRConservation.grSource κ g) U :=
    ⟨fun x hx μ ν => H.einstein_eq_kappa_lower_grSource hκ hx μ ν,
      fun x hx ν => by
        rw [Proofs.GRConservation.covDiv_grSource, H.covDiv_einsteinUp_eq_zero hx ν, zero_div]⟩
  refine ⟨hsrc, fun T hT => ⟨hT, fun x hx ν => ?_⟩⟩
  have hev : T =ᶠ[𝓝 x] Proofs.GRConservation.grSource κ g := by
    filter_upwards [H.isOpen.mem_nhds hx] with y hy
    exact H.source_read hκ hy T (hT y hy)
  rw [Proofs.GRConservation.covDiv_congr _ _ _ x hev ν]
  exact hsrc.2 x hx ν

end IsC3MetricOn

/-- PROOF-1's smooth metrics on an open set are in the class: `IsMetricOn s g` (every component
C^∞ on `s`, symmetric and `det g ≠ 0` at every point of `s`) with `s` open gives
`IsC3MetricOn s g`. -/
theorem IsC3MetricOn.of_isMetricOn {s : Set X4} {g : X4 → Mat} (hs : IsOpen s)
    (hg : IsMetricOn s g) : IsC3MetricOn s g :=
  ⟨hs, fun i j => (hg.1 i j).of_le (WithTop.coe_le_coe.mpr le_top), hg.2.1, hg.2.2⟩

/-- **O2, the headline, with every hypothesis written out.** For every open set `U` of the
coordinate space and every `g` whose components have three continuous derivatives on `U`, with
`g` symmetric and `det g ≠ 0` at every point of `U`: `∇_μ G^{μν} = 0` at every point of `U` for
every `ν`, and for every `κ ≠ 0` the source `T = G/κ` passes general relativity's test on `U`
(`GRConserves`), as does every source read from `g` by `G = κT` on `U`. -/
theorem gr_test_passes_every_metric {U : Set X4} {g : X4 → Mat} (hU : IsOpen U)
    (hg : ∀ i j, ContDiffOn ℝ 3 (fun x => g x i j) U)
    (hsymm : ∀ x ∈ U, (g x).transpose = g x) (hdet : ∀ x ∈ U, (g x).det ≠ 0)
    {κ : ℝ} (hκ : κ ≠ 0) :
    (∀ x ∈ U, ∀ ν, covDiv g (einsteinUp g) x ν = 0) ∧
      Proofs.GRConservation.GRConserves κ g (Proofs.GRConservation.grSource κ g) U ∧
      ∀ T : X4 → Mat,
        (∀ x ∈ U, ∀ μ ν, einstein g x μ ν = κ * Proofs.KnownFalse.lower g T x μ ν) →
        Proofs.GRConservation.GRConserves κ g T U := by
  have H : IsC3MetricOn U g := ⟨hU, hg, hsymm, hdet⟩
  exact ⟨fun _ hx ν => H.covDiv_einsteinUp_eq_zero hx ν, H.gr_conserves_every_metric hκ⟩

end Proofs.BianchiGeneral

/-! ## 7. Axioms of every theorem -/

#print axioms Proofs.BianchiGeneral.pd_fun_add
#print axioms Proofs.BianchiGeneral.pd_fun_sub
#print axioms Proofs.BianchiGeneral.pd_fun_neg
#print axioms Proofs.BianchiGeneral.pd_fun_mul
#print axioms Proofs.BianchiGeneral.pd_const_mul
#print axioms Proofs.BianchiGeneral.pd_const
#print axioms Proofs.BianchiGeneral.pd_fun_sum
#print axioms Proofs.BianchiGeneral.contDiffOn_pd
#print axioms Proofs.BianchiGeneral.differentiableAt_of_contDiffOn
#print axioms Proofs.BianchiGeneral.pd_pd_comm
#print axioms Proofs.BianchiGeneral.contDiffOn_det
#print axioms Proofs.BianchiGeneral.contDiffOn_adjugate
#print axioms Proofs.BianchiGeneral.metricInv_apply_eq
#print axioms Proofs.BianchiGeneral.contDiffOn_metricInv
#print axioms Proofs.BianchiGeneral.MDiff.add
#print axioms Proofs.BianchiGeneral.MDiff.sub
#print axioms Proofs.BianchiGeneral.MDiff.mul
#print axioms Proofs.BianchiGeneral.MDiff.transpose
#print axioms Proofs.BianchiGeneral.MDiff.smul
#print axioms Proofs.BianchiGeneral.mpd_add
#print axioms Proofs.BianchiGeneral.mpd_sub
#print axioms Proofs.BianchiGeneral.mpd_neg
#print axioms Proofs.BianchiGeneral.mpd_mul
#print axioms Proofs.BianchiGeneral.mpd_transpose
#print axioms Proofs.BianchiGeneral.mpd_smul
#print axioms Proofs.BianchiGeneral.mpd_congr
#print axioms Proofs.BianchiGeneral.mpd_const
#print axioms Proofs.BianchiGeneral.conn_eq
#print axioms Proofs.BianchiGeneral.curv_eq
#print axioms Proofs.BianchiGeneral.curv_antisymm
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.inv_C3
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.dg_C2
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.chr_C2
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.dchr_C1
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.chr_C1
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.riem_C1
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.ric_C1
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.scal_C1
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.ein_C1
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.mdiff_g
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.mdiff_inv
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.mdiff_dg
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.mdiff_conn
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.mdiff_dconn
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.mdiff_curv
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.diff_ric
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.diff_riem
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.diff_scal
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.diff_ein
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.inv_mul
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.mul_inv
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.inv_symm
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.g_apply_symm
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.pd_g_symm
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.christoffel_symm
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.compat
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.dinv
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.ddg_comm
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.lowered_curv
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.curv_inv_antisymm
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.ddconn_comm
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.dcurv
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.bianchi_matrix
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.bianchi
#print axioms Proofs.BianchiGeneral.nablaCurv_antisymm
#print axioms Proofs.BianchiGeneral.covDiv_eq
#print axioms Proofs.BianchiGeneral.einM_eq
#print axioms Proofs.BianchiGeneral.einsteinUp_eq
#print axioms Proofs.BianchiGeneral.transpose_form
#print axioms Proofs.BianchiGeneral.sum_smul_antisymm
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.inv_apply_symm
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.contract
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.nablaCurv_inv_antisymm
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.contract_inv
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.pd_scal
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.twice
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.nabla_ein
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.raise
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.covDiv_einsteinUp_eq_zero
#print axioms Proofs.BianchiGeneral.lower_eq
#print axioms Proofs.BianchiGeneral.grSource_eq
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.einstein_eq_kappa_lower_grSource
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.source_read
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.gr_conserves_every_metric
#print axioms Proofs.BianchiGeneral.IsC3MetricOn.of_isMetricOn
#print axioms Proofs.BianchiGeneral.gr_test_passes_every_metric
