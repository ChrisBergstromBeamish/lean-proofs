import Mathlib
import Proofs.ConservationDoesNotImplyEinstein
import Proofs.GRConservation
import Proofs.BianchiGeneral
import Proofs.ConservationGeneral

/-!
# Conservation does not give Einstein's equations; GR's test does not give conservation

Module `Proofs.General.DoesNotImply` (LEAN-D1). Imports Mathlib, PROOF-1's
`Proofs.ConservationDoesNotImplyEinstein` (the coordinate formulas and the statements under test),
`Proofs.GRConservation` (`GRConserves`, `grSource`), `Proofs.BianchiGeneral` (the class
`IsC3MetricOn` and the contracted Bianchi identity for every metric of it, O2) and
`Proofs.ConservationGeneral` (`ConservedOn`, `ClockStepOn`, `static_conserved_only_without_gravity`,
O5). No existing file is changed.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem; each rests on `propext`, `Classical.choice` and
`Quot.sound` only.

The author (3 December 2026), word for word: "Every lean proof must prove that it is general."
On a counterexample: "It must cover N bodies of arbitrary shape."

## T1. Conservation and the contracted Bianchi identity do not give Einstein's equations

The class: every metric `g` of O2's class on an open set `U` of the coordinate space
(`IsC3MetricOn U g`: three continuous derivatives of every component on `U`, symmetric and
`det g ≠ 0` at every point of `U`; any signature; components that depend on all four coordinates;
no region named). For every `κ ≠ 0`, every `Λ` and every real `c` with `κ·c ≠ Λ`, the source
`T = G/κ + c·g⁻¹` (upper indices, `shiftedSource`):

* has zero covariant divergence at every point of `U` (`covDiv_shiftedSource`; its new step is
  metric compatibility, `covDiv_metricInv`: the covariant divergence of `g⁻¹` is zero, for every
  metric of the class);
* is symmetric at every point of `U` (`shiftedSource_symm`, from the symmetry of the Ricci tensor
  for every metric of the class, `ricci_symm`) and its components have one continuous derivative
  on `U`;
* and the curvature has zero covariant divergence at every point of `U` (O2);

and Einstein's equations with `κ` and `Λ` fail at every point of `U`: the difference is
`κT_{μν} − Λg_{μν} − G_{μν} = (κc − Λ)·g_{μν}` exactly, at every point and for every component
(`einstein_gap`), and `g` is not zero at any point of `U`. The headline is
`conservation_and_bianchi_do_not_give_einstein`.

The class covers every arrangement of bodies whose metric is in O2's class: for each, a source of
this form exists, is conserved in general relativity's sense, and Einstein's equations fail for it
at every point.

Then PROOF-1's statements under test are false for every `κ` and `Λ`
(`not_conservationAndBianchiImplyEinsteinLambda`,
`not_conservationAndBianchiImplyEinsteinLorentzian`, and, at `Λ = 0`,
`not_conservationAndBianchiImplyEinstein`), by members of the class. For `κ ≠ 0`: the
constant metric `η = diag(−1, 1, 1, 1)` (`eta_mem_class`), with the source of the class. For
`κ = 0`: Einstein's equations do not contain the source, and the statement under test says that
every metric has `G = −Λg`; `η` has `G = 0`, so a member whose curvature is not of that form is
needed, and PROOF-1's computed member `flrwT2` (in the class by `IsC3MetricOn.of_isMetricOn`) is
used, as a member only.

## T2. General relativity's test does not give conservation, for N bodies

The author's words: "It must cover N bodies of arbitrary shape."

The class: every still arrangement whose clock rate `f` (positive, three continuous derivatives on
an open set `V` of places) and spatial rulers `h` (symmetric, positive definite, three continuous
derivatives on `V`) make the metric `−C²f² dt² + h` (`arrangementMetric`). No body, centre, number
of bodies, symmetry of the arrangement or region named by `L` is in a hypothesis: the bodies enter
only through `f` and `h`, on any open set `V`.

* (i) The metric is in O2's class on the open set of coordinates whose place lies in `V`
  (`arrangementMetric_mem_class`), so general relativity's test passes there for `T = G/κ`
  (`gr_test_passes_every_metric`).
* (ii) With the acceleration that holds an observer on a platform, `g = C²∇f` (the clock step,
  `ClockStepOn`, `clockStep_holdingAcc`; every acceleration with the clock step is this one,
  `clockStep_unique`), the amount `𝓜` held as the one fixed number in every observer's law is not
  conserved on any open set of moments and places of `V` where `∇f ≠ 0` somewhere
  (`not_conserved_where_force`, from `static_conserved_only_without_gravity`).

The joined theorem: `gr_test_passes_and_amount_not_conserved`.

## Premises, with their labels

* PROOF-1's coordinate formulas (`pd`, `metricInv`, `christoffel`, `riemann`, `ricci`,
  `scalarCurv`, `einstein`, `einsteinUp`, `covDiv`, `lower`): DEFINITION (mathematics).
* O2's class `IsC3MetricOn`: DEFINITION.
* `arrangementMetric`, `placeOf`, `stillClock`, `holdingAcc`: DEFINITION (the brief's class of
  still arrangements; `C` is the setting's constant `S.c`).
* `Setting` (`G > 0`, `C > 0`, `𝓜 > 0`), `ConservedOn`: DEFINITION (axiom A3, item 3).
* `ClockStepOn`: HINT (premise 3, the clock step on the grid's ruler along the force).
* `GRConserves`, `grSource`, Einstein's equations and PROOF-1's statements under test
  (`ConservationAndBianchiImplyEinsteinLambda`, `ConservationAndBianchiImplyEinsteinLorentzian`):
  IMPORT, comparison side. Stated, never assumed; no theorem here has them as a premise.
* Mathlib (mathematics): calculus, the symmetry of second derivatives, the determinant along a
  row, the determinant of a positive definite matrix is positive.
* No OBSERVED premise.

## What the module does not show

* It does not say which metric or which source nature has. T1 and T2 are statements about every
  member of their classes.
* Metrics without three continuous derivatives are outside the class (REV-7, R7-09).
* One coordinate chart; one time coordinate and three distance coordinates (the author's allowed
  case).
-/

open Filter
open scoped Topology

namespace Proofs.General.DoesNotImply

open Proofs.KnownFalse
open Proofs.BianchiGeneral
open Proofs.GRConservation
open Proofs.ConservationGeneral
open Proofs.KnownFalse.HiddenStaticConstant
open Proofs.FieldEquations

/-! ## 1. Metric compatibility: the covariant divergence of the inverse metric is zero -/

section MetricClass

variable {U : Set X4} {g : X4 → Mat} {x : X4}

/-- `∇_μ g^{ab} = 0` as a matrix, at every point of `U`, for every metric of the class. -/
theorem nabla20_metricInv (H : IsC3MetricOn U g) (hx : x ∈ U) (μ : Fin 4) :
    nabla20 g μ (metricInv g) x = 0 := by
  unfold nabla20
  rw [H.dinv hx μ]
  abel

/-- **Metric compatibility.** The covariant divergence of the inverse metric is zero at every
point of `U`, for every metric of O2's class: `∇_μ g^{μν} = 0`. -/
theorem covDiv_metricInv (H : IsC3MetricOn U g) (hx : x ∈ U) (ν : Fin 4) :
    covDiv g (metricInv g) x ν = 0 := by
  rw [covDiv_eq]
  simp [nabla20_metricInv H hx]

/-- The covariant divergence is linear in the tensor: `∇·(S + c S') = ∇·S + c ∇·S'`, where the
components of `S` and `S'` are differentiable at `x`. -/
theorem covDiv_add_smul (g S S' : X4 → Mat) (x : X4) (c : ℝ)
    (hS : ∀ a b, DifferentiableAt ℝ (fun y => S y a b) x)
    (hS' : ∀ a b, DifferentiableAt ℝ (fun y => S' y a b) x) (ν : Fin 4) :
    covDiv g (fun y => S y + c • S' y) x ν = covDiv g S x ν + c * covDiv g S' x ν := by
  have hpd : ∀ μ, pd μ (fun y => S y μ ν + c * S' y μ ν) x
      = pd μ (fun y => S y μ ν) x + c * pd μ (fun y => S' y μ ν) x := by
    intro μ
    rw [Proofs.BianchiGeneral.pd_fun_add (hS μ ν) ((hS' μ ν).const_mul c),
      Proofs.BianchiGeneral.pd_const_mul (hS' μ ν)]
  simp only [covDiv, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hpd]
  simp only [Fin.sum_univ_four]
  ring

/-- The components of the raised Einstein tensor are differentiable at every point of `U`. -/
theorem diff_einsteinUp (H : IsC3MetricOn U g) (hx : x ∈ U) (μ ν : Fin 4) :
    DifferentiableAt ℝ (fun y => einsteinUp g y μ ν) x := by
  simp only [einsteinUp, Matrix.of_apply]
  exact DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
    ((H.mdiff_inv hx μ α).mul (H.mdiff_inv hx ν β)).mul (H.diff_ein hx α β)

/-- The components of the raised Einstein tensor have one continuous derivative on `U`. -/
theorem einsteinUp_C1 (H : IsC3MetricOn U g) (μ ν : Fin 4) :
    ContDiffOn ℝ 1 (fun y => einsteinUp g y μ ν) U := by
  simp only [einsteinUp, Matrix.of_apply]
  exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
    (((H.inv_C3 μ α).of_le (by norm_num)).mul ((H.inv_C3 ν β).of_le (by norm_num))).mul
      (H.ein_C1 α β)

end MetricClass

/-! ## 2. The source of the class: `T = G/κ + c·g⁻¹` -/

/-- The source `T^{μν} = G^{μν}/κ + c·g^{μν}`, with both indices upper, as `covDiv` takes it. A
definition. -/
noncomputable def shiftedSource (κ c : ℝ) (g : X4 → Mat) : X4 → Mat :=
  fun y => grSource κ g y + c • metricInv g y

section Source

variable {U : Set X4} {g : X4 → Mat} {x : X4}

/-- **The source is conserved in general relativity's sense.** For every metric of the class,
every `κ` and every `c`: `∇_μ T^{μν} = 0` at every point of `U`. -/
theorem covDiv_shiftedSource (κ c : ℝ) (H : IsC3MetricOn U g) (hx : x ∈ U) (ν : Fin 4) :
    covDiv g (shiftedSource κ c g) x ν = 0 := by
  have hG : ∀ a b, DifferentiableAt ℝ (fun y => grSource κ g y a b) x := by
    intro a b
    simp only [grSource, Matrix.of_apply]
    simpa only [div_eq_mul_inv] using (diff_einsteinUp H hx a b).mul_const κ⁻¹
  unfold shiftedSource
  rw [covDiv_add_smul g _ _ x c hG (H.mdiff_inv hx) ν, covDiv_grSource,
    H.covDiv_einsteinUp_eq_zero hx ν, covDiv_metricInv H hx ν]
  simp

/-- The source with both indices lowered: `κT_{μν} = G_{μν} + κc·g_{μν}` at every point of `U`. -/
theorem kappa_lower_shiftedSource {κ : ℝ} (hκ : κ ≠ 0) (c : ℝ) (H : IsC3MetricOn U g)
    (hx : x ∈ U) (μ ν : Fin 4) :
    κ * lower g (shiftedSource κ c g) x μ ν = einstein g x μ ν + κ * c * g x μ ν := by
  have h1 := H.einstein_eq_kappa_lower_grSource hκ hx μ ν
  have h2 : lower g (metricInv g) x μ ν = g x μ ν := by
    rw [lower_eq, H.mul_inv hx, Matrix.one_mul, H.symm x hx]
  have hl : lower g (shiftedSource κ c g) x μ ν =
      lower g (grSource κ g) x μ ν + c * lower g (metricInv g) x μ ν := by
    simp only [lower, shiftedSource, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four]
    ring
  rw [hl, h2, mul_add, ← h1]
  ring

/-- **The gap in Einstein's equations, exactly.** For every metric of the class, every `κ ≠ 0`,
every `Λ` and every `c`, at every point of `U` and for every component:
`κT_{μν} − Λg_{μν} − G_{μν} = (κc − Λ)·g_{μν}`. -/
theorem einstein_gap {κ : ℝ} (hκ : κ ≠ 0) (c Λ : ℝ) (H : IsC3MetricOn U g) (hx : x ∈ U)
    (μ ν : Fin 4) :
    κ * lower g (shiftedSource κ c g) x μ ν - Λ * g x μ ν - einstein g x μ ν =
      (κ * c - Λ) * g x μ ν := by
  rw [kappa_lower_shiftedSource hκ c H hx μ ν]
  ring

/-- **Einstein's equations fail at every point.** For every metric of the class, every `κ ≠ 0`,
every `Λ` and every `c` with `κc ≠ Λ`: at every point of `U` some component has
`G_{μν} ≠ κT_{μν} − Λg_{μν}` (the metric is not zero at any point of `U`, since `det g ≠ 0`). -/
theorem einstein_fails {κ c Λ : ℝ} (hκ : κ ≠ 0) (hc : κ * c ≠ Λ) (H : IsC3MetricOn U g)
    (hx : x ∈ U) :
    ∃ μ ν, einstein g x μ ν ≠ κ * lower g (shiftedSource κ c g) x μ ν - Λ * g x μ ν := by
  by_contra hall
  simp only [not_exists, ne_eq, not_not] at hall
  have hk : κ * c - Λ ≠ 0 := sub_ne_zero.mpr hc
  have hg0 : g x = 0 := by
    ext μ ν
    have e := einstein_gap hκ c Λ H hx μ ν
    rw [← hall μ ν, sub_self] at e
    simpa [hk] using e.symm
  have hd := H.det_ne x hx
  rw [hg0, Matrix.det_zero] at hd
  exact hd rfl

end Source

/-! ## 3. The Ricci tensor is symmetric for every metric of the class -/

section Ricci

variable {U : Set X4} {g : X4 → Mat} {x : X4}

/-- `∂_c g⁻¹ = −g⁻¹ (∂_c g) g⁻¹` at every point of `U`. -/
theorem mpd_metricInv (H : IsC3MetricOn U g) (hx : x ∈ U) (c : Fin 4) :
    mpd c (metricInv g) x = -(metricInv g x * mpd c g x * metricInv g x) := by
  have hev : (fun z => metricInv g z * g z) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [H.isOpen.mem_nhds hx] with y hy
    exact H.inv_mul hy
  have hprod := mpd_congr hev c
  rw [mpd_const, mpd_mul (H.mdiff_inv hx) (H.mdiff_g hx)] at hprod
  calc mpd c (metricInv g) x = mpd c (metricInv g) x * (g x * metricInv g x) := by
        rw [H.mul_inv hx, Matrix.mul_one]
    _ = (mpd c (metricInv g) x * g x) * metricInv g x := by rw [Matrix.mul_assoc]
    _ = (-(metricInv g x * mpd c g x)) * metricInv g x := by
        rw [eq_neg_of_add_eq_zero_left hprod]
    _ = _ := by rw [Matrix.neg_mul]

/-- The contracted connection: `Σ_a Γ^a_{aσ} = ½ tr(g⁻¹ ∂_σ g)` at every point of `U`. -/
theorem trace_conn (H : IsC3MetricOn U g) (hx : x ∈ U) (σ : Fin 4) :
    ∑ a, christoffel g x a a σ = (1 / 2 : ℝ) * Matrix.trace (metricInv g x * mpd σ g x) := by
  have h1 : metricInv g x * mpd σ g x =
      metricInv g x * ((conn g x σ).transpose * g x) + conn g x σ := by
    rw [H.compat hx σ, Matrix.mul_add, ← Matrix.mul_assoc (metricInv g x) (g x), H.inv_mul hx,
      Matrix.one_mul]
  have h2 : Matrix.trace (metricInv g x * ((conn g x σ).transpose * g x)) =
      Matrix.trace (conn g x σ) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, H.mul_inv hx,
      Matrix.one_mul, Matrix.trace_transpose]
  have h3 : Matrix.trace (conn g x σ) = ∑ a, christoffel g x a a σ := by
    simp only [Matrix.trace, Matrix.diag, conn, Matrix.of_apply]
    exact Finset.sum_congr rfl fun a _ => H.christoffel_symm hx a σ a
  rw [h1, Matrix.trace_add, h2, h3]
  ring

/-- The partial derivative of a trace is the trace of the partial derivative. -/
theorem pd_trace {M : X4 → Mat} (hM : MDiff M x) (k : Fin 4) :
    pd k (fun y => Matrix.trace (M y)) x = Matrix.trace (mpd k M x) := by
  simp only [Matrix.trace, Matrix.diag]
  rw [Proofs.BianchiGeneral.pd_fun_sum (f := fun a y => M y a a) _ (fun a _ => hM a a)]
  rfl

/-- `∂_ν Σ_a Γ^a_{aσ} = ∂_σ Σ_a Γ^a_{aν}` at every point of `U`. -/
theorem pd_trace_conn_symm (H : IsC3MetricOn U g) (hx : x ∈ U) (σ ν : Fin 4) :
    pd ν (fun y => ∑ a, christoffel g y a a σ) x =
      pd σ (fun y => ∑ a, christoffel g y a a ν) x := by
  have hev : ∀ s, (fun y => ∑ a, christoffel g y a a s) =ᶠ[𝓝 x]
      fun y => (1 / 2 : ℝ) * Matrix.trace (metricInv g y * mpd s g y) := by
    intro s
    filter_upwards [H.isOpen.mem_nhds hx] with y hy
    exact trace_conn H hy s
  have hM : ∀ s, MDiff (fun y => metricInv g y * mpd s g y) x := fun s =>
    (H.mdiff_inv hx).mul (H.mdiff_dg hx s)
  have hD : ∀ s k, pd k (fun y => (1 / 2 : ℝ) * Matrix.trace (metricInv g y * mpd s g y)) x =
      (1 / 2 : ℝ) * (-Matrix.trace (metricInv g x * mpd k g x * (metricInv g x * mpd s g x))
        + Matrix.trace (metricInv g x * mpd k (mpd s g) x)) := by
    intro s k
    have hdt : DifferentiableAt ℝ (fun y => Matrix.trace (metricInv g y * mpd s g y)) x := by
      simp only [Matrix.trace, Matrix.diag]
      exact DifferentiableAt.fun_sum fun a _ => hM s a a
    rw [Proofs.BianchiGeneral.pd_const_mul hdt, pd_trace (hM s) k,
      mpd_mul (H.mdiff_inv hx) (H.mdiff_dg hx s), mpd_metricInv H hx k, Matrix.trace_add,
      Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc (metricInv g x * mpd k g x)]
  rw [Proofs.GRConservation.pd_congr (hev σ) ν, Proofs.GRConservation.pd_congr (hev ν) σ, hD, hD,
    H.ddg_comm hx ν σ, Matrix.trace_mul_comm (metricInv g x * mpd ν g x)]

/-- **The Ricci tensor is symmetric**, `R_{σν} = R_{νσ}`, at every point of `U`, for every metric
of the class. -/
theorem ricci_symm (H : IsC3MetricOn U g) (hx : x ∈ U) (σ ν : Fin 4) :
    ricci g x σ ν = ricci g x ν σ := by
  have e : ∀ s n, ricci g x s n =
      ∑ a, pd a (fun y => christoffel g y a n s) x
        - pd n (fun y => ∑ a, christoffel g y a a s) x
        + ∑ a, ∑ l, christoffel g x a a l * christoffel g x l n s
        - ∑ a, ∑ l, christoffel g x a n l * christoffel g x l a s := by
    intro s n
    rw [Proofs.BianchiGeneral.pd_fun_sum (f := fun a y => christoffel g y a a s) _
      (fun a _ => differentiableAt_of_contDiffOn H.isOpen (H.chr_C1 a a s) le_rfl hx)]
    simp only [ricci, riemann, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hA : ∀ a, pd a (fun y => christoffel g y a ν σ) x =
      pd a (fun y => christoffel g y a σ ν) x := by
    intro a
    apply Proofs.GRConservation.pd_congr
    filter_upwards [H.isOpen.mem_nhds hx] with y hy
    exact H.christoffel_symm hy a ν σ
  have hC : ∑ a, ∑ l, christoffel g x a a l * christoffel g x l ν σ =
      ∑ a, ∑ l, christoffel g x a a l * christoffel g x l σ ν :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by
      rw [H.christoffel_symm hx l ν σ]
  have hD : ∑ a, ∑ l, christoffel g x a ν l * christoffel g x l a σ =
      ∑ a, ∑ l, christoffel g x a σ l * christoffel g x l a ν := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
    rw [H.christoffel_symm hx l ν a, H.christoffel_symm hx a l σ]
    ring
  rw [e σ ν, e ν σ, pd_trace_conn_symm H hx σ ν, hC, hD, Finset.sum_congr rfl fun a _ => hA a]

/-- The Einstein tensor is symmetric at every point of `U`. -/
theorem einstein_symm (H : IsC3MetricOn U g) (hx : x ∈ U) (μ ν : Fin 4) :
    einstein g x μ ν = einstein g x ν μ := by
  simp only [einstein]
  rw [ricci_symm H hx μ ν, H.g_apply_symm hx μ ν]

/-- The raised Einstein tensor is symmetric at every point of `U`. -/
theorem einsteinUp_symm (H : IsC3MetricOn U g) (hx : x ∈ U) :
    (einsteinUp g x).transpose = einsteinUp g x := by
  ext μ ν
  simp only [Matrix.transpose_apply, einsteinUp, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [einstein_symm H hx β α]
  ring

/-- **The source of the class is symmetric** at every point of `U`, for every `κ` and `c`. -/
theorem shiftedSource_symm (κ c : ℝ) (H : IsC3MetricOn U g) (hx : x ∈ U) :
    (shiftedSource κ c g x).transpose = shiftedSource κ c g x := by
  have hG : (grSource κ g x).transpose = grSource κ g x := by
    ext μ ν
    simp only [Matrix.transpose_apply, grSource, Matrix.of_apply]
    rw [← Matrix.transpose_apply (einsteinUp g x) μ ν, einsteinUp_symm H hx]
  simp only [shiftedSource, Matrix.transpose_add, Matrix.transpose_smul, hG, H.inv_symm hx]

/-- The components of the source of the class have one continuous derivative on `U`. -/
theorem shiftedSource_C1 (κ c : ℝ) (H : IsC3MetricOn U g) (i j : Fin 4) :
    ContDiffOn ℝ 1 (fun y => shiftedSource κ c g y i j) U := by
  simp only [shiftedSource, grSource, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  exact ((einsteinUp_C1 H i j).div_const κ).add
    (contDiffOn_const.mul ((H.inv_C3 i j).of_le (by norm_num)))

end Ricci

/-! ## 4. T1, the headline -/

/-- **T1. Conservation and the contracted Bianchi identity do not give Einstein's equations, for
every metric of O2's class.** For every `κ ≠ 0`, every `Λ`, every real `c` with `κc ≠ Λ`, every
open set `U` of the coordinate space and every metric `g` of the class on `U`
(`IsC3MetricOn U g`), the source `T = G/κ + c·g⁻¹` (upper indices):

* has zero covariant divergence at every point of `U` (`∇_μ T^{μν} = 0`);
* while the curvature has zero covariant divergence at every point of `U` (`∇_μ G^{μν} = 0`);
* is symmetric at every point of `U`, and its components have one continuous derivative on `U`;
* and Einstein's equations with `κ` and `Λ` fail at every point of `U`: the difference
  `κT_{μν} − Λg_{μν} − G_{μν}` is exactly `(κc − Λ)·g_{μν}` at every point and for every
  component, and at every point some component of it is not zero.

Class: every metric of O2's class (any signature, components depending on all four coordinates,
any arrangement of any number of bodies whose metric is in the class, no region named). Labels:
`IsC3MetricOn` and the coordinate formulas DEFINITION; Einstein's equations IMPORT, comparison
side, appearing only in the conclusion that they fail. -/
theorem conservation_and_bianchi_do_not_give_einstein {κ Λ c : ℝ} (hκ : κ ≠ 0)
    (hc : κ * c ≠ Λ) {U : Set X4} {g : X4 → Mat} (H : IsC3MetricOn U g) :
    (∀ x ∈ U, ∀ ν, covDiv g (shiftedSource κ c g) x ν = 0) ∧
    (∀ x ∈ U, ∀ ν, covDiv g (einsteinUp g) x ν = 0) ∧
    (∀ x ∈ U, (shiftedSource κ c g x).transpose = shiftedSource κ c g x) ∧
    (∀ i j, ContDiffOn ℝ 1 (fun y => shiftedSource κ c g y i j) U) ∧
    (∀ x ∈ U, ∀ μ ν, κ * lower g (shiftedSource κ c g) x μ ν - Λ * g x μ ν
        - einstein g x μ ν = (κ * c - Λ) * g x μ ν) ∧
    (∀ x ∈ U, ∃ μ ν,
      einstein g x μ ν ≠ κ * lower g (shiftedSource κ c g) x μ ν - Λ * g x μ ν) :=
  ⟨fun _ hx ν => covDiv_shiftedSource κ c H hx ν,
    fun _ hx ν => H.covDiv_einsteinUp_eq_zero hx ν,
    fun _ hx => shiftedSource_symm κ c H hx,
    shiftedSource_C1 κ c H,
    fun _ hx μ ν => einstein_gap hκ c Λ H hx μ ν,
    fun _ hx => einstein_fails hκ hc H hx⟩

/-! ## 5. PROOF-1's statements under test are false for every `κ` and `Λ`, by members of the
class -/

/-- `η = diag(−1, 1, 1, 1)`, constant, is a member of O2's class on all of the coordinate space. -/
theorem eta_mem_class : IsC3MetricOn Set.univ (fun _ : X4 => eta) := by
  refine ⟨isOpen_univ, fun _ _ => contDiffOn_const, fun _ _ => ?_, fun _ _ => ?_⟩
  · show eta.transpose = eta
    unfold eta
    exact Matrix.diagonal_transpose _
  · show eta.det ≠ 0
    unfold eta
    norm_num [Matrix.det_diagonal, Fin.prod_univ_four]

theorem eta_isMetricOn : IsMetricOn Proofs.KnownFalse.U (fun _ : X4 => eta) :=
  ⟨fun _ _ => contDiffOn_const, fun x _ => eta_mem_class.symm x (Set.mem_univ x),
    fun x _ => eta_mem_class.det_ne x (Set.mem_univ x)⟩

theorem eta_isLorentzianOn : IsLorentzianOn Proofs.KnownFalse.U (fun _ : X4 => eta) :=
  ⟨eta_isMetricOn, fun _ _ => ⟨1, by simp, by simp⟩⟩

/-- For `η` the source of the class is the constant `c·η⁻¹`. -/
theorem shiftedSource_eta (κ c : ℝ) :
    shiftedSource κ c (fun _ : X4 => eta) = fun _ => c • eta⁻¹ := by
  funext y
  have h0 : grSource κ (fun _ : X4 => eta) y = 0 := by
    ext μ ν
    simp [grSource, einsteinUp, einstein_minkowski]
  simp [shiftedSource, h0, metricInv]

/-- With `κ = 0` the source of the class is `c·g⁻¹`: the term `G/κ` is zero in this arithmetic, and
Einstein's equations with `κ = 0` do not contain the source. -/
theorem shiftedSource_kappa_zero (c : ℝ) (g : X4 → Mat) :
    shiftedSource 0 c g = fun y => c • metricInv g y := by
  funext y
  have h0 : grSource 0 g y = 0 := by
    ext μ ν
    simp [grSource]
  simp [shiftedSource, h0]

/-- A metric and a source that meet every hypothesis of PROOF-1's statements under test on its
set `U`, and fail their conclusion at a point of `U`, refute them. -/
theorem refutes_of_pair {κ Λ : ℝ} (g T : X4 → Mat) (hT : SmoothOn Proofs.KnownFalse.U T)
    (hsym : ∀ x ∈ Proofs.KnownFalse.U, (T x).transpose = T x)
    (hcons : ∀ x ∈ Proofs.KnownFalse.U, ∀ ν, covDiv g T x ν = 0)
    (hbian : ∀ x ∈ Proofs.KnownFalse.U, ∀ ν, covDiv g (einsteinUp g) x ν = 0)
    (hfail : ∃ x ∈ Proofs.KnownFalse.U, ∃ μ ν,
      einstein g x μ ν ≠ κ * lower g T x μ ν - Λ * g x μ ν) :
    (IsMetricOn Proofs.KnownFalse.U g → ¬ ConservationAndBianchiImplyEinsteinLambda κ Λ) ∧
    (IsLorentzianOn Proofs.KnownFalse.U g →
      ¬ ConservationAndBianchiImplyEinsteinLorentzian κ Λ) := by
  obtain ⟨x, hx, μ, ν, hne⟩ := hfail
  exact ⟨fun hg himp => hne (himp g T hg hT hsym hcons hbian x hx μ ν),
    fun hg himp => hne (himp g T hg hT hsym hcons hbian x hx μ ν)⟩

/-- For every `κ ≠ 0`, every `Λ` and every `c` with `κc ≠ Λ`: the member `η` of the class, with
the source of the class, refutes PROOF-1's statements under test (an instance of T1). -/
theorem eta_refutes {κ c Λ : ℝ} (hκ : κ ≠ 0) (hc : κ * c ≠ Λ) :
    (IsMetricOn Proofs.KnownFalse.U (fun _ : X4 => eta) →
      ¬ ConservationAndBianchiImplyEinsteinLambda κ Λ) ∧
    (IsLorentzianOn Proofs.KnownFalse.U (fun _ : X4 => eta) →
      ¬ ConservationAndBianchiImplyEinsteinLorentzian κ Λ) :=
  refutes_of_pair (fun _ => eta) (shiftedSource κ c (fun _ => eta))
    (by
      rw [shiftedSource_eta]
      intro i j
      exact contDiffOn_const)
    (fun x _ => shiftedSource_symm κ c eta_mem_class (Set.mem_univ x))
    (fun x _ ν => covDiv_shiftedSource κ c eta_mem_class (Set.mem_univ x) ν)
    (fun x _ ν => eta_mem_class.covDiv_einsteinUp_eq_zero (Set.mem_univ x) ν)
    ⟨_, one_mem_U, einstein_fails hκ hc eta_mem_class (Set.mem_univ _)⟩

/-- PROOF-1's computed member `flrwT2` is in O2's class on PROOF-1's set `U`. -/
theorem flrwT2_mem_class : IsC3MetricOn Proofs.KnownFalse.U flrwT2 :=
  IsC3MetricOn.of_isMetricOn isOpen_U flrwT2_isMetricOn

/-- With `κ = 0`, for every `Λ` and every `c`: the member `flrwT2` of the class, with the source of
the class `c·g⁻¹`, refutes PROOF-1's statements under test. With `κ = 0` the statements say
`G = −Λg` for every metric, whatever the source; `η` has `G = 0`, so a member whose curvature is
not of that form is needed, and PROOF-1's computation of `flrwT2` gives one. Used as a member
only. -/
theorem kappa_zero_refutes (c Λ : ℝ) :
    (IsMetricOn Proofs.KnownFalse.U flrwT2 → ¬ ConservationAndBianchiImplyEinsteinLambda 0 Λ) ∧
    (IsLorentzianOn Proofs.KnownFalse.U flrwT2 →
      ¬ ConservationAndBianchiImplyEinsteinLorentzian 0 Λ) :=
  refutes_of_pair flrwT2 (shiftedSource 0 c flrwT2)
    (by
      rw [shiftedSource_kappa_zero]
      intro i j
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact contDiffOn_const.mul
        (contDiffOn_metricInv flrwT2_isMetricOn.1 flrwT2_isMetricOn.2.2 i j))
    (fun _ hx => shiftedSource_symm 0 c flrwT2_mem_class hx)
    (fun _ hx ν => covDiv_shiftedSource 0 c flrwT2_mem_class hx ν)
    (fun _ hx ν => flrwT2_mem_class.covDiv_einsteinUp_eq_zero hx ν)
    (by
      obtain ⟨μ, ν, h⟩ := not_cosmological_vacuum_at_every_point 0 Λ _ one_mem_U
      exact ⟨_, one_mem_U, μ, ν, by simpa using h⟩)

/-- For `κ ≠ 0`: `c ≠ Λ/κ` gives `κc ≠ Λ`. -/
theorem kappa_mul_ne_of_ne_div {κ c Λ : ℝ} (hκ : κ ≠ 0) (hc : c ≠ Λ / κ) : κ * c ≠ Λ :=
  fun h => hc (by rw [eq_div_iff hκ, mul_comm, h])

/-- **PROOF-1's statement with a cosmological term is false, for every `κ` and `Λ`**, by members of
O2's class with the source of the class: `η` for `κ ≠ 0` (T1), `flrwT2` for `κ = 0`. -/
theorem not_conservationAndBianchiImplyEinsteinLambda (κ Λ : ℝ) :
    ¬ ConservationAndBianchiImplyEinsteinLambda κ Λ := by
  obtain ⟨c, hc⟩ := exists_ne (Λ / κ)
  by_cases hκ : κ = 0
  · subst hκ
    exact (kappa_zero_refutes c Λ).1 flrwT2_isMetricOn
  · exact (eta_refutes hκ (kappa_mul_ne_of_ne_div hκ hc)).1 eta_isMetricOn

/-- **PROOF-1's narrowest statement (metrics of signature (−, +, +, +), with a cosmological term) is
false, for every `κ` and `Λ`**, by the same members. -/
theorem not_conservationAndBianchiImplyEinsteinLorentzian (κ Λ : ℝ) :
    ¬ ConservationAndBianchiImplyEinsteinLorentzian κ Λ := by
  obtain ⟨c, hc⟩ := exists_ne (Λ / κ)
  by_cases hκ : κ = 0
  · subst hκ
    exact (kappa_zero_refutes c Λ).2 flrwT2_isLorentzianOn
  · exact (eta_refutes hκ (kappa_mul_ne_of_ne_div hκ hc)).2 eta_isLorentzianOn

/-- **PROOF-1's statement without a cosmological term is false, for every `κ`**: it is the
statement with a cosmological term at `Λ = 0` (`κT − 0·g = κT`), so the same members refute it.
An instance by substitution, written so that each of PROOF-1's statements under test has its
refutation by members of O2's class here. -/
theorem not_conservationAndBianchiImplyEinstein (κ : ℝ) :
    ¬ ConservationAndBianchiImplyEinstein κ := by
  intro h
  apply not_conservationAndBianchiImplyEinsteinLambda κ 0
  intro g T hg hT hsym hcons hbian x hx μ ν
  rw [zero_mul, sub_zero]
  exact h g T hg hT hsym hcons hbian x hx μ ν

/-! ## 6. T2: still arrangements of any number of bodies -/

/-- The place of a point of the coordinate space: its three distance coordinates. A definition. -/
def placeOf (x : X4) : E3 := fun i => x i.succ

theorem contDiff_placeOf {n : WithTop ℕ∞} : ContDiff ℝ n placeOf :=
  contDiff_pi.mpr fun i => contDiff_apply _ _ i.succ

/-- **The metric of a still arrangement**, `−C²f² dt² + h`: `g_00 = −C² f(place)²`,
`g_0i = g_i0 = 0`, and `g_ij = h_ij(place)` for the distance coordinates. `f` is the clock rate
and `h` the spatial rulers at each place. A definition. -/
noncomputable def arrangementMetric (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ) :
    X4 → Mat := fun x => Matrix.of fun i j =>
  Fin.cases (motive := fun _ => ℝ)
    (Fin.cases (motive := fun _ => ℝ) (-(C ^ 2 * f (placeOf x) ^ 2)) (fun _ => 0) j)
    (fun i' => Fin.cases (motive := fun _ => ℝ) 0 (fun j' => h (placeOf x) i' j') j) i

section Arrangement

variable {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ} {x : X4}

@[simp] theorem arrangementMetric_zero_zero :
    arrangementMetric C f h x 0 0 = -(C ^ 2 * f (placeOf x) ^ 2) := rfl

@[simp] theorem arrangementMetric_zero_succ (j : Fin 3) :
    arrangementMetric C f h x 0 j.succ = 0 := rfl

@[simp] theorem arrangementMetric_succ_zero (i : Fin 3) :
    arrangementMetric C f h x i.succ 0 = 0 := rfl

@[simp] theorem arrangementMetric_succ_succ (i j : Fin 3) :
    arrangementMetric C f h x i.succ j.succ = h (placeOf x) i j := rfl

/-- `det g = −C² f² · det h` (the determinant along the time row). -/
theorem arrangementMetric_det :
    (arrangementMetric C f h x).det = -(C ^ 2 * f (placeOf x) ^ 2) * (h (placeOf x)).det := by
  have hsub : (arrangementMetric C f h x).submatrix Fin.succ Fin.succ = h (placeOf x) := by
    ext i j
    simp
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [hsub]

end Arrangement

/-- **T2 (i): every still arrangement is in O2's class.** For every constant `C ≠ 0`, every open
set `V` of places, every clock rate `f` with three continuous derivatives on `V` and no zero on
`V`, and every spatial ruler `h` with three continuous derivatives on `V`, symmetric and positive
definite at every place of `V`: the metric `−C²f² dt² + h` is in O2's class on the open set of
coordinates whose place lies in `V`. -/
theorem arrangementMetric_mem_class {C : ℝ} (hC : C ≠ 0) {V : Set E3} (hV : IsOpen V)
    {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ} (hf : ContDiffOn ℝ 3 f V)
    (hf0 : ∀ y ∈ V, f y ≠ 0) (hh : ∀ i j, ContDiffOn ℝ 3 (fun y => h y i j) V)
    (hpos : ∀ y ∈ V, (h y).PosDef) :
    IsC3MetricOn (placeOf ⁻¹' V) (arrangementMetric C f h) := by
  have hmaps : Set.MapsTo placeOf (placeOf ⁻¹' V) V := fun _ hx => hx
  have hP : ContDiffOn ℝ 3 placeOf (placeOf ⁻¹' V) := contDiff_placeOf.contDiffOn
  refine ⟨hV.preimage (contDiff_placeOf (n := 3)).continuous, ?_, ?_, ?_⟩
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp only [arrangementMetric_zero_zero]
      exact (contDiffOn_const.mul ((hf.comp hP hmaps).pow 2)).neg
    · simp only [arrangementMetric_zero_succ]
      exact contDiffOn_const
    · simp only [arrangementMetric_succ_zero]
      exact contDiffOn_const
    · simp only [arrangementMetric_succ_succ]
      exact (hh i j).comp hP hmaps
  · intro x hx
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · simp
    · simp
    · simp only [Matrix.transpose_apply, arrangementMetric_succ_succ]
      simpa using (hpos _ hx).isHermitian.apply i j
  · intro x hx
    rw [arrangementMetric_det]
    have hd := (hpos _ hx).det_pos
    have hne : C ^ 2 * f (placeOf x) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hC) (pow_ne_zero _ (hf0 _ hx))
    exact mul_ne_zero (neg_ne_zero.mpr hne) hd.ne'

/-- The clock rate of a still arrangement at every moment: `f` at the place. A definition. -/
def stillClock (f : E3 → ℝ) : ℝ × E3 → ℝ := fun p => f p.2

/-- The acceleration that holds an observer on a platform at the place of `p`, `C²∇f`. A
definition. -/
noncomputable def holdingAcc (S : Setting) (f : E3 → ℝ) : ℝ × E3 → E3 →L[ℝ] ℝ :=
  fun p => S.c ^ 2 • fderiv ℝ f p.2

/-- **The clock step holds with `g = C²∇f`** at every moment and every place of `V`. -/
theorem clockStep_holdingAcc (S : Setting) {V : Set E3} (hV : IsOpen V) {f : E3 → ℝ}
    (hf : ContDiffOn ℝ 3 f V) :
    ClockStepOn S (stillClock f) (holdingAcc S f) (Set.univ ×ˢ V) := by
  intro p hp
  have hc : S.c ^ 2 ≠ 0 := pow_ne_zero _ S.hc.ne'
  have hd : DifferentiableAt ℝ f p.2 :=
    (hf.contDiffAt (hV.mem_nhds (Set.mem_prod.mp hp).2)).differentiableAt (by norm_num)
  have e : (1 / S.c ^ 2) • holdingAcc S f p = fderiv ℝ f p.2 := by
    simp only [holdingAcc, smul_smul, one_div, inv_mul_cancel₀ hc, one_smul]
  rw [e]
  exact hd.hasFDerivAt

/-- **Every acceleration with the clock step is `C²∇f`**: on every set `D` of moments and places
of `V`, an acceleration `g` with the clock step on `D` is `C²∇f` at every point of `D`. -/
theorem clockStep_unique (S : Setting) {V : Set E3} (hV : IsOpen V) {f : E3 → ℝ}
    (hf : ContDiffOn ℝ 3 f V) {D : Set (ℝ × E3)} (hDV : D ⊆ Set.univ ×ˢ V)
    {g : ℝ × E3 → E3 →L[ℝ] ℝ} (hstep : ClockStepOn S (stillClock f) g D) :
    ∀ p ∈ D, g p = holdingAcc S f p := by
  intro p hp
  have hc : S.c ^ 2 ≠ 0 := pow_ne_zero _ S.hc.ne'
  have h := (hstep p hp).unique (clockStep_holdingAcc S hV hf p (hDV hp))
  calc g p = (S.c ^ 2 * (1 / S.c ^ 2)) • g p := by rw [mul_one_div_cancel hc, one_smul]
    _ = S.c ^ 2 • ((1 / S.c ^ 2) • g p) := by rw [smul_smul]
    _ = S.c ^ 2 • ((1 / S.c ^ 2) • holdingAcc S f p) := by rw [h]
    _ = holdingAcc S f p := by rw [smul_smul, mul_one_div_cancel hc, one_smul]

/-- **T2 (ii): the amount is not conserved where there is a force.** For every open set `D` of
moments and places of `V` with `∇f ≠ 0` at some point of `D`: the amount `𝓜`, held as the one fixed
number in every observer's law, is not conserved on `D`. -/
theorem not_conserved_where_force (S : Setting) {V : Set E3} (hV : IsOpen V) {f : E3 → ℝ}
    (hf : ContDiffOn ℝ 3 f V) {D : Set (ℝ × E3)} (hD : IsOpen D) (hDV : D ⊆ Set.univ ×ˢ V)
    (hforce : ∃ p ∈ D, fderiv ℝ f p.2 ≠ 0) :
    ¬ ConservedOn S (stillClock f) (fun _ => S.M) D := by
  intro hcons
  obtain ⟨p, hp, hne⟩ := hforce
  have hstep : ClockStepOn S (stillClock f) (holdingAcc S f) D :=
    fun q hq => clockStep_holdingAcc S hV hf q (hDV hq)
  have h0 := (static_conserved_only_without_gravity S _ _ D hD hstep hcons p hp).2
  simp only [holdingAcc] at h0
  exact hne ((smul_eq_zero.mp h0).resolve_left (pow_ne_zero _ S.hc.ne'))

/-- **T2, the joined theorem: general relativity's test passes and the amount is not conserved,
for every still arrangement with a force somewhere.** For every setting `S`, every `κ ≠ 0`, every
open set `V` of places, every clock rate `f` (positive, three continuous derivatives on `V`) and
every spatial ruler `h` (symmetric, positive definite, three continuous derivatives on `V`):

* the metric `−C²f² dt² + h` is in O2's class on the coordinates whose place lies in `V`; there
  `∇_μ G^{μν} = 0`, the source `T = G/κ` passes general relativity's test, and so does every
  source read from the metric by `G = κT` (comparison side, IMPORT);
* the clock step holds with `g = C²∇f` at every moment and place of `V`;
* on every open set of moments and places of `V` with `∇f ≠ 0` at some point, the amount `𝓜`
  held as the one fixed number in every observer's law is not conserved;
* if `∇f ≠ 0` at some place of `V`, it is not conserved on the moments and places of `V`.

Class: every still arrangement of any number of bodies, of any form, whose clock rate and rulers
have three continuous derivatives on the open set `V`. No body, centre, number of bodies, symmetry
of the arrangement or region named by `L` is in a hypothesis. Labels: `arrangementMetric`,
`stillClock`, `holdingAcc`, `ConservedOn`, `Setting` DEFINITION; `ClockStepOn` HINT (premise 3);
`GRConserves`, `grSource` IMPORT, comparison side, in the conclusion only. -/
theorem gr_test_passes_and_amount_not_conserved (S : Setting) {κ : ℝ} (hκ : κ ≠ 0)
    {V : Set E3} (hV : IsOpen V) {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hf : ContDiffOn ℝ 3 f V) (hfpos : ∀ y ∈ V, 0 < f y)
    (hh : ∀ i j, ContDiffOn ℝ 3 (fun y => h y i j) V) (hpos : ∀ y ∈ V, (h y).PosDef) :
    IsC3MetricOn (placeOf ⁻¹' V) (arrangementMetric S.c f h) ∧
    (∀ x ∈ placeOf ⁻¹' V, ∀ ν,
      covDiv (arrangementMetric S.c f h) (einsteinUp (arrangementMetric S.c f h)) x ν = 0) ∧
    GRConserves κ (arrangementMetric S.c f h) (grSource κ (arrangementMetric S.c f h))
      (placeOf ⁻¹' V) ∧
    (∀ T : X4 → Mat, (∀ x ∈ placeOf ⁻¹' V, ∀ μ ν, einstein (arrangementMetric S.c f h) x μ ν =
        κ * lower (arrangementMetric S.c f h) T x μ ν) →
      GRConserves κ (arrangementMetric S.c f h) T (placeOf ⁻¹' V)) ∧
    ClockStepOn S (stillClock f) (holdingAcc S f) (Set.univ ×ˢ V) ∧
    (∀ D : Set (ℝ × E3), IsOpen D → D ⊆ Set.univ ×ˢ V → (∃ p ∈ D, fderiv ℝ f p.2 ≠ 0) →
      ¬ ConservedOn S (stillClock f) (fun _ => S.M) D) ∧
    ((∃ y ∈ V, fderiv ℝ f y ≠ 0) →
      ¬ ConservedOn S (stillClock f) (fun _ => S.M) (Set.univ ×ˢ V)) := by
  have H := arrangementMetric_mem_class S.hc.ne' hV hf (fun y hy => (hfpos y hy).ne') hh hpos
  have hgr := H.gr_conserves_every_metric hκ
  refine ⟨H, fun x hx ν => H.covDiv_einsteinUp_eq_zero hx ν, hgr.1, hgr.2,
    clockStep_holdingAcc S hV hf,
    fun D hD hDV hforce => not_conserved_where_force S hV hf hD hDV hforce, ?_⟩
  rintro ⟨y, hy, hne⟩
  exact not_conserved_where_force S hV hf (isOpen_univ.prod hV) subset_rfl
    ⟨((0 : ℝ), y), Set.mk_mem_prod (Set.mem_univ _) hy, hne⟩

end Proofs.General.DoesNotImply

/-! ## 7. Axioms of every theorem -/

#print axioms Proofs.General.DoesNotImply.nabla20_metricInv
#print axioms Proofs.General.DoesNotImply.covDiv_metricInv
#print axioms Proofs.General.DoesNotImply.covDiv_add_smul
#print axioms Proofs.General.DoesNotImply.diff_einsteinUp
#print axioms Proofs.General.DoesNotImply.einsteinUp_C1
#print axioms Proofs.General.DoesNotImply.covDiv_shiftedSource
#print axioms Proofs.General.DoesNotImply.kappa_lower_shiftedSource
#print axioms Proofs.General.DoesNotImply.einstein_gap
#print axioms Proofs.General.DoesNotImply.einstein_fails
#print axioms Proofs.General.DoesNotImply.mpd_metricInv
#print axioms Proofs.General.DoesNotImply.trace_conn
#print axioms Proofs.General.DoesNotImply.pd_trace
#print axioms Proofs.General.DoesNotImply.pd_trace_conn_symm
#print axioms Proofs.General.DoesNotImply.ricci_symm
#print axioms Proofs.General.DoesNotImply.einstein_symm
#print axioms Proofs.General.DoesNotImply.einsteinUp_symm
#print axioms Proofs.General.DoesNotImply.shiftedSource_symm
#print axioms Proofs.General.DoesNotImply.shiftedSource_C1
#print axioms Proofs.General.DoesNotImply.conservation_and_bianchi_do_not_give_einstein
#print axioms Proofs.General.DoesNotImply.eta_mem_class
#print axioms Proofs.General.DoesNotImply.eta_isMetricOn
#print axioms Proofs.General.DoesNotImply.eta_isLorentzianOn
#print axioms Proofs.General.DoesNotImply.shiftedSource_eta
#print axioms Proofs.General.DoesNotImply.shiftedSource_kappa_zero
#print axioms Proofs.General.DoesNotImply.refutes_of_pair
#print axioms Proofs.General.DoesNotImply.eta_refutes
#print axioms Proofs.General.DoesNotImply.flrwT2_mem_class
#print axioms Proofs.General.DoesNotImply.kappa_zero_refutes
#print axioms Proofs.General.DoesNotImply.kappa_mul_ne_of_ne_div
#print axioms Proofs.General.DoesNotImply.not_conservationAndBianchiImplyEinsteinLambda
#print axioms Proofs.General.DoesNotImply.not_conservationAndBianchiImplyEinsteinLorentzian
#print axioms Proofs.General.DoesNotImply.not_conservationAndBianchiImplyEinstein
#print axioms Proofs.General.DoesNotImply.contDiff_placeOf
#print axioms Proofs.General.DoesNotImply.arrangementMetric_zero_zero
#print axioms Proofs.General.DoesNotImply.arrangementMetric_zero_succ
#print axioms Proofs.General.DoesNotImply.arrangementMetric_succ_zero
#print axioms Proofs.General.DoesNotImply.arrangementMetric_succ_succ
#print axioms Proofs.General.DoesNotImply.arrangementMetric_det
#print axioms Proofs.General.DoesNotImply.arrangementMetric_mem_class
#print axioms Proofs.General.DoesNotImply.clockStep_holdingAcc
#print axioms Proofs.General.DoesNotImply.clockStep_unique
#print axioms Proofs.General.DoesNotImply.not_conserved_where_force
#print axioms Proofs.General.DoesNotImply.gr_test_passes_and_amount_not_conserved
