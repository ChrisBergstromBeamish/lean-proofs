import Mathlib
import Proofs.ConservationDoesNotImplyEinstein
import Proofs.GRConservation
import Proofs.BianchiGeneral
import Proofs.ConservationGeneral

/-!
# General relativity's law ∇_μT^{μν} = 0 does not give Einstein's equations;
# GR's test does not give conservation

Module `Proofs.General.DoesNotImply` (LEAN-D1; the corrections of the review REV-8 and the three
additions the review REV-D1b asks of the Lean, LEAN-D1b, 3 December 2026). Imports Mathlib,
PROOF-1's `Proofs.ConservationDoesNotImplyEinstein` (the coordinate formulas and the statements
under test), `Proofs.GRConservation` (`GRConserves`, `grSource`), `Proofs.BianchiGeneral` (the
class `IsC3MetricOn` and the contracted Bianchi identity for every metric of it, O2) and
`Proofs.ConservationGeneral` (`ConservedOn`, `ClockStepOn`, `eventually_slice_mem`, O5). No
existing file is changed.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem; each rests on `propext`, `Classical.choice` and
`Quot.sound` only.

The author (3 December 2026, msg_1198): "Every lean proof must prove that it is general."
The author (3 December 2026, msg_1199): "It must cover N bodies of arbitrary shape."

## T1

General relativity's law of conservation, ∇_μT^{μν} = 0, and the contracted Bianchi identity do
not give Einstein's equations.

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

The class covers every arrangement of bodies whose metric is in O2's class: for each, and for
every κ ≠ 0 and Λ, sources of this form exist (every c ≠ Λ/κ); they have zero covariant divergence
and fail Einstein's equations with that κ and that Λ at every point. By `einstein_gap`, each such
pair meets the equations with κc in place of Λ: the two divergence statements fix neither the
source nor Λ.

**Every source term of zero divergence (REV-D1b, A7).** T1's term `c·g⁻¹` is one instance
(`shiftedSource_eq_sourceWith`, by `rfl`) of `every_divergence_free_source`: for every metric of
the class, every `κ ≠ 0`, every `Λ` and every symmetric `S` whose components are differentiable at
every point of `U` and whose covariant divergence is zero on `U`, the source `G/κ + S` (upper
indices, `sourceWith`) is symmetric and has zero covariant divergence on `U`; the difference
`κT_{μν} − Λg_{μν} − G_{μν}` is exactly `κS_{μν} − Λg_{μν}`; and Einstein's equations with `κ` and
`Λ` hold at a point of `U` exactly when `κ·S = Λ·g⁻¹` there, and fail at every other point of `U`.

**A pair that fails Einstein's equations for every κ and every Λ at once (REV-8, R8-07)** is
proved here: `fails_every_kappa_lambda`, for every metric of the class, every `c` (zero included)
and every point at which its Einstein tensor is not a multiple of the metric, with the source
`c·g⁻¹`, whose covariant divergence is zero for every metric of the class
(`covDiv_c_metricInv`). `flrwT2_not_multiple` is a member only: at every point of PROOF-1's set
`{t > 0}`, the Einstein tensor of PROOF-1's computed `flrwT2` is not a multiple of the metric; it
carries only that the class is not empty. `Members.lean` shows a family of still arrangements with
a force at every place in the class (`members_fail_every_kappa_lambda`: clock rate `exp∘ℓ`, flat
rulers, every nonzero `ℓ`), and `still_arrangement_fails_every_kappa_lambda` every still
arrangement at every place where `Ric(h) − (1/f)∇∇f + (1/f)(Δ_h f) h` is not zero.

## PROOF-1's statements under test

They are false for every `κ` and `Λ`: with a cosmological term
(`not_conservationAndBianchiImplyEinsteinLambda`) and with a cosmological term for metrics of
signature (−, +, +, +) (`not_conservationAndBianchiImplyEinsteinLorentzian`). Their statements are
PROOF-1's own (REV-8, scratch (A)). The statement on every open set (`ImplyOnEveryOpenSet`) is
false too (`not_implyOnEveryOpenSet`), so the cited result names no special set. PROOF-1's
statement without a cosmological term is the instance `Λ = 0`; it has no theorem of its own here.

* `κ ≠ 0`, the whole class: every smooth metric of PROOF-1's class on its set, with the source of
  the class, meets every hypothesis of the statements and fails their conclusion at every point of
  that set (`every_smooth_metric_refutes`, with `sm_source`: the source of the class is smooth
  where the metric is), so every member refutes them (`refutes_by_every_member`). The constant
  metric `η = diag(−1, 1, 1, 1)` is a member of O2's class on every open set (`eta_mem_class_on`);
  it carries only that the class is not empty.
* `κ = 0`: Einstein's equations do not contain the source, and the statements say that every
  metric has `G = −Λg`. Every metric of PROOF-1's class with `G + Λg ≠ 0` at some point refutes
  them, with the source zero (`kappa_zero_refutes_class`, `kappa_zero_refutes_class_lorentzian`).
  For Λ ≠ 0, η refutes it (G = 0 and Λη ≠ 0). For Λ = 0 the statement says that every metric has
  G = 0, so a member with G ≠ 0 is needed: PROOF-1's computed `flrwT2`, used as a member only
  (`kappa_zero_refutes`).

## T2. General relativity's test does not give conservation, for N bodies

The author (3 December 2026, msg_1199): "It must cover N bodies of arbitrary shape."

The class: every still arrangement whose clock rate `f` (positive, three continuous derivatives on
an open set `V` of places) and spatial rulers `h` (symmetric, positive definite, three continuous
derivatives on `V`) make the metric `−C²f² dt² + h` (`arrangementMetric`). No body, centre, number
of bodies, symmetry of the arrangement or region named by `L` is in a hypothesis
(There is no difference between inside and outside L.): the bodies enter only through `f` and `h`,
on any open set `V`.

* (i) The metric is in O2's class on the open set of coordinates whose place lies in `V`
  (`arrangementMetric_mem_class`), so general relativity's test passes there for `T = G/κ`
  (`gr_conserves_every_metric`).
* (ii) With one fixed number `𝓜` in every observer's law, the amount is conserved on a set `D` of
  moments and places exactly when the clock rate is 1 at every moment and place of `D`
  (`conservedOn_fixed_iff`: every clock rate, every set `D`, no openness, no clock step); so it is
  not conserved on any set that holds a moment and place where the clock rate is not 1
  (`not_conserved_where_clock_ne_one`). Where a force acts: an open set of moments and places with
  `∇f ≠ 0` at some point holds such a point (`exists_ne_one_of_fderiv_ne_zero`), so the amount is
  not conserved there (`not_conserved_where_force`), an instance. The function `C²∇f`
  (`holdingAcc`) meets the clock step by definition (`clockStep_holdingAcc`); that it is the
  acceleration that holds an observer on a platform is premise 3, the clock step (HINT): every
  acceleration with the clock step on a set of moments and places of `V` is this one
  (`clockStep_unique`).

The joined theorem: `gr_test_passes_and_amount_not_conserved`. The `f` of the metric's
`g_tt = −C²f²` and the `f` of axiom A3 are one function inside that one statement.

**Arrangements that change in time (REV-8, R8-09).** `movingMetric` is `−C²f² dt² + h` with `f`
and `h` functions of the moment and the place. It is in O2's class on every open set `W` of the
coordinates (`movingMetric_mem_class`); there general relativity's test passes, and with one fixed
number in every observer's law the amount is conserved on a set `D` of moments and places exactly
where the clock rate is 1 (`moving_gr_test_passes_and_amount`). The still metric is its instance
(`arrangement_is_moving_instance`, by `rfl`). Metrics with a term joining the time and a place
(`g_ti ≠ 0`) are outside this statement.

**Members of T2's class with a force (REV-D1b, A2).** `t2_members_with_force`: for every open set
`V`, every `φ` with three continuous derivatives on `V` and every ruler `h` of the class on `V`,
with `∇φ ≠ 0` at some place of `V`, the clock rate `exp ∘ φ` meets every hypothesis of T2, has a
nonzero gradient there (`expClock_mem`), general relativity's test passes, and the amount is not
conserved on the moments and places of `V`. `t2_member_linear`: for every nonzero continuous
linear `ℓ` on the places and every nonempty open `V`, the clock rate `exp ∘ ℓ` with flat rulers is
such a member, with a nonzero gradient at every place; such `ℓ` exist (`exists_clm_ne_zero`).
`t2_members_with_force` holds for every still arrangement of T2's class with a force somewhere
(every positive clock rate is `exp ∘ ln f`); `t2_member_linear` with `exists_clm_ne_zero` carries
that this class is not empty on every nonempty open set.

## Premises, with their labels

* PROOF-1's coordinate formulas (`pd`, `metricInv`, `christoffel`, `riemann`, `ricci`,
  `scalarCurv`, `einstein`, `einsteinUp`, `covDiv`, `lower`): DEFINITION (mathematics).
* O2's class `IsC3MetricOn`: DEFINITION (mathematics: the conditions under which the curvature and
  its divergence are defined). Three continuous derivatives: mathematics (what O2's class asks).
* `κ ≠ 0`: comparison side (the coupling, needed to form `G/κ`). `Λ`: comparison side. `κc ≠ Λ`:
  mathematics (`c` is not the one value `Λ/κ`).
* The components of a source term `S` differentiable at every point of `U` (A7): mathematics (the
  condition under which its covariant divergence is linear in the source).
* `shiftedSource`, `sourceWith`, `arrangementMetric`, `movingMetric`, `placeOf`, `toX4`,
  `stillClock`: DEFINITION. The reading of `arrangementMetric` (`g_tt = −C²f²` holds axiom A3's
  clock rate): general relativity's reading of its metric for an observer on a platform,
  comparison side; Document 1's third identification, now inside the statement.
* `f > 0`, `h` symmetric and positive definite: DEFINITION of the class (a clock rate, rulers).
* `holdingAcc`: the function `C²∇f`. A definition. That it is the acceleration that holds an
  observer on a platform is premise 3, the clock step (HINT): every acceleration with the clock
  step on a set of moments and places of `V` is this one (`clockStep_unique`).
* `Setting` (`G > 0`, `C > 0`, `𝓜 > 0`), `ConservedOn`: DEFINITION (axiom A3, item 3).
* `fun _ => S.M`: one fixed number in every observer's law: the object tested, general
  relativity's practice, Document 2; in the conclusion only.
* `ClockStepOn`: HINT. No theorem of this module assumes it except `clockStep_unique`:
  `holdingAcc` meets it by definition (`clockStep_holdingAcc`); it gives the reading of `C²∇f` as
  the acceleration that holds an observer on a platform, and of `∇f ≠ 0` as a force. (With `g`
  read as the clock rate times the work reading converted into A's units, the clock step is derived
  from axioms A3.1 and A3.2 in `Proofs.General.Clock`, `clockStep_from_conservation`; reading `g`
  as the accelerometer reading laid on the grid takes a condition on the rulers that is not yet
  derived.)
* `GRConserves`, `grSource`, Einstein's equations and PROOF-1's statements under test
  (`ConservationAndBianchiImplyEinsteinLambda`, `ConservationAndBianchiImplyEinsteinLorentzian`,
  and their form on every open set, `ImplyOnEveryOpenSet`): IMPORT, comparison side. Stated, never
  assumed; no theorem here has them as a premise.
* Mathlib (mathematics): calculus, the symmetry of second derivatives, the determinant along a
  row, the determinant of a positive definite matrix is positive, the separating dual of a normed
  space.
* No OBSERVED premise.

## What the module does not show

* It does not say which metric or which source nature has. T1 and T2 are statements about every
  member of their classes.
* Metrics without three continuous derivatives are outside the class (REV-7, R7-09).
* One coordinate chart; one time coordinate and three distance coordinates (the author's allowed
  case).
* For `fails_every_kappa_lambda`: that the still arrangements of N bodies of arbitrary shape lie in
  its class at a given place, which `einstein_multiple_iff` decides from their rulers there (members
  shown: `flrwT2`, and the family of `Members.lean`); and its source `c·g⁻¹` does not carry the term
  `G/κ` that T1's source carries.
* Metrics with a term joining the time and a place (`g_ti ≠ 0`) are in no statement of T2's kind.
* The stub's second promise, that the test by closed surfaces does not give conservation, is not in
  this module (REV-D1b, A7).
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

/-- The components of general relativity's source `G/κ` are differentiable at every point of
`U`, for every `κ`. -/
theorem diff_grSource (κ : ℝ) (H : IsC3MetricOn U g) (hx : x ∈ U) (a b : Fin 4) :
    DifferentiableAt ℝ (fun y => grSource κ g y a b) x := by
  simp only [grSource, Matrix.of_apply]
  simpa only [div_eq_mul_inv] using (diff_einsteinUp H hx a b).mul_const κ⁻¹

/-- **The source has zero covariant divergence**, ∇_μT^{μν} = 0 (general relativity's law of
conservation, the second half of its test). For every metric of the class, every `κ` and every
`c`: `∇_μ T^{μν} = 0` at every point of `U`. -/
theorem covDiv_shiftedSource (κ c : ℝ) (H : IsC3MetricOn U g) (hx : x ∈ U) (ν : Fin 4) :
    covDiv g (shiftedSource κ c g) x ν = 0 := by
  unfold shiftedSource
  rw [covDiv_add_smul g _ _ x c (diff_grSource κ H hx) (H.mdiff_inv hx) ν, covDiv_grSource,
    H.covDiv_einsteinUp_eq_zero hx ν, covDiv_metricInv H hx ν]
  simp

/-- With `κ = 0` the source of the class is `c·g⁻¹`: the term `G/κ` is zero in this arithmetic, and
Einstein's equations with `κ = 0` do not contain the source. -/
theorem shiftedSource_kappa_zero (c : ℝ) (g : X4 → Mat) :
    shiftedSource 0 c g = fun y => c • metricInv g y := by
  funext y
  have h0 : grSource 0 g y = 0 := by
    ext μ ν
    simp [grSource]
  simp [shiftedSource, h0]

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

/-- General relativity's source `G/κ` is symmetric at every point of `U`, for every `κ`. -/
theorem grSource_symm (κ : ℝ) (H : IsC3MetricOn U g) (hx : x ∈ U) :
    (grSource κ g x).transpose = grSource κ g x := by
  ext μ ν
  simp only [Matrix.transpose_apply, grSource, Matrix.of_apply]
  rw [← Matrix.transpose_apply (einsteinUp g x) μ ν, einsteinUp_symm H hx]

/-- **The source of the class is symmetric** at every point of `U`, for every `κ` and `c`. -/
theorem shiftedSource_symm (κ c : ℝ) (H : IsC3MetricOn U g) (hx : x ∈ U) :
    (shiftedSource κ c g x).transpose = shiftedSource κ c g x := by
  simp only [shiftedSource, Matrix.transpose_add, Matrix.transpose_smul, grSource_symm κ H hx,
    H.inv_symm hx]

/-- The components of the source of the class have one continuous derivative on `U`. -/
theorem shiftedSource_C1 (κ c : ℝ) (H : IsC3MetricOn U g) (i j : Fin 4) :
    ContDiffOn ℝ 1 (fun y => shiftedSource κ c g y i j) U := by
  simp only [shiftedSource, grSource, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  exact ((einsteinUp_C1 H i j).div_const κ).add
    (contDiffOn_const.mul ((H.inv_C3 i j).of_le (by norm_num)))

end Ricci

/-! ## 4. T1, the headline -/

/-- **T1. General relativity's law of conservation, ∇_μT^{μν} = 0, and the contracted Bianchi
identity do not give Einstein's equations, for every metric of O2's class.** For every `κ ≠ 0`,
every `Λ`, every real `c` with `κc ≠ Λ`, every open set `U` of the coordinate space and every metric
`g` of the class on `U` (`IsC3MetricOn U g`), the source `T = G/κ + c·g⁻¹` (upper indices):

* has zero covariant divergence at every point of `U` (`∇_μ T^{μν} = 0`);
* while the curvature has zero covariant divergence at every point of `U` (`∇_μ G^{μν} = 0`);
* is symmetric at every point of `U`, and its components have one continuous derivative on `U`;
* and Einstein's equations with `κ` and `Λ` fail at every point of `U`: the difference
  `κT_{μν} − Λg_{μν} − G_{μν}` is exactly `(κc − Λ)·g_{μν}` at every point and for every
  component, and at every point some component of it is not zero.

Class: every metric of O2's class (any signature, components depending on all four coordinates,
any arrangement of any number of bodies whose metric is in the class, no region named). Labels:
`IsC3MetricOn` and the coordinate formulas DEFINITION; three continuous derivatives mathematics
(what O2's class asks); `κ ≠ 0` comparison side (the coupling, needed to form `G/κ`); `Λ`
comparison side; `κc ≠ Λ` mathematics (`c` is not the one value `Λ/κ`); Einstein's equations
IMPORT, comparison side, appearing only in the conclusion that they fail. -/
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

/-! ## 4b. Every source term of zero divergence (REV-D1b, A7); every `κ` and `Λ` at once (REV-8,
R8-07) -/

/-- The source `T^{μν} = G^{μν}/κ + S^{μν}` (upper indices): general relativity's source read from
the metric, with a source term `S` added. A definition. -/
noncomputable def sourceWith (κ : ℝ) (g S : X4 → Mat) : X4 → Mat :=
  fun y => grSource κ g y + S y

/-- T1's source is the instance `S = c·g⁻¹` of `sourceWith`. -/
theorem shiftedSource_eq_sourceWith (κ c : ℝ) (g : X4 → Mat) :
    shiftedSource κ c g = sourceWith κ g (fun y => c • metricInv g y) := rfl

/-- **Every source term of zero divergence (REV-D1b, A7).** For every metric `g` of O2's class on
an open set `U`, every `κ ≠ 0`, every `Λ` and every symmetric `S` (upper indices) whose components
are differentiable at every point of `U` and whose covariant divergence is zero at every point of
`U`, the source `T = G/κ + S`:

* has zero covariant divergence at every point of `U`;
* is symmetric at every point of `U`;
* has `κT_{μν} − Λg_{μν} − G_{μν} = κS_{μν} − Λg_{μν}` exactly, at every point of `U` and for every
  component;
* meets Einstein's equations with `κ` and `Λ` at a point of `U` exactly when `κ·S = Λ·g⁻¹` there;
* and fails them at every point of `U` where `κ·S ≠ Λ·g⁻¹`.

T1 is its instance `S = c·g⁻¹` (`shiftedSource_eq_sourceWith`; the divergence of `c·g⁻¹` is zero
by `covDiv_c_metricInv`). Labels: `IsC3MetricOn`, `sourceWith` DEFINITION; the differentiability
of `S` mathematics; the symmetry of `S` and its zero covariant divergence: the class of source
terms that, added to `G/κ`, pass general relativity's test, comparison side; `κ ≠ 0` and `Λ`
comparison side; Einstein's equations IMPORT, comparison side, in the conclusion only. The premise
of general relativity it bears on: that ∇_μT^{μν} = 0 with the contracted Bianchi identity gives
his equations; the two divergence statements leave every symmetric source term of zero divergence,
and his equations hold only where `κ·S = Λ·g⁻¹`. -/
theorem every_divergence_free_source {κ : ℝ} (hκ : κ ≠ 0) (Λ : ℝ) {U : Set X4}
    {g S : X4 → Mat} (H : IsC3MetricOn U g)
    (hSd : ∀ x ∈ U, ∀ a b, DifferentiableAt ℝ (fun y => S y a b) x)
    (hSsym : ∀ x ∈ U, (S x).transpose = S x) (hSdiv : ∀ x ∈ U, ∀ ν, covDiv g S x ν = 0) :
    (∀ x ∈ U, ∀ ν, covDiv g (sourceWith κ g S) x ν = 0) ∧
    (∀ x ∈ U, (sourceWith κ g S x).transpose = sourceWith κ g S x) ∧
    (∀ x ∈ U, ∀ μ ν, κ * lower g (sourceWith κ g S) x μ ν - Λ * g x μ ν - einstein g x μ ν =
      κ * lower g S x μ ν - Λ * g x μ ν) ∧
    (∀ x ∈ U, (∀ μ ν, einstein g x μ ν = κ * lower g (sourceWith κ g S) x μ ν - Λ * g x μ ν) ↔
      κ • S x = Λ • metricInv g x) ∧
    (∀ x ∈ U, κ • S x ≠ Λ • metricInv g x → ∃ μ ν,
      einstein g x μ ν ≠ κ * lower g (sourceWith κ g S) x μ ν - Λ * g x μ ν) := by
  have hdiv : ∀ x ∈ U, ∀ ν, covDiv g (sourceWith κ g S) x ν = 0 := by
    intro x hx ν
    have e : sourceWith κ g S = fun y => grSource κ g y + (1 : ℝ) • S y := by
      funext y
      simp [sourceWith]
    rw [e, covDiv_add_smul g _ _ x 1 (diff_grSource κ H hx) (hSd x hx) ν, covDiv_grSource,
      H.covDiv_einsteinUp_eq_zero hx ν, hSdiv x hx ν]
    simp
  have hlow : ∀ x μ ν, lower g (sourceWith κ g S) x μ ν =
      lower g (grSource κ g) x μ ν + lower g S x μ ν := by
    intro x μ ν
    simp only [lower, sourceWith, Matrix.add_apply, Fin.sum_univ_four]
    ring
  have hgap : ∀ x ∈ U, ∀ μ ν, κ * lower g (sourceWith κ g S) x μ ν - Λ * g x μ ν
      - einstein g x μ ν = κ * lower g S x μ ν - Λ * g x μ ν := by
    intro x hx μ ν
    rw [hlow, H.einstein_eq_kappa_lower_grSource hκ hx μ ν]
    ring
  have hiff : ∀ x ∈ U, (∀ μ ν, einstein g x μ ν =
      κ * lower g (sourceWith κ g S) x μ ν - Λ * g x μ ν) ↔ κ • S x = Λ • metricInv g x := by
    intro x hx
    have hsym := H.symm x hx
    have hM : (∀ μ ν, einstein g x μ ν = κ * lower g (sourceWith κ g S) x μ ν - Λ * g x μ ν) ↔
        κ • (g x * S x * g x) = Λ • g x := by
      constructor
      · intro h
        ext μ ν
        have e := hgap x hx μ ν
        have h' := h μ ν
        rw [lower_eq g S x μ ν, hsym] at e
        simp only [Matrix.smul_apply, smul_eq_mul]
        linarith
      · intro h μ ν
        have e := hgap x hx μ ν
        rw [lower_eq g S x μ ν, hsym] at e
        have h' := congrFun (congrFun h μ) ν
        simp only [Matrix.smul_apply, smul_eq_mul] at h'
        linarith
    have key : metricInv g x * (g x * S x * g x) * metricInv g x = S x := by
      simp only [Matrix.mul_assoc, H.mul_inv hx, Matrix.mul_one]
      rw [← Matrix.mul_assoc, H.inv_mul hx, Matrix.one_mul]
    rw [hM]
    constructor
    · intro h
      calc κ • S x = κ • (metricInv g x * (g x * S x * g x) * metricInv g x) := by rw [key]
        _ = metricInv g x * (κ • (g x * S x * g x)) * metricInv g x := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = metricInv g x * (Λ • g x) * metricInv g x := by rw [h]
        _ = Λ • (metricInv g x * g x * metricInv g x) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = Λ • metricInv g x := by rw [H.inv_mul hx, Matrix.one_mul]
    · intro h
      calc κ • (g x * S x * g x) = g x * (κ • S x) * g x := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = g x * (Λ • metricInv g x) * g x := by rw [h]
        _ = Λ • (g x * metricInv g x * g x) := by rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = Λ • g x := by rw [H.mul_inv hx, Matrix.one_mul]
  refine ⟨hdiv, fun x hx => ?_, hgap, hiff, fun x hx hne => ?_⟩
  · simp only [sourceWith, Matrix.transpose_add, grSource_symm κ H hx, hSsym x hx]
  · by_contra hall
    simp only [not_exists, ne_eq, not_not] at hall
    exact hne ((hiff x hx).1 hall)

/-- **The source `c·g⁻¹` has zero covariant divergence** at every point of `V`, for every metric of
O2's class on `V` and every `c` (zero included). -/
theorem covDiv_c_metricInv {V : Set X4} {g : X4 → Mat} (H : IsC3MetricOn V g) (c : ℝ) {x : X4}
    (hx : x ∈ V) (ν : Fin 4) : covDiv g (fun y => c • metricInv g y) x ν = 0 := by
  rw [← shiftedSource_kappa_zero]
  exact covDiv_shiftedSource 0 c H hx ν

/-- **For every κ and every Λ at once (REV-8, R8-07).** For every metric `g` of O2's class on an
open set `V`, every `c` and every point `x` of `V` at which the Einstein tensor is not a multiple of
the metric: the source `c·g⁻¹`, whose covariant divergence is zero on `V` (`covDiv_c_metricInv`),
fails Einstein's equations at `x` for every `κ` and every `Λ`. The class: every metric of O2's
class, at every point where its Einstein tensor is not a multiple of the metric; every `c`.
Members: `flrwT2` (`flrwT2_not_multiple`), the family of `Members.lean`
(`members_fail_every_kappa_lambda`), and every still arrangement at every place where
`Ric(h) − (1/f)∇∇f + (1/f)(Δ_h f) h ≠ 0` (`still_arrangement_fails_every_kappa_lambda`). Not shown
here: that the still arrangements of N bodies of arbitrary shape have that tensor not zero at a
place (it needs their rulers); and this source does not carry the term `G/κ` that T1's source
carries. -/
theorem fails_every_kappa_lambda {V : Set X4} {g : X4 → Mat} (H : IsC3MetricOn V g) (c : ℝ)
    {x : X4} (hx : x ∈ V) (hnp : ∀ l : ℝ, ∃ μ ν, einstein g x μ ν ≠ l * g x μ ν) (κ Λ : ℝ) :
    ∃ μ ν, einstein g x μ ν ≠
      κ * lower g (fun y => c • metricInv g y) x μ ν - Λ * g x μ ν := by
  obtain ⟨μ, ν, h⟩ := hnp (κ * c - Λ)
  refine ⟨μ, ν, ?_⟩
  have h2 : lower g (metricInv g) x μ ν = g x μ ν := by
    rw [lower_eq, H.mul_inv hx, Matrix.one_mul, H.symm x hx]
  have hl : lower g (fun y => c • metricInv g y) x μ ν = c * g x μ ν := by
    rw [← h2]
    simp only [Proofs.KnownFalse.lower, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  rw [hl]
  intro h3
  apply h
  rw [h3]
  ring

/-- **A member only (R8-07).** At every point of PROOF-1's set `{t > 0}`, the Einstein tensor of
PROOF-1's computed metric `flrwT2` is not a multiple of the metric. It carries only that the class
of `fails_every_kappa_lambda` is not empty. -/
theorem flrwT2_not_multiple (x : X4) (hx : x ∈ Proofs.KnownFalse.U) (l : ℝ) :
    ∃ μ ν, einstein flrwT2 x μ ν ≠ l * flrwT2 x μ ν := by
  have hx0 : (0 : ℝ) < x 0 := hx
  have ht : (0 : ℝ) < x 0 ^ 2 := by positivity
  by_cases hl : l * x 0 ^ 2 = -12
  · refine ⟨1, 1, fun h => ?_⟩
    rw [einstein_flrwT2_spatial x hx 1 (by decide), flrwT2_apply] at h
    simp only [Fin.isValue, neg_mul, ne_eq, one_ne_zero, not_false_eq_true, and_self,
      ↓reduceIte, one_mul, and_false, add_zero] at h
    have e : l * x 0 ^ 4 = -12 * x 0 ^ 2 := by
      rw [show l * x 0 ^ 4 = (l * x 0 ^ 2) * x 0 ^ 2 by ring, hl]
    nlinarith
  · refine ⟨0, 0, fun h => hl ?_⟩
    rw [einstein_flrwT2_00 x hx, flrwT2_apply] at h
    simp only [Fin.isValue, ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_mul, and_self,
      zero_add, mul_neg, mul_one] at h
    field_simp at h
    linarith

/-! ## 5. PROOF-1's statements under test are false for every `κ` and `Λ` -/

/-- `η = diag(−1, 1, 1, 1)`, constant, is a member of O2's class on all of the coordinate space. -/
theorem eta_mem_class : IsC3MetricOn Set.univ (fun _ : X4 => eta) := by
  refine ⟨isOpen_univ, fun _ _ => contDiffOn_const, fun _ _ => ?_, fun _ _ => ?_⟩
  · show eta.transpose = eta
    unfold eta
    exact Matrix.diagonal_transpose _
  · show eta.det ≠ 0
    unfold eta
    norm_num [Matrix.det_diagonal, Fin.prod_univ_four]

/-- **`η` is a member of O2's class on every open set `V`.** It carries only that T1's class is not
empty on every open set. -/
theorem eta_mem_class_on {V : Set X4} (hV : IsOpen V) : IsC3MetricOn V (fun _ : X4 => eta) :=
  ⟨hV, fun _ _ => contDiffOn_const, fun x _ => eta_mem_class.symm x (Set.mem_univ x),
    fun x _ => eta_mem_class.det_ne x (Set.mem_univ x)⟩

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

/-- For `κ ≠ 0`: `c ≠ Λ/κ` gives `κc ≠ Λ`. -/
theorem kappa_mul_ne_of_ne_div {κ c Λ : ℝ} (hκ : κ ≠ 0) (hc : c ≠ Λ / κ) : κ * c ≠ Λ :=
  fun h => hc (by rw [eq_div_iff hκ, mul_comm, h])

/-! ### 5a. `κ ≠ 0`: every smooth metric of PROOF-1's class refutes the statements (R8-05) -/

section Smooth

variable {s : Set X4} {g : X4 → Mat}

/-- `⊤ + 1 ≤ ⊤` among the orders of smoothness. -/
theorem withTop_top_add_one_le : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  rw [← WithTop.coe_one, ← WithTop.coe_add]
  exact WithTop.coe_le_coe.mpr le_top

/-- The inverse metric of a smooth metric is smooth on `s`. -/
theorem sm_inv (hg : IsMetricOn s g) (a b : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => metricInv g x a b) s :=
  contDiffOn_metricInv hg.1 hg.2.2 a b

/-- The first derivatives of a smooth metric are smooth on an open set `s`. -/
theorem sm_dg (hs : IsOpen s) (hg : IsMetricOn s g) (k i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pd k (fun x => g x i j)) s :=
  contDiffOn_pd hs (hg.1 i j) withTop_top_add_one_le k

/-- The Christoffel symbols of a smooth metric are smooth on an open set `s`. -/
theorem sm_chr (hs : IsOpen s) (hg : IsMetricOn s g) (a m n : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffel g x a m n) s := by
  unfold christoffel
  exact contDiffOn_const.mul (ContDiffOn.sum fun b _ =>
    (sm_inv hg a b).mul (((sm_dg hs hg _ _ _).add (sm_dg hs hg _ _ _)).sub (sm_dg hs hg _ _ _)))

/-- The first derivatives of the Christoffel symbols of a smooth metric are smooth on an open
set `s`. -/
theorem sm_dchr (hs : IsOpen s) (hg : IsMetricOn s g) (k a m n : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pd k (fun x => christoffel g x a m n)) s :=
  contDiffOn_pd hs (sm_chr hs hg a m n) withTop_top_add_one_le k

/-- The Einstein tensor of a smooth metric is smooth on an open set `s`. -/
theorem sm_ein (hs : IsOpen s) (hg : IsMetricOn s g) (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => einstein g x μ ν) s := by
  have riem : ∀ ρ σ a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => riemann g x ρ σ a b) s := by
    intro ρ σ a b
    unfold riemann
    exact (((sm_dchr hs hg _ _ _ _).sub (sm_dchr hs hg _ _ _ _)).add
      (ContDiffOn.sum fun l _ => (sm_chr hs hg _ _ _).mul (sm_chr hs hg _ _ _))).sub
      (ContDiffOn.sum fun l _ => (sm_chr hs hg _ _ _).mul (sm_chr hs hg _ _ _))
  have ric : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ricci g x a b) s :=
    fun a b => ContDiffOn.sum fun _ _ => riem _ _ _ _
  have scal : ContDiffOn ℝ (⊤ : ℕ∞) (scalarCurv g) s :=
    ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => (sm_inv hg a b).mul (ric a b)
  unfold einstein
  exact (ric μ ν).sub ((contDiffOn_const.mul scal).mul (hg.1 μ ν))

/-- **The source of the class is smooth where the metric is**: for every smooth metric on an open
set `s`, every `κ` and every `c`, every component of `G/κ + c·g⁻¹` is smooth on `s`. -/
theorem sm_source (hs : IsOpen s) (hg : IsMetricOn s g) (κ c : ℝ) :
    SmoothOn s (shiftedSource κ c g) := by
  intro i j
  simp only [shiftedSource, grSource, einsteinUp, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  exact ((ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
    ((sm_inv hg i α).mul (sm_inv hg j β)).mul (sm_ein hs hg α β)).div_const κ).add
    (contDiffOn_const.mul (sm_inv hg i j))

end Smooth

/-- **The whole class refutes PROOF-1's statements (R8-05).** Every smooth metric on PROOF-1's set
`U` (every arrangement whose metric is smooth there), with the source of the class, meets every
hypothesis of PROOF-1's statements under test and fails their conclusion at every point of `U`,
for every `κ ≠ 0`, `Λ` and `c` with `κc ≠ Λ`. -/
theorem every_smooth_metric_refutes {κ c Λ : ℝ} {g : X4 → Mat} (hκ : κ ≠ 0) (hc : κ * c ≠ Λ)
    (hg : IsMetricOn Proofs.KnownFalse.U g) :
    SmoothOn Proofs.KnownFalse.U (shiftedSource κ c g) ∧
    (∀ x ∈ Proofs.KnownFalse.U, (shiftedSource κ c g x).transpose = shiftedSource κ c g x) ∧
    (∀ x ∈ Proofs.KnownFalse.U, ∀ ν, covDiv g (shiftedSource κ c g) x ν = 0) ∧
    (∀ x ∈ Proofs.KnownFalse.U, ∀ ν, covDiv g (einsteinUp g) x ν = 0) ∧
    (∀ x ∈ Proofs.KnownFalse.U, ∃ μ ν,
      einstein g x μ ν ≠ κ * lower g (shiftedSource κ c g) x μ ν - Λ * g x μ ν) := by
  have H := IsC3MetricOn.of_isMetricOn isOpen_U hg
  obtain ⟨h1, h2, h3, -, -, h6⟩ := conservation_and_bianchi_do_not_give_einstein hκ hc H
  exact ⟨sm_source isOpen_U hg κ c, h3, h1, h2, h6⟩

/-- **Every member refutes.** For every `κ ≠ 0`, every `Λ` and every metric `g` of PROOF-1's class
on its set `U`: PROOF-1's statement with a cosmological term is false, and, if `g` is of signature
(−, +, +, +), so is its form for those metrics. -/
theorem refutes_by_every_member {κ Λ : ℝ} {g : X4 → Mat} (hκ : κ ≠ 0)
    (hg : IsMetricOn Proofs.KnownFalse.U g) :
    ¬ ConservationAndBianchiImplyEinsteinLambda κ Λ ∧
    (IsLorentzianOn Proofs.KnownFalse.U g →
      ¬ ConservationAndBianchiImplyEinsteinLorentzian κ Λ) := by
  obtain ⟨c, hc⟩ := exists_ne (Λ / κ)
  have hc' := kappa_mul_ne_of_ne_div hκ hc
  obtain ⟨hT, hsym, hcons, hbian, hfail⟩ := every_smooth_metric_refutes (Λ := Λ) hκ hc' hg
  have r := refutes_of_pair g _ hT hsym hcons hbian ⟨_, one_mem_U, hfail _ one_mem_U⟩
  exact ⟨r.1 hg, r.2⟩

/-! ### 5b. `κ = 0`: the whole class, then two members (R8-04) -/

/-- **`κ = 0`, the whole class.** For every `Λ` and every metric `g` of PROOF-1's class with
`G + Λg ≠ 0` at some point of PROOF-1's set `U`: the source zero meets every hypothesis of
PROOF-1's statement with `κ = 0` and fails its conclusion there, so the statement is false. -/
theorem kappa_zero_refutes_class (Λ : ℝ) {g : X4 → Mat} (hg : IsMetricOn Proofs.KnownFalse.U g)
    (hne : ∃ x ∈ Proofs.KnownFalse.U, ∃ μ ν, einstein g x μ ν + Λ * g x μ ν ≠ 0) :
    ¬ ConservationAndBianchiImplyEinsteinLambda 0 Λ := by
  intro h
  obtain ⟨x, hx, μ, ν, hne⟩ := hne
  have H := IsC3MetricOn.of_isMetricOn isOpen_U hg
  have key := h g 0 hg zero_smoothOn (fun _ _ => by simp) (fun y _ ν => covDiv_zero g y ν)
    (fun _ hy ν => H.covDiv_einsteinUp_eq_zero hy ν) x hx μ ν
  apply hne
  rw [key, lower_zero]
  ring

/-- **`κ = 0`, the whole class, for metrics of signature (−, +, +, +).** The same, for PROOF-1's
statement restricted to those metrics. -/
theorem kappa_zero_refutes_class_lorentzian (Λ : ℝ) {g : X4 → Mat}
    (hg : IsLorentzianOn Proofs.KnownFalse.U g)
    (hne : ∃ x ∈ Proofs.KnownFalse.U, ∃ μ ν, einstein g x μ ν + Λ * g x μ ν ≠ 0) :
    ¬ ConservationAndBianchiImplyEinsteinLorentzian 0 Λ := by
  intro h
  obtain ⟨x, hx, μ, ν, hne⟩ := hne
  have H := IsC3MetricOn.of_isMetricOn isOpen_U hg.1
  have key := h g 0 hg zero_smoothOn (fun _ _ => by simp) (fun y _ ν => covDiv_zero g y ν)
    (fun _ hy ν => H.covDiv_einsteinUp_eq_zero hy ν) x hx μ ν
  apply hne
  rw [key, lower_zero]
  ring

/-- **A member only: `η` for every `Λ ≠ 0`.** `G(η) = 0` and `Λη ≠ 0`, so `η` meets the
hypothesis of `kappa_zero_refutes_class` and its Lorentzian twin. It carries only that their class
is not empty for `Λ ≠ 0`. -/
theorem eta_kappa_zero {Λ : ℝ} (hΛ : Λ ≠ 0) :
    ¬ ConservationAndBianchiImplyEinsteinLambda 0 Λ ∧
      ¬ ConservationAndBianchiImplyEinsteinLorentzian 0 Λ := by
  have hne : ∃ x ∈ Proofs.KnownFalse.U, ∃ μ ν,
      einstein (fun _ : X4 => eta) x μ ν + Λ * (fun _ : X4 => eta) x μ ν ≠ 0 := by
    refine ⟨_, one_mem_U, 0, 0, ?_⟩
    rw [einstein_minkowski]
    simp [eta, hΛ]
  exact ⟨kappa_zero_refutes_class Λ eta_isMetricOn hne,
    kappa_zero_refutes_class_lorentzian Λ eta_isLorentzianOn hne⟩

/-- **`κ = 0`, for every `Λ`.** PROOF-1's statements under test with `κ = 0` are false, by the
class statements `kappa_zero_refutes_class` and `kappa_zero_refutes_class_lorentzian` and two
members. For Λ ≠ 0, η refutes it (G = 0 and Λη ≠ 0; `eta_kappa_zero`). For Λ = 0 the statement
says that every metric has G = 0, so a member with G ≠ 0 is needed: PROOF-1's computed `flrwT2`,
used as a member only (its `G₀₀` is not zero at any point of `{t > 0}`). Each member carries only
that the class is not empty. -/
theorem kappa_zero_refutes (Λ : ℝ) :
    ¬ ConservationAndBianchiImplyEinsteinLambda 0 Λ ∧
      ¬ ConservationAndBianchiImplyEinsteinLorentzian 0 Λ := by
  by_cases hΛ : Λ = 0
  · subst hΛ
    have hne : ∃ x ∈ Proofs.KnownFalse.U, ∃ μ ν, einstein flrwT2 x μ ν + 0 * flrwT2 x μ ν ≠ 0 := by
      refine ⟨_, one_mem_U, 0, 0, ?_⟩
      rw [einstein_flrwT2_00 _ one_mem_U]
      norm_num
    exact ⟨kappa_zero_refutes_class 0 flrwT2_isMetricOn hne,
      kappa_zero_refutes_class_lorentzian 0 flrwT2_isLorentzianOn hne⟩
  · exact eta_kappa_zero hΛ

/-! ### 5c. The statements on every open set, and the two refutations -/

/-- PROOF-1's statement under test, with a cosmological term, on every open set (the general form
STUB-1 names). IMPORT, comparison side: stated, never assumed. -/
def ImplyOnEveryOpenSet (κ Λ : ℝ) : Prop :=
  ∀ s : Set X4, IsOpen s → ∀ g T : X4 → Mat,
    IsMetricOn s g → SmoothOn s T → (∀ x ∈ s, (T x).transpose = T x) →
    (∀ x ∈ s, ∀ ν, covDiv g T x ν = 0) →
    (∀ x ∈ s, ∀ ν, covDiv g (einsteinUp g) x ν = 0) →
    ∀ x ∈ s, ∀ μ ν, einstein g x μ ν = κ * Proofs.KnownFalse.lower g T x μ ν - Λ * g x μ ν

/-- **The statement on every open set is false, for every `κ` and `Λ`.** It holds on PROOF-1's set
`U` if it holds on every open set, and there it is refuted by the whole class (`κ ≠ 0`) and by the
class statement for `κ = 0`: no special set is in the result. -/
theorem not_implyOnEveryOpenSet (κ Λ : ℝ) : ¬ ImplyOnEveryOpenSet κ Λ := by
  intro h
  have hU : ConservationAndBianchiImplyEinsteinLambda κ Λ := h _ isOpen_U
  by_cases hκ : κ = 0
  · subst hκ
    exact (kappa_zero_refutes Λ).1 hU
  · exact (refutes_by_every_member hκ eta_isMetricOn).1 hU

/-- **PROOF-1's statement with a cosmological term is false, for every `κ` and `Λ`**: for `κ ≠ 0`
by every member of PROOF-1's class (`refutes_by_every_member`, with the member `η`); for `κ = 0`
by `kappa_zero_refutes`. -/
theorem not_conservationAndBianchiImplyEinsteinLambda (κ Λ : ℝ) :
    ¬ ConservationAndBianchiImplyEinsteinLambda κ Λ := by
  by_cases hκ : κ = 0
  · subst hκ
    exact (kappa_zero_refutes Λ).1
  · exact (refutes_by_every_member hκ eta_isMetricOn).1

/-- **PROOF-1's narrowest statement (metrics of signature (−, +, +, +), with a cosmological term) is
false, for every `κ` and `Λ`**, by the same route. -/
theorem not_conservationAndBianchiImplyEinsteinLorentzian (κ Λ : ℝ) :
    ¬ ConservationAndBianchiImplyEinsteinLorentzian κ Λ := by
  by_cases hκ : κ = 0
  · subst hκ
    exact (kappa_zero_refutes Λ).2
  · exact (refutes_by_every_member hκ eta_isMetricOn).2 eta_isLorentzianOn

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

/-- The function `C²∇f`. A definition. That it is the acceleration that holds an observer on a
platform is premise 3, the clock step (HINT): every acceleration with the clock step on a set of
moments and places of `V` is this one (`clockStep_unique`). -/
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

/-- **One fixed number in every observer's law: conserved exactly where the clock rate is 1
(R8-08).** For every setting, every clock rate `f` of the moment and the place, and every set `D`
of moments and places: the amount held as the one fixed number `𝓜` in every observer's law is
conserved on `D` exactly when the clock rate is 1 at every moment and place of `D`. No openness,
no clock step. -/
theorem conservedOn_fixed_iff (S : Setting) (f : ℝ × E3 → ℝ) (D : Set (ℝ × E3)) :
    ConservedOn S f (fun _ => S.M) D ↔ ∀ p ∈ D, f p = 1 := by
  have hM := S.hM.ne'
  constructor
  · intro h p hp
    have h1 : f p * S.M = S.M := h p hp
    have h2 : (f p - 1) * S.M = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact absurd h3 hM
  · intro h p hp
    change f p * S.M = S.M
    rw [h p hp, one_mul]

/-- With one fixed number `𝓜` in every observer's law, the amount is not conserved on any set of
moments and places that holds a moment and place where the clock rate is not 1. -/
theorem not_conserved_where_clock_ne_one (S : Setting) (f : ℝ × E3 → ℝ) (D : Set (ℝ × E3))
    (hne : ∃ p ∈ D, f p ≠ 1) : ¬ ConservedOn S f (fun _ => S.M) D := by
  intro hc
  obtain ⟨p, hp, h⟩ := hne
  exact h ((conservedOn_fixed_iff S f D).1 hc p hp)

/-- An open set of moments and places with `∇f ≠ 0` at a point holds a moment and place where the
clock rate of the still arrangement is not 1. No clock step. -/
theorem exists_ne_one_of_fderiv_ne_zero {f : E3 → ℝ} {D : Set (ℝ × E3)} (hD : IsOpen D)
    {p : ℝ × E3} (hp : p ∈ D) (hne : fderiv ℝ f p.2 ≠ 0) : ∃ q ∈ D, stillClock f q ≠ 1 := by
  by_contra hall
  simp only [not_exists, not_and, not_not, ne_eq] at hall
  apply hne
  have hev : f =ᶠ[𝓝 p.2] fun _ => 1 := by
    filter_upwards [eventually_slice_mem hD hp] with y hy using hall _ hy
  rw [hev.fderiv_eq]
  simp

/-- **T2 (ii): the amount is not conserved where a force acts.** For every setting, every clock
rate `f` and every open set `D` of moments and places with `∇f ≠ 0` at some point of `D`: the amount
`𝓜`, held as the one fixed number in every observer's law, is not conserved on `D`. An instance of
`conservedOn_fixed_iff` through `exists_ne_one_of_fderiv_ne_zero`; no clock step is used. The clock
step gives only the reading of `∇f ≠ 0` as a force. -/
theorem not_conserved_where_force (S : Setting) {f : E3 → ℝ} {D : Set (ℝ × E3)} (hD : IsOpen D)
    (hforce : ∃ p ∈ D, fderiv ℝ f p.2 ≠ 0) :
    ¬ ConservedOn S (stillClock f) (fun _ => S.M) D := by
  obtain ⟨p, hp, hne⟩ := hforce
  exact not_conserved_where_clock_ne_one S _ D (exists_ne_one_of_fderiv_ne_zero hD hp hne)

/-- **T2, the joined theorem: general relativity's test passes and the amount is not conserved,
for every still arrangement.** For every setting `S`, every `κ ≠ 0`, every open set `V` of places,
every clock rate `f` (positive, three continuous derivatives on `V`) and every spatial ruler `h`
(symmetric, positive definite, three continuous derivatives on `V`):

* the metric `−C²f² dt² + h` is in O2's class on the coordinates whose place lies in `V`; there
  `∇_μ G^{μν} = 0`, the source `T = G/κ` passes general relativity's test, and so does every
  source read from the metric by `G = κT` (comparison side, IMPORT);
* the clock step holds with `g = C²∇f` at every moment and place of `V`;
* with one fixed number `𝓜` in every observer's law, the amount is conserved on a set `D` of
  moments and places exactly when the clock rate is 1 at every moment and place of `D` (every set
  `D`; no openness, no clock step);
* on every open set of moments and places of `V` with `∇f ≠ 0` at some point (where a force acts),
  the amount is not conserved;
* if the clock rate is not 1 at some place of `V`, it is not conserved on the moments and places
  of `V`.

The `f` of the metric's `g_tt = −C²f²` and the `f` of `ConservedOn` are one variable of this one
statement. Class: every still arrangement of any number of bodies, of any form, whose clock rate
and rulers have three continuous derivatives on the open set `V`. No body, centre, number of
bodies, symmetry of the arrangement or region named by `L` is in a hypothesis
(There is no difference between inside and outside L.). Labels: `arrangementMetric`, `stillClock`,
`ConservedOn`, `Setting` DEFINITION; the reading of `arrangementMetric` (`g_tt = −C²f²` holds axiom
A3's clock rate) general relativity's reading of its metric for an observer on a platform,
comparison side; `f > 0`, `h` symmetric and positive definite DEFINITION of the class; three
continuous derivatives mathematics; `holdingAcc` the function `C²∇f`, a definition (that it is the
acceleration that holds an observer on a platform is premise 3, the clock step, HINT:
`clockStep_unique`); `fun _ => S.M` the object tested (one fixed number in every observer's law,
general relativity's practice, Document 2), in the conclusion only; `GRConserves`, `grSource`
IMPORT, comparison side, in the conclusion only. No hypothesis is a HINT. -/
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
    (∀ D : Set (ℝ × E3),
      ConservedOn S (stillClock f) (fun _ => S.M) D ↔ ∀ p ∈ D, f p.2 = 1) ∧
    (∀ D : Set (ℝ × E3), IsOpen D → D ⊆ Set.univ ×ˢ V → (∃ p ∈ D, fderiv ℝ f p.2 ≠ 0) →
      ¬ ConservedOn S (stillClock f) (fun _ => S.M) D) ∧
    ((∃ y ∈ V, f y ≠ 1) →
      ¬ ConservedOn S (stillClock f) (fun _ => S.M) (Set.univ ×ˢ V)) := by
  have H := arrangementMetric_mem_class S.hc.ne' hV hf (fun y hy => (hfpos y hy).ne') hh hpos
  have hgr := H.gr_conserves_every_metric hκ
  refine ⟨H, fun x hx ν => H.covDiv_einsteinUp_eq_zero hx ν, hgr.1, hgr.2,
    clockStep_holdingAcc S hV hf, fun D => conservedOn_fixed_iff S (stillClock f) D,
    fun D hD _ hforce => not_conserved_where_force S hD hforce, ?_⟩
  rintro ⟨y, hy, hne⟩
  exact not_conserved_where_clock_ne_one S (stillClock f) _
    ⟨(Classical.arbitrary ℝ, y), Set.mk_mem_prod (Set.mem_univ _) hy, hne⟩

/-! ## 7. Arrangements that change in time (REV-8, R8-09) -/

/-- **The metric of an arrangement that changes in time**, `−C²f² dt² + h` with `f` and `h`
functions of the moment and the place: `g_00 = −C² f(x)²`, `g_0i = g_i0 = 0`, `g_ij = h_ij(x)`. A
definition. Metrics with a term joining the time and a place (`g_ti ≠ 0`) are not of this form. -/
noncomputable def movingMetric (C : ℝ) (f : X4 → ℝ) (h : X4 → Matrix (Fin 3) (Fin 3) ℝ) :
    X4 → Mat := fun x => Matrix.of fun i j =>
  Fin.cases (motive := fun _ => ℝ)
    (Fin.cases (motive := fun _ => ℝ) (-(C ^ 2 * f x ^ 2)) (fun _ => 0) j)
    (fun i' => Fin.cases (motive := fun _ => ℝ) 0 (fun j' => h x i' j') j) i

section Moving

variable {C : ℝ} {f : X4 → ℝ} {h : X4 → Matrix (Fin 3) (Fin 3) ℝ} {x : X4}

@[simp] theorem movingMetric_zero_zero : movingMetric C f h x 0 0 = -(C ^ 2 * f x ^ 2) := rfl

@[simp] theorem movingMetric_zero_succ (j : Fin 3) : movingMetric C f h x 0 j.succ = 0 := rfl

@[simp] theorem movingMetric_succ_zero (i : Fin 3) : movingMetric C f h x i.succ 0 = 0 := rfl

@[simp] theorem movingMetric_succ_succ (i j : Fin 3) :
    movingMetric C f h x i.succ j.succ = h x i j := rfl

/-- `det g = −C² f² · det h` (the determinant along the time row). -/
theorem movingMetric_det :
    (movingMetric C f h x).det = -(C ^ 2 * f x ^ 2) * (h x).det := by
  have hsub : (movingMetric C f h x).submatrix Fin.succ Fin.succ = h x := by
    ext i j
    simp
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [hsub]

end Moving

/-- The still metric is the instance with `f ∘ placeOf` and `h ∘ placeOf`. -/
theorem arrangement_is_moving_instance (C : ℝ) (f : E3 → ℝ)
    (h : E3 → Matrix (Fin 3) (Fin 3) ℝ) :
    arrangementMetric C f h = movingMetric C (fun x => f (placeOf x)) (fun x => h (placeOf x)) :=
  rfl

/-- **Every arrangement that changes in time, without a term joining the time and a place, is in
O2's class.** For every `C ≠ 0`, every open set `W` of the coordinates, every clock rate `f` of the
moment and the place with three continuous derivatives on `W` and no zero on `W`, and every ruler
`h` of the moment and the place with three continuous derivatives on `W`, symmetric and positive
definite at every point of `W`: the metric `−C²f² dt² + h` is in O2's class on `W`. -/
theorem movingMetric_mem_class {C : ℝ} (hC : C ≠ 0) {W : Set X4} (hW : IsOpen W)
    {f : X4 → ℝ} {h : X4 → Matrix (Fin 3) (Fin 3) ℝ} (hf : ContDiffOn ℝ 3 f W)
    (hf0 : ∀ x ∈ W, f x ≠ 0) (hh : ∀ i j, ContDiffOn ℝ 3 (fun x => h x i j) W)
    (hpos : ∀ x ∈ W, (h x).PosDef) : IsC3MetricOn W (movingMetric C f h) := by
  refine ⟨hW, ?_, ?_, ?_⟩
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp only [movingMetric_zero_zero]
      exact (contDiffOn_const.mul (hf.pow 2)).neg
    · simp only [movingMetric_zero_succ]
      exact contDiffOn_const
    · simp only [movingMetric_succ_zero]
      exact contDiffOn_const
    · simp only [movingMetric_succ_succ]
      exact hh i j
  · intro x hx
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · simp
    · simp
    · simp only [Matrix.transpose_apply, movingMetric_succ_succ]
      simpa using (hpos _ hx).isHermitian.apply i j
  · intro x hx
    rw [movingMetric_det]
    have hd := (hpos _ hx).det_pos
    have hne : C ^ 2 * f x ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hC) (pow_ne_zero _ (hf0 _ hx))
    exact mul_ne_zero (neg_ne_zero.mpr hne) hd.ne'

/-- The moment and the place as a point of the coordinates. A definition. -/
def toX4 (p : ℝ × E3) : X4 := Fin.cons p.1 p.2

/-- **T2 for arrangements that change in time.** For every setting `S`, every `κ ≠ 0`, every open
set `W` of the coordinates, every clock rate `f` (positive, three continuous derivatives on `W`)
and every ruler `h` (symmetric, positive definite, three continuous derivatives on `W`), each a
function of the moment and the place: the metric `−C²f² dt² + h` is in O2's class on `W`;
general relativity's test passes on `W` for `T = G/κ` and for every source read from the metric by
`G = κT`; and the amount held as one fixed number in every observer's law is conserved on a set
`D` of moments and places exactly when the clock rate is 1 at every moment and place of `D` (the
moment and the place joined by `toX4`). Metrics with a term joining the time and a place
(`g_ti ≠ 0`) are outside this statement. -/
theorem moving_gr_test_passes_and_amount (S : Setting) {κ : ℝ} (hκ : κ ≠ 0) {W : Set X4}
    (hW : IsOpen W) {f : X4 → ℝ} {h : X4 → Matrix (Fin 3) (Fin 3) ℝ}
    (hf : ContDiffOn ℝ 3 f W) (hfpos : ∀ x ∈ W, 0 < f x)
    (hh : ∀ i j, ContDiffOn ℝ 3 (fun x => h x i j) W) (hpos : ∀ x ∈ W, (h x).PosDef) :
    IsC3MetricOn W (movingMetric S.c f h) ∧
    GRConserves κ (movingMetric S.c f h) (grSource κ (movingMetric S.c f h)) W ∧
    (∀ T : X4 → Mat, (∀ x ∈ W, ∀ μ ν, einstein (movingMetric S.c f h) x μ ν =
        κ * lower (movingMetric S.c f h) T x μ ν) →
      GRConserves κ (movingMetric S.c f h) T W) ∧
    (∀ D : Set (ℝ × E3), ConservedOn S (fun p => f (toX4 p)) (fun _ => S.M) D ↔
      ∀ p ∈ D, f (toX4 p) = 1) := by
  have H := movingMetric_mem_class S.hc.ne' hW hf (fun x hx => (hfpos x hx).ne') hh hpos
  have hgr := H.gr_conserves_every_metric hκ
  exact ⟨H, hgr.1, hgr.2, fun D => conservedOn_fixed_iff S (fun p => f (toX4 p)) D⟩

/-! ## 8. Members of T2's class with a force (REV-D1b, A2) -/

/-- **The clock rates `exp ∘ φ`.** For every open set `V` of places and every `φ` with three
continuous derivatives on `V`: the clock rate `exp ∘ φ` has three continuous derivatives on `V`, is
positive at every place, and at every place of `V` its gradient is `exp(φ) · ∇φ`, so it is nonzero
exactly where `∇φ` is nonzero. -/
theorem expClock_mem {V : Set E3} (hV : IsOpen V) {φ : E3 → ℝ} (hφ : ContDiffOn ℝ 3 φ V) :
    ContDiffOn ℝ 3 (fun y => Real.exp (φ y)) V ∧ (∀ y, 0 < Real.exp (φ y)) ∧
    (∀ y ∈ V, fderiv ℝ (fun y => Real.exp (φ y)) y = Real.exp (φ y) • fderiv ℝ φ y) ∧
    (∀ y ∈ V, fderiv ℝ (fun y => Real.exp (φ y)) y ≠ 0 ↔ fderiv ℝ φ y ≠ 0) := by
  have hd : ∀ y ∈ V, fderiv ℝ (fun y => Real.exp (φ y)) y = Real.exp (φ y) • fderiv ℝ φ y := by
    intro y hy
    have hφd : DifferentiableAt ℝ φ y :=
      (hφ.contDiffAt (hV.mem_nhds hy)).differentiableAt (by norm_num)
    exact hφd.hasFDerivAt.exp.fderiv
  refine ⟨Real.contDiff_exp.comp_contDiffOn hφ, fun y => Real.exp_pos _, hd, fun y hy => ?_⟩
  rw [hd y hy]
  constructor
  · intro h h0
    apply h
    rw [h0, smul_zero]
  · intro h h0
    exact h ((smul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne')

/-- **A2: members of T2's class with a force, on every open set.** For every setting `S`, every
`κ ≠ 0`, every open set `V` of places, every `φ` with three continuous derivatives on `V` and every
ruler `h` of T2's class on `V` (three continuous derivatives, symmetric, positive definite), with
`∇φ ≠ 0` at some place of `V`: the clock rate `f = exp ∘ φ` meets every hypothesis of T2 on `V`,
`∇f ≠ 0` at a place of `V`, general relativity's test passes on the coordinates whose place lies in
`V`, and the amount held as one fixed number in every observer's law is not conserved on the
moments and places of `V`. Every clock rate positive on `V` with three continuous derivatives there
is `exp ∘ φ` with `φ = ln ∘ f` (with `∇ ln f ≠ 0` exactly where `∇f ≠ 0`), so this statement holds
for every still arrangement of T2's class with a force somewhere in `V`; T2 itself carries its two
conclusions for every member of its class. With `t2_member_linear` and `exists_clm_ne_zero`, the
class is not empty on every nonempty open set. -/
theorem t2_members_with_force (S : Setting) {κ : ℝ} (hκ : κ ≠ 0) {V : Set E3} (hV : IsOpen V)
    {φ : E3 → ℝ} (hφ : ContDiffOn ℝ 3 φ V) {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hh : ∀ i j, ContDiffOn ℝ 3 (fun y => h y i j) V) (hpos : ∀ y ∈ V, (h y).PosDef)
    (hforce : ∃ y ∈ V, fderiv ℝ φ y ≠ 0) :
    ContDiffOn ℝ 3 (fun y => Real.exp (φ y)) V ∧ (∀ y ∈ V, 0 < Real.exp (φ y)) ∧
    (∃ y ∈ V, fderiv ℝ (fun y => Real.exp (φ y)) y ≠ 0) ∧
    GRConserves κ (arrangementMetric S.c (fun y => Real.exp (φ y)) h)
      (grSource κ (arrangementMetric S.c (fun y => Real.exp (φ y)) h)) (placeOf ⁻¹' V) ∧
    ¬ ConservedOn S (stillClock fun y => Real.exp (φ y)) (fun _ => S.M) (Set.univ ×ˢ V) := by
  obtain ⟨hC, hP, -, hne⟩ := expClock_mem hV hφ
  obtain ⟨y, hy, hy0⟩ := hforce
  have hfy : fderiv ℝ (fun y => Real.exp (φ y)) y ≠ 0 := (hne y hy).2 hy0
  have T := gr_test_passes_and_amount_not_conserved S hκ hV hC (fun y _ => hP y) hh hpos
  exact ⟨hC, fun y _ => hP y, ⟨y, hy, hfy⟩, T.2.2.1,
    not_conserved_where_force S (isOpen_univ.prod hV)
      ⟨(Classical.arbitrary ℝ, y), Set.mk_mem_prod (Set.mem_univ _) hy, hfy⟩⟩

/-- Nonzero continuous linear functions on the places exist (from the separating dual of a
normed space; no coordinate is chosen). -/
theorem exists_clm_ne_zero : ∃ ℓ : E3 →L[ℝ] ℝ, ℓ ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E3)
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hv
  exact ⟨ℓ, fun h0 => hℓ (by simp [h0])⟩

/-- **A2, the linear members.** For every setting `S`, every `κ ≠ 0`, every nonempty open set `V`
of places and every nonzero continuous linear `ℓ` on the places: the clock rate `exp ∘ ℓ` with flat
rulers is a member of T2's class with a nonzero gradient at every place; general relativity's test
passes, and the amount held as one fixed number in every observer's law is not conserved on the
moments and places of `V`. Members only: with `exists_clm_ne_zero`, this carries only that T2's
class is not empty on every nonempty open set. -/
theorem t2_member_linear (S : Setting) {κ : ℝ} (hκ : κ ≠ 0) {V : Set E3} (hV : IsOpen V)
    (hVne : V.Nonempty) (ℓ : E3 →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) :
    (∀ y, fderiv ℝ (fun y => Real.exp (ℓ y)) y ≠ 0) ∧
    GRConserves κ (arrangementMetric S.c (fun y => Real.exp (ℓ y)) (fun _ => 1))
      (grSource κ (arrangementMetric S.c (fun y => Real.exp (ℓ y)) (fun _ => 1)))
      (placeOf ⁻¹' V) ∧
    ¬ ConservedOn S (stillClock fun y => Real.exp (ℓ y)) (fun _ => S.M) (Set.univ ×ˢ V) := by
  have hne : ∀ y, fderiv ℝ (fun y => Real.exp (ℓ y)) y ≠ 0 := by
    intro y h0
    rw [ℓ.hasFDerivAt.exp.fderiv] at h0
    exact hℓ ((smul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne')
  obtain ⟨y, hy⟩ := hVne
  have T := t2_members_with_force S hκ hV ℓ.contDiff.contDiffOn
    (h := fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) (fun _ _ => contDiffOn_const)
    (fun _ _ => Matrix.PosDef.one) ⟨y, hy, by rw [ℓ.fderiv]; exact hℓ⟩
  exact ⟨hne, T.2.2.2.1, T.2.2.2.2⟩

end Proofs.General.DoesNotImply

/-! ## 9. Axioms of every theorem -/

#print axioms Proofs.General.DoesNotImply.nabla20_metricInv
#print axioms Proofs.General.DoesNotImply.covDiv_metricInv
#print axioms Proofs.General.DoesNotImply.covDiv_add_smul
#print axioms Proofs.General.DoesNotImply.diff_einsteinUp
#print axioms Proofs.General.DoesNotImply.einsteinUp_C1
#print axioms Proofs.General.DoesNotImply.diff_grSource
#print axioms Proofs.General.DoesNotImply.covDiv_shiftedSource
#print axioms Proofs.General.DoesNotImply.shiftedSource_kappa_zero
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
#print axioms Proofs.General.DoesNotImply.grSource_symm
#print axioms Proofs.General.DoesNotImply.shiftedSource_symm
#print axioms Proofs.General.DoesNotImply.shiftedSource_C1
#print axioms Proofs.General.DoesNotImply.conservation_and_bianchi_do_not_give_einstein
#print axioms Proofs.General.DoesNotImply.shiftedSource_eq_sourceWith
#print axioms Proofs.General.DoesNotImply.every_divergence_free_source
#print axioms Proofs.General.DoesNotImply.covDiv_c_metricInv
#print axioms Proofs.General.DoesNotImply.fails_every_kappa_lambda
#print axioms Proofs.General.DoesNotImply.flrwT2_not_multiple
#print axioms Proofs.General.DoesNotImply.eta_mem_class
#print axioms Proofs.General.DoesNotImply.eta_mem_class_on
#print axioms Proofs.General.DoesNotImply.eta_isMetricOn
#print axioms Proofs.General.DoesNotImply.eta_isLorentzianOn
#print axioms Proofs.General.DoesNotImply.shiftedSource_eta
#print axioms Proofs.General.DoesNotImply.refutes_of_pair
#print axioms Proofs.General.DoesNotImply.eta_refutes
#print axioms Proofs.General.DoesNotImply.flrwT2_mem_class
#print axioms Proofs.General.DoesNotImply.kappa_mul_ne_of_ne_div
#print axioms Proofs.General.DoesNotImply.withTop_top_add_one_le
#print axioms Proofs.General.DoesNotImply.sm_inv
#print axioms Proofs.General.DoesNotImply.sm_dg
#print axioms Proofs.General.DoesNotImply.sm_chr
#print axioms Proofs.General.DoesNotImply.sm_dchr
#print axioms Proofs.General.DoesNotImply.sm_ein
#print axioms Proofs.General.DoesNotImply.sm_source
#print axioms Proofs.General.DoesNotImply.every_smooth_metric_refutes
#print axioms Proofs.General.DoesNotImply.refutes_by_every_member
#print axioms Proofs.General.DoesNotImply.kappa_zero_refutes_class
#print axioms Proofs.General.DoesNotImply.kappa_zero_refutes_class_lorentzian
#print axioms Proofs.General.DoesNotImply.eta_kappa_zero
#print axioms Proofs.General.DoesNotImply.kappa_zero_refutes
#print axioms Proofs.General.DoesNotImply.not_implyOnEveryOpenSet
#print axioms Proofs.General.DoesNotImply.not_conservationAndBianchiImplyEinsteinLambda
#print axioms Proofs.General.DoesNotImply.not_conservationAndBianchiImplyEinsteinLorentzian
#print axioms Proofs.General.DoesNotImply.contDiff_placeOf
#print axioms Proofs.General.DoesNotImply.arrangementMetric_zero_zero
#print axioms Proofs.General.DoesNotImply.arrangementMetric_zero_succ
#print axioms Proofs.General.DoesNotImply.arrangementMetric_succ_zero
#print axioms Proofs.General.DoesNotImply.arrangementMetric_succ_succ
#print axioms Proofs.General.DoesNotImply.arrangementMetric_det
#print axioms Proofs.General.DoesNotImply.arrangementMetric_mem_class
#print axioms Proofs.General.DoesNotImply.clockStep_holdingAcc
#print axioms Proofs.General.DoesNotImply.clockStep_unique
#print axioms Proofs.General.DoesNotImply.conservedOn_fixed_iff
#print axioms Proofs.General.DoesNotImply.not_conserved_where_clock_ne_one
#print axioms Proofs.General.DoesNotImply.exists_ne_one_of_fderiv_ne_zero
#print axioms Proofs.General.DoesNotImply.not_conserved_where_force
#print axioms Proofs.General.DoesNotImply.gr_test_passes_and_amount_not_conserved
#print axioms Proofs.General.DoesNotImply.movingMetric_zero_zero
#print axioms Proofs.General.DoesNotImply.movingMetric_zero_succ
#print axioms Proofs.General.DoesNotImply.movingMetric_succ_zero
#print axioms Proofs.General.DoesNotImply.movingMetric_succ_succ
#print axioms Proofs.General.DoesNotImply.movingMetric_det
#print axioms Proofs.General.DoesNotImply.arrangement_is_moving_instance
#print axioms Proofs.General.DoesNotImply.movingMetric_mem_class
#print axioms Proofs.General.DoesNotImply.moving_gr_test_passes_and_amount
#print axioms Proofs.General.DoesNotImply.expClock_mem
#print axioms Proofs.General.DoesNotImply.t2_members_with_force
#print axioms Proofs.General.DoesNotImply.exists_clm_ne_zero
#print axioms Proofs.General.DoesNotImply.t2_member_linear
