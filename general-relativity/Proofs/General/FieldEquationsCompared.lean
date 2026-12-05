import Mathlib
import Proofs.General.Members
import Proofs.General.FieldEquations

/-!
# General/FieldEquationsCompared: the field equations of the conservation laws beside Einstein's, in every still arrangement

Module `Proofs.General.FieldEquationsCompared` (the first document of the series, folder `doc11`;
4 December 2026). Imports Mathlib, `Proofs.General.Members` (with `DoesNotImply`, `Curvature`:
`StillArrangement`, `still_metric_curvature`, `clock_curv`, `space_curv_across`, `frame_sum`,
`every_divergence_free_source`) and `Proofs.General.FieldEquations` (`lapRulers`, `readingField`).
No existing file is changed.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The derivation: `GR-Dec 3\doc11\derive\FIELD_EQUATIONS_COMPARED.md`, section 7, as corrected by its
independent check `GR-Dec 3\reviews\CHECK-COMPARE.md` (C2: the still source that passes his test
and fails exactly his six space–space equations; C4 with 7.3: G-FN, the fixed number excludes his
time–time equation for empty space for every shape and every rulers; C13: the general statements
written first). The deriver's scratch `doc11\derive\scripts\EinsteinStillScratch.lean` is kept word
for word. The names are those of `doc11\stubs_add.json`.

## The class

`StillArrangement C f h V`: every `C ≠ 0`, every clock rate `f > 0` and every rulers `h`
(symmetric, positive definite), both with three continuous derivatives on an open set `V` of
places; nothing changes in time and no term joins the time and a place. No body, number of bodies,
shape, clock, power or special place is in a hypothesis; there is no difference between inside and
outside `L`. One time coordinate and three distance coordinates: the specific case the author
allows. `einstein_convention_minus_ricci` holds for every metric of the class `IsC3MetricOn`.

## The claims

* **`einstein_still_components`** (the scratch): at every place of `V`, `G₀₀ = ½C²f²R(h)`,
  `G₀ᵢ = 0`, `G_ij = Ric(h)_ij − (1/f)∇_i∇_j f − ½(R(h) − (2/f)Δ_h f)h_ij`.
* **`einstein_along_direction`** (LO-1): for every `h`-orthonormal triple `u, a, b` at a place,
  `G(u, u) = C_a + C_b − R(a, b, a, b)`, with `C_n = R(e₀, n, e₀, n)` (`clock_curv`) and
  `R(a, b, a, b) = −G_h(u, u)` (`space_curv_across`).
* **`einstein_convention_minus_ricci`** (LO-2): Einstein's `G_im` of 1915 (1), (1a), (1b), written
  with the Christoffel symbols of the second kind, is minus the library's `ricci`.
* **`still_source_fails_only_space_space`** (C2): for every still arrangement, every `κ ≠ 0` and
  every `c`, the source `S` with `S⁰⁰ = 0`, `S⁰ⁱ = 0`, `Sⁱʲ = (c/f)(h⁻¹)ⁱʲ` has zero covariant
  divergence on `V`, so `G/κ + S` passes his test (an instance of `every_divergence_free_source`,
  its hypotheses discharged) and, with his ten equations written with Einstein's tensor,
  `G_μν = κT_μν`, meets his time–time and his three time–place equations at every place of `V`, and
  differs from his six space–space equations by exactly `κ(c/f)h_ij`.
* **`printed_source_fails_only_space_space`** (C2 in the printed form (2a)): for every still
  arrangement, every `κ ≠ 0` and every `α`, the source with `ε = C²f²α`, `S_ij = −⅓C²f²α·h_ij`
  (`ε + tr_h S = 0`) has zero divergence, meets his printed time–time and three printed time–place
  equations, and differs from his six printed space–space equations by exactly `⅔κC²f²α·h_ij`.
* **`fixed_number_excludes_empty_time_time`** (G-FN, CHECK-COMPARE 7.3): on every connected open set
  of `V` on which (i) `Δ_h ln f = 0` (the one fixed number in each observer's law for every region,
  each observer on the boundary with its own reading, its local form with no amount) and (ii)
  `R₀₀ = 0` (his printed time–time equation for empty space), the clock rate is the same at every
  place, the holding acceleration `C²d ln f` is zero, and so is the reading field of every box.
* **`fixed_number_on_clock_surfaces_excludes_empty_time_time`** (F7.5S, CHECK-F75S item (b)): with
  the one fixed number in the law of the observers on two sets of equal clock rate in the closure of
  a bounded, connected open shell, and `R₀₀ = 0` on the shell, `df = 0` on the closed shell, the
  clock rate is the same there, `θ₁ = θ₂` and the fixed number is `0`; the divergence theorem on the
  shell is a named hypothesis (Mathlib carries it on boxes only). `fixed_number_on_clock_surfaces_member`
  meets its hypotheses (the open unit box).

New general statements of this file (G8): N = 7 (`einstein_still_components`,
`einstein_along_direction`, `einstein_convention_minus_ricci`, `still_source_fails_only_space_space`,
`printed_source_fails_only_space_space`, `fixed_number_excludes_empty_time_time`,
`fixed_number_on_clock_surfaces_excludes_empty_time_time`); S = 0, W = 0, T = 0.

`along_direction_algebra`, `frame_of_three`, `stillSource_covDiv`, `lower_stillSource`, `lap_log`,
`printedSource_covDiv`, `trace_inv_mul_self`, `printed_gap`, `lower_printedSource`,
`c_source_in_printed_form` and the steps of the member (`insertNth_embedding`,
`insertNth_continuous`, `faceMeasure_integral`, `unitBox_divergence`, `closure_unitBoxOpen`,
`unitBoxOpen_sub`, `faceMeasure_compl`) are steps inside them; `einsteinG1915`, `stillSource`,
`printedSource`, `traceOf`, `surfaceReadings`, `amountReadSurface`, `unitBoxOpen`, `boxFace`,
`faceMeasure` and `faceNormal` are definitions.

## Labels, and which of Einstein's objects each tests

Einstein's tensor, his equations, his test (zero covariant divergence), the reading of his
time–time component as `−C²f²` and his printed expressions (1), (1a), (1b) of 1915 are IMPORTS on
the comparison side, in the conclusions or as hypotheses named as such; nothing of his is a premise
of ours. `Δ_h ln f = 0` is the one fixed number (his object (2)) put into our derivation: the
hypothesis under test. `R₀₀ = 0` is his equation for empty space (object (3)), and only one of his
ten equations is used. The premise of general relativity C2 bears on: that his test, with the
contracted Bianchi identity, gives his equations; it leaves, for every still metric, sources that
pass it and fail exactly his six space–space equations, in either form of his ten equations, so
those six come from neither definition of conservation on file. The premise G-FN bears on: that his one fixed number can stand
in every observer's law; with it not even his time–time equation for empty space has a solution
around a nonzero amount, for any shape and any rulers.
-/

open Proofs.KnownFalse Proofs.BianchiGeneral Proofs.General.DoesNotImply
open Proofs.General.Curvature Proofs.FieldEquations
open Proofs.General.FieldEquations Proofs.General.CurvatureAlongPaths
open Proofs.GRConservation
open Matrix

namespace Proofs.General.FieldEquationsCompared

/-- **The components of Einstein's tensor of `−C²f²dT² + h`, for every still arrangement**
(`FIELD_EQUATIONS_COMPARED.md` 4.1; the deriver's scratch, verbatim).

For every still arrangement of B1's class and every place of `V`: `G₀₀ = ½C²f²R(h)`, with `R(h)`
the scalar curvature of the same rulers with the clock rate 1; `G₀ᵢ = 0`;
`G_ij = Ric(h)_ij − (1/f)∇_i∇_j f − ½(R(h) − (2/f)Δ_h f)h_ij`, with `∇∇f` the library's `covHess`
and `Δ_h f = h^{ab}∇_a∇_b f`. Its steps are those `einstein_multiple_iff` takes inside its proof.
Einstein's tensor on the comparison side, in the conclusion only (IMPORT). The premise of general
relativity it bears on: E7, that a tensor of the geometry is set equal to the source; this statement
gives that tensor in the still class and nothing more. Class: every still
arrangement, every place. Gate: G1 the document's 4.1 and 4.2; G2 inside `einstein_multiple_iff`,
not stated there; G3 GENERAL; G4 to G6 pass; G7 needed (every comparison of the document rests on
it); G8 N; G9 `FIELD_EQUATIONS_COMPARED.md` 4.1. -/
theorem einstein_still_components {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V) {x : X4} (hx : placeOf x ∈ V) (i j : Fin 3) :
    einstein (arrangementMetric C f h) x 0 0 =
        (1 / 2) * C ^ 2 * f (placeOf x) ^ 2 * scalarCurv (arrangementMetric C (fun _ => 1) h) x ∧
      einstein (arrangementMetric C f h) x 0 i.succ = 0 ∧
      einstein (arrangementMetric C f h) x i.succ j.succ =
        ricci (arrangementMetric C (fun _ => 1) h) x i.succ j.succ -
          (f (placeOf x))⁻¹ *
            covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x i.succ j.succ -
          (1 / 2) * (scalarCurv (arrangementMetric C (fun _ => 1) h) x - 2 * (f (placeOf x))⁻¹ *
            ∑ a : Fin 3, ∑ b : Fin 3, (h (placeOf x))⁻¹ a b *
              covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x a.succ b.succ) *
            h (placeOf x) i j := by
  have hF : f (placeOf x) ≠ 0 := D.f_ne hx
  have hC := D.hC
  have h00 : ricci (arrangementMetric C f h) x 0 0 = C ^ 2 * f (placeOf x) *
      ∑ a : Fin 3, ∑ b : Fin 3, (h (placeOf x))⁻¹ a b *
        covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x a.succ b.succ := by
    rw [(still_metric_curvature D hx 0 0 0 0).2.2.2.1]
    simp only [fun a b => (still_metric_curvature D hx a b 0 0).2.2.2.2.2.2.2.1]
  have hscal := (still_metric_curvature D hx 0 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2
  have hss : ricci (arrangementMetric C f h) x i.succ j.succ =
      ricci (arrangementMetric C (fun _ => 1) h) x i.succ j.succ -
        (f (placeOf x))⁻¹ *
          covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x i.succ j.succ :=
    (still_metric_curvature D hx i j 0 0).2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · unfold einstein
    rw [h00, hscal, arrangementMetric_zero_zero]
    field_simp
    ring
  · unfold einstein
    rw [D.ricci_0s hx i, arrangementMetric_zero_succ]
    ring
  · unfold einstein
    rw [hss, hscal, arrangementMetric_succ_succ]

/-- A step: the algebra of `einstein_along_direction`. Mathematics. -/
theorem along_direction_algebra (R Q Hinv H : Fin 3 → Fin 3 → ℝ) (fi sc : ℝ) (u a b : E3)
    (hfr : ∀ i j, Hinv i j = u i * u j + a i * a j + b i * b j)
    (huu : ∑ i, ∑ j, u i * H i j * u j = 1) :
    ∑ i : Fin 3, ∑ j : Fin 3, u i * u j *
        (R i j - fi * Q i j - (1 / 2) * (sc - 2 * fi * ∑ a' : Fin 3, ∑ b' : Fin 3, Hinv a' b' * Q a' b') *
          H i j) =
      fi * ∑ i : Fin 3, ∑ j : Fin 3, a i * a j * Q i j +
        fi * ∑ i : Fin 3, ∑ j : Fin 3, b i * b j * Q i j -
        -∑ i : Fin 3, ∑ j : Fin 3, u i * u j * (R i j - (1 / 2) * sc * H i j) := by
  simp only [hfr]
  simp only [Fin.sum_univ_three] at huu ⊢
  linear_combination (fi * ((u 0 * u 0 + a 0 * a 0 + b 0 * b 0) * Q 0 0 +
      (u 0 * u 1 + a 0 * a 1 + b 0 * b 1) * Q 0 1 + (u 0 * u 2 + a 0 * a 2 + b 0 * b 2) * Q 0 2 +
      ((u 1 * u 0 + a 1 * a 0 + b 1 * b 0) * Q 1 0 + (u 1 * u 1 + a 1 * a 1 + b 1 * b 1) * Q 1 1 +
        (u 1 * u 2 + a 1 * a 2 + b 1 * b 2) * Q 1 2) +
      ((u 2 * u 0 + a 2 * a 0 + b 2 * b 0) * Q 2 0 + (u 2 * u 1 + a 2 * a 1 + b 2 * b 1) * Q 2 1 +
        (u 2 * u 2 + a 2 * a 2 + b 2 * b 2) * Q 2 2))) * huu

/-- A step: three `h`-orthonormal vectors as one frame. Mathematics. -/
theorem frame_of_three {H : Matrix (Fin 3) (Fin 3) ℝ} (hsym : ∀ i j, H i j = H j i) (u a b : E3)
    (huu : ∑ i, ∑ j, u i * H i j * u j = 1)
    (haa : ∑ i, ∑ j, a i * H i j * a j = 1)
    (hbb : ∑ i, ∑ j, b i * H i j * b j = 1)
    (hua : ∑ i, ∑ j, u i * H i j * a j = 0)
    (hub : ∑ i, ∑ j, u i * H i j * b j = 0)
    (hab : ∑ i, ∑ j, a i * H i j * b j = 0) :
    ∀ m n : Fin 3, ∑ i, ∑ j, (![u, a, b] m) i * H i j * (![u, a, b] n) j =
      if m = n then 1 else 0 := by
  have swap : ∀ p q : E3, ∑ i, ∑ j, p i * H i j * q j = ∑ i, ∑ j, q i * H i j * p j := by
    intro p q
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym]; ring
  intro m n
  fin_cases m <;> fin_cases n <;> simp [huu, haa, hbb, hua, hub, hab, ← swap u a, ← swap u b,
    ← swap a b]

/-- **LO-1: the trace-reversed form along a direction** (`FIELD_EQUATIONS_COMPARED.md` 7, LO-1;
row 4 of its table).

For every still arrangement of B1's class, every place of `V` and every `h`-orthonormal triple
`u, a, b` there: `G(u, u) = C_a + C_b − R(a, b, a, b)`, with `C_n = R(e₀, n, e₀, n)` the clock
curvature along `n` (`clock_curv`: `(1/f)∇_n∇_n f`) and `R(a, b, a, b)` the curvature of the plane
across `u` (`space_curv_across`: `−G_h(u, u)`), every term a component of the one curvature of
`−C²f²dT² + h` on M3,1. Einstein's tensor on the comparison side, in the conclusion only (IMPORT).
The premise of general relativity it bears on: E7 with his source's stresses: his space–space
equation along `u` reads `C_a + C_b − R(a, b, a, b) = κS(u, u)`, where the rulers of the
conservation laws come from the bridge (Document 6, 3.3), not from an equation set equal to the
source. Class: every still arrangement, every place, every orthonormal triple. Gate: G1 the document's 4.3
(the rulers, row 4); G2 none on file; G3 GENERAL; G4 to G6 pass; G7 needed; G8 N; G9
`FIELD_EQUATIONS_COMPARED.md` 4.3. -/
theorem einstein_along_direction {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V) {x : X4} (hx : placeOf x ∈ V) (u a b : E3)
    (huu : ∑ i, ∑ j, u i * h (placeOf x) i j * u j = 1)
    (haa : ∑ i, ∑ j, a i * h (placeOf x) i j * a j = 1)
    (hbb : ∑ i, ∑ j, b i * h (placeOf x) i j * b j = 1)
    (hua : ∑ i, ∑ j, u i * h (placeOf x) i j * a j = 0)
    (hub : ∑ i, ∑ j, u i * h (placeOf x) i j * b j = 0)
    (hab : ∑ i, ∑ j, a i * h (placeOf x) i j * b j = 0) :
    ∑ i : Fin 3, ∑ j : Fin 3, u i * u j * einstein (arrangementMetric C f h) x i.succ j.succ =
      curvPlane (arrangementMetric C f h) x (Pi.single 0 (C * f (placeOf x))⁻¹)
          (Matrix.vecCons 0 a) +
        curvPlane (arrangementMetric C f h) x (Pi.single 0 (C * f (placeOf x))⁻¹)
          (Matrix.vecCons 0 b) -
        curvPlane (arrangementMetric C f h) x (Matrix.vecCons 0 a) (Matrix.vecCons 0 b) := by
  have hsc := D.space_curv_across hx u a b huu haa hbb hua hub hab
  rw [D.clock_curv hx a, D.clock_curv hx b, hsc]
  have hon := frame_of_three (fun i j => D.h_symm hx i j) u a b huu haa hbb hua hub hab
  have hfr : ∀ i j, (h (placeOf x))⁻¹ i j = u i * u j + a i * a j + b i * b j := by
    intro i j
    rw [← frame_sum (h (placeOf x)) ![u, a, b] hon i j]
    simp [Fin.sum_univ_three]
  have hE : ∀ i j : Fin 3, u i * u j * einstein (arrangementMetric C f h) x i.succ j.succ =
      u i * u j * (ricci (arrangementMetric C (fun _ => 1) h) x i.succ j.succ -
          (f (placeOf x))⁻¹ *
            covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x i.succ j.succ -
          (1 / 2) * (scalarCurv (arrangementMetric C (fun _ => 1) h) x - 2 * (f (placeOf x))⁻¹ *
            ∑ a' : Fin 3, ∑ b' : Fin 3, (h (placeOf x))⁻¹ a' b' *
              covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x a'.succ b'.succ) *
            h (placeOf x) i j) := fun i j => by
    rw [(einstein_still_components D hx i j).2.2]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hE i j]
  exact along_direction_algebra
    (fun i j => ricci (arrangementMetric C (fun _ => 1) h) x i.succ j.succ)
    (fun i j => covHess (arrangementMetric C f h) (fun y => f (placeOf y)) x i.succ j.succ)
    (fun i j => (h (placeOf x))⁻¹ i j) (fun i j => h (placeOf x) i j)
    (f (placeOf x))⁻¹ (scalarCurv (arrangementMetric C (fun _ => 1) h) x) u a b hfr huu

/-- Einstein's `G_im` of 25 November 1915, his (1) with (1a) and (1b), written with the Christoffel
symbols of the second kind `{ab, c} = Γᶜ_ab` (the library's `christoffel g x c a b`):
`G_im = R_im + S_im`, `R_im = −Σ_l ∂_l{im, l} + Σ_{lρ}{il, ρ}{mρ, l}`,
`S_im = Σ_l ∂_m{il, l} − Σ_{lρ}{im, ρ}{ρl, l}`. A definition (his printed expression, comparison
side, IMPORT, as mathematics). -/
noncomputable def einsteinG1915 (g : X4 → Mat) (x : X4) (i m : Fin 4) : ℝ :=
  -(∑ l, pd l (fun y => christoffel g y l i m) x) +
    ∑ l, ∑ ρ, christoffel g x ρ i l * christoffel g x l m ρ +
    (∑ l, pd m (fun y => christoffel g y l i l) x) -
    ∑ l, ∑ ρ, christoffel g x ρ i m * christoffel g x l ρ l

/-- **LO-2: Einstein's convention** (`FIELD_EQUATIONS_COMPARED.md` 1, "Conventions"; s1 (a)).

For every metric `g` of the class `IsC3MetricOn U g` and every point of `U`: Einstein's `G_im` of
1915 (1), (1a), (1b) is minus the library's `ricci` (`R_{μν} = R^a_{μaν}`). So his
`G_im = −κ(T_im − ½g_imT)` (2a) is `Ric = κ(T − ½gT)` in the library's convention, for the same
metric. His metric of 1915 has the opposite signature to `−C²f²dT² + h`; that (2a) reads the same
there (the Christoffel symbols and the Ricci tensor do not change under `g → −g`, nor does
`T_μν − ½g_μνT` with `T_μν` held) is the derivation's s1 (b) and CHECK-COMPARE c1 (b), algebra, not
this statement. His printed expression: comparison side (IMPORT), as mathematics. The premise of
general relativity it bears on: none; it translates his printed expression into the library's
convention, and every comparison with his printed equations rests on it. Class: every metric of the
class, every point. Gate: G1 the document's part two (the translation); G2 none on file; G3 GENERAL; G4 to G6
pass; G7 needed (every comparison with his printed equations rests on the sign); G8 N; G9 s1 (a). -/
theorem einstein_convention_minus_ricci {U : Set X4} {g : X4 → Mat} (H : IsC3MetricOn U g)
    {x : X4} (hx : x ∈ U) (i m : Fin 4) : einsteinG1915 g x i m = -ricci g x i m := by
  have hs : ∀ a b c, christoffel g x a b c = christoffel g x a c b :=
    fun a b c => H.christoffel_symm hx a b c
  have hps : ∀ k a b c, pd k (fun y => christoffel g y a b c) x =
      pd k (fun y => christoffel g y a c b) x := by
    intro k a b c
    apply Proofs.GRConservation.pd_congr
    filter_upwards [H.isOpen.mem_nhds hx] with y hy
    exact H.christoffel_symm hy a b c
  unfold einsteinG1915
  have t1 : ∑ l, pd l (fun y => christoffel g y l i m) x =
      ∑ a, pd a (fun y => christoffel g y a m i) x :=
    Finset.sum_congr rfl fun l _ => hps l l i m
  have t3 : ∑ l, pd m (fun y => christoffel g y l i l) x =
      ∑ a, pd m (fun y => christoffel g y a a i) x :=
    Finset.sum_congr rfl fun l _ => hps m l i l
  have t2 : ∑ l, ∑ ρ, christoffel g x ρ i l * christoffel g x l m ρ =
      ∑ a, ∑ l, christoffel g x a m l * christoffel g x l a i := by
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [hs ρ l i]
    ring
  have t4 : ∑ l, ∑ ρ, christoffel g x ρ i m * christoffel g x l ρ l =
      ∑ a, ∑ l, christoffel g x a a l * christoffel g x l m i := by
    have e1 : ∑ l, ∑ ρ, christoffel g x ρ i m * christoffel g x l ρ l =
        ∑ ρ, christoffel g x ρ i m * ∑ l, christoffel g x l ρ l := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ρ _ => (Finset.mul_sum _ _ _).symm
    have e2 : ∑ a, ∑ l, christoffel g x a a l * christoffel g x l m i =
        ∑ l, (∑ a, christoffel g x a a l) * christoffel g x l m i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
    rw [e1, e2]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hs ρ i m, mul_comm, Finset.sum_congr rfl fun l _ => hs l ρ l]
  have R : ricci g x i m = ∑ a, pd a (fun y => christoffel g y a m i) x -
      ∑ a, pd m (fun y => christoffel g y a a i) x +
      ∑ a, ∑ l, christoffel g x a a l * christoffel g x l m i -
      ∑ a, ∑ l, christoffel g x a m l * christoffel g x l a i := by
    unfold ricci riemann
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [R, t1, t2, t3, t4]
  ring

/-- The still source of C2: `S⁰⁰ = 0`, `S⁰ⁱ = Sⁱ⁰ = 0`, `Sⁱʲ = (c/f)(h⁻¹)ⁱʲ` at every point, a
function of the place alone. A definition. -/
noncomputable def stillSource (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    X4 → Matrix (Fin 4) (Fin 4) ℝ :=
  fun y => blk 0 (Matrix.of fun i j => c * (f (placeOf y))⁻¹ * (h (placeOf y))⁻¹ i j)

/-- A step of C2: the still source has zero covariant divergence at every point whose place is in
`V` (CHECK-COMPARE c2 (10)). Mathematics (the Christoffel symbols in blocks and the derivative of
`h⁻¹`). -/
theorem stillSource_covDiv {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V) (c : ℝ) {x : X4} (hx : placeOf x ∈ V)
    (ν : Fin 4) : covDiv (arrangementMetric C f h) (stillSource f h c) x ν = 0 := by
  obtain ⟨b000, b00s, b0s0, b0ss, bs00, bs0s, bss0, bsss⟩ :=
    christoffel_blocks D.hC x (D.f_ne hx) (D.det_ne hx) (D.diff_f hx)
  have hf := D.f_ne hx
  set z := placeOf x with hz
  -- the components of the source as functions of the point
  have e0 : ∀ μ : Fin 4, (fun y => stillSource f h c y 0 μ) = fun _ => 0 := by
    intro μ; funext y
    refine Fin.cases ?_ (fun j => ?_) μ <;> rfl
  have e0' : ∀ i : Fin 3, (fun y => stillSource f h c y i.succ 0) = fun _ => 0 := by
    intro i; funext y; rfl
  have ess : ∀ i k : Fin 3, (fun y => stillSource f h c y i.succ k.succ) =
      fun y => (fun w => c * (f w)⁻¹ * (h w)⁻¹ i k) (placeOf y) := by
    intro i k; funext y; rfl
  have hpd : ∀ i k : Fin 3, pd i.succ (fun y => stillSource f h c y i.succ k.succ) x =
      c * (-((f z ^ 2)⁻¹ * pdS i f z)) * (h z)⁻¹ i k +
        c * (f z)⁻¹ * -(∑ a, rulerChr h z i i a * (h z)⁻¹ a k +
          ∑ a, (h z)⁻¹ i a * rulerChr h z k i a) := by
    intro i k
    rw [ess, pd_static_succ (fun w => c * (f w)⁻¹ * (h w)⁻¹ i k) x i, ← hz]
    have hm := pdS_mul (F := fun w => c * (f w)⁻¹) (G := fun w => (h w)⁻¹ i k)
      (((D.diff_f hx).inv hf).const_mul c) (D.diff_hinv hx i k) i
    have hcm := pdS_const_mul (F := fun w => (f w)⁻¹) ((D.diff_f hx).inv hf) c i
    rw [hm, hcm, pdS_inv (D.diff_f hx) hf, D.pdS_hinv hx]
    ring
  have hS : ∀ i k : Fin 3, stillSource f h c x i.succ k.succ = c * (f z)⁻¹ * (h z)⁻¹ i k :=
    fun i k => rfl
  have hS0 : ∀ μ : Fin 4, stillSource f h c x 0 μ = 0 := fun μ => by
    refine Fin.cases ?_ (fun j => ?_) μ <;> rfl
  have hS0' : ∀ i : Fin 3, stillSource f h c x i.succ 0 = 0 := fun i => rfl
  unfold covDiv
  refine Fin.cases ?_ (fun k => ?_) ν
  · simp only [Fin.sum_univ_succ (n := 3), e0, e0', pd_const, hS0, hS0', b000, b00s, b0s0, b0ss,
      mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
  · simp only [Fin.sum_univ_succ (n := 3), e0, pd_const, hpd, hS, hS0, hS0', b000, b00s, b0s0,
      b0ss, bs00, bs0s, bss0, bsss, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
    simp only [Fin.sum_univ_three]
    field_simp
    ring

/-- A step of C2: the still source with its indices lowered by `−C²f²dT² + h` is `0` in the time
row and column and `(c/f)h_ij` across. Mathematics. -/
theorem lower_stillSource {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V) (c : ℝ) {x : X4} (hx : placeOf x ∈ V) :
    lower (arrangementMetric C f h) (stillSource f h c) x 0 0 = 0 ∧
    (∀ i : Fin 3, lower (arrangementMetric C f h) (stillSource f h c) x 0 i.succ = 0) ∧
    (∀ i j : Fin 3, lower (arrangementMetric C f h) (stillSource f h c) x i.succ j.succ =
      c * (f (placeOf x))⁻¹ * h (placeOf x) i j) := by
  have hinv : (h (placeOf x))⁻¹ * h (placeOf x) = 1 :=
    Matrix.nonsing_inv_mul _ (Ne.isUnit (D.det_ne hx))
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · simp [lower, Fin.sum_univ_succ (n := 3), stillSource, arrangementMetric_eq_blk]
  · simp [lower, Fin.sum_univ_succ (n := 3), stillSource, arrangementMetric_eq_blk]
  · simp only [lower, Fin.sum_univ_succ (n := 3), stillSource, arrangementMetric_eq_blk,
      blk_zero_zero, blk_zero_succ, blk_succ_zero, blk_succ_succ, Matrix.of_apply, zero_mul,
      mul_zero, add_zero, zero_add, Finset.sum_const_zero]
    have e : ∀ a : Fin 3, ∑ b : Fin 3, h (placeOf x) j b * (h (placeOf x))⁻¹ a b =
        if a = j then 1 else 0 := by
      intro a
      have := congrFun (congrFun hinv a) j
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [D.h_symm hx j b]
      ring
    calc ∑ a : Fin 3, ∑ b : Fin 3, h (placeOf x) i a * h (placeOf x) j b *
          (c * (f (placeOf x))⁻¹ * (h (placeOf x))⁻¹ a b)
        = ∑ a : Fin 3, h (placeOf x) i a * (c * (f (placeOf x))⁻¹) *
            ∑ b : Fin 3, h (placeOf x) j b * (h (placeOf x))⁻¹ a b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
      _ = c * (f (placeOf x))⁻¹ * h (placeOf x) i j := by
          simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          ring

/-- **C2: for every still metric, a source that passes his test and meets his time–time and
time–place equations differs from his six space–space equations by exactly `κ(c/f)h_ij`**
(CHECK-COMPARE C2, c2 (10)).

For every still arrangement of B1's class, every `κ ≠ 0` and every `c`, with `S = stillSource f h c`
(`S⁰⁰ = 0`, `S⁰ⁱ = 0`, `Sⁱʲ = (c/f)(h⁻¹)ⁱʲ`):

* `S` has zero covariant divergence at every point whose place lies in `V`;
* the source `G/κ + S` (`sourceWith κ g S`) has zero covariant divergence there: it passes his test
  (`every_divergence_free_source`, with its hypotheses discharged here: `S` symmetric,
  differentiable, of zero divergence);
* at every such point, his time–time equation `G₀₀ = κT₀₀` and his three time–place equations
  `G₀ᵢ = κT₀ᵢ` hold for that source, and his six space–space equations fail by exactly
  `κT_ij − G_ij = κ(c/f)h_ij`. His ten equations are written here with Einstein's tensor,
  `G_μν = κT_μν` (IMPORT, comparison side), without `Λ` as in 1915 and 1916: the trace-reversed form
  of his printed (2a), `G_im = −κ(T_im − ½g_imT)` with his `G_im = −Ric`
  (`einstein_convention_minus_ricci`). The two forms are the same ten equations, not component by
  component: in the printed form the trace `3c/f` of this `S` enters, and this source fails his
  printed time–time equation by `(3/2)κC²fc` and his printed space–space equations by
  `−½κ(c/f)h_ij` (`c_source_in_printed_form`). In the printed form
  `printed_source_fails_only_space_space` does what this statement does here.

So for every still metric his test with the contracted Bianchi identity leaves his six space–space
equations open: they come from neither definition of conservation on file (his: this statement
and `conservation_and_bianchi_do_not_give_einstein`; ours: Document 6 fixes one scalar condition
per region), but from setting a tensor of the geometry equal to the source. Einstein's tensor, his
test and his equations: comparison side (IMPORT), in the conclusions. The premise of general
relativity it bears on: that his test (zero covariant divergence), with the contracted Bianchi
identity, gives his equations; for every still metric it leaves his six space–space equations open
with his time–time and time–place equations met. Class: every still
arrangement, every `κ ≠ 0`, every `c`, every place. Gate: G1 the document's 5.1 and 5.3 (C2); G2
`every_divergence_free_source` is called, with its hypotheses discharged for this class; G3 GENERAL;
G4 to G6 pass; G7 needed; G8 N; G9 CHECK-COMPARE section 6. -/
theorem still_source_fails_only_space_space {C : ℝ} {f : E3 → ℝ}
    {h : E3 → Matrix (Fin 3) (Fin 3) ℝ} {V : Set E3} (D : StillArrangement C f h V)
    {κ : ℝ} (hκ : κ ≠ 0) (c : ℝ) :
    (∀ x ∈ placeOf ⁻¹' V, ∀ ν,
      covDiv (arrangementMetric C f h) (stillSource f h c) x ν = 0) ∧
    (∀ x ∈ placeOf ⁻¹' V, ∀ ν, covDiv (arrangementMetric C f h)
      (sourceWith κ (arrangementMetric C f h) (stillSource f h c)) x ν = 0) ∧
    (∀ x ∈ placeOf ⁻¹' V,
      einstein (arrangementMetric C f h) x 0 0 =
        κ * lower (arrangementMetric C f h)
          (sourceWith κ (arrangementMetric C f h) (stillSource f h c)) x 0 0 ∧
      (∀ i : Fin 3, einstein (arrangementMetric C f h) x 0 i.succ =
        κ * lower (arrangementMetric C f h)
          (sourceWith κ (arrangementMetric C f h) (stillSource f h c)) x 0 i.succ) ∧
      (∀ i j : Fin 3, κ * lower (arrangementMetric C f h)
          (sourceWith κ (arrangementMetric C f h) (stillSource f h c)) x i.succ j.succ -
          einstein (arrangementMetric C f h) x i.succ j.succ =
        κ * (c * (f (placeOf x))⁻¹ * h (placeOf x) i j))) := by
  have hdiv : ∀ x ∈ placeOf ⁻¹' V, ∀ ν,
      covDiv (arrangementMetric C f h) (stillSource f h c) x ν = 0 :=
    fun x hx ν => stillSource_covDiv D c hx ν
  have hSd : ∀ x ∈ placeOf ⁻¹' V, ∀ a b,
      DifferentiableAt ℝ (fun y => stillSource f h c y a b) x := by
    intro x hx a b
    have hpl : DifferentiableAt ℝ placeOf x := placeL.differentiableAt
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · have e : (fun y => stillSource f h c y i.succ j.succ) =
          (fun w => c * (f w)⁻¹ * (h w)⁻¹ i j) ∘ placeOf := rfl
      rw [e]
      have hE : DifferentiableAt ℝ (fun w => c * (f w)⁻¹ * (h w)⁻¹ i j) (placeOf x) :=
        (((D.diff_f hx).inv (D.f_ne hx)).const_mul c).mul (D.diff_hinv hx i j)
      exact hE.comp x hpl
  have hSsym : ∀ x ∈ placeOf ⁻¹' V, (stillSource f h c x).transpose = stillSource f h c x := by
    intro x hx
    ext a b
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;>
      simp only [Matrix.transpose_apply, stillSource, blk_zero_zero, blk_zero_succ,
        blk_succ_zero, blk_succ_succ, Matrix.of_apply]
    have hs := (D.h_pos _ hx).isHermitian
    have : (h (placeOf x))⁻¹ j i = (h (placeOf x))⁻¹ i j := by
      have := (hs.inv).apply i j
      simpa using this
    rw [this]
  obtain ⟨hsrc, -, hgap, -, -⟩ :=
    every_divergence_free_source hκ 0 D.metricClass hSd hSsym hdiv
  refine ⟨hdiv, hsrc, fun x hx => ?_⟩
  obtain ⟨l00, l0s, lss⟩ := lower_stillSource D c hx
  have g := hgap x hx
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · have := g 0 0
    rw [l00] at this
    linarith
  · have := g 0 i.succ
    rw [l0s i] at this
    linarith
  · have := g i.succ j.succ
    rw [lss i j] at this
    linarith

/-- The source of the printed form (upper indices): `S⁰⁰ = α`, `S⁰ⁱ = Sⁱ⁰ = 0`,
`Sⁱʲ = −⅓C²αf²(h⁻¹)ⁱʲ`, a function of the place alone. A definition. -/
noncomputable def printedSource (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ) (α : ℝ) :
    X4 → Matrix (Fin 4) (Fin 4) ℝ :=
  fun y => blk α (Matrix.of fun i j =>
    -(1 / 3) * C ^ 2 * α * f (placeOf y) ^ 2 * (h (placeOf y))⁻¹ i j)

/-- His scalar `T = Σ g^{ρσ}T_ρσ` (1915 (5)), of a source given with upper indices. A definition. -/
noncomputable def traceOf (g : X4 → Mat) (T : X4 → Mat) (x : X4) : ℝ :=
  ∑ μ, ∑ ν, metricInv g x μ ν * lower g T x μ ν

/-- A step: the printed-form source has zero covariant divergence at every point whose place is in
`V`. Mathematics. -/
theorem printedSource_covDiv {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V) (α : ℝ) {x : X4} (hx : placeOf x ∈ V)
    (ν : Fin 4) : covDiv (arrangementMetric C f h) (printedSource C f h α) x ν = 0 := by
  obtain ⟨b000, b00s, b0s0, b0ss, bs00, bs0s, bss0, bsss⟩ :=
    christoffel_blocks D.hC x (D.f_ne hx) (D.det_ne hx) (D.diff_f hx)
  have hf := D.f_ne hx
  set z := placeOf x with hz
  have hsy := hinv_symm D hx
  have bs00' : ∀ k : Fin 3, christoffel (arrangementMetric C f h) x k.succ 0 0 =
      C ^ 2 * f z * ∑ l, (h z)⁻¹ l k * pdS l f z := by
    intro k
    rw [bs00 k]
    simp only [hsy k]
  have e00 : (fun y => printedSource C f h α y 0 0) = fun _ => α := by funext y; rfl
  have e0s : ∀ j : Fin 3, (fun y => printedSource C f h α y 0 j.succ) = fun _ => 0 := by
    intro j; funext y; rfl
  have es0 : ∀ i : Fin 3, (fun y => printedSource C f h α y i.succ 0) = fun _ => 0 := by
    intro i; funext y; rfl
  have ess : ∀ i k : Fin 3, (fun y => printedSource C f h α y i.succ k.succ) =
      fun y => (fun w => (-(1 / 3) * C ^ 2 * α) * (f w * f w) * (h w)⁻¹ i k) (placeOf y) := by
    intro i k; funext y
    simp only [printedSource, blk_succ_succ, Matrix.of_apply]
    ring
  have hpd : ∀ i k : Fin 3, pd i.succ (fun y => printedSource C f h α y i.succ k.succ) x =
      (-(1 / 3) * C ^ 2 * α) * (2 * f z * pdS i f z) * (h z)⁻¹ i k +
        (-(1 / 3) * C ^ 2 * α) * (f z * f z) * -(∑ a, rulerChr h z i i a * (h z)⁻¹ a k +
          ∑ a, (h z)⁻¹ i a * rulerChr h z k i a) := by
    intro i k
    rw [ess, pd_static_succ (fun w => (-(1 / 3) * C ^ 2 * α) * (f w * f w) * (h w)⁻¹ i k) x i,
      ← hz]
    have hdf := D.diff_f hx
    have hm := pdS_mul (F := fun w => (-(1 / 3) * C ^ 2 * α) * (f w * f w))
      (G := fun w => (h w)⁻¹ i k) ((hdf.mul hdf).const_mul _) (D.diff_hinv hx i k) i
    have hcm := pdS_const_mul (F := fun w => f w * f w) (hdf.mul hdf) (-(1 / 3) * C ^ 2 * α) i
    have hff := pdS_mul hdf hdf i
    rw [hm, hcm, hff, D.pdS_hinv hx]
    ring
  have hS00 : printedSource C f h α x 0 0 = α := rfl
  have hS0s : ∀ j : Fin 3, printedSource C f h α x 0 j.succ = 0 := fun j => rfl
  have hSs0 : ∀ i : Fin 3, printedSource C f h α x i.succ 0 = 0 := fun i => rfl
  have hSss : ∀ i k : Fin 3, printedSource C f h α x i.succ k.succ =
      (-(1 / 3) * C ^ 2 * α) * (f z * f z) * (h z)⁻¹ i k := by
    intro i k
    simp only [printedSource, blk_succ_succ, Matrix.of_apply, ← hz]
    ring
  unfold covDiv
  refine Fin.cases ?_ (fun k => ?_) ν
  · simp only [Fin.sum_univ_succ (n := 3), e00, es0, pd_const, hS00, hS0s, hSs0, b000, b00s,
      b0s0, b0ss, bss0, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
  · simp only [Fin.sum_univ_succ (n := 3), e0s, pd_const, hpd, hS00, hS0s, hSs0, hSss, b000,
      b00s, b0s0, b0ss, bs00', bs0s, bss0, bsss, mul_zero, zero_mul, add_zero, zero_add,
      Finset.sum_const_zero]
    simp only [Fin.sum_univ_three]
    field_simp
    ring

/-- A step: `Σ g^{μν}g_μν = 4` for every symmetric invertible metric. Mathematics. -/
theorem trace_inv_mul_self {g : X4 → Mat} {x : X4} (hsym : (g x).transpose = g x)
    (hdet : (g x).det ≠ 0) : ∑ μ, ∑ ν, metricInv g x μ ν * g x μ ν = 4 := by
  have h1 : metricInv g x * g x = 1 := Matrix.nonsing_inv_mul _ (Ne.isUnit hdet)
  have e : ∀ μ, ∑ ν, metricInv g x μ ν * g x μ ν = (metricInv g x * g x) μ μ := by
    intro μ
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have := congrFun (congrFun hsym ν) μ
    rw [Matrix.transpose_apply] at this
    rw [this]
  simp only [e, h1, Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- A step: for every metric of the class, every `κ ≠ 0` and every source term `S`, with
`T = G/κ + S`: his printed `G_im + κ(T_im − ½g_imT) = κ(S_im − ½g_imS)` (the trace reversal of
four coordinates). Mathematics, with `einstein_convention_minus_ricci`. -/
theorem printed_gap {U : Set X4} {g S : X4 → Mat} (H : IsC3MetricOn U g) {κ : ℝ} (hκ : κ ≠ 0)
    {x : X4} (hx : x ∈ U) (μ ν : Fin 4) :
    einsteinG1915 g x μ ν + κ * (lower g (sourceWith κ g S) x μ ν -
        (1 / 2) * g x μ ν * traceOf g (sourceWith κ g S) x) =
      κ * (lower g S x μ ν - (1 / 2) * g x μ ν * traceOf g S x) := by
  have hlow : ∀ a b, lower g (sourceWith κ g S) x a b =
      lower g (grSource κ g) x a b + lower g S x a b := by
    intro a b
    simp only [lower, sourceWith, Matrix.add_apply, Fin.sum_univ_four]
    ring
  have hG : ∀ a b, lower g (grSource κ g) x a b = einstein g x a b / κ := by
    intro a b
    rw [H.einstein_eq_kappa_lower_grSource hκ hx a b]
    field_simp
  have htrG : ∑ a, ∑ b, metricInv g x a b * einstein g x a b = -scalarCurv g x := by
    have h4 := trace_inv_mul_self (H.symm x hx) (H.det_ne x hx)
    have hterm : ∀ a b, metricInv g x a b * einstein g x a b =
        metricInv g x a b * ricci g x a b -
          (1 / 2) * scalarCurv g x * (metricInv g x a b * g x a b) := by
      intro a b
      have hE : einstein g x a b = ricci g x a b - 1 / 2 * scalarCurv g x * g x a b := rfl
      rw [hE]
      ring
    have hR : scalarCurv g x = ∑ a, ∑ b, metricInv g x a b * ricci g x a b := rfl
    calc ∑ a, ∑ b, metricInv g x a b * einstein g x a b
        = ∑ a, ∑ b, (metricInv g x a b * ricci g x a b -
            (1 / 2) * scalarCurv g x * (metricInv g x a b * g x a b)) := by
          simp only [hterm]
      _ = (∑ a, ∑ b, metricInv g x a b * ricci g x a b) -
            (1 / 2) * scalarCurv g x * ∑ a, ∑ b, metricInv g x a b * g x a b := by
          simp only [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = -scalarCurv g x := by
          rw [h4, ← hR]
          ring
  have htr : traceOf g (sourceWith κ g S) x = -scalarCurv g x / κ + traceOf g S x := by
    unfold traceOf
    have hterm : ∀ a b, metricInv g x a b * lower g (sourceWith κ g S) x a b =
        (metricInv g x a b * einstein g x a b) / κ + metricInv g x a b * lower g S x a b := by
      intro a b
      rw [hlow, hG]
      ring
    simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_div, htrG]
  have hE : einstein g x μ ν = ricci g x μ ν - 1 / 2 * scalarCurv g x * g x μ ν := rfl
  rw [einstein_convention_minus_ricci H hx, hlow, hG, htr, hE]
  generalize ricci g x μ ν = r
  generalize scalarCurv g x = R
  generalize lower g S x μ ν = s
  generalize g x μ ν = q
  generalize traceOf g S x = t
  field_simp
  ring

/-- A step: the printed-form source with its indices lowered, and its trace: `S₀₀ = C⁴f⁴α`,
`S₀ᵢ = 0`, `S_ij = −⅓C²f²α·h_ij`, `Σ g^{μν}S_μν = −2C²f²α`. Mathematics. -/
theorem lower_printedSource {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V) (α : ℝ) {x : X4} (hx : placeOf x ∈ V) :
    lower (arrangementMetric C f h) (printedSource C f h α) x 0 0 =
        C ^ 4 * f (placeOf x) ^ 4 * α ∧
    (∀ i : Fin 3, lower (arrangementMetric C f h) (printedSource C f h α) x 0 i.succ = 0) ∧
    (∀ i j : Fin 3, lower (arrangementMetric C f h) (printedSource C f h α) x i.succ j.succ =
      -(1 / 3) * C ^ 2 * α * f (placeOf x) ^ 2 * h (placeOf x) i j) ∧
    traceOf (arrangementMetric C f h) (printedSource C f h α) x =
      -(2 * C ^ 2 * f (placeOf x) ^ 2 * α) := by
  have hinv : (h (placeOf x))⁻¹ * h (placeOf x) = 1 :=
    Matrix.nonsing_inv_mul _ (Ne.isUnit (D.det_ne hx))
  have hf := D.f_ne hx
  have hC := D.hC
  have e : ∀ a j : Fin 3, ∑ b : Fin 3, h (placeOf x) j b * (h (placeOf x))⁻¹ a b =
      if a = j then 1 else 0 := by
    intro a j
    have := congrFun (congrFun hinv a) j
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [D.h_symm hx j b]
    ring
  have l00 : lower (arrangementMetric C f h) (printedSource C f h α) x 0 0 =
      C ^ 4 * f (placeOf x) ^ 4 * α := by
    simp only [lower, Fin.sum_univ_succ (n := 3), printedSource, arrangementMetric_eq_blk,
      blk_zero_zero, blk_zero_succ, blk_succ_zero, blk_succ_succ, Matrix.of_apply, zero_mul,
      mul_zero, add_zero, zero_add, Finset.sum_const_zero]
    ring
  have lss : ∀ i j : Fin 3,
      lower (arrangementMetric C f h) (printedSource C f h α) x i.succ j.succ =
        -(1 / 3) * C ^ 2 * α * f (placeOf x) ^ 2 * h (placeOf x) i j := by
    intro i j
    simp only [lower, Fin.sum_univ_succ (n := 3), printedSource, arrangementMetric_eq_blk,
      blk_zero_zero, blk_zero_succ, blk_succ_zero, blk_succ_succ, Matrix.of_apply, zero_mul,
      mul_zero, add_zero, zero_add, Finset.sum_const_zero]
    calc ∑ a : Fin 3, ∑ b : Fin 3, h (placeOf x) i a * h (placeOf x) j b *
          (-(1 / 3) * C ^ 2 * α * f (placeOf x) ^ 2 * (h (placeOf x))⁻¹ a b)
        = ∑ a : Fin 3, h (placeOf x) i a * (-(1 / 3) * C ^ 2 * α * f (placeOf x) ^ 2) *
            ∑ b : Fin 3, h (placeOf x) j b * (h (placeOf x))⁻¹ a b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
      _ = -(1 / 3) * C ^ 2 * α * f (placeOf x) ^ 2 * h (placeOf x) i j := by
          simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true]
          ring
  have l0s : ∀ i : Fin 3,
      lower (arrangementMetric C f h) (printedSource C f h α) x 0 i.succ = 0 := by
    intro i
    simp [lower, Fin.sum_univ_succ (n := 3), printedSource, arrangementMetric_eq_blk]
  have ls0 : ∀ i : Fin 3,
      lower (arrangementMetric C f h) (printedSource C f h α) x i.succ 0 = 0 := by
    intro i
    simp [lower, Fin.sum_univ_succ (n := 3), printedSource, arrangementMetric_eq_blk]
  have htrh : ∑ i : Fin 3, ∑ j : Fin 3, (h (placeOf x))⁻¹ i j * h (placeOf x) i j = 3 := by
    have e2 : ∀ i : Fin 3, ∑ j : Fin 3, (h (placeOf x))⁻¹ i j * h (placeOf x) i j =
        ((h (placeOf x))⁻¹ * h (placeOf x)) i i := by
      intro i
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [D.h_symm hx i j]
    simp only [e2, hinv, Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  refine ⟨l00, l0s, lss, ?_⟩
  unfold traceOf
  rw [metricInv_arrangement hC hf (D.det_ne hx)]
  simp only [Fin.sum_univ_succ (n := 3), blk_zero_zero, blk_zero_succ, blk_succ_zero,
    blk_succ_succ, l00, l0s, ls0, lss, zero_mul, mul_zero, add_zero, zero_add,
    Finset.sum_const_zero]
  have e3 : ∑ i : Fin 3, ∑ j : Fin 3, (h (placeOf x))⁻¹ i j *
      (-(1 / 3) * C ^ 2 * α * f (placeOf x) ^ 2 * h (placeOf x) i j) =
      (-(1 / 3) * C ^ 2 * α * f (placeOf x) ^ 2) *
        ∑ i : Fin 3, ∑ j : Fin 3, (h (placeOf x))⁻¹ i j * h (placeOf x) i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Fin.sum_univ_three] at e3 htrh
  simp only [Fin.sum_univ_three] at e3 htrh ⊢
  rw [e3, htrh]
  field_simp
  ring

/-- **C2 in his printed form (2a): a still source that passes his test, meets his printed time–time
and three printed time–place equations, and fails exactly his six printed space–space equations, by
`⅔κC²f²α·h_ij`** (Document 7, 3.4 (i), the second source; `doc11\build_scripts\ricci_form_source.py`;
REV-14 R14-61).

For every still arrangement of B1's class, every `κ ≠ 0` and every `α`, with
`S = printedSource C f h α` (`S⁰⁰ = α`, so `ε = C²f²α`; `S⁰ⁱ = 0`; `Sⁱʲ = −⅓C²αf²(h⁻¹)ⁱʲ`, so
`S_ij = −⅓C²f²α·h_ij` and `ε + tr_h S = 0`): `S` has zero covariant divergence at every point whose
place lies in `V`; `G/κ + S` passes his test (`every_divergence_free_source`, its hypotheses
discharged); with his `G_im` of (1), (1a), (1b) (`einsteinG1915`) and his scalar `T = Σ g^{ρσ}T_ρσ`
(5), his printed time–time equation and his three printed time–place equations
`G_im = −κ(T_im − ½g_imT)` hold at every such point, and his six printed space–space equations
differ by exactly `G_ij + κ(T_ij − ½g_ijT) = κ·⅔C²f²α·h_ij`. His metric of 1915 has the opposite
signature; (2a) does not change under `g → −g` with `T_μν` held (the derivation's s1 (b),
CHECK-COMPARE c1 (b)). Einstein's tensor, his test, his printed equations: IMPORT, comparison side,
in the conclusions. The premise of general relativity it bears on: that his test (zero covariant
divergence), with the contracted Bianchi identity, gives his equations; in his printed form too, for
every still metric, it leaves his six space–space equations open with his time–time and time–place
equations met. Class: every still arrangement, every `κ ≠ 0`, every `α`, every place. Gate: G1 the
document's 3.4 (i) and F7.4; G2 `every_divergence_free_source` is called; G3 GENERAL; G4 to G6 pass;
G7 needed (the pages' "in either form of his ten equations"); G8 N; G9 the document's 7.1, F7.4
step 4. -/
theorem printed_source_fails_only_space_space {C : ℝ} {f : E3 → ℝ}
    {h : E3 → Matrix (Fin 3) (Fin 3) ℝ} {V : Set E3} (D : StillArrangement C f h V)
    {κ : ℝ} (hκ : κ ≠ 0) (α : ℝ) :
    (∀ x ∈ placeOf ⁻¹' V, ∀ ν,
      covDiv (arrangementMetric C f h) (printedSource C f h α) x ν = 0) ∧
    (∀ x ∈ placeOf ⁻¹' V, ∀ ν, covDiv (arrangementMetric C f h)
      (sourceWith κ (arrangementMetric C f h) (printedSource C f h α)) x ν = 0) ∧
    (∀ x ∈ placeOf ⁻¹' V,
      einsteinG1915 (arrangementMetric C f h) x 0 0 =
        -κ * (lower (arrangementMetric C f h)
            (sourceWith κ (arrangementMetric C f h) (printedSource C f h α)) x 0 0 -
          (1 / 2) * arrangementMetric C f h x 0 0 *
            traceOf (arrangementMetric C f h)
              (sourceWith κ (arrangementMetric C f h) (printedSource C f h α)) x) ∧
      (∀ i : Fin 3, einsteinG1915 (arrangementMetric C f h) x 0 i.succ =
        -κ * (lower (arrangementMetric C f h)
            (sourceWith κ (arrangementMetric C f h) (printedSource C f h α)) x 0 i.succ -
          (1 / 2) * arrangementMetric C f h x 0 i.succ *
            traceOf (arrangementMetric C f h)
              (sourceWith κ (arrangementMetric C f h) (printedSource C f h α)) x)) ∧
      (∀ i j : Fin 3, einsteinG1915 (arrangementMetric C f h) x i.succ j.succ +
        κ * (lower (arrangementMetric C f h)
            (sourceWith κ (arrangementMetric C f h) (printedSource C f h α)) x i.succ j.succ -
          (1 / 2) * arrangementMetric C f h x i.succ j.succ *
            traceOf (arrangementMetric C f h)
              (sourceWith κ (arrangementMetric C f h) (printedSource C f h α)) x) =
        κ * ((2 / 3) * C ^ 2 * f (placeOf x) ^ 2 * α * h (placeOf x) i j))) := by
  have hdiv : ∀ x ∈ placeOf ⁻¹' V, ∀ ν,
      covDiv (arrangementMetric C f h) (printedSource C f h α) x ν = 0 :=
    fun x hx ν => printedSource_covDiv D α hx ν
  have hSd : ∀ x ∈ placeOf ⁻¹' V, ∀ a b,
      DifferentiableAt ℝ (fun y => printedSource C f h α y a b) x := by
    intro x hx a b
    have hpl : DifferentiableAt ℝ placeOf x := placeL.differentiableAt
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · have e : (fun y => printedSource C f h α y i.succ j.succ) =
          (fun w => -(1 / 3) * C ^ 2 * α * f w ^ 2 * (h w)⁻¹ i j) ∘ placeOf := rfl
      rw [e]
      have hE : DifferentiableAt ℝ (fun w => -(1 / 3) * C ^ 2 * α * f w ^ 2 * (h w)⁻¹ i j)
          (placeOf x) :=
        (((D.diff_f hx).pow 2).const_mul _).mul (D.diff_hinv hx i j)
      exact hE.comp x hpl
  have hSsym : ∀ x ∈ placeOf ⁻¹' V,
      (printedSource C f h α x).transpose = printedSource C f h α x := by
    intro x hx
    ext a b
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;>
      simp only [Matrix.transpose_apply, printedSource, blk_zero_zero, blk_zero_succ,
        blk_succ_zero, blk_succ_succ, Matrix.of_apply]
    rw [hinv_symm D hx j i]
  obtain ⟨hsrc, -, -, -, -⟩ :=
    every_divergence_free_source hκ 0 D.metricClass hSd hSsym hdiv
  refine ⟨hdiv, hsrc, fun x hx => ?_⟩
  have H := D.metricClass
  obtain ⟨l00, l0s, lss, ltr⟩ := lower_printedSource D α hx
  have hf := D.f_ne hx
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · have g := printed_gap (S := printedSource C f h α) H hκ hx 0 0
    have hz : κ * (C ^ 4 * f (placeOf x) ^ 4 * α - 1 / 2 * arrangementMetric C f h x 0 0 *
        -(2 * C ^ 2 * f (placeOf x) ^ 2 * α)) = 0 := by
      rw [arrangementMetric_zero_zero]
      ring
    rw [l00, ltr, hz] at g
    linarith
  · have g := printed_gap (S := printedSource C f h α) H hκ hx 0 i.succ
    have hz : κ * (0 - 1 / 2 * arrangementMetric C f h x 0 i.succ *
        traceOf (arrangementMetric C f h) (printedSource C f h α) x) = 0 := by
      rw [arrangementMetric_zero_succ]
      ring
    rw [l0s i, hz] at g
    linarith
  · have g := printed_gap (S := printedSource C f h α) H hκ hx i.succ j.succ
    rw [lss i j, ltr] at g
    rw [g, arrangementMetric_succ_succ]
    ring

/-- A step (the sentence of `still_source_fails_only_space_space` on the printed form): the source
`(c/f)h⁻¹` of `still_source_fails_only_space_space`, read in his printed form (2a), fails his
printed time–time equation by `(3/2)κC²fc` and his printed space–space equations by
`−½κ(c/f)h_ij`. Mathematics, with `printed_gap`. -/
theorem c_source_in_printed_form {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V) {κ : ℝ} (hκ : κ ≠ 0) (c : ℝ) {x : X4}
    (hx : placeOf x ∈ V) :
    einsteinG1915 (arrangementMetric C f h) x 0 0 +
        κ * (lower (arrangementMetric C f h)
            (sourceWith κ (arrangementMetric C f h) (stillSource f h c)) x 0 0 -
          (1 / 2) * arrangementMetric C f h x 0 0 *
            traceOf (arrangementMetric C f h)
              (sourceWith κ (arrangementMetric C f h) (stillSource f h c)) x) =
      κ * ((3 / 2) * C ^ 2 * f (placeOf x) * c) ∧
    ∀ i j : Fin 3, einsteinG1915 (arrangementMetric C f h) x i.succ j.succ +
        κ * (lower (arrangementMetric C f h)
            (sourceWith κ (arrangementMetric C f h) (stillSource f h c)) x i.succ j.succ -
          (1 / 2) * arrangementMetric C f h x i.succ j.succ *
            traceOf (arrangementMetric C f h)
              (sourceWith κ (arrangementMetric C f h) (stillSource f h c)) x) =
      κ * (-(1 / 2) * (c * (f (placeOf x))⁻¹) * h (placeOf x) i j) := by
  have H := D.metricClass
  have hf := D.f_ne hx
  have hC := D.hC
  obtain ⟨l00, l0s, lss⟩ := lower_stillSource D c hx
  have ls0 : ∀ i : Fin 3,
      lower (arrangementMetric C f h) (stillSource f h c) x i.succ 0 = 0 := by
    intro i
    simp [lower, Fin.sum_univ_succ (n := 3), stillSource, arrangementMetric_eq_blk]
  have hinv : (h (placeOf x))⁻¹ * h (placeOf x) = 1 :=
    Matrix.nonsing_inv_mul _ (Ne.isUnit (D.det_ne hx))
  have htrh : ∑ i : Fin 3, ∑ j : Fin 3, (h (placeOf x))⁻¹ i j * h (placeOf x) i j = 3 := by
    have e2 : ∀ i : Fin 3, ∑ j : Fin 3, (h (placeOf x))⁻¹ i j * h (placeOf x) i j =
        ((h (placeOf x))⁻¹ * h (placeOf x)) i i := by
      intro i
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [D.h_symm hx i j]
    simp only [e2, hinv, Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  have ltr : traceOf (arrangementMetric C f h) (stillSource f h c) x =
      3 * (c * (f (placeOf x))⁻¹) := by
    unfold traceOf
    rw [metricInv_arrangement hC hf (D.det_ne hx)]
    simp only [Fin.sum_univ_succ (n := 3), blk_zero_zero, blk_zero_succ, blk_succ_zero,
      blk_succ_succ, l00, l0s, ls0, lss, mul_zero, add_zero, zero_add]
    have e3 : ∑ i : Fin 3, ∑ j : Fin 3, (h (placeOf x))⁻¹ i j *
        (c * (f (placeOf x))⁻¹ * h (placeOf x) i j) =
        (c * (f (placeOf x))⁻¹) *
          ∑ i : Fin 3, ∑ j : Fin 3, (h (placeOf x))⁻¹ i j * h (placeOf x) i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp only [Fin.sum_univ_three] at e3 htrh ⊢
    rw [e3, htrh]
    ring
  refine ⟨?_, fun i j => ?_⟩
  · rw [printed_gap (S := stillSource f h c) H hκ hx 0 0, l00, ltr,
      arrangementMetric_zero_zero]
    field_simp
    ring
  · rw [printed_gap (S := stillSource f h c) H hκ hx i.succ j.succ, lss i j, ltr,
      arrangementMetric_succ_succ]
    ring

/-- A step of G-FN: `Δ_h ln f = Δ_h f/f − |df|²_h/f²` at every place of `V`. Mathematics. -/
theorem lap_log {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V) {z : E3} (hz : z ∈ V) :
    lapRulers h (fun w => Real.log (f w)) z =
      lapRulers h f z / f z -
        (∑ a, ∑ b, (h z)⁻¹ a b * pdS a f z * pdS b f z) / f z ^ 2 := by
  have hf := D.f_ne hz
  -- the first derivatives of `ln f` on `V`
  have h1 : ∀ w ∈ V, ∀ k, pdS k (fun w => Real.log (f w)) w = (f w)⁻¹ * pdS k f w := by
    intro w hw k
    have hd := (D.diff_f hw).hasFDerivAt.log (D.f_ne hw)
    unfold pdS
    rw [hd.fderiv]
    simp
  -- the second derivatives
  have h2 : ∀ a b, pdS a (pdS b (fun w => Real.log (f w))) z =
      -((f z ^ 2)⁻¹ * pdS a f z) * pdS b f z + (f z)⁻¹ * pdS a (pdS b f) z := by
    intro a b
    rw [D.pdS_eqOn hz (G := fun w => (f w)⁻¹ * pdS b f w) (fun w hw => h1 w hw b)]
    have hm := pdS_mul (F := fun w => (f w)⁻¹) (G := pdS b f) ((D.diff_f hz).inv hf)
      (D.diff_pdS_f hz b) a
    rw [hm, pdS_inv (D.diff_f hz) hf]
    ring
  unfold lapRulers
  simp only [h1 z hz, h2]
  simp only [Fin.sum_univ_three]
  field_simp
  ring

/-- **G-FN: with the one fixed number in every observer's law, not even his time–time equation for
empty space has a solution around a nonzero amount, for any shape and any rulers**
(CHECK-COMPARE 7.3 and C4).

For every still arrangement of B1's class (every clock rate and every rulers of the class, any
shape) and every open, preconnected set `U` of places in `V` free of content (the reading of `hfix`
and `hR00`, each stated with no amount; no further hypothesis), with

* `hfix`: `Δ_h ln f = 0` on `U`: the one fixed number in each observer's law for every region,
  each observer on the boundary with its own reading, in its local form with no amount
  (`C²Δ_h ln f = 4πGρ_A`, `ρ_A = 0`): his one fixed number (object (2)) put into our derivation, the
  hypothesis under test;
* `hR00`: `R₀₀ = 0` at every point whose place lies in `U`: his printed time–time equation for
  empty space (object (3); comparison side, IMPORT), the only one of his ten equations used;

the gradient of the clock rate is zero on `U` (so the holding acceleration `C²d ln f` is zero
there), the reading field of every box in `U` is zero, and the clock rate is the same at every
place of `U`. With the fixed-number law on a closed surface, `∮a·ν dA_h = 4πG𝓜_inside`, every
closed surface in `U` then encloses no amount (a substitution of `a = 0` into that law). The proof:
`R₀₀ = C²f·Δ_h f` (`ricci_00`) and `f > 0` give `Δ_h f = 0`; with `Δ_h ln f = 0` the identity
`Δ_h f/f − Δ_h ln f = |d ln f|²_h` (`lap_log`) gives `|df|²_h = 0`, and `h⁻¹` is positive definite.
The premise of general relativity it bears on: E1, that the amount of energy of the source is one
number for every observer (his object (2)); with it in every observer's law, not even his own
time–time equation for empty space holds around a nonzero amount, for any shape and any rulers.
Class: every still arrangement, every connected open set free of content. Gate: G1 the document's
5.2 (C4; it replaces the round LO-4); G2 none on file; G3 GENERAL (any shape, any rulers); G4 to G6
pass (G6: stronger than the round two-equation form it replaces); G7 needed; G8 N; G9 CHECK-COMPARE
7.3. -/
theorem fixed_number_excludes_empty_time_time {C : ℝ} {f : E3 → ℝ}
    {h : E3 → Matrix (Fin 3) (Fin 3) ℝ} {V : Set E3} (D : StillArrangement C f h V)
    {U : Set E3} (hUV : U ⊆ V) (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hfix : ∀ z ∈ U, lapRulers h (fun w => Real.log (f w)) z = 0)
    (hR00 : ∀ x : X4, placeOf x ∈ U → ricci (arrangementMetric C f h) x 0 0 = 0) :
    (∀ z ∈ U, ∀ k, pdS k f z = 0) ∧ (∀ z ∈ U, ∀ i, readingField C f h i z = 0) ∧
      (∀ z ∈ U, ∀ w ∈ U, f z = f w) := by
  have hC := D.hC
  -- his time–time equation gives `Δ_h f = 0` on `U`
  have hlap : ∀ z ∈ U, lapRulers h f z = 0 := by
    intro z hz
    have hx : placeOf (Matrix.vecCons (0 : ℝ) z) = z := placeOf_vecCons 0 z
    have h00 := hR00 (Matrix.vecCons 0 z) (by rw [hx]; exact hz)
    rw [D.ricci_00 (by rw [hx]; exact hUV hz), hx] at h00
    have hk : C ^ 2 * f z ≠ 0 := mul_ne_zero (pow_ne_zero 2 hC) (D.f_ne (hUV hz))
    exact (mul_eq_zero.mp h00).resolve_left hk
  -- so `|d f|²_h = 0`, and the gradient is zero
  have hgrad : ∀ z ∈ U, ∀ k, pdS k f z = 0 := by
    intro z hz
    have hf := D.f_ne (hUV hz)
    have hq : ∑ a, ∑ b, (h z)⁻¹ a b * pdS a f z * pdS b f z = 0 := by
      have := lap_log D (hUV hz)
      rw [hfix z hz, hlap z hz, zero_div, zero_sub] at this
      have h' := this.symm
      rw [neg_eq_zero, div_eq_zero_iff] at h'
      exact h'.resolve_right (pow_ne_zero 2 hf)
    have hpd : ((h z)⁻¹).PosDef := (D.h_pos z (hUV hz)).inv
    by_contra hne
    push Not at hne
    obtain ⟨k, hk⟩ := hne
    set v : Fin 3 → ℝ := fun a => pdS a f z with hv
    have hv0 : v ≠ 0 := fun h0 => hk (by simpa [hv] using congrFun h0 k)
    have hpos := hpd.dotProduct_mulVec_pos hv0
    have e : star v ⬝ᵥ ((h z)⁻¹ *ᵥ v) = ∑ a, ∑ b, (h z)⁻¹ a b * pdS a f z * pdS b f z := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, hv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [e, hq] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨hgrad, fun z hz i => ?_, ?_⟩
  · simp [readingField, hgrad z hz]
  · have hdiff : DifferentiableOn ℝ f U := fun z hz => (D.diff_f (hUV hz)).differentiableWithinAt
    have hzero : U.EqOn (fderiv ℝ f) 0 := by
      intro z hz
      ext w
      rw [fderiv_eq_sum_pdS]
      simp [hgrad z hz]
    exact fun z hz w hw => hUo.is_const_of_fderiv_eq_zero hUc hdiff hzero hz hw

open MeasureTheory in
/-- **The sum of the readings over a closed surface**, given by an area measure `μ` concentrated on
the surface and a label normal `n`: `∫ Σ_k n_k·R_k dμ`, with `R = readingField`, the readings vector
`C²√(det h)h⁻¹df`, the holding acceleration of each observer on a platform on the surface converted
into A's units, times the area on the rulers per unit of label area. The form of `boxReadings` for
a surface that is not a box. A definition (mathematics). -/
noncomputable def surfaceReadings (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (μ : Measure E3) (n : Fin 3 → E3 → ℝ) : ℝ :=
  ∫ z, ∑ k, n k z * readingField C f h k z ∂μ

open MeasureTheory in
/-- **The amount an observer on a platform with clock rate `f_p` reads inside a closed surface**, in
its own units, through the readings over the surface: `surfaceReadings/(4πG f_p)` (the form of
`amountReadBox`). A definition. Its reading as the amount inside is law (T) on the boundary
(`law_from_point_amount`; H-P, HINT). -/
noncomputable def amountReadSurface (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (G : ℝ) (μ : Measure E3) (n : Fin 3 → E3 → ℝ) (fp : ℝ) : ℝ :=
  surfaceReadings C f h μ n / (4 * Real.pi * G * fp)

open MeasureTheory in
/-- **F7.5S: with the one fixed number in the law of the observers on two closed surfaces of equal
clock rate, and his time–time equation for empty space on the shell between them, the clock rate is
the same across the closed shell and there is no amount; surfaces of different clock rates never
both hold that law** (`reviews\CHECK-F75S.md`, item (b); REV-DOC11 section 6, item 4).

For every still arrangement of B1's class (every clock rate and every rulers of the class, any
shape), every `G ≠ 0` and every `M`; every open, preconnected, bounded set `Ω` of places (the
shell) with its closure in `V`; every nonempty `S₁`, `S₂` inside the closure of `Ω` with `f = θ₁`
at every place of `S₁` and `f = θ₂` at every place of `S₂` (surfaces of equal clock rate); every
measures `μ₁`, `μ₂` concentrated on `S₁`, `S₂` (their areas) and every label normals `n₁`, `n₂`;
with the hypotheses

* `hdiv`, the divergence theorem on `Ω`: for every vector of functions with one continuous
  derivative on `V`, the integral over `Ω` of its divergence is its total over `S₂` (with `μ₂`,
  `n₂`) minus its total over `S₁` (with `μ₁`, `n₁`). Mathematics that the Lean library does not have:
  Mathlib carries the divergence theorem on boxes (`box_readings_eq`) and not yet on a region bounded
  by curved surfaces. It is a HYPOTHESIS here, named as such, and this statement is weaker than its
  derivation by exactly that hypothesis (the derivation uses the theorem of analysis; CHECK-F75S,
  section 10);
* `hR00`, `R₀₀ = 0` at every point whose place lies in `Ω`: his printed time–time equation for
  empty space (object (3); IMPORT, comparison side), the only one of his ten equations used;
* `hfix₁`, `hfix₂`, the one fixed number `M` in the law of the observers on `S₁` and on `S₂`: the
  amount each reads through the readings over its surface, `surfaceReadings/(4πGθ_i)`, is `M` (his
  object (2), E1, put into our derivation: the hypothesis under test, IMPORT, comparison side; the
  form of the law, law (T) read on the boundary: H-P, HINT); on each surface every observer has the
  same clock rate, so each law is read in one set of units; the same `M` on both (his object (2)
  itself; on our side A3.1, `complete_amount`, for the same content);

every partial derivative of `f` is zero on the closure of `Ω`, `f` is the same at every two places
of it, `θ₁ = θ₂`, and `M = 0`. The proof: `R₀₀ = C²f·Δ_h f` (`ricci_00`) gives `Δ_h f = 0` on `Ω`;
the divergence theorem for the readings vector (`divergence_readingField`) gives the same total over
both surfaces, and for `f` times it gives `∫_Ω C²√(det h)|df|²_h = θ₂K − θ₁K`; the fixed number on
both surfaces makes that zero, and `h⁻¹` is positive definite. With `𝓜/θ_i` (A3.3) in the place of
`M`, `hR00` and the laws on `S₁` and `S₂` are one condition, for every `θ₁` and `θ₂` (CHECK-F75S,
section 2, step 6: mathematics, not a conclusion of this statement, and not a result: agreement of
ours with his time–time equation is never one).

Which of Einstein's objects it tests: his object (2), the one fixed number (in the law of the
observers on two surfaces of equal clock rate), with his time–time equation for empty space (object
(3)) as a hypothesis on the comparison side. The premise of general relativity it bears on: E1,
that the amount of energy of the source is one number for every observer; put into the law of the
observers on two closed surfaces of equal clock rate around a content, where no reading of
different units is added, his one number and his own time–time equation for empty space between
the surfaces leave only a constant clock rate across the shell and no amount. Class (G3): every
still arrangement, every rulers, every shell and every pair of sets of equal clock rate in its
closure, any shape; no body, centre, number of bodies, chosen clock, power or special place; there
is no difference between inside and outside `L`. GENERAL, with the named hypothesis `hdiv`.
The sets `S₁`, `S₂` are not asked to be disjoint, closed, nested or the whole boundary of `Ω` (the
derivation's H1): what the shell's geometry gives enters through `hdiv` alone, so in that respect the
class is wider than the derivation's. The derivation's `a = 0` on the closed shell and
`Φ(S₁) = Φ(S₂) = 0` follow from the first conclusion by substitution (`a = C²d ln f`; the readings
vector is zero where `df = 0`).
Stronger than `fixed_number_excludes_empty_time_time` in its use of his object (2) (asked only on
two surfaces), narrower in its class (it needs the shell); neither is a corollary of the other
(CHECK-F75S, section 4). Gate: G1 Document 7, claim (3) and 3.5 (iv), Appendix A.9; G2 none on
file (`fixed_number_excludes_empty_time_time` needs the law on every region;
`still_solution_amount_over_clock` needs the law at infinite distance, on boxes); G3 GENERAL; G4
pass; G5 pass (objection 4 answered by a general statement); G6 it replaces nothing; G7 needed for
Document 7's claim (3), 3.5 (iv) and A.9; G8 N; G9 its physics proof is Document 7's 7.1, F7.5S,
from CHECK-F75S section 2. -/
theorem fixed_number_on_clock_surfaces_excludes_empty_time_time {C : ℝ} {f : E3 → ℝ}
    {h : E3 → Matrix (Fin 3) (Fin 3) ℝ} {V : Set E3} (D : StillArrangement C f h V)
    {Ω S₁ S₂ : Set E3} (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩV : closure Ω ⊆ V)
    (hS₁ : S₁ ⊆ closure Ω) (hS₂ : S₂ ⊆ closure Ω) (hne₁ : S₁.Nonempty) (hne₂ : S₂.Nonempty)
    {θ₁ θ₂ : ℝ} (hθ₁ : ∀ z ∈ S₁, f z = θ₁) (hθ₂ : ∀ z ∈ S₂, f z = θ₂)
    {μ₁ μ₂ : Measure E3} (hμ₁ : μ₁ S₁ᶜ = 0) (hμ₂ : μ₂ S₂ᶜ = 0) (n₁ n₂ : Fin 3 → E3 → ℝ)
    (hdiv : ∀ F : Fin 3 → E3 → ℝ, (∀ i, ContDiffOn ℝ 1 (F i) V) →
      ∫ z in Ω, ∑ i, pdS i (F i) z =
        (∫ z, ∑ k, n₂ k z * F k z ∂μ₂) - ∫ z, ∑ k, n₁ k z * F k z ∂μ₁)
    (hR00 : ∀ x : X4, placeOf x ∈ Ω → ricci (arrangementMetric C f h) x 0 0 = 0)
    {G M : ℝ} (hG : G ≠ 0)
    (hfix₁ : amountReadSurface C f h G μ₁ n₁ θ₁ = M)
    (hfix₂ : amountReadSurface C f h G μ₂ n₂ θ₂ = M) :
    (∀ z ∈ closure Ω, ∀ k, pdS k f z = 0) ∧
      (∀ z ∈ closure Ω, ∀ w ∈ closure Ω, f z = f w) ∧ θ₁ = θ₂ ∧ M = 0 := by
  have hC := D.hC
  have hΩV' : Ω ⊆ V := subset_closure.trans hΩV
  obtain ⟨z₁, hz₁⟩ := hne₁
  obtain ⟨z₂, hz₂⟩ := hne₂
  have hθ₁0 : θ₁ ≠ 0 := by rw [← hθ₁ z₁ hz₁]; exact D.f_ne (hΩV (hS₁ hz₁))
  have hθ₂0 : θ₂ ≠ 0 := by rw [← hθ₂ z₂ hz₂]; exact D.f_ne (hΩV (hS₂ hz₂))
  -- his time–time equation for empty space gives `Δ_h f = 0` on the shell (`ricci_00`)
  have hlap : ∀ z ∈ Ω, lapRulers h f z = 0 := by
    intro z hz
    have hx : placeOf (Matrix.vecCons (0 : ℝ) z) = z := placeOf_vecCons 0 z
    have h00 := hR00 (Matrix.vecCons 0 z) (by rw [hx]; exact hz)
    rw [D.ricci_00 (by rw [hx]; exact hΩV' hz), hx] at h00
    have hk : C ^ 2 * f z ≠ 0 := mul_ne_zero (pow_ne_zero 2 hC) (D.f_ne (hΩV' hz))
    exact (mul_eq_zero.mp h00).resolve_left hk
  set R : Fin 3 → E3 → ℝ := fun i => readingField C f h i with hR
  have hRc : ∀ i, ContDiffOn ℝ 2 (R i) V := fun i => readingField_contDiffOn D i
  set K₁ := surfaceReadings C f h μ₁ n₁ with hK₁
  set K₂ := surfaceReadings C f h μ₂ n₂ with hK₂
  -- the divergence theorem for the readings: `K₂ − K₁ = ∫_Ω C²√(det h)Δ_h f = 0`
  have hK : K₂ = K₁ := by
    have := hdiv R (fun i => (hRc i).of_le (by norm_num))
    have e0 : ∫ z in Ω, ∑ i, pdS i (R i) z = 0 := by
      rw [setIntegral_congr_fun hΩo.measurableSet (g := fun _ => (0 : ℝ)) (fun z hz => by
        simp only [hR]
        rw [divergence_readingField D (hΩV' hz), hlap z hz]
        ring)]
      simp
    rw [e0] at this
    have : K₂ - K₁ = 0 := by rw [hK₁, hK₂]; unfold surfaceReadings; linarith
    linarith
  -- the second identity, for `f` times the readings
  set q : E3 → ℝ := fun z => ∑ i, R i z * pdS i f z with hq
  have hbd : ∀ (μ : Measure E3) (S : Set E3) (n : Fin 3 → E3 → ℝ) (θ : ℝ), μ Sᶜ = 0 →
      (∀ z ∈ S, f z = θ) →
      ∫ z, ∑ k, n k z * (fun w => f w * R k w) z ∂μ = θ * surfaceReadings C f h μ n := by
    intro μ S n θ hμ hθ
    have hae : ∀ᵐ z ∂μ, z ∈ S := ae_iff.mpr hμ
    unfold surfaceReadings
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    simp only [hR, hθ z hz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hE : ∫ z in Ω, q z = θ₂ * K₂ - θ₁ * K₁ := by
    have hF : ∀ i, ContDiffOn ℝ 1 (fun w => f w * R i w) V := fun i =>
      (D.f_C3.of_le (by norm_num)).mul ((hRc i).of_le (by norm_num))
    have := hdiv (fun i w => f w * R i w) hF
    rw [hbd μ₂ S₂ n₂ θ₂ hμ₂ hθ₂, hbd μ₁ S₁ n₁ θ₁ hμ₁ hθ₁] at this
    rw [← this]
    refine setIntegral_congr_fun hΩo.measurableSet fun z hz => ?_
    have hzV := hΩV' hz
    have hdR : ∀ i, DifferentiableAt ℝ (R i) z := fun i =>
      ((hRc i).contDiffAt (D.isOpen.mem_nhds hzV)).differentiableAt (by norm_num)
    simp only [hq]
    rw [show (∑ i, pdS i (fun w => f w * R i w) z) =
        f z * ∑ i, pdS i (R i) z + ∑ i, R i z * pdS i f z by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pdS_mul (D.diff_f hzV) (hdR i)]]
    simp only [hR]
    rw [divergence_readingField D hzV, hlap z hz]
    ring
  -- the fixed number on both surfaces: `(θ₂ − θ₁)·K = 0`, so the integral of `q` is zero
  have hfK₁ : K₁ = 4 * Real.pi * G * M * θ₁ := by
    have h4 : 4 * Real.pi * G * θ₁ ≠ 0 := by positivity
    rw [← hfix₁]; unfold amountReadSurface; rw [← hK₁]; field_simp
  have hfK₂ : K₂ = 4 * Real.pi * G * M * θ₂ := by
    have h4 : 4 * Real.pi * G * θ₂ ≠ 0 := by positivity
    rw [← hfix₂]; unfold amountReadSurface; rw [← hK₂]; field_simp
  have hq0 : ∫ z in Ω, q z = 0 := by
    have h2' : K₁ = 4 * Real.pi * G * M * θ₂ := hK.symm.trans hfK₂
    rw [hE, hK]
    linear_combination θ₂ * hfK₁ - θ₁ * h2'
  -- `q = C²√(det h)|df|²_h ≥ 0`, zero only where `df = 0`
  have hqform : ∀ z ∈ V, q z = C ^ 2 * Real.sqrt (h z).det *
      ∑ a, ∑ b, (h z)⁻¹ a b * pdS a f z * pdS b f z := by
    intro z hz
    simp only [hq, hR, readingField, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hquad : ∀ z ∈ V, 0 ≤ ∑ a, ∑ b, (h z)⁻¹ a b * pdS a f z * pdS b f z ∧
      (∑ a, ∑ b, (h z)⁻¹ a b * pdS a f z * pdS b f z = 0 → ∀ k, pdS k f z = 0) := by
    intro z hz
    have hpd : ((h z)⁻¹).PosDef := (D.h_pos z hz).inv
    set v : Fin 3 → ℝ := fun a => pdS a f z with hv
    have e : star v ⬝ᵥ ((h z)⁻¹ *ᵥ v) = ∑ a, ∑ b, (h z)⁻¹ a b * pdS a f z * pdS b f z := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, hv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    refine ⟨?_, fun h0 k => ?_⟩
    · rw [← e]
      by_cases hv0 : v = 0
      · simp [hv0]
      · exact (hpd.dotProduct_mulVec_pos hv0).le
    · by_contra hk
      have hv0 : v ≠ 0 := fun h' => hk (by simpa [hv] using congrFun h' k)
      have hpos := hpd.dotProduct_mulVec_pos hv0
      rw [e, h0] at hpos
      exact lt_irrefl 0 hpos
  have hqnn : ∀ z ∈ V, 0 ≤ q z := by
    intro z hz
    rw [hqform z hz]
    exact mul_nonneg (mul_nonneg (sq_nonneg C) (Real.sqrt_nonneg _)) (hquad z hz).1
  have hqc : ContinuousOn q V := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (hRc i).continuousOn.mul (D.pdS_f_C2 i).continuousOn
  have hint : IntegrableOn q Ω := by
    have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
    exact ((hqc.mono hΩV).integrableOn_compact hcpt).mono_set subset_closure
  have hae0 : q =ᵐ[volume.restrict Ω] 0 := by
    refine (setIntegral_eq_zero_iff_of_nonneg_ae ?_ hint).mp hq0
    exact ae_restrict_of_forall_mem hΩo.measurableSet fun z hz => hqnn z (hΩV' hz)
  have hq0' : Set.EqOn q 0 Ω :=
    Measure.eqOn_open_of_ae_eq hae0 hΩo (hqc.mono hΩV') continuousOn_const
  -- so `df = 0` on the shell, and on its closure
  have hgradΩ : ∀ z ∈ Ω, ∀ k, pdS k f z = 0 := by
    intro z hz
    have hzV := hΩV' hz
    have h0 := hq0' hz
    simp only [Pi.zero_apply] at h0
    rw [hqform z hzV] at h0
    have hs : Real.sqrt (h z).det ≠ 0 := (Real.sqrt_pos.mpr (D.h_pos z hzV).det_pos).ne'
    have hc2 : C ^ 2 * Real.sqrt (h z).det ≠ 0 := mul_ne_zero (pow_ne_zero 2 hC) hs
    exact (hquad z hzV).2 ((mul_eq_zero.mp h0).resolve_left hc2)
  have hgrad : ∀ z ∈ closure Ω, ∀ k, pdS k f z = 0 := by
    intro z hz k
    have hEq : Set.EqOn (pdS k f) (fun _ => (0 : ℝ)) Ω := fun w hw => hgradΩ w hw k
    exact Set.EqOn.of_subset_closure hEq ((D.pdS_f_C2 k).continuousOn.mono hΩV)
      continuousOn_const subset_closure le_rfl hz
  -- `f` is constant on the shell, and on its closure
  obtain ⟨w₀, hw₀⟩ : Ω.Nonempty := by
    by_contra hE0
    rw [Set.not_nonempty_iff_eq_empty] at hE0
    rw [hE0, closure_empty] at hS₁
    exact hS₁ hz₁
  have hconstΩ : Set.EqOn f (fun _ => f w₀) Ω := by
    have hdiff : DifferentiableOn ℝ f Ω := fun z hz => (D.diff_f (hΩV' hz)).differentiableWithinAt
    have hzero : Ω.EqOn (fderiv ℝ f) 0 := by
      intro z hz
      ext w
      rw [fderiv_eq_sum_pdS]
      simp [hgradΩ z hz]
    exact fun z hz => hΩo.is_const_of_fderiv_eq_zero hΩc hdiff hzero hz hw₀
  have hconst : Set.EqOn f (fun _ => f w₀) (closure Ω) :=
    Set.EqOn.of_subset_closure hconstΩ (D.f_C3.continuousOn.mono hΩV) continuousOn_const
      subset_closure le_rfl
  have hθ : θ₁ = θ₂ := by
    rw [← hθ₁ z₁ hz₁, ← hθ₂ z₂ hz₂, hconst (hS₁ hz₁), hconst (hS₂ hz₂)]
  -- the readings on `S₁` are zero, so the amount read is zero, and the fixed number with it
  have hK0 : K₁ = 0 := by
    have hae : ∀ᵐ z ∂μ₁, z ∈ S₁ := ae_iff.mpr hμ₁
    rw [hK₁]
    unfold surfaceReadings
    rw [integral_eq_zero_of_ae]
    filter_upwards [hae] with z hz
    have hzc := hS₁ hz
    simp [readingField, hgrad z hzc]
  refine ⟨hgrad, fun z hz w hw => by rw [hconst hz, hconst hw], hθ, ?_⟩
  rw [← hfix₁]
  unfold amountReadSurface
  rw [← hK₁, hK0, zero_div]

/-! ### A member of the class of F7.5S: the open unit box of labels, with the divergence theorem
discharged by Mathlib's theorem on boxes. Every definition and step below is mathematics. -/

/-- The open unit box of labels, `(0, 1)³`. A definition. -/
def unitBoxOpen : Set E3 := Set.pi Set.univ fun _ => Set.Ioo (0 : ℝ) 1

/-- The face `i` of the unit box, in the labels other than `i`. A definition. -/
def boxFace (i : Fin 3) : Set (Fin 2 → ℝ) :=
  Set.Icc ((0 : E3) ∘ Fin.succAbove i) ((1 : E3) ∘ Fin.succAbove i)

open MeasureTheory in
/-- The area measure of the three faces of the unit box on which one label is `c`: the area of each
face carried onto it. A definition. -/
noncomputable def faceMeasure (c : ℝ) : Measure E3 :=
  ∑ i : Fin 3, (volume.restrict (boxFace i)).map (fun y => (Fin.insertNth i c y : E3))

/-- The label normal on those faces: `1` along the label that is `c`, `0` along the others. A
definition. -/
noncomputable def faceNormal (c : ℝ) (k : Fin 3) (z : E3) : ℝ := if z k = c then 1 else 0

/-- A step: a face is carried into the labels by a measurable embedding. Mathematics. -/
theorem insertNth_embedding (i : Fin 3) (c : ℝ) :
    MeasurableEmbedding (fun y : Fin 2 → ℝ => (Fin.insertNth i c y : E3)) := by
  have h1 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm.measurableEmbedding
  have h2 := measurableEmbedding_prodMk_left (β := Fin 2 → ℝ) c
  have e : (fun y : Fin 2 → ℝ => (Fin.insertNth i c y : E3)) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm ∘ Prod.mk c := by
    funext y; rfl
  rw [e]
  exact h1.comp h2

/-- A step: the embedding of a face is continuous. Mathematics. -/
theorem insertNth_continuous (i : Fin 3) (c : ℝ) :
    Continuous (fun y : Fin 2 → ℝ => (Fin.insertNth i c y : E3)) :=
  Continuous.finInsertNth i continuous_const continuous_id

open MeasureTheory in
/-- A step: the total over the faces on which one label is `c`, of every continuous vector of
functions, is the sum of the face integrals of its components across them. Mathematics. -/
theorem faceMeasure_integral (c : ℝ) (F : Fin 3 → E3 → ℝ) (hF : ∀ k, Continuous (F k)) :
    ∫ z, ∑ k, faceNormal c k z * F k z ∂(faceMeasure c) =
      ∑ i : Fin 3, ∫ y in boxFace i, F i (Fin.insertNth i c y) := by
  have hae : ∀ i : Fin 3, ∀ᵐ y ∂(volume.restrict (boxFace i)),
      ∑ k, faceNormal c k (Fin.insertNth i c y : E3) * F k (Fin.insertNth i c y) =
        F i (Fin.insertNth i c y) := by
    intro i
    have hne : ∀ᵐ y : Fin 2 → ℝ ∂volume, ∀ j, y j ≠ c := by
      rw [ae_all_iff]
      intro j
      rw [volume_pi]
      exact Measure.ae_eval_ne (fun _ : Fin 2 => (volume : Measure ℝ)) j c
    filter_upwards [ae_restrict_of_ae hne] with y hy
    rw [Fin.sum_univ_succAbove _ i]
    simp only [faceNormal, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ite_true,
      one_mul]
    simp [hy]
  have hint : ∀ i : Fin 3, Integrable (fun y => F i (Fin.insertNth i c y : E3))
      (volume.restrict (boxFace i)) := fun i =>
    ((hF i).comp (insertNth_continuous i c)).continuousOn.integrableOn_compact isCompact_Icc
  unfold faceMeasure
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [(insertNth_embedding i c).integral_map]
    exact integral_congr_ae (hae i)
  · intro i _
    rw [(insertNth_embedding i c).integrable_map_iff]
    exact (hint i).congr (by filter_upwards [hae i] with y hy; exact hy.symm)

open MeasureTheory in
/-- A step: the divergence theorem on the open unit box, written with the two face measures
(Mathlib's `integral_divergence_of_hasFDerivAt_off_countable'`, on boxes). Mathematics. -/
theorem unitBox_divergence (F : Fin 3 → E3 → ℝ) (hF : ∀ i, ContDiffOn ℝ 1 (F i) Set.univ) :
    ∫ z in unitBoxOpen, ∑ i, pdS i (F i) z =
      (∫ z, ∑ k, faceNormal 1 k z * F k z ∂(faceMeasure 1)) -
        ∫ z, ∑ k, faceNormal 0 k z * F k z ∂(faceMeasure 0) := by
  have hF' : ∀ i, ContDiff ℝ 1 (F i) := fun i => contDiffOn_univ.1 (hF i)
  have hc : ∀ i, Continuous (F i) := fun i => (hF' i).continuous
  rw [faceMeasure_integral 1 F hc, faceMeasure_integral 0 F hc, ← Finset.sum_sub_distrib]
  have hset : ∫ z in unitBoxOpen, ∑ i, pdS i (F i) z =
      ∫ z in Set.Icc (0 : E3) 1, ∑ i, pdS i (F i) z := by
    refine setIntegral_congr_set ?_
    unfold unitBoxOpen
    rw [volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  have hle : (0 : E3) ≤ 1 := fun _ => zero_le_one
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' (0 : E3) 1 hle F
    (fun i x => fderiv ℝ (F i) x) ∅ Set.countable_empty
    (fun i => (hc i).continuousOn)
    (fun x _ i => ((hF' i).differentiable one_ne_zero x).hasFDerivAt)
    (by
      refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
      refine Continuous.continuousOn ?_
      refine continuous_finsetSum _ fun i _ => ?_
      exact ((hF' i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  rw [hset]
  simp only [pdS]
  rw [hdiv]
  rfl

/-- A step: the closure of the open unit box is the closed unit box. Mathematics. -/
theorem closure_unitBoxOpen : closure unitBoxOpen = Set.Icc (0 : E3) 1 := by
  unfold unitBoxOpen
  rw [closure_pi_set]
  simp only [closure_Ioo zero_ne_one]
  rw [← Set.pi_univ_Icc]
  rfl

/-- A step: the open unit box lies in the closed one. Mathematics. -/
theorem unitBoxOpen_sub : unitBoxOpen ⊆ Set.Icc (0 : E3) 1 := by
  rw [← closure_unitBoxOpen]; exact subset_closure

open MeasureTheory in
/-- A step: the face measure of the label value `c ∈ [0, 1]` is concentrated on the places of the
closed box with some label equal to `c`. Mathematics. -/
theorem faceMeasure_compl (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    faceMeasure c {z | z ∈ Set.Icc (0 : E3) 1 ∧ ∃ k, z k = c}ᶜ = 0 := by
  have hz : ∀ i : Fin 3, ((volume.restrict (boxFace i)).map
      (fun y => (Fin.insertNth i c y : E3))) {z | z ∈ Set.Icc (0 : E3) 1 ∧ ∃ k, z k = c}ᶜ = 0 := by
    intro i
    rw [(insertNth_embedding i c).map_apply, boxFace, Measure.restrict_apply' measurableSet_Icc]
    convert measure_empty (μ := (volume : Measure (Fin 2 → ℝ)))
    ext y
    constructor
    · rintro ⟨hy, hface⟩
      exact hy ⟨Fin.insertNth_mem_Icc.2 ⟨hc, hface⟩, i, Fin.insertNth_apply_same _ _ _⟩
    · intro h
      exact h.elim
  unfold faceMeasure
  rw [FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => hz i

/-- **A member of the class of `fixed_number_on_clock_surfaces_excludes_empty_time_time`: its
hypotheses can all be met.** For every `C ≠ 0` and every `G ≠ 0`: the still arrangement of
`stillArrangement_member` with `ℓ = 0` (the clock rate `1` at every place, flat rulers, every place
in `V`), the shell `Ω` the open unit box of labels (open, preconnected, bounded, its closure the
closed box), `S₁` and `S₂` the places of the closed box with some label `0`, and with some label
`1` (both of clock rate `θ₁ = θ₂ = 1`), `μ₁`, `μ₂` the areas of those faces (`faceMeasure`), `n₁`,
`n₂` their label normals (`faceNormal`), and `M = 0`: every hypothesis of the theorem holds, `hdiv`
by Mathlib's divergence theorem on boxes (`unitBox_divergence`), `hR00` by `ricci_member`, and the
fixed number `0` is the amount read through each family of faces. The theorem then gives its
conclusions for this member. It shows that the class is not empty; it is not a shell between two
nested closed surfaces, and the theorem asks none: the Lean statement takes the sets, their
measures and normals, and the divergence theorem as hypotheses. Every member has a constant clock
rate on the closed shell and `M = 0`: that is the theorem. Mathematics. Gate: G7 needed (a member of
the class, so that the statement is not empty); G8 one step. -/
theorem fixed_number_on_clock_surfaces_member {C G : ℝ} (hC : C ≠ 0) (hG : G ≠ 0) :
    (∀ z ∈ closure unitBoxOpen, ∀ k,
      pdS k (Proofs.General.Members.expClock (0 : E3 →L[ℝ] ℝ)) z = 0) ∧
    (∀ z ∈ closure unitBoxOpen, ∀ w ∈ closure unitBoxOpen,
      Proofs.General.Members.expClock (0 : E3 →L[ℝ] ℝ) z =
        Proofs.General.Members.expClock (0 : E3 →L[ℝ] ℝ) w) ∧
    (1 : ℝ) = 1 ∧ (0 : ℝ) = 0 := by
  have D := Proofs.General.Members.stillArrangement_member hC (0 : E3 →L[ℝ] ℝ)
  have hf1 : ∀ z, Proofs.General.Members.expClock (0 : E3 →L[ℝ] ℝ) z = 1 := by
    intro z; simp [Proofs.General.Members.expClock]
  have hpd0 : ∀ j, pdS j (Proofs.General.Members.expClock (0 : E3 →L[ℝ] ℝ)) = fun _ => 0 := by
    intro j
    rw [Proofs.General.Members.pdS_expClock]
    funext z; simp
  have hread : ∀ k z, readingField C (Proofs.General.Members.expClock (0 : E3 →L[ℝ] ℝ))
      Proofs.General.Members.flatRulers k z = 0 := by
    intro k z
    simp [readingField, hpd0]
  have hfix : ∀ c θ, amountReadSurface C (Proofs.General.Members.expClock (0 : E3 →L[ℝ] ℝ))
      Proofs.General.Members.flatRulers G (faceMeasure c) (faceNormal c) θ = 0 := by
    intro c θ
    simp [amountReadSurface, surfaceReadings, hread]
  have hcl := closure_unitBoxOpen
  refine fixed_number_on_clock_surfaces_excludes_empty_time_time D (Ω := unitBoxOpen)
    (S₁ := {z | z ∈ Set.Icc (0 : E3) 1 ∧ ∃ k, z k = 0})
    (S₂ := {z | z ∈ Set.Icc (0 : E3) 1 ∧ ∃ k, z k = 1})
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo)
    (convex_pi fun _ _ => convex_Ioo (0 : ℝ) 1).isPreconnected
    ((Metric.isBounded_Icc (0 : E3) 1).subset unitBoxOpen_sub)
    (Set.subset_univ _)
    (by rw [hcl]; exact fun z hz => hz.1) (by rw [hcl]; exact fun z hz => hz.1)
    ⟨0, ⟨le_rfl, fun _ => zero_le_one⟩, 0, rfl⟩ ⟨1, ⟨fun _ => zero_le_one, le_rfl⟩, 0, rfl⟩
    (θ₁ := 1) (θ₂ := 1) (fun z _ => hf1 z) (fun z _ => hf1 z)
    (faceMeasure_compl 0 ⟨le_rfl, zero_le_one⟩) (faceMeasure_compl 1 ⟨zero_le_one, le_rfl⟩)
    (faceNormal 0) (faceNormal 1) (fun F hF => unitBox_divergence F hF) ?_ hG (hfix 0 1)
    (hfix 1 1)
  intro x _
  have := (Proofs.General.Members.ricci_member hC (0 : E3 →L[ℝ] ℝ) x).1
  rw [this]
  simp

end Proofs.General.FieldEquationsCompared

/-! ## The axioms of every theorem -/

#print axioms Proofs.General.FieldEquationsCompared.einstein_still_components
#print axioms Proofs.General.FieldEquationsCompared.along_direction_algebra
#print axioms Proofs.General.FieldEquationsCompared.frame_of_three
#print axioms Proofs.General.FieldEquationsCompared.einstein_along_direction
#print axioms Proofs.General.FieldEquationsCompared.einstein_convention_minus_ricci
#print axioms Proofs.General.FieldEquationsCompared.stillSource_covDiv
#print axioms Proofs.General.FieldEquationsCompared.lower_stillSource
#print axioms Proofs.General.FieldEquationsCompared.still_source_fails_only_space_space
#print axioms Proofs.General.FieldEquationsCompared.lap_log
#print axioms Proofs.General.FieldEquationsCompared.fixed_number_excludes_empty_time_time
#print axioms Proofs.General.FieldEquationsCompared.printedSource_covDiv
#print axioms Proofs.General.FieldEquationsCompared.trace_inv_mul_self
#print axioms Proofs.General.FieldEquationsCompared.printed_gap
#print axioms Proofs.General.FieldEquationsCompared.lower_printedSource
#print axioms Proofs.General.FieldEquationsCompared.printed_source_fails_only_space_space
#print axioms Proofs.General.FieldEquationsCompared.c_source_in_printed_form
#print axioms Proofs.General.FieldEquationsCompared.fixed_number_on_clock_surfaces_excludes_empty_time_time
#print axioms Proofs.General.FieldEquationsCompared.insertNth_embedding
#print axioms Proofs.General.FieldEquationsCompared.insertNth_continuous
#print axioms Proofs.General.FieldEquationsCompared.faceMeasure_integral
#print axioms Proofs.General.FieldEquationsCompared.unitBox_divergence
#print axioms Proofs.General.FieldEquationsCompared.closure_unitBoxOpen
#print axioms Proofs.General.FieldEquationsCompared.unitBoxOpen_sub
#print axioms Proofs.General.FieldEquationsCompared.faceMeasure_compl
#print axioms Proofs.General.FieldEquationsCompared.fixed_number_on_clock_surfaces_member
