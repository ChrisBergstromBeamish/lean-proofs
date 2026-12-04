import Mathlib
import Proofs.General.Curvature
import Proofs.General.Scale

/-!
# F6.11 · General/CurvatureAlongPaths: the clock rate along a path from the curvature between places

Module `Proofs.General.CurvatureAlongPaths` (LEAN-6B, Document 6, item F6.11 of the specification;
P-15; BRIDGE_PROOF Part G, steps G3 to G7, and its section 8, T3; 3 December 2026). Imports
Mathlib, `Proofs.General.Curvature` (B1: the class `StillArrangement`, `clock_curv` at about line
825, `covHess_spatial`, `christoffel_blocks`, `curvPlane`, `rulerChr`, `pdS`) and
`Proofs.General.Scale` (the bridge's factor `bridgeFactor`). No existing file is changed.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The author (3 December 2026): "Every lean proof must prove that it is general."

The author (23 November 2026, msg_490): "We can show that we can calculate the curvature of
space, and do GR calculations, by just integrating the curvature of m3,1 between to points."

The author (3 December 2026, msg_1223): "It's just the mathematical definition of curvature on
m3,1."

## The definition of curvature

The curvature is the mathematical definition of curvature on M3,1 (mathematics, DEFINITION; the
author, msg_1223): `riemann`, with `christoffel`, of the metric `−C²f²dt² + h` that the clock rate
`f` and the rulers `h` make (`arrangementMetric`). No other definition of curvature is used. The
component named here is the one `clock_curv` names: `C_u = R(e₀, u, e₀, u)`, with `e₀` the time
direction of unit length and `u` a distance vector (`clockCurvAt`). "Straightest path of the
rulers" is stated with the library's `christoffel` of the rulers alone (the same metric with the
clock rate `1`, as B1 reads the rulers).

## The claims

* **F6.11, `clock_along_straightest_path`.** For every still arrangement of the class of
  `still_metric_curvature` and every straightest path `γ` of the rulers lying in its open set:
  `(f∘γ)″ = C_{γ′} · (f∘γ)` at every point of the path; and the integrated form
  `f(γ(b)) = f(γ(a)) + (b − a)·(f∘γ)′(a) + ∫ₐᵇ (b − s)·C_{γ′}(s)·f(γ(s)) ds`. For a path at unit
  speed from `a = 0` to `b = ℓ`, `ℓ` is its length on the rulers and `C_{γ′}` is the project's
  `C_n` of the direction of the path: this is the author's sentence of msg_490 for the clock.
* **G5, `clock_curv_from_factor`.** At every point `γ(s₀)` of the path, the curvature component
  `C_{γ′(s₀)}` is the second derivative, along the path, of the bridge's factor
  `1/Γ(γ(s₀), γ(s)) = f(γ(s))/f(γ(s₀))` between the place and its neighbours, at `s = s₀`. By the
  bridge's conjunct (0) (`bridge_between_two_places`, with the clock step), `1/Γ = exp(W/C²)`,
  `W/C²` the integral of f · dr from `γ(s₀)` to `γ(s)`: so the curvature at a place is the second
  derivative of `exp(W/C²)` between the place and its neighbours (BRIDGE_PROOF G5).

Every other theorem of the module is a step inside these (a lemma that serves a proof is a step
inside it).

## The class

B1's class `StillArrangement C f h V`: a constant `C ≠ 0`; an open set `V` of places; a clock rate
`f`, positive with three continuous derivatives on `V`; rulers `h`, symmetric and positive definite
at every place of `V`, with three continuous derivatives on `V`. Every moment `t` (the arrangement
does not change in time, and the statements hold at every moment). Every straightest path of the
rulers in `V`, at any constant speed and with any parameter interval (unit speed is one instance).
No body, centre, number of bodies, chosen clock, power, symmetry of the arrangement or region named
by `L` is in a hypothesis; there is no difference between inside and outside `L`. One time
coordinate and three distance coordinates: the specific case the author allows.

## Premises, with their labels

* `riemann`, `christoffel`, `curvPlane`, `covHess`, `arrangementMetric`, `placeOf`, `pdS`,
  `rulerChr`, `bridgeFactor`, `clockCurvAt`: mathematics, DEFINITION.
* The class `StillArrangement`: hypotheses of mathematics on `f` and `h`.
* The path: it lies in `V`, has a velocity and an acceleration, and is a straightest path of the
  rulers (`γ″ᵏ = −Γᵏᵢⱼ γ′ⁱ γ′ʲ` with the Christoffel symbols of the rulers): mathematics (the path
  is chosen; nothing physical is assumed of it).
* Mathlib (mathematics): calculus, the fundamental theorem of calculus.
* No HINT, no UNTRACED and no OBSERVED premise. No statement of general relativity is a premise,
  and nothing is compared with it.

## What this module does not show

* Which `f` and `h` an arrangement has: results 6.1 and 6.3. The rods of the observers on
  platforms follow from f · dr through the bridge (`bridge_between_two_places`) for every family
  of observers in free motion with the bridge's speed and a time shared with the platforms
  (`joined_rods_from_bridge`: `h = 1 + (Γ² − 1) n n` along the family's motion `n`); which family
  carries one flat grid at a place, for an arbitrary distribution, is not yet understood
  (RULERS_FROM_CYCLES section 7, item 1; CHECK-DERIV section 5). At the centre of a body:
  The author (3 December 2026, msg_1227): "You can make a note that we have a manuscript in the works to explain this. We'll release the manuscript in the next 10 days."
* Arrangements that change in time: their metric is not yet derived (P-09, STUB-AT-ONCE); the
  definitions cover every metric, so its curvature along paths waits only on that metric.
-/

open Filter Topology

namespace Proofs.General.CurvatureAlongPaths

open Proofs.KnownFalse
open Proofs.BianchiGeneral
open Proofs.General.DoesNotImply
open Proofs.FieldEquations
open Proofs.General.Curvature
open Proofs.General.Scale

/-- The component `C_u = R(e₀, u, e₀, u)` of the curvature of `−C²f²dt² + h` at the moment `t` and
the place `z`, for the distance vector `u`, with `e₀ = (1/(C f), 0, 0, 0)` the time direction of
unit length: the component that `clock_curv` names (for an `h`-unit `u`, the project's `C_u`). A
definition (a component of `riemann`, not another curvature). -/
noncomputable def clockCurvAt (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ)
    (z u : E3) : ℝ :=
  curvPlane (arrangementMetric C f h) (Matrix.vecCons t z) (Pi.single 0 (C * f z)⁻¹)
    (Matrix.vecCons 0 u)

/-- A step (mathematics): the derivative of a function of the place along `w`, written with the
partial derivatives, `dF(w) = Σᵢ wⁱ ∂ᵢF`. -/
theorem fderiv_eq_sum_pdS (F : E3 → ℝ) (z w : E3) :
    fderiv ℝ F z w = ∑ i, w i * pdS i F z := by
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (Pi.single i (w i) : E3) = w i • (Pi.single i 1 : E3) := by
    ext j
    simp [Pi.single_apply]
  rw [e, map_smul, smul_eq_mul]
  rfl

namespace Steps

variable {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ} {V : Set E3}
variable (D : StillArrangement C f h V)
include D

/-- A step: the second partial derivatives of the clock rate are continuous on `V`. -/
theorem cont_pdS_pdS (i j : Fin 3) : ContinuousOn (pdS i (pdS j f)) V := by
  have h1 : ContDiffOn ℝ 1 (fun w => fderiv ℝ (pdS j f) w (Pi.single i 1)) V :=
    ((D.pdS_f_C2 j).fderiv_of_isOpen D.isOpen (by norm_num)).clm_apply contDiffOn_const
  exact h1.continuousOn

/-- A step: the Christoffel symbols of the rulers are continuous on `V`. -/
theorem cont_rulerChr (k i j : Fin 3) : ContinuousOn (fun z => rulerChr h z k i j) V := by
  have hinv : ∀ a b : Fin 3, ContinuousOn (fun z => (h z)⁻¹ a b) V := fun a b =>
    (contDiffOn_inv3 D.h_C3 (fun _ hw => D.det_ne hw) a b).continuousOn
  have hd : ∀ c a b : Fin 3, ContinuousOn (fun z => pdS c (fun w => h w a b) z) V := by
    intro c a b
    have h1 : ContDiffOn ℝ 2 (fun w => fderiv ℝ (fun w => h w a b) w (Pi.single c 1)) V :=
      ((D.h_C3 a b).fderiv_of_isOpen D.isOpen (by norm_num)).clm_apply contDiffOn_const
    exact h1.continuousOn
  have hl : ∀ l : Fin 3, ContinuousOn (fun z => (h z)⁻¹ k l *
      (pdS i (fun w => h w l j) z + pdS j (fun w => h w l i) z -
        pdS l (fun w => h w i j) z)) V := by
    intro l
    have h2 := (hinv k l).mul (((hd i l j).add (hd j l i)).sub (hd l i j))
    exact h2
  have hs : ContinuousOn (fun z => ∑ l, (h z)⁻¹ k l *
      (pdS i (fun w => h w l j) z + pdS j (fun w => h w l i) z - pdS l (fun w => h w i j) z)) V :=
    continuousOn_finsetSum _ fun l _ => hl l
  have h3 := (continuousOn_const (c := (1 / 2 : ℝ)) (s := V)).mul hs
  have e : (fun z => rulerChr h z k i j) = fun z => (1 / 2) * ∑ l, (h z)⁻¹ k l *
      (pdS i (fun w => h w l j) z + pdS j (fun w => h w l i) z - pdS l (fun w => h w i j) z) := by
    funext z
    simp only [rulerChr]
  rw [e]
  exact h3

/-- A step: `C_u · f = Σᵢⱼ uⁱuʲ (∂ᵢ∂ⱼf − Γᵐᵢⱼ ∂ₘf)` at every moment and every place of `V`, from
`clock_curv` and `covHess_spatial` (B1). -/
theorem clockCurvAt_mul (t : ℝ) {z : E3} (hz : z ∈ V) (u : E3) :
    clockCurvAt C f h t z u * f z = ∑ i : Fin 3, ∑ j : Fin 3, u i * u j *
      (pdS i (pdS j f) z - ∑ m, rulerChr h z m i j * pdS m f z) := by
  have hx : placeOf (Matrix.vecCons t z : X4) ∈ V := by rwa [placeOf_vecCons]
  have hc := D.clock_curv hx u
  have hcs : ∀ i j : Fin 3, covHess (arrangementMetric C f h) (fun y => f (placeOf y))
      (Matrix.vecCons t z) i.succ j.succ =
      pdS i (pdS j f) z - ∑ m, rulerChr h z m i j * pdS m f z := by
    intro i j
    rw [D.covHess_spatial hx, placeOf_vecCons]
  simp only [placeOf_vecCons, hcs] at hc
  unfold clockCurvAt
  rw [hc]
  have := D.f_ne hz
  field_simp

end Steps

/-- **F6.11. The clock rate along every straightest path of the rulers, from the curvature: the
author's "integrating the curvature of m3,1 between to points" for the clock.**

For every still arrangement `D : StillArrangement C f h V` (B1's class), every moment `t`, and
every path `γ` with velocity `γ′` and acceleration `γ″` on `[a, b]` (`hγ`, `hγ'`: mathematics) that
lies in `V` (`hV`) and is a straightest path of the rulers (`hgeo`:
`γ″ᵏ = −Σᵢⱼ Γᵏᵢⱼ γ′ⁱ γ′ʲ`, with `Γᵏᵢⱼ` the library's `christoffel` of the rulers alone, that is of
`arrangementMetric C 1 h`, in its distance indices): mathematics, the path is chosen:

* at every point `s` of `[a, b]`: `(f∘γ)′(s) = df(γ′(s))` and `(f∘γ)″(s) = C_{γ′(s)} · f(γ(s))`,
  with `C_u = R(e₀, u, e₀, u)` the component of the curvature that `clock_curv` names
  (`clockCurvAt`);
* the integrated form: `f(γ(b)) = f(γ(a)) + (b − a)·(f∘γ)′(a) + ∫ₐᵇ (b − s)·C_{γ′(s)}·f(γ(s)) ds`:
  an integral equation for the clock rate along the path, with the clock rate and its slope at the
  start and the curvature along the path as its data (that these data fix its solution is the
  uniqueness of solutions of a linear equation, not stated here).

For a path at unit speed from `a = 0` to `b = ℓ` this is the brief's form,
`f(γ(ℓ)) = f(γ(0)) + ℓ·(f∘γ)′(0) + ∫₀^ℓ (ℓ − s)·C(s)·f(γ(s)) ds`, with `ℓ` the length on the rulers
and `C(s)` the project's `C_n` in the direction of the path. Unit speed is not needed for the
statement: it holds for every straightest path at every constant speed. Dividing by `f(γ(a))`:
the ratio of the clock rates at the ends, `1/Γ(γ(a), γ(b))`, from the curvature along the path
(BRIDGE_PROOF G7).

Class: every clock rate and every rulers of B1's class, every moment, every straightest path in
`V`; no body, centre, number of bodies or region named by `L`; there is no difference between
inside and outside `L`. Labels: the curvature and the Christoffel symbols are mathematics,
DEFINITION (the author, msg_1223); the class and the path are hypotheses of mathematics. -/
theorem clock_along_straightest_path {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V) (t : ℝ) (γ γ' γ'' : ℝ → E3) (a b : ℝ)
    (hV : ∀ s ∈ Set.uIcc a b, γ s ∈ V)
    (hγ : ∀ s ∈ Set.uIcc a b, HasDerivAt γ (γ' s) s)
    (hγ' : ∀ s ∈ Set.uIcc a b, HasDerivAt γ' (γ'' s) s)
    (hgeo : ∀ s ∈ Set.uIcc a b, ∀ k : Fin 3, γ'' s k =
      -∑ i : Fin 3, ∑ j : Fin 3, christoffel (arrangementMetric C (fun _ => 1) h)
        (Matrix.vecCons t (γ s)) k.succ i.succ j.succ * γ' s i * γ' s j) :
    (∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun s => f (γ s)) (fderiv ℝ f (γ s) (γ' s)) s ∧
        HasDerivAt (fun s => fderiv ℝ f (γ s) (γ' s))
          (clockCurvAt C f h t (γ s) (γ' s) * f (γ s)) s) ∧
      f (γ b) = f (γ a) + (b - a) * fderiv ℝ f (γ a) (γ' a) +
        ∫ s in a..b, (b - s) * (clockCurvAt C f h t (γ s) (γ' s) * f (γ s)) := by
  have D1 := D.unitClock
  -- the Christoffel symbols of the rulers along the path
  have hchr : ∀ s ∈ Set.uIcc a b, ∀ k i j : Fin 3,
      christoffel (arrangementMetric C (fun _ => 1) h) (Matrix.vecCons t (γ s)) k.succ i.succ
        j.succ = rulerChr h (γ s) k i j := by
    intro s hs k i j
    have hy : placeOf (Matrix.vecCons t (γ s) : X4) ∈ V := by rw [placeOf_vecCons]; exact hV s hs
    have := (christoffel_blocks D1.hC _ (D1.f_ne hy) (D1.det_ne hy) (D1.diff_f hy)).2.2.2.2.2.2.2
      k i j
    rw [this, placeOf_vecCons]
  -- the slope of the clock rate along the path, with the partial derivatives
  have hslope : (fun s => fderiv ℝ f (γ s) (γ' s)) =
      fun s => ∑ i, γ' s i * pdS i f (γ s) := funext fun s => fderiv_eq_sum_pdS f (γ s) (γ' s)
  have hpoint : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun s => f (γ s)) (fderiv ℝ f (γ s) (γ' s)) s ∧
        HasDerivAt (fun s => fderiv ℝ f (γ s) (γ' s))
          (clockCurvAt C f h t (γ s) (γ' s) * f (γ s)) s := by
    intro s hs
    have hz := hV s hs
    refine ⟨(D.diff_f hz).hasFDerivAt.comp_hasDerivAt s (hγ s hs), ?_⟩
    rw [hslope]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        HasDerivAt (fun s => γ' s i * pdS i f (γ s))
          (γ'' s i * pdS i f (γ s) + γ' s i * fderiv ℝ (pdS i f) (γ s) (γ' s)) s := by
      intro i _
      exact (hasDerivAt_pi.mp (hγ' s hs) i).mul
        ((D.diff_pdS_f hz i).hasFDerivAt.comp_hasDerivAt s (hγ s hs))
    have hsum := HasDerivAt.sum hterm
    have e : (∑ i ∈ (Finset.univ : Finset (Fin 3)), fun s => γ' s i * pdS i f (γ s)) =
        fun s => ∑ i, γ' s i * pdS i f (γ s) := by
      funext σ
      simp [Finset.sum_apply]
    rw [e] at hsum
    refine hsum.congr_deriv ?_
    rw [Steps.clockCurvAt_mul D t hz]
    simp only [fderiv_eq_sum_pdS, hgeo s hs, hchr s hs, Fin.sum_univ_three]
    ring
  refine ⟨hpoint, ?_⟩
  -- the integrated form: the fundamental theorem of calculus for `f∘γ + (b − s)(f∘γ)′`
  set K : ℝ → ℝ := fun s => clockCurvAt C f h t (γ s) (γ' s) * f (γ s) with hKdef
  have hγc : ContinuousOn γ (Set.uIcc a b) := fun s hs => (hγ s hs).continuousAt.continuousWithinAt
  have hγ'c : ContinuousOn γ' (Set.uIcc a b) :=
    fun s hs => (hγ' s hs).continuousAt.continuousWithinAt
  have hmaps : Set.MapsTo γ (Set.uIcc a b) V := fun s hs => hV s hs
  have hci : ∀ i : Fin 3, ContinuousOn (fun s => γ' s i) (Set.uIcc a b) :=
    fun i => (continuous_apply i).comp_continuousOn hγ'c
  have hKc : ContinuousOn K (Set.uIcc a b) := by
    have hexpr : ContinuousOn (fun s => ∑ i : Fin 3, ∑ j : Fin 3, γ' s i * γ' s j *
        (pdS i (pdS j f) (γ s) - ∑ m, rulerChr h (γ s) m i j * pdS m f (γ s))) (Set.uIcc a b) := by
      refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      refine ((hci i).mul (hci j)).mul (((Steps.cont_pdS_pdS D i j).comp hγc hmaps).sub ?_)
      exact continuousOn_finsetSum _ fun m _ =>
        ((Steps.cont_rulerChr D m i j).comp hγc hmaps).mul
          (((D.pdS_f_C2 m).continuousOn).comp hγc hmaps)
    refine hexpr.congr fun s hs => ?_
    simp only [hKdef]
    exact Steps.clockCurvAt_mul D t (hV s hs) (γ' s)
  have hψ : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun s => f (γ s) + (b - s) * fderiv ℝ f (γ s) (γ' s)) ((b - s) * K s) s := by
    intro s hs
    obtain ⟨h1, h2⟩ := hpoint s hs
    have h3 := h1.add (((hasDerivAt_id' s).const_sub b).mul h2)
    refine h3.congr_deriv ?_
    simp only [hKdef]
    ring
  have hint : IntervalIntegrable (fun s => (b - s) * K s) MeasureTheory.volume a b :=
    ((continuousOn_const.sub continuousOn_id).mul hKc).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ hint
  simp only [hKdef, sub_self, zero_mul, add_zero] at hftc
  linarith

/-- **G5. The curvature at a place is the second derivative, along the path, of the bridge's factor
between the place and its neighbours** (BRIDGE_PROOF G5).

With the hypotheses of F6.11, for every point `s₀` of `[a, b]`, with `Γ(γ(s₀), γ(s)) =
f(γ(s₀))/f(γ(s))` the bridge's factor (`bridgeFactor`, DEFINITION):

* at every point `s` of `[a, b]`, the derivative of `s ↦ 1/Γ(γ(s₀), γ(s))` is `df(γ′(s))/f(γ(s₀))`;
* and the derivative of that slope at `s₀` is `C_{γ′(s₀)}`, the component `R(e₀, γ′, e₀, γ′)` of the
  curvature at the place `γ(s₀)` (`clockCurvAt`).

So the curvature component at a place is the second derivative of `1/Γ` between the place and its
neighbours along the path. By the bridge's conjunct (0) (`bridge_between_two_places`, with the clock
step), `1/Γ(γ(s₀), γ(s)) = exp(W/C²)`, `W/C²` the integral of f · dr from `γ(s₀)` to `γ(s)`: the
second derivative of `exp(W/C²)`. Class and labels: as F6.11. -/
theorem clock_curv_from_factor {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V) (t : ℝ) (γ γ' γ'' : ℝ → E3) (a b : ℝ)
    (hV : ∀ s ∈ Set.uIcc a b, γ s ∈ V)
    (hγ : ∀ s ∈ Set.uIcc a b, HasDerivAt γ (γ' s) s)
    (hγ' : ∀ s ∈ Set.uIcc a b, HasDerivAt γ' (γ'' s) s)
    (hgeo : ∀ s ∈ Set.uIcc a b, ∀ k : Fin 3, γ'' s k =
      -∑ i : Fin 3, ∑ j : Fin 3, christoffel (arrangementMetric C (fun _ => 1) h)
        (Matrix.vecCons t (γ s)) k.succ i.succ j.succ * γ' s i * γ' s j)
    (s₀ : ℝ) (hs₀ : s₀ ∈ Set.uIcc a b) :
    (∀ s ∈ Set.uIcc a b, HasDerivAt (fun σ => (bridgeFactor f (γ s₀) (γ σ))⁻¹)
      (fderiv ℝ f (γ s) (γ' s) / f (γ s₀)) s) ∧
      HasDerivAt (fun σ => fderiv ℝ f (γ σ) (γ' σ) / f (γ s₀))
        (clockCurvAt C f h t (γ s₀) (γ' s₀)) s₀ := by
  have hpoint := (clock_along_straightest_path D t γ γ' γ'' a b hV hγ hγ' hgeo).1
  have hf0 := D.f_ne (hV s₀ hs₀)
  have e : (fun σ => (bridgeFactor f (γ s₀) (γ σ))⁻¹) = fun σ => f (γ σ) / f (γ s₀) := by
    funext σ
    unfold bridgeFactor
    rw [inv_div]
  refine ⟨fun s hs => ?_, ?_⟩
  · rw [e]
    exact (hpoint s hs).1.div_const (f (γ s₀))
  · refine ((hpoint s₀ hs₀).2.div_const (f (γ s₀))).congr_deriv ?_
    field_simp

end Proofs.General.CurvatureAlongPaths

/-! ## The axioms of every theorem -/

#print axioms Proofs.General.CurvatureAlongPaths.fderiv_eq_sum_pdS
#print axioms Proofs.General.CurvatureAlongPaths.Steps.cont_pdS_pdS
#print axioms Proofs.General.CurvatureAlongPaths.Steps.cont_rulerChr
#print axioms Proofs.General.CurvatureAlongPaths.Steps.clockCurvAt_mul
#print axioms Proofs.General.CurvatureAlongPaths.clock_along_straightest_path
#print axioms Proofs.General.CurvatureAlongPaths.clock_curv_from_factor
