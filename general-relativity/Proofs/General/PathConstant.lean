import Mathlib
import Proofs.General.FieldEquations

/-!
# General/PathConstant: the constant of a free path that a symmetry of the clock rate and the rulers gives

Module `Proofs.General.PathConstant` (GO-1; the document "One Round Star, in Numbers", folder
`doc7`, result 9.1; 4 December 2026). Imports Mathlib and `Proofs.General.FieldEquations`
(`StillArrangement`, `pdS`, `carrierMomentum`, `lawForce`, `rulerForm`, `free_path`; for the
steps of `path_constant_converse_free` also `straightestAcc`, and with it `christoffel_static`,
`placeOf_vecCons`, `StillArrangement.metricClass` (`Proofs/General/Curvature.lean`),
`IsC3MetricOn.chr_C1` (`Proofs/BianchiGeneral.lean`), `arrangementMetric`
(`Proofs/General/DoesNotImply.lean`) and the definition `christoffel`
(`Proofs/ConservationDoesNotImplyEinstein.lean`: mathematics, a definition the general files stand
on where it stands now, LO-17 of `reviews\LEAN-W3_REACH.md`)). No existing
file is changed.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The derivation: `GR-Dec 3\doc7\derive\ROUND_STAR.md`, section 3 (GO-1), as corrected by its
independent check `GR-Dec 3\reviews\CHECK-ROUND.md`: C1 (the interval form; the checker's draft
`reviews\check_round_scripts\CR_GO1_integrated.lean`), C2 (the class condition), C3 (the wider form:
the converse, and for light the symmetry of `h/f²`). The deriver's scratch is
`doc7\derive\scripts\GO1_PathConstant_scratch.lean`; its name and the checker's are kept.

## The claims

* **`path_constant_of_symmetry`** (GO-1, Step 4, the derivative form). Where the flow of a vector
  field `ξ` leaves the clock rate and the rulers unchanged at the carrier's place, `ξ·p` has
  derivative zero along every path on which law (F) holds.
* **`path_constant_on_interval`** (GO-1, the statement of ROUND_STAR 3.2, C1). Along a path on an
  interval of moments with law (F) and the two symmetry hypotheses at every moment, `ξ·p` has the
  same value at every moment.
* **`path_constant_rate`** (GO-1, Steps 2 and 3, the identity). Along every path with law (F), the
  rate of `ξ·p` is `−(E/f)·ξ(f) + (E/(2C²f²))·(£_ξ h)(v, v)`, for every `ξ`.
* **`path_constant_light`**, **`path_constant_light_on_interval`** (C3, light). For light alone
  the two hypotheses can be replaced by one: `ξ` leaves `h/f²` unchanged, `£_ξ h = (2ξ(f)/f)·h`.
* **`path_constant_converse`** (C3, the converse). If `ξ·p` has derivative zero along every path
  through a place on which law (F) holds at that moment, for every velocity of a nonempty open set,
  and `E ≠ 0`, then
  `ξ(f) = 0` and `£_ξ h = 0` there.
* **`path_constant_converse_free`** (C3, the converse along free paths; REV-14, R14-25). The same
  conclusion with the hypothesis asked only of free paths (law (F) at every moment of an open
  interval of moments around `T`).

`symClock`, `lieRulers`, `pathRate` are definitions; `lieRulers_symm`, `quadratic_zero_of_zero_on_open`,
`law_path_through`, `straightestAcc_moment`, `contDiff_vecCons`, `straightestAcc_contDiffAt` and
`free_path_through` are steps inside the claims.

## The class, and the labels

Every clock rate `f > 0` and every rulers `h` of B1's class `StillArrangement C f h V` (three
continuous derivatives, `h` symmetric positive definite, `V` open), every vector field `ξ` with the
stated properties (a turn about an axis is one; a slide along a direction is another; none is
named), every carrier energy `E` in A's units, every path. No body, centre, number of bodies, shape,
power, value or special place; there is no difference between inside and outside `L`. One time
coordinate and three distance coordinates: the specific case the author allows. The physics is in
law (F) alone (`hF`): DERIVED in Document 6, 3.5 (ii), for every arrangement on which law (F) holds
in its grid form (L) with the carrier's energy in A's units the same along the path (the reversible
class, with R, HINT; where entries of the arrangement move, with 3.5 (ii)'s condition that the
carrier exchanges no energy with the moving entries; every arrangement every part of which is still
meets it: C2; `E` the same along the path is DERIVED from A3.1 and A3.2 for arrangements that do not
change in time, PATHS_DERIVATION Step 1, class (i)), with special relativity at a place (IMPORT,
reduced) and the force on a body the same
whatever else acts on it (UNTRACED); `free_path` (i) makes law (F) the same as the straightest paths
of `−C²f²dT² + h`. Light: SA-6 (DEFINITION), the hypothesis `hnull` of `light_path`. The symmetry
hypotheses are the class of `ξ`; every other step is mathematics. With `E = f·H` (A3.2) and
`v = f·v_own`, `ξ·p = h(ξ, P)`, `P = H·v_own/C²` the momentum the observer on a platform at the
carrier's place reads (special relativity at a place, IMPORT, reduced): `ROUND_STAR.md` 3.3, Step 5,
not a conjunct here.

Which of Einstein's objects they test: none. They are the general result the round star's paths are
instances of. The premise of general relativity they touch (Document 6's E6): that free bodies and
light follow the straightest paths of the metric as a postulate, and with it that a constant of a
free path comes from a symmetry of that metric. Here no straightest path and no constant of a path is
postulated: law (F) is DERIVED with the labels above, `free_path` (i) makes its paths the straightest
paths of `−C²f²dT² + h`, and the constant, its converse and its form for light are mathematics on law
(F). The burden is on the premise that free motion needs a law of its own (`ROUND_STAR.md` section 8
(b)).
-/

open Proofs.FieldEquations Proofs.General.Curvature Proofs.General.CurvatureAlongPaths
open Proofs.General.FieldEquations

namespace Proofs.General.PathConstant

/-- `ξ(f) = Σ_l ξ_l ∂_l f` at `z`: the rate of the clock rate along the flow of `ξ`. A definition. -/
noncomputable def symClock (ξ : E3 → E3) (f : E3 → ℝ) (z : E3) : ℝ :=
  ∑ l, ξ z l * pdS l f z

/-- The components of the Lie derivative of the rulers along `ξ` at `z`:
`(£_ξ h)_jk = Σ_l ξ_l ∂_l h_jk + Σ_i h_ik ∂_j ξ_i + Σ_i h_ji ∂_k ξ_i`. A definition. -/
noncomputable def lieRulers (ξ : E3 → E3) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ) (z : E3)
    (j k : Fin 3) : ℝ :=
  ∑ l, ξ z l * pdS l (fun y => h y j k) z +
    ∑ i, h z i k * pdS j (fun y => ξ y i) z +
    ∑ i, h z j i * pdS k (fun y => ξ y i) z

/-- The rate of `ξ·p` along a path with law (F) at the place `z` with the velocity `w` (Step 3 of
GO-1): `−(E/f)·ξ(f) + (E/(2C²f²))·Σ_jk (£_ξ h)_jk w_j w_k`. A definition. -/
noncomputable def pathRate (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ) (E : ℝ)
    (ξ : E3 → E3) (z w : E3) : ℝ :=
  -(E / f z) * symClock ξ f z +
    E / (2 * C ^ 2 * f z ^ 2) * ∑ j, ∑ k, lieRulers ξ h z j k * w j * w k

/-- **GO-1. The constant of a free path that a symmetry of the clock rate and the rulers gives**
(`ROUND_STAR.md` 3.2 and 3.3, Step 4; the deriver's scratch, verbatim).

For every arrangement of the class `StillArrangement C f h V`, every vector field `ξ` of the places
differentiable at the place, every path `x` with the velocity `v` on A's time and every carrier
energy `E` in A's units: if the flow of `ξ` leaves the clock rate unchanged at the place
(`ξ(f) = Σ_l ξ_l ∂_l f = 0`) and leaves the rulers unchanged there (the Lie derivative of `h` along
`ξ` is zero: `Σ_l ξ_l ∂_l h_jk + Σ_i h_ik ∂_j ξ_i + Σ_i h_ji ∂_k ξ_i = 0` for every `j, k`), and the
carrier's momentum `p = (E/(C²f²))·h·v` changes as law (F) gives (`hF`, the left side of
`free_path`'s equivalence (i); its labels in the module text), then `ξ · p` has derivative zero at
`T`. With `E = f·H` and `v = f·v_own`, `ξ · p = h(ξ, P)`: the momentum the observer on a platform
reads, along `ξ` (`ROUND_STAR.md` 3.3, Step 5: A3.2, and `P = H·v_own/C²` from special relativity at
a place, IMPORT, reduced; a reading, not a conjunct).

The premise of general relativity it touches: the straightest paths, and the constants of a path,
taken as a postulate (Document 6's E6); here they are mathematics on law (F) (module text).

Class (G3): every clock rate and every rulers of B1's class, every vector field, every path,
every carrier energy; no body, centre, number of bodies, chosen clock, power, value or special
place. A turn about an axis is one `ξ`; nothing here names one. Gate: G1 the document "One Round
Star, in Numbers", result 9.1 (the constant of a light path); G2 none on file (searched: no
symmetry, Lie derivative or constant along a path in the Lean project); G3 GENERAL; G4 pass; G5
answers no objection; G6 gives everything the repository's P4 asserted; G7 needed (without it P4
stays an IMPORT); G8 N; G9 `ROUND_STAR.md` 3.3. -/
theorem path_constant_of_symmetry {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V)
    {x v : ℝ → E3} {T E : ℝ} (ξ : E3 → E3) (hxV : x T ∈ V) (hx : HasDerivAt x (v T) T)
    (hξd : ∀ i, DifferentiableAt ℝ (fun y => ξ y i) (x T))
    (hξf : ∑ l, ξ (x T) l * pdS l f (x T) = 0)
    (hξh : ∀ j k, ∑ l, ξ (x T) l * pdS l (fun y => h y j k) (x T) +
        ∑ i, h (x T) i k * pdS j (fun y => ξ y i) (x T) +
        ∑ i, h (x T) j i * pdS k (fun y => ξ y i) (x T) = 0)
    (hF : HasDerivAt (carrierMomentum C f h E x v) (lawForce C f h E (x T) (v T)) T) :
    HasDerivAt (fun s => ∑ i, ξ (x s) i * carrierMomentum C f h E x v s i) 0 T := by
  set z := x T with hz
  set w := v T with hw
  have hf := D.f_ne hxV
  have hC := D.hC
  have hξx : ∀ i, HasDerivAt (fun s => ξ (x s) i) (∑ l, w l * pdS l (fun y => ξ y i) z) T := by
    intro i
    have := (hξd i).hasFDerivAt.comp_hasDerivAt T hx
    rw [fderiv_eq_sum_pdS] at this
    exact this
  have hp : ∀ i, HasDerivAt (fun s => carrierMomentum C f h E x v s i)
      (lawForce C f h E z w i) T := fun i => hasDerivAt_pi.1 hF i
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hξx i).fun_mul (hp i)
  refine hsum.congr_deriv ?_
  have s : ∀ a b, h z a b = h z b a := fun a b => D.h_symm hxV a b
  have K00 := hξh 0 0
  have K01 := hξh 0 1
  have K02 := hξh 0 2
  have K10 := hξh 1 0
  have K11 := hξh 1 1
  have K12 := hξh 1 2
  have K20 := hξh 2 0
  have K21 := hξh 2 1
  have K22 := hξh 2 2
  have sd : ∀ c a b, pdS c (fun y => h y a b) z = pdS c (fun y => h y b a) z :=
    fun c a b => D.pdS_eqOn hxV (fun y hy => D.h_symm hy a b) c
  simp only [carrierMomentum, lawForce, Fin.sum_univ_three, s 1 0, s 2 0, s 2 1,
    sd 0 1 0, sd 1 1 0, sd 2 1 0, sd 0 2 0, sd 1 2 0, sd 2 2 0, sd 0 2 1, sd 1 2 1, sd 2 2 1]
    at K00 K01 K02 K10 K11 K12 K20 K21 K22 hξf ⊢
  rw [← hz, ← hw]
  simp only [s 1 0, s 2 0, s 2 1]
  linear_combination (norm := skip) (-(E / f z)) * hξf +
    (E / (2 * C ^ 2 * f z ^ 2)) *
      (w 0 * w 0 * K00 + w 0 * w 1 * K01 + w 0 * w 2 * K02 +
       w 1 * w 0 * K10 + w 1 * w 1 * K11 + w 1 * w 2 * K12 +
       w 2 * w 0 * K20 + w 2 * w 1 * K21 + w 2 * w 2 * K22)
  field_simp
  ring

/-- **GO-1, the integrated form: the same value at every moment of the path** (`ROUND_STAR.md`
3.2, "the same at every point of every free path"; `CHECK-ROUND.md`, C1; the checker's draft,
verbatim).

Along a path on an interval of moments `[a, b]`, every place of which lies in `V`, with law (F) at
every moment (`hF`, labels in the module text) and the two hypotheses of the symmetry at every
place the path passes: `ξ · p` has the same value at every moment of `[a, b]`. The derivatives at `a`
and `b` are two-sided: a path given on a wider interval of moments meets them, and a path that begins
at `a` or ends at `b` meets them on every closed interval inside `(a, b)`. The pointwise theorem
`path_constant_of_symmetry` is its Step 4; the rest is mathematics (the zero derivative and
Mathlib's `constant_of_has_deriv_right_zero`). Class: as `path_constant_of_symmetry`, every interval
of moments. Gate: as `path_constant_of_symmetry`; G6 it carries the statement of 3.2, which the
pointwise form does not. -/
theorem path_constant_on_interval {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V)
    {x v : ℝ → E3} {E a b : ℝ} (ξ : E3 → E3)
    (hxV : ∀ s ∈ Set.Icc a b, x s ∈ V)
    (hx : ∀ s ∈ Set.Icc a b, HasDerivAt x (v s) s)
    (hξd : ∀ s ∈ Set.Icc a b, ∀ i, DifferentiableAt ℝ (fun y => ξ y i) (x s))
    (hξf : ∀ s ∈ Set.Icc a b, ∑ l, ξ (x s) l * pdS l f (x s) = 0)
    (hξh : ∀ s ∈ Set.Icc a b, ∀ j k, ∑ l, ξ (x s) l * pdS l (fun y => h y j k) (x s) +
        ∑ i, h (x s) i k * pdS j (fun y => ξ y i) (x s) +
        ∑ i, h (x s) j i * pdS k (fun y => ξ y i) (x s) = 0)
    (hF : ∀ s ∈ Set.Icc a b,
      HasDerivAt (carrierMomentum C f h E x v) (lawForce C f h E (x s) (v s)) s) :
    ∀ s ∈ Set.Icc a b,
      (∑ i, ξ (x s) i * carrierMomentum C f h E x v s i) =
        ∑ i, ξ (x a) i * carrierMomentum C f h E x v a i := by
  have hd : ∀ s ∈ Set.Icc a b,
      HasDerivAt (fun s => ∑ i, ξ (x s) i * carrierMomentum C f h E x v s i) 0 s :=
    fun s hs => path_constant_of_symmetry D ξ (hxV s hs) (hx s hs) (hξd s hs) (hξf s hs)
      (hξh s hs) (hF s hs)
  have hcont : ContinuousOn (fun s => ∑ i, ξ (x s) i * carrierMomentum C f h E x v s i)
      (Set.Icc a b) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  exact constant_of_has_deriv_right_zero hcont fun s hs =>
    (hd s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt

/-- **GO-1, Steps 2 and 3: the rate of `ξ·p` along every path with law (F), for every `ξ`**
(`ROUND_STAR.md` 3.3, Step 3; `CHECK-ROUND.md` cr1 (a), C3).

For every arrangement of the class, every vector field `ξ` differentiable at the place, every path
and every carrier energy `E`, with law (F) at `T` (`hF`, labels in the module text): `ξ·p` has the
derivative `−(E/f)·ξ(f) + (E/(2C²f²))·Σ_jk (£_ξ h)_jk v_j v_k` at `T` (`pathRate`). The identity uses
the symmetry of `h` (from the class). Mathematics on law (F). Class: as `path_constant_of_symmetry`,
with no hypothesis on `ξ` beyond its derivative at the place. Gate: G1 C3 of the check (the
converse and the form for light rest on it); G2 none on file; G3 GENERAL; G4 to G6 pass; G7 needed
for the converse and for light; G8 N; G9 `ROUND_STAR.md` 3.3. -/
theorem path_constant_rate {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V)
    {x v : ℝ → E3} {T E : ℝ} (ξ : E3 → E3) (hxV : x T ∈ V) (hx : HasDerivAt x (v T) T)
    (hξd : ∀ i, DifferentiableAt ℝ (fun y => ξ y i) (x T))
    (hF : HasDerivAt (carrierMomentum C f h E x v) (lawForce C f h E (x T) (v T)) T) :
    HasDerivAt (fun s => ∑ i, ξ (x s) i * carrierMomentum C f h E x v s i)
      (pathRate C f h E ξ (x T) (v T)) T := by
  set z := x T with hz
  set w := v T with hw
  have hf := D.f_ne hxV
  have hC := D.hC
  have hξx : ∀ i, HasDerivAt (fun s => ξ (x s) i) (∑ l, w l * pdS l (fun y => ξ y i) z) T := by
    intro i
    have := (hξd i).hasFDerivAt.comp_hasDerivAt T hx
    rw [fderiv_eq_sum_pdS] at this
    exact this
  have hp : ∀ i, HasDerivAt (fun s => carrierMomentum C f h E x v s i)
      (lawForce C f h E z w i) T := fun i => hasDerivAt_pi.1 hF i
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hξx i).fun_mul (hp i)
  refine hsum.congr_deriv ?_
  have s : ∀ a b, h z a b = h z b a := fun a b => D.h_symm hxV a b
  have sd : ∀ c a b, pdS c (fun y => h y a b) z = pdS c (fun y => h y b a) z :=
    fun c a b => D.pdS_eqOn hxV (fun y hy => D.h_symm hy a b) c
  simp only [pathRate, symClock, lieRulers, carrierMomentum, lawForce, Fin.sum_univ_three,
    s 1 0, s 2 0, s 2 1,
    sd 0 1 0, sd 1 1 0, sd 2 1 0, sd 0 2 0, sd 1 2 0, sd 2 2 0, sd 0 2 1, sd 1 2 1, sd 2 2 1]
  rw [← hz, ← hw]
  simp only [s 1 0, s 2 0, s 2 1]
  field_simp
  ring

/-- **GO-1 for light: one hypothesis in the place of two** (`CHECK-ROUND.md` cr1 (d), (f), C3).

For every arrangement of the class, every vector field `ξ` differentiable at the place whose flow
leaves `h/f²` unchanged there (`hξh`: `£_ξ h = (2ξ(f)/f)·h`, the class of `ξ`; `ξ(f)` itself need
not be zero), every path with the velocity of light on the rulers there (`hnull`:
`h(v, v) = C²f²`, SA-6, DEFINITION) and law (F) at `T` (`hF`, labels in the module text): `ξ·p` has
derivative zero at `T`. It is the symmetry of the rulers scaled by `1/f²`, of which Document 6, 3.5
(iii) says that a ray is a straightest path. A body (`h(v, v) < C²f²`) does not keep `ξ·p` under this
hypothesis alone (the check's cr1 (f), case 4). The premise of general relativity it touches: the
straightest paths, and the constants of a path, taken as a postulate (Document 6's E6); here they
are mathematics on law (F) (module text). Class: every clock rate and rulers of the class,
every such `ξ`, every ray. Gate: G1 C3 of the check; G2 not `path_constant_of_symmetry` (it needs
`ξ(f) = 0`); G3 GENERAL; G4 to G6 pass (G6: wider than GO-1 as first written, for light); G7 needed
for the wider form; G8 N; G9 `ROUND_STAR.md` 3.3 with C3. -/
theorem path_constant_light {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V)
    {x v : ℝ → E3} {T E : ℝ} (ξ : E3 → E3) (hxV : x T ∈ V) (hx : HasDerivAt x (v T) T)
    (hξd : ∀ i, DifferentiableAt ℝ (fun y => ξ y i) (x T))
    (hξh : ∀ j k, lieRulers ξ h (x T) j k = 2 * symClock ξ f (x T) / f (x T) * h (x T) j k)
    (hnull : rulerForm h (x T) (v T) = C ^ 2 * f (x T) ^ 2)
    (hF : HasDerivAt (carrierMomentum C f h E x v) (lawForce C f h E (x T) (v T)) T) :
    HasDerivAt (fun s => ∑ i, ξ (x s) i * carrierMomentum C f h E x v s i) 0 T := by
  have hr := path_constant_rate D ξ hxV hx hξd hF
  refine hr.congr_deriv ?_
  have hf := D.f_ne hxV
  have hC := D.hC
  simp only [pathRate, hξh]
  have e : ∑ j, ∑ k, 2 * symClock ξ f (x T) / f (x T) * h (x T) j k * v T j * v T k =
      2 * symClock ξ f (x T) / f (x T) * rulerForm h (x T) (v T) := by
    simp only [rulerForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e, hnull]
  field_simp
  ring

/-- **GO-1 for light, the integrated form: the same value at every moment of the ray**
(`CHECK-ROUND.md`, C1 with C3).

Along a path on `[a, b]`, every place of which lies in `V`, with the velocity of light on the
rulers (`hnull`, SA-6, DEFINITION), law (F) (`hF`) and the symmetry of `h/f²` (`hξh`) at every
moment: `ξ·p` has the same value at every moment of `[a, b]`. The derivatives at `a` and `b` are
two-sided: a path given on a wider interval of moments meets them, and a path that begins at `a` or
ends at `b` meets them on every closed interval inside `(a, b)`. Mathematics on `path_constant_light`.
Class, gate: as `path_constant_light`, every interval of moments. -/
theorem path_constant_light_on_interval {C : ℝ} {f : E3 → ℝ}
    {h : E3 → Matrix (Fin 3) (Fin 3) ℝ} {V : Set E3} (D : StillArrangement C f h V)
    {x v : ℝ → E3} {E a b : ℝ} (ξ : E3 → E3)
    (hxV : ∀ s ∈ Set.Icc a b, x s ∈ V)
    (hx : ∀ s ∈ Set.Icc a b, HasDerivAt x (v s) s)
    (hξd : ∀ s ∈ Set.Icc a b, ∀ i, DifferentiableAt ℝ (fun y => ξ y i) (x s))
    (hξh : ∀ s ∈ Set.Icc a b, ∀ j k,
      lieRulers ξ h (x s) j k = 2 * symClock ξ f (x s) / f (x s) * h (x s) j k)
    (hnull : ∀ s ∈ Set.Icc a b, rulerForm h (x s) (v s) = C ^ 2 * f (x s) ^ 2)
    (hF : ∀ s ∈ Set.Icc a b,
      HasDerivAt (carrierMomentum C f h E x v) (lawForce C f h E (x s) (v s)) s) :
    ∀ s ∈ Set.Icc a b,
      (∑ i, ξ (x s) i * carrierMomentum C f h E x v s i) =
        ∑ i, ξ (x a) i * carrierMomentum C f h E x v a i := by
  have hd : ∀ s ∈ Set.Icc a b,
      HasDerivAt (fun s => ∑ i, ξ (x s) i * carrierMomentum C f h E x v s i) 0 s :=
    fun s hs => path_constant_light D ξ (hxV s hs) (hx s hs) (hξd s hs) (hξh s hs)
      (hnull s hs) (hF s hs)
  have hcont : ContinuousOn (fun s => ∑ i, ξ (x s) i * carrierMomentum C f h E x v s i)
      (Set.Icc a b) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  exact constant_of_has_deriv_right_zero hcont fun s hs =>
    (hd s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt

/-- A step: for rulers of the class, `(£_ξ h)_jk = (£_ξ h)_kj` at every place of `V`.
Mathematics (the symmetry of `h` and of its derivatives). -/
theorem lieRulers_symm {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V) (ξ : E3 → E3) {z : E3} (hz : z ∈ V)
    (j k : Fin 3) : lieRulers ξ h z j k = lieRulers ξ h z k j := by
  have s : ∀ a b, h z a b = h z b a := fun a b => D.h_symm hz a b
  have sd : ∀ c a b, pdS c (fun y => h y a b) z = pdS c (fun y => h y b a) z :=
    fun c a b => D.pdS_eqOn hz (fun y hy => D.h_symm hy a b) c
  simp only [lieRulers, sd _ j k, s _ k, s j]
  ring

/-- A step: a function `a + Σ_jk M_jk w_j w_k` of the velocity that is zero on a nonempty open set
has `a = 0` and `M_jk + M_kj = 0` for every `j, k`. Mathematics. -/
theorem quadratic_zero_of_zero_on_open (a : ℝ) (M : Fin 3 → Fin 3 → ℝ) (W : Set E3)
    (hW : IsOpen W) (w₀ : E3) (hw₀ : w₀ ∈ W)
    (hQ : ∀ w ∈ W, a + ∑ p, ∑ q, M p q * w p * w q = 0) :
    a = 0 ∧ ∀ p q, M p q + M q p = 0 := by
  have hq : ∀ u : E3, ∑ j, ∑ k, M j k * u j * u k = 0 := by
    intro u
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW w₀ hw₀
    set t : ℝ := δ / (2 * (‖u‖ + 1)) with htdef
    have hu1 : 0 < ‖u‖ + 1 := by positivity
    have ht : 0 < t := by positivity
    have htu : t * ‖u‖ < δ := by
      have : t * ‖u‖ ≤ t * (‖u‖ + 1) := by nlinarith [norm_nonneg u]
      have e : t * (‖u‖ + 1) = δ / 2 := by rw [htdef]; field_simp
      linarith
    have hp : w₀ + t • u ∈ W := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht]; exact htu)
    have hm : w₀ + (-t) • u ∈ W := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos ht]; exact htu)
    have h0 := hQ w₀ hw₀
    have h1 := hQ _ hp
    have h2 := hQ _ hm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at h0 h1 h2 ⊢
    have ht2 : t ^ 2 ≠ 0 := by positivity
    have key : t ^ 2 * (M 0 0 * u 0 * u 0 + M 0 1 * u 0 * u 1 + M 0 2 * u 0 * u 2 +
        (M 1 0 * u 1 * u 0 + M 1 1 * u 1 * u 1 + M 1 2 * u 1 * u 2) +
        (M 2 0 * u 2 * u 0 + M 2 1 * u 2 * u 1 + M 2 2 * u 2 * u 2)) = 0 := by
      linear_combination (1 / 2 : ℝ) * h1 + (1 / 2 : ℝ) * h2 - h0
    exact (mul_eq_zero.mp key).resolve_left ht2
  have hdiag : ∀ j, M j j = 0 := by
    intro j
    have := hq (Pi.single j 1)
    fin_cases j <;> simpa [Fin.sum_univ_three] using this
  have hoff : ∀ p q, M p q + M q p = 0 := by
    intro j k
    by_cases hjk : j = k
    · subst hjk; rw [hdiag j]; ring
    · have := hq (Pi.single j 1 + Pi.single k 1)
      have hj := hdiag j
      have hk := hdiag k
      fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_three] <;> linarith
  refine ⟨?_, hoff⟩
  have h0 := hQ w₀ hw₀
  have hz : ∑ j, ∑ k, M j k * w₀ j * w₀ k = 0 := hq w₀
  linarith

/-- A step: through every place `z` of `V` at every moment `T`, with every velocity `w`, there is a
path with law (F) at `T`: `x(s) = z + (s − T)w + ((s − T)²/2)·acc`, `v(s) = w + (s − T)·acc`, with
`acc` the straightest-path acceleration at `(z, w)` (`free_path` (i), `E ≠ 0`). Mathematics on
`free_path`. -/
theorem law_path_through {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V) {T E : ℝ} (hE : E ≠ 0) {z : E3} (hz : z ∈ V)
    (w : E3) :
    ∃ x v : ℝ → E3, x T = z ∧ v T = w ∧ HasDerivAt x (v T) T ∧ (∃ acc, HasDerivAt v acc T) ∧
      HasDerivAt (carrierMomentum C f h E x v) (lawForce C f h E (x T) (v T)) T := by
  obtain ⟨acc, hacc⟩ : ∃ acc : E3, acc = straightestAcc C f h T z w := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ → E3, X = fun s => z + (s - T) • w + ((s - T) ^ 2 / 2) • acc :=
    ⟨_, rfl⟩
  obtain ⟨Vv, hVv⟩ : ∃ Vv : ℝ → E3, Vv = fun s => w + (s - T) • acc := ⟨_, rfl⟩
  have hxT : X T = z := by rw [hX]; simp
  have hvT : Vv T = w := by rw [hVv]; simp
  have hxd : HasDerivAt X (Vv T) T := by
    have h1 : HasDerivAt (fun s : ℝ => (s - T) • w) ((1 : ℝ) • w) T :=
      ((hasDerivAt_id T).sub_const T).smul_const w
    have h2 : HasDerivAt (fun s : ℝ => ((s - T) ^ 2 / 2) • acc)
        (((↑2 : ℝ) * (T - T) ^ (2 - 1) * 1 / 2) • acc) T :=
      ((((hasDerivAt_id T).sub_const T).pow 2).div_const 2).smul_const acc
    have h3 := ((hasDerivAt_const T z).add h1).add h2
    rw [hvT, hX]
    convert h3 using 1
    simp
  have hvd : HasDerivAt Vv acc T := by
    have h1 : HasDerivAt (fun s : ℝ => (s - T) • acc) ((1 : ℝ) • acc) T :=
      ((hasDerivAt_id T).sub_const T).smul_const acc
    have h3 := (hasDerivAt_const T w).add h1
    rw [hVv]
    convert h3 using 1
    simp
  have hxV : X T ∈ V := by rw [hxT]; exact hz
  have hF := ((free_path D (x := X) (v := Vv) hE hxV hxd hvd).1).2 (by rw [hxT, hvT, hacc])
  exact ⟨X, Vv, hxT, hvT, hxd, ⟨acc, hvd⟩, hF⟩

/-- **GO-1, the converse** (`CHECK-ROUND.md` cr1 (c), C3).

For every arrangement of the class, every place `z` of `V`, every moment `T`, every carrier energy
`E ≠ 0`, every vector field `ξ` differentiable at `z` and every nonempty open set `W` of velocities:
if `ξ·p` has derivative zero at `T` along every path through `z` at `T` with its velocity in `W`, a
derivative of the velocity, and law (F) at `T` (`hzero`), then the flow of `ξ` leaves the clock rate
and the rulers unchanged at `z`: `ξ(f) = 0` and `£_ξ h = 0` there. So the two hypotheses of
`path_constant_of_symmetry` are not only enough but needed, wherever `ξ·p` is kept by the paths of
an open set of velocities. The paths `hzero` ranges over have law (F) at the moment `T`, not
necessarily on an interval of moments; since the rate of `ξ·p` at `T` depends only on the place and
the velocity (`path_constant_rate`), asking it of them is the same as asking it of one such path for
each velocity. To read `hzero` as "`ξ·p` keeps its value along every free path through `z` with its
velocity in `W`" needs a free path (law (F) on an interval of moments) through `z` with each velocity
of `W`: the existence theorem for the straightest-path equation, whose right side has continuous
derivatives on `V` (Picard–Lindelöf; `free_path` (i) makes law (F) that equation); mathematics, stated in this
file as `free_path_through`; the converse with `hzero` asked of free paths only is
`path_constant_converse_free`. The premise of general relativity it touches: the straightest paths, and the
constants of a path, taken as a postulate (Document 6's E6); here they are mathematics on law (F)
(module text). Labels: law (F) as in the module text (the paths it ranges over are
built by `law_path_through` from `free_path` (i)); the rest mathematics. Class: every clock rate and
rulers of the class, every place, every `ξ`, every nonempty open set of velocities. Gate: G1 C3 of
the check; G2 none on file; G3 GENERAL; G4 to G6 pass (G6: the converse is not stated by GO-1 as
first written); G7 needed for "no watering down" of C3; G8 N; G9 `ROUND_STAR.md` 3.3 with C3. -/
theorem path_constant_converse {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V) {T E : ℝ} (hE : E ≠ 0) (ξ : E3 → E3)
    {z : E3} (hz : z ∈ V) (hξd : ∀ i, DifferentiableAt ℝ (fun y => ξ y i) z)
    (W : Set E3) (hW : IsOpen W) (hWne : W.Nonempty)
    (hzero : ∀ x v : ℝ → E3, x T = z → v T ∈ W → HasDerivAt x (v T) T →
      (∃ acc, HasDerivAt v acc T) →
      HasDerivAt (carrierMomentum C f h E x v) (lawForce C f h E (x T) (v T)) T →
      HasDerivAt (fun s => ∑ i, ξ (x s) i * carrierMomentum C f h E x v s i) 0 T) :
    symClock ξ f z = 0 ∧ ∀ p q, lieRulers ξ h z p q = 0 := by
  have hf := D.f_ne hz
  have hC := D.hC
  -- the rate is zero for every velocity of `W`
  have hrate : ∀ w ∈ W, pathRate C f h E ξ z w = 0 := by
    intro w hw
    obtain ⟨x, v, hxT, hvT, hxd, hvd, hF⟩ := law_path_through D (T := T) hE hz w
    have hxV : x T ∈ V := by rw [hxT]; exact hz
    have hξd' : ∀ i, DifferentiableAt ℝ (fun y => ξ y i) (x T) := by rw [hxT]; exact hξd
    have h1 := path_constant_rate D ξ hxV hxd hξd' hF
    have h0 := hzero x v hxT (by rw [hvT]; exact hw) hxd hvd hF
    have := h1.unique h0
    rw [hxT, hvT] at this
    exact this
  obtain ⟨w₀, hw₀⟩ := hWne
  have hQ : ∀ w ∈ W, (-(E / f z) * symClock ξ f z) +
      ∑ j, ∑ k, (E / (2 * C ^ 2 * f z ^ 2) * lieRulers ξ h z j k) * w j * w k = 0 := by
    intro w hw
    have := hrate w hw
    simp only [pathRate, Finset.mul_sum] at this
    rw [← this]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  obtain ⟨ha, hM⟩ := quadratic_zero_of_zero_on_open _ _ W hW w₀ hw₀ hQ
  have hk : E / (2 * C ^ 2 * f z ^ 2) ≠ 0 := by
    have : 2 * C ^ 2 * f z ^ 2 ≠ 0 := by positivity
    exact div_ne_zero hE this
  refine ⟨?_, fun j k => ?_⟩
  · have hEf : -(E / f z) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hE hf)
    exact (mul_eq_zero.mp ha).resolve_left hEf
  · have h2 := hM j k
    rw [lieRulers_symm D ξ hz k j, ← mul_add] at h2
    have h3 := (mul_eq_zero.mp h2).resolve_left hk
    linarith

open Proofs.KnownFalse Proofs.General.DoesNotImply

/-- A step: the straightest-path acceleration of `−C²f²dT² + h` does not depend on the moment
(`christoffel_static`). Mathematics. -/
theorem straightestAcc_moment (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (t t' : ℝ) (z w : E3) :
    straightestAcc C f h t z w = straightestAcc C f h t' z w := by
  funext k
  simp only [straightestAcc, christoffel_static, placeOf_vecCons]

/-- A step: `z ↦ (t, z)` is continuously differentiable. Mathematics. -/
theorem contDiff_vecCons (t : ℝ) :
    ContDiff ℝ 1 (fun z : E3 => (Matrix.vecCons t z : Fin 4 → ℝ)) := by
  refine contDiff_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using (contDiff_const : ContDiff ℝ 1 fun _ : E3 => t)
  · simpa using (contDiff_pi.mp (contDiff_id : ContDiff ℝ 1 (id : E3 → E3)) j)

/-- A step: for every arrangement of the class, the vector field
`(x, v) ↦ (v, straightestAcc C f h T x v)` of the straightest-path equation is continuously
differentiable at every `(z, w)` with `z ∈ V` (the Christoffel symbols of a metric of the class
have continuous derivatives: `IsC3MetricOn.chr_C1` with `metricClass`). Mathematics. -/
theorem straightestAcc_contDiffAt {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V) (T : ℝ) {z : E3} (hz : z ∈ V) (w : E3) :
    ContDiffAt ℝ 1 (fun p : E3 × E3 => (p.2, straightestAcc C f h T p.1 p.2)) (z, w) := by
  have hU : IsOpen (V ×ˢ (Set.univ : Set E3)) := D.isOpen.prod isOpen_univ
  have hmem : (z, w) ∈ V ×ˢ (Set.univ : Set E3) := ⟨hz, trivial⟩
  refine ContDiffOn.contDiffAt ?_ (hU.mem_nhds hmem)
  have hchr : ∀ a μ ν : Fin 4, ContDiffOn ℝ 1
      (fun p : E3 × E3 => christoffel (arrangementMetric C f h) (Matrix.vecCons T p.1) a μ ν)
      (V ×ˢ Set.univ) := by
    intro a μ ν
    refine (D.metricClass.chr_C1 a μ ν).comp
      ((contDiff_vecCons T).comp contDiff_fst).contDiffOn ?_
    intro p hp
    show placeOf (Matrix.vecCons T p.1) ∈ V
    rw [placeOf_vecCons]
    exact hp.1
  have hu : ∀ μ : Fin 4, ContDiffOn ℝ 1
      (fun p : E3 × E3 => (Matrix.vecCons 1 p.2 : Fin 4 → ℝ) μ) (V ×ˢ Set.univ) := by
    intro μ
    refine Fin.cases ?_ (fun j => ?_) μ
    · simpa using (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : E3 × E3 => (1 : ℝ)) _)
    · simp only [Matrix.cons_val_succ]
      exact ((contDiff_pi.mp (contDiff_id : ContDiff ℝ 1 (id : E3 → E3)) j).comp
        contDiff_snd).contDiffOn
  refine ContDiffOn.prodMk contDiffOn_snd ?_
  refine contDiffOn_pi.2 fun k => ?_
  simp only [straightestAcc]
  refine ContDiffOn.add (ContDiffOn.neg (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
    ((hchr _ _ _).mul (hu μ)).mul (hu ν))) ?_
  exact ((contDiff_pi.mp (contDiff_id : ContDiff ℝ 1 (id : E3 → E3)) k).comp
    contDiff_snd).contDiffOn.mul
    (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ((hchr _ _ _).mul (hu μ)).mul (hu ν))

/-- A step: through every place `z` of `V` at every moment `T`, with every velocity `w`, and for every carrier energy `E ≠ 0` (`free_path` (i) asks it), there is a
free path: a path with law (F) at every moment of an open interval of moments around `T`, every
place of which lies in `V` (the Picard–Lindelöf theorem, Mathlib's
`ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀`, on the
straightest-path equation, which `free_path` (i) makes law (F); `straightestAcc_contDiffAt`,
`straightestAcc_moment`). Mathematics on `free_path`. -/
theorem free_path_through {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V) {T E : ℝ} (hE : E ≠ 0) {z : E3} (hz : z ∈ V)
    (w : E3) :
    ∃ (x v : ℝ → E3) (ε : ℝ), 0 < ε ∧ x T = z ∧ v T = w ∧
      ∀ s ∈ Set.Ioo (T - ε) (T + ε), x s ∈ V ∧ HasDerivAt x (v s) s ∧
        (∃ acc, HasDerivAt v acc s) ∧
        HasDerivAt (carrierMomentum C f h E x v) (lawForce C f h E (x s) (v s)) s := by
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
      (straightestAcc_contDiffAt D T hz w) T
  have hTε : T ∈ Set.Ioo (T - ε) (T + ε) := ⟨by linarith, by linarith⟩
  have hcont : ContinuousAt (fun s => (α s).1) T :=
    continuous_fst.continuousAt.comp (hα T hTε).continuousAt
  have hV : ∀ᶠ s in nhds T, (α s).1 ∈ V := by
    refine hcont.preimage_mem_nhds ?_
    rw [hα0]
    exact D.isOpen.mem_nhds hz
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hV
  refine ⟨fun s => (α s).1, fun s => (α s).2, min ε δ, lt_min hε hδ, by simp [hα0],
    by simp [hα0], fun s hs => ?_⟩
  have hsε : s ∈ Set.Ioo (T - ε) (T + ε) :=
    ⟨by have := min_le_left ε δ; linarith [hs.1], by have := min_le_left ε δ; linarith [hs.2]⟩
  have hd := hα s hsε
  have hx : HasDerivAt (fun s => (α s).1) (α s).2 s := by
    exact (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp_hasDerivAt s hd
  have hv : HasDerivAt (fun s => (α s).2) (straightestAcc C f h T (α s).1 (α s).2) s := by
    have hv0 := (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt.comp_hasDerivAt s hd
    simp only [ContinuousLinearMap.coe_snd', Function.comp_def] at hv0
    exact hv0
  have hxV : (α s).1 ∈ V := by
    refine hball ?_
    rw [Real.dist_eq, abs_lt]
    have := min_le_right ε δ
    constructor <;> linarith [hs.1, hs.2]
  refine ⟨hxV, hx, ⟨_, hv⟩, ?_⟩
  exact ((free_path D hE hxV hx hv).1).2 (straightestAcc_moment C f h T s _ _)

/-- **GO-1, the converse, asked of free paths only** (`CHECK-ROUND.md` cr1 (c), C3; REV-14,
R14-25).

For every arrangement of the class, every place `z` of `V`, every moment `T`, every carrier energy
`E ≠ 0`, every vector field `ξ` differentiable at `z` and every nonempty open set `W` of velocities:
if `ξ·p` has derivative zero at `T` along every free path through `z` at `T` with its velocity in
`W` (`hzero`: a path with law (F) at every moment of an open interval of moments around `T`, every
place of it in `V`), then the flow of `ξ` leaves the clock rate and the rulers unchanged at `z`:
`ξ(f) = 0` and `£_ξ h = 0` there. It asks `hzero` of fewer paths than `path_constant_converse` (free
paths only, not every path with law (F) at the one moment `T`) and gives the same conclusion: through
`(z, w)` there is a free path (`free_path_through`: the Picard–Lindelöf theorem on the
straightest-path equation, whose right side has continuous derivatives on `V`; `free_path` (i)
makes law (F) that equation), and the rate of `ξ·p` at `T` depends only on the place and the
velocity (`path_constant_rate`), so `hzero` gives the hypothesis of `path_constant_converse`.

The premise of general relativity it touches: the straightest paths, and the constants of a path,
taken as a postulate (Document 6's E6); here they are mathematics on law (F) (module text). Labels:
law (F) as in the module text; the rest mathematics. Class: every clock rate and rulers of the class,
every place, every `ξ`, every nonempty open set of velocities. Gate: G1 C3 of the check (the converse
read along every free path); G2 `path_constant_converse` asks `hzero` of every path with law (F)
at `T`; G3 GENERAL; G4 to G6 pass (G6: wider than `path_constant_converse`); G7 needed for the
reading of the converse along free paths; G8 N; G9 `ROUND_STAR.md` 3.3 with C3. -/
theorem path_constant_converse_free {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {V : Set E3} (D : StillArrangement C f h V) {T E : ℝ} (hE : E ≠ 0) (ξ : E3 → E3)
    {z : E3} (hz : z ∈ V) (hξd : ∀ i, DifferentiableAt ℝ (fun y => ξ y i) z)
    (W : Set E3) (hW : IsOpen W) (hWne : W.Nonempty)
    (hzero : ∀ (x v : ℝ → E3) (ε : ℝ), 0 < ε → x T = z → v T ∈ W →
      (∀ s ∈ Set.Ioo (T - ε) (T + ε), x s ∈ V ∧ HasDerivAt x (v s) s ∧
        (∃ acc, HasDerivAt v acc s) ∧
        HasDerivAt (carrierMomentum C f h E x v) (lawForce C f h E (x s) (v s)) s) →
      HasDerivAt (fun s => ∑ i, ξ (x s) i * carrierMomentum C f h E x v s i) 0 T) :
    symClock ξ f z = 0 ∧ ∀ p q, lieRulers ξ h z p q = 0 := by
  refine path_constant_converse D (T := T) hE ξ hz hξd W hW hWne ?_
  intro x v hxT hvW hxd _ hF
  have hxV : x T ∈ V := by rw [hxT]; exact hz
  have hξd' : ∀ i, DifferentiableAt ℝ (fun y => ξ y i) (x T) := by rw [hxT]; exact hξd
  have h1 := path_constant_rate D ξ hxV hxd hξd' hF
  obtain ⟨x', v', ε, hε, hx'T, hv'T, hfree⟩ := free_path_through D (T := T) hE hz (v T)
  have hTε : T ∈ Set.Ioo (T - ε) (T + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨hx'V, hx'd, _, hF'⟩ := hfree T hTε
  have hξd'' : ∀ i, DifferentiableAt ℝ (fun y => ξ y i) (x' T) := by rw [hx'T]; exact hξd
  have h2 := path_constant_rate D ξ hx'V hx'd hξd'' hF'
  have h0 := hzero x' v' ε hε hx'T (by rw [hv'T]; exact hvW) hfree
  have heq := h2.unique h0
  rw [hx'T, hv'T] at heq
  refine h1.congr_deriv ?_
  rw [hxT]
  exact heq

end Proofs.General.PathConstant

/-! ## The axioms of every theorem -/

#print axioms Proofs.General.PathConstant.path_constant_of_symmetry
#print axioms Proofs.General.PathConstant.path_constant_on_interval
#print axioms Proofs.General.PathConstant.path_constant_rate
#print axioms Proofs.General.PathConstant.path_constant_light
#print axioms Proofs.General.PathConstant.path_constant_light_on_interval
#print axioms Proofs.General.PathConstant.lieRulers_symm
#print axioms Proofs.General.PathConstant.quadratic_zero_of_zero_on_open
#print axioms Proofs.General.PathConstant.law_path_through
#print axioms Proofs.General.PathConstant.path_constant_converse
#print axioms Proofs.General.PathConstant.straightestAcc_moment
#print axioms Proofs.General.PathConstant.contDiff_vecCons
#print axioms Proofs.General.PathConstant.straightestAcc_contDiffAt
#print axioms Proofs.General.PathConstant.free_path_through
#print axioms Proofs.General.PathConstant.path_constant_converse_free
