import Mathlib
import Proofs.General.CausalBoundary
import Proofs.General.Merge

/-!
# Instances/OwnSurfaces: the worked example of "Each Observer Has Its Own Causal Boundary"

Module `Proofs.Instances.OwnSurfaces` (folder `doc8`, Document 10, its worked example; 4 December
2026). An INSTANCE FILE: it imports only Mathlib and general files (`Proofs.General.CausalBoundary`,
`Proofs.General.Merge`), and each of its theorems applies a general theorem to the case's data and
discharges that theorem's hypotheses. No physical step is proved here; the calculus and arithmetic
of the case's own functions (the clock rate `f(r) = √(1 − L/r)`, its derivative, its values at the
named places) stand in `lemma` helpers.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

## The general results it is an instance of

* each observer's own surface: `own_length_surface_of_every_observer`,
  `own_length_surface_equality` (`Proofs/General/CausalBoundary.lean`); general derivation
  `doc8\derive\OWN_BOUNDARY.md`, G1, and Document 6, 3.6 (b);
* the merge: `merge_of_own_surfaces` (`Proofs/General/Merge.lean`); general derivation
  `OWN_BOUNDARY.md`, G2 (MERGE), as corrected by `reviews\CHECK-OWNB.md` (K2: every exponent `j`);
* light and the chain: conjunct (E₀) of `registration_edge_of_every_observer`
  (`Proofs/General/CausalBoundary.lean`); general derivation `OWN_BOUNDARY.md`, G5 (a), with
  CHECK-OWNB K8 and REV-DOC8 F5.

The worked example itself: `OWN_BOUNDARY.md`, section "WORKED EXAMPLE · an instance of the general
results above", E0 to E7.

## The case's data

One round arrangement in which every part is still, with all its energy inside the sphere of area
radius `R_s`, `L < R_s ≤ 5L/4`, `L = 2G𝓜/C²` (`Setting.L`); every statement below is made at places
outside the content (`r ≥ R_s`), where the amount inside each surface of equal clock rate is the
whole amount `𝓜` (`S.M`). That such an arrangement exists with a positive clock rate at every
place inside is not yet understood (Document 6, NU-7; CHECK-OWNB K9): every statement below uses the
exterior only. Places: `E = ℝ`, the area radius `r`; the area radius of the surface through `r` is
`R = r`. The clock rate outside the content, `roundClock`: `f(r) = √(1 − L/r)` (E0 of the worked
example: law (T) on each sphere, `C²r²·(f²)′/2 = G𝓜`, with `f → 1` at infinite distance, solved for
the case; calculus of the case's own functions, done in E0 and not here: the Lean takes `f` and
`ā = C²·f′` as the case's data, checks that they meet law (T) (`round_law_T`), and does not state
that this `f` is the only solution with `f → 1` at infinite distance (LO-14)).
There is no difference between inside and outside
L: here `L` is the unit of length, `f > 0` exactly where `r > L` is a value of the formula, and
nothing is confined to a region named by `L`. The holding acceleration read on the platform at `r`,
`roundAbar`: `ā = C²·f′(r)` (E0), and law (T) on the sphere, `ā·r² = G·𝓜/f`, holds for it
(`round_law_T`, calculus).

The named places (E1): D at `4L/3` (`f = 1/2`); the observer at `φL`, `φ = (1 + √5)/2`
(`f = (√5 − 1)/2 = 1/φ`); B at `2L` (`f = √2/2`); the sender `x₀` at `5L/4` (`f = √5/5`). A, the
observer at infinite distance, is no place of `E` (`f < 1` at every `r`): it enters through A3.2
with `f_A = 1` (DEFINITION of A's units), not as a place (CHECK-OWNB K8).

## Hypotheses discharged, with their labels

* `0 < R` (mathematics): `R = r > 0`;
* `0 < f (T, p)` (the places where observers can be on platforms; mathematics): `round_clock_pos`,
  for `r > L` (there is no difference between inside and outside L);
* `0 < 𝓜_inside` (the setting, `S.hM`);
* law (T) on the sphere, `ā·R² = G·𝓜_inside/f` (DERIVED in `LAW_DERIVATION.md` D0-S from H-P, HINT,
  and the law at infinite distance, OBSERVED; a hypothesis of the general theorems): discharged for
  the case by calculus, `round_law_T`;
* the merge's factor on the length, `φ_i = 1/f_i` (one observer's unit laid over the radius, the
  form (a) of the merge: the step under test), and the exponent `j` of (M4) (a HYPOTHESIS in
  `merge_of_own_surfaces`, quantified over every real `j`);
* `0 < ε ≤ E_cap` (Granularity's smallest transition, OBSERVED as the anchor; `𝓜_max` a defined
  symbol) and `0 < E₀` for the chain.

The readings `E(y)/E₀` of the chain are the share that conjunct (E₀)'s statement holds, which rests
on `f·H` the same along the ray (A3.1, A3.2; Document 6, 3.5 (iii)); that a ray joins the named
places is a hypothesis of the case (CHECK-OWNB K9), and the readings need no path. `free_path` at
zero rest amount takes that energy as its fixed `E` and gives the path only (CHECK-OWNB K8; REV-DOC8
F5): it is not applied here.

## The premise of general relativity the example bears on

The step by which general relativity merges the observers' different surfaces into one: in this
case D's own surface is at `2L`, B's at `√2·L`, the observer's at `φL` passes through its own place,
and D's and B's surfaces share no place; under the merge (one observer's unit laid over the radius)
every observer gets `r = L`, A's surface, and (M4) gives the law D writes `G·2^(2−j)` and the law B
writes `G·(√2)^(2−j)` in place of the one `G`, for every `j ≠ 2`.
-/

open Proofs.KnownFalse.HiddenStaticConstant
open Proofs.General.CausalBoundary
open Proofs.General.Merge

namespace Proofs.Instances.OwnSurfaces

/-! ## 1. The case's data -/

/-- The clock rate of the case outside its content, at the moment `T` and the area radius `r`:
`f(r) = √(1 − L/r)`, `L = 2G𝓜/C²` (E0 of the worked example). The case's data, a definition. There
is no difference between inside and outside L: `r > L` is where this formula is positive. -/
noncomputable def roundClock (S : Setting) : ℝ × ℝ → ℝ := fun p => Real.sqrt (1 - S.L / p.2)

/-- The holding acceleration the observer on the platform at `r` reads, `ā = C²·f′(r)`
(E0; `round_clock_hasDerivAt` shows it is `C²` times the derivative of `roundClock`). The case's
data, a definition. -/
noncomputable def roundAbar (S : Setting) (r : ℝ) : ℝ :=
  S.c ^ 2 * ((S.L / r ^ 2) / (2 * Real.sqrt (1 - S.L / r)))

/-! ## 2. Calculus and arithmetic of the case's own functions (helpers) -/

/-- `L = 2G𝓜/C² > 0`. Arithmetic. -/
lemma round_L_pos (S : Setting) : 0 < S.L := by
  have := S.hG; have := S.hc; have := S.hM
  unfold Setting.L; positivity

/-- `lengthOf S (𝓜/y) = L/y`. Arithmetic. -/
lemma round_lengthOf (S : Setting) (y : ℝ) : lengthOf S (S.M / y) = S.L / y := by
  unfold lengthOf Setting.L; ring

/-- `lengthOf S 𝓜 = L`. Arithmetic. -/
lemma round_lengthOf_M (S : Setting) : lengthOf S S.M = S.L := by
  unfold lengthOf Setting.L; ring

/-- `f(r) > 0` for `r > L` (there is no difference between inside and outside L: a value of the
formula). Arithmetic. -/
lemma round_clock_pos (S : Setting) (T : ℝ) {r : ℝ} (hr : S.L < r) : 0 < roundClock S (T, r) := by
  have hL := round_L_pos S
  have hr0 : 0 < r := lt_trans hL hr
  have : 0 < 1 - S.L / r := by
    rw [sub_pos, div_lt_one hr0]; exact hr
  exact Real.sqrt_pos.2 this

/-- `ā = C²·f′(r)`: the derivative of the clock rate of the case at `r > L` is `roundAbar/C²`.
Calculus. -/
lemma round_clock_hasDerivAt (S : Setting) (T : ℝ) {r : ℝ} (hr : S.L < r) :
    HasDerivAt (fun y => roundClock S (T, y)) (roundAbar S r / S.c ^ 2) r := by
  have hL := round_L_pos S
  have hr0 : r ≠ 0 := (lt_trans hL hr).ne'
  have hpos : 0 < 1 - S.L / r := by
    rw [sub_pos, div_lt_one (lt_trans hL hr)]; exact hr
  have hc : S.c ^ 2 ≠ 0 := by have := S.hc; positivity
  have h1 : HasDerivAt (fun y : ℝ => 1 - S.L * y⁻¹) (-(S.L * -(r ^ 2)⁻¹)) r :=
    ((hasDerivAt_inv hr0).const_mul S.L).const_sub 1
  have h2 := h1.sqrt (by simpa [div_eq_mul_inv] using hpos.ne')
  have e : (fun y : ℝ => Real.sqrt (1 - S.L * y⁻¹)) = fun y => roundClock S (T, y) := by
    funext y; simp [roundClock, div_eq_mul_inv]
  rw [e] at h2
  have hc1 : S.c ≠ 0 := S.hc.ne'
  have ev : roundAbar S r / S.c ^ 2 = (S.L / r ^ 2) / (2 * Real.sqrt (1 - S.L / r)) := by
    unfold roundAbar; field_simp
  rw [ev]
  convert h2 using 1
  rw [div_eq_mul_inv S.L r]
  ring

/-- Law (T) on the sphere of area radius `r > L` holds for the case: `ā·r² = G·𝓜/f(r)`.
Calculus of the case's functions (with `roundAbar = C²·f′`). -/
lemma round_law_T (S : Setting) (T : ℝ) {r : ℝ} (hr : S.L < r) :
    roundAbar S r * r ^ 2 = S.G * S.M / roundClock S (T, r) := by
  have hL := round_L_pos S
  have hr0 : r ≠ 0 := (lt_trans hL hr).ne'
  have hf := round_clock_pos S T hr
  have hc : S.c ≠ 0 := S.hc.ne'
  have hs : Real.sqrt (1 - S.L / r) = roundClock S (T, r) := rfl
  unfold roundAbar
  rw [hs]
  unfold Setting.L
  field_simp

/-- `f(4L/3) = 1/2`. Arithmetic. -/
lemma round_clock_D (S : Setting) (T : ℝ) : roundClock S (T, 4 * S.L / 3) = 1 / 2 := by
  have hL := round_L_pos S
  have e : 1 - S.L / (4 * S.L / 3) = (1 / 2) ^ 2 := by field_simp; ring
  show Real.sqrt (1 - S.L / (4 * S.L / 3)) = 1 / 2
  rw [e, Real.sqrt_sq (by norm_num)]

/-- `f(2L) = √2/2`. Arithmetic. -/
lemma round_clock_B (S : Setting) (T : ℝ) : roundClock S (T, 2 * S.L) = Real.sqrt 2 / 2 := by
  have hL := round_L_pos S
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have e : 1 - S.L / (2 * S.L) = (Real.sqrt 2 / 2) ^ 2 := by
    rw [div_pow, h2]; field_simp; ring
  show Real.sqrt (1 - S.L / (2 * S.L)) = Real.sqrt 2 / 2
  rw [e, Real.sqrt_sq (by positivity)]

/-- `f(φL) = (√5 − 1)/2 = 1/φ`, `φ = (1 + √5)/2`. Arithmetic. -/
lemma round_clock_phi (S : Setting) (T : ℝ) :
    roundClock S (T, (1 + Real.sqrt 5) / 2 * S.L) = (Real.sqrt 5 - 1) / 2 := by
  have hL := round_L_pos S
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hs1 : 1 ≤ Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have e : 1 - S.L / ((1 + Real.sqrt 5) / 2 * S.L) = ((Real.sqrt 5 - 1) / 2) ^ 2 := by
    have hp : 0 < 1 + Real.sqrt 5 := by linarith
    field_simp
    nlinarith [h5]
  show Real.sqrt (1 - S.L / ((1 + Real.sqrt 5) / 2 * S.L)) = (Real.sqrt 5 - 1) / 2
  rw [e, Real.sqrt_sq (by linarith)]

/-- `f(5L/4) = √5/5`. Arithmetic. -/
lemma round_clock_x0 (S : Setting) (T : ℝ) : roundClock S (T, 5 * S.L / 4) = Real.sqrt 5 / 5 := by
  have hL := round_L_pos S
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have e : 1 - S.L / (5 * S.L / 4) = (Real.sqrt 5 / 5) ^ 2 := by
    rw [div_pow, h5]; field_simp; ring
  show Real.sqrt (1 - S.L / (5 * S.L / 4)) = Real.sqrt 5 / 5
  rw [e, Real.sqrt_sq (by positivity)]

/-- The named places lie where `f > 0`: `L < 4L/3`, `L < 2L`, `L < φL`, `L < 5L/4`
(there is no difference between inside and outside L: values of the formula). Arithmetic. -/
lemma round_places (S : Setting) :
    S.L < 4 * S.L / 3 ∧ S.L < 2 * S.L ∧ S.L < (1 + Real.sqrt 5) / 2 * S.L ∧ S.L < 5 * S.L / 4 := by
  have hL := round_L_pos S
  have hs1 : 1 < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by linarith, by linarith, ?_, by linarith⟩
  nlinarith

/-! ## 3. The instances -/

/-- Instance of `own_length_surface_of_every_observer` (`Proofs/General/CausalBoundary.lean`).
Conjuncts (ii) and (iii) with the observer and the surface at the same place, D at `r = 4L/3`
(`p = x`, so the integral of f · dr between them is zero): D lies inside its own surface,
`R = 4L/3 ≤ Λ_D = 2L`, and `2ā·R/C² = 3/2` there (E3 of the worked example).

Hypotheses discharged: `R = 4L/3 > 0` (mathematics); `f(4L/3) = 1/2 > 0` (`round_clock_D`; the
place is one where an observer can be on a platform); `𝓜_inside = 𝓜 > 0` (the setting); law (T) on
the sphere, `ā·R² = G·𝓜/f` (DERIVED in LAW_DERIVATION D0-S; met by the case: `round_law_T`). There is
no difference between inside and outside L: `4L/3` is a value of the case's formula. -/
theorem round_own_surface_D_inside (S : Setting) (T : ℝ) :
    4 * S.L / 3 ≤ lengthOf S (S.M / roundClock S (T, 4 * S.L / 3)) ∧
    2 * roundAbar S (4 * S.L / 3) * (4 * S.L / 3) / S.c ^ 2 = 3 / 2 := by
  have hL := round_L_pos S
  have hpl := round_places S
  have hR : 0 < 4 * S.L / 3 := by positivity
  have hf := round_clock_pos S T hpl.1
  have hgen := own_length_surface_of_every_observer (E := ℝ) S (roundClock S) T S.M
    (4 * S.L / 3) hR
  have hratio : lengthOf S (S.M / roundClock S (T, 4 * S.L / 3)) / (4 * S.L / 3) = 3 / 2 := by
    rw [round_lengthOf, round_clock_D]; field_simp; ring
  have hii := hgen.2.2.1 (4 * S.L / 3) (roundAbar S (4 * S.L / 3)) hf
    (by rw [round_law_T S T hpl.1])
  have hiii := hgen.2.2.2.1 S.hM (4 * S.L / 3) (4 * S.L / 3) hf hf
  refine ⟨hiii.2 ?_, ?_⟩
  · rw [sub_self, hratio]
    exact Real.log_nonneg (by norm_num)
  · rw [← hii, hratio]

/-- Instance of `own_length_surface_of_every_observer` (`Proofs/General/CausalBoundary.lean`).
Conjuncts (ii) and (iii) with the observer and the surface at the same place, B at `r = 2L`: B lies
outside its own surface, `R = 2L` is not `≤ Λ_B = √2·L`, and `2ā·R/C² = √2/2` there (E3).

Hypotheses discharged: `R = 2L > 0`; `f(2L) = √2/2 > 0` (`round_clock_B`); `𝓜_inside = 𝓜 > 0`;
law (T) on the sphere (`round_law_T`). There is no difference between inside and outside L. -/
theorem round_own_surface_B_outside (S : Setting) (T : ℝ) :
    ¬ (2 * S.L ≤ lengthOf S (S.M / roundClock S (T, 2 * S.L))) ∧
    2 * roundAbar S (2 * S.L) * (2 * S.L) / S.c ^ 2 = Real.sqrt 2 / 2 := by
  have hL := round_L_pos S
  have hpl := round_places S
  have hR : 0 < 2 * S.L := by positivity
  have hf := round_clock_pos S T hpl.2.1
  have hgen := own_length_surface_of_every_observer (E := ℝ) S (roundClock S) T S.M (2 * S.L) hR
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hratio : lengthOf S (S.M / roundClock S (T, 2 * S.L)) / (2 * S.L) = Real.sqrt 2 / 2 := by
    rw [round_lengthOf, round_clock_B]
    field_simp
    nlinarith [h2]
  have hii := hgen.2.2.1 (2 * S.L) (roundAbar S (2 * S.L)) hf
    (by rw [round_law_T S T hpl.2.1])
  have hiii := hgen.2.2.2.1 S.hM (2 * S.L) (2 * S.L) hf hf
  refine ⟨fun h => ?_, ?_⟩
  · have hlog := hiii.1 h
    rw [sub_self, hratio] at hlog
    have hlt : Real.sqrt 2 / 2 < 1 := by nlinarith [h2]
    have := Real.log_neg (by positivity) hlt
    linarith
  · rw [← hii, hratio]

/-- Instance of `own_length_surface_equality` (`Proofs/General/CausalBoundary.lean`). Its first and
second conjuncts with the observer and the surface at the same place, `r = φL`, `φ = (1 + √5)/2`:
the observer at `φL` lies on its own surface, `R = φL = Λ`, and `2ā·R/C² = 1` there (E3).

Hypotheses discharged: `R = φL > 0`; `f(φL) = (√5 − 1)/2 > 0` (`round_clock_phi`); law (T) on the
sphere in the observer's own reading, `ā·R² = G·(𝓜/f)` (`round_law_T`). There is no difference
between inside and outside L. -/
theorem round_own_surface_on (S : Setting) (T : ℝ) :
    (1 + Real.sqrt 5) / 2 * S.L =
      lengthOf S (S.M / roundClock S (T, (1 + Real.sqrt 5) / 2 * S.L)) ∧
    2 * roundAbar S ((1 + Real.sqrt 5) / 2 * S.L) * ((1 + Real.sqrt 5) / 2 * S.L) / S.c ^ 2 = 1 := by
  have hL := round_L_pos S
  have hpl := round_places S
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hs1 : 1 < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hR : 0 < (1 + Real.sqrt 5) / 2 * S.L := lt_trans hL hpl.2.2.1
  have hf := round_clock_pos S T hpl.2.2.1
  have hgen := own_length_surface_equality (E := ℝ) S (roundClock S) T S.M
    ((1 + Real.sqrt 5) / 2 * S.L) hR ((1 + Real.sqrt 5) / 2 * S.L) hf
  have hon : (1 + Real.sqrt 5) / 2 * S.L =
      lengthOf S (S.M / roundClock S (T, (1 + Real.sqrt 5) / 2 * S.L)) := by
    rw [hgen.1]
    have hc : S.c ≠ 0 := S.hc.ne'
    rw [round_clock_phi]
    unfold Setting.L
    have hG := S.hG; have hM := S.hM
    field_simp
    nlinarith [h5]
  refine ⟨hon, ?_⟩
  have hlaw : roundAbar S ((1 + Real.sqrt 5) / 2 * S.L) * ((1 + Real.sqrt 5) / 2 * S.L) ^ 2 =
      S.G * (S.M / roundClock S (T, (1 + Real.sqrt 5) / 2 * S.L)) := by
    rw [round_law_T S T hpl.2.2.1]; ring
  exact (hgen.2.1 _ hlaw).1 hon

/-- Instance of `own_length_surface_equality` (`Proofs/General/CausalBoundary.lean`). Its first and
third conjuncts with the observer D at `p = 4L/3` and the surface through B at `x = 2L`, `R = 2L`:
B lies on D's own surface, `2L = Λ_D`; in the log form, `ln f_D − ln f_B = ln(Λ_B/R)`; and the
integral of f · dr from D to B over `C²`, `ln f_B − ln f_D`, is `½·ln 2` (E4).

Hypotheses discharged: `R = 2L > 0`; `f(4L/3) = 1/2 > 0`, `f(2L) = √2/2 > 0` (`round_clock_D`,
`round_clock_B`); `𝓜_inside = 𝓜 > 0`. There is no difference between inside and outside L. -/
theorem round_B_on_D_surface (S : Setting) (T : ℝ) :
    2 * S.L = lengthOf S (S.M / roundClock S (T, 4 * S.L / 3)) ∧
    Real.log (roundClock S (T, 4 * S.L / 3)) - Real.log (roundClock S (T, 2 * S.L)) =
      Real.log (lengthOf S (S.M / roundClock S (T, 2 * S.L)) / (2 * S.L)) ∧
    Real.log (roundClock S (T, 2 * S.L)) - Real.log (roundClock S (T, 4 * S.L / 3)) =
      Real.log 2 / 2 := by
  have hL := round_L_pos S
  have hpl := round_places S
  have hR : 0 < 2 * S.L := by positivity
  have hfD := round_clock_pos S T hpl.1
  have hfB := round_clock_pos S T hpl.2.1
  have hgen := own_length_surface_equality (E := ℝ) S (roundClock S) T S.M (2 * S.L) hR
    (4 * S.L / 3) hfD
  have hon : 2 * S.L = lengthOf S (S.M / roundClock S (T, 4 * S.L / 3)) := by
    rw [hgen.1, round_clock_D]
    have hc : S.c ≠ 0 := S.hc.ne'
    unfold Setting.L
    have hG := S.hG; have hM := S.hM
    field_simp
  refine ⟨hon, (hgen.2.2 S.hM (2 * S.L) hfB).1 hon, ?_⟩
  rw [round_clock_B, round_clock_D, ← Real.log_div (by positivity) (by norm_num)]
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have e : Real.sqrt 2 / 2 / (1 / 2) = Real.sqrt 2 := by ring
  rw [e, Real.log_sqrt (by norm_num)]

/-- Instance of `own_length_surface_of_every_observer` (`Proofs/General/CausalBoundary.lean`).
Conjunct (iv), the second part, read the other way: the clock rates at D (`4L/3`, `f = 1/2`) and B
(`2L`, `f = √2/2`) differ (the integral of f · dr between them is not zero), so for every area radius
`R > 0` the two own surfaces, `Λ_D = 2L` and `Λ_B = √2·L`, share no place (E4).

Hypotheses discharged: `R > 0` (every one); `𝓜_inside = 𝓜 ≠ 0` (the setting); the values of the
clock rate (`round_clock_D`, `round_clock_B`). There is no difference between inside and outside L. -/
theorem round_surfaces_D_B_disjoint (S : Setting) (T : ℝ) :
    lengthOf S (S.M / roundClock S (T, 4 * S.L / 3)) = 2 * S.L ∧
    lengthOf S (S.M / roundClock S (T, 2 * S.L)) = Real.sqrt 2 * S.L ∧
    ∀ R : ℝ, 0 < R → ¬ (R = lengthOf S (S.M / roundClock S (T, 4 * S.L / 3)) ∧
      R = lengthOf S (S.M / roundClock S (T, 2 * S.L))) := by
  have hL := round_L_pos S
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  refine ⟨?_, ?_, fun R hR h => ?_⟩
  · rw [round_lengthOf, round_clock_D]; field_simp
  · rw [round_lengthOf, round_clock_B]
    field_simp
    nlinarith [h2]
  · have hiv := (own_length_surface_of_every_observer (E := ℝ) S (roundClock S) T S.M R
      hR).2.2.2.2.2.1 S.hM.ne' (4 * S.L / 3) (2 * S.L) h.1 h.2
    rw [round_clock_D, round_clock_B] at hiv
    nlinarith [h2]

/-- The observers on platforms of the case: every place `r > L` (where the clock rate of the case
is positive; there is no difference between inside and outside L). The case's data, a definition. -/
def RoundObserver (S : Setting) : Type := {r : ℝ // S.L < r}

/-- The clock rate of the observer on the platform at `r`. The case's data, a definition. -/
noncomputable def roundObsClock (S : Setting) (T : ℝ) : RoundObserver S → ℝ :=
  fun i => roundClock S (T, i.1)

/-- Instance of `merge_of_own_surfaces` (`Proofs/General/Merge.lean`). Its (M1), (M3) and (M4),
for the observers on the platforms of the case (every place `r > L`), at D (`4L/3`, `f = 1/2`) and B
(`2L`, `f = √2/2`) (E5 of the worked example, as corrected by CHECK-OWNB K2):

* (M1), the merge's form (a): with one observer's unit laid over the radius (`R/f`, the length
  factor `φ = 1/f`: `2` at D, `√2` at B), the condition of D and of B is `R ≤ L`, A's surface
  (there is no difference between inside and outside L: `L` is a value here, not a region);
* (M3), with A3.3's amount and the bridge's lengths: D and B do not have the same condition for every
  amount inside and every area radius, and neither has A's condition `R ≤ 2G·𝓜_in/C²`;
* (M4), the price of form (a): for every exponent `j` of the holding acceleration (a HYPOTHESIS of
  the general theorem, quantified over), the law D writes holds `G_D` exactly when
  `G_D = G·2^(2−j)`, the law B writes `G_B = G·(√2)^(2−j)`, and for every `j ≠ 2` neither is `G`.

Premise of general relativity touched, as a premise: one causal boundary shared by every observer,
the step that merges the observers' own surfaces into one (`merge_of_own_surfaces`; it is not one of
Einstein's objects, and no printed line of the exhibits calls `R = 2G·𝓜/C²` every observer's
boundary: CHECK-OWNB K1). In this case (M3) shows that D and B, between whom a net force is needed,
do not have one condition, and that neither has A's; (M4) shows what form (a) costs in the law each
of them writes. No condition here is placed where a clock rate reaches zero: (M1)'s `R ≤ L` is a
condition on the area radius, which no place outside the content meets (`R_s > L`; E5).

Hypotheses discharged: `0 < f` at every observer of the index set (`round_clock_pos`); the factor
`φ > 0` (`2`, `√2`); in (M4), `0 < f_x`, `0 < 𝓜_in` and law (T) on the surface, `ā·R² = G·𝓜_in/f_x`,
stay hypotheses of the statement, as in the general theorem, for every surface.
There is no difference between inside and outside L. -/
theorem round_merge (S : Setting) (T : ℝ) :
    1 / roundClock S (T, 4 * S.L / 3) = 2 ∧ 1 / roundClock S (T, 2 * S.L) = Real.sqrt 2 ∧
    -- (M1) at D and B: under the merge, A's surface
    (∀ R : ℝ, 0 < R → (R / roundClock S (T, 4 * S.L / 3) ≤
      lengthOf S (S.M / roundClock S (T, 4 * S.L / 3)) ↔ R ≤ S.L)) ∧
    (∀ R : ℝ, 0 < R → (R / roundClock S (T, 2 * S.L) ≤
      lengthOf S (S.M / roundClock S (T, 2 * S.L)) ↔ R ≤ S.L)) ∧
    -- (M3) at D and B
    ¬ (∀ Min R : ℝ, 0 < Min → 0 < R → (R ≤ lengthOf S (Min / roundClock S (T, 4 * S.L / 3)) ↔
      R ≤ lengthOf S (Min / roundClock S (T, 2 * S.L)))) ∧
    ¬ (∀ Min R : ℝ, 0 < Min → 0 < R → (R ≤ lengthOf S (Min / roundClock S (T, 4 * S.L / 3)) ↔
      R ≤ lengthOf S Min)) ∧
    ¬ (∀ Min R : ℝ, 0 < Min → 0 < R → (R ≤ lengthOf S (Min / roundClock S (T, 2 * S.L)) ↔
      R ≤ lengthOf S Min)) ∧
    -- (M4) at D, `φ = 2`, and at B, `φ = √2`, for every exponent `j`
    (∀ fx abar R Min Gi j : ℝ, 0 < fx → 0 < Min → abar * R ^ 2 = S.G * Min / fx →
      (((abar * fx / (roundClock S (T, 4 * S.L / 3) * (2 : ℝ) ^ j)) * (2 * R) ^ 2 =
          Gi * (Min / roundClock S (T, 4 * S.L / 3)) ↔ Gi = S.G * (2 : ℝ) ^ (2 - j)) ∧
        (j ≠ 2 → S.G * (2 : ℝ) ^ (2 - j) ≠ S.G))) ∧
    (∀ fx abar R Min Gi j : ℝ, 0 < fx → 0 < Min → abar * R ^ 2 = S.G * Min / fx →
      (((abar * fx / (roundClock S (T, 2 * S.L) * Real.sqrt 2 ^ j)) * (Real.sqrt 2 * R) ^ 2 =
          Gi * (Min / roundClock S (T, 2 * S.L)) ↔ Gi = S.G * Real.sqrt 2 ^ (2 - j)) ∧
        (j ≠ 2 → S.G * Real.sqrt 2 ^ (2 - j) ≠ S.G))) := by
  have hpl := round_places S
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs2ne1 : Real.sqrt 2 ≠ 1 := by
    intro h; rw [h] at h2; norm_num at h2
  let D : RoundObserver S := ⟨4 * S.L / 3, hpl.1⟩
  let B : RoundObserver S := ⟨2 * S.L, hpl.2.1⟩
  have hgen := merge_of_own_surfaces S (roundObsClock S T)
    (fun i => round_clock_pos S T i.2)
  have hfDB : roundObsClock S T D ≠ roundObsClock S T B := by
    show roundClock S (T, 4 * S.L / 3) ≠ roundClock S (T, 2 * S.L)
    rw [round_clock_D, round_clock_B]
    intro h; nlinarith [h2]
  have hD1 : roundObsClock S T D ≠ 1 := by
    show roundClock S (T, 4 * S.L / 3) ≠ 1
    rw [round_clock_D]; norm_num
  have hB1 : roundObsClock S T B ≠ 1 := by
    show roundClock S (T, 2 * S.L) ≠ 1
    rw [round_clock_B]; intro h; nlinarith [h2]
  refine ⟨?_, ?_, fun R hR => ?_, fun R hR => ?_, fun h => hfDB ((hgen.2.2.2.1 D B).1 h),
    fun h => hD1 ((hgen.2.2.2.2.1 D).1 h), fun h => hB1 ((hgen.2.2.2.2.1 B).1 h),
    fun fx abar R Min Gi j hfx hMin hlaw => ?_, fun fx abar R Min Gi j hfx hMin hlaw => ?_⟩
  · rw [round_clock_D]; norm_num
  · rw [round_clock_B]; field_simp; exact h2.symm
  · rw [← round_lengthOf_M S]; exact hgen.1 D S.M R hR
  · rw [← round_lengthOf_M S]; exact hgen.1 B S.M R hR
  · have h4 := hgen.2.2.2.2.2.1 D fx abar R Min 2 Gi j hfx hMin two_pos hlaw
    exact ⟨h4.1, fun hj he => absurd ((h4.2 hj).1 he) (by norm_num)⟩
  · have h4 := hgen.2.2.2.2.2.1 B fx abar R Min (Real.sqrt 2) Gi j hfx hMin hs2 hlaw
    exact ⟨h4.1, fun hj he => hs2ne1 ((h4.2 hj).1 he)⟩

/-- Instance of `registration_edge_of_every_observer` (`Proofs/General/CausalBoundary.lean`).
Conjunct (E₀): a quantum of own energy `E₀` sent from `x₀` (`5L/4`, `f = √5/5`) registers at the
observer on the platform at D (`4L/3`), at `φL` and at B (`2L`) exactly when `E₀/ε` is at least
`√5/2`, `(5 − √5)/2`, `√10/2` there (in the log form of the general theorem); and B's edge is D's
moved by the integral of f · dr between them, `ln(f_D/f_B) = ln(√2/2)` (its second part, `p` = D,
`q` = B). The readings per unit of the sender's own energy, the share `f_x/f_P` that (E₀)'s statement
holds, are `2/√5` at D, `(5 + √5)/10` at `φL`, `√10/5` at B (E7); at A, which is no place of `E`,
the share is `f_x/f_A = √5/5` with `f_A = 1` (A3.2, DEFINITION of A's units), not an instance of
(E₀) at a place (CHECK-OWNB K8): the fourth conjunct is the case's arithmetic only, and A's
registration threshold (`E₀/ε ≥ √5`, E7) is not stated here.

Hypotheses discharged: `0 < ε ≤ E_cap` (they stay hypotheses of the statement, as in the
general theorem); `0 < E₀`; the clock rates positive at `x₀`, D, `φL`, B (`round_clock_pos`). The readings
rest on `f·H` the same along the ray (A3.1, A3.2; Document 6, 3.5 (iii)); that a ray passes the
named places is a hypothesis of the case (CHECK-OWNB K9), and the readings need no path.
There is no difference between inside and outside L. -/
theorem round_chain (S : Setting) (T ε Ecap : ℝ) (hε : 0 < ε) (hcap : ε ≤ Ecap) (E₀ : ℝ)
    (hE₀ : 0 < E₀) :
    -- the shares at D, φL, B, and at A with `f_A = 1`
    roundClock S (T, 5 * S.L / 4) / roundClock S (T, 4 * S.L / 3) = 2 / Real.sqrt 5 ∧
    roundClock S (T, 5 * S.L / 4) / roundClock S (T, (1 + Real.sqrt 5) / 2 * S.L) =
      (5 + Real.sqrt 5) / 10 ∧
    roundClock S (T, 5 * S.L / 4) / roundClock S (T, 2 * S.L) = Real.sqrt 10 / 5 ∧
    roundClock S (T, 5 * S.L / 4) / 1 = Real.sqrt 5 / 5 ∧
    -- registration at D, φL, B
    (ε ≤ E₀ * roundClock S (T, 5 * S.L / 4) / roundClock S (T, 4 * S.L / 3) ↔
      Real.log (Real.sqrt 5 / 2) ≤ Real.log (E₀ / ε)) ∧
    (ε ≤ E₀ * roundClock S (T, 5 * S.L / 4) / roundClock S (T, (1 + Real.sqrt 5) / 2 * S.L) ↔
      Real.log ((5 - Real.sqrt 5) / 2) ≤ Real.log (E₀ / ε)) ∧
    (ε ≤ E₀ * roundClock S (T, 5 * S.L / 4) / roundClock S (T, 2 * S.L) ↔
      Real.log (Real.sqrt 10 / 2) ≤ Real.log (E₀ / ε)) ∧
    -- B's edge is D's moved by the integral between them
    (ε ≤ E₀ * roundClock S (T, 5 * S.L / 4) / roundClock S (T, 2 * S.L) ↔
      Real.log (Real.sqrt 5 / 2) ≤ Real.log (E₀ / ε) + Real.log (Real.sqrt 2 / 2)) := by
  have hpl := round_places S
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs5 : 0 < Real.sqrt 5 := by positivity
  have hs1 : 1 < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h10 : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hx := round_clock_pos S T hpl.2.2.2
  have hD := round_clock_pos S T hpl.1
  have hP := round_clock_pos S T hpl.2.2.1
  have hB := round_clock_pos S T hpl.2.1
  have hE := (registration_edge_of_every_observer (E := ℝ) S (roundClock S) T ε Ecap hε
    hcap).2.2.2.1
  have eD := (hE E₀ (4 * S.L / 3) (4 * S.L / 3) (5 * S.L / 4) hE₀ hD hD hx).1
  have eP := (hE E₀ ((1 + Real.sqrt 5) / 2 * S.L) ((1 + Real.sqrt 5) / 2 * S.L) (5 * S.L / 4)
    hE₀ hP hP hx).1
  have eB := (hE E₀ (2 * S.L) (2 * S.L) (5 * S.L / 4) hE₀ hB hB hx).1
  have eDB := (hE E₀ (4 * S.L / 3) (2 * S.L) (5 * S.L / 4) hE₀ hD hB hx).2
  simp only [round_clock_D, round_clock_phi, round_clock_B, round_clock_x0] at eD eP eB eDB ⊢
  have vD : 1 / 2 / (Real.sqrt 5 / 5) = Real.sqrt 5 / 2 := by
    field_simp; nlinarith [h5]
  have vP : (Real.sqrt 5 - 1) / 2 / (Real.sqrt 5 / 5) = (5 - Real.sqrt 5) / 2 := by
    field_simp; nlinarith [h5]
  have vB : Real.sqrt 2 / 2 / (Real.sqrt 5 / 5) = Real.sqrt 10 / 2 := by
    rw [h10]; field_simp; nlinarith [h5]
  have vDB : 1 / 2 / (Real.sqrt 2 / 2) = Real.sqrt 2 / 2 := by
    field_simp; nlinarith [h2]
  rw [vD] at eD eDB
  rw [vP] at eP
  rw [vB] at eB
  rw [vDB] at eDB
  refine ⟨?_, ?_, ?_, by ring, eD, eP, eB, eDB⟩
  · field_simp; nlinarith [h5]
  · have hp : 0 < Real.sqrt 5 - 1 := by linarith
    field_simp; nlinarith [h5]
  · rw [h10]; field_simp; nlinarith [h5, h2]

end Proofs.Instances.OwnSurfaces

/-! ## 4. The axioms of every theorem -/

#print axioms Proofs.Instances.OwnSurfaces.round_own_surface_D_inside
#print axioms Proofs.Instances.OwnSurfaces.round_own_surface_B_outside
#print axioms Proofs.Instances.OwnSurfaces.round_own_surface_on
#print axioms Proofs.Instances.OwnSurfaces.round_B_on_D_surface
#print axioms Proofs.Instances.OwnSurfaces.round_surfaces_D_B_disjoint
#print axioms Proofs.Instances.OwnSurfaces.round_merge
#print axioms Proofs.Instances.OwnSurfaces.round_chain
