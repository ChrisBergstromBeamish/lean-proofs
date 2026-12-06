import Mathlib
import Proofs.General.CausalBoundary
import Proofs.General.Beyond

/-!
# Instances/BeyondExamples: the worked examples of "Beyond an Observer's Causal Boundary"
(in this copy Example I; Example II is held for the author's yes by name)

Module `Proofs.Instances.BeyondExamples` (folder `doc10`, Document 11; 4 December 2026). An
INSTANCE file: it imports only Mathlib and general files (`Proofs.General.CausalBoundary`,
`Proofs.General.Beyond`), and every theorem in it applies a general theorem to the case's data and
discharges its hypotheses. Calculus of the case's own functions (the clock rate of the example)
stands in the `lemma`s (helpers). No physical step is proved here.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The general results it is an instance of, with their files: `own_length_surface_of_every_observer`,
`own_length_surface_equality` (`Proofs/General/CausalBoundary.lean`; physics proof
`Proofs/General/CausalBoundary.md`; general derivation: Document 6, 3.6 (b)); `rate_sign`
(`Proofs/General/Beyond.lean`; physics proof `Proofs/General/Beyond.md`;
general derivation `doc10\derive\BEYOND_GENERAL.md`, sections 3 to 8, as corrected by
`reviews\CHECK-BEYOND.md`). The examples are that derivation's section 10 and the page's worked
examples I and II; Example II is held (below).

Lengths are in units of `L = 2G𝓜/C²` (`Setting.L`, with `𝓜` the complete amount in A's units),
times in units of `L/C`; `C` is named and never given a value.
There is no difference between inside and outside L.

**Example I** (the still shell: a round arrangement every part of which is still, all the amount in
a thin shell of area radius `3L/2`): no hypothesis past `Z` is used, because there is no `Z`.

**Example II** is held for the author's yes by name: its declarations are not in this copy of the
file. Held: the theorems `inside_A_own_surface`, `inside_A_own_surface_no_past_Z`,
`inside_time_without_bound`, `inside_backward_time`, `inside_two_places`, `inside_nothing_leaves`,
`inside_residue`; the definitions `tanRatio`, `exampleTwoTime`; and the lemmas of calculus of
Example II's own functions, `linear_bounds_of_decreasing`, `slope_at_zero`,
`log_tanRatio_hasDerivAt`, `exampleTwoTime_hasDerivAt`, `pi_div_three_pos`, `tan_facts_before`,
`tan_facts_after`, `sq_lt_three`, `three_lt_sq`, `arccos_quarter_facts`,
`exampleTwoTime_cont_before`, `exampleTwoTime_cont_after`, `exampleTwoTime_mono_before`,
`exampleTwoTime_anti_after`, `tan_tendsto_pi_div_three`, `smooth_part_tendsto`,
`exampleTwoTime_tendsto_before`, `exampleTwoTime_tendsto_after`, `followed_part_beyond_content`.
Nothing else in the library imports or uses them; Example I and the helpers above it are unchanged,
statement and proof.

Which of Einstein's objects they test: none of his equations. The premise of general relativity
the derivation names: that a body passing the one surface general relativity takes for every
observer (here `Z`) is described in one description laid over both sides.
-/

open Filter Topology Real

namespace Proofs.Instances.BeyondExamples

open Proofs.KnownFalse.HiddenStaticConstant
open Proofs.General.CausalBoundary
open Proofs.General.Beyond

/-! ## Helpers: the numbers of the cases (mathematics) -/

/-- A step (mathematics): `L = 2G𝓜/C² > 0`. -/
lemma setting_L_pos (S : Setting) : 0 < S.L := by
  unfold Setting.L
  have := S.hG
  have := S.hc
  have := S.hM
  positivity

/-- A step (mathematics): `2G𝓜 = L·C²`. -/
lemma setting_L_mul (S : Setting) : 2 * S.G * S.M = S.L * S.c ^ 2 := by
  unfold Setting.L
  have := S.hc.ne'
  field_simp

lemma sqrt3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma sqrt3_pos : 0 < √3 := Real.sqrt_pos.2 (by norm_num)

/-- A step (mathematics): `√(1 − L/(4L)) = √3/2`, B's energy factor, `f` at the place `4L` where B is
let go at rest. -/
lemma sqrt_three_quarters (S : Setting) : √(1 - S.L / (4 * S.L)) = √3 / 2 := by
  have hL := setting_L_pos S
  have e : 1 - S.L / (4 * S.L) = (√3 / 2) ^ 2 := by
    rw [div_pow, sqrt3_sq]
    field_simp
    ring
  rw [e, Real.sqrt_sq (by positivity)]

/-! ## Example I: the still shell -/

/-- Instance of `own_length_surface_of_every_observer` (`Proofs/General/CausalBoundary.lean`),
conjunct (vi): for the observer at infinite distance (clock rate `1` in A's units), `R ≤ Λ` exactly
when `R ≤ 2G·𝓜_in/C²`; and for every observer `p` with `f_P > 0`, with its unit laid over the radius
too, the condition is `R ≤ 2G·𝓜_in/C²` as well.

The case (Worked Example I, item I.2): the amount inside the sphere of area radius `R` is
`𝓜_in(R) = 0` for `R < 3L/2` (`hin`) and `𝓜_in(R) = 𝓜` for `R ≥ 3L/2` (`hout`): all the amount in
a thin shell of area radius `3L/2` (the case's data, DEFINITION of the example; `𝓜` the complete
amount, A3.1). There is no difference between inside and outside L.

Hypotheses discharged: `hR` of the general theorem (every area radius `R > 0`); conjunct (vi)'s
place with clock rate `1` (applied with A's clock rate in A's units, the constant `1` on a space of
its own: A is no place of the case's space, CHECK-OWNB K8, and enters through A3.2,
DEFINITION of A's units); and `f_P > 0` for the observer `p` (`hp`, mathematics). The case's
arithmetic: outside the shell `2G𝓜_in/C² = L < 3L/2 ≤ R`; inside it `2G𝓜_in/C² = 0 < R`.

Conclusion: `R ≤ 2G𝓜_in(R)/C²` holds at no area radius, so A has no own surface (I.2); with every
observer's unit laid over the radius, no observer's condition holds either. -/
theorem shell_A_no_own_surface {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Setting) (Min : ℝ → ℝ)
    (hin : ∀ R, R < 3 * S.L / 2 → Min R = 0) (hout : ∀ R, 3 * S.L / 2 ≤ R → Min R = S.M)
    (f : ℝ × E → ℝ) (T : ℝ) :
    (∀ R, 0 < R → ¬ R ≤ 2 * S.G * Min R / S.c ^ 2) ∧
    (∀ R, 0 < R → ¬ R ≤ lengthOf S (Min R / 1)) ∧
    (∀ R, 0 < R → ∀ p : E, 0 < f (T, p) → ¬ R / f (T, p) ≤ lengthOf S (Min R / f (T, p))) := by
  have hL := setting_L_pos S
  have key : ∀ R, 0 < R → ¬ R ≤ 2 * S.G * Min R / S.c ^ 2 := by
    intro R hR h
    by_cases hR' : R < 3 * S.L / 2
    · rw [hin R hR', mul_zero, zero_div] at h
      linarith
    · rw [hout R (not_lt.1 hR')] at h
      have e : 2 * S.G * S.M / S.c ^ 2 = S.L := rfl
      rw [e] at h
      linarith [not_lt.1 hR']
  refine ⟨key, fun R hR h => ?_, fun R hR p hp h => ?_⟩
  · have hvi := (own_length_surface_of_every_observer S (fun _ : ℝ × E => (1 : ℝ)) T (Min R) R
      hR).2.2.2.2.2.2.2.1 0 rfl
    exact key R hR (hvi.1 h)
  · have hvi := (own_length_surface_of_every_observer S f T (Min R) R hR).2.2.2.2.2.2.2.2 p hp
    exact key R hR (hvi.1 h)

/-- Instance of `own_length_surface_equality` and `own_length_surface_of_every_observer`
(`Proofs/General/CausalBoundary.lean`), the equality case and conjunct (iii).

The case (Worked Example I, item I.3): P on a platform at the area radius `8L/5`, outside the shell,
with the case's clock rate `f_P = √6/4` (`hfp`); the surface of area radius `R₁ = 2√6L/3`, outside
the shell, with the amount inside `𝓜_in = 𝓜`, and an observer `x` on a platform on it with the case's
clock rate `√(1 − L/R₁)` (`hfx`). The clock rates are the case's: `f² = 1 − L/r` outside the shell
(I.1: the clock step, DERIVED from A3.1 and A3.2; law (T) on each surface of equal clock rate,
DERIVED from H-P, HINT, and the law at infinite distance, OBSERVED; the joined rulers, with the flat
grid premise 4, HINT, L6, their hypotheses met by roundness; the equation in `f²` solved for this
case, calculus of the case's own function: CHECK-BEYOND C14, not the SPECIFIC T1.4).
There is no difference between inside and outside L.

Hypotheses discharged: `hR` (`R₁ > 0`, and `8L/5 > 0`), `hp` (`f_P > 0`), `0 < 𝓜_in` (`S.hM`), and
`0 < f_x` (`1 − L/R₁ > 0` because `2√6 > 3`): calculus of the case's numbers.

Conclusion: (a) `R₁ = Λ_P = 2G(𝓜/f_P)/C²`: P's own surface is the sphere of area radius `2√6L/3`;
(b) there, by the equality case, `ln f_P − ln f_x = ln(Λ_x/R₁)`, one value of the integral of f · dr
between P and the surface; (c) by conjunct (iii) at the surface through P itself, `8L/5 ≤ Λ_P`: P lies
inside its own surface. -/
theorem shell_P_own_surface {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Setting) (f : ℝ × E → ℝ) (T : ℝ) (p x : E)
    (hfp : f (T, p) = √6 / 4) (hfx : f (T, x) = √(1 - S.L / (2 * √6 * S.L / 3))) :
    2 * √6 * S.L / 3 = lengthOf S (S.M / f (T, p)) ∧
    Real.log (f (T, p)) - Real.log (f (T, x)) =
      Real.log (lengthOf S (S.M / f (T, x)) / (2 * √6 * S.L / 3)) ∧
    8 * S.L / 5 ≤ lengthOf S (S.M / f (T, p)) := by
  have h6 : √6 * √6 = 6 := Real.mul_self_sqrt (by norm_num)
  have h6p : 0 < √6 := Real.sqrt_pos.2 (by norm_num)
  have h6l : 12 / 5 < √6 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hL := setting_L_pos S
  have hc := S.hc
  have hR1 : 0 < 2 * √6 * S.L / 3 := by positivity
  have hfp0 : 0 < f (T, p) := by rw [hfp]; positivity
  have hfx0 : 0 < f (T, x) := by
    rw [hfx]
    apply Real.sqrt_pos.2
    rw [sub_pos, div_lt_one hR1]
    nlinarith
  have hq := own_length_surface_equality S f T S.M (2 * √6 * S.L / 3) hR1 p hfp0
  have e1 : 2 * √6 * S.L / 3 = lengthOf S (S.M / f (T, p)) := by
    refine hq.1.2 ?_
    rw [hfp, mul_div_assoc', setting_L_mul]
    field_simp
    linear_combination (-2 : ℝ) * h6
  refine ⟨e1, (hq.2.2 S.hM x hfx0).1 e1, ?_⟩
  have h3 := (own_length_surface_of_every_observer S f T S.M (8 * S.L / 5) (by positivity)).2.2.2.1
    S.hM p p hfp0 hfp0
  rw [h3, sub_self]
  apply Real.log_nonneg
  rw [← e1, le_div_iff₀ (by positivity)]
  nlinarith

/-- Instance of `rate_sign` (`Proofs/General/Beyond.lean`), its first conjunct: for `e > 0`, `e/F > 0`
where `F > 0`.

The case (Worked Example I, items I.1 and I.8): the case's `f²` as a function of the area radius,
`f² = 1 − L/r` outside the shell and `1/3` inside it (`hFsq`: I.1, the clock step, law (T) and the
joined rulers, their hypotheses met by roundness, with the equation in `f²` solved for this case,
calculus of the case's own function: CHECK-BEYOND C14, not the SPECIFIC T1.4); B let go at rest on the platform at `4L`,
so its energy factor is `e_B = f(4L)` (`he`: Document 6, 3.3 (iv), `γ f` the same along a free path,
DERIVED from A3.1 and A3.2 for an arrangement every part of which is still, with B a probe, HB; `γ = 1`
at rest). There is no difference between inside and outside L.

Hypotheses discharged: `he` of the general theorem (`e = √3/2 > 0`) and its `0 < F` (`f² ≥ 1/3` at
every area radius): calculus of the case's function.

Conclusion: `e_B = √3/2`, `f² ≥ 1/3` at every place, and `dt_A/dτ_B = e_B/f² > 0`: A's time runs
forward along the whole path (I.8). -/
theorem shell_forward_time (S : Setting) (Fsq : ℝ → ℝ)
    (hFsq : ∀ r, 0 < r → Fsq r = if 3 * S.L / 2 ≤ r then 1 - S.L / r else 1 / 3)
    (e : ℝ) (he : e = √(Fsq (4 * S.L))) :
    e = √3 / 2 ∧ ∀ r, 0 < r → 1 / 3 ≤ Fsq r ∧ 0 < e / Fsq r := by
  have hL := setting_L_pos S
  have hF4 : Fsq (4 * S.L) = 1 - S.L / (4 * S.L) := by
    rw [hFsq _ (by positivity), ite_eq_left_iff.mpr (fun h => absurd (by linarith) h)]
  have he' : e = √3 / 2 := by rw [he, hF4, sqrt_three_quarters]
  have hepos : 0 < e := by rw [he']; exact div_pos sqrt3_pos two_pos
  refine ⟨he', fun r hr => ?_⟩
  have hge : 1 / 3 ≤ Fsq r := by
    rw [hFsq r hr]
    split_ifs with h
    · rw [le_sub_comm, div_le_iff₀ hr]
      linarith
    · exact le_rfl
  exact ⟨hge, (rate_sign e (Fsq r) hepos).1 (by linarith)⟩

end Proofs.Instances.BeyondExamples

/-! ## The axioms of every theorem -/

#print axioms Proofs.Instances.BeyondExamples.shell_A_no_own_surface
#print axioms Proofs.Instances.BeyondExamples.shell_P_own_surface
#print axioms Proofs.Instances.BeyondExamples.shell_forward_time
