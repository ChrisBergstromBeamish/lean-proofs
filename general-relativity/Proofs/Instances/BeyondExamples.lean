import Mathlib
import Proofs.General.CausalBoundary
import Proofs.General.Beyond

/-!
# Instances/BeyondExamples: the two worked examples of "Beyond an Observer's Causal Boundary"

Module `Proofs.Instances.BeyondExamples` (folder `doc10`, Document 11; 4 December 2026). An
INSTANCE file: it imports only Mathlib and general files (`Proofs.General.CausalBoundary`,
`Proofs.General.Beyond`), and every theorem in it applies a general theorem to the case's data and
discharges its hypotheses. Calculus of the case's own functions (the clock rate of each example, A's
time along B's path of Example II) stands in the `lemma`s (helpers). No physical step is proved here.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The general results it is an instance of, with their files: `own_length_surface_of_every_observer`,
`own_length_surface_equality` (`Proofs/General/CausalBoundary.lean`; physics proof
`Proofs/General/CausalBoundary.md`; general derivation: Document 6, 3.6 (b)); `rate_sign`,
`time_without_bound_at_simple_zero`, `two_places_one_value`, `nothing_moves_against_body`,
`residue_same_every_path` (`Proofs/General/Beyond.lean`; physics proof `Proofs/General/Beyond.md`;
general derivation `doc10\derive\BEYOND_GENERAL.md`, sections 3 to 8, as corrected by
`reviews\CHECK-BEYOND.md`). The examples are that derivation's section 10 and the page's worked
examples I and II.

Lengths are in units of `L = 2G𝓜/C²` (`Setting.L`, with `𝓜` the complete amount in A's units),
times in units of `L/C`; `C` is named and never given a value.
There is no difference between inside and outside L: in Example II, `r = L` is named only because
it is where `f² = 0` there.

**Example I** (the still shell: a round arrangement every part of which is still, all the amount in
a thin shell of area radius `3L/2`): no hypothesis past `Z` is used, because there is no `Z`.

**Example II** (all the amount inside an area radius `r_c < L/4`;
there is no difference between inside and outside L, and `r = L` is named only where `f² = 0`):
every hypothesis past the place
where the clock rate reaches zero is a NAMED HYPOTHESIS of the theorem that uses it, never a proved
step: HC (C's description `−C²dT² + (dr − V dT)² + r²dΩ²`, `V = −C√(L/r)`, continued below
`r = L`; that continuation is general relativity's own description of the inside, IMPORT, comparison
side), HP (free bodies follow the straightest paths of that description, on both sides of `Z`), HZ
(no term joining A's time and a place), HV (the family moves inward across `Z`), HB (B is a probe),
HX (Document 5's stub A5:3: outside the content the arrangement does not change in A's time while
its content moves), and `r_c < L/4` (B is followed in the empty part down to `L/4`). HM (A3.4 read
at the moments of C's account) is used by none of the theorems here (it enters the momentum items,
which are not stated in this file). Each theorem's docstring says which of them its hypotheses carry.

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

/-! ## Example II: all the amount inside an area radius `r_c < L/4` -/

/-- Instance of `own_length_surface_equality` and `own_length_surface_of_every_observer`
(`Proofs/General/CausalBoundary.lean`): the equality case at `R = L`, and conjunct (vi), each for
the observer at infinite distance (A's clock rate in A's units, `1`).

The case (Worked Example II, item II.1): all the amount inside an area radius `r_c < L/4` (`hrc`), so
the amount inside the sphere of area radius `L` is `𝓜`; the case's `f² = 1 − L/r` outside the content
(`hFsq`: the clock step, DERIVED from A3.1 and A3.2; law (T), DERIVED from H-P, HINT, and the law at
infinite distance, OBSERVED; the joined rulers, premise 4, HINT, L6; with HX, Document 5's stub A5:3:
outside the content the arrangement does not change in A's time while its content moves; these carry
`hFsq` where `r > L`, and where `r_c < r < L` `hFsq` carries HC, C's description continued below
`r = L`, which is general relativity's own description of the inside, IMPORT, comparison side: a
named hypothesis past `Z`, which this statement uses only at `r = L`). There is
no difference between inside and outside L: `r = L` is named only because it is where `f² = 0` here.

Hypotheses discharged: `hR` of both theorems (`L > 0`), `hp` of the equality case (A's clock rate
`1 > 0`), and conjunct (vi)'s place with clock rate `1`: A's units (A3.2, DEFINITION), the constant `1` on a
space of its own (A is no place of the case's space, CHECK-OWNB K8); `𝓜 > 0`
(`S.hM`); `r_c < L` for `hFsq` at `r = L` (from `hrc`).

Conclusion: (a) `L = Λ_A = 2G𝓜/C²`, A's own surface is the sphere of area radius `L`; (b) on it, A's
own law with the holding acceleration `ā_A` (`ā_A·L² = G𝓜`) gives `2ā_A·L/C² = 1`; (c) for every
`R > 0`, `R ≤ Λ_A` exactly when `R ≤ L`; (d) `f² = 0` there: A's own surface is `Z` (II.1). A's own surface is fixed by
conjunct (vi), a condition on the amount inside and the area radius
(there is no difference between inside and outside L), and not by a test where a clock rate
reaches zero; it coincides with `Z` in this case because no amount lies outside it (the
page's II.1 and 7.2; the derivation's T1.4 (iii), SPECIFIC, the round class). `Z` is not called a
causal boundary here. The same four conclusions with `hFsq` asked only where `r ≥ L`, so with no
`r_c` and no hypothesis past `Z`: `inside_A_own_surface_no_past_Z`, below, a stronger statement from
which this one follows. -/
theorem inside_A_own_surface (S : Setting) (rc : ℝ) (hrc : rc < S.L / 4) (Fsq : ℝ → ℝ)
    (hFsq : ∀ r, rc < r → Fsq r = 1 - S.L / r) :
    S.L = lengthOf S (S.M / 1) ∧
    (∀ aA : ℝ, aA * S.L ^ 2 = S.G * (S.M / 1) → 2 * aA * S.L / S.c ^ 2 = 1) ∧
    (∀ R : ℝ, 0 < R → (R ≤ lengthOf S (S.M / 1) ↔ R ≤ S.L)) ∧
    Fsq S.L = 0 := by
  have hL := setting_L_pos S
  have hc := S.hc
  have hq := own_length_surface_equality S (fun _ : ℝ × ℝ => (1 : ℝ)) 0 S.M S.L hL (0 : ℝ) one_pos
  have e1 : S.L = lengthOf S (S.M / 1) := by
    refine hq.1.2 ?_
    show 2 * S.G * (S.M / 1) / (S.c ^ 2 * S.L) = 1
    rw [div_one, setting_L_mul]
    field_simp
  refine ⟨e1, fun aA haA => (hq.2.1 aA haA).1 e1, fun R hR => ?_, ?_⟩
  · have hvi := (own_length_surface_of_every_observer S (fun _ : ℝ × ℝ => (1 : ℝ)) 0 S.M R
      hR).2.2.2.2.2.2.2.1 0 rfl
    exact hvi
  · rw [hFsq S.L (by linarith), div_self hL.ne', sub_self]

/-- Instance of `own_length_surface_equality` and `own_length_surface_of_every_observer`
(`Proofs/General/CausalBoundary.lean`): the equality case at `R = L`, and conjunct (vi), each for
the observer at infinite distance (A's clock rate in A's units, `1`, the constant `1` on a space of
its own: A is no place of the case's space, CHECK-OWNB K8). It is `inside_A_own_surface` with
`hFsq` asked on fewer area radii (REV-15, R15-35), added beside it, whose name and statement are
kept: a stronger statement, from which `inside_A_own_surface` follows (its `hFsq`, asked at every area
radius above `r_c`, gives this one's, since `r_c < L/4 < L`). `hFsq` is asked here only where `r ≥ L`
because the statement uses it only at `r = L`; there is no difference between inside and outside L.

The case (Worked Example II, item II.1): all the amount inside an area radius `r_c < L/4`, so the
amount inside the sphere of area radius `L` is `𝓜` (the statement uses `𝓜` there); the case's
`f² = 1 − L/r` where `r ≥ L`, at `r = L` the limit of its values where `r > L` (`hFsq`: the clock step,
DERIVED from A3.1 and A3.2; law (T), DERIVED from H-P, HINT, and the law at infinite distance,
OBSERVED; the joined rulers, premise 4, HINT, L6; with HX, Document 5's stub A5:3: outside the
content the arrangement does not change in A's time while its content moves). `hFsq` is asked only
where `r ≥ L`, so no hypothesis past `Z` enters this statement.
There is no difference between inside and outside L: `r = L` is named only because it is where
`f² = 0` here.

Hypotheses discharged: `hR` of both theorems (`L > 0`), `hp` of the equality case (A's clock rate
`1 > 0`), and conjunct (vi)'s place with clock rate `1`: A's units (A3.2, DEFINITION); `𝓜 > 0`
(`S.hM`).

Conclusion: (a) `L = Λ_A = 2G𝓜/C²`, A's own surface is the sphere of area radius `L`; (b) on it, A's
own law with the holding acceleration `ā_A` (`ā_A·L² = G𝓜`) gives `2ā_A·L/C² = 1`; (c) for every
`R > 0`, `R ≤ Λ_A` exactly when `R ≤ L`; (d) `f² = 0` there: A's own surface is `Z` (II.1). A's own
surface is fixed by conjunct (vi), a condition on the amount inside and the area radius
(there is no difference between inside and outside L), and not by a test where a clock rate reaches
zero; it coincides with `Z` in this case because no amount lies
outside it (the page's II.1 and 7.2; the derivation's T1.4 (iii), SPECIFIC, the round class). `Z` is
not called a causal boundary here. -/
theorem inside_A_own_surface_no_past_Z (S : Setting) (Fsq : ℝ → ℝ)
    (hFsq : ∀ r, S.L ≤ r → Fsq r = 1 - S.L / r) :
    S.L = lengthOf S (S.M / 1) ∧
    (∀ aA : ℝ, aA * S.L ^ 2 = S.G * (S.M / 1) → 2 * aA * S.L / S.c ^ 2 = 1) ∧
    (∀ R : ℝ, 0 < R → (R ≤ lengthOf S (S.M / 1) ↔ R ≤ S.L)) ∧
    Fsq S.L = 0 := by
  have hL := setting_L_pos S
  have hc := S.hc
  have hq := own_length_surface_equality S (fun _ : ℝ × ℝ => (1 : ℝ)) 0 S.M S.L hL (0 : ℝ) one_pos
  have e1 : S.L = lengthOf S (S.M / 1) := by
    refine hq.1.2 ?_
    show 2 * S.G * (S.M / 1) / (S.c ^ 2 * S.L) = 1
    rw [div_one, setting_L_mul]
    field_simp
  refine ⟨e1, fun aA haA => (hq.2.1 aA haA).1 e1, fun R hR => ?_, ?_⟩
  · have hvi := (own_length_surface_of_every_observer S (fun _ : ℝ × ℝ => (1 : ℝ)) 0 S.M R
      hR).2.2.2.2.2.2.2.1 0 rfl
    exact hvi
  · rw [hFsq S.L le_rfl, div_self hL.ne', sub_self]

/-- A step (mathematics, the mean value theorem): a function with a negative derivative bounded by
`K` on `[τ₀, τ₁]`, zero at `τ*`, is positive before `τ*` and at most `K(τ* − τ)` there, negative
after it with `−φ` at most `K(τ − τ*)`, and continuous on each side. -/
lemma linear_bounds_of_decreasing (φ φ' : ℝ → ℝ) (K τ₀ τs τ₁ : ℝ)
    (hd : ∀ τ ∈ Set.Icc τ₀ τ₁, HasDerivAt φ (φ' τ) τ)
    (hs : ∀ τ ∈ Set.Icc τ₀ τ₁, φ' τ < 0 ∧ -φ' τ ≤ K) (hz : φ τs = 0) (h0 : τ₀ < τs)
    (h1 : τs < τ₁) :
    ContinuousOn φ (Set.Ico τ₀ τs) ∧ (∀ τ ∈ Set.Ico τ₀ τs, 0 < φ τ ∧ φ τ ≤ K * (τs - τ)) ∧
    ContinuousOn φ (Set.Ioc τs τ₁) ∧ (∀ τ ∈ Set.Ioc τs τ₁, 0 < -φ τ ∧ -φ τ ≤ K * (τ - τs)) := by
  have hcont : ContinuousOn φ (Set.Icc τ₀ τ₁) := fun τ hτ =>
    (hd τ hτ).continuousAt.continuousWithinAt
  refine ⟨hcont.mono fun τ hτ => ⟨hτ.1, by linarith [hτ.2]⟩, fun τ hτ => ?_,
    hcont.mono fun τ hτ => ⟨by linarith [hτ.1], hτ.2⟩, fun τ hτ => ?_⟩
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hτ.2
      (hcont.mono fun s hs => ⟨by linarith [hτ.1, hs.1], by linarith [hs.2]⟩)
      fun s hs => hd s ⟨by linarith [hτ.1, hs.1], by linarith [hs.2]⟩
    have hξI : ξ ∈ Set.Icc τ₀ τ₁ := ⟨by linarith [hτ.1, hξ.1], by linarith [hξ.2]⟩
    obtain ⟨hneg, hK⟩ := hs ξ hξI
    rw [hz] at hslope
    have hpos : 0 < τs - τ := by linarith [hτ.2]
    have e : φ τ = -φ' ξ * (τs - τ) := by
      rw [hslope]
      field_simp
      ring
    rw [e]
    exact ⟨mul_pos (by linarith) hpos, mul_le_mul_of_nonneg_right hK hpos.le⟩
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hτ.1
      (hcont.mono fun s hs => ⟨by linarith [hs.1], by linarith [hτ.2, hs.2]⟩)
      fun s hs => hd s ⟨by linarith [hs.1], by linarith [hτ.2, hs.2]⟩
    have hξI : ξ ∈ Set.Icc τ₀ τ₁ := ⟨by linarith [hξ.1], by linarith [hτ.2, hξ.2]⟩
    obtain ⟨hneg, hK⟩ := hs ξ hξI
    rw [hz] at hslope
    have hpos : 0 < τ - τs := by linarith [hτ.1]
    have e : -φ τ = -φ' ξ * (τ - τs) := by
      rw [hslope]
      field_simp
      ring
    rw [e]
    exact ⟨mul_pos (by linarith) hpos, mul_le_mul_of_nonneg_right hK hpos.le⟩

/-- A step (calculus of the case's functions): along B's radial path, with `dr/dτ_B = −C√(e² − f²)`
at the moment `τ*` where `r = L` and `f² = 0`, the share `f² = 1 − L/r` has the derivative `−C e/L`
there (for `e > 0`). There is no difference between inside and outside L: `r = L` is named only
because it is where `f² = 0` in the case. -/
lemma slope_at_zero (S : Setting) (e : ℝ) (he : 0 < e) (r : ℝ → ℝ) (τs φs : ℝ) (hφs : φs = 0)
    (hr : HasDerivAt r (-(S.c * √(e ^ 2 - φs))) τs) (hrZ : r τs = S.L) :
    HasDerivAt (fun τ => 1 - S.L / r τ) (-(S.c * e / S.L)) τs := by
  have hL := setting_L_pos S
  have hr0 : r τs ≠ 0 := by rw [hrZ]; exact hL.ne'
  have h := ((hr.inv hr0).const_mul S.L).const_sub 1
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)
  · rw [hφs, sub_zero, Real.sqrt_sq he.le, hrZ]
    field_simp
  · simp [div_eq_mul_inv]

/-- Instance of `time_without_bound_at_simple_zero` (`Proofs/General/Beyond.lean`): A's time along
the path, `∫ e/f² dτ_B`, has no upper bound as B's own time approaches `τ*` from below and no lower
bound as it approaches from above, at a simple zero of `f²`.

The case (Worked Example II, item II.3): B let go at rest at `4L`, its energy factor
`e_B = f(4L) = √(1 − L/(4L))` (`he`); `f²` along B's path as a function of B's own time, `φ`, with its
derivative `φ′` on `[τ₀, τ₁]` (`hd`), decreasing at a rate at most `K` there (`hs`), zero at `τ*`
(`hz`), equal to `1 − L/r` where B is in the empty part (`hφr`; B stays at `r ≥ L/4`, `hfollow`, and
the content lies inside `r_c < L/4`, `hrc`), with B's radial motion `dr/dτ_B = −C√(e_B² − f²)` at
`τ*` (`hr`) and `r(τ*) = L` (`hrZ`). There is no difference between inside and outside L: `r = L`
is named only because it is where `f² = 0` here.

Named hypotheses past the place where the clock rate reaches zero (none derived; NU-8): `hd`, `hs`,
`hφr`, `hr` carry HC (C's description continued below `r = L`), HP (B's path a straightest path of
it, on both sides of `Z`), HZ, HB (B a probe) and HX (A5:3); `hfollow` and `hrc` carry `r_c < L/4`;
`hz` and `hrZ` (B reaches `Z` at the finite own time `τ*`) carry item II.2, on HC and HP. The Lean
does not compute `φ` from B's path `r = 4L·cos²χ` (items I.5 and II.2): `φ`'s derivative, its
decrease at a rate at most `K` and its zero at `τ*` enter as the hypotheses `hd`, `hs`, `hz`; that
the case's `φ` meets them is the page's calculus (II.2, II.3), not shown here.
`he`: Document 6, 3.3 (iv) at the start, `γ = 1` at rest (DERIVED from A3.1 and A3.2 where every part
is still; here, with content that is not still, through HP and HB).

Hypotheses discharged: of the general theorem, `e > 0` (`e_B = √3/2`), `K > 0` (`hK`), the order of
`τ₀ < τ* < τ₁`, the continuity of `φ` and the linear bounds `0 < φ ≤ K(τ* − τ)` before `τ*` and
`0 < −φ ≤ K(τ − τ*)` after it (the mean value theorem on `hd`, `hs`, `hz`: a helper).

Conclusion: `d(f²)/dτ_B = −C e_B/L` at `Z` (II.3's slope, from `hr` and `hφr`: calculus of the case's
functions), and A's time has no bound at `Z`, from both sides. -/
theorem inside_time_without_bound (S : Setting) (rc : ℝ) (hrc : rc < S.L / 4)
    (e K τ₀ τs τ₁ : ℝ) (he : e = √(1 - S.L / (4 * S.L))) (hK : 0 < K) (h0 : τ₀ < τs)
    (h1 : τs < τ₁) (φ φ' r : ℝ → ℝ)
    (hd : ∀ τ ∈ Set.Icc τ₀ τ₁, HasDerivAt φ (φ' τ) τ)
    (hs : ∀ τ ∈ Set.Icc τ₀ τ₁, φ' τ < 0 ∧ -φ' τ ≤ K) (hz : φ τs = 0)
    (hfollow : ∀ τ ∈ Set.Ioo τ₀ τ₁, S.L / 4 ≤ r τ)
    (hφr : ∀ τ ∈ Set.Ioo τ₀ τ₁, rc < r τ → φ τ = 1 - S.L / r τ)
    (hr : HasDerivAt r (-(S.c * √(e ^ 2 - φ τs))) τs) (hrZ : r τs = S.L) :
    φ' τs = -(S.c * e / S.L) ∧
    Tendsto (fun τ => ∫ s in τ₀..τ, e / φ s) (𝓝[<] τs) atTop ∧
    Tendsto (fun τ => ∫ s in τ..τ₁, e / φ s) (𝓝[>] τs) atBot := by
  have he' : e = √3 / 2 := by rw [he, sqrt_three_quarters]
  have hepos : 0 < e := by rw [he']; exact div_pos sqrt3_pos two_pos
  obtain ⟨hc0, hb0, hc1, hb1⟩ := linear_bounds_of_decreasing φ φ' K τ₀ τs τ₁ hd hs hz h0 h1
  -- the slope at `Z`
  have hsl := slope_at_zero S e hepos r τs (φ τs) hz hr hrZ
  have heq : (fun τ => 1 - S.L / r τ) =ᶠ[𝓝 τs] φ := by
    filter_upwards [Ioo_mem_nhds h0 h1] with τ hτ
    exact (hφr τ hτ (lt_of_lt_of_le hrc (hfollow τ hτ))).symm
  have hφd : HasDerivAt φ (-(S.c * e / S.L)) τs := hsl.congr_of_eventuallyEq heq.symm
  refine ⟨(hd τs ⟨h0.le, h1.le⟩).unique hφd, ?_⟩
  exact time_without_bound_at_simple_zero e K τ₀ τs τ₁ hepos hK h0 h1 φ hc0 hb0 hc1 hb1

/-- Instance of `rate_sign` (`Proofs/General/Beyond.lean`), its second conjunct: for `e > 0`,
`e/F < 0` where `F < 0`.

The case (Worked Example II, item II.4): `f² = 1 − L/r` continued below `r = L` (`hFsq`, where the
content does not reach: `r > r_c`), and B's energy factor `e_B = f(4L)` (`he`). At `r = L/4`,
`f² = −3`. There is no difference between inside and outside L.

Named hypotheses past `Z` (none derived): `hFsq` below `r = L` carries HC (C's description continued
below `r = L`, whose time–time part gives `f² = 1 − L/r` there), HP and HB (B followed there), HX
(A5:3), and `r_c < L/4` (`hrc`: `r = L/4` lies in the empty part). `he`: as in
`inside_time_without_bound`.

Hypotheses discharged: `he` of the general theorem (`e_B = √3/2 > 0`) and `F < 0` (`F = −3`): the
case's arithmetic.

Conclusion: `f²(L/4) = −3`, `dt_A/dτ_B = e_B/f² < 0` there (A's time runs the other way past `Z`), and
`dτ_B/dt_A = f²/e_B = −2√3`. -/
theorem inside_backward_time (S : Setting) (rc : ℝ) (hrc : rc < S.L / 4) (Fsq : ℝ → ℝ)
    (hFsq : ∀ r, rc < r → Fsq r = 1 - S.L / r) (e : ℝ) (he : e = √(Fsq (4 * S.L))) :
    Fsq (S.L / 4) = -3 ∧ e / Fsq (S.L / 4) < 0 ∧ Fsq (S.L / 4) / e = -(2 * √3) := by
  have hL := setting_L_pos S
  have he' : e = √3 / 2 := by
    rw [he, hFsq _ (by linarith), sqrt_three_quarters]
  have hepos : 0 < e := by rw [he']; exact div_pos sqrt3_pos two_pos
  have hF : Fsq (S.L / 4) = -3 := by
    rw [hFsq _ hrc]
    field_simp
    ring
  refine ⟨hF, (rate_sign e (Fsq (S.L / 4)) hepos).2 (by rw [hF]; norm_num), ?_⟩
  rw [hF, he']
  have h3 := sqrt3_pos.ne'
  field_simp
  linear_combination sqrt3_sq

/-! ### A's time along B's path in Example II, continued with `ln|·|` (calculus of the case) -/

/-- The case's ratio `(√3 + tan χ)/(√3 − tan χ)` along B's path `r = 4L cos²χ`. A definition of
the case's function. -/
noncomputable def tanRatio (χ : ℝ) : ℝ := (√3 + tan χ) / (√3 - tan χ)

/-- The case's A's time along B's path `r = 4L cos²χ` (Worked Example I, item I.5, continued with
`ln|·|` past `Z`, D1 and T4.5): `t_A = [6√3·χ + 2√3·sin 2χ + ln|(√3 + tan χ)/(√3 − tan χ)|]·L/C`
(`Real.log` takes the logarithm of the absolute value). A definition of the case's function. -/
noncomputable def exampleTwoTime (L C χ : ℝ) : ℝ :=
  (L / C) * (6 * √3 * χ + 2 * √3 * sin (2 * χ) + Real.log (tanRatio χ))

lemma log_tanRatio_hasDerivAt {χ : ℝ} (hc : cos χ ≠ 0) (h3 : tan χ ^ 2 ≠ 3) :
    HasDerivAt (fun y => Real.log (tanRatio y)) (2 * √3 * (1 + tan χ ^ 2) / (3 - tan χ ^ 2)) χ := by
  have hT := Real.hasDerivAt_tan hc
  have h1c : 1 / cos χ ^ 2 = 1 + tan χ ^ 2 := by
    rw [← Real.inv_one_add_tan_sq hc, one_div, inv_inv]
  have hm : √3 - tan χ ≠ 0 := by
    intro h
    apply h3
    have : tan χ = √3 := by linarith
    rw [this, sqrt3_sq]
  have hp : √3 + tan χ ≠ 0 := by
    intro h
    apply h3
    have : tan χ = -√3 := by linarith
    rw [this, neg_sq, sqrt3_sq]
  have hg : HasDerivAt tanRatio
      (((0 + 1 / cos χ ^ 2) * (√3 - tan χ) - (√3 + tan χ) * (0 - 1 / cos χ ^ 2)) /
        (√3 - tan χ) ^ 2) χ :=
    ((hasDerivAt_const χ √3).add hT).div ((hasDerivAt_const χ √3).sub hT) hm
  have hne : tanRatio χ ≠ 0 := div_ne_zero hp hm
  have hl := hg.log hne
  refine hl.congr_deriv ?_
  rw [h1c]
  unfold tanRatio
  have key : (3 : ℝ) - tan χ ^ 2 = (√3 - tan χ) * (√3 + tan χ) := by
    have := sqrt3_sq
    ring_nf
    linarith
  rw [key]
  field_simp
  ring

/-- A step (calculus of the case's function): `dt_A/dχ = (L/C)·32√3/((1 + tan²χ)(3 − tan²χ))`
wherever `cos χ ≠ 0` and `tan²χ ≠ 3`. -/
lemma exampleTwoTime_hasDerivAt (L C : ℝ) {χ : ℝ} (hc : cos χ ≠ 0) (h3 : tan χ ^ 2 ≠ 3) :
    HasDerivAt (exampleTwoTime L C)
      ((L / C) * (32 * √3 / ((1 + tan χ ^ 2) * (3 - tan χ ^ 2)))) χ := by
  have h6 : HasDerivAt (fun y : ℝ => 6 * √3 * y) (6 * √3 * 1) χ := (hasDerivAt_id χ).const_mul _
  have hs : HasDerivAt (fun y : ℝ => 2 * √3 * sin (2 * y)) (2 * √3 * (cos (2 * χ) * (2 * 1))) χ :=
    ((Real.hasDerivAt_sin (2 * χ)).comp χ ((hasDerivAt_id χ).const_mul 2)).const_mul _
  have hl := log_tanRatio_hasDerivAt hc h3
  have hsum := ((h6.add hs).add hl).const_mul (L / C)
  refine hsum.congr_deriv ?_
  have hc2 : cos χ ^ 2 = (1 + tan χ ^ 2)⁻¹ := (Real.inv_one_add_tan_sq hc).symm
  have h1 : 1 + tan χ ^ 2 ≠ 0 := by positivity
  have h3' : 3 - tan χ ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm h3)
  rw [Real.cos_two_mul, hc2]
  field_simp
  ring

lemma pi_div_three_pos : 0 < π / 3 := by positivity

lemma tan_facts_before {χ : ℝ} (h0 : 0 ≤ χ) (h1 : χ < π / 3) :
    0 < cos χ ∧ 0 ≤ tan χ ∧ tan χ < √3 := by
  have hpi := Real.pi_pos
  have hc : 0 < cos χ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine ⟨hc, ?_, ?_⟩
  · rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)) hc.le
  · rw [← Real.tan_pi_div_three]
    exact Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h1

lemma tan_facts_after {χ : ℝ} (h0 : π / 3 < χ) (h1 : χ < π / 2) :
    0 < cos χ ∧ √3 < tan χ := by
  have hpi := Real.pi_pos
  have hc : 0 < cos χ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine ⟨hc, ?_⟩
  rw [← Real.tan_pi_div_three]
  exact Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h0

lemma sq_lt_three {T : ℝ} (h0 : 0 ≤ T) (h1 : T < √3) : T ^ 2 < 3 := by
  have := sqrt3_sq
  nlinarith

lemma three_lt_sq {T : ℝ} (h1 : √3 < T) : 3 < T ^ 2 := by
  have := sqrt3_sq
  have := sqrt3_pos
  nlinarith

/-- The end of the followed part: `b = arccos(1/4)`, where `r = 4L cos²χ = L/4`; `π/3 < b < π/2`. -/
lemma arccos_quarter_facts : π / 3 < Real.arccos (1 / 4) ∧ Real.arccos (1 / 4) < π / 2 := by
  refine ⟨?_, Real.arccos_lt_pi_div_two.2 (by norm_num)⟩
  have h := Real.arccos_lt_arccos (x := 1 / 4) (y := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have e : Real.arccos (1 / 2) = π / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  linarith

lemma exampleTwoTime_cont_before (L C : ℝ) :
    ContinuousOn (exampleTwoTime L C) (Set.Ico 0 (π / 3)) := by
  intro χ hχ
  obtain ⟨hc, hT0, hT1⟩ := tan_facts_before hχ.1 hχ.2
  exact (exampleTwoTime_hasDerivAt L C hc.ne' (sq_lt_three hT0 hT1).ne).continuousAt.continuousWithinAt

lemma exampleTwoTime_cont_after (L C : ℝ) :
    ContinuousOn (exampleTwoTime L C) (Set.Ioc (π / 3) (Real.arccos (1 / 4))) := by
  intro χ hχ
  obtain ⟨hc, hT⟩ := tan_facts_after hχ.1 (lt_of_le_of_lt hχ.2 arccos_quarter_facts.2)
  exact (exampleTwoTime_hasDerivAt L C hc.ne' (three_lt_sq hT).ne').continuousAt.continuousWithinAt

lemma exampleTwoTime_mono_before (L C : ℝ) (hk : 0 < L / C) :
    StrictMonoOn (exampleTwoTime L C) (Set.Ico 0 (π / 3)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (exampleTwoTime_cont_before L C) ?_
  intro χ hχ
  rw [interior_Ico] at hχ
  obtain ⟨hc, hT0, hT1⟩ := tan_facts_before hχ.1.le hχ.2
  have h3 := sq_lt_three hT0 hT1
  rw [(exampleTwoTime_hasDerivAt L C hc.ne' h3.ne).deriv]
  have := sqrt3_pos
  have h4 : 0 < 3 - tan χ ^ 2 := by linarith
  positivity

lemma exampleTwoTime_anti_after (L C : ℝ) (hk : 0 < L / C) :
    StrictAntiOn (exampleTwoTime L C) (Set.Ioc (π / 3) (Real.arccos (1 / 4))) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) (exampleTwoTime_cont_after L C) ?_
  intro χ hχ
  rw [interior_Ioc] at hχ
  obtain ⟨hc, hT⟩ := tan_facts_after hχ.1 (lt_trans hχ.2 arccos_quarter_facts.2)
  have h3 := three_lt_sq hT
  rw [(exampleTwoTime_hasDerivAt L C hc.ne' h3.ne').deriv]
  have := sqrt3_pos
  have h4 : 3 - tan χ ^ 2 < 0 := by linarith
  have h5 : 0 < 1 + tan χ ^ 2 := by positivity
  have h6 : (1 + tan χ ^ 2) * (3 - tan χ ^ 2) < 0 := mul_neg_of_pos_of_neg h5 h4
  have h7 : 32 * √3 / ((1 + tan χ ^ 2) * (3 - tan χ ^ 2)) < 0 :=
    div_neg_of_pos_of_neg (by positivity) h6
  exact mul_neg_of_pos_of_neg hk h7

lemma tan_tendsto_pi_div_three : Tendsto tan (𝓝 (π / 3)) (𝓝 √3) := by
  have hc : cos (π / 3) ≠ 0 := by rw [Real.cos_pi_div_three]; norm_num
  have := (Real.continuousAt_tan.2 hc).tendsto
  rwa [Real.tan_pi_div_three] at this

lemma smooth_part_tendsto (l : Filter ℝ) (hl : l ≤ 𝓝 (π / 3)) :
    Tendsto (fun χ => 6 * √3 * χ + 2 * √3 * sin (2 * χ)) l
      (𝓝 (6 * √3 * (π / 3) + 2 * √3 * sin (2 * (π / 3)))) := by
  have hc : Continuous (fun χ : ℝ => 6 * √3 * χ + 2 * √3 * sin (2 * χ)) := by fun_prop
  exact (hc.tendsto (π / 3)).mono_left hl

lemma exampleTwoTime_tendsto_before (L C : ℝ) (hk : 0 < L / C) :
    Tendsto (exampleTwoTime L C) (𝓝[<] (π / 3)) atTop := by
  have htan := tan_tendsto_pi_div_three.mono_left (nhdsWithin_le_nhds (s := Set.Iio (π / 3)))
  have hev : ∀ᶠ χ in 𝓝[<] (π / 3), χ ∈ Set.Ioo 0 (π / 3) := Ioo_mem_nhdsLT pi_div_three_pos
  have hd : Tendsto (fun χ => √3 - tan χ) (𝓝[<] (π / 3)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (tendsto_const_nhds (x := √3)).sub htan
      rwa [sub_self] at this
    · filter_upwards [hev] with χ hχ
      exact sub_pos.2 (tan_facts_before hχ.1.le hχ.2).2.2
  have hinv := tendsto_inv_nhdsGT_zero.comp hd
  have hnum : Tendsto (fun χ => √3 + tan χ) (𝓝[<] (π / 3)) (𝓝 (√3 + √3)) :=
    tendsto_const_nhds.add htan
  have hg : Tendsto tanRatio (𝓝[<] (π / 3)) atTop := by
    have := Tendsto.pos_mul_atTop (by linarith [sqrt3_pos]) hnum hinv
    refine this.congr fun χ => ?_
    simp [tanRatio, div_eq_mul_inv]
  have hlog := Real.tendsto_log_atTop.comp hg
  have hsum := Tendsto.add_atTop (smooth_part_tendsto _ nhdsWithin_le_nhds) hlog
  exact Tendsto.const_mul_atTop hk hsum

lemma exampleTwoTime_tendsto_after (L C : ℝ) (hk : 0 < L / C) :
    Tendsto (exampleTwoTime L C) (𝓝[>] (π / 3)) atTop := by
  have htan := tan_tendsto_pi_div_three.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (π / 3)))
  have hpi := Real.pi_pos
  have hev : ∀ᶠ χ in 𝓝[>] (π / 3), χ ∈ Set.Ioo (π / 3) (π / 2) :=
    Ioo_mem_nhdsGT (by linarith)
  have hd : Tendsto (fun χ => tan χ - √3) (𝓝[>] (π / 3)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := htan.sub (tendsto_const_nhds (x := √3))
      rwa [sub_self] at this
    · filter_upwards [hev] with χ hχ
      exact sub_pos.2 (tan_facts_after hχ.1 hχ.2).2
  have hinv := tendsto_inv_nhdsGT_zero.comp hd
  have hnum : Tendsto (fun χ => √3 + tan χ) (𝓝[>] (π / 3)) (𝓝 (√3 + √3)) :=
    tendsto_const_nhds.add htan
  have hg : Tendsto (fun χ => (√3 + tan χ) * (tan χ - √3)⁻¹) (𝓝[>] (π / 3)) atTop :=
    Tendsto.pos_mul_atTop (by linarith [sqrt3_pos]) hnum hinv
  have hlog : Tendsto (fun χ => Real.log (tanRatio χ)) (𝓝[>] (π / 3)) atTop := by
    refine (Real.tendsto_log_atTop.comp hg).congr fun χ => ?_
    simp only [Function.comp, tanRatio]
    rw [show √3 - tan χ = -(tan χ - √3) by ring, div_neg, Real.log_neg_eq_log, div_eq_mul_inv]
  have hsum := Tendsto.add_atTop (smooth_part_tendsto _ nhdsWithin_le_nhds) hlog
  exact Tendsto.const_mul_atTop hk hsum

/-- A step (the case's arithmetic): on the followed part `χ ∈ [0, arccos(1/4)]`, B's area radius
`r = 4L cos²χ` is at least `L/4`, so it lies beyond the content (`r_c < L/4`). -/
lemma followed_part_beyond_content (S : Setting) (rc : ℝ) (hrc : rc < S.L / 4) {χ : ℝ}
    (hχ : χ ∈ Set.Icc 0 (Real.arccos (1 / 4))) : rc < 4 * S.L * cos χ ^ 2 := by
  have hL := setting_L_pos S
  have hb := arccos_quarter_facts
  have hpi := Real.pi_pos
  have hcos : 1 / 4 ≤ cos χ := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi hχ.1 (Real.arccos_le_pi (1 / 4)) hχ.2
    rwa [Real.cos_arccos (by norm_num) (by norm_num)] at this
  have : 1 / 16 ≤ cos χ ^ 2 := by nlinarith
  nlinarith

/-- Instance of `two_places_one_value` (`Proofs/General/Beyond.lean`): for `t` continuous and strictly
increasing on `[a, c)` with no upper bound at `c` from below, and continuous and strictly decreasing
on `(c, b]` with no upper bound at `c` from above, every value `y ≥ max(t(a), t(b))` is taken at
exactly one place on each side of `c`, every `y` with `min ≤ y < max` at exactly one place, and no
`y < min`.

The case (Worked Example II, item II.5): B's path `r = 4L cos²χ` from `4L` (`χ = 0`) through `Z`
(`χ = π/3`, `r = L`) to `L/4` (`χ = arccos(1/4)`); A's time along it, continued past `Z` with
`ln|·|` (D1, T4.5), is the case's function `exampleTwoTime` (`ht`, on the followed part away from
`Z`, where B is beyond the content). There is no difference between inside and outside L: `r = L` is
named only because it is where `f² = 0` here.

Named hypotheses past the place where the clock rate reaches zero (none derived; NU-8): `ht` carries
HC (C's description continued below `r = L`), HP (B's path, its straightest path, on both sides of
`Z`), HZ (A's time a function of the place on each side), HV (the family moves inward across `Z`), HB
(B a probe), HX (A5:3), and the continuation of A's time past `Z` with `ln|·|` (T4.5: its additive
constant is fixed by no reading); `hrc` carries `r_c < L/4`.

Hypotheses discharged: `a < c < b` (`0 < π/3 < arccos(1/4)`); continuity, strict increase and no
upper bound at `π/3` from below; continuity, strict decrease and no upper bound at `π/3` from above:
calculus of the case's function (`dt_A/dχ = (L/C)·32√3/((1 + tan²χ)(3 − tan²χ))`, positive before
`Z` and negative past it), carried to `t` by `ht` (B beyond the content on the followed part, from
`hrc`).

Conclusion: `t_A(4L) = 0`, and the three statements of `two_places_one_value` for B's path: at every
value of A's time at least `t_A(L/4)`, a place of B on each side of `Z`; between `0` and `t_A(L/4)`,
one place; below `0`, none. -/
theorem inside_two_places (S : Setting) (rc : ℝ) (hrc : rc < S.L / 4) (t : ℝ → ℝ)
    (ht : ∀ χ ∈ Set.Icc 0 (Real.arccos (1 / 4)), χ ≠ π / 3 → rc < 4 * S.L * cos χ ^ 2 →
      t χ = exampleTwoTime S.L S.c χ) :
    t 0 = 0 ∧
    (∀ y, max (t 0) (t (Real.arccos (1 / 4))) ≤ y →
      (∃! x, x ∈ Set.Ico 0 (π / 3) ∧ t x = y) ∧
        (∃! x, x ∈ Set.Ioc (π / 3) (Real.arccos (1 / 4)) ∧ t x = y)) ∧
    (∀ y, min (t 0) (t (Real.arccos (1 / 4))) ≤ y → y < max (t 0) (t (Real.arccos (1 / 4))) →
      ∃! x, x ∈ Set.Ico 0 (π / 3) ∪ Set.Ioc (π / 3) (Real.arccos (1 / 4)) ∧ t x = y) ∧
    (∀ y, y < min (t 0) (t (Real.arccos (1 / 4))) →
      ∀ x ∈ Set.Ico 0 (π / 3) ∪ Set.Ioc (π / 3) (Real.arccos (1 / 4)), t x ≠ y) := by
  have hL := setting_L_pos S
  have hk : 0 < S.L / S.c := div_pos hL S.hc
  have hb := arccos_quarter_facts
  have hpi := Real.pi_pos
  have eq1 : Set.EqOn (exampleTwoTime S.L S.c) t (Set.Ico 0 (π / 3)) := fun χ hχ =>
    (ht χ ⟨hχ.1, by linarith [hχ.2, hb.1]⟩ (ne_of_lt hχ.2)
      (followed_part_beyond_content S rc hrc ⟨hχ.1, by linarith [hχ.2, hb.1]⟩)).symm
  have eq2 : Set.EqOn (exampleTwoTime S.L S.c) t (Set.Ioc (π / 3) (Real.arccos (1 / 4))) :=
    fun χ hχ => (ht χ ⟨by linarith [hχ.1], hχ.2⟩ (ne_of_gt hχ.1)
      (followed_part_beyond_content S rc hrc ⟨by linarith [hχ.1], hχ.2⟩)).symm
  have hl1 : Tendsto t (𝓝[<] (π / 3)) atTop := by
    refine (exampleTwoTime_tendsto_before S.L S.c hk).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT pi_div_three_pos] with χ hχ
    exact eq1 ⟨hχ.1.le, hχ.2⟩
  have hl2 : Tendsto t (𝓝[>] (π / 3)) atTop := by
    refine (exampleTwoTime_tendsto_after S.L S.c hk).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hb.1] with χ hχ
    exact eq2 ⟨hχ.1, hχ.2.le⟩
  have h0 : t 0 = 0 := by
    rw [← eq1 ⟨le_rfl, pi_div_three_pos⟩]
    simp [exampleTwoTime, tanRatio, sqrt3_pos.ne']
  refine ⟨h0, two_places_one_value pi_div_three_pos hb.1
    ((exampleTwoTime_cont_before S.L S.c).congr eq1.symm)
    ((exampleTwoTime_mono_before S.L S.c hk).congr eq1) hl1
    ((exampleTwoTime_cont_after S.L S.c).congr eq2.symm)
    ((exampleTwoTime_anti_after S.L S.c hk).congr eq2) hl2⟩

/-- Instance of `nothing_moves_against_body` (`Proofs/General/Beyond.lean`): where the family moves
faster than `C` relative to where a platform would be (`‖V‖ > C`), every body and every quantum
(`‖w‖ ≤ C` relative to the family's member at its place) has `⟪V, V + w⟫ ≥ ‖V‖(‖V‖ − C) > 0`.

The case (Worked Example II, item II.9): the family's velocity at `r = L/4`, `‖V‖ = C√(L/r)`
(`hV`); a body or quantum `w` with `‖w‖ ≤ C` (`hw`: special relativity at a place, L2, IMPORT
reduced). There is no difference between inside and outside L.

Named hypotheses past the place where the clock rate reaches zero (none derived; NU-8): `hV` carries
HC (C's description continued below `r = L`, with `V = −C√(L/r)`) and HV (the family moves inward
across `Z`). HP is not used (CHECK-BEYOND C5).

Hypotheses discharged: `C > 0` (`S.hc`), `‖V‖ > C` (`‖V‖ = 2C` at `r = L/4`): the case's arithmetic.

Conclusion: `‖V‖ = 2C` and `⟪V, V + w⟫ ≥ 2C² > 0`: nothing moves against the family there. -/
theorem inside_nothing_leaves {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Setting) (V w : E) (hV : ‖V‖ = S.c * √(S.L / (S.L / 4))) (hw : ‖w‖ ≤ S.c) :
    ‖V‖ = 2 * S.c ∧ 2 * S.c ^ 2 ≤ inner ℝ V (V + w) ∧ 0 < inner ℝ V (V + w) := by
  have hL := setting_L_pos S
  have hc := S.hc
  have h4 : S.L / (S.L / 4) = 2 ^ 2 := by field_simp; norm_num
  have hV2 : ‖V‖ = 2 * S.c := by
    rw [hV, h4, Real.sqrt_sq (by norm_num)]
    ring
  have h := nothing_moves_against_body S.c hc V w (by rw [hV2]; linarith) hw
  refine ⟨hV2, ?_, h.2⟩
  have e : ‖V‖ * (‖V‖ - S.c) = 2 * S.c ^ 2 := by rw [hV2]; ring
  rw [← e]
  exact h.1

/-- Instance of `residue_same_every_path` (`Proofs/General/Beyond.lean`): for `C ≠ 0`, `e_C ≠ 0`,
`λ ≠ 0` and every `b ≠ 0`, `(e_C·b/C²)/(e_C²·λ·b) = 1/(C²e_Cλ)`, the same for every path.

The case (Worked Example II, item II.6): the family let go at rest at infinite distance, `e_C = 1`
(DEFINITION of the family); at `Z` (`r = L`), `F = 1 − L/r` has `dF = (L/r²)dr` and
`σ(V, ·) = −C√(L/r)·dr`, so `dF = λ·σ(V, ·)` with `λ = (L/L²)/(−C√(L/L))` (`hlam`).
There is no difference between inside and outside L: `r = L` is named only because it is where
`f² = 0` here.

Named hypotheses past the place where the clock rate reaches zero (none derived; NU-8): `hlam`
carries HC (C's description, its `σ` and `V`, at and below `r = L`) and HZ.

Hypotheses discharged: `C ≠ 0` (`S.hc`), `e_C = 1 ≠ 0`, `λ ≠ 0` (`λ = −1/(CL)`), `b ≠ 0`
(`hb`): the case's arithmetic.

Conclusion: `λ = −1/(CL)` and, for every path through `Z` (every `b ≠ 0`), the residue of A's time
is `−L/C`, the same for every path. -/
theorem inside_residue (S : Setting) (lam : ℝ)
    (hlam : lam = (S.L / S.L ^ 2) / (-(S.c * √(S.L / S.L)))) :
    lam = -(1 / (S.c * S.L)) ∧
      ∀ b : ℝ, b ≠ 0 → (1 * b / S.c ^ 2) / (1 ^ 2 * lam * b) = -(S.L / S.c) := by
  have hL := setting_L_pos S
  have hc := S.hc
  have hlam' : lam = -(1 / (S.c * S.L)) := by
    rw [hlam, div_self hL.ne', Real.sqrt_one]
    field_simp
  refine ⟨hlam', fun b hb => ?_⟩
  have hl0 : lam ≠ 0 := by rw [hlam']; exact neg_ne_zero.2 (by positivity)
  rw [residue_same_every_path S.c 1 lam b hc.ne' one_ne_zero hl0 hb, hlam']
  field_simp

end Proofs.Instances.BeyondExamples

/-! ## The axioms of every theorem -/

#print axioms Proofs.Instances.BeyondExamples.shell_A_no_own_surface
#print axioms Proofs.Instances.BeyondExamples.shell_P_own_surface
#print axioms Proofs.Instances.BeyondExamples.shell_forward_time
#print axioms Proofs.Instances.BeyondExamples.inside_A_own_surface
#print axioms Proofs.Instances.BeyondExamples.inside_A_own_surface_no_past_Z
#print axioms Proofs.Instances.BeyondExamples.inside_time_without_bound
#print axioms Proofs.Instances.BeyondExamples.inside_backward_time
#print axioms Proofs.Instances.BeyondExamples.inside_two_places
#print axioms Proofs.Instances.BeyondExamples.inside_nothing_leaves
#print axioms Proofs.Instances.BeyondExamples.inside_residue
