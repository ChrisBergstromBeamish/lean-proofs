import Mathlib
import Proofs.BianchiGeneral
import Proofs.Math.B10_LevelSet

/-!
# General/Beyond: the general statements of the calculation through intermediate observers

Module `Proofs.General.Beyond` (the document "Beyond an Observer's Causal Boundary: the Calculation
Through Intermediate Observers", folder `doc10`; 4 December 2026). Imports Mathlib and
`Proofs.BianchiGeneral`, one of the general files (B8 uses its `IsC3MetricOn`, `christoffel`, `pd`),
and, since LEAN-W5 (4 December 2026), the file of pure mathematics `Proofs.Math.B10_LevelSet` (B10;
proved by Codex from statements frozen by the controller, `reviews\MATH_FOR_CODEX_1.md`, section 4;
verified by the controller). No existing file is changed.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The derivation: `GR-Dec 3\doc10\derive\BEYOND_GENERAL.md`, section 14, as corrected by its
independent check `GR-Dec 3\reviews\CHECK-BEYOND.md` (C3: B6 for a tree of paths; C5: B3 for every
body, HP not used; C6: T4.4's places at one value; C17: B9 and B10 added). The deriver's scratch
`doc10\derive\scripts\BeyondScratch.lean` and the checker's `reviews\check_beyond_scripts\
CheckBeyondScratch.lean` are kept word for word where they are used. The names are those of
`doc10\stubs_add.json`.

## What each statement is

Each statement is mathematics, for every value, every space and every function; none names a body,
a place, a shape or `L`, and there is no difference between inside and outside `L`: `Z` is named
only as the set where `f² = 0`. The physics is in their reading, in the derivation, with the
hypotheses past `Z`, none derived (each part of NU-8), named here, each with its label, so that no
reading of these statements carries one silently (`D` is a region of places and moments with places
on both sides of `Z`):

* HC (HYPOTHESIS, NU-8): C's description `−C²dT² + σ(dx − V dT, dx − V dT)`, with `σ` positive
  definite and `σ`, `V` twice continuously differentiable (B10 needs two as well, not three:
  `MATH_FOR_CODEX_1.md`, section 9, item 3, written so by LEAN-W5;
  `energy_factor_constant_straightest` asks three, through `IsC3MetricOn`) and independent of `T`,
  continues through `Z` on `D` (not derived past `Z`);
* HP (HYPOTHESIS, NU-8): free bodies and light follow the straightest paths of that description
  (DERIVED where observers can be on platforms in the class of Document 6, 3.5 (ii); not derived
  past `Z`; an arrangement that has a `Z` is not in that class, and on its side of the platforms HP
  is a hypothesis too, Document 5's placeholder A5:10);
* HZ (HYPOTHESIS past `Z`; on the side of the platforms, the class of Document 6, 3.4 (ii)): no term
  joins A's time and a place on `D` (`ξ_A♭ ∧ dξ_A♭ = 0`);
* HV (HYPOTHESIS): the family moves across `Z`;
* HB (HYPOTHESIS, CHECK-BEYOND C11): the body or quantum is a probe: its own amount does not change
  the clock rates, the rulers or the family's description (for a body whose own amount changes
  them, Document 5's placeholders A5:10 and A5:12);
* HM (HYPOTHESIS, Document 5's placeholder A5:1): A3.4 read at the moments of C's account;
* HX (HYPOTHESIS, Document 5's placeholder A5:3): where the content of the arrangement moves, the
  clock rates and the rulers outside it do not change in A's time, so that A's time translation
  `ξ_A` exists there (part of HC's independence of `T`; the pages name it for their second worked
  example);
* D1 (DEFINITION, a choice stated): A's time continued past `Z` with a real additive constant, which
  no reading fixes; B4 and B6 are read with it, and with the analytic continuation A's time is
  complex past `Z` and B4 does not apply (CHECK-BEYOND C6).

## The claims proved here

* **`platform_time_rate`** (B1, T4.1): `Td + s/(C²F) = (F·Td + s/C²)/F`: the platforms' time of the
  split runs at `ẽ/F`.
* **`rate_sign`** (B2, T4.2): for `e > 0`, `e/F` has the sign of `F`.
* **`nothing_moves_against_body`**, **`nothing_moves_against`** (B3, T4.6 (b) with C5): where the
  family moves faster than `C` relative to where a platform would be, every body and every quantum
  (every `w` with `‖w‖ ≤ C`; light: `C·m`, `‖m‖ = 1`) has a positive component along `V`.
* **`value_taken_before`**, **`value_taken_after`**, **`two_places_one_value`** (B4, T4.4 with C6).
* **`time_without_bound_before`**, **`time_without_bound_after`**,
  **`time_without_bound_at_simple_zero`** (B5, T1.3 (ii), T4.3).
* **`family_description_det`** (B7, T2.2).
* **`residue_same_every_path`** (B9, CHECK-BEYOND 4.4).
* **`residue_same_along_zero_set`** (B10, CHECK-BEYOND 4.4; LEAN-W5): with HZ on `D = I × U` and
  `σ`, `V` twice continuously differentiable, on each preconnected piece of the zero set of the
  family's share `F` where `dF ≠ 0`, `dF = λ·σ(V, ·)` with one number `λ ≠ 0`, and along every path
  crossing it the residue of A's time is `1/(C²e_Cλ)`, the same number at every place of the piece
  and for every path; with the definitions `familyMetric`, `familyShare`, `familyForm`.
* **`signed_crossings`** (B6, T3.4 as corrected by C3), with the signed numbers of places per path
  **`signed_count_rising`**, **`signed_count_falling`**, **`signed_count_crossing`**: for a finite
  tree of paths joined at events, the total over a level of A's continued time, each place taken
  with its path's quantity times the sign of `dt/dτ` there, is
  `Q_start·1[y > t(start)] − Σ_j Q_j·1[y > t(end_j)]` over the ends of the followed paths.
* **`energy_factor_constant_straightest`** (B8, T3.2 (i), Noether's statement), with the rate
  **`energy_factor_rate_zero`**: along every straightest path of a metric whose components do not
  depend on the time coordinate, `g(∂_T, U)` is the same at every point; with the hypotheses its
  proof uses (one derivative of `g_{0ν}` and `g` invertible at the points of the path, so that HC
  with two derivatives is carried), **`energy_factor_constant_of_differentiable`** (REV-14, R14-44).

## What this module does not show (stopped, with what blocks each)

* **B10 `residue_same_along_zero_set`** (CHECK-BEYOND 4.4): stopped by LEAN-W2, written by LEAN-W5
  with the lemmas of `Proofs/Math/B10_LevelSet.lean` (no Hadamard's lemma; two derivatives, not
  three). LEAN-W2's record of what blocked it then: it is a statement on
  differential forms (`ξ♭ ∧ dξ♭ = 0` with `σ`, `V` three times continuously differentiable gives
  `dF = λ·σ(V, ·)` on `Z` with `dλ ∧ β = 0` along each connected piece where `dF ≠ 0`). It needs the
  wedge product of one-forms (the Lean library has the exterior derivative, `extDeriv`, with
  `extDeriv_extDeriv`, but no wedge product of differential forms), Hadamard's lemma
  (`dF = λβ + Fμ` with `μ` smooth near `Z`) and the constancy of a function along a connected piece
  of a level set where its derivative along the piece is zero; none was written in this run.

Which of Einstein's objects they test: none. The premises of general relativity they touch, as
premises (IMPORT, comparison side; the document's E2 and E3): one causal boundary for every
observer, which general relativity places where the clock rate of its solution reaches zero (here
`Z`, which is not called a causal boundary: a place fixed by a clock rate reaching zero is the same
for every observer whose clock rate is finite and not zero, Document 6, 3.6 (a)); and one description
laid over both sides of it, the momentum of a body passing it described in that one description.
Past `Z` these statements are read in the description of a family of observers in free motion; that
it continues past `Z` and carries the paths there is the named pair HC and HP, which is that
premise's form here: every reading past `Z` carries them, and the burden is on them (derivation,
section 9 (b); CHECK-BEYOND, section 8).
-/

open Filter Topology Matrix
open Proofs.KnownFalse Proofs.BianchiGeneral

namespace Proofs.General.Beyond

/-- **B1 (T4.1). The rate of the platforms' time along any path.** For every `C ≠ 0`, every value
`F ≠ 0` of the family's share, every rate `Td` of the family's time and every value
`s = σ(V, ẋ)`: `Td + s/(C²F) = ẽ/F` with `ẽ = F·Td + s/C²`. Premise of general relativity touched
(E3): past `Z` the rate is read in C's description (HC, HZ), not derived there. Mathematics (the
split of the step, `faller_split`, read at a place). Class: every value. -/
theorem platform_time_rate (C F Td s : ℝ) (hC : C ≠ 0) (hF : F ≠ 0) :
    Td + s / (C ^ 2 * F) = (F * Td + s / C ^ 2) / F := by
  field_simp

/-- **B2 (T4.2). The sign of the rate.** For `e > 0`, `e/F` has the sign of `F`: forward in A's
time where `F > 0`, backward where `F < 0`. Its reading (`e = e_B > 0`, the same along B's path)
rests on HC, HP and HB. Premise of general relativity touched (E3): A's time continued past `Z` in
one description; on HC, HP and HB it runs the other way there. Mathematics. Class: every value. -/
theorem rate_sign (e F : ℝ) (he : 0 < e) :
    (0 < F → 0 < e / F) ∧ (F < 0 → e / F < 0) :=
  ⟨fun h => div_pos he h, fun h => div_neg_of_pos_of_neg he h⟩

/-- **B3 (T4.6 (b), with CHECK-BEYOND C5): nothing moves against the family, a body included.**
For every real inner-product space of places, every `C > 0`, every `V` with `‖V‖ > C` (the family
moving faster than `C` relative to where a platform would be) and every `w` with `‖w‖ ≤ C` (a body
or a quantum relative to the family's member at its place: special relativity at a place, L2,
IMPORT reduced): `⟪V, V + w⟫ ≥ ‖V‖(‖V‖ − C) > 0`. The premises of this "cannot": HC and HV (not
derived past `Z`) and L2; HP is not used. Premise of general relativity touched (E2, E3): HC is
the description of the region past `Z` continued there, the kind of premise general relativity
supplies; without HC nothing past `Z` is derived, and no "cannot". Mathematics. Class: every
space, every `V`, every `w`. -/
theorem nothing_moves_against_body {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : ℝ) (hC : 0 < C) (V w : E) (hV : C < ‖V‖) (hw : ‖w‖ ≤ C) :
    ‖V‖ * (‖V‖ - C) ≤ inner ℝ V (V + w) ∧ 0 < inner ℝ V (V + w) := by
  have h1 : inner ℝ V (V + w) = ‖V‖ ^ 2 + inner ℝ V w := by
    rw [inner_add_right, real_inner_self_eq_norm_sq]
  have h2 : -(‖V‖ * ‖w‖) ≤ inner ℝ V w := by
    have := abs_real_inner_le_norm V w
    linarith [neg_abs_le (inner ℝ V w)]
  have hVpos : 0 < ‖V‖ := lt_trans hC hV
  have h3 : ‖V‖ * ‖w‖ ≤ ‖V‖ * C := mul_le_mul_of_nonneg_left hw hVpos.le
  have h4 : ‖V‖ * (‖V‖ - C) ≤ inner ℝ V (V + w) := by
    rw [h1]; nlinarith
  refine ⟨h4, lt_of_lt_of_le ?_ h4⟩
  nlinarith

/-- **B3 (T4.6 (b)), for light.** Every velocity `V + C·m` with `‖m‖ = 1` has a positive component
along `V`: the instance `w = C·m` of `nothing_moves_against_body`. Its premises are those of
`nothing_moves_against_body`. Mathematics. -/
theorem nothing_moves_against {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : ℝ) (hC : 0 < C) (V m : E) (hV : C < ‖V‖) (hm : ‖m‖ = 1) :
    ‖V‖ * (‖V‖ - C) ≤ inner ℝ V (V + C • m) ∧ 0 < inner ℝ V (V + C • m) := by
  refine nothing_moves_against_body C hC V (C • m) hV ?_
  rw [norm_smul, hm, mul_one, Real.norm_eq_abs, abs_of_pos hC]

/-- **B4 (T4.4), one side, before.** If `t` is continuous on `[x₁, c)`, `t x₁ < y`, and `t` has no
upper bound as `x → c` from below, then `y` is taken on `[x₁, c)`. Mathematics (the intermediate
value theorem). -/
theorem value_taken_before {t : ℝ → ℝ} {x₁ c y : ℝ} (hx : x₁ < c)
    (hcont : ContinuousOn t (Set.Ico x₁ c)) (hy : t x₁ < y)
    (hlim : Filter.Tendsto t (nhdsWithin c (Set.Iio c)) Filter.atTop) :
    ∃ x ∈ Set.Ico x₁ c, t x = y := by
  have hev : ∀ᶠ x in nhdsWithin c (Set.Iio c), (y < t x ∧ x ∈ Set.Ioo x₁ c) :=
    (hlim.eventually (Filter.eventually_gt_atTop y)).and (Ioo_mem_nhdsLT hx)
  obtain ⟨x₂, hx₂y, hx₂, hx₂c⟩ := hev.exists
  have hsub : Set.Icc x₁ x₂ ⊆ Set.Ico x₁ c := fun z hz => ⟨hz.1, lt_of_le_of_lt hz.2 hx₂c⟩
  have hivt := intermediate_value_Icc hx₂.le (hcont.mono hsub)
  obtain ⟨x, hxI, hxv⟩ := hivt ⟨hy.le, hx₂y.le⟩
  exact ⟨x, hsub hxI, hxv⟩

/-- **B4 (T4.4), one side, after.** If `t` is continuous on `(c, x₁]`, `t x₁ < y`, and `t` has no
upper bound as `x → c` from above, then `y` is taken on `(c, x₁]`. Mathematics. -/
theorem value_taken_after {t : ℝ → ℝ} {c x₁ y : ℝ} (hx : c < x₁)
    (hcont : ContinuousOn t (Set.Ioc c x₁)) (hy : t x₁ < y)
    (hlim : Filter.Tendsto t (nhdsWithin c (Set.Ioi c)) Filter.atTop) :
    ∃ x ∈ Set.Ioc c x₁, t x = y := by
  have hev : ∀ᶠ x in nhdsWithin c (Set.Ioi c), (y < t x ∧ x ∈ Set.Ioo c x₁) :=
    (hlim.eventually (Filter.eventually_gt_atTop y)).and (Ioo_mem_nhdsGT hx)
  obtain ⟨x₂, hx₂y, hx₂, hx₂c⟩ := hev.exists
  have hsub : Set.Icc x₂ x₁ ⊆ Set.Ioc c x₁ := fun z hz => ⟨lt_of_lt_of_le hx₂ hz.1, hz.2⟩
  have hivt := intermediate_value_Icc' hx₂c.le (hcont.mono hsub)
  obtain ⟨x, hxI, hxv⟩ := hivt ⟨hy.le, hx₂y.le⟩
  exact ⟨x, hsub hxI, hxv⟩

/-- **B4 (T4.4 as corrected by CHECK-BEYOND C6): the places at one value.** For every `a < c < b`
and every `t` continuous and strictly increasing on `[a, c)` with no upper bound as `x → c` from
below, and continuous and strictly decreasing on `(c, b]` with no upper bound as `x → c` from above:

* every `y ≥ max(t(a), t(b))` is taken at exactly one place on each side of `c`;
* every `y` with `min(t(a), t(b)) ≤ y < max(t(a), t(b))` is taken at exactly one place of
  `[a, c) ∪ (c, b]`;
* no `y < min(t(a), t(b))` is taken.

The stub's text reads "every y with min < y ≤ max at exactly one place": at `y = max` there are
two places (one of them the end whose value is the maximum), and `y = min` is taken once; the
statement here is exact at both ends. Read with `t` as A's time along B's path, continued past `Z`
with a real additive constant (D1): with HC, HP, HZ, HV, HB. With the analytic continuation A's time
past `Z` is complex and this statement does not apply: the two places share every large value of
its real part, and their values of A's time differ by ±iπ times the residue (CHECK-BEYOND C6).
Premise of general relativity touched (E3): the two places are in A's description continued past
`Z`, on HC and HP. Mathematics. Class: every such function. -/
theorem two_places_one_value {t : ℝ → ℝ} {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hc1 : ContinuousOn t (Set.Ico a c)) (hm1 : StrictMonoOn t (Set.Ico a c))
    (hl1 : Tendsto t (𝓝[<] c) atTop)
    (hc2 : ContinuousOn t (Set.Ioc c b)) (hm2 : StrictAntiOn t (Set.Ioc c b))
    (hl2 : Tendsto t (𝓝[>] c) atTop) :
    (∀ y, max (t a) (t b) ≤ y →
      (∃! x, x ∈ Set.Ico a c ∧ t x = y) ∧ (∃! x, x ∈ Set.Ioc c b ∧ t x = y)) ∧
    (∀ y, min (t a) (t b) ≤ y → y < max (t a) (t b) →
      ∃! x, x ∈ Set.Ico a c ∪ Set.Ioc c b ∧ t x = y) ∧
    (∀ y, y < min (t a) (t b) → ∀ x ∈ Set.Ico a c ∪ Set.Ioc c b, t x ≠ y) := by
  have ha : a ∈ Set.Ico a c := ⟨le_rfl, hac⟩
  have hb : b ∈ Set.Ioc c b := ⟨hcb, le_rfl⟩
  -- lower bounds on each side
  have lo1 : ∀ x ∈ Set.Ico a c, t a ≤ t x := fun x hx => hm1.monotoneOn ha hx hx.1
  have lo2 : ∀ x ∈ Set.Ioc c b, t b ≤ t x := fun x hx => hm2.antitoneOn hx hb hx.2
  -- exactly one place on the rising side for every `y ≥ t a`
  have one1 : ∀ y, t a ≤ y → ∃! x, x ∈ Set.Ico a c ∧ t x = y := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ : ∃ x ∈ Set.Ico a c, t x = y := by
      rcases hy.eq_or_lt with h | h
      · exact ⟨a, ha, h⟩
      · exact value_taken_before hac hc1 h hl1
    exact ⟨x, ⟨hx, hxy⟩, fun x' hx' => hm1.injOn hx'.1 hx (hx'.2.trans hxy.symm)⟩
  have one2 : ∀ y, t b ≤ y → ∃! x, x ∈ Set.Ioc c b ∧ t x = y := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ : ∃ x ∈ Set.Ioc c b, t x = y := by
      rcases hy.eq_or_lt with h | h
      · exact ⟨b, hb, h⟩
      · exact value_taken_after hcb hc2 h hl2
    exact ⟨x, ⟨hx, hxy⟩, fun x' hx' => hm2.injOn hx'.1 hx (hx'.2.trans hxy.symm)⟩
  refine ⟨fun y hy => ⟨one1 y (le_trans (le_max_left _ _) hy),
    one2 y (le_trans (le_max_right _ _) hy)⟩, fun y hy1 hy2 => ?_, fun y hy x hx => ?_⟩
  · rcases le_total (t a) (t b) with h | h
    · rw [min_eq_left h] at hy1
      rw [max_eq_right h] at hy2
      obtain ⟨x, ⟨hx, hxy⟩, huniq⟩ := one1 y hy1
      refine ⟨x, ⟨Or.inl hx, hxy⟩, fun x' ⟨hx', hx'y⟩ => ?_⟩
      rcases hx' with h1 | h2
      · exact huniq x' ⟨h1, hx'y⟩
      · exact absurd (hx'y ▸ lo2 x' h2) (not_le.mpr hy2)
    · rw [min_eq_right h] at hy1
      rw [max_eq_left h] at hy2
      obtain ⟨x, ⟨hx, hxy⟩, huniq⟩ := one2 y hy1
      refine ⟨x, ⟨Or.inr hx, hxy⟩, fun x' ⟨hx', hx'y⟩ => ?_⟩
      rcases hx' with h1 | h2
      · exact absurd (hx'y ▸ lo1 x' h1) (not_le.mpr hy2)
      · exact huniq x' ⟨h2, hx'y⟩
  · intro hxy
    rcases hx with h1 | h2
    · have := lo1 x h1
      have := min_le_left (t a) (t b)
      linarith
    · have := lo2 x h2
      have := min_le_right (t a) (t b)
      linarith

/-- **B5 (T1.3 (ii), T4.3), before the zero.** For every `e > 0`, `K > 0`, `τ₀ < τ*` and every `φ`
continuous on `[τ₀, τ*)` with `0 < φ(τ) ≤ K(τ* − τ)` there (a zero at `τ*` at which `φ` is at most
linear: every simple zero, and every zero of order more than one, approached from the side where
`φ > 0`). This half alone carries the arrival at `Z` from the side of the platforms, for every value
of `d(f²)/dτ` at `τ*`, zero included: `∫_{τ₀}^{τ} e/φ` has no upper bound as `τ → τ*` from below.
Mathematics. -/
theorem time_without_bound_before (e K τ₀ τs : ℝ) (he : 0 < e) (hK : 0 < K)
    (h0 : τ₀ < τs) (φ : ℝ → ℝ) (hφc : ContinuousOn φ (Set.Ico τ₀ τs))
    (hφ : ∀ τ ∈ Set.Ico τ₀ τs, 0 < φ τ ∧ φ τ ≤ K * (τs - τ)) :
    Tendsto (fun τ => ∫ s in τ₀..τ, e / φ s) (𝓝[<] τs) atTop := by
  -- the comparison function and its integral
  have hcmp : ∀ τ ∈ Set.Ioo τ₀ τs,
      (e / K) * Real.log ((τs - τ₀) / (τs - τ)) ≤ ∫ s in τ₀..τ, e / φ s := by
    intro τ hτ
    have hsub : Set.Icc τ₀ τ ⊆ Set.Ico τ₀ τs := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hτ.2⟩
    have hpos : ∀ s ∈ Set.Icc τ₀ τ, 0 < φ s := fun s hs => (hφ s (hsub hs)).1
    have hint1 : IntervalIntegrable (fun s => e / φ s) MeasureTheory.volume τ₀ τ := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hτ.1.le]
      exact continuousOn_const.div (hφc.mono hsub) fun s hs => (hpos s hs).ne'
    have hint2 : IntervalIntegrable (fun s => (e / K) * (τs - s)⁻¹) MeasureTheory.volume τ₀ τ := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hτ.1.le]
      refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id)
        fun s hs => ?_)
      have : s < τs := lt_of_le_of_lt hs.2 hτ.2
      exact (sub_pos.mpr this).ne'
    have hle : ∀ s ∈ Set.Icc τ₀ τ, (e / K) * (τs - s)⁻¹ ≤ e / φ s := by
      intro s hs
      have hφs := hφ s (hsub hs)
      have hd : 0 < τs - s := by have := lt_of_le_of_lt hs.2 hτ.2; linarith
      rw [show (e / K) * (τs - s)⁻¹ = e / (K * (τs - s)) by field_simp]
      exact div_le_div_of_nonneg_left he.le hφs.1 hφs.2
    have hval : ∫ s in τ₀..τ, (e / K) * (τs - s)⁻¹ = (e / K) * Real.log ((τs - τ₀) / (τs - τ)) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      rw [intervalIntegral.integral_comp_sub_left (fun u => u⁻¹) τs]
      rw [integral_inv_of_pos (by linarith [hτ.2]) (by linarith [hτ.1])]
    rw [← hval]
    exact intervalIntegral.integral_mono_on hτ.1.le hint2 hint1 hle
  have hlog : Tendsto (fun τ => (e / K) * Real.log ((τs - τ₀) / (τs - τ))) (𝓝[<] τs) atTop := by
    apply Tendsto.const_mul_atTop (div_pos he hK)
    apply Real.tendsto_log_atTop.comp
    have h1 : Tendsto (fun τ => τs - τ) (𝓝[<] τs) (𝓝[>] 0) := by
      have hc : Tendsto (fun τ => τs - τ) (𝓝 τs) (𝓝 0) := by
        have h : Tendsto (fun τ : ℝ => τs - τ) (𝓝 τs) (𝓝 (τs - τs)) :=
          tendsto_const_nhds.sub tendsto_id
        rwa [sub_self] at h
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hc.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      simp only [Set.mem_Ioi, sub_pos]
      exact hτ
    have h2 : Tendsto (fun u : ℝ => (τs - τ₀) / u) (𝓝[>] 0) atTop := by
      have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (sub_pos.mpr h0)
      simpa [div_eq_mul_inv] using this
    exact h2.comp h1
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [Ioo_mem_nhdsLT h0] with τ hτ
  exact hcmp τ hτ

/-- **B5 (T1.3 (ii), T4.3), after the zero.** For every `e > 0`, `K > 0`, `τ* < τ₁` and every `φ`
continuous on `(τ*, τ₁]` with `0 < −φ(τ) ≤ K(τ − τ*)` there: `∫_{τ}^{τ₁} e/φ` has no lower bound as
`τ → τ*` from above. Mathematics (the first half, reflected). -/
theorem time_without_bound_after (e K τs τ₁ : ℝ) (he : 0 < e) (hK : 0 < K)
    (h1 : τs < τ₁) (φ : ℝ → ℝ) (hφc : ContinuousOn φ (Set.Ioc τs τ₁))
    (hφ : ∀ τ ∈ Set.Ioc τs τ₁, 0 < -φ τ ∧ -φ τ ≤ K * (τ - τs)) :
    Tendsto (fun τ => ∫ s in τ..τ₁, e / φ s) (𝓝[>] τs) atBot := by
  set ψ : ℝ → ℝ := fun u => -φ (-u) with hψ
  have hψc : ContinuousOn ψ (Set.Ico (-τ₁) (-τs)) := by
    have : ContinuousOn (fun u : ℝ => φ (-u)) (Set.Ico (-τ₁) (-τs)) :=
      hφc.comp continuousOn_neg fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact this.neg
  have hψb : ∀ u ∈ Set.Ico (-τ₁) (-τs), 0 < ψ u ∧ ψ u ≤ K * (-τs - u) := by
    intro u hu
    have := hφ (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    simp only [hψ]
    constructor
    · exact this.1
    · linarith [this.2]
  have hF := time_without_bound_before e K (-τ₁) (-τs) he hK (by linarith) ψ hψc hψb
  have hneg : Tendsto (fun τ : ℝ => -τ) (𝓝[>] τs) (𝓝[<] (-τs)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_neg.tendsto τs).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    simp only [Set.mem_Iio, neg_lt_neg_iff]
    exact hτ
  have hcomp := tendsto_neg_atTop_atBot.comp (hF.comp hneg)
  refine hcomp.congr' ?_
  filter_upwards with τ
  simp only [Function.comp, hψ]
  have e1 : ∫ s in τ..τ₁, e / φ s = ∫ s in τ..τ₁, (fun u => e / φ (-u)) (-s) := by
    simp only [neg_neg]
  rw [e1, intervalIntegral.integral_comp_neg (fun u => e / φ (-u))]
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp [div_neg]

/-- **B5 (T1.3 (ii), T4.3): A's time has no bound at a zero of `f²` at which `f²` changes sign and is
at most linear (every simple zero), on either side.** For
every `e > 0` (the energy factor), `K > 0` and `τ₀ < τ* < τ₁`, and every `φ` (the share `f²` along
the path, as a function of the body's own time) continuous on `[τ₀, τ*)` with `0 < φ ≤ K(τ* − τ)`
there and on `(τ*, τ₁]` with `0 < −φ ≤ K(τ − τ*)` there: `∫_{τ₀}^{τ} e/φ` (A's time along the path,
`dt_A/dτ = e/f²`) has no upper bound as `τ → τ*` from below, and `∫_{τ}^{τ₁} e/φ` has no lower
bound as `τ → τ*` from above. The reading of `e/φ` as A's time along the path rests on HC, HP, HZ
and HB past `Z` (HZ for A's time to be a function there; on the side of the platforms of an
arrangement that has a `Z`, `e` the same along the path rests on HP, A5:10). Premise of general
relativity touched (E2): that the surface where a clock rate reaches zero is a causal boundary for
every observer. What has no bound here is A's time, the integral of `e/f²` along the path; B's own
time is finite there and C's description has a value there (`family_description_det`); `Z` is not a
causal boundary. Mathematics. Class: every such function. -/
theorem time_without_bound_at_simple_zero (e K τ₀ τs τ₁ : ℝ) (he : 0 < e) (hK : 0 < K)
    (h0 : τ₀ < τs) (h1 : τs < τ₁) (φ : ℝ → ℝ)
    (hc0 : ContinuousOn φ (Set.Ico τ₀ τs))
    (hb0 : ∀ τ ∈ Set.Ico τ₀ τs, 0 < φ τ ∧ φ τ ≤ K * (τs - τ))
    (hc1 : ContinuousOn φ (Set.Ioc τs τ₁))
    (hb1 : ∀ τ ∈ Set.Ioc τs τ₁, 0 < -φ τ ∧ -φ τ ≤ K * (τ - τs)) :
    Tendsto (fun τ => ∫ s in τ₀..τ, e / φ s) (𝓝[<] τs) atTop ∧
      Tendsto (fun τ => ∫ s in τ..τ₁, e / φ s) (𝓝[>] τs) atBot :=
  ⟨time_without_bound_before e K τ₀ τs he hK h0 φ hc0 hb0,
    time_without_bound_after e K τs τ₁ he hK h1 φ hc1 hb1⟩

/-- **B7 (T2.2). The description of every family in free motion has a value everywhere: its
determinant.** For every finite index of distance coordinates, every symmetric `σ`, every `V` and
every `C`: `det [[−C² + σ(V, V), −(σV)ᵀ], [−σV, σ]] = −C²·det σ`, so the description
`−C²dT² + σ(dx − V dT, dx − V dT)` is not degenerate wherever `σ` is not (the place where the clock
rate in A's units is zero included). Premise of general relativity touched (E3): the description
that has a value at `Z` is that of observers in free motion; that it continues past `Z` is HC.
Mathematics. Class: every index, every `σ`, `V`, `C`. -/
theorem family_description_det {ι : Type*} [Fintype ι] [DecidableEq ι] (C : ℝ)
    (σ : Matrix ι ι ℝ) (hσ : σ.IsSymm) (V : ι → ℝ) :
    (Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => -C ^ 2 + V ⬝ᵥ (σ *ᵥ V))
        (Matrix.of fun (_ : Unit) j => -(σ *ᵥ V) j)
        (Matrix.of fun i (_ : Unit) => -(σ *ᵥ V) i) σ).det = -C ^ 2 * σ.det := by
  have hU : (Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun (_ : Unit) j => -V j)
      (0 : Matrix ι Unit ℝ) (1 : Matrix ι ι ℝ)).det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁]; simp
  have hN : (Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => -C ^ 2)
      (0 : Matrix Unit ι ℝ) (Matrix.of fun i (_ : Unit) => -(σ *ᵥ V) i) σ).det =
      -C ^ 2 * σ.det := by
    rw [Matrix.det_fromBlocks_zero₁₂]; simp
  have hprod : Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => -C ^ 2 + V ⬝ᵥ (σ *ᵥ V))
        (Matrix.of fun (_ : Unit) j => -(σ *ᵥ V) j)
        (Matrix.of fun i (_ : Unit) => -(σ *ᵥ V) i) σ =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun (_ : Unit) j => -V j)
        (0 : Matrix ι Unit ℝ) (1 : Matrix ι ι ℝ) *
      Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => -C ^ 2)
        (0 : Matrix Unit ι ℝ) (Matrix.of fun i (_ : Unit) => -(σ *ᵥ V) i) σ := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · ext a b
      simp [Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.sum_neg_distrib, mul_comm]
    · ext a j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply,
        mul_zero, Finset.sum_const_zero, zero_add, Matrix.mulVec, dotProduct, neg_mul]
      rw [Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show σ j k = σ k j from (hσ.apply j k).symm]
      ring
    · ext i b
      simp [Matrix.mul_apply]
    · ext i j
      simp [Matrix.mul_apply]
  rw [hprod, Matrix.det_mul, hU, hN, one_mul]

/-- **B9 (CHECK-BEYOND 4.4): the residue of A's time at a place of `Z` is the same for every path.**
For every `C ≠ 0`, `e_C ≠ 0`, `λ ≠ 0` and every `b ≠ 0` (the value `σ(V, ẋ)` of the path):
`(e_C·b/C²)/(e_C²·λ·b) = 1/(C²e_Cλ)`, which does not depend on `b`. Mathematics. Its reading rests
on HC and HZ: that `dF = λ·σ(V, ·)` at a place of `Z` (from `ξ_A♭ ∧ dξ_A♭ = 0`), and that along a
path crossing `Z` there `e = e_C·b/C²` and `d(f²)/dτ = e_C²·λ·b`, are steps of CHECK-BEYOND 4.4, not
in this statement; that `λ` is the same along each connected piece of `Z` where `dF ≠ 0` is B10,
`residue_same_along_zero_set` (written by LEAN-W5), which carries those steps too. Premise of general relativity touched (E3): the residue is a property of A's time
continued past `Z` in C's description. -/
theorem residue_same_every_path (C eC lam b : ℝ) (hC : C ≠ 0) (he : eC ≠ 0) (hl : lam ≠ 0)
    (hb : b ≠ 0) :
    (eC * b / C ^ 2) / (eC ^ 2 * lam * b) = 1 / (C ^ 2 * eC * lam) := by
  field_simp

/-- A step of B6: a level met at exactly one place of a set: that set of places has one
element. Mathematics. -/
theorem ncard_one_of_unique {s : Set ℝ} {t : ℝ → ℝ} {y : ℝ}
    (h : ∃! x, x ∈ s ∧ t x = y) : Set.ncard {x | x ∈ s ∧ t x = y} = 1 := by
  obtain ⟨x, hx, hu⟩ := h
  rw [Set.ncard_eq_one]
  refine ⟨x, ?_⟩
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  exact ⟨fun hz => hu z hz, fun hz => hz ▸ hx⟩

/-- A step of B6: a level met at no place of a set: that set of places is empty.
Mathematics. -/
theorem ncard_zero_of_none {s : Set ℝ} {t : ℝ → ℝ} {y : ℝ}
    (h : ∀ x ∈ s, t x ≠ y) : Set.ncard {x | x ∈ s ∧ t x = y} = 0 := by
  have : {x | x ∈ s ∧ t x = y} = ∅ := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hz => h z hz
  rw [this, Set.ncard_empty]

/-- **B6, per path, rising** (`dt/dτ > 0` on the whole path). For every `t` continuous and strictly
increasing on `[a, b]` and every level `y` that is not an end's (`y ≠ t(a)`, `y ≠ t(b)`): the places
of the path on the level, each taken with the sign `+1`, number `1[y > t(a)] − 1[y > t(b)]`.
Mathematics. -/
theorem signed_count_rising {t : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn t (Set.Icc a b)) (hm : StrictMonoOn t (Set.Icc a b)) (y : ℝ)
    (hya : y ≠ t a) (hyb : y ≠ t b) :
    (Set.ncard {x | x ∈ Set.Icc a b ∧ t x = y} : ℝ) =
      (if t a < y then 1 else 0) - (if t b < y then 1 else 0) := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  rcases lt_or_gt_of_ne hya with h1 | h1
  · -- below the start: no place
    rw [ncard_zero_of_none fun x hx hxy => ?_]
    · have h2 : ¬ t b < y := fun h => by
        have := hm.monotoneOn ha hb hab; linarith
      simp [not_lt.mpr h1.le, h2]
    · have := hm.monotoneOn ha hx hx.1; linarith
  · rcases lt_or_gt_of_ne hyb with h2 | h2
    · -- between: exactly one place
      rw [ncard_one_of_unique]
      · simp [h1, not_lt.mpr h2.le]
      · obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hab hc ⟨h1.le, h2.le⟩
        exact ⟨x, ⟨hx, hxy⟩, fun z hz => hm.injOn hz.1 hx (hz.2.trans hxy.symm)⟩
    · -- above the end: no place
      rw [ncard_zero_of_none fun x hx hxy => ?_]
      · simp [h1, h2]
      · have := hm.monotoneOn hx hb hx.2; linarith

/-- **B6, per path, falling** (`dt/dτ < 0` on the whole path: an entry past `Z` with `e > 0` runs
backward in A's continued time). For every `t` continuous and strictly decreasing on `[a, b]` and
every level `y` that is not an end's: the places on the level, each with the sign `−1`, number
`1[y > t(a)] − 1[y > t(b)]`. Mathematics. -/
theorem signed_count_falling {t : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn t (Set.Icc a b)) (hm : StrictAntiOn t (Set.Icc a b)) (y : ℝ)
    (hya : y ≠ t a) (hyb : y ≠ t b) :
    -(Set.ncard {x | x ∈ Set.Icc a b ∧ t x = y} : ℝ) =
      (if t a < y then 1 else 0) - (if t b < y then 1 else 0) := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  rcases lt_or_gt_of_ne hyb with h1 | h1
  · rw [ncard_zero_of_none fun x hx hxy => ?_]
    · have h2 : ¬ t a < y := fun h => by
        have := hm.antitoneOn ha hb hab; linarith
      simp [not_lt.mpr h1.le, h2]
    · have := hm.antitoneOn hx hb hx.2; linarith
  · rcases lt_or_gt_of_ne hya with h2 | h2
    · rw [ncard_one_of_unique]
      · simp [h1, not_lt.mpr h2.le]
      · obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc' hab hc ⟨h1.le, h2.le⟩
        exact ⟨x, ⟨hx, hxy⟩, fun z hz => hm.injOn hz.1 hx (hz.2.trans hxy.symm)⟩
    · rw [ncard_zero_of_none fun x hx hxy => ?_]
      · simp [h1, h2]
      · have := hm.antitoneOn ha hx hx.1; linarith

/-- **B6, per path, through the zero set**: rising strictly to no bound on `[a, c)` and falling
strictly from no bound on `(c, b]` (the path of B through `Z` in A's continued time, B5). At every
level `y` that is not an end's, the places on the rising side (sign `+1`) less those on the falling
side (sign `−1`) number `1[y > t(a)] − 1[y > t(b)]`. Mathematics. -/
theorem signed_count_crossing {t : ℝ → ℝ} {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hc1 : ContinuousOn t (Set.Ico a c)) (hm1 : StrictMonoOn t (Set.Ico a c))
    (hl1 : Tendsto t (𝓝[<] c) atTop)
    (hc2 : ContinuousOn t (Set.Ioc c b)) (hm2 : StrictAntiOn t (Set.Ioc c b))
    (hl2 : Tendsto t (𝓝[>] c) atTop) (y : ℝ) (hya : y ≠ t a) (hyb : y ≠ t b) :
    (Set.ncard {x | x ∈ Set.Ico a c ∧ t x = y} : ℝ) -
        (Set.ncard {x | x ∈ Set.Ioc c b ∧ t x = y} : ℝ) =
      (if t a < y then 1 else 0) - (if t b < y then 1 else 0) := by
  have ha : a ∈ Set.Ico a c := ⟨le_rfl, hac⟩
  have hb : b ∈ Set.Ioc c b := ⟨hcb, le_rfl⟩
  have r1 : (Set.ncard {x | x ∈ Set.Ico a c ∧ t x = y} : ℝ) = if t a < y then 1 else 0 := by
    split_ifs with h
    · rw [ncard_one_of_unique]
      · simp
      · obtain ⟨x, hx, hxy⟩ := value_taken_before hac hc1 h hl1
        exact ⟨x, ⟨hx, hxy⟩, fun z hz => hm1.injOn hz.1 hx (hz.2.trans hxy.symm)⟩
    · rw [ncard_zero_of_none fun x hx hxy => ?_]
      · simp
      · have h' : y < t a := lt_of_le_of_ne (not_lt.mp h) hya
        have := hm1.monotoneOn ha hx hx.1
        linarith
  have r2 : (Set.ncard {x | x ∈ Set.Ioc c b ∧ t x = y} : ℝ) = if t b < y then 1 else 0 := by
    split_ifs with h
    · rw [ncard_one_of_unique]
      · simp
      · obtain ⟨x, hx, hxy⟩ := value_taken_after hcb hc2 h hl2
        exact ⟨x, ⟨hx, hxy⟩, fun z hz => hm2.injOn hz.1 hx (hz.2.trans hxy.symm)⟩
    · rw [ncard_zero_of_none fun x hx hxy => ?_]
      · simp
      · have h' : y < t b := lt_of_le_of_ne (not_lt.mp h) hyb
        have := hm2.antitoneOn hx hb hx.2
        linarith
  rw [r1, r2]

/-- **B6 (T3.4 as corrected by CHECK-BEYOND C3): the signed total over a level of a tree of paths
joined at events.** For every finite set `P` of paths with quantities `Q` (each the same along its
path), start levels `s`, end levels `e` (values of A's continued time), signed numbers `N` of places
on the level `y` (`hN`: given for each path by `signed_count_rising`, `signed_count_falling` or
`signed_count_crossing` at every level that is no end's), a parent map with one root `r` (`hr`,
`hroot`), each path starting at the level where its parent ends (`hstart`: the event), and at each
event the quantity of the incoming path equal to the sum of the quantities of the outgoing paths
(`hkir`: A3.1 and A3.4 at the event in C's account, with L2): the total `Σ_p Q_p·N_p` is
`Q_r·1[y > s_r] − Σ_j Q_j·1[y > e_j]` over the ends of the followed paths (the paths with no
outgoing path). So the totals, each place taken with the sign of `dt/dτ` there, are kept across
every event and change only at the levels where a followed path ends. Taken with one sign for every
place (not a conjunct here; CHECK-BEYOND 4.3, mathematics), the total changes across an event's
level by twice the total quantity of the outgoing paths whose sign of `dt/dτ` is opposite to the
incoming path's (past `Z`, for an incoming entry with `e > 0`, those that run forward in A's
continued time), and is kept across an event where none is (every event on the side of the
platforms). The telescoping at the events is the whole proof; it holds for every parent map with one
root. Mathematics; the reading of `Q` and of the events rests on HC, HP, HZ, HB and D1 with a real
constant. Premise of general relativity touched (E3): that the conservation laws hold in one
description laid over both sides; in A's continued description past `Z` these totals are kept only
with the signs of `dt/dτ`, and its levels there are moments of no observer. Class: every finite tree
of paths, every quantity, every level. -/
theorem signed_crossings {P : Type*} [Fintype P] [DecidableEq P] (Q s e N : P → ℝ)
    (par : P → Option P) (r : P) (hr : par r = none) (hroot : ∀ p, par p = none → p = r)
    (hstart : ∀ p q, par p = some q → s p = e q)
    (hkir : ∀ q, (∃ p, par p = some q) → ∑ p ∈ Finset.univ.filter (fun p => par p = some q), Q p = Q q)
    (y : ℝ) (hN : ∀ p, N p = (if s p < y then 1 else 0) - (if e p < y then 1 else 0)) :
    ∑ p, Q p * N p =
      Q r * (if s r < y then 1 else 0) -
        ∑ p ∈ Finset.univ.filter (fun q => ¬ ∃ p, par p = some q), Q p * (if e p < y then 1 else 0) := by
  classical
  simp only [hN]
  set ind : ℝ → ℝ := fun v => if v < y then 1 else 0 with hind
  have key : ∀ p, Q p * ind (s p) = (if p = r then Q r * ind (s r) else 0) +
      ∑ q, (if par p = some q then Q p * ind (e q) else 0) := by
    intro p
    by_cases hp : p = r
    · subst hp
      simp [hr]
    · obtain ⟨q₀, hq₀⟩ : ∃ q₀, par p = some q₀ := by
        cases hpp : par p with
        | none => exact absurd (hroot p hpp) hp
        | some q₀ => exact ⟨q₀, rfl⟩
      simp only [hp, if_false, zero_add, hq₀, Option.some.injEq]
      rw [Finset.sum_ite_eq]
      simp [hstart p q₀ hq₀]
  have hs : ∑ p, Q p * ind (s p) = Q r * ind (s r) +
      ∑ q, (if ∃ p, par p = some q then Q q * ind (e q) else 0) := by
    rw [Finset.sum_congr rfl fun p _ => key p, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_filter]
    by_cases hq : ∃ p, par p = some q
    · rw [if_pos hq, ← Finset.sum_mul, hkir q hq]
    · rw [if_neg hq]
      apply Finset.sum_eq_zero
      intro p hp
      exact absurd ⟨p, (Finset.mem_filter.mp hp).2⟩ hq
  have e1 : ∑ p, Q p * (ind (s p) - ind (e p)) =
      ∑ p, Q p * ind (s p) - ∑ p, Q p * ind (e p) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have e2 : ∑ p, Q p * ind (e p) = ∑ q, (if ∃ p, par p = some q then Q q * ind (e q) else 0) +
      ∑ q ∈ Finset.univ.filter (fun q => ¬ ∃ p, par p = some q), Q q * ind (e q) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : ∃ p, par p = some q <;> simp [hq]
  show ∑ p, Q p * (ind (s p) - ind (e p)) = Q r * ind (s r) -
    ∑ p ∈ Finset.univ.filter (fun q => ¬ ∃ p, par p = some q), Q p * ind (e p)
  rw [e1, hs, e2]
  ring

/-- A step of B8: `dF(w) = Σ_λ w^λ ∂_λF` on the coordinates of M3,1. Mathematics. -/
theorem fderiv_eq_sum_pd (F : X4 → ℝ) (y w : X4) :
    fderiv ℝ F y w = ∑ l, w l * pd l F y := by
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (Pi.single i (w i) : X4) = w i • (Pi.single i 1 : X4) := by
    ext j
    simp [Pi.single_apply]
  rw [e, map_smul, smul_eq_mul]
  rfl

/-- A step of B8: `Σ_ν g_{0ν}Γ^ν_{αβ} = ½(∂_α g_{0β} + ∂_β g_{0α} − ∂_0 g_{αβ})` for every metric of the
class. Mathematics. -/
theorem lowered_chr_zero {U : Set X4} {g : X4 → Mat} (H : IsC3MetricOn U g) {y : X4}
    (hy : y ∈ U) (α β : Fin 4) :
    ∑ ν, g y 0 ν * christoffel g y ν α β =
      (1 / 2) * (pd α (fun z => g z 0 β) y + pd β (fun z => g z 0 α) y -
        pd 0 (fun z => g z α β) y) := by
  have hinv : g y * metricInv g y = 1 := Matrix.mul_nonsing_inv _ (Ne.isUnit (H.det_ne y hy))
  unfold christoffel
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ b, ∑ ν, g y 0 ν * ((1 / 2) * (metricInv g y ν b *
      (pd α (fun z => g z b β) y + pd β (fun z => g z b α) y - pd b (fun z => g z α β) y))) =
      (1 / 2) * ((g y * metricInv g y) 0 b *
      (pd α (fun z => g z b β) y + pd β (fun z => g z b α) y - pd b (fun z => g z α β) y)) := by
    intro b
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    ring
  simp only [e, hinv, Matrix.one_apply]
  simp [Fin.sum_univ_succ]

/-- **B8, the rate (T3.2 (i)): along a straightest path of a metric whose components do not depend
on the time coordinate, `g(∂_T, U)` has derivative zero.** For every metric `g` of the class
`IsC3MetricOn U g` (three continuous derivatives; `energy_factor_rate_zero_of_differentiable` asks
one) with `∂_0 g_{αβ} = 0` on `U` (`hstat`), every curve `γ` with velocity `u` and
acceleration `a` at `s` that meets the straightest-path equation `a^k = −Γ^k_{αβ}u^αu^β` there
(`hgeo`): `Σ_ν g_{0ν}(γ)u^ν` has derivative zero at `s`. Mathematics (Noether's statement for the
time translation). -/
theorem energy_factor_rate_zero {U : Set X4} {g : X4 → Mat} (H : IsC3MetricOn U g)
    (hstat : ∀ y ∈ U, ∀ α β, pd 0 (fun z => g z α β) y = 0)
    (γ u a : ℝ → X4) (s : ℝ) (hγU : γ s ∈ U)
    (hγ : HasDerivAt γ (u s) s) (hu : HasDerivAt u (a s) s)
    (hgeo : ∀ k, a s k = -∑ α, ∑ β, christoffel g (γ s) k α β * u s α * u s β) :
    HasDerivAt (fun t => ∑ ν, g (γ t) 0 ν * u t ν) 0 s := by
  have hdiff : ∀ ν, DifferentiableAt ℝ (fun z => g z 0 ν) (γ s) := fun ν =>
    ((H.contDiffOn 0 ν).contDiffAt (H.isOpen.mem_nhds hγU)).differentiableAt (by norm_num)
  have hg : ∀ ν, HasDerivAt (fun t => g (γ t) 0 ν)
      (∑ l, u s l * pd l (fun z => g z 0 ν) (γ s)) s := by
    intro ν
    have := (hdiff ν).hasFDerivAt.comp_hasDerivAt s hγ
    rw [fderiv_eq_sum_pd] at this
    exact this
  have hu' : ∀ ν, HasDerivAt (fun t => u t ν) (a s ν) s := fun ν => hasDerivAt_pi.1 hu ν
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun ν _ => (hg ν).fun_mul (hu' ν)
  refine hsum.congr_deriv ?_
  simp only [hgeo]
  -- the term with the acceleration is the lowered Christoffel symbol
  have hlow : ∑ ν, g (γ s) 0 ν * -∑ α, ∑ β, christoffel g (γ s) ν α β * u s α * u s β =
      -∑ α, ∑ β, (1 / 2) * (pd α (fun z => g z 0 β) (γ s) + pd β (fun z => g z 0 α) (γ s) -
        pd 0 (fun z => g z α β) (γ s)) * u s α * u s β := by
    simp only [mul_neg, Finset.sum_neg_distrib, neg_inj]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← lowered_chr_zero H hγU α β, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ => ?_
    ring
  rw [Finset.sum_add_distrib, hlow]
  simp only [hstat (γ s) hγU, sub_zero]
  simp only [Fin.sum_univ_four]
  ring

/-- **B8 (T3.2 (i)): the energy factor is the same at every point of every straightest path of a
description that does not depend on `T`.** For every metric `g` of the class `IsC3MetricOn U g`
whose components do not depend on the time coordinate on `U` (`hstat`; C's description
`−C²dT² + σ(dx − V dT, dx − V dT)` with `σ`, `V` independent of `T` (HC) is one where `σ` and `V`
have three continuous derivatives: the class asks three and HC two, and for HC with two the
statement is `energy_factor_constant_of_differentiable`), and every curve
`γ` on `[s₀, s₁]` in `U` that meets the straightest-path equation at every point (`hgeo`; HP for
free bodies and light): `g(∂_T, U) = Σ_ν g_{0ν}u^ν` is the same at every point of `[s₀, s₁]`. With
HB, `−ĝ_C(ξ_A, U)/C²`, with `ξ_A = e_C·∂_T`, is the body's energy factor in A's continued units (a
definition past `Z`, CHECK-BEYOND C13). Premise of general relativity touched (E3, one description
laid over both sides): past `Z` this statement is read in C's description, on HC and HP, which are
not derived there. Mathematics. Class: every metric of the class on the four coordinates (the
allowed case), every curve, every interval. -/
theorem energy_factor_constant_straightest {U : Set X4} {g : X4 → Mat} (H : IsC3MetricOn U g)
    (hstat : ∀ y ∈ U, ∀ α β, pd 0 (fun z => g z α β) y = 0)
    (γ u a : ℝ → X4) (s₀ s₁ : ℝ) (hγU : ∀ s ∈ Set.Icc s₀ s₁, γ s ∈ U)
    (hγ : ∀ s ∈ Set.Icc s₀ s₁, HasDerivAt γ (u s) s)
    (hu : ∀ s ∈ Set.Icc s₀ s₁, HasDerivAt u (a s) s)
    (hgeo : ∀ s ∈ Set.Icc s₀ s₁, ∀ k,
      a s k = -∑ α, ∑ β, christoffel g (γ s) k α β * u s α * u s β) :
    ∀ s ∈ Set.Icc s₀ s₁, ∑ ν, g (γ s) 0 ν * u s ν = ∑ ν, g (γ s₀) 0 ν * u s₀ ν := by
  have hd : ∀ s ∈ Set.Icc s₀ s₁, HasDerivAt (fun t => ∑ ν, g (γ t) 0 ν * u t ν) 0 s :=
    fun s hs => energy_factor_rate_zero H hstat γ u a s (hγU s hs) (hγ s hs) (hu s hs)
      (hgeo s hs)
  have hcont : ContinuousOn (fun t => ∑ ν, g (γ t) 0 ν * u t ν) (Set.Icc s₀ s₁) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  exact constant_of_has_deriv_right_zero hcont fun s hs =>
    (hd s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt

/-- A step of B8: `Σ_ν g_{0ν}Γ^ν_{αβ} = ½(∂_α g_{0β} + ∂_β g_{0α} − ∂_0 g_{αβ})` at every point
where `g` is invertible. Mathematics. -/
theorem lowered_chr_zero_of_det {g : X4 → Mat} {y : X4} (hdet : (g y).det ≠ 0) (α β : Fin 4) :
    ∑ ν, g y 0 ν * christoffel g y ν α β =
      (1 / 2) * (pd α (fun z => g z 0 β) y + pd β (fun z => g z 0 α) y -
        pd 0 (fun z => g z α β) y) := by
  have hinv : g y * metricInv g y = 1 := Matrix.mul_nonsing_inv _ (Ne.isUnit hdet)
  unfold christoffel
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ b, ∑ ν, g y 0 ν * ((1 / 2) * (metricInv g y ν b *
      (pd α (fun z => g z b β) y + pd β (fun z => g z b α) y - pd b (fun z => g z α β) y))) =
      (1 / 2) * ((g y * metricInv g y) 0 b *
      (pd α (fun z => g z b β) y + pd β (fun z => g z b α) y - pd b (fun z => g z α β) y)) := by
    intro b
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    ring
  simp only [e, hinv, Matrix.one_apply]
  simp

/-- **B8, the rate, with the hypotheses the proof uses.** For every `g : X4 → Mat` (no symmetry,
no signature, no number of derivatives beyond one), every curve `γ` with velocity `u` and
acceleration `a` at `s`: if the components `g_{0ν}` are differentiable at `γ(s)`, `g(γ(s))` is
invertible, `∂_0 g_{αβ} = 0` at `γ(s)`, and the straightest-path equation holds at `s`, then
`Σ_ν g_{0ν}(γ)u^ν` has derivative zero at `s`. Mathematics. -/
theorem energy_factor_rate_zero_of_differentiable {g : X4 → Mat} (γ u a : ℝ → X4) (s : ℝ)
    (hdiff : ∀ ν, DifferentiableAt ℝ (fun z => g z 0 ν) (γ s))
    (hdet : (g (γ s)).det ≠ 0)
    (hstat : ∀ α β, pd 0 (fun z => g z α β) (γ s) = 0)
    (hγ : HasDerivAt γ (u s) s) (hu : HasDerivAt u (a s) s)
    (hgeo : ∀ k, a s k = -∑ α, ∑ β, christoffel g (γ s) k α β * u s α * u s β) :
    HasDerivAt (fun t => ∑ ν, g (γ t) 0 ν * u t ν) 0 s := by
  have hg : ∀ ν, HasDerivAt (fun t => g (γ t) 0 ν)
      (∑ l, u s l * pd l (fun z => g z 0 ν) (γ s)) s := by
    intro ν
    have := (hdiff ν).hasFDerivAt.comp_hasDerivAt s hγ
    rw [fderiv_eq_sum_pd] at this
    exact this
  have hu' : ∀ ν, HasDerivAt (fun t => u t ν) (a s ν) s := fun ν => hasDerivAt_pi.1 hu ν
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun ν _ => (hg ν).fun_mul (hu' ν)
  refine hsum.congr_deriv ?_
  simp only [hgeo]
  have hlow : ∑ ν, g (γ s) 0 ν * -∑ α, ∑ β, christoffel g (γ s) ν α β * u s α * u s β =
      -∑ α, ∑ β, (1 / 2) * (pd α (fun z => g z 0 β) (γ s) + pd β (fun z => g z 0 α) (γ s) -
        pd 0 (fun z => g z α β) (γ s)) * u s α * u s β := by
    simp only [mul_neg, Finset.sum_neg_distrib, neg_inj]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← lowered_chr_zero_of_det hdet α β, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ => ?_
    ring
  rw [Finset.sum_add_distrib, hlow]
  simp only [hstat, sub_zero]
  simp only [Fin.sum_univ_four]
  ring

/-- **B8 with the hypotheses the proof uses: the energy factor is the same at every point of every
straightest path of a description that does not depend on `T`.** For every `g : X4 → Mat` and
every curve `γ` on `[s₀, s₁]` at whose points the components `g_{0ν}` are differentiable, `g` is
invertible and `∂_0 g_{αβ} = 0`, and which meets the straightest-path equation at every point:
`Σ_ν g_{0ν}u^ν` is the same at every point of `[s₀, s₁]`. C's description with `σ`, `V` once
differentiable and independent of `T` meets the first and the third hypothesis (HC); the second is
`family_description_det` with `σ` positive definite. `energy_factor_constant_straightest` is its
instance in the class `IsC3MetricOn` (the class gives the differentiability and the
invertibility). The derivatives in `hstat` and in the Christoffel symbols of `hgeo` are `pd`,
Mathlib's derivative, which is `0` where a component of `g` is not differentiable; the statement
holds for every such `g` and asks the derivative only of `g_{0ν}`. Where every component is
differentiable at the points of the path (C's description with `σ`, `V` once differentiable, HC),
`hstat` and `hgeo` are `∂_0 g_{αβ} = 0` and the straightest-path equation as written. Mathematics. Premise of general relativity touched (E3, one description laid over
both sides): past `Z` this statement is read in C's description, on HC and HP, which are not
derived there. Class: every `g` on the four coordinates (the allowed case), every curve, every
interval. GENERAL. Gate: G1 Document 11, 3.5 (ii), F11.8; G2 not `energy_factor_constant_straightest`
(that asks the class), not `free_amount_constant_from_conservation` (still arrangements); G3
GENERAL; G4 to G7 pass (G7: without it HC as the derivation states it, two derivatives, is not
carried); G8 N = 1; G9 the page's F11.8 physics proof, which already says two derivatives. -/
theorem energy_factor_constant_of_differentiable {g : X4 → Mat}
    (γ u a : ℝ → X4) (s₀ s₁ : ℝ)
    (hdiff : ∀ s ∈ Set.Icc s₀ s₁, ∀ ν, DifferentiableAt ℝ (fun z => g z 0 ν) (γ s))
    (hdet : ∀ s ∈ Set.Icc s₀ s₁, (g (γ s)).det ≠ 0)
    (hstat : ∀ s ∈ Set.Icc s₀ s₁, ∀ α β, pd 0 (fun z => g z α β) (γ s) = 0)
    (hγ : ∀ s ∈ Set.Icc s₀ s₁, HasDerivAt γ (u s) s)
    (hu : ∀ s ∈ Set.Icc s₀ s₁, HasDerivAt u (a s) s)
    (hgeo : ∀ s ∈ Set.Icc s₀ s₁, ∀ k,
      a s k = -∑ α, ∑ β, christoffel g (γ s) k α β * u s α * u s β) :
    ∀ s ∈ Set.Icc s₀ s₁, ∑ ν, g (γ s) 0 ν * u s ν = ∑ ν, g (γ s₀) 0 ν * u s₀ ν := by
  have hd : ∀ s ∈ Set.Icc s₀ s₁, HasDerivAt (fun t => ∑ ν, g (γ t) 0 ν * u t ν) 0 s :=
    fun s hs => energy_factor_rate_zero_of_differentiable γ u a s (hdiff s hs) (hdet s hs)
      (hstat s hs) (hγ s hs) (hu s hs) (hgeo s hs)
  have hcont : ContinuousOn (fun t => ∑ ν, g (γ t) 0 ν * u t ν) (Set.Icc s₀ s₁) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  exact constant_of_has_deriv_right_zero hcont fun s hs =>
    (hd s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt

/-! ## B10: the residue of A's time is the same along each piece of the zero set (LEAN-W5)

The pure mathematics it calls is in `Proofs/Math/B10_LevelSet.lean` (proved by Codex from
statements frozen by the controller, `reviews\MATH_FOR_CODEX_1.md`, section 4; verified by the
controller). The physical reading and its steps (`MATH_FOR_CODEX_1.md`, section 8) are here. -/

section ZeroSet

open MathForCodex1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **C's description** (HC, `BEYOND_GENERAL.md` 2): on (moments) × (places), the bilinear form
`g(Y₁, Y₂) = −C² Y₁_T Y₂_T + σ(Y₁_x − Y₁_T V, Y₂_x − Y₂_T V)` at the place `q.2`, for a field `σ` of
bilinear forms on the places and the family's velocity field `V`; it does not depend on the time
coordinate. A definition. -/
noncomputable def familyMetric (C : ℝ) (σ : E → E →L[ℝ] E →L[ℝ] ℝ) (V : E → E) (q : ℝ × E)
    (Y₁ Y₂ : ℝ × E) : ℝ :=
  -C ^ 2 * Y₁.1 * Y₂.1 + σ q.2 (Y₁.2 - Y₁.1 • V q.2) (Y₂.2 - Y₂.1 • V q.2)

/-- **The family's share** `F = 1 − σ(V, V)/C²` (`BEYOND_GENERAL.md` 2): `f² = e_C² F` (conjunct (o)
of `residue_same_along_zero_set`); its zero set is `Z`. A definition. -/
noncomputable def familyShare (C : ℝ) (σ : E → E →L[ℝ] E →L[ℝ] ℝ) (V : E → E) (x : E) : ℝ :=
  1 - σ x (V x) (V x) / C ^ 2

/-- **The form** `β = σ(V, ·)` at each place. A definition. -/
noncomputable def familyForm (σ : E → E →L[ℝ] E →L[ℝ] ℝ) (V : E → E) (x : E) : E →L[ℝ] ℝ :=
  σ x (V x)

/-- **B10 (CHECK-BEYOND 4.4): on each piece of the zero set `Z` of the family's share where `dF ≠ 0`,
`dF = λ·σ(V, ·)` with one number `λ`, and the residue of A's time at `Z` is `1/(C²e_Cλ)`, the same
number at every place of the piece and for every path crossing it** (`BEYOND_GENERAL.md`, section 11,
item 4, derived in `CHECK-BEYOND.md` 4.4; `MATH_FOR_CODEX_1.md`, sections 4, 8 and 9, item 3).

For every finite-dimensional real normed space `E` of places (any number of distance coordinates),
every `C ≠ 0` and `e_C ≠ 0` (the family's one number, `ξ_A = e_C ∂_T`), every field `σ` of bilinear
forms and every velocity field `V` of the family, every open set `U` of places and every nonempty set
`I` of moments (`D = I × U`), with

* `hσ`, `hV`: `σ` and `V` twice continuously differentiable on `U` (HC, HYPOTHESIS past `Z`,
  UNTRACED, NU-8; two
  derivatives, not the three CHECK-BEYOND C17 and REV-14 write: `MATH_FOR_CODEX_1.md`, section 9,
  item 3; no symmetry and no positivity of `σ` is used);
* `hZ`: HZ, no term joins A's time and a place on `D`: `ξ_A♭ ∧ dξ_A♭ = 0` on `I × U`, with
  `ξ_A♭ = −e_C (C² F dT + β)` (HYPOTHESIS past `Z`, UNTRACED; on the side of the platforms, the class of
  Document 6, 3.4 (ii));
* `hS`, `hSZ`: `S` a preconnected set of places of `U` where `F = 0` and `dF ≠ 0` (a piece of `Z` of
  simple zeros; places of `Z` where `dF = 0`: not yet understood, CHECK-BEYOND 4.4);

it gives:

* (o) `e_C · g(∂_T, ·) = −e_C (C² F dT + β)`: the lowered form of `ξ_A` is the form of `hZ`; and
  `f² := −g(ξ_A, ξ_A)/C² = e_C² F` (mathematics on C's description);
* (i) HZ is the pair `F dβ + β ∧ dF = 0` and `β ∧ dβ = 0` on `U` (`wedge12_liftForm_eq_zero_iff`,
  B10.5): this conjunct states the direction from HZ to the pair; both directions, with one
  continuous derivative of `σ` and `V`, in every real normed space, are `family_hz_iff_pair`;
* (ii) one number `λ`, not zero where `S` has a place, with `dF = λ β` at every place of `S`
  (`fderiv_eq_const_smul_on_regular_zero_set`, B10.4; `β ≠ 0` on `Z` because `β(V) = σ(V, V) = C²`
  there, the step here);
* (iii) along every path `γ` through a place `x` of `S` with velocity `v` (and any rate `Ṫ` of `T`):
  its energy factor `e := −g(ξ_A, (Ṫ, v))/C²` is `e_C β(v)/C²` there; `d(f²)/dτ = e_C² λ β(v)` there
  (the chain of derivatives); and where `β(v) ≠ 0` (the path crosses `Z` there), the residue
  `e / (d(f²)/dτ) = 1/(C² e_C λ)` (`residue_same_every_path`, B9): one number for every path and every
  place of the piece.

So the continuation of A's time past `Z` (T4.5) is the same along each piece of simple zeros, for an
arbitrary distribution of energy on HC and HZ. Class: GENERAL (every dimension, every `σ`, `V` of the
class, every open `U`, every piece of simple zeros); no body, shape or place is named; `Z` is named
only as the set where `f² = 0`, and there is no difference between inside and outside `L`. Which of
Einstein's objects it tests: none. The premise of general relativity it touches, as a premise (E3):
one description laid over both sides of `Z` (here the description of a family of observers in free
motion, continued past `Z` with HC and HZ: the burden is on that pair, which no reading past `Z`
carries silently). Members of the class (compiled with `lake env lean` in LEAN-W5's scratch
`Members_W5.lean`): `σ = 0`, `V = 0` (then `F = 1`, `Z` is empty, `S = ∅`); and, with `Z` not empty,
one distance coordinate, `σ(u, w) = u w`, `V(x) = C x`, `U = I = ℝ`: `F = 1 − x²`, `Z = {−1, 1}`,
`S = {1}`, HZ holds, and the theorem gives `λ ≠ 0` with `dF = λβ` there. Gate: G1 Document 11 (folder `doc10`), the residue (CHECK-BEYOND
4.4, C17); G2 B9 gives the last step only; G3 GENERAL; G4 pass (no place singled out); G5 pass; G6
wider than the stub (two derivatives, not three); G7 needed (the continuation of T4.5 for an
arbitrary distribution); G8 N; G9 `CHECK-BEYOND.md` 4.4. -/
theorem residue_same_along_zero_set [FiniteDimensional ℝ E]
    (C eC : ℝ) (hC : C ≠ 0) (heC : eC ≠ 0) (σ : E → E →L[ℝ] E →L[ℝ] ℝ) (V : E → E)
    {U : Set E} (hU : IsOpen U) {I : Set ℝ} (hI : I.Nonempty)
    (hσ : ContDiffOn ℝ 2 σ U) (hV : ContDiffOn ℝ 2 V U)
    (hZ : ∀ q ∈ I ×ˢ U, ∀ X Y Z : ℝ × E,
      wedge12 (liftForm (-eC) (C ^ 2) (familyShare C σ V) (familyForm σ V) q)
        (extDerivOne (liftForm (-eC) (C ^ 2) (familyShare C σ V) (familyForm σ V)) q)
        X Y Z = 0)
    {S : Set E} (hS : IsPreconnected S)
    (hSZ : ∀ x ∈ S, x ∈ U ∧ familyShare C σ V x = 0 ∧ fderiv ℝ (familyShare C σ V) x ≠ 0) :
    -- (o) the lowered form of A's time translation `ξ_A = e_C ∂_T`, and `f² = e_C² F`
    (∀ q Y, eC * familyMetric C σ V q (1, 0) Y =
      liftForm (-eC) (C ^ 2) (familyShare C σ V) (familyForm σ V) q Y) ∧
    (∀ q, -(eC ^ 2 * familyMetric C σ V q (1, 0) (1, 0)) / C ^ 2 =
      eC ^ 2 * familyShare C σ V q.2) ∧
    -- (i) HZ is the pair of identities on `U`
    (∀ x ∈ U, ∀ X Y : E, familyShare C σ V x * extDerivOne (familyForm σ V) x X Y +
      wedge (familyForm σ V x) (fderiv ℝ (familyShare C σ V) x) X Y = 0) ∧
    (∀ x ∈ U, ∀ X Y Z : E,
      wedge12 (familyForm σ V x) (extDerivOne (familyForm σ V) x) X Y Z = 0) ∧
    -- (ii) one number `λ` along `S`, and (iii) the residue along every path
    ∃ lam : ℝ, (S.Nonempty → lam ≠ 0) ∧
      (∀ x ∈ S, fderiv ℝ (familyShare C σ V) x = lam • familyForm σ V x) ∧
      ∀ x ∈ S, ∀ (γ : ℝ → E) (τ₀ T Tdot : ℝ) (v : E), γ τ₀ = x → HasDerivAt γ v τ₀ →
        -(eC * familyMetric C σ V (T, x) (1, 0) (Tdot, v)) / C ^ 2 =
          eC * familyForm σ V x v / C ^ 2 ∧
        HasDerivAt (fun τ => eC ^ 2 * familyShare C σ V (γ τ))
          (eC ^ 2 * lam * familyForm σ V x v) τ₀ ∧
        (familyForm σ V x v ≠ 0 →
          (eC * familyForm σ V x v / C ^ 2) / (eC ^ 2 * lam * familyForm σ V x v) =
            1 / (C ^ 2 * eC * lam)) := by
  have hC2 : C ^ 2 ≠ 0 := pow_ne_zero 2 hC
  have hF2 : ContDiffOn ℝ 2 (familyShare C σ V) U := by
    unfold familyShare
    exact contDiffOn_const.sub (((hσ.clm_apply hV).clm_apply hV).div_const _)
  have hβ2 : ContDiffOn ℝ 2 (familyForm σ V) U := by
    unfold familyForm
    exact hσ.clm_apply hV
  have hβ1 : ContDiffOn ℝ 1 (familyForm σ V) U := hβ2.of_le (by norm_num)
  have hFd : DifferentiableOn ℝ (familyShare C σ V) U := hF2.differentiableOn (by norm_num)
  have hβd : DifferentiableOn ℝ (familyForm σ V) U := hβ2.differentiableOn (by norm_num)
  obtain ⟨hG, hββ⟩ := (wedge12_liftForm_eq_zero_iff hU hI hFd hβd (neg_ne_zero.mpr heC) hC2).mp hZ
  have hβne : ∀ x ∈ U, familyShare C σ V x = 0 → fderiv ℝ (familyShare C σ V) x ≠ 0 →
      familyForm σ V x ≠ 0 := by
    intro x _ hF0 _ hβ0
    have h1 : familyForm σ V x (V x) = 0 := by rw [hβ0]; rfl
    unfold familyForm at h1
    unfold familyShare at hF0
    rw [h1, zero_div, sub_zero] at hF0
    exact one_ne_zero hF0
  obtain ⟨c, hc⟩ := fderiv_eq_const_smul_on_regular_zero_set hU hF2 hβ1 hG hβne hS hSZ
  have hc0 : S.Nonempty → c ≠ 0 := by
    rintro ⟨x, hx⟩ h0
    apply (hSZ x hx).2.2
    rw [hc x hx, h0, zero_smul]
  refine ⟨fun q Y => ?_, fun q => ?_, hG, hββ, c, hc0, hc, ?_⟩
  · simp [familyMetric, liftForm, familyShare, familyForm]
    field_simp
    ring
  · simp [familyMetric, familyShare]
    field_simp
    ring
  · intro x hx γ τ₀ T Tdot v hγ hγd
    have hxU := (hSZ x hx).1
    have hF0 := (hSZ x hx).2.1
    have hl : c ≠ 0 := hc0 ⟨x, hx⟩
    refine ⟨?_, ?_, fun hb => residue_same_every_path C eC c _ hC heC hl hb⟩
    · have hF0' : σ x (V x) (V x) = C ^ 2 := by
        unfold familyShare at hF0
        field_simp at hF0
        linarith
      simp [familyMetric, familyForm, hF0']
      field_simp
      ring
    · have hdiff : DifferentiableAt ℝ (familyShare C σ V) x :=
        (hF2.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)
      have h1 := hdiff.hasFDerivAt
      rw [← hγ] at h1
      have h2 := (h1.comp_hasDerivAt τ₀ hγd).const_mul (eC ^ 2)
      rw [hγ, hc x hx] at h2
      refine h2.congr_deriv ?_
      simp [mul_assoc]

/-- **HZ is exactly the pair of identities on `U`** (`BEYOND_GENERAL.md`, section 11, item 4;
CHECK-BEYOND 4.4: "exactly when"; B10.5, `wedge12_liftForm_eq_zero_iff`): for every real normed space
`E` of places (no finite dimension is used), every `C ≠ 0`, `e_C ≠ 0`, every `σ` and `V` once
continuously differentiable on an open `U` and every nonempty `I`, HZ on `I × U` holds if and only
if `F dβ + β ∧ dF = 0` and `β ∧ dβ = 0` on `U`, with `F = familyShare C σ V`, `β = familyForm σ V`.
Mathematics on C's description. Conjunct (i) of `residue_same_along_zero_set` is its direction from
HZ. Class: GENERAL. -/
theorem family_hz_iff_pair (C eC : ℝ) (hC : C ≠ 0) (heC : eC ≠ 0)
    (σ : E → E →L[ℝ] E →L[ℝ] ℝ) (V : E → E) {U : Set E} (hU : IsOpen U) {I : Set ℝ}
    (hI : I.Nonempty) (hσ : ContDiffOn ℝ 1 σ U) (hV : ContDiffOn ℝ 1 V U) :
    (∀ q ∈ I ×ˢ U, ∀ X Y Z : ℝ × E,
      wedge12 (liftForm (-eC) (C ^ 2) (familyShare C σ V) (familyForm σ V) q)
        (extDerivOne (liftForm (-eC) (C ^ 2) (familyShare C σ V) (familyForm σ V)) q)
        X Y Z = 0) ↔
    ((∀ x ∈ U, ∀ X Y : E, familyShare C σ V x * extDerivOne (familyForm σ V) x X Y +
      wedge (familyForm σ V x) (fderiv ℝ (familyShare C σ V) x) X Y = 0) ∧
      ∀ x ∈ U, ∀ X Y Z : E,
        wedge12 (familyForm σ V x) (extDerivOne (familyForm σ V) x) X Y Z = 0) := by
  have hFd : DifferentiableOn ℝ (familyShare C σ V) U := by
    unfold familyShare
    exact (contDiffOn_const.sub (((hσ.clm_apply hV).clm_apply hV).div_const _)).differentiableOn
      (by norm_num)
  have hβd : DifferentiableOn ℝ (familyForm σ V) U := by
    unfold familyForm
    exact (hσ.clm_apply hV).differentiableOn (by norm_num)
  exact wedge12_liftForm_eq_zero_iff hU hI hFd hβd (neg_ne_zero.mpr heC) (pow_ne_zero 2 hC)

end ZeroSet

end Proofs.General.Beyond

/-! ## The axioms of every theorem -/

#print axioms Proofs.General.Beyond.platform_time_rate
#print axioms Proofs.General.Beyond.rate_sign
#print axioms Proofs.General.Beyond.nothing_moves_against_body
#print axioms Proofs.General.Beyond.nothing_moves_against
#print axioms Proofs.General.Beyond.value_taken_before
#print axioms Proofs.General.Beyond.value_taken_after
#print axioms Proofs.General.Beyond.two_places_one_value
#print axioms Proofs.General.Beyond.time_without_bound_before
#print axioms Proofs.General.Beyond.time_without_bound_after
#print axioms Proofs.General.Beyond.time_without_bound_at_simple_zero
#print axioms Proofs.General.Beyond.family_description_det
#print axioms Proofs.General.Beyond.residue_same_every_path
#print axioms Proofs.General.Beyond.ncard_one_of_unique
#print axioms Proofs.General.Beyond.ncard_zero_of_none
#print axioms Proofs.General.Beyond.signed_count_rising
#print axioms Proofs.General.Beyond.signed_count_falling
#print axioms Proofs.General.Beyond.signed_count_crossing
#print axioms Proofs.General.Beyond.signed_crossings
#print axioms Proofs.General.Beyond.fderiv_eq_sum_pd
#print axioms Proofs.General.Beyond.lowered_chr_zero
#print axioms Proofs.General.Beyond.energy_factor_rate_zero
#print axioms Proofs.General.Beyond.energy_factor_constant_straightest
#print axioms Proofs.General.Beyond.lowered_chr_zero_of_det
#print axioms Proofs.General.Beyond.energy_factor_rate_zero_of_differentiable
#print axioms Proofs.General.Beyond.energy_factor_constant_of_differentiable
#print axioms Proofs.General.Beyond.residue_same_along_zero_set
#print axioms Proofs.General.Beyond.family_hz_iff_pair
