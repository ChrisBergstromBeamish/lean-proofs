import Mathlib
import Proofs.FieldEquations.SameClock

/-!
# Any clock: the clock rate at any place, from the integral of f · dr

Module `Proofs.AnyClock` (GEN-1, part A: the obligation O3 of the audit AUDIT-G, 3 December 2026).
Imports Mathlib and `Proofs.FieldEquations.SameClock`, and uses its result
`tendsto_fdr_integral_atTop` as it is.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`.
Its last section prints the axioms of every theorem.

The author (3 December 2026): "Every single proof needs to be in the general case." And: "Every
lean proof must prove that it is general." Every result here is general (the independent review
REV-7, 3 December 2026). The results O1 and O4 that were first written in this module are stated
for round, still arrangements only; they are not general, and they are not in the library
(the author, msg_1199). Their general forms are Lean proofs still to come with Document 6.

## The claims

* **O3, the clock rate at any place.** `clock_eq_exp_neg_fdr_integral`: for every clock `f > 0`
  along a path, written as a function of the path's real parameter `s` from `a` out to infinite
  distance, with the clock step `f′ = g/c²` along the path, `g/(c² f)` continuous there and
  `f → 1` at infinite distance: the integral of f · dr from `a` out to infinite distance has a
  limit `I`, and a real number is that limit exactly when `f(a) = exp(−I)`. Corollaries:
  `clock_compare_one_iff_fdr_integral` (`f(a) < 1 ⟺ I > 0`, `f(a) = 1 ⟺ I = 0`,
  `f(a) > 1 ⟺ I < 0`); `clock_lt_one_of_g_pos` (if `g > 0` along the path, then `f < 1` at every
  place of it; this one needs neither `f > 0` nor the continuity).
* **O3 along any path, in any arrangement.** `clock_eq_exp_neg_fdr_integral_path`: the same for a
  clock rate `f` defined on space, with the clock step `∇f = g/c²` at the places of any path `γ`
  that goes out to infinite distance. Space is any real normed space: the three distance
  coordinates of the documents (the author's allowed specific case) are one instance, and so is
  any other number of them. Nothing in the statement names a body, a centre, a shape, a number of
  bodies or a region; any arrangement of the energy is covered.

## Premises, with their labels

* The clock step (`f′ = g/c²` along the path): DERIVED from A3.1 and A3.2
  (`clockStep_from_conservation`, `Proofs\General\Clock.lean`), with `g = f·w`, `w` the work per
  unit rest amount that the observer on the platform reads; no ruler enters. Its earlier reading
  with the ruler, `d ln f = g dℓ/c²` with `dℓ = dr/f`, reads `g` as the accelerometer reading laid
  on the grid and needs `h⁻¹(n, n) = f²` (premise 3, HINT; not derived); no statement here needs it.
* `f → 1` at infinite distance: DEFINITION (the units of the observer A at infinite distance).
* A positive clock rate (the main form and corollary 1) and the continuity of `g/(c² f)` (so that
  the integral is defined): mathematics.

General relativity: no statement of it is a premise, and none is used.

## What this module does not show

* Which clock the energy of a given arrangement gives: that is result 6.1 of Document 6.
* Anything about places from which no path with a positive clock rate goes out to infinite
  distance.
-/

open Filter Topology

namespace Proofs.AnyClock

open Proofs.FieldEquations

/-! ## 1. The clock rate from the integral of f · dr -/

/-- **O3.** For every clock `f > 0` on `[a, ∞)` with the clock step `f′ = g/c²`, `g/(c² f)`
continuous on `[a, ∞)`, and `f → 1` as `r → ∞`: the integral of f · dr from `a` to `b`,
`∫ₐᵇ g/(c² f) dr`, has a limit as `b → ∞`; and for every real `I`, `I` is that limit exactly when
`f(a) = exp(−I)`. -/
theorem clock_eq_exp_neg_fdr_integral (f g : ℝ → ℝ) (c a : ℝ)
    (hstep : ∀ s, a ≤ s → HasDerivAt f (g s / c ^ 2) s)
    (hpos : ∀ s, a ≤ s → 0 < f s)
    (hk : ContinuousOn (fun s => g s / (c ^ 2 * f s)) (Set.Ici a))
    (hfar : Tendsto f atTop (𝓝 1)) :
    (∃ I, Tendsto (fun b => ∫ s in a..b, g s / (c ^ 2 * f s)) atTop (𝓝 I)) ∧
      ∀ I, (Tendsto (fun b => ∫ s in a..b, g s / (c ^ 2 * f s)) atTop (𝓝 I) ↔
        f a = Real.exp (-I)) := by
  have h := tendsto_fdr_integral_atTop f g c a hstep hpos hk hfar
  have hfa := hpos a le_rfl
  refine ⟨⟨_, h⟩, fun I => ⟨fun hI => ?_, fun he => ?_⟩⟩
  · have hu := tendsto_nhds_unique h hI
    rw [← hu, neg_neg, Real.exp_log hfa]
  · have hI : -Real.log (f a) = I := by rw [he, Real.log_exp, neg_neg]
    rw [← hI]
    exact h

/-- **O3, corollary 1.** With the hypotheses of O3 and `I` the limit of the integral of f · dr from
`a` out to infinite distance: `f(a) < 1` exactly when `I > 0`, `f(a) = 1` exactly when `I = 0`,
and `f(a) > 1` exactly when `I < 0`. -/
theorem clock_compare_one_iff_fdr_integral (f g : ℝ → ℝ) (c a : ℝ)
    (hstep : ∀ s, a ≤ s → HasDerivAt f (g s / c ^ 2) s)
    (hpos : ∀ s, a ≤ s → 0 < f s)
    (hk : ContinuousOn (fun s => g s / (c ^ 2 * f s)) (Set.Ici a))
    (hfar : Tendsto f atTop (𝓝 1)) (I : ℝ)
    (hI : Tendsto (fun b => ∫ s in a..b, g s / (c ^ 2 * f s)) atTop (𝓝 I)) :
    (f a < 1 ↔ 0 < I) ∧ (f a = 1 ↔ I = 0) ∧ (1 < f a ↔ I < 0) := by
  have he := ((clock_eq_exp_neg_fdr_integral f g c a hstep hpos hk hfar).2 I).mp hI
  rw [he, Real.exp_lt_one_iff, Real.exp_eq_one_iff, Real.one_lt_exp_iff]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
    linarith

/-- **O3, corollary 2.** For every clock `f` with the clock step `f′ = g/c²` on `[a, ∞)`, `c ≠ 0`,
`g > 0` on `[a, ∞)`, and `f → 1` as the parameter goes to infinity: `f(r) < 1` at every `r ≥ a`. -/
theorem clock_lt_one_of_g_pos (f g : ℝ → ℝ) (c a : ℝ) (hc : c ≠ 0)
    (hstep : ∀ s, a ≤ s → HasDerivAt f (g s / c ^ 2) s)
    (hg : ∀ s, a ≤ s → 0 < g s) (hfar : Tendsto f atTop (𝓝 1)) :
    ∀ r, a ≤ r → f r < 1 := by
  have hmono : StrictMonoOn f (Set.Ici a) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici a)
    · exact fun s hs => (hstep s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hs' : a ≤ s := le_of_lt hs
      rw [(hstep s hs').deriv]
      exact div_pos (hg s hs') (by positivity)
  intro r hr
  have hr1 : r + 1 ∈ Set.Ici a := by
    simp only [Set.mem_Ici]
    linarith
  have h1 : f r < f (r + 1) := hmono hr hr1 (by linarith)
  have h2 : f (r + 1) ≤ 1 := by
    apply ge_of_tendsto hfar
    filter_upwards [eventually_ge_atTop (r + 1)] with b hb
    have hb' : b ∈ Set.Ici a := by
      simp only [Set.mem_Ici]
      linarith
    exact hmono.monotoneOn hr1 hb' hb
  linarith

/-- **O3 along any path, in any arrangement.** For every real normed space `E` of places (the
three distance coordinates of the documents are one instance), every clock rate `f` on `E` and
every acceleration `g` that holds an observer on a platform, and every path `γ` with velocity `γ′`
that goes out to infinite distance from `γ a`: with the clock step `∇f = g/c²` at the places of
the path, a positive clock rate there, `g(γ s)(γ′ s)/(c² f(γ s))` continuous on `[a, ∞)` and
`f → 1` at infinite distance, the integral of f · dr along the path has a limit `I`, and a real
number is that limit exactly when `f(γ a) = exp(−I)`. A substitution into
`clock_eq_exp_neg_fdr_integral` by the derivative of a composite function (the review REV-7,
scratch (6)). -/
theorem clock_eq_exp_neg_fdr_integral_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : E → ℝ) (g : E → E →L[ℝ] ℝ) (γ γ' : ℝ → E) (a : ℝ)
    (hγ : ∀ s, a ≤ s → HasDerivAt γ (γ' s) s)
    (hstep : ∀ s, a ≤ s → HasFDerivAt f ((1 / c ^ 2) • g (γ s)) (γ s))
    (hpos : ∀ s, a ≤ s → 0 < f (γ s))
    (hk : ContinuousOn (fun s => g (γ s) (γ' s) / (c ^ 2 * f (γ s))) (Set.Ici a))
    (hfar : Tendsto f (cocompact E) (𝓝 1))
    (hγfar : Tendsto γ atTop (cocompact E)) :
    (∃ I, Tendsto (fun b => ∫ s in a..b, g (γ s) (γ' s) / (c ^ 2 * f (γ s))) atTop (𝓝 I)) ∧
      ∀ I, (Tendsto (fun b => ∫ s in a..b, g (γ s) (γ' s) / (c ^ 2 * f (γ s))) atTop (𝓝 I) ↔
        f (γ a) = Real.exp (-I)) := by
  have hstep' : ∀ s, a ≤ s → HasDerivAt (f ∘ γ) (g (γ s) (γ' s) / c ^ 2) s := by
    intro s hs
    have h := (hstep s hs).comp_hasDerivAt s (hγ s hs)
    convert h using 1
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  exact clock_eq_exp_neg_fdr_integral (f ∘ γ) (fun s => g (γ s) (γ' s)) c a
    hstep' hpos hk (hfar.comp hγfar)

end Proofs.AnyClock

/-! ## 2. The axioms of every theorem -/

#print axioms Proofs.AnyClock.clock_eq_exp_neg_fdr_integral
#print axioms Proofs.AnyClock.clock_compare_one_iff_fdr_integral
#print axioms Proofs.AnyClock.clock_lt_one_of_g_pos
#print axioms Proofs.AnyClock.clock_eq_exp_neg_fdr_integral_path
