import Mathlib
import Proofs.HiddenStaticConstant.Basic
import Proofs.HiddenStaticConstant.WorkedFall
import Proofs.HiddenStaticConstant.StaticConstant
import Proofs.HiddenStaticConstant.FunctionPutBack
import Proofs.HiddenStaticConstant.Schwarzschild

/-!
# PROOF-3 · CountFromConservation: the update at every step, D8, and the headline theorem

Module `Proofs.HiddenStaticConstant.CountFromConservation`. Imports Mathlib and the pieces
`Basic`, `WorkedFall` (`FrozenReadingKeepsCount`), `StaticConstant` (T3.6), `FunctionPutBack`
(T3.13) and `Schwarzschild` (`ContinuedFormKeepsCount`), which the headline theorem joins.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The premise formalized here is the update at every step. In the file's words (section 11):
"What belongs in its place is a function of the frame: the count as each frame reads it,
`𝓜_enc/f`, with each frame's own clock and ruler, updated by f · dr at every step (Section 4,
statements 1, 2 and 4)". The author, 29 November 2026 (msg_835): "We should show that it fails
as soon as the frame of reference of the object whose motion we're calculating changes and we
don't update it." Along the motion of the object whose motion is calculated, the frame at its
place changes. Its clock and ruler update by the f · dr step: `ClockStep`, premise 3's clock step
with statement 4's ruler. The count that its law of gravity holds updates as every reading of that
frame does (statement 1): `d ln m = −d ln f = −g_hold dℓ/c²`. That is `UpdatedEveryStep`.

The count `M` is the complete count throughout: every energy inside the closed surface, every
source of potential energy included, each once.

* The strongest form of the failure (the Iron Man protocol): `not_updated_count_fails`. A count
  held at one frame's reading and not updated, read in a frame whose clock differs by the f · dr
  integral `I = ln(f₁/f₂)`, falls short of the count by exactly `M (1 − e^{−I})`. That is zero only
  if `I = 0`, and its first nonvanishing order is `M I`. The far constant is the case where the
  first frame is A's.
* `static_constant_fails_update`: the constant satisfies the update only where no frame needs a
  force.
* `function_is_updated`, `update_yields_countCloses`: the count as each frame reads it satisfies
  the update, and the update with the far value yields D8.
* T3.7, T3.8, T3.14, T3.15 and the headline theorem H, with D8 now a consequence of the update
  premise; and `static_constant_breaks_update`, the headline in the update's own terms.
-/

open Real Filter Topology

namespace Proofs.KnownFalse.HiddenStaticConstant

/-! ## 1. The update at every step -/

/-- The update at every step (the file's section 11; the paper's Section 4, statement 1): along the
object's motion the count `m` that the law of the frame at `r` holds changes as every reading of
that frame does, `d ln m = −d ln f`; with `f' = g_hold/c²` (the clock step with the ruler) this is
`m' = −m (g_hold/c²)/f`. -/
def UpdatedEveryStep (S : Setting) (f g m : ℝ → ℝ) (r₀ : ℝ) : Prop :=
  ∀ r, r₀ < r → HasDerivAt m (-(m r) * (g r / S.c ^ 2) / f r) r

theorem exp_neg_le_quadratic (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have hmono : MonotoneOn (fun y => 1 - y + y ^ 2 / 2 - Real.exp (-y)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (by fun_prop : Continuous fun y : ℝ => 1 - y + y ^ 2 / 2 - Real.exp (-y)).continuousOn
    · exact (by fun_prop : Differentiable ℝ fun y : ℝ => 1 - y + y ^ 2 / 2 - Real.exp (-y))
        |>.differentiableOn
    · intro y _
      have hd : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2 - Real.exp (-y))
          (-1 + y + Real.exp (-y)) y := by
        have h1 := ((hasDerivAt_id' y).neg.exp)
        have h2 := (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)).add
          ((hasDerivAt_pow 2 y).div_const 2)).sub h1
        convert h2 using 1
        simp
      rw [hd.deriv]
      have := Real.add_one_le_exp (-y)
      linarith
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp at this
  linarith

/-- The strongest form of the failure. A count held at the reading of the frame where the clock
runs at `f₁`, `M/f₁`, and not updated, is read in the frame where the clock runs at `f₂`. There it
counts `f₂ (M/f₁)` in A's units, and it falls short of the count `M` by exactly `M (1 − e^{−I})`,
with `I = ln(f₁/f₂)` the integral of f · dr between the two frames. The shortfall is zero only if
`f₁ = f₂`, that is, for no change of frame with a nonzero f · dr. For `f₂ ≤ f₁` (a step inward) it
lies between `M I − M I²/2` and `M I`: its first nonvanishing order is `M I`. With the update the
reading is `M/f₂`, and it counts `M` exactly. -/
theorem not_updated_count_fails (S : Setting) (f₁ f₂ : ℝ) (h₁ : 0 < f₁) (h₂ : 0 < f₂) :
    S.M - f₂ * (S.M / f₁) = S.M * (1 - Real.exp (-Real.log (f₁ / f₂))) ∧
    (S.M - f₂ * (S.M / f₁) = 0 ↔ f₁ = f₂) ∧
    (f₂ ≤ f₁ → S.M * Real.log (f₁ / f₂) - S.M * Real.log (f₁ / f₂) ^ 2 / 2 ≤
        S.M - f₂ * (S.M / f₁) ∧ S.M - f₂ * (S.M / f₁) ≤ S.M * Real.log (f₁ / f₂)) ∧
    f₂ * (S.M / f₂) = S.M := by
  have hM := S.hM
  have hx : 0 < f₁ / f₂ := div_pos h₁ h₂
  have hexp : Real.exp (-Real.log (f₁ / f₂)) = f₂ / f₁ := by
    rw [Real.exp_neg, Real.exp_log hx, inv_div]
  have hdef : S.M - f₂ * (S.M / f₁) = S.M * (1 - f₂ / f₁) := by field_simp
  refine ⟨by rw [hexp, hdef], ?_, ?_, by field_simp⟩
  · rw [hdef]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h3 | h3
      · linarith
      · have : f₂ / f₁ = 1 := by linarith
        rw [div_eq_one_iff_eq h₁.ne'] at this
        exact this.symm
    · intro h; rw [h, div_self h₂.ne']; ring
  · intro hle
    have hI : 0 ≤ Real.log (f₁ / f₂) := Real.log_nonneg ((one_le_div h₂).mpr hle)
    have hlow := Real.add_one_le_exp (-Real.log (f₁ / f₂))
    have hup := exp_neg_le_quadratic (Real.log (f₁ / f₂)) hI
    rw [hexp] at hlow hup
    rw [hdef]
    constructor
    · nlinarith
    · nlinarith

/-- The constant satisfies the update only where no frame needs a force: wherever `g_hold ≠ 0`
it fails the update at that step. -/
theorem static_constant_fails_update (S : Setting) (f g : ℝ → ℝ) (r₀ : ℝ)
    (hpos : ∀ r, r₀ < r → 0 < f r) (hupd : UpdatedEveryStep S f g (staticConstant S) r₀) :
    ∀ r, r₀ < r → g r = 0 := by
  intro r hr
  have h1 := hupd r hr
  have h2 : HasDerivAt (staticConstant S) 0 r := hasDerivAt_const r S.M
  have h3 := h1.unique h2
  have hf := (hpos r hr).ne'
  have hc := S.hc.ne'
  have hM := S.hM.ne'
  simp only [staticConstant] at h3
  field_simp at h3
  have h4 : S.M * g r = 0 := by linarith
  rcases mul_eq_zero.mp h4 with h5 | h5
  · exact absurd h5 hM
  · exact h5

/-- The count as each frame reads it satisfies the update at every step. -/
theorem function_is_updated (S : Setting) (f g : ℝ → ℝ) (r₀ : ℝ)
    (hpos : ∀ r, r₀ < r → 0 < f r) (hstep : ClockStep S f g r₀) :
    UpdatedEveryStep S f g (countRead S f) r₀ := by
  intro r hr
  have hf := (hpos r hr).ne'
  have h := (hstep r hr).inv hf
  have h2 := h.const_mul S.M
  unfold countRead
  convert h2 using 1
  · funext x; simp [div_eq_mul_inv]
  · field_simp

/-- D8 from the update at every step: with the update, the law's count far away the far count
(Newton's law far away) and the clock at A's rate far away, the count closes at every place. -/
theorem update_yields_countCloses (S : Setting) (f g m : ℝ → ℝ) (r₀ : ℝ) (hr₀ : 0 ≤ r₀)
    (hpos : ∀ r, r₀ < r → 0 < f r) (hstep : ClockStep S f g r₀)
    (hupd : UpdatedEveryStep S f g m r₀) (hlaw : LawOfGravity S m g r₀)
    (hfar : FarNormalized f) (hN : NewtonFarAway S g) :
    CountCloses S f m r₀ := by
  have hu : ∀ r, r₀ < r → HasDerivAt (fun x => m x * f x) 0 r := by
    intro r hr
    have h := (hupd r hr).mul (hstep r hr)
    have hf := (hpos r hr).ne'
    convert h using 1
    field_simp
    ring
  have hlim : Tendsto (fun x => m x * f x) atTop (𝓝 S.M) := by
    have h := count_closes_far_away S f m g r₀ hr₀ hlaw hfar hN
    refine (tendsto_congr' ?_).mp h
    filter_upwards with x
    simp [toA, mul_comm]
  have heq := eqOn_of_hasDerivAt_of_tendsto r₀ S.M (fun x => m x * f x) (fun _ => S.M)
    (fun _ => 0) hu (fun r _ => hasDerivAt_const r S.M) hlim tendsto_const_nhds
  intro r hr
  have h := heq r hr
  simp only [toA]
  linarith [h, mul_comm (m r) (f r)]

/-- D8 and the update are one statement here: under the clock step, a count closes at every
place exactly when it is the count as each frame reads it, which satisfies the update. -/
theorem countCloses_iff_updated (S : Setting) (f g m : ℝ → ℝ) (r₀ : ℝ) (hr₀ : 0 ≤ r₀)
    (hpos : ∀ r, r₀ < r → 0 < f r) (hstep : ClockStep S f g r₀)
    (hlaw : LawOfGravity S m g r₀) (hfar : FarNormalized f) (hN : NewtonFarAway S g) :
    CountCloses S f m r₀ ↔ UpdatedEveryStep S f g m r₀ := by
  constructor
  · intro h r hr
    have hm : ∀ x, r₀ < x → m x = countRead S f x :=
      (countCloses_iff_law_holds_countRead S f m r₀ (fun x hx => (hpos x hx).ne')).mp h
    have hev : countRead S f =ᶠ[𝓝 r] m := by
      filter_upwards [Ioi_mem_nhds hr] with x hx using (hm x hx).symm
    have h2 := (function_is_updated S f g r₀ hpos hstep r hr).congr_of_eventuallyEq hev.symm
    rw [hm r hr]
    exact h2
  · intro hupd
    exact update_yields_countCloses S f g m r₀ hr₀ hpos hstep hupd hlaw hfar hN

/-! ## 2. The theorems that waited for D8 -/

/-- U-2 on Einstein's side, as a statement (never assumed). -/
def StaticConstantKeepsCount (S : Setting) : Prop :=
  ∃ (r₀ : ℝ) (f g : ℝ → ℝ), ClockStep S f g r₀ ∧ LawOfGravity S (staticConstant S) g r₀ ∧
    CountCloses S f (staticConstant S) r₀

/-- T3.7. With one number in every frame's law, the count closes only where no frame needs a
force. -/
theorem static_count_closes_only_without_gravity (S : Setting) (r₀ : ℝ) (f g : ℝ → ℝ)
    (hstep : ClockStep S f g r₀) (hcount : CountCloses S f (staticConstant S) r₀) :
    ∀ r, r₀ < r → f r = 1 ∧ g r = 0 := by
  have hM := S.hM.ne'
  have hf1 : ∀ r, r₀ < r → f r = 1 := by
    intro r hr
    have h := hcount r hr
    simp only [toA, staticConstant] at h
    have h2 : (f r - 1) * S.M = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact absurd h3 hM
  intro r hr
  refine ⟨hf1 r hr, ?_⟩
  have hev : f =ᶠ[𝓝 r] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using hf1 x hx
  have h1 := (hstep r hr).congr_of_eventuallyEq hev.symm
  have h2 := h1.unique (hasDerivAt_const r (1 : ℝ))
  have hc := S.hc.ne'
  field_simp at h2
  linarith

/-- T3.8. U-2 on Einstein's side, proved false. -/
theorem not_staticConstantKeepsCount (S : Setting) : ¬ StaticConstantKeepsCount S := by
  rintro ⟨r₀, f, g, hstep, hlaw, hcount⟩
  have h := static_count_closes_only_without_gravity S r₀ f g hstep hcount
  set r := max r₀ 0 + 1 with hrdef
  have hr : r₀ < r := by rw [hrdef]; linarith [le_max_left r₀ 0]
  have hr0 : 0 < r := by rw [hrdef]; linarith [le_max_right r₀ 0]
  have hg := (h r hr).2
  rw [hlaw r hr] at hg
  simp only [staticConstant] at hg
  have : 0 < S.G * S.M / r ^ 2 := by have := S.hG; have := S.hM; positivity
  linarith

/-- The headline in the update's own terms: one number in every frame's law, with the clock step
and the update at every step, is contradictory. -/
theorem static_constant_breaks_update (S : Setting) :
    ¬ ∃ (r₀ : ℝ) (f g : ℝ → ℝ), (∀ r, r₀ < r → 0 < f r) ∧ ClockStep S f g r₀ ∧
      LawOfGravity S (staticConstant S) g r₀ ∧ UpdatedEveryStep S f g (staticConstant S) r₀ := by
  rintro ⟨r₀, f, g, hpos, _, hlaw, hupd⟩
  have h := static_constant_fails_update S f g r₀ hpos hupd
  set r := max r₀ 0 + 1 with hrdef
  have hr : r₀ < r := by rw [hrdef]; linarith [le_max_left r₀ 0]
  have hr0 : 0 < r := by rw [hrdef]; linarith [le_max_right r₀ 0]
  have hg := h r hr
  rw [hlaw r hr] at hg
  simp only [staticConstant] at hg
  have : 0 < S.G * S.M / r ^ 2 := by have := S.hG; have := S.hM; positivity
  linarith

/-- T3.14. With the count as each frame reads it in its law, the count closes, and the force on a
held probe counted in A's units is Newton's law with the complete count. -/
theorem function_keeps_count (S : Setting) (f g : ℝ → ℝ) (hpos : ∀ r, S.L < r → 0 < f r)
    (hlaw : LawOfGravity S (countRead S f) g S.L) :
    CountCloses S f (countRead S f) S.L ∧ ∀ r, S.L < r → f r * g r = S.G * S.M / r ^ 2 :=
  ⟨fun r hr => toA_countRead S f r (hpos r hr).ne',
    function_counted_force_is_newton S f g hpos hlaw⟩

/-- T3.15. The steps with the constant alone are satisfiable; the steps with the function and the
count are satisfiable; the constant with the count is not. -/
theorem einstein_static_constant_breaks_count (S : Setting) :
    (∃ f g : ℝ → ℝ, ClockStep S f g S.L ∧ LawOfGravity S (staticConstant S) g S.L ∧
      FarNormalized f) ∧
    (∃ f g : ℝ → ℝ, (∀ r, S.L < r → 0 < f r) ∧ ClockStep S f g S.L ∧
      LawOfGravity S (countRead S f) g S.L ∧ FarNormalized f ∧
      CountCloses S f (countRead S f) S.L) ∧
    ¬ StaticConstantKeepsCount S := by
  have hL := L_pos S
  obtain ⟨⟨hs1, hs2, hs3⟩, _⟩ := static_constant_clock S
  obtain ⟨⟨hf1, hf2, hf3⟩, _⟩ := function_clock S
  have hfpos : ∀ r, S.L < r → 0 < fdrClock S r := by
    intro r hr
    have hr0 : 0 < r := hL.trans hr
    exact Real.sqrt_pos.mpr (by rw [sub_pos, div_lt_one hr0]; exact hr)
  refine ⟨⟨staticClock S, _, fun r hr => hs1 r (hL.trans hr), fun r hr => hs2 r (hL.trans hr),
    hs3⟩, ⟨fdrClock S, _, hfpos, hf1, hf2, hf3, ?_⟩, not_staticConstantKeepsCount S⟩
  exact (function_keeps_count S (fdrClock S) _ hfpos hf2).1

/-- H. U-2 is false: the hidden static constant does not keep the count, in Einstein's derivation
and in Schwarzschild's solution. -/
theorem hidden_static_constant_does_not_keep_count (S : Setting) :
    ¬ FrozenReadingKeepsCount ∧ ¬ StaticConstantKeepsCount S ∧
    ∀ e : ℝ, ¬ ContinuedFormKeepsCount S e :=
  ⟨not_frozenReadingKeepsCount, not_staticConstantKeepsCount S,
    fun e => schwarzschild_continuation_keeps_no_count S e⟩

/-! ## Axioms -/

#print axioms exp_neg_le_quadratic
#print axioms not_updated_count_fails
#print axioms static_constant_fails_update
#print axioms function_is_updated
#print axioms update_yields_countCloses
#print axioms countCloses_iff_updated
#print axioms static_count_closes_only_without_gravity
#print axioms not_staticConstantKeepsCount
#print axioms static_constant_breaks_update
#print axioms function_keeps_count
#print axioms einstein_static_constant_breaks_count
#print axioms hidden_static_constant_does_not_keep_count

end Proofs.KnownFalse.HiddenStaticConstant
