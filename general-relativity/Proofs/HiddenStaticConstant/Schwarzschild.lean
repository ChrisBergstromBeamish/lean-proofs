import Mathlib
import Proofs.HiddenStaticConstant.Basic
import Proofs.HiddenStaticConstant.FunctionPutBack

/-!
# PROOF-2 · Schwarzschild: the continuation keeps no count inside `L` (S1), and the correction (S2)

Module `Proofs.HiddenStaticConstant.Schwarzschild` (PROOF-2, piece 5). Imports Mathlib,
`Proofs.HiddenStaticConstant.Basic` and `Proofs.HiddenStaticConstant.FunctionPutBack`; the last
only for T4.13, which uses T3.13's uniqueness (the contract's dependency).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

One body. Its count `M` is the complete count (`Setting.M`): every energy inside the closed
surface, its gravitational self-binding and every other potential energy included, each once.
The free body's count `e = γ f` is its complete count per unit of its rest energy (premise 3).

The comparison side (Section 7 of the paper): `schwF` is Schwarzschild's `F = 1 + C/r` with
`C = −2GM/c²`, one constant for every frame (part 9), which parts 15 to 17 carry to every `r > 0`;
`schwMetric` is the continued form on the `(t, r)` plane; the continued law of free motion
`(dr/dτ)² = c²(e² − 1 + L/r)` enters as a hypothesis. None of these is a premise of a result.

* S1: T4.1 `continued_no_frame_at_rest`, T4.2 `continued_conserved_e_is_momentum`,
  T4.3 `continued_law_count`, T4.4 `continued_law_count_unit_ruler`,
  T4.5 `continued_count_not_constant_any_ruler`, T4.6 `one_scale_loophole`,
  T4.7 `continued_instance`, T4.8 `schwarzschild_continuation_keeps_no_count`.
* S2: T4.9 `premise7_two_complex_solutions`, T4.10 `one_law_keeps_count`,
  T4.11 `ruler_scale_fixed_by_premise8`, T4.12 `one_law_turn`,
  T4.13 `schwarzschild_lines_from_count`.
-/

open Real Filter Topology

namespace Proofs.KnownFalse.HiddenStaticConstant

/-- Section 7, part 9: `F = 1 + C/r`, `C = −2GM/c²`, one constant for every frame; parts 15 to 17
carry the same form, with the same constant, to every `r > 0`. Comparison side. -/
noncomputable def schwF (S : Setting) (r : ℝ) : ℝ := 1 - S.L / r

/-- The continued form on the `(t, r)` plane: `ds² = −F c² dt² + dr² / F`. Comparison side. -/
noncomputable def schwMetric (S : Setting) (r : ℝ) (v w : ℝ × ℝ) : ℝ :=
  -(schwF S r) * S.c ^ 2 * v.1 * w.1 + v.2 * w.2 / schwF S r

/-- `ξ = ∂_t`. -/
def xi : ℝ × ℝ := (1, 0)

theorem schwF_neg (S : Setting) (r : ℝ) (h0 : 0 < r) (hL : r < S.L) : schwF S r < 0 := by
  have : 1 < S.L / r := (one_lt_div h0).mpr hL
  unfold schwF; linarith

theorem inside_pos (S : Setting) (r : ℝ) (h0 : 0 < r) (hL : r < S.L) : 0 < S.L / r - 1 := by
  have : 1 < S.L / r := (one_lt_div h0).mpr hL
  linarith

/-- T4.1. Inside `L`, in the continued form: no frame can be held at rest (`α² F = 1` has no
real `α`), no real clock rate exists with which a frame could read the count as `M/f`, and no
multiple of `ξ` is a four-velocity. -/
theorem continued_no_frame_at_rest (S : Setting) (r : ℝ) (h0 : 0 < r) (hL : r < S.L) :
    (¬ ∃ α : ℝ, α ^ 2 * schwF S r = 1) ∧ (¬ ∃ f : ℝ, f ^ 2 = schwF S r) ∧
    ∀ α : ℝ, schwMetric S r (α • xi) (α • xi) ≠ -S.c ^ 2 := by
  have hF := schwF_neg S r h0 hL
  have hc := S.hc
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨α, hα⟩
    nlinarith [sq_nonneg α]
  · rintro ⟨f, hf⟩
    nlinarith [sq_nonneg f]
  · intro α h
    simp only [schwMetric, xi, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
      zero_div, add_zero] at h
    have hneg : 0 ≤ -schwF S r := by linarith
    have h1 : 0 ≤ (-schwF S r) * (S.c ^ 2 * (α * α)) :=
      mul_nonneg hneg (mul_nonneg (sq_nonneg _) (mul_self_nonneg α))
    linarith [h1, pow_pos hc 2]

/-- T4.2. Inside `L`, `ξ` is spacelike, and the conserved quantity `−p · ξ` is `c k` times the
component of `p` along the unit spacelike `s = ξ/(c k)`, `k = √(L/r − 1)`: a component of
momentum. -/
theorem continued_conserved_e_is_momentum (S : Setting) (r : ℝ) (h0 : 0 < r) (hL : r < S.L) :
    let k := Real.sqrt (S.L / r - 1)
    let s : ℝ × ℝ := (1 / (S.c * k), 0)
    schwMetric S r xi xi = S.c ^ 2 * (S.L / r - 1) ∧ 0 < schwMetric S r xi xi ∧
    schwMetric S r s s = 1 ∧ ∀ p : ℝ × ℝ, schwMetric S r p xi = S.c * k * schwMetric S r p s := by
  intro k s
  have hx := inside_pos S r h0 hL
  have hk : 0 < k := Real.sqrt_pos.mpr hx
  have hk2 : k ^ 2 = S.L / r - 1 := Real.sq_sqrt hx.le
  have hc := S.hc
  have hF : schwF S r = -(S.L / r - 1) := by unfold schwF; ring
  have hFne : schwF S r ≠ 0 := by rw [hF]; linarith
  have h1 : schwMetric S r xi xi = S.c ^ 2 * (S.L / r - 1) := by
    simp only [schwMetric, xi, hF]; ring
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h1]; positivity
  · simp only [schwMetric, s, hF]
    rw [← hk2]
    field_simp
    ring
  · intro p
    simp only [schwMetric, xi, s]
    field_simp
    ring

/-- T4.3. Read by a frame at rest inside `L` with any real ruler `dℓ = λ dr / k`, `λ > 0`, and
special relativity at one place (`γ² = 1 + (dℓ/dτ)²/c²`), the continued law of free motion gives
the count `q = γ k` with `q² = λ² e² + (1 + λ²) k²`. -/
theorem continued_law_count (S : Setting) (r e lam γ v : ℝ) (h0 : 0 < r) (hL : r < S.L)
    (hlam : 0 < lam)
    (hcont : v ^ 2 = S.c ^ 2 * (e ^ 2 - 1 + S.L / r))
    (hSR : γ ^ 2 = 1 + (lam / Real.sqrt (S.L / r - 1)) ^ 2 * v ^ 2 / S.c ^ 2) :
    (γ * Real.sqrt (S.L / r - 1)) ^ 2 = lam ^ 2 * e ^ 2 + (1 + lam ^ 2) * (S.L / r - 1) := by
  have hx := inside_pos S r h0 hL
  have hk2 : Real.sqrt (S.L / r - 1) ^ 2 = S.L / r - 1 := Real.sq_sqrt hx.le
  have hc := S.hc.ne'
  have hxne := hx.ne'
  rw [mul_pow, hSR, div_pow, hk2, hcont]
  field_simp
  ring

/-- T4.4. With the ruler at the real size of the clock rate (`λ = 1`): the count along the
continued law is `√(e² + 2(L/r − 1))`, above `e` at every `r < L`. -/
theorem continued_law_count_unit_ruler (S : Setting) (r e γ v : ℝ) (h0 : 0 < r) (hL : r < S.L)
    (he : 0 ≤ e) (hγ : 0 ≤ γ)
    (hcont : v ^ 2 = S.c ^ 2 * (e ^ 2 - 1 + S.L / r))
    (hSR : γ ^ 2 = 1 + v ^ 2 / (S.c ^ 2 * (S.L / r - 1))) :
    γ * Real.sqrt (S.L / r - 1) = Real.sqrt (e ^ 2 + 2 * (S.L / r - 1)) ∧
    e < γ * Real.sqrt (S.L / r - 1) := by
  have hx := inside_pos S r h0 hL
  have hk2 : Real.sqrt (S.L / r - 1) ^ 2 = S.L / r - 1 := Real.sq_sqrt hx.le
  have hc := S.hc.ne'
  have hxne := hx.ne'
  have hsq : (γ * Real.sqrt (S.L / r - 1)) ^ 2 = e ^ 2 + 2 * (S.L / r - 1) := by
    rw [mul_pow, hSR, hk2, hcont]
    field_simp
    ring
  have hnn : 0 ≤ γ * Real.sqrt (S.L / r - 1) := mul_nonneg hγ (Real.sqrt_nonneg _)
  have heq : γ * Real.sqrt (S.L / r - 1) = Real.sqrt (e ^ 2 + 2 * (S.L / r - 1)) := by
    rw [← hsq, Real.sqrt_sq hnn]
  refine ⟨heq, ?_⟩
  rw [heq]
  calc e = Real.sqrt (e ^ 2) := (Real.sqrt_sq he).symm
    _ < Real.sqrt (e ^ 2 + 2 * (S.L / r - 1)) :=
      Real.sqrt_lt_sqrt (sq_nonneg e) (by linarith)

/-- T4.5. No ruler of any kind, even one whose scale changes from place to place, keeps the
count along the continued law: `λ(r)² e² + (1 + λ(r)²)(L/r − 1)` is not constant on `(0, L)`. -/
theorem continued_count_not_constant_any_ruler (S : Setting) (e : ℝ) (lam : ℝ → ℝ) (C : ℝ) :
    ¬ ∀ r, 0 < r → r < S.L → lam r ^ 2 * e ^ 2 + (1 + lam r ^ 2) * (S.L / r - 1) = C := by
  intro h
  have hL := L_pos S
  have hden : 0 < |C| + 2 := by positivity
  have hr0 : 0 < S.L / (|C| + 2) := div_pos hL hden
  have hrL : S.L / (|C| + 2) < S.L := by
    rw [div_lt_iff₀ hden]; nlinarith [abs_nonneg C]
  have hLr : S.L / (S.L / (|C| + 2)) - 1 = |C| + 1 := by
    field_simp; ring
  have h1 := h _ hr0 hrL
  rw [hLr] at h1
  have h2 : 0 ≤ lam (S.L / (|C| + 2)) ^ 2 * e ^ 2 := by positivity
  have h3 : |C| + 1 ≤ (1 + lam (S.L / (|C| + 2)) ^ 2) * (|C| + 1) := by
    nlinarith [sq_nonneg (lam (S.L / (|C| + 2))), abs_nonneg C]
  have h4 : C ≤ |C| := le_abs_self C
  linarith

/-- T4.6. One frame's scale `f*` for every frame: the entry of a free body read at that scale
changes by `f* (γ₂ − γ₁) E₀` between two frames, with nothing to pay for it (`E₀` the rest
energy). -/
theorem one_scale_loophole (fstar γ₁ γ₂ E₀ : ℝ) (hf : 0 < fstar) (hE : 0 < E₀) (hγ : γ₁ < γ₂) :
    fstar * γ₂ * E₀ - fstar * γ₁ * E₀ = fstar * (γ₂ - γ₁) * E₀ ∧
    fstar * γ₁ * E₀ ≠ fstar * γ₂ * E₀ := by
  refine ⟨by ring, ?_⟩
  intro h
  have h' : (γ₂ - γ₁) * (fstar * E₀) = 0 := by linear_combination (-1 : ℝ) * h
  rcases mul_eq_zero.mp h' with h1 | h1
  · linarith
  · have : 0 < fstar * E₀ := mul_pos hf hE
    linarith

/-- T4.7. `L = 1000`, `e = 1/2`, `r = 800` (the turn of the one law): the continued law gives the
count `√3/2` where premise 3 keeps `1/2`, and `(dr/dτ)²/c² = 2e²` where the one law gives 0. -/
theorem continued_instance :
    let L : ℝ := 1000
    let e : ℝ := 1 / 2
    let r : ℝ := 800
    Real.sqrt (e ^ 2 + 2 * (L / r - 1)) = Real.sqrt 3 / 2 ∧ e ^ 2 - 1 + L / r = 2 * e ^ 2 ∧
    e ^ 2 - |1 - L / r| = 0 := by
  intro L e r
  refine ⟨?_, ?_, ?_⟩
  · rw [show e ^ 2 + 2 * (L / r - 1) = 3 / 4 by simp only [L, e, r]; norm_num,
      Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · simp only [L, e, r]; norm_num
  · simp only [L, e, r]
    rw [abs_of_neg (by norm_num)]
    norm_num

/-- U-2 on Schwarzschild's side, as a statement (never assumed): inside `L` the continued form
keeps a count — a frame can be held at rest there, or, read by frames at rest with some real
ruler, the count along the continued law is constant. -/
def ContinuedFormKeepsCount (S : Setting) (e : ℝ) : Prop :=
  (∃ r α : ℝ, 0 < r ∧ r < S.L ∧ α ^ 2 * schwF S r = 1) ∨
  (∃ (lam : ℝ → ℝ) (C : ℝ), (∀ r, 0 < r → r < S.L → 0 < lam r) ∧
    ∀ r γ v : ℝ, 0 < r → r < S.L → 0 ≤ γ →
      v ^ 2 = S.c ^ 2 * (e ^ 2 - 1 + S.L / r) →
      γ ^ 2 = 1 + (lam r / Real.sqrt (S.L / r - 1)) ^ 2 * v ^ 2 / S.c ^ 2 →
      γ * Real.sqrt (S.L / r - 1) = C)

/-- T4.8. The statement known to be false, proved false, as a dilemma: in the continued form no
frame can be held at rest inside `L`, and read by frames at rest with any real ruler the count
along the continued law is not constant. -/
theorem schwarzschild_continuation_keeps_no_count (S : Setting) (e : ℝ) :
    ¬ ContinuedFormKeepsCount S e := by
  rintro (⟨r, α, h0, hL, hα⟩ | ⟨lam, C, hlam, hC⟩)
  · exact (continued_no_frame_at_rest S r h0 hL).1 ⟨α, hα⟩
  · apply continued_count_not_constant_any_ruler S e lam (C ^ 2)
    intro r h0 hL
    have hx := inside_pos S r h0 hL
    have hv2 : 0 ≤ S.c ^ 2 * (e ^ 2 - 1 + S.L / r) := by
      have : 0 ≤ e ^ 2 - 1 + S.L / r := by nlinarith [sq_nonneg e]
      positivity
    have hv : Real.sqrt (S.c ^ 2 * (e ^ 2 - 1 + S.L / r)) ^ 2 = S.c ^ 2 * (e ^ 2 - 1 + S.L / r) :=
      Real.sq_sqrt hv2
    set v := Real.sqrt (S.c ^ 2 * (e ^ 2 - 1 + S.L / r)) with hvdef
    have hg2 : 0 ≤ 1 + (lam r / Real.sqrt (S.L / r - 1)) ^ 2 * v ^ 2 / S.c ^ 2 := by positivity
    have hγ : Real.sqrt (1 + (lam r / Real.sqrt (S.L / r - 1)) ^ 2 * v ^ 2 / S.c ^ 2) ^ 2 =
        1 + (lam r / Real.sqrt (S.L / r - 1)) ^ 2 * v ^ 2 / S.c ^ 2 := Real.sq_sqrt hg2
    set γ := Real.sqrt (1 + (lam r / Real.sqrt (S.L / r - 1)) ^ 2 * v ^ 2 / S.c ^ 2) with hγdef
    have key := hC r γ v h0 hL (Real.sqrt_nonneg _) hv hγ
    have hq := continued_law_count S r e (lam r) γ v h0 hL (hlam r h0 hL) hv hγ
    rw [key] at hq
    exact hq.symm

/-- T4.9. Premise 7: across `L` the inferred factor `s_PQ² = (1 − L/r_Q)/(1 − L/r_P)` is
negative, and its two values are exactly `±i √((L/r_Q − 1)/(1 − L/r_P))`. -/
theorem premise7_two_complex_solutions (S : Setting) (rP rQ : ℝ) (hQ0 : 0 < rQ) (hQ : rQ < S.L)
    (hP : S.L < rP) :
    (1 - S.L / rQ) / (1 - S.L / rP) < 0 ∧
    ∀ z : ℂ, z ^ 2 = (((1 - S.L / rQ) / (1 - S.L / rP) : ℝ) : ℂ) ↔
      z = Complex.I * (Real.sqrt ((S.L / rQ - 1) / (1 - S.L / rP)) : ℂ) ∨
      z = -(Complex.I * (Real.sqrt ((S.L / rQ - 1) / (1 - S.L / rP)) : ℂ)) := by
  have hL := L_pos S
  have hP0 : 0 < rP := hL.trans hP
  have hnum : 0 < S.L / rQ - 1 := inside_pos S rQ hQ0 hQ
  have hden : 0 < 1 - S.L / rP := by rw [sub_pos, div_lt_one hP0]; exact hP
  have ht : 0 < (S.L / rQ - 1) / (1 - S.L / rP) := div_pos hnum hden
  have hab : (1 - S.L / rQ) / (1 - S.L / rP) = -((S.L / rQ - 1) / (1 - S.L / rP)) := by ring
  refine ⟨by rw [hab]; linarith, ?_⟩
  intro z
  have hw : (((1 - S.L / rQ) / (1 - S.L / rP) : ℝ) : ℂ) =
      (Complex.I * (Real.sqrt ((S.L / rQ - 1) / (1 - S.L / rP)) : ℂ)) ^ 2 := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt ht.le, hab]
    push_cast; ring
  rw [hw]
  exact sq_eq_sq_iff_eq_or_eq_neg

/-- T4.10. On both sides of `L`, with each frame's ruler at the real size of its clock rate and
special relativity at one place, the one law `(dr/dτ)² = c²(e² − |1 − L/r|)` keeps the count:
`γ √|1 − L/r| = e`. -/
theorem one_law_keeps_count (S : Setting) (r e γ v : ℝ) (h0 : 0 < r) (hr : r ≠ S.L)
    (he : 0 ≤ e) (hγ : 0 ≤ γ)
    (hlaw : v ^ 2 = S.c ^ 2 * (e ^ 2 - |1 - S.L / r|))
    (hSR : γ ^ 2 = 1 + v ^ 2 / (S.c ^ 2 * |1 - S.L / r|)) :
    γ * Real.sqrt |1 - S.L / r| = e := by
  have hF : 1 - S.L / r ≠ 0 := by
    intro h
    have : S.L / r = 1 := by linarith
    rw [div_eq_one_iff_eq h0.ne'] at this
    exact hr this.symm
  have habs : 0 < |1 - S.L / r| := abs_pos.mpr hF
  have hc := S.hc.ne'
  have hsq : (γ * Real.sqrt |1 - S.L / r|) ^ 2 = e ^ 2 := by
    rw [mul_pow, Real.sq_sqrt habs.le, hSR, hlaw]
    field_simp
    ring
  rw [← Real.sqrt_sq (mul_nonneg hγ (Real.sqrt_nonneg _)), hsq, Real.sqrt_sq he]

/-- T4.11. Inside `L`, with a ruler of scale `λ`, the count is kept exactly when
`(dr/dτ)² = c²(e² − k²)/λ²`; at `L` that gives premise 8's speed `c e` exactly when `λ = 1`. -/
theorem ruler_scale_fixed_by_premise8 (S : Setting) (e lam : ℝ) (he : 0 < e) (hlam : 0 < lam) :
    (∀ r γ v : ℝ, 0 < r → r < S.L → 0 ≤ γ →
        γ ^ 2 = 1 + (lam / Real.sqrt (S.L / r - 1)) ^ 2 * v ^ 2 / S.c ^ 2 →
        (γ * Real.sqrt (S.L / r - 1) = e ↔
          v ^ 2 = S.c ^ 2 * (e ^ 2 - (S.L / r - 1)) / lam ^ 2)) ∧
    (S.c ^ 2 * e ^ 2 / lam ^ 2 = (S.c * e) ^ 2 ↔ lam = 1) := by
  have hc := S.hc
  refine ⟨?_, ?_⟩
  · intro r γ v h0 hL hγ hSR
    have hx := inside_pos S r h0 hL
    have hk2 : Real.sqrt (S.L / r - 1) ^ 2 = S.L / r - 1 := Real.sq_sqrt hx.le
    have hxne := hx.ne'
    have hcne := hc.ne'
    have hlne := hlam.ne'
    have hq : (γ * Real.sqrt (S.L / r - 1)) ^ 2 = (S.L / r - 1) + lam ^ 2 * v ^ 2 / S.c ^ 2 := by
      rw [mul_pow, hSR, div_pow, hk2]
      field_simp
    have hnn : 0 ≤ γ * Real.sqrt (S.L / r - 1) := mul_nonneg hγ (Real.sqrt_nonneg _)
    constructor
    · intro h
      rw [h] at hq
      have h2 : lam ^ 2 * v ^ 2 / S.c ^ 2 = e ^ 2 - (S.L / r - 1) := by linarith
      rw [eq_div_iff (by positivity)]
      calc v ^ 2 * lam ^ 2 = (lam ^ 2 * v ^ 2 / S.c ^ 2) * S.c ^ 2 := by field_simp
        _ = S.c ^ 2 * (e ^ 2 - (S.L / r - 1)) := by rw [h2]; ring
    · intro h
      rw [h] at hq
      have h3 : (γ * Real.sqrt (S.L / r - 1)) ^ 2 = e ^ 2 := by
        rw [hq]; field_simp; ring
      rw [← Real.sqrt_sq hnn, h3, Real.sqrt_sq he.le]
  · have hce : 0 < S.c ^ 2 * e ^ 2 := by positivity
    rw [mul_pow, div_eq_iff (by positivity)]
    constructor
    · intro h
      have h1 : S.c ^ 2 * e ^ 2 * lam ^ 2 = S.c ^ 2 * e ^ 2 * 1 := by linarith
      have h2 : lam ^ 2 = 1 := mul_left_cancel₀ hce.ne' h1
      have h3 : (lam - 1) * (lam + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.mp h3 with h4 | h4
      · linarith
      · linarith
    · intro h; rw [h]; ring

/-- T4.12. The one law turns the body at `L/(1 + e²)`, inside `L`, where the continued law still
has `(dr/dτ)²/c² = 2 e²`. -/
theorem one_law_turn (S : Setting) (e : ℝ) (he : 0 < e) :
    let r := S.L / (1 + e ^ 2)
    0 < r ∧ r < S.L ∧ e ^ 2 - |1 - S.L / r| = 0 ∧ e ^ 2 - 1 + S.L / r = 2 * e ^ 2 := by
  intro r
  have hL := L_pos S
  have hd : 0 < 1 + e ^ 2 := by positivity
  have hLr : S.L / r = 1 + e ^ 2 := by
    simp only [r]; field_simp
  refine ⟨div_pos hL hd, ?_, ?_, ?_⟩
  · simp only [r]
    rw [div_lt_iff₀ hd]
    nlinarith [sq_pos_of_pos he]
  · rw [hLr, show (1 : ℝ) - (1 + e ^ 2) = -(e ^ 2) by ring, abs_neg, abs_of_nonneg (sq_nonneg e)]
    ring
  · rw [hLr]; ring

/-- T4.13. The lines of Schwarzschild's solution that are kept, from the count: `N = f`,
`B = 1/f` (statement 4), `N B = 1`, and `N² = 1 − L/r` with `M` the complete count. -/
theorem schwarzschild_lines_from_count (S : Setting) (f g : ℝ → ℝ)
    (hpos : ∀ r, S.L < r → 0 < f r) (hstep : ClockStep S f g S.L)
    (hlaw : LawOfGravity S (countRead S f) g S.L) (hfar : FarNormalized f) :
    ∀ r, S.L < r → f r * (1 / f r) = 1 ∧ f r ^ 2 = schwF S r := by
  intro r hr
  have hfr := (hpos r hr).ne'
  refine ⟨by field_simp, ?_⟩
  exact (function_clock S).2 f g hpos hstep hlaw hfar r hr

/-! ## Axioms -/

#print axioms schwF_neg
#print axioms inside_pos
#print axioms continued_no_frame_at_rest
#print axioms continued_conserved_e_is_momentum
#print axioms continued_law_count
#print axioms continued_law_count_unit_ruler
#print axioms continued_count_not_constant_any_ruler
#print axioms one_scale_loophole
#print axioms continued_instance
#print axioms schwarzschild_continuation_keeps_no_count
#print axioms premise7_two_complex_solutions
#print axioms one_law_keeps_count
#print axioms ruler_scale_fixed_by_premise8
#print axioms one_law_turn
#print axioms schwarzschild_lines_from_count

end Proofs.KnownFalse.HiddenStaticConstant
