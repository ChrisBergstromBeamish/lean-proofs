/-
Empty space read by every reader, and the balance of a still body.
Steps 3 and 7 of "General Relativity from the Conservation of Energy".
-/
import Proofs.FieldEquations.OneBody

open Filter Topology
open Proofs.FieldEquations Proofs.KnownFalse

namespace Proofs.Derivations.EveryReader

/-- A symmetric curvature `Q`, in the axes of a reader at rest. A reader moving slower than light
has `u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 < u 0 ^ 2`. If every such reader reads zero, every entry is zero. -/
theorem zero_for_every_reader (Q : Fin 4 → Fin 4 → ℝ) (hsymm : ∀ i j, Q i j = Q j i)
    (h : ∀ u : Fin 4 → ℝ, u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 < u 0 ^ 2 →
      ∑ i, ∑ j, u i * u j * Q i j = 0) : ∀ i j, Q i j = 0 := by
  have a0 := h ![1, 0, 0, 0] (by simp)
  have a1 := h ![2, 1, 0, 0] (by norm_num)
  have b1 := h ![2, -1, 0, 0] (by norm_num)
  have a2 := h ![2, 0, 1, 0] (by norm_num)
  have b2 := h ![2, 0, -1, 0] (by norm_num)
  have a3 := h ![2, 0, 0, 1] (by norm_num)
  have b3 := h ![2, 0, 0, -1] (by norm_num)
  have c1 := h ![2, 1, 1, 0] (by norm_num)
  have c2 := h ![2, 1, 0, 1] (by norm_num)
  have c3 := h ![2, 0, 1, 1] (by norm_num)
  simp [Fin.sum_univ_four] at a0 a1 b1 a2 b2 a3 b3 c1 c2 c3
  have s1 := hsymm 1 0
  have s2 := hsymm 2 0
  have s3 := hsymm 3 0
  have s4 := hsymm 2 1
  have s5 := hsymm 3 1
  have s6 := hsymm 3 2
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- The curvature of round, still clocks and rulers, computed from the metric. If readers moving
along `r` slower than light all read zero, then `N B` has derivative zero, where `N = f` and
`B = 1/Y`: the ratio `f/Y` is the same at every `r`. -/
theorem clock_over_ruler_constant (c : ℝ) {N N' N'' B B' B'' : ℝ → ℝ} {r₀ : ℝ}
    (hD : RoundData N N' N'' B B' B'' r₀) (hc : c ≠ 0)
    (h : ∀ x ∈ region r₀, ∀ u₀ u₁ : ℝ, (B (x 1) * u₁) ^ 2 < (c * N (x 1) * u₀) ^ 2 →
      u₀ ^ 2 * ricci (roundMetric c N B) x 0 0 + u₁ ^ 2 * ricci (roundMetric c N B) x 1 1 = 0) :
    ∀ r, r₀ < r → HasDerivAt (fun s => N s * B s) 0 r := by
  intro r hr
  have hx : (![0, r, Real.pi / 2, 0] : X4) ∈ region r₀ := by
    refine ⟨by simpa using hr, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos]
  have hN := hD.neN r hr
  have hB := hD.neB r hr
  have hr0 : r ≠ 0 := (lt_of_le_of_lt hD.nonneg hr).ne'
  have e0 := h _ hx (1 / (c * N r)) 0 (by
    have : c * N r * (1 / (c * N r)) = 1 := mul_one_div_cancel (mul_ne_zero hc hN)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, this]
    norm_num)
  have e1 := h _ hx (2 / (c * N r)) (1 / B r) (by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mul_div_cancel₀ _ hB, mul_div_cancel₀ _ (mul_ne_zero hc hN)]
    norm_num)
  rw [ricci_round c hD hc _ hx, ricci_round c hD hc _ hx] at e0 e1
  simp at e0 e1
  have key : N' r * B r + N r * B' r = 0 := by
    have q0 : Cr N N' N'' B B' r + 2 * Cth N N' B r = 0 := by
      field_simp at e0
      simpa [hc, hN] using e0
    have q1 : 2 * Krth B B' r - Cr N N' N'' B B' r = 0 := by
      rw [q0] at e1
      field_simp at e1
      simpa [hc, hN, hB] using e1
    have q : Krth B B' r + Cth N N' B r = 0 := by linarith
    unfold Krth Cth at q
    field_simp at q
    linarith
  exact ((hD.dN r hr).mul (hD.dB r hr)).congr_deriv key

/-- With both going to 1 far away, `f = Y` everywhere outside. -/
theorem ruler_from_every_reader (c : ℝ) {N N' N'' B B' B'' : ℝ → ℝ} {r₀ : ℝ}
    (hD : RoundData N N' N'' B B' B'' r₀) (hc : c ≠ 0)
    (h : ∀ x ∈ region r₀, ∀ u₀ u₁ : ℝ, (B (x 1) * u₁) ^ 2 < (c * N (x 1) * u₀) ^ 2 →
      u₀ ^ 2 * ricci (roundMetric c N B) x 0 0 + u₁ ^ 2 * ricci (roundMetric c N B) x 1 1 = 0)
    (hNfar : Tendsto N atTop (𝓝 1)) (hBfar : Tendsto B atTop (𝓝 1)) :
    ∀ r, r₀ < r → N r = 1 / B r := by
  have hd := clock_over_ruler_constant c hD hc h
  intro r hr
  have hconst : ∀ s, r ≤ s → N s * B s = N r * B r := by
    intro s hs
    rcases hs.eq_or_lt with rfl | hlt
    · rfl
    obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope (fun s => N s * B s) (fun _ => 0) hlt
      (fun t ht => (hd t (lt_of_lt_of_le hr ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => hd t (hr.trans ht.1))
    have : s - r ≠ 0 := sub_ne_zero.2 hlt.ne'
    field_simp at ht
    linarith
  have hlim : Tendsto (fun s => N s * B s) atTop (𝓝 (N r * B r)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop r] with s hs using (hconst s hs).symm)
  have h1 := tendsto_nhds_unique hlim (by simpa using hNfar.mul hBfar)
  rw [eq_div_iff (hD.neB r hr), h1]

/-- A body let go at rest at any place, with clock `f₀` and ruler `Y₀` there. With `Y = f`
everywhere, `Y γ = Y₀`: it measures a step `dr` as the observer it left does. -/
theorem falling_from_any_place (f Y γ f₀ Y₀ : ℝ) (henergy : f * γ = f₀) (h : Y = f)
    (h₀ : Y₀ = f₀) : Y * γ = Y₀ := by rw [h, h₀, henergy]

/-- What is added at `r₁` and followed outward. If `δ' = −g δ` and `I' = g`, then
`δ(r₂) = δ(r₁) e^{−(I(r₂) − I(r₁))}`. -/
theorem added_energy_outward (δ g I : ℝ → ℝ) (r₁ r₂ : ℝ) (hr : r₁ ≤ r₂)
    (hδ : ∀ s ∈ Set.Icc r₁ r₂, HasDerivAt δ (-g s * δ s) s)
    (hI : ∀ s ∈ Set.Icc r₁ r₂, HasDerivAt I (g s) s) :
    δ r₂ = δ r₁ * Real.exp (-(I r₂ - I r₁)) := by
  have hd : ∀ s ∈ Set.Icc r₁ r₂, HasDerivAt (fun s => δ s * Real.exp (I s)) 0 s := by
    intro s hs
    refine ((hδ s hs).mul (hI s hs).exp).congr_deriv ?_
    ring
  have hc : δ r₂ * Real.exp (I r₂) = δ r₁ * Real.exp (I r₁) := by
    rcases hr.eq_or_lt with rfl | hlt
    · rfl
    obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope (fun s => δ s * Real.exp (I s)) (fun _ => 0)
      hlt (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => hd t ⟨ht.1.le, ht.2.le⟩)
    have : r₂ - r₁ ≠ 0 := sub_ne_zero.2 hlt.ne'
    field_simp at ht
    linarith
  have e : -(I r₂ - I r₁) = I r₁ + -I r₂ := by ring
  rw [e, Real.exp_add, Real.exp_neg, ← mul_assoc, ← hc,
    mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), mul_one]

/-- The balance. The layers are moved by `ξ`. `δ` is the change of the energy inside, `lam = f/Y`,
`p` the push along `r`, `q` the push across it, `F = (b/r² + κ r p/2)/Y²` is `f'/f`. The derivative
of `lam δ + (κ/2) lam p r² ξ` is `(κ/2) lam r² ξ` times the residual of
`p' = −(ρ + p) f'/f + 2 (q − p)/r`. -/
theorem balance_identity (κ ρ q b Y r p' ξ' : ℝ) (δ lam p ξ : ℝ → ℝ) (hY : Y ≠ 0) (hr : r ≠ 0)
    (hp : HasDerivAt p p' r) (hξ : HasDerivAt ξ ξ' r)
    (hlam : HasDerivAt lam (κ * r * (ρ + p r) / (2 * Y ^ 2) * lam r) r)
    (hδ : HasDerivAt δ (-(κ * r * (ρ + p r) / (2 * Y ^ 2)) * δ r +
      κ * (ρ + p r) / (2 * Y ^ 2) * b * ξ r - κ / 2 * (p r * r ^ 2 * ξ' + 2 * q * r * ξ r)) r) :
    HasDerivAt (fun s => lam s * δ s + κ / 2 * (lam s * p s * s ^ 2 * ξ s))
      (κ / 2 * lam r * r ^ 2 * ξ r *
        (p' + (ρ + p r) * ((b / r ^ 2 + κ * r * p r / 2) / Y ^ 2) - 2 * (q - p r) / r)) r := by
  have h := (hlam.mul hδ).add ((((hlam.mul hp).mul ((hasDerivAt_id r).pow 2)).mul hξ).const_mul (κ / 2))
  refine h.congr_deriv ?_
  simp only [id, Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

/-- Inside a round, still body the reader at rest finds the clock curvature
`R₀₀ = ½ κ (ρ + p + 2 s)` and `Rₙₙ = ½ κ (ρ + p − 2 s)`, with `p` the push along `r` and `s` the push
across it. A reader moving along `r` at speed `β` reads the energy `γ² (ρ + β² p)`, the push along
`γ² (p + β² ρ)` and the push across `s`. Its clock curvature `γ² (R₀₀ + β² Rₙₙ)` is `½ κ` times the
sum of the energy and the three pushes that it reads itself: the same law for every reader. -/
theorem same_law_for_every_reader (κ ρ p s β g : ℝ) (hg : g * (1 - β ^ 2) = 1) :
    g * (κ / 2 * (ρ + p + 2 * s) + β ^ 2 * (κ / 2 * (ρ + p - 2 * s))) =
      κ / 2 * (g * (ρ + β ^ 2 * p) + g * (p + β ^ 2 * ρ) + 2 * s) := by
  linear_combination κ * s * hg

/-- The same law in every direction. The motion makes an angle with `r`, with `n = cos²` of it. The
curvatures inside the body are `½κ(ρ + p + 2s)` at rest, `½κ(ρ + p − 2s)` along `r` and `½κ(ρ − p)`
across it. The push at rest along the motion is `P = n p + (1 − n) s`, and the other two add to
`p + 2 s − P`. -/
theorem same_law_in_every_direction (κ ρ p s n β g : ℝ) (hg : g * (1 - β ^ 2) = 1) :
    g * (κ / 2 * (ρ + p + 2 * s) + β ^ 2 *
        (n * (κ / 2 * (ρ + p - 2 * s)) + (1 - n) * (κ / 2 * (ρ - p)))) =
      κ / 2 * (g * (ρ + β ^ 2 * (n * p + (1 - n) * s)) + g * ((n * p + (1 - n) * s) + β ^ 2 * ρ) +
        (p + 2 * s - (n * p + (1 - n) * s))) := by
  linear_combination κ / 2 * (p + 2 * s - (n * p + (1 - n) * s)) * hg

end Proofs.Derivations.EveryReader
