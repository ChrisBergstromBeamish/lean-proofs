/-
Moving bodies, one step at a time.
The page "Moving Bodies" of the Relativity section.
-/
import Mathlib

open scoped InnerProductSpace

namespace Proofs.Derivations.MovingBodies

/-! ### A passing reader, and a body in steady motion -/

/-- A profile `φ` moves past at speed `v`: the reader finds `φ (g (x + v t))`. Its second derivative
in time is `g² v² φ''`. -/
theorem second_time_change {φ φ₁ φ₂ : ℝ → ℝ} (h₁ : ∀ s, HasDerivAt φ (φ₁ s) s)
    (h₂ : ∀ s, HasDerivAt φ₁ (φ₂ s) s) (g v x t : ℝ) :
    (∀ s, HasDerivAt (fun t => φ (g * (x + v * t))) (g * v * φ₁ (g * (x + v * s))) s) ∧
      HasDerivAt (fun s => g * v * φ₁ (g * (x + v * s)))
        (g ^ 2 * v ^ 2 * φ₂ (g * (x + v * t))) t := by
  have hl : ∀ s, HasDerivAt (fun t => g * (x + v * t)) (g * v) s := fun s =>
    ((((hasDerivAt_id s).const_mul v).const_add x).const_mul g).congr_deriv (by ring)
  refine ⟨fun s => ((h₁ _).comp s (hl s)).congr_deriv (by ring), ?_⟩
  exact (((h₂ _).comp t (hl t)).const_mul (g * v)).congr_deriv (by ring)

/-- The second derivative along the motion is `g² φ''`. -/
theorem second_place_change {φ φ₁ φ₂ : ℝ → ℝ} (h₁ : ∀ s, HasDerivAt φ (φ₁ s) s)
    (h₂ : ∀ s, HasDerivAt φ₁ (φ₂ s) s) (g v x t : ℝ) :
    (∀ s, HasDerivAt (fun x => φ (g * (x + v * t))) (g * φ₁ (g * (s + v * t))) s) ∧
      HasDerivAt (fun s => g * φ₁ (g * (s + v * t))) (g ^ 2 * φ₂ (g * (x + v * t))) x := by
  have hl : ∀ s, HasDerivAt (fun x => g * (x + v * t)) g s := fun s =>
    (((hasDerivAt_id s).add_const (v * t)).const_mul g).congr_deriv (by ring)
  refine ⟨fun s => ((h₁ _).comp s (hl s)).congr_deriv (by ring), ?_⟩
  exact (((h₂ _).comp x (hl x)).const_mul g).congr_deriv (by ring)

/-- Any number of bodies, each in its own steady motion along its own direction. Body `a` has second
derivatives `X a` (along its motion), `Z a` (across it) in its own axes, with `X a + Z a = 0` where
there is no energy. With the changes in time that its motion makes, a reader who sees it pass at
`v a` finds zero for each body and for the sum. -/
theorem empty_space_every_reader {ι : Type*} (s : Finset ι) (X Z g v : ι → ℝ) (c : ℝ)
    (hg : ∀ a, g a ^ 2 * (1 - v a ^ 2 / c ^ 2) = 1) (h : ∀ a, X a + Z a = 0) :
    ∑ a ∈ s, (g a ^ 2 * X a + Z a - g a ^ 2 * v a ^ 2 * X a / c ^ 2) = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  have e : g a ^ 2 * X a + Z a - g a ^ 2 * v a ^ 2 * X a / c ^ 2 =
      g a ^ 2 * (1 - v a ^ 2 / c ^ 2) * X a + Z a := by ring
  rw [e, hg a, one_mul, h a]

/-- Without the changes in time the passing reader is left with `(v²/c²)` times the second
derivative along the motion. -/
theorem without_time_changes (X Z g v c : ℝ) (hg : g ^ 2 * (1 - v ^ 2 / c ^ 2) = 1)
    (h : X + Z = 0) : g ^ 2 * X + Z = v ^ 2 / c ^ 2 * (g ^ 2 * X) := by
  linear_combination h + X * hg

/-! ### The boundary moves through an object -/

/-- The action inside is a whole number of grains. If it changed without steps it could not change
at all. -/
theorem whole_grains_change_in_steps (Q : ℝ → ℝ) (ħ : ℝ) (hħ : ħ ≠ 0) (hQ : Continuous Q)
    (n : ℝ → ℤ) (hn : ∀ t, Q t = n t * ħ) : ∀ t t', Q t = Q t' := by
  have h : Continuous fun t => (n t : ℝ) := by
    have : (fun t => (n t : ℝ)) = fun t => Q t / ħ := by
      funext t; rw [hn t, mul_div_cancel_right₀ _ hħ]
    rw [this]; exact hQ.div_const ħ
  have hc : Continuous n := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 h
  intro t t'
  rw [hn t, hn t', Continuous.isConst_of_preconnectedSpace hc t t']

/-- Energy `e` leaves the inside at step `a` and joins the outside at step `b`. The total is the same
at every step only if both happen at one step. -/
theorem both_sides_same_step (Ein Eout e : ℝ) (he : e ≠ 0) (a b : ℕ) :
    (∀ n : ℕ, (Ein - if a ≤ n then e else 0) + (Eout + if b ≤ n then e else 0) = Ein + Eout) ↔
      a = b := by
  constructor
  · intro h
    have ha := h a
    have hb := h b
    simp only [le_refl, ite_true] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · simp only [not_le.2 hlt, if_false, ite_false] at ha; exact he (by linarith)
    · simp only [not_le.2 hlt, if_false, ite_false] at hb; exact he (by linarith)
  · rintro rfl n; ring

/-! ### Which moment a passing reader uses -/

/-- Two places a distance `D` apart along the motion, at one step. The passing reader's own clock
labels differ by `g v D / c²`. They agree only if it does not move, or `D = 0`. -/
theorem own_moment_gap (g v D c t x : ℝ) (hc : c ≠ 0) (hg : g ≠ 0) :
    g * (t - v * x / c ^ 2) - g * (t - v * (x + D) / c ^ 2) = g * v * D / c ^ 2 ∧
      (g * (t - v * x / c ^ 2) = g * (t - v * (x + D) / c ^ 2) ↔ v = 0 ∨ D = 0) := by
  have e : g * (t - v * x / c ^ 2) - g * (t - v * (x + D) / c ^ 2) = g * v * D / c ^ 2 := by ring
  refine ⟨e, ?_⟩
  rw [← sub_eq_zero, e, div_eq_zero_iff, mul_eq_zero, mul_eq_zero]
  simp [hc, hg]

/-- Added up step by step, equal and opposite kicks leave every reader's total unchanged. `A` turns
the readings of one reader into those of another. -/
theorem total_by_steps {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (A : V →ₗ[ℝ] W) (p₁ p₂ J : V) : A (p₁ + J) + A (p₂ - J) = A p₁ + A p₂ := by
  rw [← map_add, ← map_add]; congr 1; abel

/-! ### One conserving step -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma sum_inner_diff (p q : V) : ⟪p + q, q - p⟫_ℝ = ‖q‖ ^ 2 - ‖p‖ ^ 2 := by
  rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm p q]; ring

/-- The change of the energy of motion. Units with `c = 1`, `E² = |p|² + E₀²`. The velocity of the
step is `(p + q)/(E + E')`. -/
theorem energy_of_motion_step (p q : V) (E E' E₀ : ℝ) (hE : 0 < E) (hE' : 0 < E')
    (h : E ^ 2 = ‖p‖ ^ 2 + E₀ ^ 2) (h' : E' ^ 2 = ‖q‖ ^ 2 + E₀ ^ 2) :
    ⟪(E + E')⁻¹ • (p + q), q - p⟫_ℝ = E' - E := by
  rw [real_inner_smul_left, sum_inner_diff]
  have : E + E' ≠ 0 := by positivity
  field_simp
  linarith

/-- The velocity of a step is below the speed of light. -/
theorem step_slower_than_light (p q : V) (E E' E₀ : ℝ) (hE : 0 < E) (hE' : 0 < E') (h0 : E₀ ≠ 0)
    (h : E ^ 2 = ‖p‖ ^ 2 + E₀ ^ 2) (h' : E' ^ 2 = ‖q‖ ^ 2 + E₀ ^ 2) :
    ‖(E + E')⁻¹ • (p + q)‖ < 1 := by
  have hs : 0 < E + E' := by positivity
  have h2 : 0 < E₀ ^ 2 := by positivity
  have a : ‖p‖ < E := lt_of_pow_lt_pow_left₀ 2 hE.le (by linarith)
  have b : ‖q‖ < E' := lt_of_pow_lt_pow_left₀ 2 hE'.le (by linarith)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_lt_iff₀ hs]
  linarith [norm_add_le p q]

/-- Two bodies, one step of length `T`, any stored energy `U` of the distance squared. Each moves by
`T` times its step velocity `w`. The kick is `J = −T [ΔU/Δ(s²)] (s + s')`, on one body `+J` and on the
other `−J`, with `s` the separation. Energy and momentum are the same after the step, for every `T`. -/
theorem step_conserves (U : ℝ → ℝ) (T k : ℝ) (x₁ x₂ p₁ p₂ y₁ y₂ q₁ q₂ w₁ w₂ J : V)
    (E₁ E₂ F₁ F₂ : ℝ)
    (hy₁ : y₁ = x₁ + T • w₁) (hy₂ : y₂ = x₂ + T • w₂)
    (hq₁ : q₁ = p₁ + J) (hq₂ : q₂ = p₂ - J)
    (hw₁ : ⟪w₁, q₁ - p₁⟫_ℝ = F₁ - E₁) (hw₂ : ⟪w₂, q₂ - p₂⟫_ℝ = F₂ - E₂)
    (hk : k * (‖y₁ - y₂‖ ^ 2 - ‖x₁ - x₂‖ ^ 2) = U (‖y₁ - y₂‖ ^ 2) - U (‖x₁ - x₂‖ ^ 2))
    (hJ : J = -(T * k) • ((x₁ - x₂) + (y₁ - y₂))) :
    F₁ + F₂ + U (‖y₁ - y₂‖ ^ 2) = E₁ + E₂ + U (‖x₁ - x₂‖ ^ 2) ∧ q₁ + q₂ = p₁ + p₂ := by
  refine ⟨?_, by rw [hq₁, hq₂]; abel⟩
  have e₁ : q₁ - p₁ = J := by rw [hq₁]; abel
  have e₂ : q₂ - p₂ = -J := by rw [hq₂]; abel
  rw [e₁] at hw₁
  rw [e₂, inner_neg_right] at hw₂
  have hs : (y₁ - y₂) - (x₁ - x₂) = T • (w₁ - w₂) := by rw [hy₁, hy₂, smul_sub]; abel
  have hd := sum_inner_diff (x₁ - x₂) (y₁ - y₂)
  rw [hs, real_inner_smul_right] at hd
  have hJ' : ⟪w₁ - w₂, J⟫_ℝ = -(U (‖y₁ - y₂‖ ^ 2) - U (‖x₁ - x₂‖ ^ 2)) := by
    rw [hJ, real_inner_smul_right, real_inner_comm, ← hk, ← hd]; ring
  rw [inner_sub_left] at hJ'
  linarith

/-- A push along the mean separation, and motion along the mean momentum, leave `x × p` summed over
both bodies unchanged. One plane; the other planes are the same. -/
theorem step_conserves_turning (T k m₁ m₂ x₁ z₁ x₂ z₂ p₁ r₁ p₂ r₂ y₁ u₁ y₂ u₂ q₁ s₁ q₂ s₂ : ℝ)
    (hy₁ : y₁ = x₁ + T * (m₁ * (p₁ + q₁))) (hu₁ : u₁ = z₁ + T * (m₁ * (r₁ + s₁)))
    (hy₂ : y₂ = x₂ + T * (m₂ * (p₂ + q₂))) (hu₂ : u₂ = z₂ + T * (m₂ * (r₂ + s₂)))
    (hq₁ : q₁ - p₁ = k * ((x₁ - x₂) + (y₁ - y₂))) (hs₁ : s₁ - r₁ = k * ((z₁ - z₂) + (u₁ - u₂)))
    (hq₂ : q₂ - p₂ = -(k * ((x₁ - x₂) + (y₁ - y₂))))
    (hs₂ : s₂ - r₂ = -(k * ((z₁ - z₂) + (u₁ - u₂)))) :
    (y₁ * s₁ - u₁ * q₁) + (y₂ * s₂ - u₂ * q₂) = (x₁ * r₁ - z₁ * p₁) + (x₂ * r₂ - z₂ * p₂) := by
  have a : (y₁ - x₁) * (r₁ + s₁) - (u₁ - z₁) * (p₁ + q₁) = 0 := by rw [hy₁, hu₁]; ring
  have b : (y₂ - x₂) * (r₂ + s₂) - (u₂ - z₂) * (p₂ + q₂) = 0 := by rw [hy₂, hu₂]; ring
  linear_combination (a + b) / 2 + (x₁ + y₁) / 2 * hs₁ - (z₁ + u₁) / 2 * hq₁ +
    (x₂ + y₂) / 2 * hs₂ - (z₂ + u₂) / 2 * hq₂

end Proofs.Derivations.MovingBodies
