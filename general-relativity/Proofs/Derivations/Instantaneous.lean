import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Forces have to be instantaneous (page 10.2d)

Premise 3 of the page: the bodies, with the hand and the spring, hold all the energy and all the
momentum. Everything below is conditional on it.
-/

namespace Proofs.Derivations.Instantaneous

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **No memory.** `E` holds the places of all bodies together. The stored energy `U` may depend on
the present places `q₀` and on the places `q₁ … q_m` at earlier moments; `D₀`, `D k` are its
derivatives. The complete energy is the same at every moment for every choice of the velocities now,
`v₀`, and then, `v k`. Then `U` does not depend on the earlier places, and the force is the downhill
slope of `U` at the present places. -/
theorem no_memory {m : ℕ} (F : E) (D₀ : E →L[ℝ] ℝ) (D : Fin m → E →L[ℝ] ℝ)
    (h : ∀ (v₀ : E) (v : Fin m → E), inner ℝ F v₀ + D₀ v₀ + ∑ k, D k (v k) = 0) :
    (∀ k, D k = 0) ∧ ∀ u : E, inner ℝ F u = -D₀ u := by
  constructor
  · intro k
    ext w
    have := h 0 (Pi.single k w)
    simp only [inner_zero_right, map_zero, zero_add] at this
    rw [Finset.sum_eq_single k] at this
    · simpa using this
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  · intro u
    have := h u 0
    simp at this
    linarith

/-- **The gain.** Two particles, `U = −k/r`, a distance `L` apart. A is moved away by `a`, then B is
moved toward A by `a`. If B still feels A at its old place, the work taken out is more than the work
put in, by `2ka²/(L(L² − a²))`, for every `0 < a < L`. If B feels A where it is, the gain is zero. -/
theorem late_force_gain (k L a : ℝ) (hk : 0 < k) (ha : 0 < a) (haL : a < L) :
    (k / (L - a) - k / L) - (k / L - k / (L + a)) = 2 * k * a ^ 2 / (L * (L ^ 2 - a ^ 2)) ∧
    0 < 2 * k * a ^ 2 / (L * (L ^ 2 - a ^ 2)) ∧
    (k / L - k / (L + a)) - (k / L - k / (L + a)) = 0 := by
  have hL : 0 < L := ha.trans haL
  have h1 : 0 < L - a := by linarith
  have h2 : 0 < L + a := by linarith
  have h3 : L ^ 2 - a ^ 2 = (L - a) * (L + a) := by ring
  refine ⟨?_, ?_, sub_self _⟩
  · rw [h3]
    field_simp
    ring
  · rw [h3]
    positivity

/-- The share of the old force left along the line after the split is less than 1. -/
theorem split_share_lt_one (s d : ℝ) (hs : s ≠ 0) (hd : d ≠ 0) :
    (1 + s ^ 2 / d ^ 2) ^ (-(3 / 2) : ℝ) < 1 := by
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · have : 0 < s ^ 2 / d ^ 2 := by positivity
    linarith
  · norm_num

/-- **The split.** The halves feel `−Kq`. If the other body has taken only the share `β` of the
change, the forces add to `(1 − β)K(1 − q)`. That is zero only for `β = 1`: all of it, at once. -/
theorem split_balance (K q β : ℝ) (hK : K ≠ 0) (hq : q < 1) :
    ((1 - β) * K + β * (K * q)) - K * q = (1 - β) * K * (1 - q) ∧
    (((1 - β) * K + β * (K * q)) - K * q = 0 ↔ β = 1) := by
  have e : ((1 - β) * K + β * (K * q)) - K * q = (1 - β) * K * (1 - q) := by ring
  refine ⟨e, ?_⟩
  rw [e]
  have h1 : 1 - q ≠ 0 := by linarith
  constructor
  · intro h
    have := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right h1)).resolve_right hK
    linarith
  · rintro rfl
    ring

/-- **The circling pair.** Each body is at `(a, 0)` moving along `+y`, and feels a force of size `Q`
toward the place its partner had when it had `φ` less to turn, `(−a cos φ, a sin φ)`. The vector to
that place has length `2a cos(φ/2)` and `y` part `2a cos(φ/2) sin(φ/2)`, so the part of the force
along the motion is `Q sin(φ/2)`, more than zero for `0 < φ < π`. -/
theorem circling_push (a Q φ : ℝ) (ha : 0 < a) (hQ : 0 < Q) (h0 : 0 < φ) (hπ : φ < Real.pi) :
    (-a * Real.cos φ - a) ^ 2 + (a * Real.sin φ) ^ 2 = (2 * a * Real.cos (φ / 2)) ^ 2 ∧
    a * Real.sin φ = 2 * a * Real.cos (φ / 2) * Real.sin (φ / 2) ∧
    Q * (a * Real.sin φ / (2 * a * Real.cos (φ / 2))) = Q * Real.sin (φ / 2) ∧
    0 < Q * Real.sin (φ / 2) := by
  have hc : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hs : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e1 : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  have e2 : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have e3 := Real.sin_sq_add_cos_sq (φ / 2)
  refine ⟨?_, ?_, ?_, by positivity⟩
  · rw [e1, e2]
    linear_combination (4 * a ^ 2 * Real.cos (φ / 2) ^ 2) * e3
  · rw [e1]; ring
  · rw [e1]; field_simp

end Proofs.Derivations.Instantaneous
