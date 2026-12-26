import ConclusionRequest
import Contrast

/-!
Requires P1, G1 and A5 aligned outcomes in K as in conclusionRequest.
A3 N4a concerns the full signed total. P2 M3d–e, C001–002 give the
coherence alternatives. OBS-111, OBS-119 identify readouts only.
Already proved: DarkReturn.contrast, Complex.normSq_add and Finset.sum_mul.
Proves here interference and the induced change for any common real reading,
plus the equality for complementary allocations under one closed total.
G1–G7 retain arbitrary menus, phases and physical cell factors. G8 uses
one prior project theorem. G9–G10 require the separate audit and application
review. The matched control discards no readable information about X.
Exports DarkReturn.conclusion. No particular transfer or spatial turn is assumed.
-/
namespace DarkReturn

theorem conclusion : delta% conclusionRequest := by
  intro ι τ D S menu ν A B w₀ w₁ Z₀ Z₁ m₀ m₁ cross hν h₀ h₁
  have hx : ∀ j ∈ menu, w₁ j - w₀ j = cross j := by
    intro j _
    dsimp only [w₀, w₁, cross]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
    ring
  refine ⟨hx, ?_, ?_⟩
  · intro X
    have ha : ∀ j ∈ menu, 0 ≤ w₀ j := fun j hj =>
      mul_nonneg (hν j hj) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hb : ∀ j ∈ menu, 0 ≤ w₁ j := fun j hj =>
      mul_nonneg (hν j hj) (sq_nonneg _)
    refine (contrast ι τ D S menu w₀ w₁ X ha hb h₀ h₁).trans ?_
    congr 1
    exact Finset.sum_congr rfl fun j hj => congrArg (· * (X j - m₀ X)) (hx j hj)
  · intro inside rest total hT
    have means (w : FrameDomain.Allowed S → ℝ) (h : 0 < ∑ j ∈ menu, w j) :
        (∑ j ∈ menu, w j * inside j) / (∑ j ∈ menu, w j) +
        (∑ j ∈ menu, w j * rest j) / (∑ j ∈ menu, w j) = total := by
      rw [← add_div, div_eq_iff h.ne', ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← mul_add, hT j hj, mul_comm]
    have l₀ : m₀ inside + m₀ rest = total := means w₀ h₀
    have l₁ : m₁ inside + m₁ rest = total := means w₁ h₁
    linarith only [l₀, l₁]

end DarkReturn
