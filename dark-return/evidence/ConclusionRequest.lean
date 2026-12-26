import FrameDomain

/-!
Independent question for DarkReturn.conclusion.
K uses a bounded common slice within the causal boundary. Each aligned label
keeps all joint data. The control sums two orthogonal alternatives with the
same reading. The coherent routes reach the same endpoint including recoil.
The common physical measure ν enters once. Use an indicator for any resolved
record including silence, or the complete placed energy of the chosen region.
The last assertion requires a common closed total on every label. The region
and its remainder include all signed contributions exactly once in K joules.
-/

open FrameDomain
open scoped ComplexConjugate
namespace DarkReturn

def conclusionRequest : Prop :=
  ∀ (ι : Type) (τ : ℝ) (D : Region) (S : Set (Joint ι τ D))
    (menu : Finset (Allowed S)) (ν : Allowed S → ℝ) (A B : Allowed S → ℂ),
    let w₀ := fun j => ν j * (‖A j‖ ^ 2 + ‖B j‖ ^ 2)
    let w₁ := fun j => ν j * ‖A j + B j‖ ^ 2
    let Z₀ := ∑ j ∈ menu, w₀ j
    let Z₁ := ∑ j ∈ menu, w₁ j
    let m₀ := fun X : Allowed S → ℝ => (∑ j ∈ menu, w₀ j * X j) / Z₀
    let m₁ := fun X : Allowed S → ℝ => (∑ j ∈ menu, w₁ j * X j) / Z₁
    let cross := fun j => 2 * ν j * (A j * conj (B j)).re
    (∀ j ∈ menu, 0 ≤ ν j) → 0 < Z₀ → 0 < Z₁ →
    (∀ j ∈ menu, w₁ j - w₀ j = cross j) ∧
    (∀ X : Allowed S → ℝ,
      m₁ X - m₀ X = (∑ j ∈ menu, cross j * (X j - m₀ X)) / Z₁) ∧
    (∀ (inside rest : Allowed S → ℝ) (total : ℝ),
      (∀ j ∈ menu, inside j + rest j = total) →
      m₁ rest - m₀ rest = -(m₁ inside - m₀ inside))

end DarkReturn
