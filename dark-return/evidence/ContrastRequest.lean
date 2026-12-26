import FrameDomain

/-!
Independent question for DarkReturn.contrast.
K compares two preparations on a common bounded slice within the causal boundary.
Each label keeps the linked coordinates of every participant. The caller supplies
admission, aligned readings and the physical measure once in each share.
Zero shares are allowed. The two normalizers must both be positive.
The mean describes the distribution before the single joint selection.
-/

open FrameDomain
namespace DarkReturn

def contrastRequest : Prop :=
  ∀ (ι : Type) (τ : ℝ) (D : Region) (S : Set (Joint ι τ D))
    (menu : Finset (Allowed S)) (w₀ w₁ X : Allowed S → ℝ),
    let Z₀ := ∑ j ∈ menu, w₀ j
    let Z₁ := ∑ j ∈ menu, w₁ j
    let m₀ := (∑ j ∈ menu, w₀ j * X j) / Z₀
    let m₁ := (∑ j ∈ menu, w₁ j * X j) / Z₁
    (∀ j ∈ menu, 0 ≤ w₀ j) → (∀ j ∈ menu, 0 ≤ w₁ j) →
    0 < Z₀ → 0 < Z₁ →
    m₁ - m₀ = (∑ j ∈ menu, (w₁ j - w₀ j) * (X j - m₀)) / Z₁

end DarkReturn
