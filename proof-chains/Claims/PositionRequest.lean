import Claims.IsolateRequest
import Claims.DivisionRequest

/-!
Reconstruction from independently given regional data in one common K slice.
The finite set of possible sites covers the tagged positions and may contain
unused sites. It supplies no assignment of an outcome to a site. The amount
may vary freely across outcomes, subject to the guards below.
Exports Tagged.positionRequest. Physical admission is upstream.
-/
open FrameDomain Division
open scoped Classical
namespace Tagged

def positionRequest : Prop :=
  ∀ (ι : Type) (τ : ℝ) (D : Region) (c : Finset ℕ) (change : ℕ → ℝ)
    (w : ℕ → Joint (Unit ⊕ ι) τ D) (sites : Finset (Slice τ D))
    (initial : Set (Slice τ D) → ℝ)
    (outflow other : ℕ → Set (Slice τ D) → ℝ) (q : ℕ → ℝ),
    let pool := kept c change
    let prob := fun R => (∑ n ∈ pool, share initial (outflow n) (other n) R) / pool.card
    pool.Nonempty →
    (∀ n ∈ pool, (w n (.inl ())).1 ∈ sites) →
    (∀ n ∈ pool, q n ≠ 0) →
    (∀ n ∈ pool, ∀ R, initial R = outflow n R + other n R +
      (if (w n (.inl ())).1 ∈ R then q n else 0)) →
    prob Set.univ = 1 ∧
    (∀ R, prob R =
      ((pool.filter fun n => (w n (.inl ())).1 ∈ R).card : ℝ) / pool.card) ∧
    (∀ k, ∑ x ∈ sites, prob {x} * x.val.2 k = centre pool w k)

end Tagged
