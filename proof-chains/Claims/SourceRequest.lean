import Claims.DivisionRequest

/-!
Requires a matched family of finite preparations within one bounded slice in K.
Recompute the joint outcomes and complete energy ledger for each source set.
A source order only orders comparisons. It is not a chronology of collapses.
Already proved separately: Division.partition recovers the undivided mean.
Proves here: independent specification of the finite induction, including the converse.
Exports Division.sourceRequest. No superposition assumption or radial profile.
-/
open FrameDomain
namespace Division

def sourceRequest : Prop :=
  ∀ (ι κ : Type) [LinearOrder ι] [DecidableEq κ] (τ : ℝ) (D : Region)
    (c : Finset ι → Finset ℕ) (change : Finset ι → ℕ → ℝ)
    (state : (A : Finset ι) → ℕ → Joint (Unit ⊕ ↥A) τ D)
    (tag : (A : Finset ι) → Joint (Unit ⊕ ↥A) τ D → κ)
    (k : Fin 3),
    (∀ A, (kept (c A) (change A)).Nonempty) →
    let x := fun A => centre (kept (c A) (change A)) (state A) k
    let y := fun A => grouped (kept (c A) (change A)) (state A) (tag A) k
    (∀ A : Finset ι, y A - y ∅ =
      ∑ i ∈ A, (x (insert i (A.filter (· < i))) - x (A.filter (· < i)))) ∧
    ((∀ A : Finset ι, y A - y ∅ = ∑ i ∈ A, (x {i} - x ∅)) ↔
      ∀ (B : Finset ι) (i j : ι), i ∉ B → j ∉ B → i ≠ j →
        x (insert i (insert j B)) - x (insert j B) = x (insert i B) - x B)

end Division
