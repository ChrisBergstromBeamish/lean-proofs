import Claims.RecoveryRequest

/-!
Independent test of what complete, untagged energy balances imply.
Two assignments keep the linked internal points on their own labels.
The remainder includes every common contribution once. Its regional values
may vary across regions. The same remainder is used in both assignments.
The test imposes conservation. It is not an assertion that both assignments
occur in a particular wave or pass every other physical admission check.
Exports LocalReadout.exchangeRequest for the bounded K slice.
-/
open FrameDomain Division Premise.Geometry
open scoped Classical
namespace LocalReadout

def exchangeRequest : Prop :=
  ∀ (τ : ℝ) (D : Region) (a b : Slice τ D) (u v : InternalSpace)
    (q r : ℝ) (rest : Set (Slice τ D) → ℝ),
    let w : ℕ → Joint (Unit ⊕ Unit) τ D := fun n =>
      Sum.elim (fun _ => (if n = 0 then a else b, u))
        (fun _ => (if n = 0 then b else a, v))
    let energy := fun (z : Joint (Unit ⊕ Unit) τ D) (R : Set (Slice τ D)) =>
      rest R + (if (z (.inl ())).1 ∈ R then q else 0) +
        (if (z (.inr ())).1 ∈ R then r else 0)
    let change := fun n => energy (w n) Set.univ - (rest Set.univ + q + r)
    let pool := kept {0, 1} change
    pool = {0, 1} ∧
    (∀ R, energy (w 0) R - energy (w 1) R =
      (q - r) * ((if a ∈ R then 1 else 0) - (if b ∈ R then 1 else 0))) ∧
    (determines pool w energy ↔ a = b ∨ q ≠ r)

end LocalReadout
