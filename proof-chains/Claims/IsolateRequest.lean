import Shared.FrameDomain

/-!
A3 N4b and N12a(iii), one conditional allocation on a bounded slice in K.
The caller supplies initial energy, signed outward transfer and all other
entries independently in joules. Membership means the tagged contribution
is placed at its event on this draw. This is a hypothesis for application.
Exports Tagged.isolateRequest and the observable Tagged.share.
-/
noncomputable section
open FrameDomain
open scoped Classical
namespace Tagged

variable {τ : ℝ} {D : Region}

def share (initial outflow other : Set (Slice τ D) → ℝ) (R : Set (Slice τ D)) : ℝ :=
  (initial R - outflow R - other R) /
    (initial Set.univ - outflow Set.univ - other Set.univ)

def isolateRequest : Prop :=
  ∀ (ι : Type) (τ : ℝ) (D : Region) (w : Joint (Unit ⊕ ι) τ D)
    (initial outflow other : Set (Slice τ D) → ℝ) (q : ℝ),
    q ≠ 0 →
    (∀ R, initial R = outflow R + other R +
      (if (w (.inl ())).1 ∈ R then q else 0)) →
    initial Set.univ - outflow Set.univ - other Set.univ ≠ 0 ∧
    ∀ R, share initial outflow other R =
      (if (w (.inl ())).1 ∈ R then 1 else 0)

end Tagged
