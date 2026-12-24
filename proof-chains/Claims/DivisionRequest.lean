import Shared.FrameDomain

/-!
Requires P1 linked events on a bounded slice of K. Each finite index denotes
a distinct elementary outcome, even if two events have the same coordinates.
The caller supplies candidates after the other admission and interference
checks, and the complete A3 energy change in K for each candidate.
Already proved in FrameDomain: the two linked returns for the internal space.
Proves here: the independent contract for an imaginary subdivision.
Exports Division.partitionRequest. Coordinates use metres, changes use joules.
-/
noncomputable section
open FrameDomain
namespace Division

/-- A3 is tested per candidate. The nonempty test is explicit at the call site. -/
def kept (c : Finset ℕ) (change : ℕ → ℝ) : Finset ℕ :=
  c.filter fun n => change n = 0

variable {ι : Type} {τ : ℝ} {D : Region}

/-- The full outcome supplies the event of particle 1, indexed by the unique left tag. -/
def centre (s : Finset ℕ) (state : ℕ → Joint (Unit ⊕ ι) τ D) (k : Fin 3) : ℝ :=
  (∑ n ∈ s, (state n (Sum.inl ())).1.val.2 k) / (s.card : ℝ)

/-- Each class contributes its own partial sum divided by the original size.
For a spatial partition, tag gives the region memberships of all sources at once. -/
def grouped {κ : Type} [DecidableEq κ] (s : Finset ℕ)
    (state : ℕ → Joint (Unit ⊕ ι) τ D) (tag : Joint (Unit ⊕ ι) τ D → κ)
    (k : Fin 3) : ℝ :=
  ∑ b ∈ s.image (tag ∘ state),
    (∑ n ∈ s with tag (state n) = b, (state n (Sum.inl ())).1.val.2 k) / (s.card : ℝ)

def partitionRequest : Prop :=
  ∀ (ι κ : Type) [DecidableEq κ] (τ : ℝ) (D : Region)
    (c : Finset ℕ) (change : ℕ → ℝ) (state : ℕ → Joint (Unit ⊕ ι) τ D)
    (tag : Joint (Unit ⊕ ι) τ D → κ) (k : Fin 3),
    let s := kept c change
    s.Nonempty →
    (∀ n ∈ s, change n = 0) ∧
    (∑ b ∈ s.image (tag ∘ state),
      ((s.filter fun n => tag (state n) = b).card : ℝ) / s.card) = 1 ∧
    grouped s state tag k = centre s state k

end Division
