import Claims.DivisionRequest

/-!
Regional information on a fixed bounded slice in K. Grant every subset, even
singletons. A profile assigns a total in joules to each region of one state.
Equality of all real test averages means equality of finite profile laws.
A nonempty subset conditions a supplied pool of equally likely whole outcomes.
No claim that all such subsets can be produced as physical preparations.
Export LocalReadout.recoveryRequest. Requires Division.kept and Division.centre.
-/
noncomputable section
open FrameDomain Division
open scoped Classical
namespace LocalReadout

def average (s : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ s, f n) / s.card

variable {ι : Type} {τ : ℝ} {D : Region}

/-- Agreement of the joint profile law must preserve the position law
and each coordinate of the centre, for every two conditional selections. -/
def determines (pool : Finset ℕ) (w : ℕ → Joint (Unit ⊕ ι) τ D)
    (energy : Joint (Unit ⊕ ι) τ D → Set (Slice τ D) → ℝ) : Prop :=
  ∀ a b : Finset ℕ, a ⊆ pool → b ⊆ pool → a.Nonempty → b.Nonempty →
    (∀ f : (Set (Slice τ D) → ℝ) → ℝ,
      average a (fun n => f (energy (w n))) = average b (fun n => f (energy (w n)))) →
    (∀ R : Set (Slice τ D),
      average a (fun n => if (w n (.inl ())).1 ∈ R then 1 else 0) =
      average b (fun n => if (w n (.inl ())).1 ∈ R then 1 else 0)) ∧
    (∀ k : Fin 3, centre a w k = centre b w k)

def recoveryRequest : Prop :=
  ∀ (ι : Type) (τ : ℝ) (D : Region) (c : Finset ℕ) (change : ℕ → ℝ)
    (w : ℕ → Joint (Unit ⊕ ι) τ D)
    (energy : Joint (Unit ⊕ ι) τ D → Set (Slice τ D) → ℝ),
    let pool := kept c change
    determines pool w energy ↔
      ∀ m ∈ pool, ∀ n ∈ pool, energy (w m) = energy (w n) →
        (w m (.inl ())).1 = (w n (.inl ())).1

end LocalReadout
