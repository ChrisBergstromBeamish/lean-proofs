import Claims.RegroupRequest

/-!
Independent target for the general finite history. D is the same region in K
at each slice. Participants and energy entries may change at every exchange.
Requires complete balance at each step, positive C and full allocation.
The two endpoint hypotheses implement the stationary reading rule of
OBL-CF2 §4.2(c) in amount units. No restriction on intermediate readings.
Already proved separately: A3 N12a_i and ClosedSurface.regroup.
Exports ClosedSurface.exchangeRequest. No local displacement law is assumed.
-/
open FrameDomain Premise.Conservation
namespace ClosedSurface

def exchangeRequest : Prop :=
  ∀ (α β : Type) (D : Region) (C : ℝ) (hC : 0 < C) (L : ℕ)
    (τ : ℕ → ℝ) (I : ℕ → Type)
    (S : ∀ n, Set (Joint (I n) (τ n) D)) (w : ∀ n, Allowed (S n))
    (entries : ℕ → Finset α) (E : ∀ n, Allowed (S n) → α → ℝ)
    (parts : ℕ → Finset β) (share : ∀ n, Allowed (S n) → α → β → ℝ)
    (outflow : ℕ → ℝ) (reading : ∀ n, Allowed (S n) → ℝ),
    let energy := fun n => ∑ a ∈ entries n, E n (w n) a
    let mass := fun n => ∑ b ∈ parts n,
      pieceAmount C hC.ne' (entries n) (E n (w n)) (share n (w n)) b
    (∀ n ≤ L, ∀ a ∈ entries n, ∑ b ∈ parts n, share n (w n) a b = 1) →
    (∀ n < L, energy (n + 1) + outflow n = energy n) →
    (∀ k ≤ L, mass k + (∑ j ∈ Finset.range k, outflow j) / C^2 = mass 0) ∧
    (reading 0 (w 0) = mass 0 → reading L (w L) = mass L →
      reading L (w L) + (∑ j ∈ Finset.range L, outflow j) / C^2 = reading 0 (w 0) ∧
      ((∀ j < L, outflow j = 0) → reading L (w L) = reading 0 (w 0)))

end ClosedSurface
