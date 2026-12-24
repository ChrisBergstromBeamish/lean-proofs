import Shared.FrameDomain

/-!
Requires one bounded K slice, joint 16D states with both linked returns, and
energies already placed inside the surface. Include binding and interactions once.
Already proved: A3 N12a_i regroups allocated entries. Its definitions below
are taken from ConservationPremise.lean, N4a and N12a.
Proves here: the independent contract for regrouping one actual state.
Exports ClosedSurface.regroupRequest. C is in m/s, energy in J, amount in kg.
-/
noncomputable section
open FrameDomain

namespace Premise.Conservation

variable {ι κ : Type*}

def amount (C : ℝ) (_hC : C ≠ 0) (s : Finset ι) (E : ι → ℝ) : ℝ := 1 / C ^ 2 * ∑ e ∈ s, E e

def pieceAmount (C : ℝ) (_hC : C ≠ 0) (s : Finset ι) (E : ι → ℝ) (σ : ι → κ → ℝ) (j : κ) : ℝ :=
  1 / C ^ 2 * ∑ e ∈ s, σ e j * E e

end Premise.Conservation

namespace ClosedSurface
open Premise.Conservation

/-- Arbitrary finite allocation, any admitted joint configuration, all entries once. -/
def regroupRequest : Prop :=
  ∀ (ι α β : Type) (τ : ℝ) (D : Region) (S : Set (Joint ι τ D))
    (w : Allowed S) (C : ℝ) (hC : 0 < C)
    (entries : Finset α) (E : Allowed S → α → ℝ)
    (parts : Finset β) (share : Allowed S → α → β → ℝ),
    (∀ a ∈ entries, ∑ b ∈ parts, share w a b = 1) →
    (∑ b ∈ parts, pieceAmount C hC.ne' entries (E w) (share w) b) * C ^ 2 =
      ∑ a ∈ entries, E w a

end ClosedSurface
