import Claims.RegroupRequest

/-!
Requires a complete allocation in K for an admitted joint state.
Already proved: N12a_i, reproduced from the A3 conservation source.
Proves here: the arbitrary finite partition recovers the energy in joules.
Exports ClosedSurface.regroup to ClosedSurface.exchanges.
-/
namespace Premise.Conservation
variable {ι κ : Type*}

theorem N12a_i (C : ℝ) (hC : C ≠ 0) (s : Finset ι) (E : ι → ℝ) (t : Finset κ) (σ : ι → κ → ℝ)
    (hσ : ∀ e ∈ s, ∑ j ∈ t, σ e j = 1) :
    ∑ j ∈ t, pieceAmount C hC s E σ j = amount C hC s E := by
  unfold pieceAmount amount
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [← Finset.sum_mul, hσ e he, one_mul]

end Premise.Conservation

open Premise.Conservation
namespace ClosedSurface

theorem regroup : delta% regroupRequest := by
  intro ι α β τ D S w C hC entries E parts share full
  rw [N12a_i C hC.ne' entries (E w) parts (share w) full]
  unfold amount
  field_simp

end ClosedSurface
