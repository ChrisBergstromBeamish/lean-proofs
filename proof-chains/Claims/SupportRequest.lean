import Shared.FrameDomain
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Requires ROOT.GEOMETRY, ROOT.GRANULARITY and ROOT.COLLAPSE for the
physical preparation. Each U j certifies integrability of its pairing
with the whole wave on the permitted joint slice in K.
Already proved in Mathlib: positivity of an integrable nonnegative
function's integral exactly on support of positive measure.
Question: in the C029/C300 canonical spectral representation, which modes
contribute positive energy? This conditional test allows zero rates and
an arbitrary mode measure. The physical pairing and rates are supplied.
Exports only the proposition PacketPlacement.supportRequest.
-/

open FrameDomain MeasureTheory
namespace PacketPlacement

def supportRequest : Prop :=
  ∀ (ι J : Type) (τ : ℝ) (D : Region) (S : Set (Joint ι τ D))
    [MeasurableSpace (Allowed S)] [MeasurableSpace J]
    (μ : Measure (Allowed S)) (ν : Measure J) (ψ : Allowed S → ℂ)
    (U : J → {u : Allowed S → ℂ // Integrable (fun w => star (u w) * ψ w) μ})
    (ω : J → ℝ),
    let b := fun j => ∫ w, star ((U j).val w) * ψ w ∂μ
    (∀ j, 0 ≤ ω j) →
    Integrable (fun j => ω j * ‖b j‖ ^ 2) ν →
    ((0 < ∫ j, ω j * ‖b j‖ ^ 2 ∂ν) ↔
      0 < ν {j | 0 < ω j ∧ b j ≠ 0})

end PacketPlacement
