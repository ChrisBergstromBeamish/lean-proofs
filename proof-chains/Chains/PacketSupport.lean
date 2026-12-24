import Claims.SupportRequest

/-!
Requires the permission set, joint physical measure, integrable mode pairings,
nonnegative K rates and integrable spectral energy of supportRequest.
Already proved: MeasureTheory.integral_pos_iff_support_of_nonneg.
Proves here: exact support for the coherent 16D projection. G1–G7 apply to
all allowed subsets and spectral measures, including continuous spectra and
zero modes. G8 adds one general application and no examples. G9–G10 use the
separate source and physics review for this conditional spectral statement.
Exports PacketPlacement.energySupport to the complete allocation step.
-/

open FrameDomain MeasureTheory
namespace PacketPlacement

theorem energySupport : delta% supportRequest := by
  intro ι J τ D S mS mJ μ ν ψ U ω b hω hE
  have hs : Function.support (fun j => ω j * ‖b j‖ ^ 2) =
      {j | 0 < ω j ∧ b j ≠ 0} := by
    ext j
    change ω j * ‖b j‖ ^ 2 ≠ 0 ↔ 0 < ω j ∧ b j ≠ 0
    constructor
    · intro h
      exact ⟨lt_of_le_of_ne (hω j) (fun e => h (by rw [← e, zero_mul])),
             fun e => h (by simp [e])⟩
    · rintro ⟨hp, hb⟩
      exact mul_ne_zero hp.ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr hb))
  rw [← hs]
  exact integral_pos_iff_support_of_nonneg
    (fun j => mul_nonneg (hω j) (sq_nonneg ‖b j‖)) hE

end PacketPlacement
