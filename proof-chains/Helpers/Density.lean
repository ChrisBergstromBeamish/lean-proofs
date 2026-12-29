import Claims.DensityRequest

/-!
Requires the static T03 density with its rest constant, positive C, v, radii
and f, and the vanishing internal derivatives of the uniform lift in the K
slice of densityRequest.
Already proved in Mathlib are positivity of squares and Finset.sum_pos'.
Proves here the sign and exact positive set before any regional integration.
G1–G7 cover every joint input of the specified class, including zero rates
and nodes. G8 adds one general result and no examples. G9–G10 use separate
physics review. The statement does not assert physical admission.
Exports RegionalWave.localEnergy for RegionalWave.regionalAmount.
-/

namespace RegionalWave

theorem localEnergy : delta% densityRequest := by
  intro ι τ D S i C v Rs Rc f value rate space inner w hC hv hs hc hf hi
  have hk : 0 < restConstant Rs Rc := by unfold restConstant; positivity
  simp only [density, hi, norm_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, add_zero]
  refine ⟨by positivity, ?_⟩
  constructor
  · intro hp
    by_contra! h
    simp [h.1, h.2.1, h.2.2] at hp
  · rintro (ht | ⟨j, hj⟩ | hq)
    · have := norm_pos_iff.mpr ht
      positivity
    · have hs : 0 < ∑ k, ‖space w k‖ ^ 2 :=
        Finset.sum_pos' (fun _ _ => sq_nonneg _)
          ⟨j, Finset.mem_univ _, sq_pos_iff.mpr (norm_ne_zero_iff.mpr hj)⟩
      positivity
    · have := norm_pos_iff.mpr hq
      positivity

end RegionalWave
