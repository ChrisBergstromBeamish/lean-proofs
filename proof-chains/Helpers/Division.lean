import Claims.DivisionRequest

/-!
Requires finite equally likely joint outcomes on the admitted K slice.
Already proved in Mathlib: summation over fibres of a function.
Proves here: conserve probability and the particle 1 centre under any finite
subdivision, keeping zero energy change for every selected outcome.
Exports Division.partition to the source induction. No geometric symmetry.
-/
open FrameDomain
namespace Division

theorem partition : delta% partitionRequest := by
  intro ι κ inst τ D c change state tag k s hs
  have covers : ∀ n ∈ s, (tag ∘ state) n ∈ s.image (tag ∘ state) :=
    fun n hn => Finset.mem_image_of_mem _ hn
  refine ⟨fun n hn => (Finset.mem_filter.mp hn).2, ?_, ?_⟩
  · have mass := Finset.sum_fiberwise_of_maps_to covers (fun _ => (1 : ℝ))
    simp only [Function.comp_apply, Finset.sum_const, nsmul_eq_mul, mul_one] at mass
    have pos : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    rw [← Finset.sum_div, mass, div_self pos]
  · unfold grouped centre
    rw [← Finset.sum_div]
    exact congrArg (fun a : ℝ => a / s.card)
      (Finset.sum_fiberwise_of_maps_to covers (fun n => (state n (Sum.inl ())).1.val.2 k))

end Division
