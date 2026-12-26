import ContrastRequest

/-!
Requires P1 linked geometry, G1 complete packets, A5 aligned admitted joint
labels in a bounded K slice, actual unnormalized physical shares and a common
reading. OBS-111 and OBS-119 identify example readings, not their probabilities.
Already proved in Mathlib: Finset.sum_sub_distrib, Finset.sum_mul, div_mul_cancel₀.
Proves here the reviewed change of a finite conditional mean with arbitrary
nonnegative shares and positive totals. G1–G7 cover all menus and all real
readings. G8 requires just this declaration. G9–G10 compare the independent
target and the scope of each supplied physical input.
Exports DarkReturn.contrast, in the units of the reading, for the interference
calculation. No action, trajectory or apparatus model is inferred.
-/
namespace DarkReturn

theorem contrast : delta% contrastRequest := by
  intro ι τ D S menu w₀ w₁ X Z₀ Z₁ m₀ m₁ _ _ h₀ h₁
  have e₀ : m₀ * Z₀ = ∑ j ∈ menu, w₀ j * X j := div_mul_cancel₀ _ h₀.ne'
  have e₁ : m₁ * Z₁ = ∑ j ∈ menu, w₁ j * X j := div_mul_cancel₀ _ h₁.ne'
  rw [eq_div_iff h₁.ne']
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [← e₁, ← e₀]
  dsimp only [Z₀, Z₁]
  ring

end DarkReturn
