import Claims.SourceRequest
import Helpers.Division

/-!
Requires matched K preparations for all subsets of the chosen inventory.
Already proved: Division.partition removes imaginary boundaries.
Proves here: exact finite accumulation, and a necessary and sufficient test
for replacing actual increments by isolated responses. No independence law.
Exports Division.sources for any order, any component, including the empty set.
-/
namespace Division

theorem sources : delta% sourceRequest := by
  intro ι κ ord dec τ D c change state tag k alive x y
  have same : y = x := by
    funext A
    exact (partition (↥A) κ τ D (c A) (change A) (state A) (tag A) k (alive A)).2.2
  rw [same]
  -- Append the greatest label. All previous backgrounds stay unchanged.
  have accumulate (A : Finset ι) : x A - x ∅ =
      ∑ i ∈ A, (x (insert i (A.filter (· < i))) - x (A.filter (· < i))) := by
    refine Finset.induction_on_max A ?_ ?_
    · simp
    · intro j B last ih
      have fresh : j ∉ B := fun h => (lt_irrefl j) (last j h)
      have prev : (insert j B).filter (· < j) = B := by
        rw [Finset.filter_insert, ite_eq_right (lt_irrefl j), Finset.filter_eq_self.mpr last]
      rw [Finset.sum_insert fresh, prev]
      calc
        x (insert j B) - x ∅ = x (insert j B) - x B + (x B - x ∅) := by ring
        _ = _ := by
          rw [ih]
          apply congrArg (fun t : ℝ => x (insert j B) - x B + t)
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [Finset.filter_insert, ite_eq_right (not_lt_of_ge (last i hi).le)]
  refine ⟨accumulate, ?_, ?_⟩
  · -- Necessity: in the isolated sum, all terms except i cancel.
    intro additive B i j hi hj different
    have one (A : Finset ι) (h : i ∉ A) :
        x (insert i A) - x A = x {i} - x ∅ := by
      have larger := additive (insert i A)
      rw [Finset.sum_insert h] at larger
      linarith only [larger, additive A]
    exact (one (insert j B) (by simp [different, hi])).trans (one B hi).symm
  · -- Sufficiency: remove one other source at a time from the background.
    intro stable A
    have remove (B : Finset ι) : ∀ i, i ∉ B →
        x (insert i B) - x B = x {i} - x ∅ := by
      refine Finset.induction_on B ?_ ?_
      · intro i _
        simp
      · intro j S hj ih i hi
        have fresh : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
        have different : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self j S)
        exact (stable S i j fresh hj different).trans (ih i fresh)
    rw [accumulate A]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact remove (A.filter (· < i)) i (by simp)

end Division
