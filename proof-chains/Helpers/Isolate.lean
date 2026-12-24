import Claims.IsolateRequest

/-!
One admitted joint draw in K. No constancy of the amount across draws.
Subtract every other contribution and signed outward transfer, then normalize
by this draw's residual on D. Exports Tagged.isolate to Tagged.position.
-/
open FrameDomain
open scoped Classical
namespace Tagged

theorem isolate : delta% isolateRequest := by
  intro ι τ D w initial outflow other q hq balance
  have residual (R : Set (Slice τ D)) :
      initial R - outflow R - other R =
      (if (w (.inl ())).1 ∈ R then q else 0) := by
    rw [balance R]
    ring
  have whole : initial Set.univ - outflow Set.univ - other Set.univ = q := by
    rw [residual, if_pos (Set.mem_univ _)]
  refine ⟨whole.symm ▸ hq, ?_⟩
  intro R
  change (initial R - outflow R - other R) /
    (initial Set.univ - outflow Set.univ - other Set.univ) = _
  rw [whole, residual R]
  by_cases h : (w (.inl ())).1 ∈ R <;> simp [h, hq]

end Tagged
