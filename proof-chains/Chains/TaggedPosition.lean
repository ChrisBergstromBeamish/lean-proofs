import Claims.PositionRequest
import Helpers.Isolate

/-!
Finite reconstruction in K under the assignment and regional balances in
Tagged.positionRequest. Tagged.isolate works before averaging, even when
the outstanding contribution varies across candidates.
Exports Tagged.position. The site inventory need only cover the support.
-/
open FrameDomain Division
open scoped Classical
namespace Tagged

theorem position : delta% positionRequest := by
  intro ι τ D c change w sites initial outflow other q pool prob live cover nz balance
  have member (n : ℕ) (hn : n ∈ pool) (R : Set (Slice τ D)) :
      share initial (outflow n) (other n) R =
        (if (w n (.inl ())).1 ∈ R then 1 else 0) :=
    (isolate ι τ D (w n) initial (outflow n) (other n) (q n) (nz n hn) (balance n hn)).2 R
  have freq (R : Set (Slice τ D)) : prob R =
      ((pool.filter fun n => (w n (.inl ())).1 ∈ R).card : ℝ) / pool.card := by
    dsimp only [prob]
    rw [Finset.sum_congr rfl (fun n hn => member n hn R)]
    simp
  refine ⟨?_, freq, ?_⟩
  · have pos : (pool.card : ℝ) ≠ 0 := by exact_mod_cast live.card_pos.ne'
    rw [freq]
    simp [pos]
  · intro k
    change (∑ x ∈ sites, prob {x} * x.val.2 k) =
      (∑ n ∈ pool, (w n (.inl ())).1.val.2 k) / (pool.card : ℝ)
    dsimp only [prob]
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    simp [member n hn, ite_mul, cover n hn]

end Tagged
