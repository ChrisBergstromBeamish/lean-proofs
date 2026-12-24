import Claims.LocalExchangeRequest
import Helpers.Recovery

/-!
Proves the exact regional difference and applies LocalReadout.recover.
The common contributions are already evaluated in K. Each tagged amount is
placed at its event. Both assignments pass the full-slice energy test.
Exports LocalReadout.exchange. Physical admissibility is a separate question.
-/
open FrameDomain Division
open scoped Classical
namespace LocalReadout

theorem exchange : delta% exchangeRequest := by
  intro τ D a b u v q r rest w energy change pool
  have allKept : pool = {0, 1} := by
    change ({0, 1} : Finset ℕ).filter (fun n => change n = 0) = {0, 1}
    simp [change, energy]
  have diff (R : Set (Slice τ D)) : energy (w 0) R - energy (w 1) R =
      (q - r) * ((if a ∈ R then 1 else 0) - (if b ∈ R then 1 else 0)) := by
    by_cases ha : a ∈ R <;> by_cases hb : b ∈ R <;>
      simp [w, energy, ha, hb] <;> ring
  refine ⟨allKept, diff, ?_⟩
  refine Iff.trans (recover Unit τ D {0, 1} change w energy) ?_
  change (∀ m ∈ pool, ∀ n ∈ pool, energy (w m) = energy (w n) →
    (w m (.inl ())).1 = (w n (.inl ())).1) ↔ _
  rw [allKept]
  constructor
  · intro h
    by_cases eq : q = r
    · have same : energy (w 0) = energy (w 1) := by
        funext R
        exact sub_eq_zero.mp (by rw [diff, eq, sub_self, zero_mul])
      left
      simpa [w] using h 0 (by simp) 1 (by simp) same
    · exact Or.inr eq
  · intro h m hm n hn same
    by_cases hab : a = b
    · simp [w, hab]
    have sep : energy (w 0) ≠ energy (w 1) := by
      intro eq
      have localDiff := diff {a}
      rw [eq, sub_self] at localDiff
      exact h.resolve_left hab (sub_eq_zero.mp (by simpa [Ne.symm hab] using localDiff.symm))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm hn
    rcases hm with rfl | rfl <;> rcases hn with rfl | rfl
    · rfl
    · exact (sep same).elim
    · exact (sep same.symm).elim
    · rfl

end LocalReadout
