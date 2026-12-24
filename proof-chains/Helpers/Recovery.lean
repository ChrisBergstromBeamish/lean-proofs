import Claims.RecoveryRequest

/-!
Requires complete candidates on one K slice and the regional measurement map.
Proves the exact recovery criterion. Singleton selections test necessity.
Conversely, every position test can be evaluated on the observed profiles.
There is no additional physical premise or observability assumption.
Exports LocalReadout.recover to LocalReadout.exchange.
-/
open FrameDomain Division
open scoped Classical
namespace LocalReadout

theorem recover : delta% recoveryRequest := by
  intro ι τ D c change w energy pool
  constructor
  · intro h m hm n hn he
    have tests : ∀ f : (Set (Slice τ D) → ℝ) → ℝ,
        average {m} (fun i => f (energy (w i))) =
        average {n} (fun i => f (energy (w i))) := by
      intro f
      simp [average, he]
    have single := (h {m} {n} (Finset.singleton_subset_iff.mpr hm)
      (Finset.singleton_subset_iff.mpr hn) (Finset.singleton_nonempty m)
      (Finset.singleton_nonempty n) tests).1 {(w n (.inl ())).1}
    by_contra hnq
    simp only [average, Finset.sum_singleton, Finset.card_singleton,
      Nat.cast_one, div_one, Set.mem_singleton_iff, if_neg hnq, if_true] at single
    exact zero_ne_one single
  · intro unique a b ha hb _ _ law
    have transfer (g : Slice τ D → ℝ) :
        average a (fun n => g (w n (.inl ())).1) =
        average b (fun n => g (w n (.inl ())).1) := by
      let test := fun P : Set (Slice τ D) → ℝ =>
        if h : ∃ i ∈ pool, energy (w i) = P then g (w h.choose (.inl ())).1 else 0
      have liftTest (s : Finset ℕ) (hs : s ⊆ pool) :
          average s (fun i => test (energy (w i))) =
          average s (fun i => g (w i (.inl ())).1) := by
        unfold average
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have witness : ∃ j ∈ pool, energy (w j) = energy (w i) := ⟨i, hs hi, rfl⟩
        dsimp only [test]
        rw [dite_eq_left witness]
        exact congrArg g (unique _ witness.choose_spec.1 i (hs hi) witness.choose_spec.2)
      exact (liftTest a ha).symm.trans ((law test).trans (liftTest b hb))
    exact ⟨fun R => transfer (fun x => if x ∈ R then 1 else 0),
      fun k => transfer (fun x => x.val.2 k)⟩

end LocalReadout
