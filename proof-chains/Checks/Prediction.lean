import Init

/-!
Logic only. Each index identifies a particular test, including its occasion.
The reference history supplies the recorded answers. There is no restriction
on histories beyond agreement at every observed index. A physical theory
may impose further relations between readings and restrict this class.
-/
universe u v
namespace Prediction

/-- An unobserved result is guaranteed to pass on all completions of the
record exactly when the criterion accepts every outcome. -/
theorem untested {Test : Type u} {Outcome : Type v} (observed : Test → Prop)
    (record : Test → Outcome) (nextTest : Test) (fresh : ¬ observed nextTest)
    (passes : Outcome → Prop) :
    (∀ h : Test → Outcome, (∀ i, observed i → h i = record i) → passes (h nextTest)) ↔
      ∀ y, passes y := by
  classical
  constructor
  · intro guaranteed y
    let h := fun i => if i = nextTest then y else record i
    have matchesRecord : ∀ i, observed i → h i = record i := by
      intro i hi
      have different : i ≠ nextTest := fun e => fresh (e ▸ hi)
      exact ite_eq_right different
    have result := guaranteed h matchesRecord
    exact (show h nextTest = y from ite_eq_left rfl) ▸ result
  · intro allPass h _
    exact allPass (h nextTest)

end Prediction
