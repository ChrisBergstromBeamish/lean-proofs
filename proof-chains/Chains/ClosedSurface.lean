import Claims.ExchangeRequest
import Helpers.Regroup

/-!
General finite exchange theorem, OBL-CF2 §4.2(c) and OBL-WM-S1.
Requires complete placed energies in K and the signed balance at each step.
Already proved: ClosedSurface.regroup applies A3 N12a_i on each joint state.
Proves here: all prefix balances by induction and the calibrated endpoint
comparison. Only the latter uses the two stationary surface identifications.
Exports ClosedSurface.exchanges. No restriction on the number of participants
or on individual energy changes. No implication for a pointwise force.
-/
namespace ClosedSurface

theorem exchanges : delta% exchangeRequest := by
  intro α β D C hC L τ I S w entries E parts share outflow reading energy mass full balance
  have recover (n : ℕ) (hn : n ≤ L) : mass n * C ^ 2 = energy n :=
    regroup (I n) α β (τ n) D (S n) (w n) C hC (entries n) (E n)
      (parts n) (share n) (full n hn)
  have history (k : ℕ) (hk : k ≤ L) :
      mass k + (∑ j ∈ Finset.range k, outflow j) / C ^ 2 = mass 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have prev := Nat.le_of_succ_le hk
      have step : mass (k+1) + outflow k / C ^ 2 = mass k := by
        apply mul_right_cancel₀ (pow_ne_zero 2 hC.ne')
        rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hC.ne'), recover (k+1) hk,
            recover k prev]
        exact balance k hk
      rw [Finset.sum_range_succ, add_div]
      linarith only [step, ih prev]
  refine ⟨history, ?_⟩
  intro start finish
  rw [start, finish]
  refine ⟨history L le_rfl, ?_⟩
  intro closed
  have noLoss : ∑ j ∈ Finset.range L, outflow j = 0 :=
    Finset.sum_eq_zero fun j hj => closed j (Finset.mem_range.mp hj)
  simpa only [noLoss, zero_div, add_zero] using history L le_rfl

end ClosedSurface
