import Claims.TransportRequest
import Mathlib.Util.TermReduce

/-!
Requires: the same admitted 16D joint input at every step, local clock balance,
integrable work on the admitted segment and separate platform readings.
Already proved: Mathlib log derivative and fundamental theorem of calculus.
Proves here: the directed clock and amount changes on any such finite segment.
Exports: FrameTransport.update. This does not derive a physical clock field.
-/
open MeasureTheory FrameDomain

namespace FrameTransport

theorem update : delta% TransportRequest.request := by
  intro ι τ D S _ A f m x w C M a b pos step integ reading
  have dlog : ∀ s ∈ Set.uIcc a b, HasDerivAt
      (fun t => Real.log (f A (x t))) (w s / (C ^ 2 * f A (x s))) s := by
    intro s hs
    exact ((step s hs).log (pos s hs).ne').congr_deriv (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)
  have work := intervalIntegral.integral_eq_sub_of_hasDerivAt dlog integ
  have ha := pos a Set.left_mem_uIcc
  have hb := pos b Set.right_mem_uIcc
  rw [work, neg_sub, Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
  refine ⟨rfl, ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hb.ne', mul_comm (m A (x b))]
  exact (reading b Set.right_mem_uIcc).trans (reading a Set.left_mem_uIcc).symm

end FrameTransport
