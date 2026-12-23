import Claims.CombinedRequest
import Helpers.FrameTransport
import Helpers.FrameVolume
import Mathlib.Util.TermReduce

/-!
Requires: one admitted joint input on the bounded slice, the stationary clock
and reading laws, and the supplied common volume rule at Q's measured amount.
Already proved: FrameTransport.update and FrameVolume.overlap.
Proves here: evaluating that rule at the transported amount preserves both
normalizations and gives the overlap read with Q's own local amount.
Exports: FrameGravity.updatedOverlap. The volume law remains a physical input.
-/

open FrameDomain MeasureTheory
open scoped ENNReal

namespace FrameGravity

theorem updatedOverlap : delta% CombinedRequest.request := by
  intro ι τ D S _ A _ f m x w C M a b V _ i j pos step integ reading hi hj ai aj
  have ht := FrameTransport.update ι τ D S A f m x w C M a b pos step integ reading
  refine ⟨ht.1, ht.2, congrArg V ht.2.symm, ?_⟩
  rw [← ht.2]
  exact FrameVolume.overlap ι τ D S A (V (m A (x b))) i j hi hj ai aj

end FrameGravity
