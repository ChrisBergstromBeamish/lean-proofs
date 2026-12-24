import Claims.VolumeRequest
import Mathlib.Util.TermReduce

/-!
Requires: one probability measure on the permitted joint 16D configurations.
The two event maps are measurable and their marginals are absolutely continuous
against the same supplied σ-finite physical volume.
Already proved: the map, Radon–Nikodym and withDensity integration laws.
Proves here: unit mass on both projections, then the curved overlap identity.
Exports: FrameVolume.overlap. Finiteness of the product requires a separate test.
-/
open FrameDomain MeasureTheory
open scoped ENNReal

namespace FrameVolume

theorem overlap : delta% VolumeRequest.request := by
  intro ι τ D S _ A _ V _ i j hi hj ai aj
  let π₁ := place (S := S) i
  let π₂ := place (S := S) j
  have h₁ := Measure.measurable_rnDeriv (A.map π₁) V
  have h₂ := Measure.measurable_rnDeriv (A.map π₂) V
  refine ⟨?_, ?_, ?_⟩
  · exact (Measure.lintegral_rnDeriv ai).trans (by rw [Measure.map_apply hi MeasurableSet.univ,
      Set.preimage_univ, measure_univ])
  · exact (Measure.lintegral_rnDeriv aj).trans (by rw [Measure.map_apply hj MeasurableSet.univ,
      Set.preimage_univ, measure_univ])
  · have h := lintegral_withDensity_eq_lintegral_mul V h₁ h₂
    rw [Measure.withDensity_rnDeriv_eq _ _ ai] at h
    exact h.symm.trans (lintegral_map h₂ hi)

end FrameVolume
