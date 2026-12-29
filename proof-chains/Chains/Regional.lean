import Claims.RegionalRequest
import Helpers.Density

/-!
Requires the K slice and derivative data of regionalRequest. On the
measurable tagged preimage, assume integrable static free energy.
Already proved are RegionalWave.localEnergy on that same state and
MeasureTheory.integral_pos_iff_support_of_nonneg for the integral.
Proves here the regional sign and the exact test for signed compensation.
G1–G7 cover arbitrary regions and independent signed energies, including
null regions. G8 adds one general proof and no examples. G9–G10 retain
the separate review of the placement and stationary source interpretation.
Exports RegionalWave.regionalAmount in K units of energy divided by C².
-/

open FrameDomain MeasureTheory
namespace RegionalWave

theorem regionalAmount : delta% regionalRequest := by
  intro ι τ D S mS μ i C v Rs Rc f value rate space inner R B₀ B₁ W e hC hv hRs hRc hf hi hW he E
  have point := fun w => localEnergy ι τ D S i C v Rs Rc f value rate space inner w
    hC hv hRs hRc (hf w) (hi w)
  have hn : 0 ≤ e := fun w => (point w).1
  have hs : Function.support e =
      {w | rate w ≠ 0 ∨ (∃ j, space w j ≠ 0) ∨ value w ≠ 0} := by
    ext w
    exact (hn w).lt_iff_ne'.symm.trans (point w).2
  have hc : 0 < C ^ 2 := sq_pos_iff.mpr hC.ne'
  refine ⟨div_nonneg (integral_nonneg hn) hc.le, ?_, ?_⟩
  · rw [div_pos_iff_of_pos_right hc, ← hs, ← Measure.restrict_apply' hW]
    exact integral_pos_iff_support_of_nonneg hn he
  · rw [div_left_inj₀ hc.ne']
    constructor <;> intro h <;> linarith

end RegionalWave
