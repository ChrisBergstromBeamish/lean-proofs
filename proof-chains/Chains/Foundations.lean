import Claims.FoundationsRequest

/-!
Our Geometry · reusable implications of OG.1–5.
Everything here is conditional on the domains and operations in the requests.
The physical premises are documented in PREMISES.md. No physical axiom is
added to Lean. Each result can be used independently of the others.
-/
noncomputable section
open FrameDomain
namespace Foundations

theorem dimensions : dimensionRequest := by
  simp [dimensionRequest, AllSlots, InternalSlots, SpecialSlots]

theorem conjugate : delta% conjugateRequest := by
  intro ι τ D S project s M ω k r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases r
    simp [reflectMode]
  all_goals simp only [energy, turn, reflectMode, quarter] <;> ring

theorem balance : delta% balanceRequest := by
  intro ι τ D S before known missing outgoing h
  have remaining (s : Allowed S) : known s + missing s = before - outgoing s :=
    eq_sub_iff_add_eq.mpr (h s)
  refine ⟨?_, ?_, ?_⟩
  · intro s
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact remaining s
  · intro s t same
    rw [remaining s, remaining t, same]
  · intro s closed
    rw [remaining s, closed, sub_zero]

theorem reading : delta% readingRequest := by
  intro f γ m amount hf hγ
  rw [div_eq_iff hγ.ne', eq_div_iff hf.ne', mul_comm m f, mul_comm γ amount]

theorem impulse : delta% impulseRequest := by
  intro ι entries p change h
  rw [Finset.sum_add_distrib, h, add_zero]

theorem paths : delta% pathsRequest := by
  classical
  intro ι D n A left right weight separated a b
  rw [Finset.sum_union separated]
  change weight * power (a + b) = _
  simp only [power, Complex.add_re, Complex.add_im]
  ring

theorem harmonic : delta% harmonicRequest := by
  refine ⟨fun _ pos div => Nat.le_of_dvd pos div, dvd_refl _, ?_⟩
  intro C L hL
  field_simp <;> ring

theorem survival : delta% survivalRequest := by
  rintro ⟨a, b⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [paired, swap, add_comm]
  · simp [swap, eq_comm]
  · change (((a + b) / 2, (b + a) / 2) : ℂ × ℂ) = (0, 0) ↔ a + b = 0
    rw [add_comm b a, Prod.mk.injEq]
    simp
  · apply Prod.ext <;> simp only [paired, swap] <;> ring

theorem nodes : delta% nodesRequest := by
  have form (A θ t : ℝ) : wave A θ t = 2 * A * Real.cos (3 * θ) * Real.cos t := by
    rw [wave, Real.cos_sub, Real.cos_add]
    ring
  refine ⟨form, ?_, ?_⟩
  · intro A t
    rw [form, show 3 * (Real.pi / 6) = Real.pi / 2 by ring,
        Real.cos_pi_div_two, mul_zero, zero_mul]
  · intro A hA
    simp [form, hA]

theorem exchange : delta% exchangeRequest := by
  norm_num [swap, paired, Prod.ext_iff]

theorem reversal : delta% reversalRequest := by
  intro ι τ D S n incoming direction weight visits canSelect rule s hv hdir hw hsum
  obtain ⟨fixed, _, cancel, _⟩ := survival (visits s)
  constructor
  · exact rule s hv hdir hw fixed (fun h => hsum (cancel.mp h))
  · intro same
    apply hv
    funext j
    have hj := congrFun (hdir.symm.trans same) j
    change -(incoming j) = incoming j at hj
    change incoming j = 0
    linarith

end Foundations
