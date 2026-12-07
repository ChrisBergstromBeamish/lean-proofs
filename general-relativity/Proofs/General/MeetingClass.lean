import Mathlib

/-!
# General/MeetingClass: the meeting of an object with its own surface, at a finite own time

Module `Proofs.General.MeetingClass` (Document 11, `gr-doc11-beyond`). Imports Mathlib only: the
statements placed here are mathematics on every real function along an own time and every level
function of the clock surfaces (the scratch file's imports of `Proofs.General.Motion` and
`Proofs.General.Merge` serve its other statements, which are not placed here).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last section prints the axioms of every theorem. No existing file of the root is changed: this file is new (LEAN-WRITER-5G, 6 December 2026, stage 1 of the proof batch, the author's go, msg_1464).

Rule 8 (DERIVE-MEETING-CLASS section 8; IMPORT, comparison side, never a premise here): one causal boundary for every observer, made by carrying one observer's number, A's, to everyone (α_i = β_i for every observer i, Document 10 (M2)); with A's number laid over every place, every observer's surface is A's own surface. These theorems meet each object's OWN surface: at a finite own time, outside it before (MC-3), and, where the clock rate tends to zero, before `Z` at a place where the clock rate is positive, with no hypothesis past `Z` (MC-6); no causal boundary is placed where a clock rate reaches zero. Where the premise stops holding, and what decides: that section. The burden is on the premise.

Placed with their proofs, word for word, from
`<scratch root>\fix_meeting_class\DeriveMeetingClass_fix_copy.lean` (the same bytes
as `check_freeze_round3_b\fix_DeriveMeetingClass_fix_copy.lean`, which the plan names for the first), in
the plan's order:
* **`crossing_of_negative_derivative`** (MC-4; the general form of R185/R186);
* **`passage_time`** (R191, MC-3 (i)); **`meets_at_finite_own_time`** (R174, MC-3 (ii));
* **`meets_before_zero`** (R176, MC-6 at `Z`), with the step it calls, `meets_before_platforms_inside`
  (MC-6; FROZEN.json has a row of that name, frozen for gr-doc11-beyond, not in this part);
* **`level_where_share_rises_of_unbounded`** (R173, MC-5 from "no bound" alone: the checker's,
  `CheckMeetingClass` in the scratch file).

No body, centre, number of bodies, shape, chosen clock or region named by `L` enters a statement; there
is no difference between inside and outside `L`.
-/

open Filter Topology

namespace Proofs.General.MeetingClass

/-! ## MC-4. A crossing at a place, from the sign of a derivative -/

/-- **MC-4.** If `φ` has the derivative `φ' < 0` at the own time `0` and `φ 0 = 0`, then `φ > 0` at
every own time close enough before `0` and `φ < 0` at every own time close enough after it: the
object passes from outside its own surface (`φ = ε − e > 0`) to inside it at the own time `0`.

Placement (LEAN-WRITER-5G, 6 December 2026): register row R185/R186 (general form), `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 19 (PLACE); placed from `patterns_codex2\fix_meeting_class\DeriveMeetingClass_fix_copy.lean` line 177; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` 1e5d2765b9cbff97...). Class: CHECK-FREEZE-5: G3, G4: general in its class, no place singled out (the gate's check B re-read on the text). -/
theorem crossing_of_negative_derivative {φ : ℝ → ℝ} {φ' : ℝ} (h : HasDerivAt φ φ' 0)
    (h0 : φ 0 = 0) (hneg : φ' < 0) :
    (∀ᶠ τ in 𝓝[<] (0 : ℝ), 0 < φ τ) ∧ (∀ᶠ τ in 𝓝[>] (0 : ℝ), φ τ < 0) := by
  have hs := hasDerivAt_iff_tendsto_slope.mp h
  have hev : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), slope φ 0 τ < 0 := hs (Iio_mem_nhds hneg)
  have hsl : ∀ τ, slope φ 0 τ = φ τ / τ := by
    intro τ
    rw [slope_def_field, h0, sub_zero, sub_zero]
  constructor
  · have hev' : ∀ᶠ τ in 𝓝[<] (0 : ℝ), slope φ 0 τ < 0 :=
      nhdsWithin_mono (0 : ℝ) (show Set.Iio (0 : ℝ) ⊆ {0}ᶜ from fun τ hτ => hτ.ne) hev
    filter_upwards [hev', self_mem_nhdsWithin] with τ h1 h2
    rw [hsl] at h1
    have h2' : τ < 0 := h2
    rcases div_neg_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ha
    · linarith
  · have hev' : ∀ᶠ τ in 𝓝[>] (0 : ℝ), slope φ 0 τ < 0 :=
      nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun τ hτ => hτ.ne') hev
    filter_upwards [hev', self_mem_nhdsWithin] with τ h1 h2
    rw [hsl] at h1
    have h2' : 0 < τ := h2
    rcases div_neg_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · linarith
    · exact ha

/-! ## MC-3. The meeting at a finite own time: the earliest own time, and equality -/

/-- **MC-3 (i), every function along the own time, no continuity.** If `D τ₁ ≤ 0` with
`τ₀ ≤ τ₁` (the statement does not ask `D τ₀ > 0`; without it `τs` may be `τ₀`), there is a passage time `τs ∈ [τ₀, τ₁]` (finite) before which `D > 0`
at every own time, and with own times in `[τs, τ₁]` arbitrarily close to it where `D ≤ 0`.

Placement (LEAN-WRITER-5G, 6 December 2026): register row R191, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 20 (PLACE); placed from `patterns_codex2\fix_meeting_class\DeriveMeetingClass_fix_copy.lean` line 116; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` a9b2b8b8131ef667...). Class: GENERAL (every path, every motion; every arrangement in its class; no shape and no number of bodies). -/
theorem passage_time {D : ℝ → ℝ} {τ₀ τ₁ : ℝ} (h01 : τ₀ ≤ τ₁) (h1 : D τ₁ ≤ 0) :
    ∃ τs ∈ Set.Icc τ₀ τ₁, (∀ τ ∈ Set.Ico τ₀ τs, 0 < D τ) ∧
      ∀ δ > 0, ∃ τ ∈ Set.Icc τs τ₁, τ < τs + δ ∧ D τ ≤ 0 := by
  set S := Set.Icc τ₀ τ₁ ∩ {τ | D τ ≤ 0} with hS
  have hSne : S.Nonempty := ⟨τ₁, ⟨h01, le_rfl⟩, h1⟩
  have hSb : BddBelow S := ⟨τ₀, fun τ hτ => hτ.1.1⟩
  refine ⟨sInf S, ⟨le_csInf hSne (fun τ hτ => hτ.1.1), csInf_le hSb ⟨⟨h01, le_rfl⟩, h1⟩⟩,
    ?_, ?_⟩
  · intro τ hτ
    by_contra hneg
    have hmem : τ ∈ S :=
      ⟨⟨hτ.1, le_trans hτ.2.le (csInf_le hSb ⟨⟨h01, le_rfl⟩, h1⟩)⟩, not_lt.mp hneg⟩
    have := csInf_le hSb hmem
    linarith [hτ.2]
  · intro δ hδ
    obtain ⟨τ, hτS, hτlt⟩ := exists_lt_of_csInf_lt hSne (show sInf S < sInf S + δ by linarith)
    exact ⟨τ, ⟨csInf_le hSb hτS, hτS.1.2⟩, hτlt, hτS.2⟩

/-- **MC-3 (ii), with continuity: the meeting.** If `D` is continuous on `[τ₀, τ₁]`, `D τ₀ > 0`
and `D τ₁ ≤ 0`, there is an own time `τs ∈ (τ₀, τ₁]` with `D τs = 0`, and `D > 0` at every own
time of `[τ₀, τs)`: the object meets its own surface at a finite own time, and is outside it
before.

Placement (LEAN-WRITER-5G, 6 December 2026): register row R174, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 21 (PLACE); placed from `patterns_codex2\fix_meeting_class\DeriveMeetingClass_fix_copy.lean` line 138; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` 5b8221259f25f9ba...). Class: GENERAL (every path, every motion; every arrangement in its class; no shape and no number of bodies). -/
theorem meets_at_finite_own_time {D : ℝ → ℝ} {τ₀ τ₁ : ℝ} (h01 : τ₀ ≤ τ₁)
    (hD : ContinuousOn D (Set.Icc τ₀ τ₁)) (h0 : 0 < D τ₀) (h1 : D τ₁ ≤ 0) :
    ∃ τs ∈ Set.Ioc τ₀ τ₁, D τs = 0 ∧ ∀ τ ∈ Set.Ico τ₀ τs, 0 < D τ := by
  set S := Set.Icc τ₀ τ₁ ∩ D ⁻¹' Set.Iic 0 with hS
  have hSc : IsClosed S := hD.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨τ₁, ⟨h01, le_rfl⟩, h1⟩
  have hSb : BddBelow S := ⟨τ₀, fun τ hτ => hτ.1.1⟩
  have hmem : sInf S ∈ S := hSc.csInf_mem hSne hSb
  have hle : ∀ τ ∈ S, sInf S ≤ τ := fun τ hτ => csInf_le hSb hτ
  have hDs : D (sInf S) ≤ 0 := hmem.2
  have hτs0 : τ₀ < sInf S := by
    rcases lt_or_eq_of_le hmem.1.1 with h | h
    · exact h
    · exfalso
      rw [← h] at hDs
      linarith
  have hpos : ∀ τ ∈ Set.Ico τ₀ (sInf S), 0 < D τ := by
    intro τ hτ
    by_contra hneg
    have hτS : τ ∈ S := ⟨⟨hτ.1, le_trans hτ.2.le hmem.1.2⟩, not_lt.mp hneg⟩
    have := hle τ hτS
    linarith [hτ.2]
  refine ⟨sInf S, ⟨hτs0, hmem.1.2⟩, ?_, hpos⟩
  have hT : IsClosed (Set.Icc τ₀ (sInf S) ∩ D ⁻¹' Set.Ici 0) :=
    (hD.mono (Set.Icc_subset_Icc le_rfl hmem.1.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici
  have hsub : Set.Ico τ₀ (sInf S) ⊆ Set.Icc τ₀ (sInf S) ∩ D ⁻¹' Set.Ici 0 :=
    fun τ hτ => ⟨Set.Ico_subset_Icc_self hτ, (hpos τ hτ).le⟩
  have hcl : closure (Set.Ico τ₀ (sInf S)) ⊆ Set.Icc τ₀ (sInf S) ∩ D ⁻¹' Set.Ici 0 :=
    hT.closure_subset_iff.mpr hsub
  rw [closure_Ico hτs0.ne] at hcl
  have hge : 0 ≤ D (sInf S) := (hcl ⟨hτs0.le, le_rfl⟩).2
  linarith

/-! ## MC-6. Every object that reaches a place where the platform observer is on or inside its own
surface meets its own surface first; in particular before `Z` -/

/-- **MC-6.** Along an own time, with `F = f²` the square of the clock rate at the object's place,
`K = u/R` (the share of the amount inside over the area radius of the clock surface through it),
and `E = γ·f` (in any motion; on a free path of a still arrangement the constant `e`): if it starts
outside its own surface (`E τ₀·K τ₀ < F τ₀`), `F − E·K` is continuous on `[τ₀, τ₁]`, and at `τ₁`
the platform observer at its place is on or inside its own surface (`f ≤ K`) with `f ≤ E`
(`γ ≥ 1`), then it meets its own surface at a finite own time `τs ∈ (τ₀, τ₁]`, where `F = E·K`,
outside it before.

Placement (LEAN-WRITER-5G, 6 December 2026; the paragraph added on REV-LEAN-5G's decision item 2): FROZEN.json row `meets_before_platforms_inside` (gr-doc11-beyond, Card C (MC-6), state frozen; GENERAL: every path, every motion; every arrangement in its class), placed as its own row and called by `meets_before_zero`; from `patterns_codex2/fix_meeting_class/DeriveMeetingClass_fix_copy.lean`; the statement is the text frozen in `plan/FROZEN.json`, byte for byte (`tools/freeze_hash.py` `sha256_full` 96d1caa70b90db1b...). -/
theorem meets_before_platforms_inside {f K E : ℝ → ℝ} {τ₀ τ₁ : ℝ} (h01 : τ₀ ≤ τ₁)
    (hcont : ContinuousOn (fun τ => f τ ^ 2 - E τ * K τ) (Set.Icc τ₀ τ₁))
    (hstart : E τ₀ * K τ₀ < f τ₀ ^ 2)
    (hf1 : 0 ≤ f τ₁) (hfK : f τ₁ ≤ K τ₁) (hfE : f τ₁ ≤ E τ₁) :
    ∃ τs ∈ Set.Ioc τ₀ τ₁, f τs ^ 2 = E τs * K τs ∧
      ∀ τ ∈ Set.Ico τ₀ τs, E τ * K τ < f τ ^ 2 := by
  have h1 : f τ₁ ^ 2 - E τ₁ * K τ₁ ≤ 0 := by
    have hK : 0 ≤ K τ₁ := le_trans hf1 hfK
    nlinarith [mul_le_mul_of_nonneg_left hfK hf1, mul_le_mul_of_nonneg_right hfE hK]
  obtain ⟨τs, hτs, hz, hpos⟩ :=
    meets_at_finite_own_time (D := fun τ => f τ ^ 2 - E τ * K τ) h01
      hcont (show 0 < f τ₀ ^ 2 - E τ₀ * K τ₀ by linarith) h1
  have hz' : f τs ^ 2 - E τs * K τs = 0 := hz
  refine ⟨τs, hτs, by linarith, fun τ hτ => ?_⟩
  have h' : 0 < f τ ^ 2 - E τ * K τ := hpos τ hτ
  linarith

/-- **MC-6, the form at `Z`, in any motion.** If, as the own time tends to `τZ` from below, the
clock rate at the object's place tends to `0` (the object reaches `Z`) while `K` stays at least
`k₀ > 0` (a positive amount inside the clock surfaces there), `f > 0` before `τZ` (the platforms'
side), `f ≤ E` (`γ ≥ 1`), and the object starts outside its own surface at `τ₀ < τZ` with
`F − E·K` continuous on `[τ₀, τZ)`: it meets its own surface at a finite own time `τs ∈ (τ₀, τZ)`,
at a place where `f > 0`: before `Z`, with no hypothesis past `Z`.

Placement (LEAN-WRITER-5G, 6 December 2026): register row R176, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 22 (PLACE); placed from `patterns_codex2\fix_meeting_class\DeriveMeetingClass_fix_copy.lean` line 302; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` 781718755a34ddce...). Class: GENERAL (every path, every motion; every arrangement in its class; no shape and no number of bodies). -/
theorem meets_before_zero {f K E : ℝ → ℝ} {k₀ τ₀ τZ : ℝ} (hk₀ : 0 < k₀) (h0Z : τ₀ < τZ)
    (hcont : ContinuousOn (fun τ => f τ ^ 2 - E τ * K τ) (Set.Ico τ₀ τZ))
    (hK : ∀ τ ∈ Set.Ico τ₀ τZ, k₀ ≤ K τ)
    (hfZ : Tendsto f (𝓝[<] τZ) (𝓝 0)) (hfpos : ∀ τ ∈ Set.Ico τ₀ τZ, 0 < f τ)
    (hfE : ∀ τ ∈ Set.Ico τ₀ τZ, f τ ≤ E τ)
    (hstart : E τ₀ * K τ₀ < f τ₀ ^ 2) :
    ∃ τs ∈ Set.Ioo τ₀ τZ, f τs ^ 2 = E τs * K τs ∧ 0 < f τs ∧
      ∀ τ ∈ Set.Ico τ₀ τs, E τ * K τ < f τ ^ 2 := by
  have hev1 : ∀ᶠ τ in 𝓝[<] τZ, f τ < k₀ := hfZ.eventually (gt_mem_nhds hk₀)
  have hev2 : ∀ᶠ τ in 𝓝[<] τZ, τ₀ < τ := (eventually_gt_nhds h0Z).filter_mono nhdsWithin_le_nhds
  have hev3 : ∀ᶠ τ in 𝓝[<] τZ, τ < τZ := self_mem_nhdsWithin
  obtain ⟨τ₁, h1, h2, h3⟩ := (hev1.and (hev2.and hev3)).exists
  have hIcc : Set.Icc τ₀ τ₁ ⊆ Set.Ico τ₀ τZ := fun τ hτ => ⟨hτ.1, lt_of_le_of_lt hτ.2 h3⟩
  have hK1 := hK τ₁ (hIcc ⟨h2.le, le_rfl⟩)
  have hf1 := hfpos τ₁ (hIcc ⟨h2.le, le_rfl⟩)
  obtain ⟨τs, hτs, hz, hpos⟩ := meets_before_platforms_inside (f := f) (K := K) (E := E)
    h2.le (hcont.mono hIcc) hstart hf1.le (by linarith) (hfE τ₁ (hIcc ⟨h2.le, le_rfl⟩))
  exact ⟨τs, ⟨hτs.1, lt_of_le_of_lt hτs.2 h3⟩, hz, hfpos τs (hIcc ⟨hτs.1.le, hτs.2⟩), hpos⟩

/-! ## MC-5 from "no bound" alone (the checker's, CHECK-DERIVE-MEETING-CLASS) -/

/-- If `ε` is differentiable on `[c₀, 1)`, `ε c₀ > 1`, and `ε` has no upper bound on `[c₀, 1)`,
there is a level `c ∈ (c₀, 1)` with `ε' c > 0` and `c < ε c`. (The scratch Lean asks
`Tendsto ε (𝓝[<] 1) atTop` and `1 < ε` on the whole band; this asks less.)

Placement (LEAN-WRITER-5G, 6 December 2026): register row R173, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 23 (PLACE); placed from `patterns_codex2\fix_meeting_class\DeriveMeetingClass_fix_copy.lean` line 385; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` 92ae4b2410a1ea9d...). Class: GENERAL (every path, every motion; every arrangement in its class; no shape and no number of bodies). -/
theorem level_where_share_rises_of_unbounded {ε : ℝ → ℝ} {c₀ : ℝ} (hc₀ : c₀ < 1)
    (hd : ∀ c ∈ Set.Ico c₀ 1, DifferentiableAt ℝ ε c) (h1 : 1 < ε c₀)
    (hub : ∀ B : ℝ, ∃ c ∈ Set.Ico c₀ 1, B < ε c) :
    ∃ c ∈ Set.Ioo c₀ 1, 0 < deriv ε c ∧ c < ε c := by
  obtain ⟨c₁, hc₁, hlt⟩ := hub (ε c₀)
  have hc01 : c₀ < c₁ := by
    rcases lt_or_eq_of_le hc₁.1 with h | h
    · exact h
    · rw [← h] at hlt; exact absurd hlt (lt_irrefl _)
  have hcont : ContinuousOn ε (Set.Icc c₀ c₁) := fun x hx =>
    (hd x ⟨hx.1, lt_of_le_of_lt hx.2 hc₁.2⟩).continuousAt.continuousWithinAt
  set T := Set.Icc c₀ c₁ ∩ ε ⁻¹' Set.Iic (ε c₀) with hT
  have hTc : IsClosed T := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hTne : T.Nonempty :=
    ⟨c₀, ⟨le_rfl, hc01.le⟩, Set.mem_preimage.mpr (Set.mem_Iic.mpr le_rfl)⟩
  have hTb : BddAbove T := ⟨c₁, fun x hx => hx.1.2⟩
  have hmem : sSup T ∈ T := hTc.csSup_mem hTne hTb
  have hcp : sSup T < c₁ := by
    rcases lt_or_eq_of_le hmem.1.2 with h | h
    · exact h
    · exfalso
      have h2 : ε (sSup T) ≤ ε c₀ := hmem.2
      rw [h] at h2
      exact absurd (lt_of_le_of_lt h2 hlt) (lt_irrefl _)
  have habove : ∀ x ∈ Set.Ioc (sSup T) c₁, ε c₀ < ε x := by
    intro x hx
    by_contra hneg
    have hxT : x ∈ T := ⟨⟨le_trans hmem.1.1 hx.1.le, hx.2⟩,
      Set.mem_preimage.mpr (Set.mem_Iic.mpr (not_lt.mp hneg))⟩
    have := le_csSup hTb hxT
    linarith [hx.1]
  have hcont' : ContinuousOn ε (Set.Icc (sSup T) c₁) :=
    hcont.mono (Set.Icc_subset_Icc hmem.1.1 le_rfl)
  have hdiff : DifferentiableOn ℝ ε (Set.Ioo (sSup T) c₁) := fun x hx =>
    (hd x ⟨le_trans hmem.1.1 hx.1.le, lt_trans hx.2 hc₁.2⟩).differentiableWithinAt
  obtain ⟨c, hc, hder⟩ := exists_deriv_eq_slope ε hcp hcont' hdiff
  have hεs : ε (sSup T) ≤ ε c₀ := hmem.2
  refine ⟨c, ⟨lt_of_le_of_lt hmem.1.1 hc.1, lt_trans hc.2 hc₁.2⟩, ?_, ?_⟩
  · rw [hder]
    apply div_pos <;> linarith
  · have := habove c ⟨hc.1, hc.2.le⟩
    have : c < 1 := lt_trans hc.2 hc₁.2
    linarith

end Proofs.General.MeetingClass

/-! ## The axioms of every theorem of this module -/

#print axioms Proofs.General.MeetingClass.crossing_of_negative_derivative
#print axioms Proofs.General.MeetingClass.passage_time
#print axioms Proofs.General.MeetingClass.meets_at_finite_own_time
#print axioms Proofs.General.MeetingClass.meets_before_platforms_inside
#print axioms Proofs.General.MeetingClass.meets_before_zero
#print axioms Proofs.General.MeetingClass.level_where_share_rises_of_unbounded
