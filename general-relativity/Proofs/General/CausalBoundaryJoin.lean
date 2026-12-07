import Mathlib

/-!
# General/CausalBoundaryJoin: the join of each observer's own surface and its registration edge

Module `Proofs.General.CausalBoundaryJoin`, beside `Proofs.General.CausalBoundary`. Imports Mathlib
only.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last section prints the axioms of every theorem. No existing file of the root is changed: this file is new (LEAN-WRITER-5G, 6 December 2026, stage 1 of the proof batch, the author's go, msg_1464).

Rule 8 (DERIVE-JOIN section 8; `unify-gravity` SPEC, E1 and E2; IMPORT, comparison side, never a premise here): general relativity's single surface that is both every observer's causal boundary and every observer's edge of observation is two steps: the merge, "the observers' different values are merged into one surface by laying one observer's number, A's, over every place" (α_i = β_i, (M2)), and a surface where a clock rate reaches zero and nothing passes outward, with no smallest registered energy. These theorems keep each observer's own surface and its registration edge apart: they are one set exactly where `φ = ψ` (JOIN-1 (ii) to (iv)), and the boundary is set by the total overlap, a pairwise overlap entering only as one term of it (OE-3 (iii)). The burden is on the premise; agreement with general relativity is never a result.

* **`join_of_own_surface_and_registration_edge`** (register row R168, JOIN-1), placed with its proof from
  `<scratch root>\fix_join\Join.lean` (DERIVE-JOIN after FIX-DERIVE-JOIN).
* **`boundary_from_total_overlap`** (register row R671, OE-3 conjunct (iii) as frozen), its proof cut
  from `<scratch root>\overlap_edge\OverlapEdge.lean` (OVERLAP-EDGE).

The two surfaces are kept apart in every statement. Every theorem is stated for every type of places,
every pair of place functions, every set of observers, every threshold; no place is singled out, no
number of bodies is named, and nothing is replaced by an estimate. There is no difference between inside
and outside L: no hypothesis or conclusion names L.
-/

open Set

namespace Proofs.General.CausalBoundaryJoin

/-! ## JOIN-1. The join, for every set of observers, in each reading -/

/-- **JOIN-1 `join_of_own_surface_and_registration_edge`** (GENERAL).

For every type `X` of places with a topology, every pair of place functions `φ` (the own
surface's threshold, JOIN-0) and `ψ` (the registration edge's threshold, JOIN-0), every set `O` of
observers' clock rates (N observers, any index set) and every threshold `t`:
* (i) **meeting places.** `x` lies on the own surface of the observer `t` and on its registration
  edge exactly when `x` lies on that edge and `φ x = ψ x` (the place is in
  `Σ = {Λ_x/R(x) = E_cap/ε}`, JOIN-0 (relation));
* (ii) **one surface, observer by observer, for the set `O`.** For every `t ∈ O` the own surface
  and the registration edge are the same set of places exactly when `φ x = ψ x` at every place
  that lies on any of those surfaces (both directions);
* (iii) **the reversed reading for the set `O`** ("on or inside the own surface" = "registered
  from", `t ≤ φ x ⟺ t ≤ ψ x`): exactly when no `t ∈ O` lies in `(min(φ x, ψ x), max(φ x, ψ x)]`
  at any place;
* (iv) **every observer** (every positive `t`, with `φ, ψ > 0`): (ii) holds exactly when `φ = ψ`
  at every place, and so does (iii) (OE-4 (i) at every place, and OE-4 (ii) at every place with
  its converse added, which OE-4 does not state);
* (v) **the same-direction reading** ("on or inside the own surface" = "on or beyond the
  registration edge", the reading of msg_179, msg_310, msg_43). Write
  `U t := ∀ x, t ≤ φ x → ψ x ≤ t` (every place on or inside the own surface lies on or beyond the
  registration edge) and `D t := ∀ x, ψ x ≤ t → t ≤ φ x` (the converse inclusion). `U` is closed
  upward and `D` downward in the clock rate; `U t` fails exactly when some place has `t ≤ φ x` and
  `t < ψ x` (strictly inside or on the own surface, and registered with more than ε);
  `D t` fails exactly when some place has `ψ x ≤ t` and `φ x < t`; every bound `m` of
  `min(φ, ψ)` over the places gives `U t` for every `t > m`, and every lower bound `m` of
  `max(φ, ψ)` gives `D t` for every `t < m`. Only the inclusion `U` is an up-set; the join itself,
  `U t ∧ D t`, is an interval;
* (vi) **the meeting exists by intermediate values.** On every preconnected set of places on which
  `φ` and `ψ` are continuous and which holds a place with `φ ≤ ψ` and a place with `ψ ≤ φ`, some
  place has `φ = ψ`: some observer's two surfaces meet there.

For two observers joined by a net force, the same-direction reading is OE-4 (iii), (iv) (on file,
`own_length_and_registration`; not restated). Labels: `φ`, `ψ` as JOIN-0; the rest mathematics.
Class (G3): every type of places, every `φ`, `ψ`, every set of observers, every threshold. There
is no difference between inside and outside L: no hypothesis or conclusion names L.

Placement (LEAN-WRITER-5G, 6 December 2026): register row R168, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 18 (PLACE); placed from `patterns_codex2\fix_join\Join.lean` line 134; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` e9fc6afbc706a18d...). Class: GENERAL (every type of places with a topology, every phi, psi, every set of observers, every threshold). -/
theorem join_of_own_surface_and_registration_edge {X : Type*} [TopologicalSpace X]
    (φ ψ : X → ℝ) :
    -- (i) the meeting places of one observer's two surfaces
    (∀ (t : ℝ) (x : X), (φ x = t ∧ ψ x = t) ↔ (ψ x = t ∧ φ x = ψ x)) ∧
    -- (ii) one surface, observer by observer, for every set of observers
    (∀ O : Set ℝ, (∀ t ∈ O, ∀ x, φ x = t ↔ ψ x = t) ↔
      (∀ x, (φ x ∈ O ∨ ψ x ∈ O) → φ x = ψ x)) ∧
    -- (iii) the reversed reading, for every set of observers
    (∀ O : Set ℝ, (∀ t ∈ O, ∀ x, t ≤ φ x ↔ t ≤ ψ x) ↔
      (∀ t ∈ O, ∀ x, ¬ (min (φ x) (ψ x) < t ∧ t ≤ max (φ x) (ψ x)))) ∧
    -- (iv) every observer
    ((∀ x, 0 < φ x) → (∀ x, 0 < ψ x) →
      (((∀ t, 0 < t → ∀ x, φ x = t ↔ ψ x = t) ↔ ∀ x, φ x = ψ x) ∧
       ((∀ t, 0 < t → ∀ x, t ≤ φ x ↔ t ≤ ψ x) ↔ ∀ x, φ x = ψ x))) ∧
    -- (v) the same-direction reading: order, exact failures, thresholds
    (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → (∀ x, t₁ ≤ φ x → ψ x ≤ t₁) → ∀ x, t₂ ≤ φ x → ψ x ≤ t₂) ∧
    (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → (∀ x, ψ x ≤ t₂ → t₂ ≤ φ x) → ∀ x, ψ x ≤ t₁ → t₁ ≤ φ x) ∧
    (∀ t : ℝ, (¬ ∀ x, t ≤ φ x → ψ x ≤ t) ↔ ∃ x, t ≤ φ x ∧ t < ψ x) ∧
    (∀ t : ℝ, (¬ ∀ x, ψ x ≤ t → t ≤ φ x) ↔ ∃ x, ψ x ≤ t ∧ φ x < t) ∧
    (∀ m : ℝ, (∀ x, min (φ x) (ψ x) ≤ m) → ∀ t, m < t → ∀ x, t ≤ φ x → ψ x ≤ t) ∧
    (∀ m : ℝ, (∀ x, m ≤ max (φ x) (ψ x)) → ∀ t, t < m → ∀ x, ψ x ≤ t → t ≤ φ x) ∧
    -- (vi) the meeting exists by intermediate values
    (∀ (S : Set X) (a b : X), IsPreconnected S → ContinuousOn φ S → ContinuousOn ψ S →
      a ∈ S → b ∈ S → φ a ≤ ψ a → ψ b ≤ φ b → ∃ c ∈ S, φ c = ψ c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (i)
    intro t x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1.trans h2.symm⟩
    · rintro ⟨h2, h3⟩
      exact ⟨h3.trans h2, h2⟩
  · -- (ii)
    intro O
    constructor
    · intro h x hx
      rcases hx with hx | hx
      · exact ((h (φ x) hx x).1 rfl).symm
      · exact (h (ψ x) hx x).2 rfl
    · intro h t ht x
      constructor
      · intro hφ
        have hO : φ x ∈ O ∨ ψ x ∈ O := Or.inl (hφ ▸ ht)
        rw [← h x hO]; exact hφ
      · intro hψ
        have hO : φ x ∈ O ∨ ψ x ∈ O := Or.inr (hψ ▸ ht)
        rw [h x hO]; exact hψ
  · -- (iii)
    intro O
    constructor
    · intro h t ht x ⟨hlo, hhi⟩
      have e := h t ht x
      rcases le_total (φ x) (ψ x) with hle | hle
      · rw [min_eq_left hle] at hlo
        rw [max_eq_right hle] at hhi
        have := e.2 hhi
        linarith
      · rw [min_eq_right hle] at hlo
        rw [max_eq_left hle] at hhi
        have := e.1 hhi
        linarith
    · intro h t ht x
      have hn := h t ht x
      constructor
      · intro hφ
        by_contra hψ
        push Not at hψ
        exact hn ⟨lt_of_le_of_lt (min_le_right _ _) hψ, hφ.trans (le_max_left _ _)⟩
      · intro hψ
        by_contra hφ
        push Not at hφ
        exact hn ⟨lt_of_le_of_lt (min_le_left _ _) hφ, hψ.trans (le_max_right _ _)⟩
  · -- (iv)
    intro hφ hψ
    constructor
    · constructor
      · intro h x
        exact ((h (φ x) (hφ x) x).1 rfl).symm
      · intro h t _ x
        rw [h x]
    · constructor
      · intro h x
        rcases lt_trichotomy (φ x) (ψ x) with hl | he | hg
        · have := (h (ψ x) (hψ x) x).2 le_rfl
          linarith
        · exact he
        · have := (h (φ x) (hφ x) x).1 le_rfl
          linarith
      · intro h t _ x
        rw [h x]
  · -- (v) U upward
    intro t₁ t₂ h12 hU x hx
    have := hU x (h12.trans hx)
    linarith
  · -- (v) D downward
    intro t₁ t₂ h12 hD x hx
    have := hD x (hx.trans h12)
    linarith
  · -- (v) U fails exactly
    intro t
    constructor
    · intro h
      push Not at h
      exact h
    · rintro ⟨x, hx1, hx2⟩ hU
      have := hU x hx1
      linarith
  · -- (v) D fails exactly
    intro t
    constructor
    · intro h
      push Not at h
      exact h
    · rintro ⟨x, hx1, hx2⟩ hD
      have := hD x hx1
      linarith
  · -- (v) above every bound of min(φ, ψ), U holds
    intro m hm t ht x hx
    have h1 := hm x
    rcases le_total (φ x) (ψ x) with hle | hle
    · rw [min_eq_left hle] at h1
      linarith
    · rw [min_eq_right hle] at h1
      linarith
  · -- (v) below every lower bound of max(φ, ψ), D holds
    intro m hm t ht x hx
    have h1 := hm x
    rcases le_total (φ x) (ψ x) with hle | hle
    · rw [max_eq_right hle] at h1
      linarith
    · rw [max_eq_left hle] at h1
      linarith
  · -- (vi)
    intro S a b hS hφ hψ ha hb hab hba
    have hg : ContinuousOn (fun y => φ y - ψ y) S := hφ.sub hψ
    have hmem : (0 : ℝ) ∈ Icc ((fun y => φ y - ψ y) a) ((fun y => φ y - ψ y) b) := by
      simp only [mem_Icc]
      constructor <;> linarith
    obtain ⟨c, hcS, hc⟩ := hS.intermediate_value ha hb hg hmem
    refine ⟨c, hcS, ?_⟩
    simp only at hc
    linarith

/-! ## OE-3 (iii): the boundary is set by the total overlap -/

/-- **OE-3 `boundary_from_total_overlap`, conjunct (iii): the pairwise overlap does not fix the
share.** For every pair of values `uP`, `ux` in `[0, 1)` of one part's overlap at P and at x (msg_1378:
"the overlap of the particle observing, and the particle being observed in m3,1"), every share
`σ > 0` is reached by some values `rP`, `rx ≥ 0` of the rest of the arrangement. So the boundary is
set by the total overlap at each end, and a pairwise overlap enters it only as one term of that total.
Which values of the rest an arrangement realises is the class (an arbitrary distribution of energy);
the theorem is the algebra that every share is reached.

The proof on file (`overlap_edge\OverlapEdge.lean` line 241, OVERLAP-EDGE) proves (iii) with two more
conjuncts; the frozen row keeps (iii) only (FROZEN.json `restricted`: "(i) rfl, (ii) DUPLICATE"), and its
proof here is the proof on file cut to (iii). It names no place and no number of bodies; there is no
difference between inside and outside L.

Placement (LEAN-WRITER-5G, 6 December 2026): register row R671, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 29 (PLACE); placed from `patterns_codex2\overlap_edge\OverlapEdge.lean` line 241, restricted as frozen (conjunct (iii) only), its proof cut from the proof on file; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` 5701a623d9683d3e...). Class: CHECK-FREEZE-5: G3, G4: general in its class, no place singled out (the gate's check B re-read on the text). -/
theorem boundary_from_total_overlap :
    ∀ uP ux σ : ℝ, 0 ≤ uP → uP < 1 → 0 ≤ ux → ux < 1 → 0 < σ →
      ∃ rP rx : ℝ, 0 ≤ rP ∧ 0 ≤ rx ∧ uP + rP < 1 ∧ ux + rx < 1 ∧
        (1 - (ux + rx)) / (1 - (uP + rP)) = σ := by
  intro uP ux σ _ huP _ hux hσ
  set d := min (1 - uP) ((1 - ux) / σ) with hd
  have hd1 : d ≤ 1 - uP := min_le_left _ _
  have hd2 : d ≤ (1 - ux) / σ := min_le_right _ _
  have hdpos : 0 < d := lt_min (by linarith) (div_pos (by linarith) hσ)
  have hσd : σ * d ≤ 1 - ux := by
    rw [le_div_iff₀ hσ] at hd2; linarith
  refine ⟨1 - uP - d, 1 - ux - σ * d, by linarith, by linarith, by linarith, ?_, ?_⟩
  · nlinarith
  · have : (1 - (ux + (1 - ux - σ * d))) = σ * d := by ring
    have h2 : (1 - (uP + (1 - uP - d))) = d := by ring
    rw [this, h2]; field_simp

end Proofs.General.CausalBoundaryJoin

/-! ## The axioms of every theorem of this module -/

#print axioms Proofs.General.CausalBoundaryJoin.join_of_own_surface_and_registration_edge
#print axioms Proofs.General.CausalBoundaryJoin.boundary_from_total_overlap
