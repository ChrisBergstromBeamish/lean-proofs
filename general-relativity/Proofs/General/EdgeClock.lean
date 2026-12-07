import Mathlib

/-!
# General/EdgeClock: on whose clock the depth of an observer's edge is read, the clock map

Module `Proofs.General.EdgeClock`, beside `Proofs.General.CausalBoundary`. Imports Mathlib only.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last section prints the axioms of every theorem. No existing file of the root is changed: this file is new (LEAN-WRITER-5G, 6 December 2026, stage 1 of the proof batch, the author's go, msg_1464).

Rule 8 (`unify-gravity` SPEC, E1 and E2; IMPORT, comparison side, never a premise here): "the observers' different surfaces are merged into one by laying one observer's number over every place" (E1), and the causal boundary lies where a clock rate reaches zero, the same for every observer (E2). `clock_map` shows that the edge depends on the observer only through `T_H`'s value in A's units, and that one edge and one own floor exclude each other for observers with different clock rates (X): no one surface serves every observer. The burden is on the premise; agreement with general relativity is never a result.

* **`clock_map`** (register row R672), placed with its proof from
  `<scratch root>\edge_clock\EdgeClock.lean` (EDGE-CLOCK), with the definitions
  `Beyond` (D9, written with the share), `share`, `epsOwn`, `SameEdge` and the steps `beyond_iff`,
  `sameEdge_iff`, `epsOwn_eq_iff`. Not placed: `depth_on_own_clock`, `free_family_edges`,
  `own_depth_reading` (no row of this part).

`Beyond` restates the root's `onOrBeyond` (CB-L3, `Proofs.General.CausalBoundary`) with the share; it
is kept as written in the scratch file because the frozen statement is written on it. Class: every
index set of observers (any number, at any places, on platforms or in any motion), every positive clock
rate and light time, every sender factor and direction factor, every `ħ > 0`, `Ecap > 0`. No body,
centre, shape, number of bodies, chosen clock, power or region is in a hypothesis. There is no
difference between inside and outside `L`.
-/

open Filter Topology

namespace Proofs.General.EdgeClock

/-! ## 0. Definitions -/

/-- **D9** (BOUNDARY_DERIVATION, Part D; CB-L3 `onOrBeyond`, with the share): a sender lies on or
beyond the edge of an observer exactly when the largest own energy `Ecap` times the share `s` is at
most the observer's floor `ε` in its own units. DEFINITION; its reading as the edge of what the
observer registers is D8 (HINT). -/
def Beyond (ε Ecap s : ℝ) : Prop := Ecap * s ≤ ε

/-- **The share** (BOUNDARY_DERIVATION D1, D2, (I4) (ii); M-4): `σ·c/φ`. DEFINITION. -/
noncomputable def share (σ c φ : ℝ) : ℝ := σ * c / φ

/-- **The floor `ħ/T_H`** of an observer whose own reading of `T_H` is `φ·TA` (msg_317, W-0051,
HINT; A3.2 for durations). DEFINITION. -/
noncomputable def epsOwn (hbar φ TA : ℝ) : ℝ := hbar / (φ * TA)

/-- **One edge for two observers**, for every positive sender factor and direction factor.
DEFINITION. -/
def SameEdge (hbar Ecap φi Ti φj Tj : ℝ) : Prop :=
  ∀ σ c : ℝ, 0 < σ → 0 < c →
    (Beyond (epsOwn hbar φi Ti) Ecap (share σ c φi) ↔ Beyond (epsOwn hbar φj Tj) Ecap (share σ c φj))

/-! ## 1. Steps -/

/-- A step: the edge condition, written without the observer's clock rate. Mathematics. -/
theorem beyond_iff (hbar Ecap φ T σ c : ℝ) (hφ : 0 < φ) (hT : 0 < T) :
    Beyond (epsOwn hbar φ T) Ecap (share σ c φ) ↔ Ecap * σ * c * T ≤ hbar := by
  unfold Beyond epsOwn share
  rw [le_div_iff₀ (mul_pos hφ hT)]
  have h : Ecap * (σ * c / φ) * (φ * T) = Ecap * σ * c * T * (φ / φ) := by ring
  rw [h, div_self hφ.ne', mul_one]

/-- A step: one edge exactly when one `T`. Mathematics. -/
theorem sameEdge_iff (hbar Ecap φi Ti φj Tj : ℝ) (hh : 0 < hbar) (hE : 0 < Ecap)
    (hφi : 0 < φi) (hTi : 0 < Ti) (hφj : 0 < φj) (hTj : 0 < Tj) :
    SameEdge hbar Ecap φi Ti φj Tj ↔ Ti = Tj := by
  unfold SameEdge
  simp only [beyond_iff hbar Ecap φi Ti _ _ hφi hTi, beyond_iff hbar Ecap φj Tj _ _ hφj hTj]
  have key : ∀ a b : ℝ, 0 < a → 0 < b →
      (∀ σ c : ℝ, 0 < σ → 0 < c → (Ecap * σ * c * a ≤ hbar ↔ Ecap * σ * c * b ≤ hbar)) →
        b ≤ a := by
    intro a b ha hb hab
    have hσ : 0 < hbar / (Ecap * a) := div_pos hh (mul_pos hE ha)
    have e1 : Ecap * (hbar / (Ecap * a)) * 1 * a = hbar := by
      field_simp
    have e2 : Ecap * (hbar / (Ecap * a)) * 1 * b = hbar * (b / a) := by
      field_simp
    have h2 := (hab _ 1 hσ one_pos).1 (le_of_eq e1)
    rw [e2] at h2
    have h3 : b / a ≤ 1 := le_of_mul_le_mul_left (by linarith : hbar * (b / a) ≤ hbar * 1) hh
    exact (div_le_one₀ ha).1 h3
  constructor
  · intro h
    have a1 := key Ti Tj hTi hTj h
    have a2 := key Tj Ti hTj hTi (fun σ c hσ hc => (h σ c hσ hc).symm)
    linarith
  · intro h σ c _ _
    rw [h]

/-- A step: one own floor exactly when one `φ·T`. Mathematics. -/
theorem epsOwn_eq_iff (hbar φi Ti φj Tj : ℝ) (hh : 0 < hbar)
    (hi : 0 < φi * Ti) (hj : 0 < φj * Tj) :
    epsOwn hbar φi Ti = epsOwn hbar φj Tj ↔ φi * Ti = φj * Tj := by
  unfold epsOwn
  rw [div_eq_div_iff hi.ne' hj.ne']
  constructor
  · intro h
    have := mul_left_cancel₀ hh.ne' h
    linarith
  · intro h
    rw [h]

/-! ## 2. The clock map (questions 1, 4, 5) -/

/-- **The clock map: whatever clock reads `T_H`, the edge depends on the observer only through
`T_H`'s value in A's units; one edge and one own floor exclude each other for observers with
different clock rates.**

For every index type `ι` of observers (any number, at any places, on platforms or in any motion),
each with its own clock rate `φ i > 0` in A's units (`f` on a platform, `f/γ` in any motion, M-4)
and the value `TA i > 0` of `T_H` in A's units for that observer (its own reading is `φ i · TA i`,
A3.2), with the floor `ε_i = ħ/(φ_i·TA_i)` (msg_317, W-0051, HINT):

* (E) for every sender factor `σ` and direction factor `c`: the sender lies on or beyond `i`'s edge
  exactly when `Ecap·σ·c·TA_i ≤ ħ`: `φ_i` cancels;
* (S) `i` and `j` have one edge exactly when `TA_i = TA_j`;
* (D8) `i` and `j` hold one own floor (D8: "the same number in every observer's own units")
  exactly when `φ_i·TA_i = φ_j·TA_j`;
* (X) if `φ_i ≠ φ_j`, they do not have both one edge and one own floor;
* (I) with one own floor, one edge exactly when `φ_i = φ_j`;
* (K) for a clock `K` on which `T_H` reads one number `TK > 0`, with `ρ_i > 0` the rate of `i`'s own
  clock on `K` (own reading `ρ_i·TK`, so `TA_i = ρ_i·TK/φ_i`): one edge for `i` and `j` exactly
  when `ρ_i/φ_i = ρ_j/φ_j` (`K` runs at one rate against A's clock, `φ/ρ`, at both); one own floor
  exactly when `ρ_i = ρ_j`.

Class: every index set, every positive `φ`, `TA`, `ρ`, `TK`, every `σ`, `c`, every `ħ > 0`,
`Ecap > 0`. No clock is chosen: (K) holds for every clock. GENERAL.

Placement (LEAN-WRITER-5G, 6 December 2026): register row R672, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 30 (PLACE); placed from `patterns_codex2\edge_clock\EdgeClock.lean` line 160; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` d9a5e1fd72c0bdaf...). Class: CHECK-FREEZE-5: G3, G4: general in its class, no place singled out (the gate's check B re-read on the text). -/
theorem clock_map {ι : Type*} (hbar Ecap : ℝ) (hh : 0 < hbar) (hE : 0 < Ecap)
    (φ TA : ι → ℝ) (hφ : ∀ i, 0 < φ i) (hT : ∀ i, 0 < TA i) :
    (∀ i σ c, Beyond (epsOwn hbar (φ i) (TA i)) Ecap (share σ c (φ i)) ↔
        Ecap * σ * c * TA i ≤ hbar) ∧
    (∀ i j, SameEdge hbar Ecap (φ i) (TA i) (φ j) (TA j) ↔ TA i = TA j) ∧
    (∀ i j, epsOwn hbar (φ i) (TA i) = epsOwn hbar (φ j) (TA j) ↔ φ i * TA i = φ j * TA j) ∧
    (∀ i j, φ i ≠ φ j →
        ¬ (SameEdge hbar Ecap (φ i) (TA i) (φ j) (TA j) ∧
          epsOwn hbar (φ i) (TA i) = epsOwn hbar (φ j) (TA j))) ∧
    (∀ i j, epsOwn hbar (φ i) (TA i) = epsOwn hbar (φ j) (TA j) →
        (SameEdge hbar Ecap (φ i) (TA i) (φ j) (TA j) ↔ φ i = φ j)) ∧
    (∀ (ρ : ι → ℝ) (TK : ℝ), (∀ i, 0 < ρ i) → 0 < TK → (∀ i, TA i = ρ i * TK / φ i) →
        (∀ i j, SameEdge hbar Ecap (φ i) (TA i) (φ j) (TA j) ↔ ρ i / φ i = ρ j / φ j) ∧
        (∀ i j, epsOwn hbar (φ i) (TA i) = epsOwn hbar (φ j) (TA j) ↔ ρ i = ρ j)) := by
  have hS : ∀ i j, SameEdge hbar Ecap (φ i) (TA i) (φ j) (TA j) ↔ TA i = TA j :=
    fun i j => sameEdge_iff hbar Ecap _ _ _ _ hh hE (hφ i) (hT i) (hφ j) (hT j)
  have hD : ∀ i j, epsOwn hbar (φ i) (TA i) = epsOwn hbar (φ j) (TA j) ↔
      φ i * TA i = φ j * TA j :=
    fun i j => epsOwn_eq_iff hbar _ _ _ _ hh (mul_pos (hφ i) (hT i)) (mul_pos (hφ j) (hT j))
  refine ⟨fun i σ c => beyond_iff hbar Ecap _ _ σ c (hφ i) (hT i), hS, hD, ?_, ?_, ?_⟩
  · intro i j hne ⟨hs, he⟩
    have h1 := (hS i j).1 hs
    have h2 := (hD i j).1 he
    rw [h1] at h2
    exact hne (mul_right_cancel₀ (hT j).ne' h2)
  · intro i j he
    rw [hS i j]
    have h2 := (hD i j).1 he
    constructor
    · intro h1
      rw [h1] at h2
      exact mul_right_cancel₀ (hT j).ne' h2
    · intro h1
      rw [h1] at h2
      exact mul_left_cancel₀ (hφ j).ne' h2
  · intro ρ TK hρ hTK hTA
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [hS i j, hTA i, hTA j]
      rw [show ρ i * TK / φ i = ρ i / φ i * TK by ring,
        show ρ j * TK / φ j = ρ j / φ j * TK by ring]
      constructor
      · intro h
        exact mul_right_cancel₀ hTK.ne' h
      · intro h
        rw [h]
    · rw [hD i j, hTA i, hTA j]
      have hi := (hφ i).ne'
      have hj := (hφ j).ne'
      rw [show φ i * (ρ i * TK / φ i) = ρ i * TK by field_simp,
        show φ j * (ρ j * TK / φ j) = ρ j * TK by field_simp]
      constructor
      · intro h
        exact mul_right_cancel₀ hTK.ne' h
      · intro h
        rw [h]

end Proofs.General.EdgeClock

/-! ## The axioms of every theorem of this module -/

#print axioms Proofs.General.EdgeClock.beyond_iff
#print axioms Proofs.General.EdgeClock.sameEdge_iff
#print axioms Proofs.General.EdgeClock.epsOwn_eq_iff
#print axioms Proofs.General.EdgeClock.clock_map
