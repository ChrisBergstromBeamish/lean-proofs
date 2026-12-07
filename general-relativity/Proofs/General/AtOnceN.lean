import Mathlib
import Proofs.General.AtOnce

/-!
# General/AtOnceN: Theorem A at N clock rates

Module `Proofs.General.AtOnceN`, beside `Proofs.General.AtOnce`. Imports Mathlib and
`Proofs.General.AtOnce`, the holder of `mismatchPower`, `mismatchPower_add` and
`mismatchPower_supported` (the scratch file copied them word for word from there, so they are used
from there and not copied again).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last section prints the axioms of every theorem. No existing file of the root is changed: this file is new (LEAN-WRITER-5G, 6 December 2026, stage 1 of the proof batch, the author's go, msg_1464).

Rule 8 (DERIVE-THEOREM-A-N section 9; IMPORT, comparison side, in words, never a premise here): in general relativity the clock rates and the rulers at every event obey Einstein's equations, which fix them from the earlier histories of the sources; a change of a source alters them only at events that light from the change can reach, so a change of the clock rates has a front at the speed of light (the class 𝔇 read for the clocks, Document 5's E1). Theorem A at N clock rates states what the conservation of the amount of energy gives just after a change with the clock term `X − X′`; where both readings agree (`X = X′`) nothing tells them apart, and agreement is never a result. Where it stops holding, and what decides: that section. The burden is on the premise.

* **`at_once_at_N_clock_rates`** (register row R121), placed with its proof from
  `<scratch root>\derive_theorem_a_n\DeriveTheoremAN.lean` (DERIVE-THEOREM-A-N,
  TA-1), with the definition `mismatchOnL` and its two steps, and the `example` that shows
  `at_once_from_energy`'s first conjunct as its instance. Not placed: `clock_term_absorbed` (TA-3, TA-4;
  no row of this part).

The class (from the scratch file): every number `n` of parts, every real inner-product space `E` of
places, every set `K` of the parts of a body `k`, every type `Ω` of outcomes of `k`'s change, every list
of what acts, every derivative `𝒰'` of the potential-energy entry, every real `X` and every value
`X' o`. No number of bodies, no clock, no place is named.
-/

namespace Proofs.General.AtOnceN

open scoped BigOperators
open Proofs.General.AtOnce

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The power of the mismatch on the parts of `K`, as a linear map of the velocity list. A
definition (mathematics). -/
def mismatchOnL {n : ℕ} (K : Finset (Fin n)) (F : Fin n → E) (𝒰' : (Fin n → E) →L[ℝ] ℝ) :
    (Fin n → E) →ₗ[ℝ] ℝ where
  toFun y := ∑ a ∈ K, (inner ℝ (F a) (y a) + 𝒰' (Pi.single a (y a)))
  map_add' y y' := by
    simp only [Pi.add_apply, inner_add_right, Pi.single_add, map_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  map_smul' c y := by
    simp only [Pi.smul_apply, inner_smul_right, Pi.single_smul', map_smul, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring

theorem mismatchOnL_apply {n : ℕ} (K : Finset (Fin n)) (F : Fin n → E)
    (𝒰' : (Fin n → E) →L[ℝ] ℝ) (y : Fin n → E) :
    mismatchOnL K F 𝒰' y = ∑ a ∈ K, (inner ℝ (F a) (y a) + 𝒰' (Pi.single a (y a))) := rfl

/-- A step: on a single entry of a part of `K`, the mismatch on `K` is that part's term. -/
theorem mismatchOnL_single {n : ℕ} (K : Finset (Fin n)) (F : Fin n → E)
    (𝒰' : (Fin n → E) →L[ℝ] ℝ) (a : Fin n) (ha : a ∈ K) (u : E) :
    mismatchOnL K F 𝒰' (Pi.single a u) = inner ℝ (F a) u + 𝒰' (Pi.single a u) := by
  rw [mismatchOnL_apply, Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [hba]
  · intro h
    exact absurd ha h

/-- **TA-1. Theorem A at N clock rates: what the conservation of the amount of energy gives just
after a change, with the clock term `X(H) − X(H′)`.**

The setting is `at_once_from_energy`'s (a history `H`, its extension `H′ o` by a change of body
`k` with outcome `o` at the moment `T`; just after `T` the places are those of `T`), with every
entry in one observer's units, so that the rate of the amount of energy just after `T` is
`mismatchPower + X` in `H` and `mismatchPower + X' o` in `H′ o` (DT-8 (iii)).

For every `n`, `E`, `K`, every type `Ω` of outcomes with velocity differences `z o` on `K`, every
`F`, `F'`, `v`, `𝒰'`, `X`, `X'`:
* (i) the identity: `Σ_{a∈K} ŵ_a · z_a(o) = X − X'(o)` for every outcome;
* (ii) the linearity condition: some linear map `ℓ` of the velocity list has `ℓ(v) = −X` and
  `ℓ(z o) = X − X' o` at every outcome (the mismatch over every part); so for every finite set of
  outcomes and reals `c₀`, `c` with `c₀ v + Σ c_o z_o = 0`, `−c₀ X + Σ c_o (X − X' o) = 0`
  (with `c₀ = 0`: the values `X − X' o` meet every linear relation among the outcomes);
* (iii) the exact class: the power of the mismatch on `K` vanishes on the span of the outcomes
  (`at_once_from_energy`'s first conjunct) exactly when `X' o = X` at every outcome;
* (iv) with outcomes that span every list on `K`: what acts on each part `a` of `K` is fixed,
  `⟪F_a, u⟫ + 𝒰'(Pi.single a u) = ℓ(Pi.single a u)` for every linear `ℓ` that agrees with `X − X'`
  on the outcomes; and `F_a = −∇_a𝒰` on `K` (Corollary A1's form) exactly when `X' o = X` at every
  outcome.

Hypotheses and labels: `hvel` (the change is a change of `k`'s parts: D7 with COL); `hsame` (V0,
UNTRACED); `hE` (A3.1, DEFINITION, with H1, H2, H5, HYPOTHESES, read at N clock rates: the rate is
`mismatchPower + X`, DT-8 (iii)). Class: GENERAL. `at_once_from_energy`'s first conjunct is the
instance `X' o = X` (the `example` below).

Placement (LEAN-WRITER-5G, 6 December 2026): register row R121, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 16 (PLACE); placed from `patterns_codex2\derive_theorem_a_n\DeriveTheoremAN.lean` line 114; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` a6417eed13d8e670...). Class: CHECK-FREEZE-5: G3, G4: general in its class, no place singled out (the gate's check B re-read on the text). -/
theorem at_once_at_N_clock_rates {n : ℕ} {Ω : Type*} (K : Finset (Fin n)) (F : Fin n → E)
    (F' : Ω → Fin n → E) (v : Fin n → E) (𝒰' : (Fin n → E) →L[ℝ] ℝ)
    (z : Ω → Fin n → E) (X : ℝ) (X' : Ω → ℝ)
    (hvel : ∀ o, ∀ a ∉ K, z o a = 0)
    (hsame : ∀ o, F' o = F)
    (hE : mismatchPower F 𝒰' v + X = 0 ∧
      ∀ o, mismatchPower (F' o) 𝒰' (v + z o) + X' o = 0) :
    (∀ o, ∑ a ∈ K, (inner ℝ (F a) (z o a) + 𝒰' (Pi.single a (z o a))) = X - X' o) ∧
    ((∃ ℓ : (Fin n → E) →ₗ[ℝ] ℝ, ℓ v = -X ∧ ∀ o, ℓ (z o) = X - X' o) ∧
      ∀ (s : Finset Ω) (c₀ : ℝ) (c : Ω → ℝ), c₀ • v + ∑ o ∈ s, c o • z o = 0 →
        c₀ * (-X) + ∑ o ∈ s, c o * (X - X' o) = 0) ∧
    ((∀ y ∈ Submodule.span ℝ (Set.range z),
        ∑ a ∈ K, (inner ℝ (F a) (y a) + 𝒰' (Pi.single a (y a))) = 0) ↔ ∀ o, X' o = X) ∧
    ((∀ y : Fin n → E, (∀ a ∉ K, y a = 0) → y ∈ Submodule.span ℝ (Set.range z)) →
      (∀ ℓ : (Fin n → E) →ₗ[ℝ] ℝ, (∀ o, ℓ (z o) = X - X' o) →
        ∀ a ∈ K, ∀ u : E, inner ℝ (F a) u + 𝒰' (Pi.single a u) = ℓ (Pi.single a u)) ∧
      ((∀ a ∈ K, ∀ u : E, inner ℝ (F a) u = -𝒰' (Pi.single a u)) ↔ ∀ o, X' o = X)) := by
  -- (i) the identity
  have hid : ∀ o, ∑ a ∈ K, (inner ℝ (F a) (z o a) + 𝒰' (Pi.single a (z o a))) = X - X' o := by
    intro o
    have h1 := hE.2 o
    rw [hsame o, mismatchPower_add, mismatchPower_supported F 𝒰' K (z o) (hvel o)] at h1
    have h0 := hE.1
    linarith
  have hL : ∀ o, mismatchOnL K F 𝒰' (z o) = X - X' o := fun o => by
    rw [mismatchOnL_apply]; exact hid o
  -- (ii) the linearity condition: the mismatch over every part is the linear map
  have hAll_v : mismatchOnL Finset.univ F 𝒰' v = -X := by
    have h0 := hE.1
    have : mismatchOnL Finset.univ F 𝒰' v = mismatchPower F 𝒰' v := rfl
    linarith
  have hAll_z : ∀ o, mismatchOnL Finset.univ F 𝒰' (z o) = X - X' o := by
    intro o
    have : mismatchOnL Finset.univ F 𝒰' (z o) = mismatchPower F 𝒰' (z o) := rfl
    rw [this, mismatchPower_supported F 𝒰' K (z o) (hvel o)]
    exact hid o
  have hlin : ∀ (s : Finset Ω) (c₀ : ℝ) (c : Ω → ℝ), c₀ • v + ∑ o ∈ s, c o • z o = 0 →
      c₀ * (-X) + ∑ o ∈ s, c o * (X - X' o) = 0 := by
    intro s c₀ c hs
    have h := congrArg (mismatchOnL Finset.univ F 𝒰') hs
    rw [map_add, map_sum, map_zero, map_smul, hAll_v] at h
    simp only [map_smul, smul_eq_mul, hAll_z] at h
    exact h
  -- a linear map that vanishes at every outcome vanishes on their span
  have hspan0 : ∀ (ℓ : (Fin n → E) →ₗ[ℝ] ℝ), (∀ o, ℓ (z o) = 0) →
      ∀ y ∈ Submodule.span ℝ (Set.range z), ℓ y = 0 := by
    intro ℓ hℓ y hy
    have hle : Submodule.span ℝ (Set.range z) ≤ LinearMap.ker ℓ := by
      rw [Submodule.span_le]
      rintro _ ⟨o, rfl⟩
      exact hℓ o
    exact hle hy
  -- (iii) the exact class
  have hclass : (∀ y ∈ Submodule.span ℝ (Set.range z),
        ∑ a ∈ K, (inner ℝ (F a) (y a) + 𝒰' (Pi.single a (y a))) = 0) ↔ ∀ o, X' o = X := by
    constructor
    · intro h o
      have := h (z o) (Submodule.subset_span ⟨o, rfl⟩)
      rw [hid o] at this
      linarith
    · intro h y hy
      have h0 : ∀ o, mismatchOnL K F 𝒰' (z o) = 0 := fun o => by rw [hL o, h o, sub_self]
      have := hspan0 _ h0 y hy
      rw [mismatchOnL_apply] at this
      exact this
  refine ⟨hid, ⟨⟨mismatchOnL Finset.univ F 𝒰', hAll_v, hAll_z⟩, hlin⟩, hclass, fun hspan => ?_⟩
  -- (iv) the full span
  have hfix : ∀ ℓ : (Fin n → E) →ₗ[ℝ] ℝ, (∀ o, ℓ (z o) = X - X' o) →
      ∀ a ∈ K, ∀ u : E, inner ℝ (F a) u + 𝒰' (Pi.single a u) = ℓ (Pi.single a u) := by
    intro ℓ hℓ a ha u
    have hsingle : (Pi.single a u : Fin n → E) ∈ Submodule.span ℝ (Set.range z) := by
      apply hspan
      intro b hb
      have hba : b ≠ a := fun h => hb (h ▸ ha)
      simp [hba]
    have hdiff : ∀ o, (ℓ - mismatchOnL K F 𝒰') (z o) = 0 := by
      intro o
      rw [LinearMap.sub_apply, hℓ o, hL o, sub_self]
    have := hspan0 _ hdiff _ hsingle
    rw [LinearMap.sub_apply, mismatchOnL_single K F 𝒰' a ha u] at this
    linarith
  refine ⟨hfix, ?_⟩
  constructor
  · intro h o
    have h0 : mismatchOnL K F 𝒰' (z o) = 0 := by
      rw [mismatchOnL_apply]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [h a ha (z o a)]
      ring
    rw [hL o] at h0
    linarith
  · intro h a ha u
    have h0 : ∀ o, mismatchOnL K F 𝒰' (z o) = 0 := fun o => by rw [hL o, h o, sub_self]
    have hsingle : (Pi.single a u : Fin n → E) ∈ Submodule.span ℝ (Set.range z) := by
      apply hspan
      intro b hb
      have hba : b ≠ a := fun h => hb (h ▸ ha)
      simp [hba]
    have := hspan0 _ h0 _ hsingle
    rw [mismatchOnL_single K F 𝒰' a ha u] at this
    linarith

/-- **The instance: `at_once_from_energy`'s first conjunct** (Document 5's Theorem A, written for
one clock rate) is TA-1 (iii) with the outcomes `Z` as the type `Ω` (the subtype), `X = 0` and
`X' o = 0`. Its hypotheses are word for word those of `at_once_from_energy` (`hvel`, `hsame`, `hE`).
-/
example {n : ℕ} (K : Finset (Fin n)) (F : Fin n → E)
    (F' : (Fin n → E) → Fin n → E) (v : Fin n → E) (𝒰' : (Fin n → E) →L[ℝ] ℝ)
    (Z : Set (Fin n → E))
    (hvel : ∀ z ∈ Z, ∀ a ∉ K, z a = 0)
    (hsame : ∀ z ∈ Z, F' z = F)
    (hE : mismatchPower F 𝒰' v = 0 ∧ ∀ z ∈ Z, mismatchPower (F' z) 𝒰' (v + z) = 0) :
    ∀ z ∈ Submodule.span ℝ Z,
      ∑ a ∈ K, (inner ℝ (F a) (z a) + 𝒰' (Pi.single a (z a))) = 0 := by
  have h := at_once_at_N_clock_rates (Ω := Z) K F (fun o => F' o.1) v 𝒰' (fun o => o.1) 0
    (fun _ => 0) (fun o => hvel o.1 o.2) (fun o => hsame o.1 o.2)
    ⟨by rw [hE.1, add_zero], fun o => by rw [hE.2 o.1 o.2, add_zero]⟩
  have hr : Set.range (fun o : Z => o.1) = Z := Subtype.range_coe
  intro y hy
  rw [← hr] at hy
  exact (h.2.2.1.2 (fun _ => rfl)) y hy

end General

end Proofs.General.AtOnceN

/-! ## The axioms of every theorem of this module -/

#print axioms Proofs.General.AtOnceN.mismatchOnL_apply
#print axioms Proofs.General.AtOnceN.mismatchOnL_single
#print axioms Proofs.General.AtOnceN.at_once_at_N_clock_rates
