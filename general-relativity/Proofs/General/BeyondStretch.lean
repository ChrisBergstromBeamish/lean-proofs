import Mathlib

/-!
# General/BeyondStretch: the exact decomposition of the share along a stretch of clock surfaces

Module `Proofs.General.BeyondStretch`, beside `Proofs.General.Beyond`. Imports Mathlib only (the
statement is mathematics, the fundamental theorem of calculus; the scratch file's import of
`Proofs.General.Beyond` serves other statements of it).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last section prints the axioms of every theorem. No existing file of the root is changed: this file is new (LEAN-WRITER-5G, 6 December 2026, stage 1 of the proof batch, the author's go, msg_1464).

Rule 8 (DERIVE-OWN-SURFACE-GENERAL section 9; IMPORT, comparison side, P16, never a premise here): one causal boundary for every observer, made by laying one number over every place (α_i = β_i in (M2), with A's number, E1); its printed form is the one fixed number in every observer's law, which Einstein writes "für eine erste Näherung". With A's number the calculation stops at Z, the one set for all; with P's, at P's own surface. The decomposition holds for every rods (they enter only through `R`, `R'`) and names no place; a fixed surface that nothing passes outward (E3) is not used. The burden is on the premise.

* **`decomposition_on_stretch`** (register row R236, S2), placed with its proof from
  `<scratch root>\derive_own_surface_general\OwnSurfaceGeneral.lean`
  (DERIVE-OWN-SURFACE-GENERAL). For every rods: they enter only through `R`, `R'`. No place is singled
  out; there is no difference between inside and outside L: no hypothesis or conclusion names L.
-/

open Filter Topology Set

namespace Proofs.General.BeyondStretch

/-- **S2 `decomposition_on_stretch`** (mathematics; the general decomposition). For every `k`, every
stretch `c₀ ≤ c₁` of values of the share, and every pair of functions `m` (the content inside the
clock surface of share `c`, in P's number) and `R` (its area radius on the rods of the calculation),
positive and with continuous derivatives `m'`, `R'` on the stretch, put `Φ = k·m/R` (with
`k = 2G/C²`, `Φ = Λ_P,in/R`) and `Y = (Φ/2)·(R'/R)` (the mean factor of the rods along the force,
by law (T) of the calculation). Then
`(1 − c₀²) − Φ(c₀) = (1 − c₁²) − Φ(c₁) + ∫_{c₀}^{c₁} (2(c − Y) + Φ·m'/m)`.
Every rods: they enter only through `R` and `R'`. Mathematics (the fundamental theorem of calculus).

Placement (LEAN-WRITER-5G, 6 December 2026): register row R236, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 17 (PLACE); placed from `patterns_codex2\derive_own_surface_general\OwnSurfaceGeneral.lean` line 47; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` 1e2f0572ab8452a5...). Class: CHECK-FREEZE-5: G3, G4: general in its class, no place singled out (the gate's check B re-read on the text). -/
theorem decomposition_on_stretch (k c₀ c₁ : ℝ) (hc : c₀ ≤ c₁)
    (m R m' R' : ℝ → ℝ)
    (hm : ∀ c ∈ Icc c₀ c₁, HasDerivAt m (m' c) c)
    (hR : ∀ c ∈ Icc c₀ c₁, HasDerivAt R (R' c) c)
    (hmpos : ∀ c ∈ Icc c₀ c₁, 0 < m c) (hRpos : ∀ c ∈ Icc c₀ c₁, 0 < R c)
    (hm'c : ContinuousOn m' (Icc c₀ c₁)) (hR'c : ContinuousOn R' (Icc c₀ c₁)) :
    (1 - c₀ ^ 2) - k * m c₀ / R c₀ =
      (1 - c₁ ^ 2) - k * m c₁ / R c₁ +
        ∫ c in c₀..c₁, (2 * (c - (k * m c / R c) / 2 * (R' c / R c)) +
          (k * m c / R c) * (m' c / m c)) := by
  set g : ℝ → ℝ := fun c => 2 * (c - (k * m c / R c) / 2 * (R' c / R c)) +
    (k * m c / R c) * (m' c / m c) with hg
  set F : ℝ → ℝ := fun c => -((1 - c ^ 2) - k * m c / R c) with hF
  have hderiv : ∀ c ∈ uIcc c₀ c₁, HasDerivAt F (g c) c := by
    intro c hc'
    rw [uIcc_of_le hc] at hc'
    have hm0 := (hmpos c hc').ne'
    have hR0 := (hRpos c hc').ne'
    have h1 : HasDerivAt (fun x => k * m x / R x)
        ((k * m' c * R c - k * m c * R' c) / (R c) ^ 2) c :=
      ((hm c hc').const_mul k).div (hR c hc') hR0
    have h2 : HasDerivAt (fun x : ℝ => (1 - x ^ 2)) (-(2 * c)) c := by
      have := (hasDerivAt_pow 2 c).const_sub 1
      simpa using this
    have h3 := (h2.sub h1).neg
    refine h3.congr_deriv ?_
    simp only [hg]
    field_simp
    ring
  have hcont : ContinuousOn g (Icc c₀ c₁) := by
    have hmc : ContinuousOn m (Icc c₀ c₁) := fun c hc' => (hm c hc').continuousAt.continuousWithinAt
    have hRc : ContinuousOn R (Icc c₀ c₁) := fun c hc' => (hR c hc').continuousAt.continuousWithinAt
    have hR0 : ∀ c ∈ Icc c₀ c₁, R c ≠ 0 := fun c hc' => (hRpos c hc').ne'
    have hm0 : ∀ c ∈ Icc c₀ c₁, m c ≠ 0 := fun c hc' => (hmpos c hc').ne'
    have hΦ : ContinuousOn (fun c => k * m c / R c) (Icc c₀ c₁) :=
      (continuousOn_const.mul hmc).div hRc hR0
    have hY : ContinuousOn (fun c => (k * m c / R c) / 2 * (R' c / R c)) (Icc c₀ c₁) :=
      (hΦ.div_const 2).mul (hR'c.div hRc hR0)
    have hlast : ContinuousOn (fun c => (k * m c / R c) * (m' c / m c)) (Icc c₀ c₁) :=
      hΦ.mul (hm'c.div hmc hm0)
    exact ((continuousOn_const.mul (continuousOn_id.sub hY))).add hlast
  have hint : IntervalIntegrable g MeasureTheory.volume c₀ c₁ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hc]
    exact hcont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [hF] at hftc
  rw [hftc]
  ring

end Proofs.General.BeyondStretch

/-! ## The axioms of every theorem of this module -/

#print axioms Proofs.General.BeyondStretch.decomposition_on_stretch
