import Mathlib
import Proofs.General.RulersAll

/-!
# General/RulersAllCarriers: the turn per revolution bounded from below, for every slope

Module `Proofs.General.RulersAllCarriers`, beside `Proofs.General.RulersAll`. Imports Mathlib and
`Proofs.General.RulersAll`, the holder of every definition the statements use (`rulersY`, `orbitTurn`,
`orbitE`, `rmYm`, `rmY0m`, `rmDbar`, `rmE1`, `rmPi0lo`, `rmPilo`, `remainderRM`; FROZEN.json rows R165,
R183, `definitions_note`) and of the steps the proofs call (`orbit_turn_remainder_bound`, `rmA_Y0_ge`,
`rmA_dd2_E0`, `rmB_orbitU_mem`, `rmB_orbitU_continuous`, `rmB_integrand_intervalIntegrable`). The
scratch file's import of `Proofs.Instances.RealSystems` serves its Part I (an instance), which is not
placed here.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last section prints the axioms of every theorem. No existing file of the root is changed: this file is new (LEAN-WRITER-5G, 6 December 2026, stage 1 of the proof batch, the author's go, msg_1464).

Rule 8 (DERIVE-RB-SLOPE section 7; IMPORT, comparison side, never a premise here): Einstein's derivation writes the amount of energy of the source as one number, fixed at infinite distance and the same for every observer (1915, p. 833; 1916, p. 818 (69), p. 819 (70a)), fixed "für eine erste Näherung" under the conditions he prints (`GR_PROMPT.md` section 1). The bridge: where the integral of f · dr from an observer to A is zero, the one fixed number is the amount in that observer's law (`fixed_amount_conserved_iff_fdr_zero`). These theorems bound the turn per revolution from below for every slope and every rulers of the bound, with no approximation; their reading as turns is SPECIFIC in the arrangement (flagged B-1, told to the author). The burden is on the premise.

Placed with their proofs, word for word, from `<scratch root>\fix_rb_slope\RbSlopeFix.lean`
(DERIVE-RB-SLOPE after FIX-DERIVE-RB-SLOPE, Part G):
* the step `integral_g_orbitU`;
* **`family_turn_ge_linear`** (register row R165, G-RB2);
* **`orbit_turn_ge_linear_sub_RM`** (register row R183, G-RB3), which calls it.

Class: every slope `g ≥ 0`, every `K`, every orbit `0 < a < p`, every measurable `k` of the bound;
general in the rulers. Its reading as turns is SPECIFIC in the arrangement (FROZEN.json: flagged B-1 and
told to the author, as for the published G12.1 to G12.3). No special place: there is no difference
between inside and outside L.
-/

open Real MeasureTheory Set Filter Topology

namespace Proofs.General.RulersAllCarriers

open Proofs.General.RulersAll

/-- A step (mathematics): `∫₀^π g·u(χ) dχ = π·g·(a + p)/2`. -/
lemma integral_g_orbitU (g a p : ℝ) :
    ∫ χ in (0 : ℝ)..π, g * orbitU a p χ = π * g * (a + p) / 2 := by
  have h1 : (fun χ => g * orbitU a p χ) = fun χ => g * ((a + p) / 2) - (g * ((p - a) / 2)) * cos χ := by
    funext χ
    unfold orbitU
    ring
  rw [h1, intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_cos.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_cos, smul_eq_mul, Real.sin_pi, Real.sin_zero]
  ring

/-- G-RB2 (mathematics). **The family member's turn, bounded from below for every slope `g ≥ 0`.**
For `0 < a < p`, `1 − g·u > 0` on `[a, p]` (`rmY0m > 0`) and `Π₀,lo > 0`: `π·g·(a + p) ≤ Θ₀`.
Proof: `Ẽ₀` is convex on `[a, p]` (`rmA_dd2_E0`: `0 < Ẽ₀[a, p, u] ≤ E₂`), so `Π₀,lo ≤ Π₀ < 1`; then
`1/(Y₀√Π₀) ≥ 1/Y₀ ≥ 1 + g·u` (as `(1 + g·u)(1 − g·u) ≤ 1`), and `∫₀^π u(χ) dχ = π(a + p)/2`.
Class: every `g ≥ 0`, every `a < p`; no number, no special place (there is no difference between
inside and outside L).

Placement (LEAN-WRITER-5G, 6 December 2026): register row R165, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 27 (PLACE); placed from `patterns_codex2\fix_rb_slope\RbSlopeFix.lean` line 77; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` 929d6bb753d87e8f...). Class: GENERAL (CHECK-FREEZE-ROUND3-B section 3: mathematics on functions; every slope, every K, every orbit 0 < a < p, every measurable k of the bound; GENERAL in the rulers); its reading as turns is SPECIFIC in the arrangement, flagged B-1 and told to the author, as for the published G12.1 to G12.3. -/
theorem family_turn_ge_linear (g a p : ℝ) (ha : 0 < a) (hap : a < p) (hg : 0 ≤ g)
    (hy0m : 0 < rmY0m g a p) (hP0 : 0 < rmPi0lo g a p) :
    π * g * (a + p) ≤ orbitTurn (fun u => 1 - g * u) (orbitE (fun u => 1 - g * u) a) a p := by
  have hpa : 0 < p - a := sub_pos.mpr hap
  have hsum : 0 < a + p := by linarith
  have hpos : ∀ t ∈ Icc a p, 0 < 1 - g * t := fun t ht => lt_of_lt_of_le hy0m (rmA_Y0_ge hap ht)
  -- the integral `∫ₐᵖ 1/(1 − g t)` is positive, so `E₁ > 0`
  have hcont : ContinuousOn (fun t => 1 / (1 - g * t)) (uIcc a p) := by
    rw [uIcc_of_le hap.le]
    exact continuousOn_const.div
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      (fun t ht => (hpos t ht).ne')
  have hI : 0 < ∫ t in a..p, 1 / (1 - g * t) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hcont.intervalIntegrable
      (fun t ht => one_div_pos.mpr (hpos t ⟨ht.1.le, ht.2.le⟩)) hap
  have hE1 : 0 < rmE1 g a p := by
    unfold rmE1 rmE0p orbitE
    apply div_pos _ hpa
    have := add_one_le_exp (2 * ∫ t in a..p, 1 / (1 - g * t))
    linarith
  have hE0a : orbitE (fun u => 1 - g * u) a a = 1 := by simp [orbitE]
  have hdd1 : dd1 (orbitE (fun u => 1 - g * u) a) a p = rmE1 g a p := by
    unfold dd1 rmE1 rmE0p
    rw [hE0a]
  -- the pointwise bound on `(0, π)`
  have hPi : ∀ u ∈ Ioo a p, rmPi0lo g a p ≤ orbitPi (orbitE (fun u => 1 - g * u) a) a p u ∧
      orbitPi (orbitE (fun u => 1 - g * u) a) a p u ≤ 1 := by
    intro u hu
    obtain ⟨hd0, hd2⟩ := rmA_dd2_E0 hap (by linarith : (-1 : ℝ) < g) hy0m hu
    unfold orbitPi rmPi0lo
    rw [hdd1]
    constructor
    · have : (a + p) * dd2 (orbitE (fun u => 1 - g * u) a) a p u / rmE1 g a p
          ≤ (a + p) * rmE2 g a p / rmE1 g a p :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 hsum.le) hE1.le
      linarith
    · have : 0 < (a + p) * dd2 (orbitE (fun u => 1 - g * u) a) a p u / rmE1 g a p :=
        div_pos (mul_pos hsum hd0) hE1
      linarith
  have hpt : ∀ χ ∈ Ioo 0 π, g * orbitU a p χ ≤
      1 / ((1 - g * orbitU a p χ)
        * sqrt (orbitPi (orbitE (fun u => 1 - g * u) a) a p (orbitU a p χ))) - 1 := by
    intro χ hχ
    have hu := rmB_orbitU_mem a p χ hap hχ
    obtain ⟨u, hu_eq⟩ : ∃ u, orbitU a p χ = u := ⟨_, rfl⟩
    rw [hu_eq] at hu ⊢
    obtain ⟨hPlo, hP1⟩ := hPi u hu
    obtain ⟨P, hP_eq⟩ : ∃ P, orbitPi (orbitE (fun u => 1 - g * u) a) a p u = P := ⟨_, rfl⟩
    rw [hP_eq] at hPlo hP1 ⊢
    have hPpos : 0 < P := lt_of_lt_of_le hP0 hPlo
    have hs0 : 0 < sqrt P := Real.sqrt_pos.mpr hPpos
    have hs1 : sqrt P ≤ 1 := by
      rw [show (1 : ℝ) = sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hP1
    have hY0 : 0 < 1 - g * u := hpos u ⟨hu.1.le, hu.2.le⟩
    have hgu : 0 ≤ g * u := mul_nonneg hg (ha.trans hu.1).le
    have hden : (1 - g * u) * sqrt P ≤ 1 - g * u := by
      calc (1 - g * u) * sqrt P ≤ (1 - g * u) * 1 := mul_le_mul_of_nonneg_left hs1 hY0.le
        _ = 1 - g * u := by ring
    have hdpos : 0 < (1 - g * u) * sqrt P := mul_pos hY0 hs0
    have h1 : 1 / (1 - g * u) ≤ 1 / ((1 - g * u) * sqrt P) :=
      one_div_le_one_div_of_le hdpos hden
    have h2 : 1 + g * u ≤ 1 / (1 - g * u) := by
      rw [le_div_iff₀ hY0]
      nlinarith [sq_nonneg (g * u)]
    linarith
  -- integrability of both sides
  have hL : IntervalIntegrable (fun χ => 1 / ((1 - g * orbitU a p χ)
      * sqrt (orbitPi (orbitE (fun u => 1 - g * u) a) a p (orbitU a p χ))) - 1) volume 0 π :=
    rmB_integrand_intervalIntegrable (fun u => 1 - g * u) a p (rmY0m g a p) (rmPi0lo g a p) hap
      (by fun_prop) hy0m (fun u hu => rmA_Y0_ge hap hu) hP0 (fun u hu => (hPi u hu).1)
  have hR : IntervalIntegrable (fun χ => g * orbitU a p χ) volume 0 π :=
    (continuous_const.mul (rmB_orbitU_continuous a p)).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo pi_pos.le hR hL hpt
  rw [integral_g_orbitU] at hmono
  unfold orbitTurn
  linarith

/-- G-RB3 (mathematics). **Every rulers of the bound, bounded from below.** For every `g ≥ 0`,
`K ≥ 0`, `0 < a < p`, every measurable `k` with `|k| ≤ K` on `[a, p]`, under the four conditions
of `orbit_turn_remainder_bound`: `π·g·(a + p) − R_M(K, g, a, p) ≤ Θ(1 − g·u + u²·k(u))`.
`orbit_turn_remainder_bound` with `family_turn_ge_linear`. Class: every `g ≥ 0`, `K`, `a < p`,
every measurable `k` of the bound; no number, no special place (there is no difference between
inside and outside L).

Placement (LEAN-WRITER-5G, 6 December 2026): register row R183, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 28 (PLACE); placed from `patterns_codex2\fix_rb_slope\RbSlopeFix.lean` line 161; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` 29ed27b070ef109d...). Class: GENERAL (CHECK-FREEZE-ROUND3-B section 3: mathematics on functions; every slope, every K, every orbit 0 < a < p, every measurable k of the bound; GENERAL in the rulers); its reading as turns is SPECIFIC in the arrangement, flagged B-1 and told to the author, as for the published G12.1 to G12.3. -/
theorem orbit_turn_ge_linear_sub_RM (g K a p : ℝ) (k : ℝ → ℝ) (ha : 0 < a) (hap : a < p)
    (hg : 0 ≤ g) (hK : 0 ≤ K) (hk : Measurable k) (hkK : ∀ u ∈ Icc a p, |k u| ≤ K)
    (hym : 0 < rmYm g K a p) (hy0m : 0 < rmY0m g a p) (hE1 : rmDbar g K a p < rmE1 g a p)
    (hPi : 0 < rmPilo g K a p) :
    π * g * (a + p) - remainderRM g K a p ≤
      orbitTurn (rulersY g k) (orbitE (rulersY g k) a) a p := by
  have h := orbit_turn_remainder_bound g K a p k ha hap (by linarith) hK hk hkK hym hy0m hE1 hPi
  -- `ΔΠ ≥ 0`, so `Π₀,lo ≥ Π_lo > 0`
  have hpa : 0 < p - a := sub_pos.mpr hap
  have hsum : 0 < a + p := by linarith
  have hE0p : 0 < rmE0p g a p := by unfold rmE0p orbitE; exact exp_pos _
  have hell : 0 ≤ rmEll g K a p := by
    unfold rmEll
    have h3 : a ^ 3 ≤ p ^ 3 := pow_le_pow_left₀ ha.le hap.le 3
    exact div_nonneg (mul_nonneg hK (by linarith))
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3) hym) hy0m).le
  have hD : 0 ≤ rmDbar g K a p := by
    unfold rmDbar
    have hex : 1 ≤ exp (2 * rmEll g K a p) := Real.one_le_exp (by linarith)
    refine add_nonneg (div_nonneg ?_ (mul_pos hym hy0m).le) (div_nonneg ?_ hy0m.le)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hE0p.le)
        (exp_pos _).le) hK) (sq_nonneg p)
    · exact mul_nonneg (mul_nonneg (by norm_num) hE0p.le) (by linarith)
  have hE1pos : 0 < rmE1 g a p := hD.trans_lt hE1
  have hE2 : 0 ≤ rmE2 g a p := by
    unfold rmE2
    exact div_nonneg (mul_nonneg (by linarith) hE0p.le) (sq_nonneg _)
  have hEta : 0 ≤ rmEta g K a p := by
    unfold rmEta
    exact add_nonneg (div_nonneg (by linarith) (mul_pos hpa (sub_pos.mpr hE1)).le)
      (div_nonneg (mul_nonneg hE2 hD) (mul_pos (sub_pos.mpr hE1) hE1pos).le)
  have hDPi : 0 ≤ rmDPi g K a p := by
    unfold rmDPi
    exact mul_nonneg hsum.le hEta
  have hP0 : 0 < rmPi0lo g a p := by
    unfold rmPilo at hPi
    linarith
  have hfam := family_turn_ge_linear g a p ha hap hg hy0m hP0
  have := (abs_le.mp h).1
  linarith

end Proofs.General.RulersAllCarriers

/-! ## The axioms of every theorem of this module -/

#print axioms Proofs.General.RulersAllCarriers.integral_g_orbitU
#print axioms Proofs.General.RulersAllCarriers.family_turn_ge_linear
#print axioms Proofs.General.RulersAllCarriers.orbit_turn_ge_linear_sub_RM
