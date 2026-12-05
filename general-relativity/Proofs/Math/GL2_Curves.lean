import Mathlib

/-!
# MATH-LIB-1, group GL2: a first-order identity along finitely many curves

Pure mathematics: the lemma of
du Bois-Reymond; the two identities that a first-order distributional identity carried by a
continuously differentiable curve imposes on its coefficients; the localization to one curve
when the curves never meet; a rank-one algebraic identity.

**Where this file comes from.** This file is pure mathematics. It was proved by Codex from
statements frozen by the controller (`reviews\MATH_FOR_CODEX_1.md`, MATH-LIB-1, section 5: the
lemmas GL2.1 to GL2.4 and GL2.F), as the division of the work allows (`CODEX_CLAUDE_DIVISION.md`,
section 2). It was verified by the controller: every statement as frozen
(`theory_repo\tools\verify_codex_lean.py`), compiled by `lake env lean`, and resting on the
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). The Lean writer LEAN-W5 placed
it in the library on 4 December 2026 and changed no statement or proof; it added this paragraph
only. The namespace `MathForCodex1` is kept.
-/

open MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace MathForCodex1

/-- A smooth test of integral zero has a smooth primitive supported in the same interval. -/
private theorem exists_test_primitive {U : Set ℝ} (hU : IsPreconnected U)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f)
    (hKU : tsupport f ⊆ U) (h0 : ∫ t, f t = 0) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ U ∧ deriv F = f := by
  rcases (tsupport f).eq_empty_or_nonempty with he | hn
  · have heq : f = 0 := tsupport_eq_empty_iff.mp he
    subst f
    exact ⟨0, contDiff_zero_fun, .zero, by simp, deriv_zero⟩
  obtain ⟨a, ha⟩ := hK.isCompact.exists_isLeast hn
  obtain ⟨b, hb⟩ := hK.isCompact.exists_isGreatest hn
  let F := fun x : ℝ ↦ ∫ t in a..x, f t
  have hD (x : ℝ) : HasDerivAt F (f x) x := intervalIntegral.integral_hasDerivAt_right
    (hf.continuous.intervalIntegrable _ _) hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    hf.continuous.continuousAt
  have hder : deriv F = f := funext fun x ↦ (hD x).deriv
  have hs : tsupport F ⊆ Set.Icc a b := by
    apply closure_minimal _ isClosed_Icc
    apply Function.support_subset_iff'.mpr
    intro x hx
    rcases not_and_or.mp hx with hxa | hbx
    · have hxa' : x < a := lt_of_not_ge hxa
      change (∫ t in a..x, f t) = 0
      rw [intervalIntegral.integral_of_ge hxa'.le, integral_Ioc_eq_integral_Ioo]
      suffices H : ∫ t in Set.Ioo x a, f t = 0 by simp [H]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      exact image_eq_zero_of_notMem_tsupport fun htK ↦ (ha.2 htK).not_gt ht.2
    · have hbx' : b < x := lt_of_not_ge hbx
      change (∫ t in a..x, f t) = 0
      rw [intervalIntegral.integral_of_le ((ha.2 hb.1).trans hbx'.le),
        ← integral_Icc_eq_integral_Ioc, setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact h0
      · intro t ht
        exact image_eq_zero_of_notMem_tsupport fun htK ↦
          ht ⟨ha.2 htK, (hb.2 htK).trans hbx'.le⟩
  refine ⟨F, contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (hD x).differentiableAt, hder ▸ hf⟩,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs, ?_, hder⟩
  exact hs.trans (hU.ordConnected.out (hKU ha.1) (hKU hb.1))

/-- GL2.1 (du Bois-Reymond). A function continuous on an open preconnected set `U ⊆ ℝ` whose
integral against the derivative of every smooth function with compact support in `U` is zero is
constant on `U`. -/
theorem eq_const_of_integral_deriv_smul_eq_zero {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {U : Set ℝ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {g : ℝ → G} (hg : ContinuousOn g U)
    (h : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ U →
      ∫ t, deriv θ t • g t = 0) :
    ∃ c : G, ∀ t ∈ U, g t = c := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨0, by simp⟩
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
  let B : ContDiffBump z := ⟨r/2, r, by positivity, by linarith⟩
  let β : ℝ → ℝ := B.normed volume
  have hβ : ContDiff ℝ ∞ β := B.contDiff_normed
  have hβK : HasCompactSupport β := B.hasCompactSupport_normed
  have hβU : tsupport β ⊆ U := by
    simpa only [β, B.tsupport_normed_eq] using hrU
  have hβi : ∫ t, β t = 1 := B.integral_normed
  let c : G := ∫ t, β t • g t
  refine ⟨c, ?_⟩
  have hint {φ : ℝ → ℝ} (hs : Continuous φ) (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ U) :
      Integrable (fun t ↦ φ t • g t) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ hc.smul_right
    apply ContinuousOn.continuous_of_tsupport_subset (hs.continuousOn.smul hg) hU
    exact (tsupport_smul_subset_left φ g).trans hsub
  have hcg : ContinuousOn (fun t ↦ g t - c) U := hg.sub continuousOn_const
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hcg.locallyIntegrableOn (μ := volume) hU.measurableSet) (by
      intro φ hφ hφK hφU
      let m := ∫ t, φ t
      let f := fun t ↦ φ t - m * β t
      have hf : ContDiff ℝ ∞ f := hφ.sub (contDiff_const.mul hβ)
      have hfK : HasCompactSupport f := hφK.sub hβK.mul_left
      have hfU : tsupport f ⊆ U :=
        (tsupport_binop_subset (· - ·) (sub_zero (0 : ℝ)) φ (fun t ↦ m * β t)).trans
          (Set.union_subset hφU (tsupport_mul_subset_right.trans hβU))
      have hf0 : ∫ t, f t = 0 := by
        change (∫ t, φ t - m * β t) = 0
        rw [integral_sub (hφ.continuous.integrable_of_hasCompactSupport hφK)
          ((hβ.continuous.integrable_of_hasCompactSupport hβK).const_mul m), integral_const_mul, hβi]
        simp [m]
      obtain ⟨F, hF, hFK, hFU, hder⟩ := exists_test_primitive hUc hf hfK hfU hf0
      have hval := h F hF hFK hFU
      rw [hder] at hval
      change (∫ t, (φ t - m * β t) • g t) = 0 at hval
      simp only [sub_smul, mul_smul] at hval
      have hmi : Integrable (fun t ↦ m • (β t • g t)) := (hint hβ.continuous hβK hβU).smul m
      rw [integral_sub (hint hφ.continuous hφK hφU) hmi, integral_smul] at hval
      simp only [smul_sub]
      rw [integral_sub (hint hφ.continuous hφK hφU)
        ((hφ.continuous.integrable_of_hasCompactSupport hφK).smul_const c), integral_smul_const]
      exact hval)
  intro t ht
  apply sub_eq_zero.mp
  exact Measure.eqOn_of_ae_eq ((ae_restrict_iff' hU.measurableSet).mpr hae)
    hcg (continuousOn_const (c := (0 : G))) (by rw [hU.interior_eq]; exact subset_closure) ht

private theorem localize_graph_test {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {I K : Set ℝ} {N : Set (ℝ × E)} {x : ℝ → E}
    {F : ℝ × E → ℝ} (hx : ContinuousOn x I) (hN : IsOpen N)
    (hxN : ∀ t ∈ I, (t, x t) ∈ N) (hK : IsCompact K) (hKI : K ⊆ I)
    (hF : ContDiffOn ℝ 1 F N) (h0 : ∀ t ∉ K, F =ᶠ[𝓝 (t, x t)] 0) :
    ∃ Ψ : ℝ × E → ℝ, ContDiff ℝ 1 Ψ ∧ HasCompactSupport Ψ ∧ tsupport Ψ ⊆ N ∧
      ∀ t, fderiv ℝ Ψ (t, x t) = fderiv ℝ F (t, x t) := by
  let G : Set (ℝ × E) := (fun t => (t, x t)) '' K
  have hGc : IsCompact G := hK.image_of_continuousOn
    (continuousOn_id.prodMk (hx.mono hKI))
  have hGN : G ⊆ N := Set.image_subset_iff.mpr fun t ht => hxN t (hKI ht)
  obtain ⟨L, hLc, hLclosed, hGL, hLN⟩ := exists_compact_closed_between hGc hN hGN
  obtain ⟨M, hMc, hMclosed, hLM, hMN⟩ := exists_compact_closed_between hLc hN hLN
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) isOpen_interior hLclosed hLM
  have hs : tsupport χ ⊆ M := by
    rw [tsupport, hχs]
    exact hMclosed.closure_subset_iff.mpr interior_subset
  refine ⟨χ * F, contDiff_iff_contDiffAt.mpr ?_, ?_, tsupport_mul_subset_left.trans (hs.trans hMN), ?_⟩
  · intro z
    by_cases hz : z ∈ tsupport χ
    · exact hχ.contDiffAt.mul (hF.contDiffAt (hN.mem_nhds (hMN (hs hz))))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
      simp [hy]
  · exact HasCompactSupport.mul_right (hMc.of_isClosed_subset (isClosed_tsupport χ) hs)
  · intro t
    apply Filter.EventuallyEq.fderiv_eq
    by_cases ht : t ∈ K
    · have hz : (t, x t) ∈ interior L := hGL (Set.mem_image_of_mem _ ht)
      filter_upwards [isOpen_interior.mem_nhds hz] with y hy
      simp [(hχ1 y).mp (interior_subset hy)]
    · filter_upwards [h0 t ht] with y hy
      simp [hy]

/-- GL2.2. Let `x` be continuously differentiable on an open set `I ⊆ ℝ`, `N ⊆ ℝ × E` open with
first coordinates in `I` and containing `(t, x t)` for `t ∈ I`, and `k`, `e` continuous on `I`.
If for every continuously differentiable `Ψ` with compact support in `N` and every `u`,
`∫ (∂_tΨ(t, x t) ⟪k t, u⟫ + e t · ∂_uΨ(t, x t)) dt = 0`, then on `I`
`⟪k t, u⟫ ⟪x′ t, v⟫ = e t ⟪u, v⟫` for all `u`, `v`, and `k` is constant on every preconnected
subset of `I`. -/
theorem curve_identities_of_integral_fderiv_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {I : Set ℝ} (hI : IsOpen I) {N : Set (ℝ × E)} (hN : IsOpen N) (hNI : ∀ p ∈ N, p.1 ∈ I)
    {x : ℝ → E} (hx : ContDiffOn ℝ 1 x I) (hxN : ∀ t ∈ I, (t, x t) ∈ N)
    {k : ℝ → E} (hk : ContinuousOn k I) {e : ℝ → ℝ} (he : ContinuousOn e I)
    (hbal : ∀ Ψ : ℝ × E → ℝ, ContDiff ℝ 1 Ψ → HasCompactSupport Ψ → tsupport Ψ ⊆ N →
      ∀ u : E, ∫ t, (fderiv ℝ Ψ (t, x t) (1, 0) * ⟪k t, u⟫ +
        e t * fderiv ℝ Ψ (t, x t) (0, u)) = 0) :
    (∀ t ∈ I, ∀ u v : E, ⟪k t, u⟫ * ⟪deriv x t, v⟫ = e t * ⟪u, v⟫) ∧
      ∀ L ⊆ I, IsPreconnected L → ∃ c : E, ∀ t ∈ L, k t = c := by
  let ℓ := innerSL ℝ (E := E)
  have test (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
      (hs : tsupport θ ⊆ I) (b : ℝ) (v u : E) :
      ∫ t, ((b * deriv θ t - θ t * ⟪v, deriv x t⟫) * ⟪k t, u⟫ +
        e t * (θ t * ⟪v, u⟫)) = 0 := by
    let F (p : ℝ × E) := θ p.1 * (b + (ℓ v) (p.2 - x p.1))
    have hF : ContDiffOn ℝ 1 F N := by
      have hcomp := hx.comp (contDiff_fst.contDiffOn (s := N)) hNI
      exact ((hθ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp contDiff_fst).contDiffOn.mul
        (contDiffOn_const.add ((ℓ v).contDiff.comp_contDiffOn (contDiff_snd.contDiffOn.sub hcomp)))
    have h0 (t : ℝ) (ht : t ∉ tsupport θ) : F =ᶠ[𝓝 (t, x t)] 0 := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp ht).comp_tendsto
        (continuous_fst.tendsto (t, x t))] with p hp
      change θ p.1 = 0 at hp
      simp [F, hp]
    obtain ⟨Ψ, hΨ, hcΨ, hsΨ, hdΨ⟩ :=
      localize_graph_test hx.continuousOn hN hxN hc hs hF h0
    rw [← hbal Ψ hΨ hcΨ hsΨ u]
    apply integral_congr_ae
    filter_upwards with t
    rw [hdΨ]
    by_cases ht : t ∈ tsupport θ
    · let p := (t, x t)
      have dx := ((hx.contDiffAt (hI.mem_nhds (hs ht))).differentiableAt one_ne_zero).hasDerivAt
      have dθ := (hθ.differentiable (by simp) t).hasDerivAt
      have dF := (dθ.hasFDerivAt.comp p hasFDerivAt_fst).mul
        (((ℓ v).hasFDerivAt.comp p (hasFDerivAt_snd.sub
          (dx.hasFDerivAt.comp p hasFDerivAt_fst))).const_add b)
      rw [show fderiv ℝ F p = _ from dF.fderiv]
      simp [p, ℓ, Function.comp_def, innerSL_apply_apply]
      ring_nf
      simp
    · rw [(h0 t ht).fderiv_eq]
      simp [image_eq_zero_of_notMem_tsupport ht, deriv_of_notMem_tsupport ht]
  constructor
  · intro t ht u v
    let f (r : ℝ) := e r * ⟪v, u⟫ - ⟪k r, u⟫ * ⟪v, deriv x r⟫
    have hf : ContinuousOn f I :=
      (he.mul continuousOn_const).sub ((hk.inner continuousOn_const).mul
        (continuousOn_const.inner (hx.continuousOn_deriv_of_isOpen hI le_rfl)))
    have hz := hI.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.locallyIntegrableOn (μ := volume) hI.measurableSet) (fun θ hθ hc hs ↦ by
        rw [← test θ hθ hc hs 0 v u]
        apply integral_congr_ae
        filter_upwards with r
        dsimp [f]
        ring)
    have heq := Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hI.measurableSet).2 hz)
      hI hf (continuousOn_const (c := (0 : ℝ)))
    have hh : f t = 0 := heq ht
    dsimp [f] at hh
    rw [real_inner_comm v (deriv x t), real_inner_comm v u]
    linarith only [hh]
  · intro L hLI hL
    rcases L.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨0, by simp⟩
    refine ⟨k a, fun t ht ↦ ext_inner_right ℝ fun u ↦ ?_⟩
    let C := connectedComponentIn I a
    have hCI : C ⊆ I := connectedComponentIn_subset _ _
    have hLC : L ⊆ C := hL.subset_connectedComponentIn ha hLI
    obtain ⟨c, hc⟩ := eq_const_of_integral_deriv_smul_eq_zero (U := C) (g := fun r ↦ ⟪k r, u⟫)
      (hI.connectedComponentIn (x := a)) isPreconnected_connectedComponentIn
      ((hk.mono hCI).inner (continuousOn_const (c := u))) (fun θ hθ hθc hs ↦ by
        simpa using test θ hθ hθc (hs.trans hCI) 1 0 u)
    exact (hc t (hLC ht)).trans (hc a (hLC ha)).symm

/-- GL2.3. If finitely many continuous curves never meet and the sum over them of the integrals of
GL2.2 vanishes for every continuously differentiable `Ψ` of compact support, then for each curve
`a` the integral of `a` alone vanishes for every such `Ψ` with support in the open set of points
that lie on no other curve, a set that contains the whole of curve `a`. -/
theorem integral_fderiv_eq_zero_near_one_curve
    {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ι → ℝ → E) (hx : ∀ a, Continuous (x a))
    (hdist : ∀ t : ℝ, ∀ a b : ι, a ≠ b → x a t ≠ x b t)
    (k : ι → ℝ → E) (e : ι → ℝ → ℝ)
    (hbal : ∀ Ψ : ℝ × E → ℝ, ContDiff ℝ 1 Ψ → HasCompactSupport Ψ → ∀ u : E,
      ∑ a, ∫ t, (fderiv ℝ Ψ (t, x a t) (1, 0) * ⟪k a t, u⟫ +
        e a t * fderiv ℝ Ψ (t, x a t) (0, u)) = 0)
    (a : ι) :
    IsOpen {p : ℝ × E | ∀ b, b ≠ a → p.2 ≠ x b p.1} ∧
      (∀ t : ℝ, (t, x a t) ∈ {p : ℝ × E | ∀ b, b ≠ a → p.2 ≠ x b p.1}) ∧
      ∀ Ψ : ℝ × E → ℝ, ContDiff ℝ 1 Ψ → HasCompactSupport Ψ →
        tsupport Ψ ⊆ {p : ℝ × E | ∀ b, b ≠ a → p.2 ≠ x b p.1} →
        ∀ u : E, ∫ t, (fderiv ℝ Ψ (t, x a t) (1, 0) * ⟪k a t, u⟫ +
          e a t * fderiv ℝ Ψ (t, x a t) (0, u)) = 0 := by
  classical
  refine ⟨?_, fun t b hb => hdist t a b hb.symm, ?_⟩
  · have hset : {p : ℝ × E | ∀ b, b ≠ a → p.2 ≠ x b p.1} =
        ⋂ b : {b : ι // b ≠ a}, {p : ℝ × E | p.2 ≠ x b p.1} := by
      ext p
      simp
    rw [hset]
    exact isOpen_iInter_of_finite fun b => isOpen_ne_fun continuous_snd ((hx b).comp continuous_fst)
  · intro Ψ hΨ hc hs u
    have hb := hbal Ψ hΨ hc u
    rw [Finset.sum_eq_single a] at hb
    · exact hb
    · intro b _ hba
      have hd (t : ℝ) : fderiv ℝ Ψ (t, x b t) = 0 :=
        fderiv_of_notMem_tsupport ℝ fun ht => hs ht b hba rfl
      simp [hd]
    · simp

/-- GL2.4. In a real inner-product space of dimension at least two, if
`⟪k, u⟫ ⟪w, v⟫ = s ⟪u, v⟫` for all `u`, `v`, then `s = 0` and `k = 0` or `w = 0`. -/
theorem eq_zero_of_inner_mul_inner_eq_smul_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hE : 2 ≤ Module.finrank ℝ E)
    {k w : E} {s : ℝ} (h : ∀ u v : E, ⟪k, u⟫ * ⟪w, v⟫ = s * ⟪u, v⟫) :
    s = 0 ∧ (k = 0 ∨ w = 0) := by
  classical
  let K : Submodule ℝ E := ℝ ∙ k
  have hdimK : Module.finrank ℝ K ≤ 1 := finrank_span_le_card ({k} : Set E)
  have hdimSum := K.finrank_add_finrank_orthogonal
  have : Nontrivial Kᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : Kᗮ)
  have hkv : ⟪k, (v : E)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  have hv' : (v : E) ≠ 0 := fun hzero => hv (Submodule.coe_eq_zero.mp hzero)
  have hs : s = 0 := by
    have he := h v v
    rw [hkv, zero_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_right (inner_self_ne_zero.mpr hv')
  refine ⟨hs, ?_⟩
  have hkw := h k w
  rw [hs, zero_mul, mul_eq_zero] at hkw
  exact hkw.imp inner_self_eq_zero.mp inner_self_eq_zero.mp

/-- GL2.F. Finitely many continuously differentiable curves in a real inner-product space of
dimension at least two that never meet, with continuous `k a`, `e a` for which the sum of
GL2.3 vanishes for every continuously differentiable `Ψ` of compact support: for every `a`,
`k a` is constant, and at every `t`, `e a t = 0` and `k a t = 0` or `x a′ t = 0`. -/
theorem coefficients_of_integral_fderiv_eq_zero
    {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 2 ≤ Module.finrank ℝ E)
    (x : ι → ℝ → E) (hx : ∀ a, ContDiff ℝ 1 (x a))
    (hdist : ∀ t : ℝ, ∀ a b : ι, a ≠ b → x a t ≠ x b t)
    (k : ι → ℝ → E) (hk : ∀ a, Continuous (k a)) (e : ι → ℝ → ℝ) (he : ∀ a, Continuous (e a))
    (hbal : ∀ Ψ : ℝ × E → ℝ, ContDiff ℝ 1 Ψ → HasCompactSupport Ψ → ∀ u : E,
      ∑ a, ∫ t, (fderiv ℝ Ψ (t, x a t) (1, 0) * ⟪k a t, u⟫ +
        e a t * fderiv ℝ Ψ (t, x a t) (0, u)) = 0) :
    ∀ a, (∃ c : E, ∀ t, k a t = c) ∧
      ∀ t, e a t = 0 ∧ (k a t = 0 ∨ deriv (x a) t = 0) := by
  intro a
  obtain ⟨hN, hxN, hlocal⟩ :=
    integral_fderiv_eq_zero_near_one_curve x (fun b => (hx b).continuous) hdist k e hbal a
  obtain ⟨hrank, hconst⟩ := curve_identities_of_integral_fderiv_eq_zero
    (I := Set.univ) isOpen_univ hN (fun _ _ => Set.mem_univ _)
    (hx a).contDiffOn (fun t _ => hxN t) (hk a).continuousOn (he a).continuousOn hlocal
  obtain ⟨c, hc⟩ := hconst Set.univ (Set.Subset.rfl) isPreconnected_univ
  exact ⟨⟨c, fun t => hc t (Set.mem_univ t)⟩, fun t =>
    eq_zero_of_inner_mul_inner_eq_smul_inner hE (hrank t (Set.mem_univ t))⟩

end MathForCodex1

#print axioms MathForCodex1.eq_const_of_integral_deriv_smul_eq_zero
#print axioms MathForCodex1.curve_identities_of_integral_fderiv_eq_zero
#print axioms MathForCodex1.integral_fderiv_eq_zero_near_one_curve
#print axioms MathForCodex1.eq_zero_of_inner_mul_inner_eq_smul_inner
#print axioms MathForCodex1.coefficients_of_integral_fderiv_eq_zero
