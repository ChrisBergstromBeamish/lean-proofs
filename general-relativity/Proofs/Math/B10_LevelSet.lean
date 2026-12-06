import Mathlib

/-!
# MATH-LIB-1, group B10: linear forms, their wedge product, and a regular zero set

Pure mathematics: forms of degree one,
two and three on a real normed space, written as plain functions; the exterior derivative of a
map into linear forms; the tangent directions of a regular level set; constancy along it.

**Where this file comes from.** This file is pure mathematics. It was proved by Codex from
statements frozen by the controller (`reviews\MATH_FOR_CODEX_1.md`, MATH-LIB-1, section 4: the
lemmas B10.1 to B10.5 and the definitions `wedge`, `wedge12`, `extDerivOne`, `liftForm`), as the
division of the work allows (`CODEX_CLAUDE_DIVISION.md`, section 2). It was verified by the
controller: every statement and definition as frozen (`theory_repo\tools\verify_codex_lean.py`),
compiled by `lake env lean`, and resting on the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`). The Lean writer LEAN-W5 placed it in the library on
4 December 2026 and changed no statement, definition or proof; it added this paragraph only. The
namespace `MathForCodex1` is kept.
-/

open Filter Topology

noncomputable section

namespace MathForCodex1

/-- The wedge product of two linear forms: `(α ∧ β)(X, Y) = α X · β Y − α Y · β X`. -/
def wedge {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α β : V →L[ℝ] ℝ) (X Y : V) : ℝ :=
  α X * β Y - α Y * β X

/-- The wedge product of a linear form and a form of degree two:
`(θ ∧ ω)(X, Y, Z) = θ X · ω Y Z − θ Y · ω X Z + θ Z · ω X Y`. -/
def wedge12 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (θ : V →L[ℝ] ℝ) (ω : V → V → ℝ) (X Y Z : V) : ℝ :=
  θ X * ω Y Z - θ Y * ω X Z + θ Z * ω X Y

/-- The exterior derivative at `x` of a map `β` into linear forms:
`(dβ)(X, Y) = (D_X β)(Y) − (D_Y β)(X)`. -/
def extDerivOne {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (β : V → V →L[ℝ] ℝ) (x X Y : V) : ℝ :=
  fderiv ℝ β x X Y - fderiv ℝ β x Y X

/-- B10.1. For a nonzero linear form `α`, `α ∧ β = 0` exactly when `β` is a multiple of `α`. -/
theorem wedge_eq_zero_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α β : V →L[ℝ] ℝ} (hα : α ≠ 0) :
    (∀ X Y : V, wedge α β X Y = 0) ↔ ∃ c : ℝ, β = c • α := by
  obtain ⟨T, hT⟩ : ∃ T, α T ≠ 0 := DFunLike.ne_iff.mp hα
  constructor
  · intro h
    refine ⟨β T / α T, ContinuousLinearMap.ext fun Y => ?_⟩
    change β Y = β T / α T * α Y
    field_simp [hT]
    linarith only [sub_eq_zero.mp (h T Y)]
  · rintro ⟨c, rfl⟩ X Y
    change α X * (c * α Y) - α Y * (c * α X) = 0
    ring

open scoped ContDiff in
private theorem exists_level_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → ℝ} {p : E} {n : ℕ∞ω}
    (hF : ContDiffAt ℝ n F p) (hn : n ≠ 0) (hreg : fderiv ℝ F p ≠ 0) :
    ∃ (φ : (fderiv ℝ F p).ker → E) (ψ : E → (fderiv ℝ F p).ker),
      φ 0 = p ∧ ψ p = 0 ∧ ContDiffAt ℝ n φ 0 ∧
      HasFDerivAt φ (fderiv ℝ F p).ker.subtypeL 0 ∧ ContinuousAt ψ p ∧
      (∀ᶠ k in 𝓝 0, F (φ k) = F p) ∧ (∀ᶠ x in 𝓝 p, F x = F p → φ (ψ x) = x) := by
  let L := fderiv ℝ F p
  have hsurj : L.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    apply LinearMap.surjective
    intro h
    apply hreg
    ext x
    exact DFunLike.congr_fun h x
  have hs : HasStrictFDerivAt F L p := hF.hasStrictFDerivAt_fderiv hn
  let hc := L.ker_closedComplemented_of_finiteDimensional_range
  let d := hs.implicitFunctionDataOfComplemented F L hsurj hc
  let ψ := d.rightFun
  let φ := d.implicitFunction (F p)
  have hψ : ContDiffAt ℝ n ψ p := by
    change ContDiffAt ℝ n (fun x ↦ Classical.choose hc (x - p)) p
    fun_prop
  have hψ0 : ψ p = 0 := by
    change Classical.choose hc (p - p) = 0
    simp
  have hp : d.prodFun d.pt = (F p, (0 : L.ker)) := Prod.ext rfl hψ0
  have hchart := d.contDiffAt_implicitFunction hF hψ hn
  rw [hp] at hchart
  have hincl : ContDiffAt ℝ n (fun k : L.ker ↦ (F p, k)) 0 := by fun_prop
  have hslice : ContDiffAt ℝ n φ 0 := hchart.comp 0 hincl
  have hleft := hs.map_implicitFunctionOfComplemented_eq hsurj hc
  have ht : Tendsto (fun k : L.ker ↦ (F p, k)) (𝓝 0) (𝓝 (F p, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨φ, ψ, hs.implicitFunctionOfComplemented_apply_image hsurj hc, hψ0, hslice,
    (hs.to_implicitFunctionOfComplemented hsurj hc).hasFDerivAt, hψ.continuousAt,
    ht.eventually hleft, ?_⟩
  filter_upwards [d.implicitFunction_apply_image] with x hx heq
  change d.implicitFunction (F x) (ψ x) = x at hx
  simpa only [heq] using hx

/-- B10.2. A map that vanishes on a level set of `F` near a point where `F` is continuously
differentiable with nonzero derivative has zero derivative there along every vector of the
kernel of that derivative. -/
theorem fderiv_apply_eq_zero_of_eventually_eq_zero_on_levelSet
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : V → ℝ} {h : V → G} {p : V}
    (hF : ContDiffAt ℝ 1 F p) (hFp : F p = 0) (hdF : fderiv ℝ F p ≠ 0)
    (hh : DifferentiableAt ℝ h p) (hzero : ∀ᶠ x in 𝓝 p, F x = 0 → h x = 0)
    {Y : V} (hY : fderiv ℝ F p Y = 0) : fderiv ℝ h p Y = 0 := by
  obtain ⟨φ, _, hφp, _, _, dφ, _, hlevel, _⟩ := exists_level_chart hF one_ne_zero hdF
  have ht : Tendsto φ (𝓝 0) (𝓝 p) := by
    simpa only [← hφp] using dφ.continuousAt.tendsto
  have hz : h ∘ φ =ᶠ[𝓝 0] (fun _ ↦ 0) := by
    filter_upwards [hlevel, ht.eventually hzero] with k hk hk'
    exact hk' (hk.trans hFp)
  have hh' : HasFDerivAt h (fderiv ℝ h p) (φ 0) := hφp.symm ▸ hh.hasFDerivAt
  have hc := hh'.comp 0 dφ
  have hd := hc.congr_of_eventuallyEq hz.symm
  have he : (fderiv ℝ h p).comp (fderiv ℝ F p).ker.subtypeL = 0 :=
    hd.unique (hasFDerivAt_const _ _)
  exact DFunLike.congr_fun he (⟨Y, hY⟩ : (fderiv ℝ F p).ker)

private theorem b10_const_of_eventually_eq {X Y : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) (g : X → Y)
    (hloc : ∀ p ∈ S, ∀ᶠ q in 𝓝 p, q ∈ S → g q = g p)
    {p q : X} (hp : p ∈ S) (hq : q ∈ S) : g p = g q := by
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  have h : IsLocallyConstant (fun x : S => g x) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro x
    have hv := continuous_subtypeVal.continuousAt (x := x)
    exact (hv.tendsto.eventually (hloc x x.property)).mono fun y hy => hy y.property
  exact h.apply_eq_of_preconnectedSpace ⟨p, hp⟩ ⟨q, hq⟩

private theorem b10_eventually_eq_on_regular_zero_set
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {U : Set V} (hU : IsOpen U) {F g : V → ℝ} (hF : ContDiffOn ℝ 1 F U)
    (hg : DifferentiableOn ℝ g U)
    (htan : ∀ x ∈ U, F x = 0 → fderiv ℝ F x ≠ 0 →
      ∀ Y : V, fderiv ℝ F x Y = 0 → fderiv ℝ g x Y = 0)
    {p : V} (hpU : p ∈ U) (hpF : F p = 0) (hpreg : fderiv ℝ F p ≠ 0) :
    ∀ᶠ x in 𝓝 p, F x = 0 → g x = g p := by
  let K := (fderiv ℝ F p).ker
  have hFp := (hF p hpU).contDiffAt (hU.mem_nhds hpU)
  obtain ⟨φ, ψ, hφp, hψp, hφ, _, hψ, hlevel, hleft⟩ := exists_level_chart hFp one_ne_zero hpreg
  have hφt : Tendsto φ (𝓝 0) (𝓝 p) := by
    simpa only [hφp] using hφ.continuousAt.tendsto
  have hreg := (hFp.continuousAt_fderiv one_ne_zero).eventually_ne hpreg
  have hderiv : ∀ᶠ k in 𝓝 (0 : K), HasFDerivAt (g ∘ φ) (0 : K →L[ℝ] ℝ) k := by
    filter_upwards [hφ.eventually (by simp), hlevel, eventually_eventually_nhds.mpr hlevel,
      hφt.eventually (hU.mem_nhds hpU), hφt.eventually hreg] with k hk hkF hkn hkU hkr
    have hφk := (hk.differentiableAt one_ne_zero).hasFDerivAt
    have hFk := ((hF _ hkU).contDiffAt (hU.mem_nhds hkU)).differentiableAt one_ne_zero
    have hFcomp := hFk.hasFDerivAt.comp k hφk
    have hz : HasFDerivAt (F ∘ φ) (0 : K →L[ℝ] ℝ) k :=
      (hasFDerivAt_const (F p) k).congr_of_eventuallyEq hkn
    have ht := hFcomp.unique hz
    have hgk := (hg _ hkU).differentiableAt (hU.mem_nhds hkU)
    convert hgk.hasFDerivAt.comp k hφk using 1
    ext v
    exact (htan _ hkU (hkF.trans hpF) hkr _ (DFunLike.congr_fun ht v)).symm
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hderiv
  have hconst : ∀ᶠ k in 𝓝 (0 : K), g (φ k) = g p := by
    filter_upwards [Metric.ball_mem_nhds (0 : K) hr] with k hk
    rw [← hφp]
    exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (0 : K) r).isPreconnected
      (fun y hy => (hball hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hball hy).fderiv) hk (Metric.mem_ball_self hr)
  have hψt : Tendsto ψ (𝓝 p) (𝓝 0) := hψp ▸ hψ.tendsto
  filter_upwards [hleft, hψt.eventually hconst] with x hx hxc hFx
  exact hx (hFx.trans hpF.symm) ▸ hxc

/-- B10.3. On the regular part of the zero set of a continuously differentiable `F` (the points
of an open set `U` with `F = 0` and nonzero derivative), a function differentiable on `U` whose
derivative vanishes along the kernel of the derivative of `F` at every such point is constant on
every preconnected subset. -/
theorem eq_const_on_regular_zero_set
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {U : Set V} (hU : IsOpen U) {F g : V → ℝ} (hF : ContDiffOn ℝ 1 F U)
    (hg : DifferentiableOn ℝ g U)
    (htan : ∀ x ∈ U, F x = 0 → fderiv ℝ F x ≠ 0 →
      ∀ Y : V, fderiv ℝ F x Y = 0 → fderiv ℝ g x Y = 0)
    {S : Set V} (hS : IsPreconnected S)
    (hSZ : ∀ x ∈ S, x ∈ U ∧ F x = 0 ∧ fderiv ℝ F x ≠ 0) :
    ∃ c : ℝ, ∀ x ∈ S, g x = c := by
  obtain rfl | ⟨p, hp⟩ := S.eq_empty_or_nonempty
  · exact ⟨0, by simp⟩
  refine ⟨g p, fun q hq => b10_const_of_eventually_eq hS g ?_ hq hp⟩
  intro x hx
  obtain ⟨hxU, hxF, hxd⟩ := hSZ x hx
  filter_upwards [b10_eventually_eq_on_regular_zero_set hU hF hg htan hxU hxF hxd] with y hy hyS
  exact hy (hSZ y hyS).2.1

open Asymptotics in
private theorem hasFDerivAt_mul_of_eq_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F A : V → ℝ} {F' : V →L[ℝ] ℝ} {p : V}
    (hF : HasFDerivAt F F' p) (hFp : F p = 0) (hA : ContinuousAt A p) :
    HasFDerivAt (fun x => F x * A x) (A p • F') p := by
  have hsmall : (fun x => A x - A p) =o[𝓝 p] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hA)
  have herr : (fun x => F x * (A x - A p)) =o[𝓝 p] fun x => x - p := by
    apply isLittleO_norm_right.1
    simpa [hFp] using hF.isBigO_sub.norm_right.mul_isLittleO hsmall
  apply HasFDerivAt.of_isLittleO
  apply (herr.add (hF.mul_const (A p)).isLittleO).congr_left
  intro x
  simp only [hFp, zero_mul, sub_zero, smul_apply, smul_eq_mul]
  ring

private theorem ratio_tangent_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set V} (hU : IsOpen U) {F : V → ℝ} {β : V → V →L[ℝ] ℝ}
    (hF : ContDiffOn ℝ 2 F U) (hβ : ContDiffOn ℝ 1 β U)
    (hG : ∀ x ∈ U, ∀ X Y : V,
      F x * extDerivOne β x X Y + wedge (β x) (fderiv ℝ F x) X Y = 0)
    {p : V} (hp : p ∈ U) (hz : F p = 0)
    {T Y : V} (hbT : β p T ≠ 0) (hd : fderiv ℝ F p ≠ 0)
    (hY : fderiv ℝ F p Y = 0) :
    fderiv ℝ (fun x ↦ fderiv ℝ F x T / β x T) p Y = 0 := by
  have hFp := hF.contDiffAt (hU.mem_nhds hp)
  have hβp := hβ.contDiffAt (hU.mem_nhds hp)
  have hH : ContDiffAt ℝ 1 (fderiv ℝ F) p := hFp.fderiv_right (by norm_num)
  have hB := (hβp.differentiableAt one_ne_zero).hasFDerivAt
  have hD := (hH.differentiableAt one_ne_zero).hasFDerivAt
  let ev (v : V) := ContinuousLinearMap.apply ℝ ℝ v
  have dβ (v : V) : HasFDerivAt (fun x ↦ β x v) ((ev v).comp (fderiv ℝ β p)) p :=
    (ev v).comp_hasFDerivAt hB
  have dD (v : V) : HasFDerivAt (fun x ↦ fderiv ℝ F x v)
      ((ev v).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
    (ev v).comp_hasFDerivAt hD
  obtain ⟨c, hprop⟩ := (wedge_eq_zero_iff (α := β p) (β := fderiv ℝ F p)
    (fun h => hbT (by simp [h]))).mp (fun A B => by
      simpa only [hz, zero_mul, zero_add] using hG p hp A B)
  have hc : c ≠ 0 := fun h => hd (by simpa [h] using hprop)
  have hβY : β p Y = 0 := by
    rw [hprop] at hY
    exact (mul_eq_zero.mp hY).resolve_left hc
  have hcβ := hβp.continuousAt_fderiv one_ne_zero
  have hext : ContinuousAt (fun x ↦ extDerivOne β x Y T) p :=
    ((hcβ.clm_apply continuousAt_const).clm_apply continuousAt_const).sub
      ((hcβ.clm_apply continuousAt_const).clm_apply continuousAt_const)
  -- At F p = 0, continuity of dβ suffices to differentiate the product.
  have hprod := hasFDerivAt_mul_of_eq_zero
    ((hFp.differentiableAt (by norm_num)).hasFDerivAt) hz hext
  have hsum := hprod.fun_add
    (((dβ Y).fun_mul (dD T)).fun_sub ((dβ T).fun_mul (dD Y)))
  have heq : (fun x ↦ (0 : ℝ)) =ᶠ[𝓝 p]
      (fun x ↦ F x * extDerivOne β x Y T +
        (β x Y * fderiv ℝ F x T - β x T * fderiv ℝ F x Y)) := by
    filter_upwards [hU.mem_nhds hp] with x hx
    exact (hG x hx Y T).symm
  have hdiff := (hsum.congr_of_eventuallyEq heq).unique (hasFDerivAt_const (0 : ℝ) p)
  -- Evaluate the differentiated identity in direction T, then interchange Hessian slots.
  have hcalc := DFunLike.congr_fun hdiff T
  simp [ev, extDerivOne, hY, hβY, smul_eq_mul] at hcalc
  have hsym := (hFp.isSymmSndFDerivAt (by simp)).eq T Y
  have hinv := (hasFDerivAt_inv hbT).comp p (dβ T)
  have hquot := (dD T).fun_mul hinv
  simp only [Function.comp_apply] at hquot
  rw [show (fun x ↦ fderiv ℝ F x T / β x T) =
      (fun x ↦ fderiv ℝ F x T * (β x T)⁻¹) by
    funext x
    exact div_eq_mul_inv _ _, hquot.fderiv]
  simp [ev, smul_eq_mul]
  field_simp [hbT]
  rw [hsym] at hcalc
  linear_combination -hcalc

/-- B10.4. Let `F` be twice and the map `β` into linear forms once continuously differentiable on
an open set `U`, with `F dβ + β ∧ dF = 0` on `U` and `β ≠ 0` at every point of `U` where `F = 0`
and `dF ≠ 0`. Then on every preconnected set of such points `dF = c β` with one number `c`. -/
theorem fderiv_eq_const_smul_on_regular_zero_set
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {U : Set V} (hU : IsOpen U) {F : V → ℝ} {β : V → V →L[ℝ] ℝ}
    (hF : ContDiffOn ℝ 2 F U) (hβ : ContDiffOn ℝ 1 β U)
    (hG : ∀ x ∈ U, ∀ X Y : V,
      F x * extDerivOne β x X Y + wedge (β x) (fderiv ℝ F x) X Y = 0)
    (hβne : ∀ x ∈ U, F x = 0 → fderiv ℝ F x ≠ 0 → β x ≠ 0)
    {S : Set V} (hS : IsPreconnected S)
    (hSZ : ∀ x ∈ S, x ∈ U ∧ F x = 0 ∧ fderiv ℝ F x ≠ 0) :
    ∃ c : ℝ, ∀ x ∈ S, fderiv ℝ F x = c • β x := by
  classical
  have hcoeff (x : V) : ∃ c : ℝ, x ∈ S → fderiv ℝ F x = c • β x := by
    by_cases hx : x ∈ S
    · obtain ⟨hxU, hxF, hxreg⟩ := hSZ x hx
      have hw (Y T : V) : wedge (β x) (fderiv ℝ F x) Y T = 0 := by
        simpa only [hxF, zero_mul, zero_add] using hG x hxU Y T
      obtain ⟨c, hc⟩ := (wedge_eq_zero_iff (hβne x hxU hxF hxreg)).mp hw
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose c hc using hcoeff
  have hloc (p : V) (hp : p ∈ S) : ∀ᶠ x in 𝓝 p, x ∈ S → c x = c p := by
    obtain ⟨hpU, hpF, hpreg⟩ := hSZ p hp
    obtain ⟨T, hT⟩ : ∃ T, β p T ≠ 0 := DFunLike.ne_iff.mp (hβne p hpU hpF hpreg)
    let W := U ∩ {x | β x T ≠ 0}
    have hW : IsOpen W :=
      (hβ.continuousOn.clm_apply continuousOn_const).isOpen_inter_preimage hU
        (isOpen_ne : IsOpen {r : ℝ | r ≠ 0})
    have hpW : p ∈ W := ⟨hpU, hT⟩
    let g := fun x => fderiv ℝ F x T / β x T
    have hg : DifferentiableOn ℝ g W := by
      intro x hx
      have hf' := (hF.contDiffAt (hU.mem_nhds hx.1)).fderiv_right (m := 1) (by norm_num)
      have hb' := hβ.contDiffAt (hU.mem_nhds hx.1)
      simp only [g, div_eq_mul_inv]
      exact (((hf'.differentiableAt one_ne_zero).clm_apply (differentiableAt_const T)).mul
        (((hb'.differentiableAt one_ne_zero).clm_apply (differentiableAt_const T)).inv hx.2)).differentiableWithinAt
    have hlocal := b10_eventually_eq_on_regular_zero_set hW
      ((hF.of_le (by norm_num)).mono Set.inter_subset_left) hg
      (fun x hx hz hd Y hY => ratio_tangent_zero hU hF hβ hG hx.1 hz hx.2 hd hY)
      hpW hpF hpreg
    have agree (x : V) (hx : x ∈ S) (hxW : x ∈ W) : g x = c x := by
      change fderiv ℝ F x T / β x T = c x
      rw [hc x hx]
      exact mul_div_cancel_right₀ _ hxW.2
    filter_upwards [hlocal, hW.mem_nhds hpW] with x hlocalx hxW hx
    exact (agree x hx hxW).symm.trans ((hlocalx (hSZ x hx).2.1).trans (agree p hp hpW))
  by_cases hne : S.Nonempty
  · obtain ⟨p, hp⟩ := hne
    exact ⟨c p, fun x hx => (b10_const_of_eventually_eq hS c hloc hx hp) ▸ hc x hx⟩
  · exact ⟨0, fun x hx => (hne ⟨x, hx⟩).elim⟩

/-- The map into linear forms on `ℝ × E` given by `a (c F(x) dt + β(x))` at `(t, x)`, where `dt`
is the first coordinate and `β(x)` acts on the second. -/
def liftForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a c : ℝ) (F : E → ℝ) (β : E → E →L[ℝ] ℝ) (p : ℝ × E) : ℝ × E →L[ℝ] ℝ :=
  a • ((c * F p.2) • ContinuousLinearMap.fst ℝ ℝ E +
    (β p.2).comp (ContinuousLinearMap.snd ℝ ℝ E))

/-- B10.5. For `a ≠ 0`, `c ≠ 0` and `θ = a (c F dt + β)` on `ℝ × E` (`F`, `β` differentiable on
an open set `U` of `E`), `θ ∧ dθ = 0` at every point of `I × U` (`I` a nonempty set of reals)
exactly when `F dβ + β ∧ dF = 0` and `β ∧ dβ = 0` on `U`. -/
theorem wedge12_liftForm_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {I : Set ℝ} (hI : I.Nonempty) {F : E → ℝ}
    {β : E → E →L[ℝ] ℝ} (hF : DifferentiableOn ℝ F U) (hβ : DifferentiableOn ℝ β U) {a c : ℝ}
    (ha : a ≠ 0) (hc : c ≠ 0) :
    (∀ p ∈ I ×ˢ U, ∀ X Y Z : ℝ × E,
      wedge12 (liftForm a c F β p) (extDerivOne (liftForm a c F β) p) X Y Z = 0) ↔
    ((∀ x ∈ U, ∀ X Y : E,
        F x * extDerivOne β x X Y + wedge (β x) (fderiv ℝ F x) X Y = 0) ∧
      ∀ x ∈ U, ∀ X Y Z : E, wedge12 (β x) (extDerivOne β x) X Y Z = 0) := by
  let K (x : E) (X Y : E) :=
    F x * extDerivOne β x X Y + wedge (β x) (fderiv ℝ F x) X Y
  have expand (p : ℝ × E) (hp : p.2 ∈ U) (X Y Z : ℝ × E) :
      wedge12 (liftForm a c F β p) (extDerivOne (liftForm a c F β) p) X Y Z =
        a ^ 2 * (wedge12 (β p.2) (extDerivOne β p.2) X.2 Y.2 Z.2 +
          c * (X.1 * K p.2 Y.2 Z.2 - Y.1 * K p.2 X.2 Z.2 + Z.1 * K p.2 X.2 Y.2)) := by
    let snd := ContinuousLinearMap.snd ℝ ℝ E
    let fst := ContinuousLinearMap.fst ℝ ℝ E
    let pull := (ContinuousLinearMap.compL ℝ (ℝ × E) E ℝ).flip snd
    have dF := ((hF p.2 hp).differentiableAt (hU.mem_nhds hp)).hasFDerivAt.comp p
      snd.hasFDerivAt
    have dβ := ((hβ p.2 hp).differentiableAt (hU.mem_nhds hp)).hasFDerivAt.comp p
      snd.hasFDerivAt
    have d := ((((dF.const_mul c).smul_const fst).add
      (pull.hasFDerivAt.comp p dβ)).const_smul a).fderiv
    have deriv (v w : ℝ × E) : fderiv ℝ (liftForm a c F β) p v w =
        a * (c * fderiv ℝ F p.2 v.2 * w.1 + fderiv ℝ β p.2 v.2 w.2) := by
      rw [show fderiv ℝ (liftForm a c F β) p = _ from d]
      simp [pull, snd, fst, smul_eq_mul, mul_add]
    simp only [wedge12, extDerivOne, deriv]
    simp [liftForm, K, wedge, extDerivOne, smul_eq_mul]
    ring
  constructor
  · intro hall
    obtain ⟨t, ht⟩ := hI
    constructor
    · intro x hx X Y
      have h := hall (t, x) ⟨ht, hx⟩ (1, 0) (0, X) (0, Y)
      rw [expand _ hx] at h
      simpa [wedge12, extDerivOne, ha, hc, K] using h
    · intro x hx X Y Z
      have h := hall (t, x) ⟨ht, hx⟩ (0, X) (0, Y) (0, Z)
      rw [expand _ hx] at h
      simpa [ha] using h
  · rintro ⟨hmixed, hspace⟩ p hp X Y Z
    rw [expand p hp.2]
    simp [K, hmixed p.2 hp.2, hspace p.2 hp.2]

end MathForCodex1

#print axioms MathForCodex1.wedge_eq_zero_iff
#print axioms MathForCodex1.fderiv_apply_eq_zero_of_eventually_eq_zero_on_levelSet
#print axioms MathForCodex1.eq_const_on_regular_zero_set
#print axioms MathForCodex1.fderiv_eq_const_smul_on_regular_zero_set
#print axioms MathForCodex1.wedge12_liftForm_eq_zero_iff
