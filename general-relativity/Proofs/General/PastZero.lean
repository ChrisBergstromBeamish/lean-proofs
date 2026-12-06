import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The author's setup (HINT, BEYOND 2.1, msg_1283):
"We used frame C to infer what happens at frame A after it crosses".
A supplies the far time, P is on a platform, C labels a family with common energy factor e,
B is the passing body or ray. The constant called C in formulas is the speed.
A3.1 counts each entry once. The source is an arbitrary regional total.
Gate: 3 LEANX theorems replayed, 15 new general theorems, no specific physics proof.
The 18 examples are the requested joint-hypothesis checks; no toy physics calculations.
Requires LAW (T), CLOCKSTEP and BRIDGE. Exports an exterior equivalence, two
clock comparisons, and the continuation obligation. Spatial derivatives are
on the platform moment being compared. Each such moment is arbitrary for fields that do not depend on the moment; for changing fields `slice_derivative` gives the extra term (GAP).
-/
noncomputable section
open Filter Set MeasureTheory
set_option linter.unusedSectionVars false
open scoped Topology InnerProductSpace
namespace PastZero.Round1
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- LEANX, Basic.lean D1. A's positive constants and complete amount. -/
structure Setting where
  G : ℝ
  c : ℝ
  M : ℝ
  hG : 0 < G
  hc : 0 < c
  hM : 0 < M
/-- LEANX, Scale.lean 158. The share in the inner product of the family at a place. -/
noncomputable def fallerF (C : ℝ) (v : E) : ℝ := 1 - ‖v‖ ^ 2 / C ^ 2
/-- LEANX, Scale.lean 162. Platform ruler relative to that inner product. -/
noncomputable def fallerH (C : ℝ) (v ξ : E) : E := ξ + (inner ℝ v ξ / (C ^ 2 * fallerF C v)) • v
/-- LEANX, Scale.lean 165. DERIVED split and ruler factors from C and v alone. -/
theorem faller_split_place {C : ℝ} (hC : C ≠ 0) (v : E) (hF : fallerF C v ≠ 0) :
    (∀ (τ : ℝ) (ξ : E), -(C ^ 2 * τ ^ 2) + ‖ξ - τ • v‖ ^ 2 =
        -(C ^ 2 * fallerF C v * (τ + inner ℝ v ξ / (C ^ 2 * fallerF C v)) ^ 2) +
          inner ℝ ξ (fallerH C v ξ)) ∧
      fallerH C v v = (fallerF C v)⁻¹ • v ∧
      ∀ w : E, inner ℝ v w = 0 → fallerH C v w = w := by
  have hC2 : C ^ 2 ≠ 0 := pow_ne_zero _ hC
  have hD : C ^ 2 - ‖v‖ ^ 2 ≠ 0 := by
    intro h0
    apply hF
    unfold fallerF
    rw [show ‖v‖ ^ 2 = C ^ 2 by linarith, div_self hC2, sub_self]
  have hFe : fallerF C v = (C ^ 2 - ‖v‖ ^ 2) / C ^ 2 := by
    unfold fallerF
    field_simp
  refine ⟨fun τ ξ => ?_, ?_, fun w hw => ?_⟩
  · unfold fallerH
    rw [norm_sub_sq_real, inner_add_right, inner_smul_right, inner_smul_right, norm_smul,
      real_inner_self_eq_norm_sq, real_inner_comm ξ v, Real.norm_eq_abs, mul_pow, sq_abs, hFe]
    field_simp
    ring
  · unfold fallerH
    rw [real_inner_self_eq_norm_sq]
    have hc : (1 : ℝ) + ‖v‖ ^ 2 / (C ^ 2 * fallerF C v) = (fallerF C v)⁻¹ := by
      rw [hFe]
      field_simp
      ring
    rw [← hc, add_smul, one_smul]
  · unfold fallerH
    rw [hw, zero_div, zero_smul, add_zero]
/-- LEANX, Scale.lean 239. DERIVED split on U and criterion for a shared time potential. -/
theorem faller_split {C : ℝ} (hC : C ≠ 0) (U : Set E) (v : E → E)
    (hv : ∀ x ∈ U, ‖v x‖ ^ 2 < C ^ 2) (w : E → ℝ) :
    (∀ x ∈ U, 0 < fallerF C (v x) ∧
      (∀ (τ : ℝ) (ξ : E), -(C ^ 2 * τ ^ 2) + ‖ξ - τ • v x‖ ^ 2 =
        -(C ^ 2 * fallerF C (v x) * (τ + inner ℝ (v x) ξ / (C ^ 2 * fallerF C (v x))) ^ 2) +
          inner ℝ ξ (fallerH C (v x) ξ)) ∧
      fallerH C (v x) (v x) = (fallerF C (v x))⁻¹ • v x ∧
      ∀ u : E, inner ℝ (v x) u = 0 → fallerH C (v x) u = u) ∧
    ((∀ x ∈ U, ∀ t : ℝ, HasFDerivAt (fun p : ℝ × E => p.1 + w p.2)
        (ContinuousLinearMap.fst ℝ ℝ E + ((C ^ 2 * fallerF C (v x))⁻¹ •
          innerSL ℝ (v x)).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, x)) ↔
      ∀ x ∈ U, HasFDerivAt w ((C ^ 2 * fallerF C (v x))⁻¹ • innerSL ℝ (v x)) x) ∧
    ∀ x ∈ U, ‖(C ^ 2 * fallerF C (v x))⁻¹ • v x‖ ^ 2 =
      (1 - fallerF C (v x)) / (C ^ 2 * fallerF C (v x) ^ 2) := by
  have hC2 : 0 < C ^ 2 := by positivity
  have hFpos : ∀ x ∈ U, 0 < fallerF C (v x) := by
    intro x hx
    unfold fallerF
    have := hv x hx
    have : ‖v x‖ ^ 2 / C ^ 2 < 1 := (div_lt_one hC2).mpr this
    linarith
  refine ⟨fun x hx => ⟨hFpos x hx, faller_split_place hC (v x) (hFpos x hx).ne'⟩, ⟨?_, ?_⟩, ?_⟩
  · intro hT x hx
    have h1 := (hT x hx 0).comp x (hasFDerivAt_prodMk_right (0 : ℝ) x)
    have h2 := h1.sub_const (0 : ℝ)
    have e1 : ((fun p : ℝ × E => p.1 + w p.2) ∘ fun y => ((0 : ℝ), y)) = fun y => 0 + w y := by
      funext y
      rfl
    rw [e1] at h2
    have e2 : (fun y => 0 + w y - 0) = w := by
      funext y
      ring
    rw [e2] at h2
    convert h2 using 1
    ext u
    simp
  · intro hw x hx t
    exact (hasFDerivAt_fst).add ((hw x hx).comp (t, x) hasFDerivAt_snd)
  · intro x hx
    have hF := (hFpos x hx).ne'
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    unfold fallerF at hF ⊢
    field_simp
    ring

-- Satisfiability witnesses only. None supplies a premise to a theorem.
example : fallerH (1 : ℝ) (0 : E) 0 = 0 :=
  (faller_split_place one_ne_zero (0 : E) (by simp [fallerF])).2.2 0 (by simp)
example : ∀ x ∈ (univ : Set E), 0 < fallerF 1 (0 : E) :=
  fun x hx => ((faller_split one_ne_zero univ (fun _ : E => (0 : E))
    (by simp) (fun _ => 0)).1 x hx).1

abbrev Cov (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev Ruler (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E ≃L[ℝ] Cov E
def Euclidean [FiniteDimensional ℝ E] : Ruler E :=
  (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv
def share (C : ℝ) (s : Ruler E) (v : E) := 1 - s v v / C^2
def beta (s : E → Ruler E) (v : E → E) (x : E) := s x (v x)
def raiseH (C : ℝ) (s : Ruler E) (v : E) (p : Cov E) :=
  s.symm p - (p v / C^2) • v

/-- DERIVED from BRIDGE C6. Symmetry is the metric hypothesis. The inverse
of the platform ruler on every covector has no inverse power of the share. -/
theorem inverse_ruler {C : ℝ} (hc : C ≠ 0) (s : Ruler E) (v : E)
    (hs : ∀ u z, s u z = s z u) (hn : share C s v ≠ 0) (p : Cov E) :
    s (raiseH C s v p) + (s v (raiseH C s v p) / (C^2 * share C s v)) • s v = p := by
  have h : s v (s.symm p) = p v := by rw [hs, s.apply_symm_apply]
  have hnum : s v v = (1 - share C s v) * C^2 := by
    simp [share, hc]
  ext u
  simp [raiseH, h, smul_eq_mul]
  rw [hnum]
  field_simp [hc, hn]
  ring

example [FiniteDimensional ℝ E] (p : Cov E) :
    Euclidean (raiseH 1 Euclidean (0 : E) p) = p := by simp [raiseH]

/-- The exterior derivative of the velocity covector contracted with the velocity. -/
def curlV (b : E → Cov E) (x v : E) : Cov E :=
  fderiv ℝ b x v - (fderiv ℝ b x).flip v

/-- DERIVED from the local shared time of B2, BRIDGE C6. With b=C² F dw,
the antisymmetric derivative eliminates the Hessian of w. No alignment of v and dF. -/
theorem shared_time_curl {C : ℝ} (F w : E → ℝ) (b : E → Cov E) (x : E)
    (hd : DifferentiableAt ℝ F x) (hw : ContDiffAt ℝ 2 w x)
    (ht : b =ᶠ[𝓝 x] fun y => (C^2 * F y) • fderiv ℝ w y) (u z : E) :
    F x * (curlV b x u z) =
      fderiv ℝ F x u * b x z - fderiv ℝ F x z * b x u := by
  have hw' := (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd' := ((hd.hasFDerivAt.const_mul (C^2)).smul hw'.hasFDerivAt).fderiv
  have hsym := (hw.isSymmSndFDerivAt (by norm_num)).eq u z
  have heq : fderiv ℝ b x = _ := ht.fderiv_eq.trans hd'
  rw [curlV, heq, ht.self_of_nhds]
  simp [ContinuousLinearMap.flip_apply, smul_eq_mul] at hsym ⊢
  rw [hsym]
  ring

example (u z : E) : (1 : ℝ) * curlV (fun _ => 0) 0 u z = 0 := by
  simpa using shared_time_curl (C := 1) (fun _ : E => 1) (fun _ => 0)
    (fun _ => 0) 0 (by fun_prop) (by fun_prop) (by simp) u z

/-- Algebraic rearrangement: with the share not zero, the conclusion is equivalent to `ht`. The shared time enters only through `ht`, which `shared_time_curl` supplies in `exterior_iff`. -/
theorem flux_cancel {C : ℝ} (hc : C ≠ 0) (s : Ruler E) (v : E)
    (p k : Cov E) (hn : share C s v ≠ 0)
    (ht : ∀ z, share C s v * k z = p v * s v z - p z * s v v) :
    (share C s v)⁻¹ • raiseH C s v p = s.symm (p - (C^2)⁻¹ • k) := by
  apply s.injective
  ext z
  simp [raiseH, smul_eq_mul]
  have t := ht z
  have hnum : s v v = (1 - share C s v) * C^2 := by simp [share, hc]
  rw [hnum] at t
  field_simp [hn, hc]
  linear_combination t

example [FiniteDimensional ℝ E] (p : Cov E) :
    (share 1 Euclidean (0 : E))⁻¹ • raiseH 1 Euclidean 0 p = Euclidean.symm (p - (1:ℝ) • 0) := by
  simp [share, raiseH]

section Regional
variable [FiniteDimensional ℝ E]
def J (s : Ruler E) : ℝ :=
  Real.sqrt (LinearMap.det (s.trans (Euclidean (E := E)).symm).toLinearEquiv.toLinearMap)
def div (X : E → E) (x : E) := LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap
variable [MeasurableSpace E] [BorelSpace E]
def Regions (U : Set E) (P : Set E → Prop) :=
  ∀ B, B ⊆ U → Bornology.IsBounded B → MeasurableSet B → P B

/-- Flux in family units with the common factor e absorbed into the source N=M_A/e. -/
def Q (C : ℝ) (s : E → Ruler E) (v : E → E) (x : E) : E :=
  (s x).symm (fderiv ℝ (fun y => share C (s y) (v y)) x -
    (C^2)⁻¹ • curlV (beta s v) x (v x))

set_option backward.isDefEq.respectTransparency false in
/-- DERIVED regularity of the reduced flux at any share, from two ruler and
velocity derivatives. The inverse-ruler differentiability is ordinary inversion
on nonsingular forms. No clock rate or lower bound on |F| occurs. -/
theorem regular_flux (C : ℝ) (s : E → Ruler E) (v : E → E) (x : E)
    (hs : ContDiffAt ℝ 2 (fun y => (s y : E →L[ℝ] Cov E)) x)
    (hv : ContDiffAt ℝ 2 v x) : ContDiffAt ℝ 1 (Q C s v) x := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hi : ContDiffAt ℝ 1 (fun y => ((s y).symm : Cov E →L[ℝ] E)) x := by
    simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using
      (contDiffAt_map_inverse (s x)).comp x (hs.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num))
  have hb : ContDiffAt ℝ 2 (beta s v) x := hs.clm_apply hv
  have hF : ContDiffAt ℝ 2 (fun y => share C (s y) (v y)) x :=
    contDiffAt_const.sub ((hb.clm_apply hv).div_const _)
  have hD := hb.fderiv_right (m := 1) (by norm_num)
  have smoothSwap : ContDiff ℝ 1 (fun A : E →L[ℝ] Cov E => A.flip) := by
    let L := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv
    exact ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := E →L[ℝ] Cov E)
      (F := E →L[ℝ] Cov E) (n := 1) L
  have hflip := smoothSwap.contDiffAt.comp x hD
  have hv' := hv.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  exact hi.clm_apply ((hF.fderiv_right (m := 1) (by norm_num)).sub
    (((hD.clm_apply hv').sub (hflip.clm_apply hv')).const_smul _))

example (C : ℝ) (v x : E) :
    ContDiffAt ℝ 1 (Q C (fun _ => Euclidean) (fun _ => v)) x :=
  regular_flux C _ _ _ contDiffAt_const contDiffAt_const

def currentTotals (C G : ℝ) (U : Set E) (X : E → E) (N : Set E → ℝ) : Prop :=
  (∀ x ∈ U, DifferentiableAt ℝ X x) ∧ Regions U fun B => IntegrableOn (div X) B ∧
    C^2 * (∫ x in B, div X x) = 4 * Real.pi * G * N B

/-- LAW Step 6. Source N is a regional total. The coefficient is an ordinary
real for positive definite rulers of class C², for any sign of the share. -/
def familyTotals (C G : ℝ) (U : Set E) (s : E → Ruler E) (v : E → E)
    (N : Set E → ℝ) : Prop :=
  currentTotals C G U (fun y => (J (s y) / 2) • Q C s v y) N

/-- DERIVED from the clock share f=e√F and LAW's inverse-ruler gradient.
This chain rule computes the holding vector and the regional density current independently. -/
theorem clock_and_current {C e : ℝ} (he : 0 < e) (F : E → ℝ) (s : Ruler E)
    (v x q : E) (hd : DifferentiableAt ℝ F x) (hp : 0 < F x)
    (hq : (F x)⁻¹ • raiseH C s v (fderiv ℝ F x) = q) (j : ℝ) :
    let f := fun y => e * Real.sqrt (F y)
    let g := raiseH C s v (fderiv ℝ f x)
    (C^2 / f x) • g = (C^2 / 2) • q ∧
      (j / Real.sqrt (F x)) • g = e • ((j / 2) • q) := by
  dsimp only
  have hr := Real.sqrt_pos.mpr hp
  have hr2 := Real.sq_sqrt hp.le
  have df := ((hd.hasFDerivAt.sqrt hp.ne').const_mul e).fderiv
  rw [df, ← hq]
  simp only [raiseH, map_smul, smul_apply,
    smul_eq_mul, smul_sub, smul_smul]
  constructor <;> congr 1 <;> congr 1 <;> field_simp <;> grind

example (x : E) (j : ℝ) :
    (j / Real.sqrt 1) • raiseH 1 Euclidean (0:E)
      (fderiv ℝ (fun _ : E => (1:ℝ) * Real.sqrt 1) x) = (1:ℝ) • ((j/2) • (0:E)) :=
  (clock_and_current (C := 1) (e := 1) one_pos (fun _ : E => 1)
    Euclidean 0 x 0 (by fun_prop) one_pos (by simp [raiseH]) j).2


/-- LAW steps 1, 6, in units of the family's reference (e>0). Here l=f/e,
N(B)=M_A(B)/e, and the independently read holding vector is a. -/
def platformLaw (C G : ℝ) (U : Set E) (l : E → ℝ) (s : E → Ruler E)
    (v a : E → E) (N : Set E → ℝ) : Prop :=
  let g := fun x => raiseH C (s x) (v x) (fderiv ℝ l x)
  let X := fun x => (J (s x) / l x) • g x
  (∀ x ∈ U, a x = (C^2 / l x) • g x) ∧
    currentTotals C G U X N

/-- DERIVED exterior equivalence. U open, hd and hw are calculus domains.
hp is the platform domain. `ht` is HZ on U (BEYOND 2.2: on the side of the platforms, the class of Document 6, 3.4 (ii), no term joining the time and a place), with one single-valued w on U (zero periods). It holds by construction for a family built from such a description by B2's split. σ and V are functions of the place only: an arrangement that changes in time is not covered (the reply's own GAP, `slice_derivative`). The conclusion transports both the independently measured
clock step and LAW (T) for every bounded region, in both directions. -/
theorem exterior_iff {C G : ℝ} (hc : C ≠ 0) (U : Set E) (ho : IsOpen U)
    (s : E → Ruler E) (v a : E → E) (N : Set E → ℝ) (w : E → ℝ)
    (hp : ∀ x ∈ U, 0 < share C (s x) (v x))
    (hd : ∀ x ∈ U, DifferentiableAt ℝ (fun y => share C (s y) (v y)) x)
    (hw : ∀ x ∈ U, ContDiffAt ℝ 2 w x)
    (ht : ∀ x ∈ U, beta s v x = (C^2 * share C (s x) (v x)) • fderiv ℝ w x) :
    platformLaw C G U (fun x => Real.sqrt (share C (s x) (v x))) s v a N ↔
      (∀ x ∈ U, a x = (C^2 / 2) • Q C s v x) ∧ familyTotals C G U s v N := by
  let F := fun x => share C (s x) (v x)
  let g := fun x => raiseH C (s x) (v x) (fderiv ℝ (fun y => Real.sqrt (F y)) x)
  let X := fun x => (J (s x) / Real.sqrt (F x)) • g x
  let Y := fun x => (J (s x) / 2) • Q C s v x
  have h (x) (hx : x ∈ U) :
      (C^2 / Real.sqrt (F x)) • g x = (C^2 / 2) • Q C s v x ∧ X x = Y x := by
    have ht' := (ho.eventually_mem hx).mono (fun y hy => ht y hy)
    have hq := flux_cancel hc (s x) (v x) (fderiv ℝ F x)
      (curlV (beta s v) x (v x)) (hp x hx).ne'
      (shared_time_curl F w (beta s v) x (hd x hx) (hw x hx) ht' (v x))
    simpa [g, X, Y, Q, F] using clock_and_current (C := C) (e := 1) one_pos
      F (s x) (v x) x (Q C s v x) (hd x hx) (hp x hx) hq (J (s x))
  have hdiv : EqOn (div X) (div Y) U := by
    intro x hx
    have hg : X =ᶠ[𝓝 x] Y := (ho.eventually_mem hx).mono fun y hy => (h y hy).2
    simp only [div, hg.fderiv_eq]
  change ((∀ x ∈ U, a x = _) ∧ currentTotals C G U X N) ↔
    ((∀ x ∈ U, a x = _) ∧ currentTotals C G U Y N)
  apply and_congr
  · exact forall_congr' fun x => forall_congr' fun hx => by rw [(h x hx).1]
  · apply and_congr
    · apply forall_congr'
      intro x
      apply forall_congr'
      intro hx
      have eq : X =ᶠ[𝓝 x] Y := (ho.eventually_mem hx).mono fun y hy => (h y hy).2
      exact eq.differentiableAt_iff
    unfold Regions
    apply forall_congr'
    intro B
    apply forall_congr'
    intro hB
    apply forall_congr'
    intro _
    apply forall_congr'
    intro hm
    have eqB := hdiv.mono hB
    exact and_congr (integrableOn_congr_fun eqB hm)
      (by rw [show (∫ x in B, div X x) = ∫ x in B, div Y x from setIntegral_congr_fun hm eqB])

-- Flat rulers, zero velocity, constant shared time offset, zero regional totals.
example (C G : ℝ) (hc : C ≠ 0) : familyTotals C G (univ : Set E)
    (fun _ => Euclidean) (fun _ => 0) (fun _ => 0) := by
  have h := exterior_iff hc (G := G) (univ : Set E) isOpen_univ (fun _ => Euclidean)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (by simp [share])
    (by simp [share]) (by fun_prop) (by simp [beta])
  have hz : div (fun _ : E => (0 : E)) = fun _ => 0 := by ext x; simp [div]
  exact (h.mp (by simp [platformLaw, currentTotals, raiseH, Regions, share, hz])).2

open Matrix in
/-- DERIVED volume coefficient of BRIDGE C6. Coordinates in any finite basis.
Factoring the update gives det h = det σ / F, including all transverse rulers. -/
theorem ruler_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (v : ι → ℝ) {C F : ℝ} (hc : C ≠ 0) (hn : F ≠ 0)
    (hf : F = 1 - ((S *ᵥ v) ⬝ᵥ v) / C^2) :
    (S + (1 / (C^2 * F)) • vecMulVec (S *ᵥ v) (S *ᵥ v)).det = S.det / F := by
  let k := 1 / (C^2 * F)
  have fac : S + k • vecMulVec (S *ᵥ v) (S *ᵥ v) =
      S * (1 + vecMulVec v (k • (S *ᵥ v))) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec, Matrix.vecMulVec_smul]
  have hq : ((S *ᵥ v) ⬝ᵥ v) = (1-F)*C^2 := by
    apply (div_eq_iff (pow_ne_zero 2 hc)).mp
    linarith
  rw [fac, det_mul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
    smul_dotProduct, smul_eq_mul, hq]
  dsimp [k]
  field_simp
  ring

open Matrix in
example {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    (S + (1 / ((1:ℝ)^2 * 1)) • vecMulVec (S *ᵥ 0) (S *ᵥ 0)).det = S.det / 1 :=
  ruler_det S 0 one_ne_zero one_ne_zero (by simp)

/-- DERIVED chain rule on a platform moment t_s, where T=t_s-w(x) (T4.1).
It exhibits the time derivative omitted by replacing a platform moment by a T slice. -/
theorem slice_derivative {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (H : ℝ × E → Y) (w : E → ℝ) (b : Cov E) (t C F : ℝ) (x z : E)
    (hh : DifferentiableAt ℝ H (t - w x, x))
    (hw : HasFDerivAt w ((C^2 * F)⁻¹ • b) x) :
    fderiv ℝ (fun y => H (t - w y, y)) x z =
      fderiv ℝ H (t - w x, x) (-(b z / (C^2 * F)), z) := by
  have hg := ((hasFDerivAt_const t x).sub hw).prodMk (hasFDerivAt_id x)
  have he := hh.hasFDerivAt.comp (f := fun y => (t - w y, y)) x hg
  change fderiv ℝ (H ∘ fun y => (t - w y, y)) x z = _
  rw [he.fderiv]
  simp [div_eq_inv_mul]

example (t : ℝ) (x z : E) : fderiv ℝ (fun y : E => (t - 0, y).1) x z =
    fderiv ℝ (fun p : ℝ × E => p.1) (t - 0, x) (-(0 / (1^2 * 1)), z) :=
  slice_derivative (fun p => p.1) (fun _ => 0) 0 t 1 1 x z (by fun_prop) (by simpa using hasFDerivAt_const (0:ℝ) x)

/-- Mathematics: both sides of K = G·N divided by a positive number. Which weight belongs to the source is not in it. -/
theorem regional_amounts (K G N F : ℝ) (hp : 0 < F) :
    ((K = G*N) ↔ K / Real.sqrt F = G * (N / Real.sqrt F)) ∧
    ((K = G*N) ↔ K / F = G * (N / F)) := by
  have hs := (Real.sqrt_pos.mpr hp).ne'
  constructor <;> constructor <;> intro h <;> field_simp [hp.ne', hs] at * <;> linarith

example (G N : ℝ) : ((G*N = G*N) ↔ G*N / 1 = G * (N/1)) :=
  (regional_amounts (G*N) G N 1 one_pos).2
end Regional

/-- LEANX, FromConservation.lean 110, used by M-4. -/
noncomputable def gam (κ w : ℝ) : ℝ := 1 / Real.sqrt (1 - κ * w ^ 2)
/-- LEANX, Motion.lean 527. Energy factor in the local comparison. -/
noncomputable def energyFactor (C : ℝ) (u : E) : ℝ := gam (1 / C ^ 2) ‖u‖
/-- LEANX, CausalBoundary.lean 138. Length of the amount. -/
noncomputable def lengthOf (S : Setting) (m : ℝ) : ℝ := 2 * S.G * m / S.c ^ 2
/-- LEANX, Scale.lean 366. Work integral in M-4. -/
noncomputable def fdrIntegral (C : ℝ) (f : E → ℝ) (g : E → E →L[ℝ] ℝ) (x x' : ℝ → E)
    (a b : ℝ) : ℝ :=
  ∫ s in a..b, g (x s) (x' s) / (C ^ 2 * f (x s))
/-- LEANX, Scale.lean 371. Ratio of platform rates. -/
noncomputable def bridgeFactor (f : E → ℝ) (P Q : E) : ℝ := f P / f Q
/-- LEANX, Motion.lean 592 (M-4). DERIVED on A3.1–3 and the local SR IMPORT.
The conjuncts compute the clock, amount, rulers and integral from the platform measurements.
hfx/hu are the platform domain; hmx is A3.3 (UNTRACED as a three-object law).
In the path clause the clock derivative is DERIVED (CLOCKSTEP), the closed-system
and probe derivative premises are A3.1/2 in the still class (BRIDGE D1).
Path, positivity, continuity and neighborhood conditions are calculus hypotheses. -/
theorem moving_observer_reads (S : Setting) (fx mx : ℝ) (hfx : 0 < fx) (hmx : fx * mx = S.M)
    (u : E) (hu : ‖u‖ ^ 2 < S.c ^ 2) :
    1 ≤ energyFactor S.c u ∧ energyFactor S.c u ^ 2 * fallerF S.c u = 1 ∧
      (∀ τ : ℝ, energyFactor S.c u * (τ - 1 / S.c ^ 2 * ‖u‖ * (‖u‖ * τ)) =
        τ / energyFactor S.c u) ∧
      0 < fx / energyFactor S.c u ∧ fx / energyFactor S.c u ≤ fx ∧
      (∀ mP : ℝ, fx / energyFactor S.c u * mP = S.M →
        mP = energyFactor S.c u * mx ∧ lengthOf S mP = energyFactor S.c u * lengthOf S mx) ∧
      (∀ (τ : ℝ) (ξ : E), -(S.c ^ 2 * τ ^ 2) + ‖ξ + τ • u‖ ^ 2 =
        -(S.c ^ 2 * fallerF S.c u * (τ - inner ℝ u ξ / (S.c ^ 2 * fallerF S.c u)) ^ 2) +
          inner ℝ ξ (fallerH S.c u ξ)) ∧
      fallerF S.c (-u) = fallerF S.c u ∧ (∀ ξ : E, fallerH S.c (-u) ξ = fallerH S.c u ξ) ∧
      fallerH S.c u u = energyFactor S.c u ^ 2 • u ∧
      (∀ w : E, inner ℝ u w = 0 → fallerH S.c u w = w) ∧
      (u = 0 ↔ fx / energyFactor S.c u = fx) ∧
      ∀ (f₀ : E → ℝ) (g : E → E →L[ℝ] ℝ) (y y' : ℝ → E) (a b : ℝ) (I : Set ℝ)
        (γ₀ : ℝ → ℝ) (M : ℝ → ℝ → ℝ),
        (∀ s ∈ Set.uIcc a b, HasDerivAt y (y' s) s) →
        (∀ s ∈ Set.uIcc a b, HasFDerivAt f₀ ((1 / S.c ^ 2) • g (y s)) (y s)) →
        (∀ s ∈ Set.uIcc a b, 0 < f₀ (y s)) →
        ContinuousOn (fun s => g (y s) (y' s) / (S.c ^ 2 * f₀ (y s))) (Set.uIcc a b) →
        (∀ s ∈ Set.uIcc a b, I ∈ 𝓝 s) →
        f₀ (y b) = fx → γ₀ a = 1 →
        (∀ t ∈ I, ∀ μ : ℝ, M t μ = M a μ) →
        (∀ t ∈ I, HasDerivAt (M t) (γ₀ t * f₀ (y t)) 0) →
        γ₀ b ^ 2 * (1 - ‖u‖ ^ 2 / S.c ^ 2) = 1 →
        energyFactor S.c u = bridgeFactor f₀ (y a) (y b) ∧
          energyFactor S.c u = Real.exp (-fdrIntegral S.c f₀ g y y' a b) ∧
          fx / energyFactor S.c u = fx ^ 2 / f₀ (y a) := by
  have gam_pos {κ w : ℝ} (hw : κ * w ^ 2 < 1) : 0 < gam κ w := by
    unfold gam
    have : 0 < Real.sqrt (1 - κ * w ^ 2) := Real.sqrt_pos.2 (by linarith)
    exact div_pos one_pos this
  have gam_sq {κ w : ℝ} (hw : κ * w ^ 2 < 1) : gam κ w ^ 2 * (1 - κ * w ^ 2) = 1 := by
    unfold gam
    have h0 : 0 < 1 - κ * w ^ 2 := by linarith
    have hs : Real.sqrt (1 - κ * w ^ 2) ^ 2 = 1 - κ * w ^ 2 := Real.sq_sqrt h0.le
    rw [div_pow, hs, one_pow, div_mul_cancel₀ _ h0.ne']
  have gam_zero (κ : ℝ) : gam κ 0 = 1 := by
    simp [gam]
  have moving_clock (A κ v t : ℝ) (hsq : A ^ 2 * (1 - κ * v ^ 2) = 1) :
      A * (t - κ * v * (v * t)) = t / A := by
    have hA : A ≠ 0 := by
      rintro rfl
      norm_num at hsq
    rw [eq_div_iff hA]
    linear_combination t * hsq
  have energyFactor_facts {C : ℝ} (hC : C ≠ 0) (u : E) (hu : ‖u‖ ^ 2 < C ^ 2) :
      1 / C ^ 2 * ‖u‖ ^ 2 < 1 ∧ 0 < energyFactor C u ∧
        energyFactor C u ^ 2 * fallerF C u = 1 ∧ 1 ≤ energyFactor C u := by
    have hC2 : 0 < C ^ 2 := by positivity
    have hk : 1 / C ^ 2 * ‖u‖ ^ 2 < 1 := by
      rw [one_div_mul_eq_div, div_lt_one hC2]
      exact hu
    have hsq := gam_sq hk
    have hF : fallerF C u = 1 - 1 / C ^ 2 * ‖u‖ ^ 2 := by
      unfold fallerF
      ring
    refine ⟨hk, gam_pos hk, by rw [hF]; exact hsq, ?_⟩
    unfold energyFactor gam
    have h0 : 0 < 1 - 1 / C ^ 2 * ‖u‖ ^ 2 := by linarith
    have hs : Real.sqrt (1 - 1 / C ^ 2 * ‖u‖ ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]
      have : 0 ≤ 1 / C ^ 2 * ‖u‖ ^ 2 := by positivity
      linarith
    rw [le_div_iff₀ (Real.sqrt_pos.2 h0), one_mul]
    exact hs
  have hc := S.hc
  have hC : S.c ≠ 0 := hc.ne'
  obtain ⟨hk, hγpos, hγF, hγ1⟩ := energyFactor_facts hC u hu
  set γ := energyFactor S.c u with hγdef
  have hFne : fallerF S.c u ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hγF
    exact zero_ne_one hγF
  have hγsq : γ ^ 2 * (1 - 1 / S.c ^ 2 * ‖u‖ ^ 2) = 1 := gam_sq hk
  have hFn : fallerF S.c (-u) = fallerF S.c u := by
    unfold fallerF
    rw [norm_neg]
  have hHn : ∀ ξ : E, fallerH S.c (-u) ξ = fallerH S.c u ξ := by
    intro ξ
    unfold fallerH
    rw [hFn, inner_neg_left, neg_div, neg_smul, smul_neg, neg_neg]
  obtain ⟨hsplitn, -, -⟩ := faller_split_place hC (-u) (by rw [hFn]; exact hFne)
  have hsplit : ∀ (τ : ℝ) (ξ : E), -(S.c ^ 2 * τ ^ 2) + ‖ξ + τ • u‖ ^ 2 =
      -(S.c ^ 2 * fallerF S.c u * (τ - inner ℝ u ξ / (S.c ^ 2 * fallerF S.c u)) ^ 2) +
        inner ℝ ξ (fallerH S.c u ξ) := by
    intro τ ξ
    have e := hsplitn τ ξ
    rw [hFn, hHn, inner_neg_left, smul_neg, sub_neg_eq_add, neg_div, ← sub_eq_add_neg] at e
    exact e
  obtain ⟨-, halong, hacross⟩ := faller_split_place hC u hFne
  have hfP : 0 < fx / γ := div_pos hfx hγpos
  refine ⟨hγ1, hγF, fun τ => moving_clock γ (1 / S.c ^ 2) ‖u‖ τ hγsq, hfP, ?_, ?_, hsplit, hFn,
    hHn, ?_, hacross, ?_, ?_⟩
  · exact div_le_self hfx.le hγ1
  · intro mP hmP
    have e : fx / γ * mP = fx / γ * (γ * mx) := by
      rw [hmP, ← hmx]
      field_simp [hγpos.ne']
    have hm := mul_left_cancel₀ hfP.ne' e
    refine ⟨hm, ?_⟩
    rw [hm]
    unfold lengthOf
    ring
  · rw [halong]
    congr 1
    rw [← mul_eq_one_iff_inv_eq₀ hFne]
    rw [mul_comm]
    exact hγF
  · constructor
    · intro h0
      have : γ = 1 := by
        rw [hγdef]
        unfold energyFactor
        rw [h0, norm_zero, gam_zero]
      rw [this, div_one]
    · intro h1
      have hγe : γ = 1 := by
        have := (div_eq_iff hγpos.ne').mp h1
        nlinarith
      rw [hγe, one_pow, one_mul] at hγsq
      have hc2 : 1 / S.c ^ 2 ≠ 0 := by positivity
      have hn : ‖u‖ ^ 2 = 0 := by
        have : 1 / S.c ^ 2 * ‖u‖ ^ 2 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hc2
      rwa [sq_eq_zero_iff, norm_eq_zero] at hn
  · intro f₀ g y y' a b I γ₀ M hy hstep hpos hkc hI hfb hγ0 hcons hentry hγv
    have ha := hpos a Set.left_mem_uIcc
    have hb := hpos b Set.right_mem_uIcc
    have haI := mem_of_mem_nhds (hI a Set.left_mem_uIcc)
    have hbI := mem_of_mem_nhds (hI b Set.right_mem_uIcc)
    have hentryB := hentry b hbI
    rw [show M b = M a from funext (hcons b hbI)] at hentryB
    have he := hentryB.unique (hentry a haI)
    rw [hγ0, one_mul] at he
    have hbridge : γ₀ b = bridgeFactor f₀ (y a) (y b) := (eq_div_iff hb.ne').mpr he
    rw [hbridge] at hγv
    have hsq : γ ^ 2 = (bridgeFactor f₀ (y a) (y b)) ^ 2 :=
      mul_right_cancel₀ hFne (hγF.trans hγv.symm)
    have hΓ : γ = bridgeFactor f₀ (y a) (y b) :=
      (pow_left_inj₀ hγpos.le (div_pos ha hb).le two_ne_zero).mp hsq
    have hd : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun t => Real.log (f₀ (y t)))
        (g (y s) (y' s) / (S.c ^ 2 * f₀ (y s))) s := by
      intro s hs
      have h := (hstep s hs).comp_hasDerivAt s (hy s hs)
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h
      exact (h.log (hpos s hs).ne').congr_deriv (by simp only [Function.comp_apply]; ring)
    refine ⟨hΓ, hΓ.trans ?_, ?_⟩
    · rw [bridgeFactor, fdrIntegral, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hkc.intervalIntegrable,
        neg_sub, Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
    · rw [hΓ]
      unfold bridgeFactor
      rw [hfb]
      field_simp [ha.ne', hfx.ne']

example (S : Setting) : 1 ≤ energyFactor S.c (0 : E) :=
  (moving_observer_reads S 1 S.M one_pos (one_mul _) (0 : E)
    (by simpa using sq_pos_of_pos S.hc)).1

def properStep (C : ℝ) (s : E → E → ℝ) (v dx : E) (dT : ℝ) : ℝ :=
  Real.sqrt ((C^2 * dT^2 - s (dx - dT • v) (dx - dT • v)) / C^2)

/-- DERIVED from the family line element, BRIDGE F2/F3. Evaluating it on a
member's tangent gives its own clock and inverts a balance in its reference units. -/
theorem native_clock {C : ℝ} (hc : C ≠ 0) (s : Ruler E) (v : E) (N m : ℝ) :
    (∀ t : ℝ, 0 ≤ t → properStep C (fun u z => s u z) v (t • v) t = t) ∧
    (properStep C (fun u z => s u z) v v 1 * m = N ↔ m = N) := by
  constructor
  · intro t ht
    simp [properStep, hc, Real.sqrt_sq ht]
  · simp [properStep, hc]

example [FiniteDimensional ℝ E] (v : E) : properStep 1 (fun u z => Euclidean u z) v v 1 = 1 := by
  simpa using (native_clock one_ne_zero Euclidean v 1 1).1 1 zero_le_one

/-- DERIVED from M-4, B2 and BRIDGE F2. The first balance uses A's time
along the path. The second uses the unit proper-time step of the family.
N is the total expressed in the family reference units. Giving N the role
of the entire amount measured on that slicing is UNTRACED (NU-8). -/
theorem two_readings (S : Setting) (u : E) (hu : ‖u‖^2 < S.c^2)
    (f : ℝ) (hf : 0 < f) :
    let γ := energyFactor S.c u
    let e := γ * f
    let F := fallerF S.c u
    let N := S.M / e
    f / γ = e * F ∧
    (∀ m : ℝ, (f / γ * m = S.M ↔ m = N / F)) ∧
    (∀ m : ℝ, ((1:ℝ) * m = N ↔ m = N)) ∧
    (∀ dT : ℝ, dT + inner ℝ u (dT • u) / (S.c^2 * F) = dT / F) := by
  have h := moving_observer_reads S f (S.M / f) hf (by field_simp) u hu
  have hg := h.1
  have hF := h.2.1
  have hg0 : energyFactor S.c u ≠ 0 := by linarith
  have hF0 : fallerF S.c u ≠ 0 := by intro h0; simp [h0] at hF
  dsimp only
  have rate : f / energyFactor S.c u = energyFactor S.c u * f * fallerF S.c u := by
    apply (div_eq_iff hg0).2
    linear_combination -f * hF
  refine ⟨rate, fun m => ?_, by simp, fun dT => ?_⟩
  · rw [rate, eq_div_iff hF0, eq_div_iff (mul_ne_zero hg0 hf.ne')]
    constructor <;> intro h <;> linarith only [h]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have hc := S.hc.ne'
    have hn : ‖u‖^2 = (1 - fallerF S.c u) * S.c^2 := by simp [fallerF, hc]
    rw [hn]
    field_simp
    ring

example (S : Setting) : (1:ℝ) / energyFactor S.c (0:E) =
    (energyFactor S.c (0:E) * 1) * fallerF S.c (0:E) :=
  (two_readings S (0:E) (by simpa using sq_pos_of_pos S.hc) 1 one_pos).1

/-- DERIVED limit for a fixed positive complete total in the family reference
units. At negative share the signed quotient exists algebraically. -/
theorem reading_limits (N : ℝ) (hn : 0 < N) :
    Tendsto (fun F : ℝ => N / F) (𝓝[>] 0) atTop ∧
    Tendsto (fun _ : ℝ => N) (𝓝[>] 0) (𝓝 N) ∧
    (∀ F : ℝ, F < 0 → N / F < 0) ∧ (¬ ∃ m : ℝ, 0 * m = N) ∧
    (∀ F γ : ℝ, F ≤ 0 → γ^2 * F ≠ 1) := by
  refine ⟨?_, tendsto_const_nhds, fun _ h => div_neg_of_pos_of_neg hn h, by simp [hn.ne],
    fun F γ h => ne_of_lt (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg γ) h) zero_lt_one)⟩
  simpa only [div_eq_mul_inv] using
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hn

example : Tendsto (fun F : ℝ => 1 / F) (𝓝[>] 0) atTop := (reading_limits 1 one_pos).1

/-- DERIVED boundary positivity of any candidate from its continuous traces
and a uniform lower bound. NU-1/8 supplies neither estimate in general. -/
theorem boundary_positive {U : Set E} {x : E} (hx : x ∈ closure U)
    (B : E → E → E → ℝ) (hB : ∀ v, ContinuousWithinAt (fun y => B y v v) U x)
    {c : ℝ} (hc : 0 < c)
    (hbound : ∀ᶠ y in 𝓝[U] x, ∀ v, c * ‖v‖^2 ≤ B y v v) :
    ∀ v, v ≠ 0 → 0 < B x v v := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  intro v hv
  exact lt_of_lt_of_le (mul_pos hc (pow_pos (norm_pos_iff.mpr hv) 2))
    (ge_of_tendsto (hB v) (hbound.mono fun _ hy => hy v))

example (x : E) : ∀ v : E, v ≠ 0 → 0 < inner ℝ v v :=
  boundary_positive (U := univ) (x := x) (by simp) (fun _ u v => inner ℝ u v)
    (fun _ => continuousWithinAt_const) (c := 1) one_pos
    (Eventually.of_forall fun _ v => by simp)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- DERIVED obstruction from the regional equation. A stationary continuation
forces every regional source total in its units to be independent of T. -/
theorem stationary_source {C G : ℝ} (hg : G ≠ 0) (D : Set E) (s : E → Ruler E)
    (v : E → E) (N : ℝ → Set E → ℝ) (h : ∀ t, familyTotals C G D s v (N t))
    (t u : ℝ) : Regions D (fun B => N t B = N u B) := by
  intro B hb hbd hm
  have ht := (h t |>.2 B hb hbd hm).2
  have hu := (h u |>.2 B hb hbd hm).2
  exact mul_left_cancel₀ (by positivity : 4 * Real.pi * G ≠ 0) (ht.symm.trans hu)

example (C : ℝ) : ∀ _t : ℝ, familyTotals C 1 (univ : Set E) (fun _ => Euclidean)
    (fun _ => 0) (fun _ => 0) := by
  have hz : div (fun _ : E => (0 : E)) = fun _ => 0 := by ext x; simp [div]
  simp [familyTotals, currentTotals, Regions, hz, Q, share, curlV]

/-- DERIVED at an approached zero from the actual exterior density equation
and continuous one-sided traces. Applies to any boundary point, with no sign
convention, whenever the two traces exist. -/
theorem boundary_law {U : Set E} {z : E} (hz : z ∈ closure U)
    (K n : E → ℝ) (hk : ContinuousWithinAt K U z) (hn : ContinuousWithinAt n U z)
    (heq : EqOn K n U) : K z = n z := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hz
  exact tendsto_nhds_unique_of_eventuallyEq hk hn
    (Filter.mem_of_superset self_mem_nhdsWithin fun _ hx => heq hx)

example (z : E) (k : ℝ) : (fun _ : E => k) z = k :=
  boundary_law (U := univ) (z := z) (by simp) _ (fun _ => k)
    continuousWithinAt_const continuousWithinAt_const (fun _ _ => rfl)

/-- The exact PDE existence question at an approached zero z. A single s,v
on connected D implements independence of T. Matching uses all exterior data.
An observer interpretation of its integral curves is a separate NU-8 gap. -/
def Through (C G : ℝ) (U : Set E) (z : E) (s₀ : ℝ → E → Ruler E)
    (v₀ : ℝ → E → E) (N : ℝ → Set E → ℝ) : Prop :=
  ∃ (D : Set E) (s : E → Ruler E) (v : E → E), IsOpen D ∧ IsConnected D ∧ z ∈ D ∧
    z ∈ closure (U ∩ D) ∧ share C (s z) (v z) = 0 ∧
    z ∈ closure {x ∈ D | share C (s x) (v x) < 0} ∧
    (∀ x ∈ U ∩ D, 0 < share C (s x) (v x)) ∧
    (∀ t, EqOn s (s₀ t) (U ∩ D) ∧ EqOn v (v₀ t) (U ∩ D)) ∧
    (∀ x ∈ D, (∀ a b, s x a b = s x b a) ∧ ∀ a : E, a ≠ 0 → 0 < s x a a) ∧
    ContDiffOn ℝ 2 (fun x => (s x : E →L[ℝ] Cov E)) D ∧ ContDiffOn ℝ 2 v D ∧
    ∀ t, familyTotals C G D s v (N t)


/-! ### Appendix D. Open gaps and what would close each

(a) Put b=σ(V,·), Pp=σ⁻¹p−V p(V)/C², and J=√det σ in an orthonormal
label basis. On a platform moment the uncombined current per reference unit
is J P(dF)/(2F). The platform ruler adds b⊗b/(C²F), its volume is J/√F
(ruler_det, positivity and sqrt_div), its work covector is C²dF/(2F).
The shared time gives b=C²F dw. Antisymmetrizing its derivative yields
F db=dF∧b. Contraction with V removes the denominator from the entire
current: Q=σ⁻¹(dF−ι_V db/C²). No alignment or flat family grid enters.
Finiteness of the vector components does not bound the platform norm:
h(a,a)=σ(a,a)+b(a)²/(C²F).
Multiplying through by F at its zero alone would lose information.
The only field equation after eliminating the measured a is familyTotals;
a=C²Q/2 reconstructs the clock step. For a density n per family volume,
C² div(J Q)/(2J)=4πG n. In other dimensions 4πG is LAW's given
normalization; LAW's far-field calibration in three dimensions is its anchor.

Coefficient audit: σ, V, b, F, P, J, σ⁻¹, Q and the divergence coefficients
are finite at either sign and at zero on regular positive-definite data
(first jets for Q, second for div). Inverse rulers need det σ ≠ 0.
This is pointwise finiteness, with no uniform bound on unspecified fields.
1/F, 1/(C²F), 1/√F have poles from the positive side. For F<0 the first
two are finite signed coefficients; √F has no real platform-clock reading.
The raw P/F is singular as an operator on transverse covectors when present;
the shared-time cancellation concerns its action on dF. At a changing
moment use slice_derivative for EACH spatial derivative. It contributes
−b/(C²F) times the T derivative. A regular fixed-T evolution law for
arbitrary changing sources is the P-09/A5:1/A5:10 gap (LAW 7, BRIDGE G8).
The common e is BEYOND 1's normalization. A pointwise boost alone does
not fix it on a patch: d(e√F) also has the term √F de for a varying e.

(b) Premises before the domain statement: local SR (IMPORT, BRIDGE C1,C8),
A3.2–3 (GRPROMPT 4), e=γf and f/e=√F (BRIDGE C9,E4; BEYOND 1).
The clock along the member is dτ/dt_A=eF. M-4 gives m=N/F, N=M_A/e.
At F=0 a nonzero total has no finite solution to Fm=N. At F<0 γ²F=1
has no real solution; N/F is only the signed continuation of a quotient.
The family's line element gives dτ/dT=1 for every share. With a source N_T
in those time units, the balance gives m=N_T, including on a through-going
family if supplied. Identifying N_T with M_A/e for the whole arrangement
is UNTRACED (NU-8); BRIDGE F2 concerns energy at rest with the carrier.
A fixed finite N_T stays finite. Zero or varying totals use their actual ratio.
-- STOP: Choosing a source conversion or supplying a platform by real division at zero changes A3.

(c) Through is the open existence statement for the supplied data; D contains
both signs arbitrarily near z. The equation on F<0, its amount and the
interpretation of this solution by a free family are UNTRACED (BEYOND 2.2,
NU-8). They require a clock/source comparison, a law for those moments
and a matching solution. Clearing a denominator supplies neither an interior
source nor an existence theorem. Uniform coercivity plus continuous traces yields
boundary_positive. For a continuous source and continuous curvature density,
boundary_law also extends their exterior equality to each approached zero.
Exterior positivity alone gives at most semidefiniteness
for a continuous limit. Neither boundary jets nor interior C² estimates
are supplied. Stationarity requires even the regional N to be stationary
(stationary_source); invariance of the field, or an evolution and uniqueness
argument for invariant data, is also needed. Positivity does not locate two
sides: sign change and matching must be obtained at the same boundary.
-- GAP: Through C G U z s₀ v₀ N, with the exterior data meeting `platformLaw` and `ht` on U ∩ D, and N on the regions that meet Z given by the open item NU-8.
-- STOP: A theorem asserting Through for every time-dependent N would contradict stationary_source.
A template for the missing proof on *specified compatible physical data*:
  theorem continuation : Through C G U z s₀ v₀ N := by
    -- GAP: derive admissible source, compatible traces, and solve on a two-sided patch.
    sorry
No declaration supplies that existence to the results above.

(d) Dependency audit of BEYOND 4–8. HC is open throughout. "HC" below
supplies the family where the result refers to the far side. The rest of
the dependencies are cumulative. HZ gives local time primitives; a global
one requires zero periods. HP is the path law, HV the inward normal
condition, HM the reading of A3.4 at family moments (all UNTRACED, 2.2).
T2.1 exterior A3/bridge and own-surface results, β's ordering round only.
T2.2 HC for actual fields; determinant identity and SA-4 at a given event.
T2.3 HC+HP for local continuation of regular path data; arrival of B and
transverse passage separately; proper time and a rest-frame clock apply to a
massive B; a ray needs a null tangent and affine parameter. T1.3(ii) for A's divergence, L2 for local
energy, F2 for own units, M-4 exterior only for the arrangement's amount.
T3.1 exterior A3.4 and T1.3(ii) for an arriving path.
T3.2(i,ii) HC+HP, constant e_C, local SR for (ii); (iii) A3.4+HM.
T3.3 HC for signs of formally continued scales; HP for conserved energy,
HZ for a time function, HV for inward orientation. The cone gives an
inward component and permits transverse motion.
T3.4 HC+HP+HZ, crossing and branch ranges as T4.3–5, HV for no return,
A3.1 for transfers, nonzero Q for distinguishing the two signs.
T3.5 inherits T3.1–4. No derivation of the causal word "because".
T4.1 split algebra wherever F≠0; HZ for a local time function.
T4.2 HC+HP for positive conserved e_B, HZ for time.
T4.3 the same plus an actual finite simple inward crossing.
T4.4 the same plus both monotone branch ranges, HV for global no return.
Two above the larger endpoint, one between unequal endpoints, zero below both.
T4.5 independent real constants of primitives; T4.3 for the simple pole,
T4.6(b) for no received reading. Analytic continuation requires analytic
data, and matching the finite parts is additional. Common residue is open.
T4.6(a) exterior bridge, outgoing ray and registration premise L8.
T4.6(b) HC+HP+HV and a regular separating level throughout the route;
the strict interior inequality concerns starts in the interior. A start on
Z also needs forward invariance at the level (e.g. a local Lipschitz bound).
T5.1 own units SA-4/F2 where B is; arrival and exterior γ=e_B/f separately.
T5.2 HC+HP plus a connecting regular ray; the numerical factor is radial only.
T5.3 T1.2–3 and T4.6(a,b), including the boundary-start condition.
T5.4 own units, T1.2 and T2.2 on the family's domain.
T5.5 own surface, registration edge and stopping calculation as in 3.6,
T1.5 and T5.4; the explicit round locations keep their original domain.
T6.1 exterior platform ratios, joined positive-clock links and registration.
T6.2 HC, common normalization and nonzero denominators for telescoping,
T4.1 and T3.3 for rates/rulers, HP or positive e for the sign as appropriate.
T6.3 inherits T2.3, T4.5 and T6.1–2; the regional amount at Z stays open.
T6.4 HC+HP+HV throughout the chain, T4.6(b) and T6.2.

Premise/law ledger: mathematical domain conditions, differentiation,
determinants, integration and limits are mathematics (domain) and the class in this file.
A3 and SA-4 are the stipulated theory definitions (GRPROMPT 4; their
derivation from the three objects is UNTRACED here). LAW (T) is conditional
on H-P (author's hints msg_534,641,1214; the mathematical formulation is
UNTRACED) and D12 (OBSERVED as reported in LAW 2 step 5; no raw dataset
supplied). CLOCKSTEP is DERIVED on A3.1–2. B2 is a DERIVED identity; the
instrument interpretation uses local SR, IMPORT L2; a common shared time is
part of the exterior setup, not a consequence for every proposed velocity.
BEYOND T1–6 retains its cited L1,L2,L5,L6,L8,L9,L10,L11 where used.
The law of the native source, HC/HP/HZ/HV/HM and the evolving metric are on
the review list. RULINGS msg_1243 is HINT, with no theorem depending on it.
-/
end PastZero.Round1


#print axioms PastZero.Round1.faller_split_place
#print axioms PastZero.Round1.faller_split
#print axioms PastZero.Round1.inverse_ruler
#print axioms PastZero.Round1.shared_time_curl
#print axioms PastZero.Round1.flux_cancel
#print axioms PastZero.Round1.regular_flux
#print axioms PastZero.Round1.clock_and_current
#print axioms PastZero.Round1.exterior_iff
#print axioms PastZero.Round1.ruler_det
#print axioms PastZero.Round1.slice_derivative
#print axioms PastZero.Round1.regional_amounts
#print axioms PastZero.Round1.moving_observer_reads
#print axioms PastZero.Round1.native_clock
#print axioms PastZero.Round1.two_readings
#print axioms PastZero.Round1.reading_limits
#print axioms PastZero.Round1.boundary_positive
#print axioms PastZero.Round1.stationary_source
#print axioms PastZero.Round1.boundary_law
