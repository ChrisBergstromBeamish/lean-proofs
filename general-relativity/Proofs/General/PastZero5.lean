import Mathlib
/-! Round five. Setup (HINT msg_1283): “We used frame C to infer what happens at frame A after it crosses”.
A, the observer at infinite distance, keeps its own time, B is the traveller, and T is the time of the free family. Each N is a regional
amount on its T cut. The clock split on a stationary exterior is BRIDGE C6. Across its regular
zero HC, the spatial equation and the regional balance are UNTRACED (BEYOND 2.2, NU-8).
All coordinates below are exact real labels. The centre and zero radius are data of a round exterior. -/
noncomputable section
open Filter Set MeasureTheory
set_option linter.unusedSectionVars false
open scoped Topology InnerProductSpace ContDiff
namespace PastZero.Round5
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev Cov (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev Ruler (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E ≃L[ℝ] Cov E
def Euclidean [FiniteDimensional ℝ E] : Ruler E :=
  (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv
def share (C : ℝ) (s : Ruler E) (v : E) := 1 - s v v / C^2
def beta (s : E → Ruler E) (v : E → E) (x : E) := s x (v x)
def curlV (b : E → Cov E) (x v : E) : Cov E :=
  fderiv ℝ b x v - (fderiv ℝ b x).flip v

section Regional
variable [FiniteDimensional ℝ E]
def J (s : Ruler E) : ℝ :=
  Real.sqrt (LinearMap.det (s.trans (Euclidean (E := E)).symm).toLinearEquiv.toLinearMap)
def div (X : E → E) (x : E) := LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap
variable [MeasurableSpace E] [BorelSpace E]
def Regions (U : Set E) (P : Set E → Prop) :=
  ∀ B, B ⊆ U → Bornology.IsBounded B → MeasurableSet B → P B
/-- Conditional on HC and the spatial and regional laws, UNTRACED past Z. Family vector in the chosen family's reference units. -/
def Q (C : ℝ) (s : E → Ruler E) (v : E → E) (x : E) : E :=
  (s x).symm (fderiv ℝ (fun y => share C (s y) (v y)) x -
    (C^2)⁻¹ • curlV (beta s v) x (v x))
def currentTotals (C G : ℝ) (U : Set E) (X : E → E) (N : Set E → ℝ) : Prop :=
  (∀ x ∈ U, DifferentiableAt ℝ X x) ∧ Regions U fun B => IntegrableOn (div X) B ∧
    C^2 * (∫ x in B, div X x) = 4 * Real.pi * G * N B

/-- LAW Step 6. Source N is a regional total. The coefficient is an ordinary
real for positive definite rulers of class C², for any sign of the share. -/
def familyTotals (C G : ℝ) (U : Set E) (s : E → Ruler E) (v : E → E)
    (N : Set E → ℝ) : Prop :=
  currentTotals C G U (fun y => (J (s y) / 2) • Q C s v y) N
end Regional

/-- The spatial equation of HZ with no division. On a fixed spatial moment
the defect below is the covector obtained by inserting u into F db − dF ∧ b. -/
def defect (F : E → ℝ) (b : E → Cov E) (x u : E) : Cov E :=
  F x • curlV b x u - (fderiv ℝ F x u) • b x + (b x u) • fderiv ℝ F x

def HZAt (F : E → ℝ) (b : E → Cov E) (x : E) := ∀ u, defect F b x u = 0
section System
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- UNTRACED as physics past Z. HC regularity, the contracted or full spatial law, and the candidate regional law are independent premises. -/
structure SliceSystem (full : Bool) (C G : ℝ) (D : Set E)
    (N : Set E → ℝ) (s : E → Ruler E) (v : E → E) : Prop where
  hC : 0 < C
  domain : IsOpen D
  symm : ∀ x ∈ D, ∀ u w, s x u w = s x w u
  pos : ∀ x ∈ D, ∀ u ≠ 0, 0 < s x u u
  hs : ContDiffOn ℝ 2 (fun x => (s x).toContinuousLinearMap) D
  hv : ContDiffOn ℝ 2 v D
  spatial : ∀ x ∈ D, ∀ u, (full = true ∨ u = v x) →
    defect (fun y => share C (s y) (v y)) (beta s v) x u = 0
  balance : familyTotals C G D s v N

def AllMoments (full : Bool) (C G : ℝ) (D : Set (ℝ × E))
    (N : ℝ → Set E → ℝ) (s : ℝ × E → Ruler E) (v : ℝ × E → E) :=
  IsOpen D ∧ ContDiffOn ℝ 2 (fun p => (s p).toContinuousLinearMap) D ∧
    ContDiffOn ℝ 2 v D ∧ ∀ T, SliceSystem full C G {x | (T,x) ∈ D} (N T)
      (fun x => s (T,x)) (fun x => v (T,x))
end System

section Round
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exterior input only. All orthogonal changes of direction about c act on the
rulers by pullback and on the oriented velocity by pushforward. Regional inputs
are compared on rotated regions. UNTRACED as a restriction past Z (Q3). -/
def RoundOn (c : E) (U : Set E) (s : E → Ruler E) (v : E → E)
    (N : Set E → ℝ) : Prop :=
  ∀ A : E ≃ₗᵢ[ℝ] E, let g := fun x => c + A (x-c)
    (∀ x, x ∈ U ↔ g x ∈ U) ∧
    (∀ x ∈ U, v (g x) = A (v x) ∧ ∀ u w, s (g x) (A u) (A w) = s x u w) ∧
    ∀ B ⊆ U, N (g '' B) = N B

/-- Q1. The smooth matching problem in fixed marks. U is the platform side of
the prescribed regular sphere; D is the domain being continued across it.
UNTRACED: HC, the spatial test, family-moment balance, and interpretation of N.
The open exterior equality gives every derivative there. The witnesses below
agree on an open collar of the sphere itself, which gives equality of all jets. -/
def Continues (full : Bool) (C G : ℝ) (D U : Set E) (N : Set E → ℝ)
    (s₀ : E → Ruler E) (v₀ : E → E) (s : E → Ruler E) (v : E → E) :=
  SliceSystem full C G D N s v ∧
  ContDiffOn ℝ ∞ (fun x => (s x).toContinuousLinearMap) D ∧ ContDiffOn ℝ ∞ v D ∧
  EqOn s s₀ U ∧ EqOn v v₀ U

/-- DERIVED calculus. Shown for: squared distance to any centre in a real
inner-product space. -/
theorem radius_sq_derivative (c x : E) :
    HasFDerivAt (fun y => ‖y-c‖^2) ((2:ℝ) • (Euclidean (x-c))) x := by
  have h := ((hasFDerivAt_id x).sub_const c).norm_sq
  convert h using 1 <;> ext u <;> simp [Euclidean, two_smul]

/-- DERIVED. Shown for: radial velocity m(t)(x−c), t=|x−c|², and Euclidean
rulers, on any open U excluding the centre. hF is the scalar speed identity,
hm,hp are the stated derivatives, and hN tests the independently supplied
source on every bounded measurable region. HC, spatial law and balance are
UNTRACED as physical laws past Z. Neither a field equation nor symmetry of
competing solutions enters this construction. -/
theorem radial_seed {C G : ℝ} (hC : 0 < C) (c : E) (U : Set E) (ho : IsOpen U)
    (m p k : ℝ → ℝ) (N : Set E → ℝ)
    (hm : ∀ x ∈ U, ContDiffAt ℝ ∞ m (‖x-c‖^2))
    (hp : ∀ x ∈ U, HasDerivAt p (k (‖x-c‖^2)) (‖x-c‖^2))
    (hF : ∀ x ∈ U, 1 - m (‖x-c‖^2)^2 * ‖x-c‖^2 / C^2 = p (‖x-c‖^2))
    (hN : currentTotals C G U (fun x => k (‖x-c‖^2) • (x-c)) N) :
    let v := fun x => m (‖x-c‖^2) • (x-c)
    let s := fun _ : E => Euclidean (E := E)
    let F := fun x => share C (s x) (v x)
    SliceSystem true C G U N s v ∧ ContDiffOn ℝ ∞ v U ∧
    ∀ x ∈ U, F x = p (‖x-c‖^2) ∧
      fderiv ℝ F x = (2*k (‖x-c‖^2)) • Euclidean (x-c) ∧
      (∀ u, curlV (beta s v) x u = 0) ∧
      ∀ u w, fderiv ℝ F x u * beta s v x w = fderiv ℝ F x w * beta s v x u := by
  intro v s F
  let t := fun x : E => ‖x-c‖^2
  have ht : ContDiff ℝ ∞ t := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hv : ContDiffOn ℝ ∞ v U := ho.contDiffOn_iff.mpr fun {x} hx =>
    ((hm x hx).comp x ht.contDiffAt).smul (contDiffAt_id.sub contDiffAt_const)
  have eqF (x) (hx : x ∈ U) : F x = p (t x) := by
    change 1 - inner ℝ (m (t x) • (x-c)) (m (t x) • (x-c)) / C^2 = _
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, ← mul_assoc, ← sq]
    exact hF x hx
  have dF (x) (hx : x ∈ U) : fderiv ℝ F x = (2*k (t x)) • Euclidean (x-c) := by
    have h := (hp x hx).comp_hasFDerivAt x (radius_sq_derivative c x)
    have ee : F =ᶠ[𝓝 x] p ∘ t := (ho.eventually_mem hx).mono fun y hy => eqF y hy
    rw [ee.fderiv_eq, show fderiv ℝ (p ∘ t) x = _ from h.fderiv, smul_smul, mul_comm]
  have db (x) (hx : x ∈ U) (u : E) : curlV (beta s v) x u = 0 := by
    let L := (Euclidean (E := E)).toContinuousLinearMap
    have h1 := ((hm x hx).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt x
      (radius_sq_derivative c x)
    have h2 := L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
    have eb : beta s v = fun y => m (t y) • L (y-c) := by
      funext y; simp [beta,s,v,L,t]
    rw [curlV, eb, show fderiv ℝ (fun y => m (t y) • L (y-c)) x = _ from (h1.smul h2).fderiv]
    ext w
    simp [ContinuousLinearMap.flip_apply, L, Euclidean, smul_eq_mul, real_inner_comm u w]
    ring
  have align (x) (hx : x ∈ U) (u w : E) :
      fderiv ℝ F x u * beta s v x w = fderiv ℝ F x w * beta s v x u := by
    rw [dF x hx]
    simp [beta,s,v,t,Euclidean,smul_eq_mul]
    ring
  have j : J (Euclidean (E := E)) = 1 := by
    unfold J
    rw [ContinuousLinearEquiv.self_trans_symm]
    change Real.sqrt (LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)) = 1
    simp
  have eqX (x) (hx : x ∈ U) : (J (s x)/2) • Q C s v x = k (t x) • (x-c) := by
    change (J Euclidean/2) • (Euclidean (E := E)).symm
      (fderiv ℝ F x - (C^2)⁻¹ • curlV (beta s v) x (v x)) = _
    rw [db x hx, smul_zero, sub_zero, j, dF x hx, map_smul,
      ContinuousLinearEquiv.symm_apply_apply, smul_smul]
    congr 1; ring
  have loc (x) (hx : x ∈ U) : (fun y => (J (s y)/2) • Q C s v y) =ᶠ[𝓝 x]
      (fun y => k (t y) • (y-c)) := (ho.eventually_mem hx).mono (fun y hy => eqX y hy)
  refine ⟨⟨hC,ho,fun x hx u w => real_inner_comm _ _,fun x hx u hu => real_inner_self_pos.mpr hu,
    (by dsimp only [s]; exact contDiffOn_const), hv.of_le (by simp), ?_, ?_⟩, hv,
    fun x hx => ⟨eqF x hx, dF x hx, db x hx, align x hx⟩⟩
  · intro x hx u _
    ext w
    change defect F (beta s v) x u w = 0
    rw [defect,db x hx]; simp [smul_eq_mul,align x hx u w,mul_comm (beta s v x u)]
  · refine ⟨fun x hx => (hN.1 x hx).congr_of_eventuallyEq (loc x hx), ?_⟩
    intro B hB hb hmeas
    have eqD : EqOn (div fun x => (J (s x)/2) • Q C s v x)
        (div fun x => k (t x) • (x-c)) B :=
      fun x hx => congrArg (fun d : E →L[ℝ] E => LinearMap.trace ℝ E d.toLinearMap)
        (loc x (hB hx)).fderiv_eq
    obtain ⟨hi,he⟩ := hN.2 B hB hb hmeas
    refine ⟨(integrableOn_congr_fun eqD hmeas).2 hi, ?_⟩
    rw [setIntegral_congr_fun hmeas eqD]; exact he

/-- DERIVED divergence for every radial current and finite dimension.
Shown for: any coefficient differentiable at the indicated squared radius.
Shown for: finite-dimensional radial vector fields differentiable at the prescribed squared radius. -/
theorem radial_div (c x : E) (k : ℝ → ℝ) {k' : ℝ} (hk : HasDerivAt k k' (‖x-c‖^2)) :
    div (fun y => k (‖y-c‖^2) • (y-c)) x =
      (Module.finrank ℝ E : ℝ) * k (‖x-c‖^2) + 2*‖x-c‖^2*k' := by
  have h := (hk.comp_hasFDerivAt x (radius_sq_derivative c x)).smul ((hasFDerivAt_id x).sub_const c)
  rw [div,show fderiv ℝ (fun y => k (‖y-c‖^2) • (y-c)) x = _ from h.fderiv]
  have normId := real_inner_self_eq_norm_sq (x-c)
  rw [inner_sub_left] at normId
  simp [LinearMap.trace_smulRight, Euclidean, smul_eq_mul]
  linear_combination 2*k' * normId
end Round

section Exterior
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Orientation-preserving orthogonal maps about c on the supplied region U.
N is an input on all regions of D. Only values on B⊆U enter this symmetry. -/
def ProperRoundOn (c : E) (U : Set E) (s : E → Ruler E) (v : E → E) (N : Set E → ℝ) :=
  ∀ A : E ≃ₗᵢ[ℝ] E, LinearMap.det A.toLinearEquiv.toLinearMap = 1 →
    let g := fun x => c + A (x-c)
    (∀ x, x ∈ U ↔ g x ∈ U) ∧
    (∀ x ∈ U, v (g x) = A (v x) ∧ ∀ u w, s (g x) (A u) (A w) = s x u w) ∧
    ∀ B ⊆ U, N (g '' B) = N B

/-- Q1 input on one named cut of free-family time T. z is squared radius.
eC>0 fixes the free family's clock calibration against A, rate is the
platform readout on the exterior. At each point of the given sphere both
the zero and its nonzero differential are traces from U. BRIDGE C6 is DERIVED on its exterior domain from the local boost (IMPORT). Balance and the reading of N are conditional
on the regional law and NU-8. No value or radial density profile is imposed. -/
structure RoundExterior (full : Bool) (C G : ℝ) (c : E) (z eC : ℝ) (D U : Set E)
    (N : Set E → ℝ) (s : E → Ruler E) (v : E → E) (rate : E → ℝ) : Prop where
  radius_pos : 0 < z
  calibration_pos : 0 < eC
  exterior_subset : U ⊆ D
  outside : ∀ x ∈ U, z < ‖x-c‖^2
  system : SliceSystem full C G U N s v
  smooth_ruler : ContDiffOn ℝ ∞ (fun x => (s x).toContinuousLinearMap) U
  smooth_velocity : ContDiffOn ℝ ∞ v U
  rotations : ProperRoundOn c U s v N
  clocks : ∀ x ∈ U, 0 < rate x ∧ rate x ^ 2 = eC^2 * share C (s x) (v x)
  trace : ∀ x, ‖x-c‖^2 = z → x ∈ D ∧ x ∈ closure U ∧
    Tendsto (fun y => share C (s y) (v y)) (𝓝[U] x) (𝓝 0) ∧
    ∃ p : Cov E, p ≠ 0 ∧ Tendsto (fderiv ℝ (fun y => share C (s y) (v y))) (𝓝[U] x) (𝓝 p)

/-- Q2 matches the exterior and the whole prescribed regional input N using
the same family calibration on this cut. Q3 additionally tests proper
rotations on D. HC, HZ or R and balance retain their named physical status. -/
def MatchesRoundExterior {full : Bool} {C G z eC : ℝ} {c : E} {D U : Set E}
    {N : Set E → ℝ} {s₀ : E → Ruler E} {v₀ : E → E} {rate : E → ℝ}
    (_data : RoundExterior full C G c z eC D U N s₀ v₀ rate) (s : E → Ruler E) (v : E → E) :=
  Continues full C G D U N s₀ v₀ s v



end Exterior

/-! ### Q2 and Q3. Deforming a round seed with the same regional data -/

/-- Given a smooth logarithmic length B, the required derivative of the new
share is exp((2−d)B). Its primitive is anchored at the regular zero. -/
def sharePrimitive (d : ℕ) (B : ℝ → ℝ) (y : ℝ) :=
  ∫ u in 0..y, Real.exp ((2-(d:ℝ))*B u)

/-- DERIVED. Shown for: every smooth B vanishing above b≤0, in every
dimension d. This gives choices independently of the source or Example II. -/
theorem smooth_profiles (d : ℕ) (B : ℝ → ℝ) (hB : ContDiff ℝ ∞ B)
    {b : ℝ} (hb : b ≤ 0) (hzero : ∀ u, b ≤ u → B u = 0) :
    let a := fun u => Real.exp (B u)
    let h := sharePrimitive d B
    ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ h ∧
    (∀ u, 0 < a u ∧ a u ^ d * deriv h u = a u ^ 2) ∧
    (∀ u, b ≤ u → a u = 1 ∧ h u = u) ∧
    StrictMono h ∧ ∀ u, u < 1 → h u < 1 := by
  intro a h
  let g := fun u => Real.exp ((2-(d:ℝ))*B u)
  have hg : ContDiff ℝ ∞ g := (contDiff_const.mul hB).exp
  have dh (u) : HasDerivAt h (g u) u :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable ..)
      hg.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  have de : deriv h = g := funext fun u => (dh u).deriv
  have mono : StrictMono h := strictMono_of_deriv_pos fun u => de ▸ Real.exp_pos _
  have fix (u) (hu : b ≤ u) : a u = 1 ∧ h u = u := by
    refine ⟨by simp [a,hzero u hu], ?_⟩
    change (∫ t in 0..u, g t) = u
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (by
      intro t ht
      have hbt : b ≤ t := (le_min hb hu).trans ht.1
      simp [g,hzero t hbt])]
    simp
  refine ⟨hB.exp, contDiff_infty_iff_deriv.mpr ⟨fun u => (dh u).differentiableAt,
    de ▸ hg⟩, fun u => ⟨Real.exp_pos _,?_⟩,fix,mono,?_⟩
  · rw [de]; dsimp [a,g]
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  · intro u hu
    simpa only [(fix 1 (by linarith)).2] using mono hu

/-- Smooth interior data for an explicit pair: λ=0 and λ>0 agree on an
open collar of Z if b<0. Shown for: every cutoff b and real amplitude λ. -/
def insideLength (b lam u : ℝ) := lam * expNegInvGlue (b-u)

/-- DERIVED. Shown for: every real cutoff and amplitude in the smooth deformation profile. -/
theorem insideLength_data (b lam : ℝ) :
    ContDiff ℝ ∞ (insideLength b lam) ∧
    (∀ u, b ≤ u → insideLength b lam u = 0) ∧
    (∀ u, u < b → 0 < lam → 0 < insideLength b lam u) := by
  refine ⟨by unfold insideLength; fun_prop, fun u hu => ?_, fun u hu hl => ?_⟩
  · simp [insideLength, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hu)]
  · exact mul_pos hl (expNegInvGlue.pos_of_pos (sub_pos.mpr hu))

example (b : ℝ) : 0 < insideLength b 1 (b-1) :=
  (insideLength_data b 1).2.2 _ (by linarith) one_pos

section Deformation

variable [FiniteDimensional ℝ E]

/-- Common positive rescaling of every length at one point. -/
def scaleRuler (a : ℝ) (ha : 0 < a) (s : Ruler E) : Ruler E :=
  ((LinearEquiv.smulOfUnit (M := E) (Units.mk0 (a^2) (pow_ne_zero 2 ha.ne'))).toContinuousLinearEquiv).trans s

/-- DERIVED. Shown for: every positive length multiplier and invertible ruler. -/
theorem scaleRuler_apply (a : ℝ) (ha : 0 < a) (s : Ruler E) (u : E) :
    scaleRuler a ha s u = a^2 • s u :=
  s.map_smul (a^2) u

/-- DERIVED. Shown for: every positive length multiplier and invertible ruler in any finite dimension. -/
theorem scaleRuler_J (a : ℝ) (ha : 0 < a) (s : Ruler E) :
    J (scaleRuler a ha s) = a^(Module.finrank ℝ E) * J s := by
  have eq : ((scaleRuler a ha s).trans Euclidean.symm).toLinearEquiv.toLinearMap =
      a^2 • (s.trans Euclidean.symm).toLinearEquiv.toLinearMap := by
    ext u
    change Euclidean.symm (scaleRuler a ha s u) = a^2 • Euclidean.symm (s u)
    rw [scaleRuler_apply, map_smul]
  rw [J,eq,LinearMap.det_smul,show (a^2)^(Module.finrank ℝ E) = (a^(Module.finrank ℝ E))^2 by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pow_nonneg ha.le _),J]


/-- Arbitrary orders of differentiability, including joint time and place
regularity when the parameter space contains a time coordinate.
Shown for: all stated regularities n, smooth positive profiles and differentiable families in any parameter space. -/
theorem isotropic_profile_regular {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : WithTop ℕ∞} {D : Set P} {s : P → Ruler E} {v : P → E} (C : ℝ)
    (a h : ℝ → ℝ) (apos : ∀ t, 0 < a t) (ra : ContDiff ℝ n a) (rh : ContDiff ℝ n h)
    (rs : ContDiffOn ℝ n (fun x => (s x).toContinuousLinearMap) D) (rv : ContDiffOn ℝ n v D) :
    let F := fun x => share C (s x) (v x)
    (∀ x ∈ D, F x < 1) → (∀ x ∈ D, h (F x) < 1) →
    ContDiffOn ℝ n (fun x => (scaleRuler (a (F x)) (apos _) (s x)).toContinuousLinearMap) D ∧
    ContDiffOn ℝ n (fun x => (Real.sqrt ((1-h (F x))/(1-F x))/a (F x)) • v x) D := by
  intro F hf hh
  have rF : ContDiffOn ℝ n F D := contDiffOn_const.sub (((rs.clm_apply rv).clm_apply rv).div_const _)
  have eq : (fun x => (scaleRuler (a (F x)) (apos _) (s x)).toContinuousLinearMap) =
      fun x => a (F x)^2 • (s x).toContinuousLinearMap := by
    funext x
    exact ContinuousLinearMap.ext (scaleRuler_apply _ (apos _) (s x))
  rw [eq]
  let _ : IsBoundedSMul ℝ (E →L[ℝ] Cov E) :=
    @NormedSpace.toIsBoundedSMul ℝ (E →L[ℝ] Cov E) _ _ _
  have hr : ∀ x ∈ D, 0 < (1-h (F x))/(1-F x) := fun x hx =>
    div_pos (sub_pos.mpr (hh x hx)) (sub_pos.mpr (hf x hx))
  exact ⟨((ra.comp_contDiffOn rF).pow 2).smul rs,
    ((((contDiffOn_const.sub (rh.comp_contDiffOn rF)).div (contDiffOn_const.sub rF)
      (fun x hx => (sub_pos.mpr (hf x hx)).ne')).sqrt (fun x hx => (hr x hx).ne')).div
      (ra.comp_contDiffOn rF) (fun x _ => (apos _).ne')).smul rv⟩

/-- Any rotation or reflection carrying the original fields from x to y
also carries the transformed fields from x to y in the same place labels.
Shown for: any linear isometry carrying the two original rulers and oriented velocities into one another. -/
theorem isotropic_profile_equivariance {C : ℝ} (s : E → Ruler E) (v : E → E)
    (x y : E) (A : E ≃ₗᵢ[ℝ] E) (hs : ∀ u w, s y (A u) (A w) = s x u w)
    (hv : v y = A (v x)) (a h : ℝ → ℝ) (apos : ∀ t, 0 < a t) :
    let F := fun z => share C (s z) (v z)
    let S := fun z => scaleRuler (a (F z)) (apos _) (s z)
    let V := fun z => (Real.sqrt ((1-h (F z))/(1-F z))/a (F z)) • v z
    F y = F x ∧ (∀ u w, S y (A u) (A w) = S x u w) ∧ V y = A (V x) := by
  intro F S V
  have eq : F y = F x := by simp [F, share, hv, hs]
  exact ⟨eq, fun u w => by simp [S,scaleRuler_apply,smul_apply,hs,eq],
    by simp [V,eq,hv]⟩

/-- A changed positive length changes the reading of each original nonzero rod.
Shown for: every rod with strictly positive original squared reading and a positive scale other than one. -/
theorem scaleRuler_separates (s : Ruler E) {u : E} (hu : 0 < s u u)
    {a : ℝ} (ha : 0 < a) (hne : a ≠ 1) : scaleRuler a ha s u u ≠ s u u := by
  rw [scaleRuler_apply,smul_apply,smul_eq_mul]
  intro eq
  have h1 : a^2 = 1 := (mul_right_cancel₀ hu.ne' (eq.trans (one_mul _).symm))
  exact hne (by nlinarith [sq_nonneg (a-1)])

variable [MeasurableSpace E] [BorelSpace E]

/-- Full HZ and each regional amount survive the profile deformation on an
open patch with curl-free velocity covector aligned with the share derivative.
The length factor and share map are freely chosen mathematical profiles
subject to the displayed pointwise Jacobian relation.
Shown for: any admitted seed on an open domain with F<1, a closed velocity covector, and dF∧β=0; any input N and either contracted or full system. -/
theorem isotropic_profile_deformation {C G : ℝ} {U : Set E} {N : Set E → ℝ}
    {s : E → Ruler E} {v : E → E} {full : Bool} (sys : SliceSystem full C G U N s v)
    (a h : ℝ → ℝ) (apos : ∀ t, 0 < a t) (ra : ContDiff ℝ 2 a) (rh : ContDiff ℝ 2 h) :
    let F := fun x => share C (s x) (v x)
    let S := fun x => scaleRuler (a (F x)) (apos _) (s x)
    let k := fun t => Real.sqrt ((1 - h t) / (1 - t)) / a t
    let V := fun x => k (F x) • v x
    (∀ x ∈ U, F x < 1) → (∀ x ∈ U, h (F x) < 1) →
    (∀ x ∈ U, (a (F x)) ^ Module.finrank ℝ E * deriv h (F x) = (a (F x))^2) →
    (∀ x ∈ U, ∀ u, curlV (beta s v) x u = 0) →
    (∀ x ∈ U, ∀ u w, fderiv ℝ F x u * beta s v x w = fderiv ℝ F x w * beta s v x u) →
    SliceSystem true C G U N S V ∧ ∀ x ∈ U,
      share C (S x) (V x) = h (F x) ∧
      (J (S x)/2) • Q C S V x = (J (s x)/2) • Q C s v x ∧
      (a (F x) = 1 → h (F x) = F x → S x = s x ∧ V x = v x) := by
  intro F S k V hf hh hj hc hw
  let b := beta s v
  let m := fun t => (a t)^2 * k t
  have rb : ContDiffOn ℝ 2 b U := sys.hs.clm_apply sys.hv
  have rF : ContDiffOn ℝ 2 F U := contDiffOn_const.sub ((rb.clm_apply sys.hv).div_const _)
  have rk (x) (hx : x ∈ U) : ContDiffAt ℝ 2 k (F x) := by
    have hr : 0 < (1-h (F x))/(1-F x) := div_pos (sub_pos.mpr (hh x hx)) (sub_pos.mpr (hf x hx))
    have r : ContDiffAt ℝ 2 (fun t => (1-h t)/(1-t)) (F x) :=
      (contDiffAt_const.sub rh.contDiffAt).div (contDiffAt_const.sub contDiffAt_id)
        (sub_pos.mpr (hf x hx)).ne'
    exact (r.sqrt hr.ne').div ra.contDiffAt (apos _).ne'
  have bnew : beta S V = fun x => m (F x) • b x := by
    funext x
    change scaleRuler _ _ _ (_ • _) = _
    rw [scaleRuler_apply, map_smul,smul_smul]
    rfl
  have fn (x) (hx : x ∈ U) : share C (S x) (V x) = h (F x) := by
    have hR := Real.sq_sqrt (div_pos (sub_pos.mpr (hh x hx)) (sub_pos.mpr (hf x hx))).le
    have old : s x (v x) (v x) = C^2*(1-F x) := by dsimp [F,share]; field_simp [sys.hC.ne']; ring
    change 1 - (scaleRuler _ _ _ (_ • _)) (_ • _) / C^2 = _
    rw [scaleRuler_apply,map_smul]
    simp only [smul_apply,map_smul,smul_eq_mul]
    rw [old]
    dsimp only [k]
    field_simp [sys.hC.ne',(apos _).ne',(sub_pos.mpr (hf x hx)).ne'] at hR ⊢
    nlinarith only [hR]
  have dFn (x) (hx : x ∈ U) :
      fderiv ℝ (fun y => share C (S y) (V y)) x = deriv h (F x) • fderiv ℝ F x := by
    have e : (fun y => share C (S y) (V y)) =ᶠ[𝓝 x] fun y => h (F y) :=
      (sys.domain.eventually_mem hx).mono fun y hy => fn y hy
    rw [e.fderiv_eq]
    exact (rh.differentiable (by norm_num) _ |>.hasDerivAt |>.comp_hasFDerivAt x
      ((rF.contDiffAt (sys.domain.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have cn (x) (hx : x ∈ U) (u : E) : curlV (beta S V) x u = 0 := by
    have rfx := ((rF.contDiffAt (sys.domain.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    have rbx := ((rb.contDiffAt (sys.domain.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    have dm : ContDiffAt ℝ 2 m (F x) := (ra.contDiffAt.pow 2).mul (rk x hx)
    have d := (((dm.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt x rfx).smul rbx).fderiv
    have db : fderiv ℝ (fun y => m (F y) • b y) x = _ := d
    ext w
    have c := DFunLike.congr_fun (hc x hx u) w
    change fderiv ℝ b x u w - fderiv ℝ b x w u = 0 at c
    simp only [curlV,bnew,db,Function.comp_apply,ContinuousLinearMap.flip_apply,sub_apply,add_apply,smul_apply,
      ContinuousLinearMap.smulRight_apply,smul_eq_mul,zero_apply]
    linear_combination (m (F x))*c + (deriv m (F x))*hw x hx u w
  have cur (x) (hx : x ∈ U) : (J (S x)/2) • Q C S V x = (J (s x)/2) • Q C s v x := by
    have qo : Q C s v x = (s x).symm (fderiv ℝ F x) := by
      rw [Q,hc x hx,smul_zero,sub_zero]
    have qn : S x (Q C S V x) = deriv h (F x) • fderiv ℝ F x := by
      rw [Q,cn x hx,smul_zero,sub_zero,ContinuousLinearEquiv.apply_symm_apply,dFn x hx]
    apply (S x).injective
    rw [map_smul,map_smul,qn,qo]
    change _ = (J (s x)/2) • scaleRuler _ _ _ ((s x).symm (fderiv ℝ F x))
    rw [scaleRuler_apply,ContinuousLinearEquiv.apply_symm_apply,show J (S x) = _ from scaleRuler_J _ _ _]
    simp only [smul_smul]
    congr 1
    linear_combination J (s x)/2 * hj x hx
  refine ⟨⟨sys.hC,sys.domain,?_,?_,?_,?_,?_,?_⟩, fun x hx => ⟨fn x hx,cur x hx,?_⟩⟩
  · intro x hx u w
    simp [S,scaleRuler_apply,smul_apply,sys.symm x hx u w]
  · intro x hx u hu
    change 0 < scaleRuler _ _ _ u u
    rw [scaleRuler_apply,smul_apply,smul_eq_mul]
    exact mul_pos (sq_pos_of_pos (apos _)) (sys.pos x hx u hu)
  · exact (isotropic_profile_regular C a h apos ra rh sys.hs sys.hv hf hh).1
  · exact (isotropic_profile_regular C a h apos ra rh sys.hs sys.hv hf hh).2
  · intro x hx u _
    rw [defect, cn x hx u,smul_zero,zero_sub,bnew,dFn x hx]
    ext w
    simp only [smul_apply,smul_eq_mul,add_apply,neg_apply,zero_apply]
    linear_combination -(deriv h (F x)*m (F x))*hw x hx u w
  · let X := fun x => (J (S x)/2) • Q C S V x
    let Y := fun x => (J (s x)/2) • Q C s v x
    have eq (x) (hx : x ∈ U) : X =ᶠ[𝓝 x] Y := (sys.domain.eventually_mem hx).mono fun y hy => cur y hy
    have dd : EqOn (div X) (div Y) U := fun x hx => by simp [div,(eq x hx).fderiv_eq]
    refine ⟨fun x hx => (eq x hx).differentiableAt_iff.mpr (sys.balance.1 x hx),fun B hB hb hm => ?_⟩
    have hb' := sys.balance.2 B hB hb hm
    exact ⟨(integrableOn_congr_fun (dd.mono hB) hm).mpr hb'.1, (setIntegral_congr_fun hm (dd.mono hB)) ▸ hb'.2⟩
  · intro ha eh
    constructor
    · ext u
      simp [S,scaleRuler_apply,ha]
    · simp [V,k,ha,eh,(sub_pos.mpr (hf x hx)).ne']

end Deformation

section
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- DERIVED for each smooth profile B zero on [b,∞), every smooth aligned
curl-free seed with F<1, and unchanged regional input N. The open collar
D∩{b<F} contains every point of the original zero and has identical fields.
The entire transformed domain retains each orthogonal symmetry of the seed.
Shown for: every smooth round aligned curl-free seed on the stated domain, for every B vanishing on [b,∞). -/
theorem round_profile_continuation {C G : ℝ} {D U : Set E} {N : Set E → ℝ}
    {s : E → Ruler E} {v : E → E} (c : E) {full : Bool} (sys : SliceSystem full C G D N s v)
    (rs : ContDiffOn ℝ ∞ (fun x => (s x).toContinuousLinearMap) D) (rv : ContDiffOn ℝ ∞ v D)
    (round : RoundOn c D s v N) (hUD : U ⊆ D) {b : ℝ} (hb : b < 0)
    (B : ℝ → ℝ) (rB : ContDiff ℝ ∞ B) (hB : ∀ y, b ≤ y → B y = 0) :
    let F := fun x => share C (s x) (v x)
    let a := fun y => Real.exp (B y)
    let h := sharePrimitive (Module.finrank ℝ E) B
    let S := fun x => scaleRuler (a (F x)) (Real.exp_pos _) (s x)
    let V := fun x => (Real.sqrt ((1-h (F x))/(1-F x))/a (F x)) • v x
    (∀ x ∈ D, F x < 1) → (∀ x ∈ U, b ≤ F x) →
    (∀ x ∈ D, ∀ u, curlV (beta s v) x u = 0) →
    (∀ x ∈ D, ∀ u w, fderiv ℝ F x u * beta s v x w = fderiv ℝ F x w * beta s v x u) →
    Continues true C G D U N s v S V ∧ RoundOn c D S V N ∧
    IsOpen {x | x ∈ D ∧ b < F x} ∧
    ∀ x ∈ D, share C (S x) (V x) = h (F x) ∧
      (J (S x)/2) • Q C S V x = (J (s x)/2) • Q C s v x ∧
      (share C (S x) (V x) = 0 ↔ F x = 0) ∧
      (b ≤ F x → S x = s x ∧ V x = v x) ∧
      (B (F x) ≠ 0 → ∀ u ≠ 0, S x u u ≠ s x u u) := by
  intro F a h S V hf he hc hw
  obtain ⟨ra,rh,hj,hfix,hmono,hh⟩ := smooth_profiles (Module.finrank ℝ E) B rB hb.le hB
  have rF : ContDiffOn ℝ ∞ F D := contDiffOn_const.sub (((rs.clm_apply rv).clm_apply rv).div_const _)
  have reg := isotropic_profile_regular C a h (fun _ => Real.exp_pos _) ra rh rs rv hf
    (fun x hx => hh _ (hf x hx))
  obtain ⟨Ssys, spec⟩ := isotropic_profile_deformation sys a h (fun _ => Real.exp_pos _)
    (ra.of_le (by simp)) (rh.of_le (by simp)) hf (fun x hx => hh _ (hf x hx))
    (fun x _ => (hj (F x)).2) hc hw
  have fix (x) (hx : x ∈ D) (ht : b ≤ F x) : S x = s x ∧ V x = v x :=
    (spec x hx).2.2 (hfix _ ht).1 (hfix _ ht).2
  refine ⟨⟨Ssys, reg.1, reg.2, fun x hx => (fix x (hUD hx) (he x hx)).1,
    fun x hx => (fix x (hUD hx) (he x hx)).2⟩, ?_, ?_, fun x hx => ?_⟩
  · intro A
    obtain ⟨setEq,fieldEq,amountEq⟩ := round A
    refine ⟨setEq,fun x hx => ?_,amountEq⟩
    obtain ⟨hv,hs⟩ := fieldEq x hx
    have q := isotropic_profile_equivariance (C := C) s v x (c+A (x-c)) A hs hv
      a h (fun _ => Real.exp_pos _)
    exact ⟨q.2.2,q.2.1⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨hx,hy⟩ := hx
    exact Filter.inter_mem (sys.domain.mem_nhds hx)
      ((rF.contDiffAt (sys.domain.mem_nhds hx)).continuousAt (lt_mem_nhds hy))
  · have hz : h 0 = 0 := (hfix _ hb.le).2
    refine ⟨(spec x hx).1, (spec x hx).2.1, ?_,fix x hx,?_⟩
    · rw [show share C (S x) (V x) = h (F x) from (spec x hx).1]
      exact ⟨fun e => hmono.injective (e.trans hz.symm), fun e => e ▸ hz⟩
    · intro hne u hu
      exact scaleRuler_separates (s x) (sys.pos x hx u hu) (Real.exp_pos _)
        (by simpa [a] using hne)

/-- DERIVED for a full round seed with nontrivial interior. Every real amplitude
preserves the exterior, the open collar, the zero set, and the supplied N.
At the same interior mark the squared reading of every nonzero rod is strictly
increasing in the amplitude. Thus one prescribed round problem has infinitely
many distinct round members, also members when roundness is unrequired.
Shown for: every such round seed having an interior mark F<b<0 and exterior values F≥b. -/
theorem round_matched_family {C G : ℝ} {D U : Set E} {N : Set E → ℝ}
    {s : E → Ruler E} {v : E → E} (c : E) {full : Bool} (sys : SliceSystem full C G D N s v)
    (rs : ContDiffOn ℝ ∞ (fun x => (s x).toContinuousLinearMap) D) (rv : ContDiffOn ℝ ∞ v D)
    (round : RoundOn c D s v N) (hUD : U ⊆ D) {b : ℝ} (hb : b < 0) {z : E} (hz : z ∈ D) :
    let F := fun x => share C (s x) (v x)
    (∀ x ∈ D, F x < 1) → (∀ x ∈ U, b ≤ F x) → F z < b →
    (∀ x ∈ D, ∀ u, curlV (beta s v) x u = 0) →
    (∀ x ∈ D, ∀ u w, fderiv ℝ F x u * beta s v x w = fderiv ℝ F x w * beta s v x u) →
    ∃ (S : ℝ → E → Ruler E) (V : ℝ → E → E),
      (∀ lam, Continues true C G D U N s v (S lam) (V lam) ∧ RoundOn c D (S lam) (V lam) N ∧
        IsOpen {x | x ∈ D ∧ b < F x} ∧
        ∀ x ∈ D, (b ≤ F x → S lam x = s x ∧ V lam x = v x) ∧
          (share C (S lam x) (V lam x) = 0 ↔ F x = 0) ∧
          (J (S lam x)/2) • Q C (S lam) (V lam) x = (J (s x)/2) • Q C s v x) ∧
      (∀ u ≠ 0, StrictMono (fun lam => S lam z u u)) ∧ Function.Injective (fun lam => S lam z) := by
  intro F hf he hzb hc hw
  let a := fun lam y => Real.exp (insideLength b lam y)
  let h := fun lam => sharePrimitive (Module.finrank ℝ E) (insideLength b lam)
  let S := fun lam x => scaleRuler (a lam (F x)) (Real.exp_pos _) (s x)
  let V := fun lam x => (Real.sqrt ((1-h lam (F x))/(1-F x))/a lam (F x)) • v x
  have mono (u : E) (hu : u ≠ 0) : StrictMono (fun lam => S lam z u u) := by
    intro p q hpq
    have hc' : 0 < expNegInvGlue (b-F z) := expNegInvGlue.pos_of_pos (sub_pos.mpr hzb)
    have ha : a p (F z) < a q (F z) := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hpq hc')
    change scaleRuler _ _ _ u u < scaleRuler _ _ _ u u
    simp only [scaleRuler_apply,smul_apply,smul_eq_mul]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ ha (Real.exp_pos _).le (by norm_num))
      (sys.pos z hz u hu)
  refine ⟨S,V,?_,mono,?_⟩
  · intro lam
    have p := insideLength_data b lam
    obtain ⟨cont,rot,collar,spec⟩ := round_profile_continuation c sys rs rv round hUD hb
      (insideLength b lam) p.1 p.2.1 hf he hc hw
    exact ⟨cont,rot,collar,fun x hx => ⟨(spec x hx).2.2.2.1,(spec x hx).2.2.1,(spec x hx).2.1⟩⟩
  · have hv : v z ≠ 0 := by
      intro eq
      have fz : F z = 1 := by simp [F,share,eq]
      linarith
    intro p q eq
    exact (mono _ hv).injective (congrArg (fun (g : Ruler E) => g (v z) (v z)) eq)
end

section PositiveRound
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Squared radius is a label. z is the squared radius of the prescribed
sphere, k its share slope in that label. The full domain of this seed is
the punctured ball on which its positive square root is real and nonzero. -/
def shellDomain (c : E) (k z : ℝ) := {x | 0 < ‖x-c‖^2 ∧ k*(‖x-c‖^2-z)<1}
def shellVelocity (c : E) (C k z : ℝ) (x : E) :=
  (-C * Real.sqrt ((1-k*(‖x-c‖^2-z))/‖x-c‖^2)) • (x-c)
def shellAmount (C G k : ℝ) (B : Set E) :=
  C^2 * (volume.real B * ((Module.finrank ℝ E : ℝ)*k)) / (4*Real.pi*G)

/-- DERIVED for the explicitly specified complete spherical shell domain,
every centre and every d≥2. The density on the common labels is the strictly
positive constant C²dk/(4πG). HC, HZ and regional source on T are UNTRACED
as physics. The given oriented velocity points toward the centre.
Shown for: this full family of positive round data on its stated domain. -/
theorem positive_round_seed {C G k z : ℝ} (hC : 0<C) (hG : 0<G) (hk : 0<k)
    (c : E) :
    let D := shellDomain c k z
    let v := shellVelocity c C k z
    let s := fun _ : E => Euclidean (E := E)
    let F := fun x => share C (s x) (v x)
    SliceSystem true C G D (shellAmount C G k) s v ∧ ContDiffOn ℝ ∞ v D ∧
    RoundOn c D s v (shellAmount C G k) ∧
    ∀ x ∈ D, F x = k*(‖x-c‖^2-z) ∧
      fderiv ℝ F x = (2*k) • Euclidean (x-c) ∧
      (∀ u, curlV (beta s v) x u = 0) ∧
      ∀ u w, fderiv ℝ F x u * beta s v x w = fderiv ℝ F x w * beta s v x u := by
  intro D v s F
  let m := fun t : ℝ => -C * Real.sqrt ((1-k*(t-z))/t)
  have hd : IsOpen D := (isOpen_lt (continuous_const (y := (0:ℝ))) (by fun_prop : Continuous (fun x : E => ‖x-c‖^2))).inter
    (isOpen_lt (by fun_prop : Continuous (fun x : E => k*(‖x-c‖^2-z))) (continuous_const (y := (1:ℝ))))
  have data (x) (hx : x ∈ D) : 0 < (1-k*(‖x-c‖^2-z))/‖x-c‖^2 := div_pos (by linarith [hx.2]) hx.1
  have ds (x) : div (fun y : E => k • (y-c)) x = (Module.finrank ℝ E : ℝ)*k := by
    simpa using radial_div c x (fun _ => k) (hasDerivAt_const _ k)
  have totals : currentTotals C G D (fun y => k • (y-c)) (shellAmount C G k) := by
    refine ⟨fun x _ => by fun_prop, fun B _ hb hm => ?_⟩
    rw [show div (fun y : E => k • (y-c)) = _ from funext ds]
    refine ⟨(ContinuousOn.integrableOn_compact hb.isCompact_closure continuousOn_const).mono_set subset_closure,?_⟩
    simp only [shellAmount,setIntegral_const,smul_eq_mul]
    field_simp [Real.pi_ne_zero,hG.ne']
  obtain ⟨sys,rv,parts⟩ := radial_seed hC c D hd m (fun t => k*(t-z)) (fun _ => k) _
    (fun x hx => contDiffAt_const.mul
      (((contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))).div
        contDiffAt_id hx.1.ne').sqrt (data x hx).ne'))
    (fun x _ => by simpa using ((hasDerivAt_id (‖x-c‖^2)).sub_const z).const_mul k)
    (fun x hx => by
      dsimp [m]; rw [mul_pow,Real.sq_sqrt (data x hx).le]
      have hn : ‖x-c‖ ≠ 0 := by intro eq; simpa [eq] using hx.1
      field_simp [hC.ne',hn]; ring) totals
  refine ⟨sys,rv,?_,parts⟩
  intro A
  dsimp only
  have inv (x : E) : ‖c + A (x-c)-c‖ = ‖x-c‖ := by rw [add_sub_cancel_left,A.norm_map]
  refine ⟨fun x => by simp only [D,shellDomain,Set.mem_ofPred_eq,inv],fun x hx => ?_,fun B hB => ?_⟩
  · refine ⟨by simp only [v,shellVelocity,add_sub_cancel_left,A.norm_map,map_smul],fun u w => ?_⟩
    exact A.inner_map_map u w
  · have he : (fun x => c + A (x-c)) '' B = (fun x => c+x) '' (A '' ((fun x => x-c) '' B)) := by
      simp [image_image]
    rw [shellAmount,shellAmount,he,measureReal_def,measureReal_def]
    congr 4
    have im (M : Set E) : volume (A '' M) = volume M := by
      simpa only [preimage_image_eq _ A.injective] using
        (A.measurePreserving.measure_preimage_emb A.toHomeomorph.measurableEmbedding (A '' M)).symm
    rw [image_add_left,measure_preimage_add,im,
      show (fun x : E => x-c) '' B = (fun x => -c+x) '' B by simp [sub_eq_add_neg,add_comm],
      image_add_left,measure_preimage_add]

/-- UNTRACED if interpreted as the physical law for a changing source. DERIVED
membership in round four's AllMoments. Shown for: every smooth positive slope
k(T), arbitrary smooth squared-radius history z(T), every dimension and centre.
The regional amounts change with k alone. Their history carries no equation
for z. Clock rate on a stationary platform uses the stationary split. -/
theorem changing_round_seed {C G : ℝ} (hC : 0<C) (hG : 0<G) (c : E)
    (k z : ℝ → ℝ) (hk : ∀ T, 0<k T) (rk : ContDiff ℝ ∞ k) (rz : ContDiff ℝ ∞ z) :
    AllMoments true C G {p : ℝ × E | p.2 ∈ shellDomain c (k p.1) (z p.1)}
      (fun T => shellAmount C G (k T)) (fun _ => Euclidean)
      (fun p => shellVelocity c C (k p.1) (z p.1) p.2) := by
  let q := fun p : ℝ × E => ‖p.2-c‖^2
  let P := fun p : ℝ × E => k p.1*(q p-z p.1)
  have rq : ContDiff ℝ 2 q := (contDiff_snd.sub contDiff_const).norm_sq ℝ
  have rp : ContDiff ℝ 2 P := ((rk.of_le (by simp)).comp contDiff_fst).mul
    (rq.sub ((rz.of_le (by simp)).comp contDiff_fst))
  let D := {p : ℝ × E | 0 < q p ∧ P p < 1}
  have hD : IsOpen D := (isOpen_lt (continuous_const (y := (0:ℝ))) rq.continuous).inter (isOpen_lt rp.continuous (continuous_const (y := (1:ℝ))))
  refine ⟨hD,contDiffOn_const, hD.contDiffOn_iff.mpr (fun {p} hp => ?_), fun T =>
    (positive_round_seed (z:=z T) hC hG (hk T) c).1⟩
  have hq : 0<q p := hp.1
  have hpos : 0<(1-P p)/q p := div_pos (sub_pos.mpr hp.2) hq
  exact (contDiffAt_const.mul (((contDiffAt_const.sub rp.contDiffAt).div rq.contDiffAt hq.ne').sqrt
    hpos.ne')).smul (contDiffAt_snd.sub contDiffAt_const)

end PositiveRound

section PositiveMembers
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- DERIVED on the full punctured shell D for every positive C,G,k,z and
every finite dimension at least two. Every choice of unit ray supplies the
same marked test radius √z/2 for all amplitudes. The open collar W, source,
regular zero sphere, and exterior fields are common to the entire family.
HC, full HZ and the regional input as a physical law retain their conditional
status. Shown for the entire specified class of positive constant densities.
Shown for: all finite dimensions at least two, positive C,G,k,z, every centre and unit ray. -/
theorem positive_round_continuations {C G k z : ℝ} (hC : 0 < C) (hG : 0 < G)
    (hk : 0 < k) (hz : 0 < z) (hd : 2 ≤ Module.finrank ℝ E) (c : E) :
    let D := shellDomain c k z
    let U := D ∩ {x | z < ‖x-c‖^2}
    let W := D ∩ {x | z/2 < ‖x-c‖^2}
    let v := shellVelocity c C k z
    let s := fun _ : E => Euclidean (E := E)
    let N := shellAmount (E := E) C G k
    let ρ := C^2 * ((Module.finrank ℝ E : ℝ)*k)/(4*Real.pi*G)
    0 < ρ ∧ (∀ B, N B = ρ * volume.real B) ∧ IsOpen W ∧
    (∃ e : E, ‖e‖ = 1) ∧ ∀ e : E, ‖e‖ = 1 →
    let p := c + (Real.sqrt z / 2) • e
    p ∈ D ∧ ‖p-c‖^2 = z/4 ∧
    ∃ (S : ℝ → E → Ruler E) (V : ℝ → E → E),
      (∀ l, Continues true C G D U N s v (S l) (V l) ∧ RoundOn c D (S l) (V l) N ∧
        EqOn (S l) s W ∧ EqOn (V l) v W ∧
        (∀ x ∈ D, share C (S l x) (V l x) = 0 ↔ ‖x-c‖^2 = z) ∧
        ∀ x, ‖x-c‖^2 = z → x ∈ W ∧
          fderiv ℝ (fun y => share C (S l y) (V l y)) x = (2*k) • Euclidean (x-c) ∧
          fderiv ℝ (fun y => share C (S l y) (V l y)) x ≠ 0) ∧
      (∀ u ≠ 0, StrictMono (fun l => S l p u u)) ∧ Function.Injective (fun l => S l p) := by
  intro D U W v s N ρ
  let F := fun x => share C (s x) (v x)
  obtain ⟨sys,rv,rot,parts⟩ := positive_round_seed (z := z) hC hG hk c
  have hdim : 0 < Module.finrank ℝ E := by omega
  have hdR : (0:ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  have wopen : IsOpen W := sys.domain.inter (isOpen_lt continuous_const
    (by fun_prop : Continuous (fun x : E => ‖x-c‖^2)))
  refine ⟨by dsimp [ρ]; positivity,fun B => by dsimp [N,ρ,shellAmount]; ring,wopen,?_,?_⟩
  · let j : Fin (Module.finrank ℝ E) := ⟨0,hdim⟩
    exact ⟨(stdOrthonormalBasis ℝ E) j,(stdOrthonormalBasis ℝ E).orthonormal.1 j⟩
  · intro e he p
    have p2 : ‖p-c‖^2 = z/4 := by
      dsimp only [p]
      rw [add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_eq_abs,sq_abs,div_pow,
        Real.sq_sqrt hz.le]
      norm_num
    have hp : p ∈ D := by
      change 0 < ‖p-c‖^2 ∧ k*(‖p-c‖^2-z) < 1
      rw [p2]
      constructor
      · positivity
      · nlinarith [mul_pos hk hz]
    let b := -(k*z/2)
    have hb : b < 0 := neg_neg_of_pos (div_pos (mul_pos hk hz) (by norm_num))
    have fbound (x) (hx : x ∈ D) : F x < 1 := ((parts x hx).1).trans_lt hx.2
    have extbound (x) (hx : x ∈ U) : b ≤ F x := by
      rw [show F x = _ from (parts x hx.1).1]
      exact hb.le.trans (mul_nonneg hk.le (sub_nonneg.mpr hx.2.le))
    have inner : F p < b := by
      rw [show F p = _ from (parts p hp).1,p2]
      dsimp only [b]
      nlinarith [mul_pos hk hz]
    have smooth : ContDiffOn ℝ ∞ (fun x => (s x).toContinuousLinearMap) D := by
      dsimp only [s]; exact contDiffOn_const
    obtain ⟨S,V,fields,mono,inj⟩ := round_matched_family c sys smooth rv rot (U := U)
      inter_subset_left hb hp fbound extbound inner
      (fun x hx => (parts x hx).2.2.1) (fun x hx => (parts x hx).2.2.2)
    refine ⟨hp,p2,S,V,fun l => ?_,mono,inj⟩
    obtain ⟨cont,round,_,spec⟩ := fields l
    have fix (x) (hx : x ∈ W) : S l x = s x ∧ V l x = v x := by
      apply (spec x hx.1).1
      change b ≤ F x
      rw [show F x = _ from (parts x hx.1).1]
      dsimp only [b]
      rw [show -(k*z/2) = k*(z/2-z) by ring]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right
        (show z/2 < ‖x-c‖^2 from hx.2).le z) hk.le
    refine ⟨cont,round,fun x hx => (fix x hx).1,fun x hx => (fix x hx).2,
      fun x hx => ?_,fun x hx => ?_⟩
    · rw [(spec x hx).2.1,(parts x hx).1]
      simp [hk.ne',sub_eq_zero]
    · have hW : x ∈ W := by
        change (0 < ‖x-c‖^2 ∧ k*(‖x-c‖^2-z) < 1) ∧ z/2 < ‖x-c‖^2
        rw [hx]; exact ⟨⟨hz,by simp⟩,by linarith⟩
      have near : (fun y => share C (S l y) (V l y)) =ᶠ[𝓝 x] F :=
        (wopen.eventually_mem hW).mono fun y hy => by
          change share C (S l y) (V l y) = share C (s y) (v y)
          rw [(fix y hy).1,(fix y hy).2]
      have diff := near.fderiv_eq.trans (parts x hW.1).2.1
      refine ⟨hW,diff,?_⟩
      rw [diff]
      have hn : x-c ≠ 0 := by
        intro eq
        simp [eq] at hx
        linarith
      exact smul_ne_zero (mul_pos (by norm_num) hk).ne' (fun e => hn (Euclidean.injective (e.trans (map_zero _).symm)))
end PositiveMembers

section Exterior
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- DERIVED complete input and Q2/Q3 witnesses for positive shell data in every
d≥2 and every calibration eC>0. The witnesses separate on the given half-radius
mark; the positive-density regional input is the same throughout D.
Shown for: every positive constant-density shell datum specified below, with d≥2. -/
theorem positive_exterior_problem {C G k z eC : ℝ} (hC : 0 < C) (hG : 0 < G)
    (hk : 0 < k) (hz : 0 < z) (heC : 0 < eC) (hd : 2 ≤ Module.finrank ℝ E) (c : E) :
    let D := shellDomain c k z
    let U := D ∩ {x | z < ‖x-c‖^2}
    let N := shellAmount (E := E) C G k
    let s := fun _ : E => (Euclidean : Ruler E)
    let v := shellVelocity c C k z
    let F := fun x => share C (s x) (v x)
    let rate := fun x => eC * Real.sqrt (F x)
    ∃ data : RoundExterior true C G c z eC D U N s v rate,
      ∃ e : E, ‖e‖ = 1 ∧ ∃ (S : ℝ → E → Ruler E) (V : ℝ → E → E),
      (∀ l, MatchesRoundExterior data (S l) (V l) ∧ ProperRoundOn c D (S l) (V l) N) ∧
      Function.Injective (fun l => S l (c+(Real.sqrt z/2) • e)) := by
  intro D U N s v F rate
  obtain ⟨sys,rv,rot,parts⟩ := positive_round_seed (z := z) hC hG hk c
  have sub : U ⊆ D := inter_subset_left
  have ho : IsOpen U := sys.domain.inter (isOpen_lt continuous_const
    (by fun_prop : Continuous (fun x : E => ‖x-c‖^2)))
  have reg : SliceSystem true C G U N s v := ⟨hC,ho,
    fun x hx => sys.symm x (sub hx),fun x hx => sys.pos x (sub hx),sys.hs.mono sub,sys.hv.mono sub,
    fun x hx => sys.spatial x (sub hx),fun x hx => sys.balance.1 x (sub hx),
    fun B hB => sys.balance.2 B (hB.trans sub)⟩
  have rs : ContDiffOn ℝ ∞ (fun x => (s x).toContinuousLinearMap) D := by
    dsimp only [s]; exact contDiffOn_const
  have rF : ContDiffOn ℝ ∞ F D := contDiffOn_const.sub (((rs.clm_apply rv).clm_apply rv).div_const _)
  have data : RoundExterior true C G c z eC D U N s v rate := by
    refine ⟨hz,heC,sub,fun x hx => hx.2,reg,rs.mono sub,rv.mono sub,?_,?_,?_⟩
    · intro A _
      obtain ⟨domain,sym,Nsym⟩ := rot A
      exact ⟨fun x => by
        change (x ∈ D ∧ z < ‖x-c‖^2) ↔ (c+A (x-c) ∈ D ∧ z < ‖c+A (x-c)-c‖^2)
        rw [add_sub_cancel_left,A.norm_map,domain x],
        fun x hx => sym x (sub hx), fun B hB => Nsym B (hB.trans sub)⟩
    · intro x hx
      have pos : 0 < F x := (mul_pos hk (sub_pos.mpr hx.2)).trans_eq (parts x hx.1).1.symm
      exact ⟨mul_pos heC (Real.sqrt_pos.mpr pos),by dsimp [rate]; rw [mul_pow,Real.sq_sqrt pos.le]⟩
    · intro x hx
      have hD : x ∈ D := by change 0 < ‖x-c‖^2 ∧ k*(‖x-c‖^2-z)<1; rw [hx]; simp [hz]
      let ray := fun t : ℝ => c + (1+t) • (x-c)
      have hr : Tendsto ray (𝓝[>] 0) (𝓝 x) := by
        have h : Continuous ray := by dsimp [ray]; fun_prop
        simpa [ray] using ((h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      have clos : x ∈ closure U := by
        apply mem_closure_of_tendsto hr
        filter_upwards [hr (sys.domain.mem_nhds hD),self_mem_nhdsWithin (s := Ioi (0:ℝ))]
          with t htd (ht : 0 < t)
        refine ⟨htd,?_⟩
        change z < ‖c + (1+t) • (x-c) - c‖^2
        rw [add_sub_cancel_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hx]
        exact lt_mul_of_one_lt_left hz (by nlinarith [sq_nonneg t])
      have hF0 : F x = 0 := by simpa [hx] using (parts x hD).1
      have hlim : Tendsto F (𝓝[U] x) (𝓝 0) := hF0 ▸
        ((rF.contDiffAt (sys.domain.mem_nhds hD)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      let p := fun y : E => (2*k) • Euclidean (y-c)
      have cp : Continuous p := (continuous_const (y := 2*k)).smul
        ((Euclidean (E := E)).continuous.comp (continuous_id.sub (continuous_const (y := c))))
      have eq : fderiv ℝ F =ᶠ[𝓝[U] x] p :=
        (show ∀ᶠ y in 𝓝[U] x, y ∈ U from self_mem_nhdsWithin).mono fun y hy => (parts y (sub hy)).2.1
      refine ⟨hD,clos,hlim,p x,?_,(cp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' eq.symm⟩
      have hn : x-c ≠ 0 := by intro e; simp [e] at hx; linarith
      exact smul_ne_zero (mul_pos (by norm_num) hk).ne' (fun q => hn (Euclidean.injective (q.trans (map_zero _).symm)))
  obtain ⟨_,_,_,⟨e,he⟩,ex⟩ := positive_round_continuations hC hG hk hz hd c
  obtain ⟨_,_,S,V,shared,_,inj⟩ := ex e he
  exact ⟨data,e,he,S,V,fun l => ⟨(shared l).1,fun A _ => (shared l).2.1 A⟩,inj⟩
end Exterior

/-! ### Q4. The falling analytic member on its own exterior -/

section InwardSeed
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Example II uses t=‖x−c‖² on the punctured domain. -/
def inwardM (C L t : ℝ) := -C * Real.sqrt L * t^(-(3/4):ℝ)
def inwardP (L t : ℝ) := 1 - L * t^(-(1/2):ℝ)
def inwardK (L t : ℝ) := (L/2) * t^(-(3/2):ℝ)
def inwardV (C L : ℝ) (c x : E) := inwardM C L (‖x-c‖^2) • (x-c)

/-- DERIVED scalar identities used to test the explicit seed. Shown for:
positive squared radius, positive C and L. -/
theorem inward_profiles {C L t : ℝ} (hC : 0<C) (hL : 0<L) (ht : 0<t) :
    ContDiffAt ℝ ω (inwardM C L) t ∧
    HasDerivAt (inwardP L) (inwardK L t) t ∧
    1-(inwardM C L t)^2*t/C^2 = inwardP L t ∧
    HasDerivAt (inwardK L) ((-3*L/4)*t^(-(5/2):ℝ)) t := by
  refine ⟨contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne ht.ne'), ?_, ?_, ?_⟩
  · have h := (hasDerivAt_const t (1:ℝ)).sub
      ((Real.hasDerivAt_rpow_const (p := -(1/2)) (Or.inl ht.ne')).const_mul L)
    convert h using 1 <;> first | rfl | (norm_num [inwardK]; ring)
  · have hpow : (t^(-(3/4):ℝ))^2 * t = t^(-(1/2):ℝ) := by
      calc
        _ = (t^(-(3/4):ℝ) * t^(-(3/4):ℝ)) * t^(1:ℝ) := by rw [sq, Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add ht, ← Real.rpow_add ht]; norm_num
    unfold inwardM inwardP
    rw [mul_pow, mul_pow, neg_sq, Real.sq_sqrt hL.le, ← hpow]
    field_simp
  · have h := (Real.hasDerivAt_rpow_const (p := -(3/2)) (Or.inl ht.ne')).const_mul (L/2)
    convert h using 1 <;> first | rfl | (norm_num; ring)

/-- DERIVED divergence on the punctured domain. Shown for: every finite
dimension, with zero divergence in exactly dimension three when L>0. -/
theorem inward_divergence {C L : ℝ} (hC : 0<C) (hL : 0<L) (c x : E) (hx : x ≠ c) :
    div (fun y => inwardK L (‖y-c‖^2) • (y-c)) x =
       ((Module.finrank ℝ E : ℝ)-3)*inwardK L (‖x-c‖^2) := by
  let t := ‖x-c‖^2
  have ht : 0<t := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  rw [radial_div c x _ (inward_profiles hC hL ht).2.2.2]
  change _ + 2*t*((-3*L/4)*t^(-(5/2):ℝ)) = _
  have hpow : t*t^(-(5/2):ℝ) = t^(-(3/2):ℝ) := by
    calc
      _ = t^(1:ℝ)*t^(-(5/2):ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add ht]; norm_num
  change _ * inwardK L t + _ = _ * inwardK L t
  unfold inwardK
  linear_combination (-3*L/2) * hpow

/-- DERIVED. Shown for: the explicit analytic inward member, in any finite
dimension and at every x≠c. Its velocity is the Euclidean gradient of
−2 C √L (‖x−c‖²)^(1/4). hC,hL are its chosen positive numerical parameters. -/
theorem inward_analytic_gradient {C L : ℝ} (hC : 0<C) (hL : 0<L)
    (c x : E) (hx : x ≠ c) :
    AnalyticAt ℝ (inwardV C L c) x ∧
    HasGradientAt (fun y : E => (-2*C*Real.sqrt L)*(‖y-c‖^2)^(1/4:ℝ))
      (inwardV C L c x) x := by
  have ht : 0<‖x-c‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hq : ContDiff ℝ ω (fun y : E => ‖y-c‖^2) := (contDiff_id.sub contDiff_const).norm_sq ℝ
  refine ⟨(((inward_profiles hC hL ht).1.comp x hq.contDiffAt).smul
    (contDiffAt_id.sub contDiffAt_const)).analyticAt, ?_⟩
  apply hasGradientAt_iff_hasFDerivAt.mpr
  have h := ((Real.hasDerivAt_rpow_const (p := 1/4) (Or.inl ht.ne')).const_mul
    (-2*C*Real.sqrt L)).comp_hasFDerivAt x (radius_sq_derivative c x)
  change HasFDerivAt _ (Euclidean (inwardM C L (‖x-c‖^2) • (x-c))) x
  rw [map_smul]
  convert h using 1 <;> first | rfl | (rw [smul_smul]; congr 1; norm_num [inwardM]; ring)

/-- DERIVED. Shown for: Example II, arbitrary centre c, dim E=3, C,L>0
and any G, on the entire punctured space with supplied N(B)=0. HC, HZ and
the regional balance remain UNTRACED as statements about physical membership.
The integral uses the classical smooth divergence only on the punctured space. -/
theorem inward_vacuum_data {C L G : ℝ} (hC : 0<C) (hL : 0<L)
    (h3 : Module.finrank ℝ E = 3) (c : E) :
    SliceSystem true C G ({c}ᶜ) (fun _ => 0) (fun _ => Euclidean) (inwardV C L c) ∧
    ∀ x : E, x ≠ c →
      let F := fun y => share C Euclidean (inwardV C L c y)
      let β := beta (fun _ => Euclidean) (inwardV C L c)
      F x = 1-L/‖x-c‖ ∧ fderiv ℝ F x = (2*inwardK L (‖x-c‖^2)) • Euclidean (x-c) ∧
      (∀ u, curlV β x u = 0) ∧
      ∀ u w, fderiv ℝ F x u * β x w = fderiv ℝ F x w * β x u := by
  let U : Set E := {c}ᶜ
  have ht (x : E) (hx : x ∈ U) : 0<‖x-c‖^2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hs := radial_seed (G := G) hC c U isClosed_singleton.isOpen_compl
    (inwardM C L) (inwardP L) (inwardK L) (fun _ => 0)
    (fun x hx => (inward_profiles hC hL (ht x hx)).1.of_le (by simp))
    (fun x hx => (inward_profiles hC hL (ht x hx)).2.1)
    (fun x hx => (inward_profiles hC hL (ht x hx)).2.2.1)
  have hN : currentTotals C G U (fun x => inwardK L (‖x-c‖^2) • (x-c)) (fun _ => 0) := by
    refine ⟨fun x hx => ?_, fun B hB _ hmeas => ?_⟩
    · exact (((inward_profiles hC hL (ht x hx)).2.2.2.comp_hasFDerivAt x
        (radius_sq_derivative c x)).smul ((hasFDerivAt_id x).sub_const c)).differentiableAt
    · have heq : EqOn (div fun y => inwardK L (‖y-c‖^2) • (y-c)) (fun _ => 0) B := by
        intro x hx
        rw [inward_divergence hC hL c x (hB hx), h3]
        norm_num
      exact ⟨(integrableOn_congr_fun heq hmeas).2 (by simp),
        by rw [setIntegral_congr_fun hmeas heq]; simp⟩
  refine ⟨(hs hN).1, fun x hx => ?_⟩
  refine ⟨?_,((hs hN).2.2 x hx).2⟩
  trans inwardP L (‖x-c‖^2)
  · exact ((hs hN).2.2 x hx).1
  unfold inwardP
  rw [Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _), div_eq_mul_inv]

/-- DERIVED. Shown for: the explicit seed and zero supplied regional source. -/
theorem inward_vacuum_system {C L G : ℝ} (hC : 0<C) (hL : 0<L)
    (h3 : Module.finrank ℝ E = 3) (c : E) :
    SliceSystem true C G ({c}ᶜ) (fun _ => 0) (fun _ => Euclidean) (inwardV C L c) ∧
    ∀ x : E, x ≠ c → share C Euclidean (inwardV C L c x) = 1 - L / ‖x-c‖ :=
  ⟨(inward_vacuum_data hC hL h3 c).1, fun x hx => ((inward_vacuum_data (G := G) hC hL h3 c).2 x hx).1⟩

/-- DERIVED. Shown for: every positive radius of the inward seed. The field
points towards c and its magnitude is exactly C√(L/r). The zero sphere of
the share occurs at r=L and its radial derivative is L/r² there and elsewhere. -/
theorem inward_radial_data {C L r : ℝ} (hC : 0<C) (hL : 0<L) (hr : 0<r) :
    inwardM C L (r^2)*r = -C*Real.sqrt (L/r) ∧
    (1 - L/r = 0 ↔ r=L) ∧ HasDerivAt (fun z : ℝ => 1-L/z) (L/r^2) r := by
  have hM : inwardM C L (r^2) < 0 := by
    unfold inwardM
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hC) (Real.sqrt_pos.2 hL))
      (Real.rpow_pos_of_pos (sq_pos_of_pos hr) _)
  have hsq := (inward_profiles hC hL (sq_pos_of_pos hr)).2.2.1
  rw [inwardP, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le] at hsq
  refine ⟨?_, ?_, ?_⟩
  · have hrad : (inwardM C L (r^2)*r)^2 = (C*Real.sqrt (L/r))^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hL.le hr.le)]
      field_simp at hsq ⊢
      linarith
    have hneg := mul_neg_of_neg_of_pos hM hr
    have hpos := mul_pos hC (Real.sqrt_pos.2 (div_pos hL hr))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrad with eq | eq <;> linarith
  · constructor
    · intro h
      have h' : L/r=1 := by linarith
      simpa using ((div_eq_iff hr.ne').mp h').symm
    · rintro rfl; simp [hr.ne']
  · have h := (hasDerivAt_const r (1:ℝ)).sub
      ((hasDerivAt_const r L).div (hasDerivAt_id r) hr.ne')
    convert h using 1 <;> first | rfl | (simp; ring)

/-- DERIVED gradient regularity. Shown for: every r>0 in this three-dimensional
seed, including the sphere r=L. There the signed radial derivative is 1/L. -/
theorem inward_regular {C L : ℝ} (hC : 0<C) (hL : 0<L) (h3 : Module.finrank ℝ E = 3)
    (c x : E) (hx : x ≠ c) :
    fderiv ℝ (fun y => share C Euclidean (inwardV C L c y)) x ≠ 0 ∧
      HasDerivAt (fun r : ℝ => 1-L/r) (1/L) L := by
  refine ⟨?_, ?_⟩
  · rw [((inward_vacuum_data (G := 1) hC hL h3 c).2 x hx).2.1]
    have ht : 0 < ‖x-c‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
    have hk : 0 < 2*inwardK L (‖x-c‖^2) := by
      unfold inwardK
      positivity
    have hu : Euclidean (x-c) ≠ 0 := fun h =>
      sub_ne_zero.mpr hx ((Euclidean (E := E)).injective (by simpa using h : Euclidean (x-c)=Euclidean 0))
    exact smul_ne_zero hk.ne' hu
  · convert (inward_radial_data hC hL hL).2.2 using 1
    field_simp

end InwardSeed

section InwardMatch
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- DERIVED covariance of the given analytic seed and its zero regional input.
Shown for: every orthogonal map about the actual centre. -/
theorem inward_round (C L : ℝ) (c : E) : RoundOn c ({c}ᶜ) (fun _ => Euclidean)
    (inwardV C L c) (fun _ => 0) := by
  intro A
  refine ⟨fun x => ?_, fun x _ => ⟨?_,fun u w => ?_⟩, fun _ _ => rfl⟩
  · change x ≠ c ↔ c + A (x-c) ≠ c
    simp [sub_eq_zero]
  · simp only [inwardV,add_sub_cancel_left, A.norm_map, map_smul]
  · change inner ℝ (A u) (A w) = inner ℝ u w
    exact A.inner_map_map u w

/-- DERIVED. Shown for: a single prescribed Example II exterior in dimension
three, on the full punctured domain, with N(B)=0 at every moment of the
stationary seed. Each real amplitude gives a smooth round continuation.
Rods separate at r=L/2. The same exterior and the whole r>2L/3 collar are
fixed, and every member has exactly the sphere r=L as its zero. -/
theorem inward_matched {C L G : ℝ} (hC : 0<C) (hL : 0<L)
    (h3 : Module.finrank ℝ E = 3) (c : E) :
    ∃ z : E, ‖z-c‖ = L/2 ∧ ∃ (S : ℝ → E → Ruler E) (V : ℝ → E → E),
      (∀ lam, Continues true C G ({c}ᶜ) {x | L<‖x-c‖} (fun _ => 0)
          (fun _ => Euclidean) (inwardV C L c) (S lam) (V lam) ∧
        RoundOn c ({c}ᶜ) (S lam) (V lam) (fun _ => 0) ∧
        ∀ x ≠ c, (2*L/3 < ‖x-c‖ → S lam x = Euclidean ∧ V lam x = inwardV C L c x) ∧
          (share C (S lam x) (V lam x) = 0 ↔ ‖x-c‖=L) ∧
          (‖x-c‖=L → fderiv ℝ (fun y => share C (S lam y) (V lam y)) x ≠ 0)) ∧
      (∀ u ≠ 0, StrictMono (fun lam => S lam z u u)) ∧
      Function.Injective (fun lam => S lam z) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u,hu⟩ := exists_norm_eq E (by positivity : 0≤L/2)
  let z := c+u
  have hz : ‖z-c‖=L/2 := by simpa [z] using hu
  have hz' : z ≠ c := by intro he; rw [he,sub_self,norm_zero] at hz; linarith
  have data := inward_vacuum_data (G := G) hC hL h3 c
  let D : Set E := {c}ᶜ
  let U : Set E := {x | L<‖x-c‖}
  let F := fun x => share C Euclidean (inwardV C L c x)
  have eqF (x : E) (hx : x ∈ D) : F x = 1 - L/‖x-c‖ := (data.2 x hx).1
  have npos (x : E) (hx : x ∈ D) : 0<‖x-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hUD : U ⊆ D := by
    intro x hx hxc
    change x=c at hxc
    change L<‖x-c‖ at hx
    simp [hxc, hL.not_gt] at hx
  have rv : ContDiffOn ℝ ∞ (inwardV C L c) D := fun x hx =>
    ((inward_analytic_gradient hC hL c x hx).1.contDiffAt).contDiffWithinAt
  have fsmall (x : E) (hx : x ∈ D) : F x < 1 := by
    rw [eqF x hx]; linarith [div_pos hL (npos x hx)]
  have fext (x : E) (hx : x ∈ U) : -(1/2:ℝ) ≤ F x := by
    rw [eqF x (hUD hx)]
    linarith [(div_lt_one (npos x (hUD hx))).mpr hx]
  have fz : F z < -(1/2:ℝ) := by rw [eqF z hz',hz]; field_simp; linarith
  obtain ⟨S,V,spec,mono,inj⟩ := round_matched_family c data.1 contDiffOn_const rv
    (inward_round C L c) hUD (by norm_num : -(1/2:ℝ)<0) hz' fsmall fext fz
    (fun x hx => (data.2 x hx).2.2.1) (fun x hx => (data.2 x hx).2.2.2)
  refine ⟨z,hz,S,V,fun lam => ⟨(spec lam).1,(spec lam).2.1, fun x hx => ?_⟩,mono,inj⟩
  have h := (spec lam).2.2.2 x hx
  refine ⟨fun hr => h.1 ?_, h.2.1.trans ?_, fun hLx => ?_⟩
  · change -(1/2:ℝ) ≤ F x
    rw [eqF x hx]
    have hh : L/‖x-c‖ < 3/2 := (div_lt_iff₀ (npos x hx)).mpr (by linarith)
    linarith
  · change F x = 0 ↔ _
    rw [eqF x hx]
    exact (inward_radial_data hC hL (npos x hx)).2.1
  · have hzF : F x=0 := by rw [eqF x hx,hLx]; simp [hL.ne']
    have hc : x ∈ {y | y ∈ D ∧ -(1/2:ℝ)<F y} := ⟨hx,by rw [hzF]; norm_num⟩
    have ee : (fun y => share C (S lam y) (V lam y)) =ᶠ[𝓝 x] F := by
      filter_upwards [(spec lam).2.2.1.eventually_mem hc] with y hy
      obtain ⟨hs,hv⟩ := ((spec lam).2.2.2 y hy.1).1 hy.2.le
      change share C (S lam y) (V lam y) = share C Euclidean (inwardV C L c y)
      rw [hs,hv]
    rw [ee.fderiv_eq]
    exact (inward_regular hC hL h3 c x hx).1

/-- DERIVED identity theorem; physical analyticity beyond the zero is an
additional UNTRACED condition. Shown for: an analytic candidate agreeing
with the inward seed on the given open exterior, in dimension three. -/
theorem inward_unique_analytic {C L : ℝ} (hC : 0<C) (hL : 0<L)
    (h3 : Module.finrank ℝ E = 3) (c : E) (s : E → Ruler E) (v : E → E)
    (ha : AnalyticOnNhd ℝ (fun y => ((s y).toContinuousLinearMap,v y)) ({c}ᶜ))
    (he : ∀ x : E, L<‖x-c‖ → s x = Euclidean ∧ v x = inwardV C L c x) :
    ∀ x ≠ c, s x = Euclidean ∧ v x = inwardV C L c x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hconn := (isConnected_compl_singleton_of_one_lt_rank
    (by rw [← Module.finrank_eq_rank ℝ E, h3]; norm_num) c).isPreconnected
  obtain ⟨u,hu⟩ := exists_norm_eq E (by positivity : 0≤2*L)
  let p := c+u
  have hp : L<‖p-c‖ := by simp [p,hu]; linarith
  have hn : p∈({c}ᶜ : Set E) := by intro hp'; change p=c at hp'; rw [hp',sub_self,norm_zero] at hp; linarith
  have hb : AnalyticOnNhd ℝ (fun y : E => ((Euclidean (E := E)).toContinuousLinearMap,
      inwardV C L c y)) ({c}ᶜ) := fun y hy =>
    analyticAt_const.prod (inward_analytic_gradient hC hL c y hy).1
  have ho : IsOpen {x : E | L<‖x-c‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have ee := ha.eqOn_of_preconnected_of_eventuallyEq hb hconn hn
    ((ho.eventually_mem hp).mono fun y hy => by dsimp; rw [(he y hy).1,(he y hy).2])
  intro x hx
  have e := ee hx
  refine ⟨?_,congrArg Prod.snd e⟩
  apply ContinuousLinearEquiv.ext
  funext u
  exact DFunLike.congr_fun (congrArg Prod.fst e) u
/-- Regional datum for a prescribed central amount. Only regions in the
punctured domain enter the smooth equations; their supplied amount is zero. -/
def centralAmount (c : E) (M : ℝ) (B : Set E) : ℝ := by
  classical
  exact if c ∈ B then M else 0

/-- DERIVED on the puncture. Shown for: every central amount M and any pair
of round smooth continuing fields. No boundary relation between M and L is
used by this transfer, since each tested B excludes c. -/
theorem central_source_transfer {C G M : ℝ} {c : E} {U : Set E}
    {s₀ s : E → Ruler E} {v₀ v : E → E}
    (h : Continues true C G ({c}ᶜ) U (fun _ => 0) s₀ v₀ s v)
    (hr : RoundOn c ({c}ᶜ) s v (fun _ => 0)) :
    Continues true C G ({c}ᶜ) U (centralAmount c M) s₀ v₀ s v ∧
    RoundOn c ({c}ᶜ) s v (centralAmount c M) := by
  have hzero (B : Set E) (hB : B ⊆ {c}ᶜ) : centralAmount c M B = 0 :=
    ite_eq_right (fun hc => hB hc rfl)
  refine ⟨⟨{h.1 with balance := ?_}, h.2⟩, ?_⟩
  · refine ⟨h.1.balance.1, fun B hB hb hm => ?_⟩
    dsimp only
    rw [hzero B hB]
    exact h.1.balance.2 B hB hb hm
  · intro A
    obtain ⟨hh, he, _⟩ := hr A
    refine ⟨hh,he,fun B hB => ?_⟩
    rw [hzero B hB, hzero _ (by
      rintro y ⟨x,hx,rfl⟩
      exact (hh x).mp (hB hx))]

/-- DERIVED. Shown for: Example II with any real central M (every tested
region avoids c, so M enters no equation and 0 < M is unused: CHECK A1),
a common exterior and identical amounts, zero, on every tested region.
At r=L/2 each nonzero-rod reading separates the members. -/
theorem inward_central_matched {C L G M : ℝ} (hC : 0<C) (hL : 0<L)
    (_hM : 0<M) (h3 : Module.finrank ℝ E = 3) (c : E) :
    ∃ z : E, ‖z-c‖=L/2 ∧ ∃ (S : ℝ → E → Ruler E) (V : ℝ → E → E),
      (∀ lam, Continues true C G ({c}ᶜ) {x | L<‖x-c‖} (centralAmount c M)
          (fun _ => Euclidean) (inwardV C L c) (S lam) (V lam) ∧
        RoundOn c ({c}ᶜ) (S lam) (V lam) (centralAmount c M) ∧
        ∀ x ≠ c, (2*L/3 < ‖x-c‖ → S lam x = Euclidean ∧ V lam x = inwardV C L c x) ∧
          (share C (S lam x) (V lam x) = 0 ↔ ‖x-c‖=L) ∧
          (‖x-c‖=L → fderiv ℝ (fun y => share C (S lam y) (V lam y)) x ≠ 0)) ∧
      (∀ u ≠ 0, StrictMono (fun lam => S lam z u u)) ∧ Function.Injective (fun lam => S lam z) := by
  obtain ⟨z,hz,S,V,h,m,i⟩ := inward_matched (G := G) hC hL h3 c
  refine ⟨z,hz,S,V,fun lam => ?_,m,i⟩
  have p := central_source_transfer (M := M) (h lam).1 (h lam).2.1
  exact ⟨p.1,p.2,(h lam).2.2⟩

end InwardMatch

section
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Q4 member of the very same set as inward_central_matched. The regional
datum is positive at the centre and its restriction to the entire smooth
puncture vanishes. The existence of this member is independent of uniqueness. -/
example {C L G M : ℝ} (hC : 0<C) (hL : 0<L)
    (h3 : Module.finrank ℝ E = 3) (c : E) :
    Continues true C G ({c}ᶜ) {x | L<‖x-c‖} (centralAmount c M)
      (fun _ => Euclidean) (inwardV C L c) (fun _ => Euclidean) (inwardV C L c) := by
  refine (central_source_transfer (M := M) ?_ (inward_round C L c)).1
  refine ⟨(inward_vacuum_system hC hL h3 c).1,contDiffOn_const,?_,fun _ _ => rfl,fun _ _ => rfl⟩
  exact fun x hx => (inward_analytic_gradient hC hL c x hx).1.contDiffAt.contDiffWithinAt

end

section StationaryMoments
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Shown for: every stationary slice on its entire open spatial domain,
in either spatial class, with its original regional amounts on every cut.
DERIVED by pullback of C² regularity along the spatial projection; the
slice premises HC, the spatial equation and balance retain their labels
(UNTRACED beyond their independent derivations). -/
theorem SliceSystem.stationary_allMoments {full : Bool} {C G : ℝ} {D : Set E}
    {N : Set E → ℝ} {s : E → Ruler E} {v : E → E} (h : SliceSystem full C G D N s v) :
    AllMoments full C G ((univ : Set ℝ) ×ˢ D) (fun _ => N)
      (fun p => s p.2) (fun p => v p.2) := by
  have maps : MapsTo Prod.snd ((univ : Set ℝ) ×ˢ D) D := fun _ hp => hp.2
  refine ⟨isOpen_univ.prod h.domain,h.hs.comp contDiff_snd.contDiffOn maps,
    h.hv.comp contDiff_snd.contDiffOn maps,?_⟩
  intro T
  simpa only [mem_prod,mem_univ,true_and,ofPred_mem_eq] using h

/-- Shown for: every member of the positive-density family on ℝ×D,
for any allowed centre and unit ray. The same member matches the common
exterior and has the displayed regional amount on every moment. DERIVED
on the same conditional HC/HZ and balance premises as its slice theorem. -/
example {C G k z : ℝ} (hC : 0 < C) (hG : 0 < G) (hk : 0 < k) (hz : 0 < z)
    (hd : 2 ≤ Module.finrank ℝ E) (c e : E) (he : ‖e‖ = 1) :
    let D := shellDomain c k z
    let U := D ∩ {x | z < ‖x-c‖^2}
    let N := shellAmount (E := E) C G k
    let p := c + (Real.sqrt z/2) • e
    ∃ (S : ℝ → E → Ruler E) (V : ℝ → E → E),
      (∀ l, Continues true C G D U N (fun _ => Euclidean) (shellVelocity c C k z) (S l) (V l) ∧
        AllMoments true C G ((univ : Set ℝ) ×ˢ D) (fun _ => N)
          (fun q => S l q.2) (fun q => V l q.2)) ∧ Function.Injective (fun l => S l p) := by
  intro D U N p
  have h := positive_round_continuations hC hG hk hz hd c
  obtain ⟨_,_,S,V,hSV,_,hinj⟩ := h.2.2.2.2 e he
  exact ⟨S,V,fun l => ⟨(hSV l).1,(hSV l).1.1.stationary_allMoments⟩,hinj⟩

/-- Shown for: Example II in dimension three, every centre, and every
positive central amount M on its punctured domain at every time (its sign is unused: one family serves every real M, CHECK-PAST-ZERO-5A, CHECK A1). DERIVED on the
same conditional HC/HZ and balance premises and the stated exterior.
The marked inner rulers distinguish the very same time-independent members. -/
example {C L G M : ℝ} (hC : 0<C) (hL : 0<L) (hM : 0<M) (h3 : Module.finrank ℝ E = 3) (c : E) :
    ∃ p : E, ‖p-c‖=L/2 ∧ ∃ (S : ℝ → E → Ruler E) (V : ℝ → E → E),
      (∀ l, Continues true C G ({c}ᶜ) {x | L<‖x-c‖} (centralAmount c M)
          (fun _ => Euclidean) (inwardV C L c) (S l) (V l) ∧
        AllMoments true C G ((univ : Set ℝ) ×ˢ ({c}ᶜ : Set E))
          (fun _ => centralAmount c M) (fun q => S l q.2) (fun q => V l q.2)) ∧
        Function.Injective (fun l => S l p) := by
  obtain ⟨p,hp,S,V,hSV,_,hinj⟩ := inward_central_matched (G := G) (M := M) hC hL hM h3 c
  exact ⟨p,hp,S,V,fun l => ⟨(hSV l).1,(hSV l).1.1.stationary_allMoments⟩,hinj⟩
end StationaryMoments

/-! ### R. Sign reversal, path clocks and passage in the reversed account -/

section Orientation
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- K3. DERIVED algebra from the slice definitions for every s,v,N.
Shown for: every choice of regions and fields in the slice formulation. -/
theorem velocity_sign_symmetry (C G : ℝ) (U : Set E) (s : E → Ruler E)
    (v : E → E) (N : Set E → ℝ) :
    (∀ x, share C (s x) (-v x) = share C (s x) (v x)) ∧
    (∀ x, curlV (beta s (-v)) x (-v x) = curlV (beta s v) x (v x)) ∧
    Q C s (-v) = Q C s v ∧
    (familyTotals C G U s (-v) N ↔ familyTotals C G U s v N) := by
  have hf (x : E) : share C (s x) (-v x) = share C (s x) (v x) := by simp [share]
  have hb : beta s (-v) = -beta s v := by ext x; simp [beta]
  have hd (x : E) : curlV (beta s (-v)) x (-v x) = curlV (beta s v) x (v x) := by
    ext z
    simp [curlV, hb, fderiv_neg, ContinuousLinearMap.flip_apply, sub_eq_add_neg]
  have hq : Q C s (-v) = Q C s v := by
    funext x
    simp only [Q, Pi.neg_apply, hf, hd]
  exact ⟨hf, hd, hq, by simp only [familyTotals, hq]⟩

example (G : ℝ) (w : E) (N : Set E → ℝ) :
    familyTotals 1 G univ (fun _ => Euclidean) (-(fun _ : E => w)) N ↔
      familyTotals 1 G univ (fun _ => Euclidean) (fun _ : E => w) N :=
  (velocity_sign_symmetry 1 G univ (fun _ => Euclidean) (fun _ : E => w) N).2.2.2

/-- K3. DERIVED involution on the whole slice system, including either
spatial equation. h is a solution of exactly that system. At h0 the pair
has distinct oriented velocities in a fixed time direction.
Shown for: every member of either spatial class, stationary or evaluated on a single T cut. -/
theorem opposite_solution {C G : ℝ} {D : Set E} {full : Bool} {N : Set E → ℝ}
    {s : E → Ruler E} {v : E → E} (h : SliceSystem full C G D N s v) :
    SliceSystem full C G D N s (-v) ∧
      ∀ x, share C (s x) (v x) = 0 → (-v) x ≠ v x := by
  obtain ⟨hf,_,_,hbal⟩ := velocity_sign_symmetry C G D s v N
  have hF : (fun y => share C (s y) ((-v) y)) = fun y => share C (s y) (v y) := funext hf
  have hb : beta s (-v) = -beta s v := by ext x; simp [beta]
  have flip (x u : E) : defect (fun y => share C (s y) ((-v) y)) (beta s (-v)) x u =
      -defect (fun y => share C (s y) (v y)) (beta s v) x u := by
    rw [hF, hb]
    ext z
    simp [defect, curlV, ContinuousLinearMap.flip_apply, fderiv_neg, smul_eq_mul]
    ring
  refine ⟨⟨h.hC,h.domain,h.symm,h.pos,h.hs,h.hv.neg,?_,hbal.2 h.balance⟩, ?_⟩
  · intro x hx u hu
    rw [flip]
    rcases hu with hh | he
    · simp [h.spatial x hx u (Or.inl hh)]
    · subst u
      have eq := h.spatial x hx (v x) (Or.inr rfl)
      ext z
      have hz := DFunLike.congr_fun eq z
      simp [defect, curlV, ContinuousLinearMap.flip_apply, smul_eq_mul] at hz ⊢
      linarith
  · intro x h0 he
    have hz := congrArg (s x (v x)) he
    change s x (v x) (-v x) = _ at hz
    rw [map_neg] at hz
    have hzero : s x (v x) (v x) = 0 := by linarith
    simp [share,hzero] at h0

end Orientation

/-- DERIVED for a stationary C¹ family in any finite dimension with a
differentiable share F. At z, the named outward orientation dF(V)>0 is HV.
HC supplies the fields and family clock; HP admits the comoving path w=0.
Registration is a separate UNTRACED assumption about delivery and response.
Shown for: local family paths on every stationary outward transverse patch. -/
theorem outward_family_crossing [FiniteDimensional ℝ E]
    (F : E → ℝ) (v : E → E) (z : E) (t : ℝ)
    (hv : ContDiffAt ℝ 1 v z) (hf : DifferentiableAt ℝ F z)
    (hz : F z = 0) (hout : 0 < fderiv ℝ F z (v z)) :
    ∃ p : ℝ → E, p t = z ∧ (∀ᶠ u in 𝓝 t, HasDerivAt p (v (p u)) u) ∧
      ∀ᶠ u in 𝓝 t, (F (p u) < 0 ↔ u < t) ∧ (0 < F (p u) ↔ t < u) := by
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨p,hp,ε,hε,hp'⟩ := hv.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t
  have near := Ioo_mem_nhds (show t-ε<t by linarith) (show t<t+ε by linarith)
  have vel : ∀ᶠ u in 𝓝 t, HasDerivAt p (v (p u)) u := Filter.mem_of_superset near (fun u hu => hp' u hu)
  have df : HasFDerivAt F (fderiv ℝ F z) (p t) := hp ▸ hf.hasFDerivAt
  have dh := df.comp_hasDerivAt t vel.self_of_nhds
  have pos : 0 < deriv (F ∘ p) t := by rw [dh.deriv,hp]; exact hout
  have sig := eventually_nhdsWithin_sign_eq_of_deriv_pos pos (show (F ∘ p) t=0 by simpa [hp] using hz)
  refine ⟨p,hp,vel,?_⟩
  filter_upwards [sig] with u hu
  change SignType.sign (F (p u)) = SignType.sign (u-t) at hu
  constructor
  · rw [← sign_eq_neg_one_iff,hu,sign_eq_neg_one_iff,sub_neg]
  · rw [← sign_eq_one_iff,hu,sign_eq_one_iff,sub_pos]

namespace OutwardRadial

def speed (C : ℝ) (a v u : ℝ → ℝ) (r : ℝ) : ℝ :=
  v r + C * u r / a r

def rate (u : ℝ → ℝ) (r : ℝ) := Real.sqrt (1 - (u r)^2)

/-- DERIVED by change of variables on the image of a finite path. Shown for:
a continuous stationary speed S without a zero along the segment and a continuous
clock rate W. The radial and clock derivative identities are explicit hypotheses. -/
theorem quadrature {t₀ t₁ : ℝ} {r τ S W : ℝ → ℝ}
    (hr : ∀ t ∈ uIcc t₀ t₁, HasDerivAt r (S (r t)) t)
    (hτ : ∀ t ∈ uIcc t₀ t₁, HasDerivAt τ (W (r t)) t)
    (hS : ContinuousOn S (r '' uIcc t₀ t₁))
    (hW : ContinuousOn W (r '' uIcc t₀ t₁))
    (hn : ∀ x ∈ r '' uIcc t₀ t₁, S x ≠ 0) :
    τ t₁ - τ t₀ = ∫ x in r t₀..r t₁, W x / S x := by
  have hrc := HasDerivAt.continuousOn hr
  have maps : MapsTo r (uIcc t₀ t₁) (r '' uIcc t₀ t₁) := mapsTo_image _ _
  have hS' := hS.comp hrc maps
  have hW' := hW.comp hrc maps
  rw [← intervalIntegral.integral_comp_mul_deriv' (g := fun x => W x / S x) hr hS' (hW.div hS hn)]
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hτ (hW'.intervalIntegrable)]
  apply intervalIntegral.integral_congr
  intro t ht
  change W (r t) = W (r t) / S (r t) * S (r t)
  rw [div_mul_cancel₀ _ (hn _ (maps ht))]

/-- DERIVED from the radial split and the nonnegative clock root, conditional on
their validity on the path (UNTRACED if extended beyond the established domain).
Shown for: stationary round radial segments with signed relative fraction u(r),
nonzero radial speed and continuous coefficients along the image. -/
theorem travel_times {C t₀ t₁ : ℝ} {r τ a v u : ℝ → ℝ}
    (hr : ∀ t ∈ uIcc t₀ t₁, HasDerivAt r (speed C a v u (r t)) t)
    (hτ : ∀ t ∈ uIcc t₀ t₁, HasDerivAt τ (rate u (r t)) t)
    (hS : ContinuousOn (speed C a v u) (r '' uIcc t₀ t₁))
    (hu : ContinuousOn (rate u) (r '' uIcc t₀ t₁))
    (hn : ∀ x ∈ r '' uIcc t₀ t₁, speed C a v u x ≠ 0) :
    (t₁ - t₀ = ∫ x in r t₀..r t₁, 1 / speed C a v u x) ∧
    (τ t₁ - τ t₀ = ∫ x in r t₀..r t₁, rate u x / speed C a v u x) := by
  exact ⟨quadrature (τ := id) (W := fun _ => 1) hr (fun t _ => hasDerivAt_id t)
    hS continuousOn_const hn, quadrature hr hτ hS hu hn⟩

/-- DERIVED pointwise. Shown for: the comoving member and the two radial null
members of the split. Integrating these rates gives respectively Δτ=ΔT and Δτ=0. -/
theorem distinguished_rates (C : ℝ) (a v : ℝ → ℝ) (r : ℝ) :
    (speed C a v (fun _ => 0) r = v r ∧ rate (fun _ => 0) r = 1) ∧
    (speed C a v (fun _ => 1) r = v r + C / a r ∧ rate (fun _ => 1) r = 0) ∧
    (speed C a v (fun _ => -1) r = v r - C / a r ∧ rate (fun _ => -1) r = 0) := by
  simp [speed, rate, sub_eq_add_neg, neg_div]

/-- DERIVED from a positive ruler and the local speed bound. Shown for:
any instantaneous radial relative fraction u≥−1. -/
theorem min_speed {C a v u : ℝ} (hC : 0 < C) (ha : 0 < a) (hu : -1 ≤ u) :
    v - C / a ≤ v + C * u / a := by
  have h := (div_le_div_iff_of_pos_right ha).2 (mul_le_mul_of_nonneg_left hu hC.le)
  simpa [sub_eq_add_neg, neg_div] using add_le_add_left h v

/-- DERIVED by an integrating factor. Shown for: every differentiable path
on a finite interval satisfying r' ≥ −K(r−R); continuity suffices at either
endpoint. The exponential comparison is mathematical. -/
theorem barrier {b e R K : ℝ} {r s : ℝ → ℝ} (hbe : b ≤ e)
    (hc : ContinuousOn r (Icc b e))
    (hd : ∀ t ∈ Ioo b e, HasDerivAt r (s t) t)
    (hl : ∀ t ∈ Ioo b e, -K * (r t - R) ≤ s t) :
    Real.exp (K * b) * (r b - R) ≤ Real.exp (K * e) * (r e - R) := by
  let w := fun t : ℝ => Real.exp (K * t) * (r t - R)
  have hm : MonotoneOn w (Icc b e) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hc.sub continuousOn_const))
      (f' := fun t => Real.exp (K * t) * (K * (r t - R) + s t))
    · intro t ht
      rw [interior_Icc] at ht
      have h := (((hasDerivAt_id t).const_mul K).exp).mul ((hd t ht).sub_const R)
      change HasDerivWithinAt (fun x : ℝ => Real.exp (K*x)*(r x-R)) _ _ t
      convert h.hasDerivWithinAt using 1 <;> first | rfl | (simp; ring)
    · intro t ht
      rw [interior_Icc] at ht
      exact mul_nonneg (Real.exp_pos _).le (by linarith [hl t ht])
  exact hm ⟨le_rfl, hbe⟩ ⟨hbe, le_rfl⟩ hbe

/-- DERIVED from differentiability at a stationary zero of the minimum radial
speed m=v−C/a. Shown for: a whole neighborhood on the exterior side,
including regular zeros. IMPORT mathematical theorem: differentiability gives
the local Big-O estimate on increments. -/
theorem zero_lower_bound {m : ℝ → ℝ} {R : ℝ} (h : DifferentiableAt ℝ m R)
    (hz : m R = 0) :
    ∃ K : ℝ, ∀ᶠ x in 𝓝 R, R ≤ x → -K * (x - R) ≤ m x := by
  obtain ⟨K,hK⟩ := h.isBigO_sub.bound
  refine ⟨K, ?_⟩
  filter_upwards [hK] with x hx hxR
  simp only [hz, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxR)] at hx
  linarith [neg_abs_le (m x)]

/-- DERIVED from the radial split (UNTRACED on any physically untraced
extension), the bound u≥−1 and the local lower linear bound supplied by
zero_lower_bound. Shown for: any finite path segment inside this neighborhood
with initial r>R; the endpoint remains strictly above R. -/
theorem no_finite_arrival {b e R K C : ℝ} {r a v u : ℝ → ℝ}
    (hbe : b ≤ e) (hC : 0 < C) (hstart : R < r b) (hc : ContinuousOn r (Icc b e))
    (hd : ∀ t ∈ Ioo b e, HasDerivAt r (v (r t) + C * u t / a (r t)) t)
    (ha : ∀ t ∈ Ioo b e, 0 < a (r t)) (hu : ∀ t ∈ Ioo b e, -1 ≤ u t)
    (hm : ∀ t ∈ Ioo b e, -K * (r t - R) ≤ v (r t) - C / a (r t)) :
    R < r e := by
  have h := barrier hbe hc hd (fun t ht => (hm t ht).trans (min_speed hC (ha t ht) (hu t ht)))
  have hpos := (mul_pos (Real.exp_pos (K*b)) (sub_pos.mpr hstart)).trans_le h
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hpos)

/-- DERIVED. Shown for: any first putative arrival from r>R at a zero of v−C/a
at which it is differentiable, arbitrary time-dependent u≥−1, positive ruler.
The local estimate is derived from differentiability just at R, then applied to the final segment. -/
theorem no_first_hit {b e R C : ℝ} {r a v u : ℝ → ℝ}
    (hbe : b < e) (hC : 0 < C) (hc : ContinuousOn r (Icc b e))
    (hd : ∀ t ∈ Ioo b e, HasDerivAt r (v (r t) + C * u t / a (r t)) t)
    (ha : ∀ t ∈ Ioo b e, 0 < a (r t)) (hu : ∀ t ∈ Ioo b e, -1 ≤ u t)
    (hbefore : ∀ t ∈ Ico b e, R < r t)
    (hz : v R - C / a R = 0)
    (hdiff : DifferentiableAt ℝ (fun x => v x - C / a x) R) : r e ≠ R := by
  intro hhit
  obtain ⟨K, hK⟩ := zero_lower_bound hdiff hz
  have htend := hc e (right_mem_Icc.mpr hbe.le)
  rw [ContinuousWithinAt, hhit] at htend
  have ht := htend.eventually hK
  obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ht
  obtain ⟨d, hdmem, hdU⟩ := exists_Ioc_subset_of_mem_nhds' hU hbe
  have hs : Icc d e ⊆ Icc b e := Icc_subset_Icc_left hdmem.1
  have ho : Ioo d e ⊆ Ioo b e := Ioo_subset_Ioo hdmem.1 le_rfl
  have hend := no_finite_arrival (K := K) hdmem.2.le hC (hbefore d hdmem) (hc.mono hs)
    (fun t ht => hd t (ho ht)) (fun t ht => ha t (ho ht)) (fun t ht => hu t (ho ht))
    (fun t ht => hsub ⟨hdU ⟨ht.1, ht.2.le⟩, hs ⟨ht.1.le, ht.2.le⟩⟩
      (hbefore t ⟨(ho ht).1.le, ht.2⟩).le)
  exact (ne_of_gt hend) hhit

/-- DERIVED for the explicitly selected analytic member (UNTRACED as a
universal field choice). Shown for: C,L>0 and positive radii. This is the
comoving elapsed-time primitive for a=1 and v=C√(L/r). -/
theorem reversed_comoving {C L p q : ℝ} (hC : 0 < C) (hL : 0 < L)
    (hp : 0 < p) (hq : 0 < q) :
    (∫ x in p..q, 1 / (C * Real.sqrt (L / x))) =
      2 / (3*C*Real.sqrt L) * (q * Real.sqrt q - p * Real.sqrt p) := by
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
  let A := 2 / (3*C*Real.sqrt L)
  have hxpos : ∀ x ∈ uIcc p q, 0 < x := fun x hx => (lt_min hp hq).trans_le hx.1
  have hder : ∀ x ∈ uIcc p q,
      HasDerivAt (fun x : ℝ => A * (x * Real.sqrt x)) (1 / (C * Real.sqrt (L / x))) x := by
    intro x hx
    have hx' := hxpos x hx
    have hsr := Real.sqrt_pos.2 hx'
    have h := ((hasDerivAt_id x).mul (Real.hasDerivAt_sqrt hx'.ne')).const_mul A
    convert h using 1
    · rfl
    rw [Real.sqrt_div hL.le]
    dsimp [A]
    field_simp
    nlinarith [Real.sq_sqrt hx'.le]
  have hcont : ContinuousOn (fun x : ℝ => 1 / (C * Real.sqrt (L / x))) (uIcc p q) := by
    apply continuousOn_const.div
    · exact continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.div continuousOn_id (fun x hx => (hxpos x hx).ne')))
    · exact fun x hx => (mul_pos hC (Real.sqrt_pos.2 (div_pos hL (hxpos x hx)))).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
  dsimp [A]
  ring

/-- DERIVED algebra from the radial split. The spatial identity is the signed
relative speed definition. The clock identity is the local SR IMPORT if used
as physics; HC/HP beyond their derived domain are UNTRACED. Shown for:
a future clock, positive ruler and signed radial velocity. -/
theorem split_rates {C a v u dr dτ : ℝ} (ha : 0 < a) (hf : 0 ≤ dτ)
    (hs : a * (dr - v) = C*u) (hc : dτ^2 + u^2 = 1) :
    dr = v + C*u/a ∧ dτ = Real.sqrt (1-u^2) ∧ |u| ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linarith
  · rw [show 1-u^2=dτ^2 by linarith, Real.sqrt_sq hf]
  · exact (sq_le_one_iff_abs_le_one u).mp (by linarith [sq_nonneg dτ])

/-- DERIVED algebra. Shown for: a positive radial component v and a positive
ruler a; it identifies the zero used in no_first_hit with F=0. -/
theorem share_zero_iff_min_zero {C a v : ℝ} (hC : 0<C) (ha : 0<a) (hv : 0<v) :
    1 - (a*v/C)^2 = 0 ↔ v - C/a = 0 := by
  have h : 0 < a*v/C := div_pos (mul_pos ha hv) hC
  constructor
  · intro hz
    have h1 : a*v/C = 1 := (sq_eq_one_iff.mp (by linarith : (a*v/C)^2 = 1)).resolve_right (by linarith)
    have h2 := (div_eq_iff hC.ne').mp h1
    field_simp
    linarith
  · intro hz
    have he : v = C/a := sub_eq_zero.mp hz
    rw [he]
    field_simp
    ring

example : speed 1 (fun _ => 1) (fun _ => 2) (fun _ => -1) 1 = 1 ∧
    rate (fun _ => -1) 1 = 0 := by norm_num [speed, rate]

example (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (∫ x in p..q, 1 / Real.sqrt (1 / x)) =
      (2/3) * (q * Real.sqrt q - p * Real.sqrt p) := by
  simpa using reversed_comoving (C := 1) (L := 1) (by norm_num) (by norm_num) hp hq

/-- Shown for: a continuous positive stationary radial speed S on a connected
open interval I containing r₀<R<r₁. DERIVED by the fundamental theorem of
calculus and the inverse function theorem (mathematical IMPORTS). When
S=v+Cu/a is an HP path speed, HC and HP past the zero are UNTRACED.
The path, its initial value, its finite crossing time and its continuation
are constructed. Positivity is required on the entire intervening interval. -/
theorem positive_speed_crossing {I : Set ℝ} (ho : IsOpen I) (hi : Convex ℝ I)
    {S : ℝ → ℝ} (hc : ContinuousOn S I) (hs : ∀ x ∈ I, 0 < S x)
    {r₀ R r₁ : ℝ} (hp : r₀ ∈ I) (hq : r₁ ∈ I) (hpR : r₀ < R) (hRq : R < r₁) :
    let T := fun y => ∫ x in r₀..y, 1 / S x
    ∃ r : ℝ → ℝ, T r₀ = 0 ∧ 0 < T R ∧ T R < T r₁ ∧
      r 0 = r₀ ∧ r (T R) = R ∧ r (T r₁) = r₁ ∧
      (∀ t ∈ Icc 0 (T r₁), HasDerivAt r (S (r t)) t) ∧
      (∀ x ∈ I, r (T x) = x) := by
  intro T
  have seg := hi.ordConnected.out hp hq
  have hR := seg (show R ∈ Icc r₀ r₁ from ⟨hpR.le,hRq.le⟩)
  have h1 : ContinuousOn (fun x => 1 / S x) I :=
    continuousOn_const.div hc (fun x hx => (hs x hx).ne')
  have dT (x : ℝ) (hx : x ∈ I) : HasDerivAt T (1 / S x) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((h1.mono (hi.ordConnected.uIcc_subset hp hx)).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter ho h1 x hx)
      ((h1 x hx).continuousAt (ho.mem_nhds hx))
  have tc : ContinuousOn T I := fun x hx => (dT x hx).continuousAt.continuousWithinAt
  have hm : StrictMonoOn T I := strictMonoOn_of_deriv_pos hi tc (by
    rw [ho.interior_eq]
    exact fun x hx => (dT x hx).deriv ▸ one_div_pos.mpr (hs x hx))
  let r := Function.invFunOn T I
  have hL (x : ℝ) (hx : x ∈ I) : r (T x) = x := hm.injOn.leftInvOn_invFunOn hx
  have h0 : T r₀ = 0 := by simp [T]
  refine ⟨r,h0,h0 ▸ hm hp hR hpR, hm hR hq hRq, h0 ▸ hL r₀ hp,hL R hR,hL r₁ hq,?_,hL⟩
  intro t ht
  rw [← h0] at ht
  obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc (hpR.trans hRq).le (tc.mono seg) ht
  have hxI := seg hx
  have hd : HasStrictDerivAt T (1 / S x) x :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt ((ho.eventually_mem hxI).mono dT)
      ((h1 x hxI).continuousAt (ho.mem_nhds hxI))
  have hinv := hd.to_local_left_inverse (one_div_ne_zero ((hs x hxI).ne'))
    ((ho.eventually_mem hxI).mono hL)
  simpa [hL x hxI] using hinv.hasDerivAt

/-- Shown for: the inward-relative null branch of an outward stationary
family, S=v−C/a, or any radial speed S differentiable at a zero R. DERIVED
first-arrival obstruction from the indicated scalar path equation (HP,
UNTRACED past Z). It also applies when S>0 everywhere on the inner side. -/
theorem inner_null_no_first_hit {b e R : ℝ} {r S : ℝ → ℝ}
    (ht : b < e) (hc : ContinuousOn r (Icc b e))
    (hside : ∀ t ∈ Ico b e, r t < R) (hd : ∀ t ∈ Ioo b e, HasDerivAt r (S (r t)) t)
    (hz : S R = 0) (hS : DifferentiableAt ℝ S R) : r e ≠ R := by
  intro he
  let g := fun t => R - r t
  let m := fun z => -S (R-z)
  have hm : DifferentiableAt ℝ m 0 := by
    have hh : DifferentiableAt ℝ S (R-(0:ℝ)) := by simpa
    have dg : DifferentiableAt ℝ (fun z : ℝ => R-z) 0 := by fun_prop
    exact (hh.comp 0 dg).neg
  have mz : m 0 = 0 := by simp [m,hz]
  obtain ⟨K,hK⟩ := zero_lower_bound hm mz
  have gc : ContinuousOn g (Icc b e) := continuousOn_const.sub hc
  have ge : g e = 0 := by simp [g,he]
  have tend := gc e (right_mem_Icc.mpr ht.le)
  rw [ContinuousWithinAt,ge] at tend
  obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (tend.eventually hK)
  obtain ⟨l,hl,hU'⟩ := exists_Ioc_subset_of_mem_nhds' hU ht
  have subI : Icc l e ⊆ Icc b e := Icc_subset_Icc_left hl.1
  have subO : Ioo l e ⊆ Ioo b e := Ioo_subset_Ioo hl.1 le_rfl
  have gd (t : ℝ) (ht' : t ∈ Ioo l e) : HasDerivAt g (m (g t)) t := by
    simpa only [g,m,sub_sub_cancel] using (hd t (subO ht')).const_sub R
  have hlim := barrier (R := 0) hl.2.le (gc.mono subI) gd (fun t ht' =>
    hsub ⟨hU' ⟨ht'.1,ht'.2.le⟩,subI ⟨ht'.1.le,ht'.2.le⟩⟩
      (sub_nonneg.mpr (hside t ⟨(subO ht').1.le,ht'.2⟩).le))
  simp only [ge,sub_zero,mul_zero] at hlim
  exact (mul_pos (Real.exp_pos _) (sub_pos.mpr (hside l hl))).not_ge hlim

/-- Shown for: the analytic outward member a=1, v=C√(R/r), C,R>0. At
every inner radius its least radial HP speed is positive. The corresponding
inward-relative null signal cannot first hit R in finite T. DERIVED in
that member, conditional on the continued split and HP (UNTRACED).
Both claims concern the same speed profile. -/
example {b e R C : ℝ} (hC : 0 < C) (hR : 0 < R) {r : ℝ → ℝ}
    (ht : b < e) (hc : ContinuousOn r (Icc b e)) (hside : ∀ t ∈ Ico b e, r t < R)
    (hd : ∀ t ∈ Ioo b e, HasDerivAt r (C * Real.sqrt (R/r t) - C) t) :
    (∀ x, 0 < x → x < R → 0 < C * Real.sqrt (R/x) - C) ∧ r e ≠ R := by
  constructor
  · intro x hx hxR
    have hr := (one_lt_div hx).mpr hxR
    have hs : 1 < Real.sqrt (R/x) := by
      have := Real.sq_sqrt (div_pos hR hx).le
      nlinarith [Real.sqrt_nonneg (R/x)]
    linarith only [mul_lt_mul_of_pos_left hs hC]
  · apply inner_null_no_first_hit (S := fun x => C * Real.sqrt (R/x) - C) ht hc hside hd
    · simp [hR.ne']
    · fun_prop (disch := positivity)

/-- Shown for: the analytic outward member a=1, v=C√(R/r), and its
inward-relative null direction. With z=√(r/R) in (0,1), (T(z),r(z))
is an explicit future null curve. Its radius tends to R and its family
time tends to +∞. DERIVED within the chosen member, conditional on HC,
HP and the local SR null calibration (UNTRACED/IMPORT). -/
theorem analytic_inner_null_ray {C R : ℝ} (hC : 0 < C) (hR : 0 < R) :
    let T := fun z : ℝ => (2*R/C) * (-(Real.log (1-z)) - (z+z^2/2))
    let r := fun z : ℝ => R*z^2
    (∀ z ∈ Ioo 0 1, 0 < deriv T z ∧ HasDerivAt r
      ((C * Real.sqrt (R/r z) - C) * deriv T z) z) ∧
    Tendsto T (𝓝[<] (1 : ℝ)) atTop ∧ Tendsto r (𝓝[<] (1 : ℝ)) (𝓝 R) := by
  intro T r
  have kt : 0 < 2*R/C := by positivity
  have rr : Continuous r := by dsimp [r]; fun_prop
  refine ⟨?_,?_,by simpa [r] using (rr.continuousAt.continuousWithinAt (x := (1:ℝ)) (s := Iio 1)).tendsto⟩
  · intro z hz
    have zz : 0 < 1-z := sub_pos.mpr hz.2
    have dl := (Real.hasDerivAt_log zz.ne').comp z ((hasDerivAt_id z).const_sub 1)
    have dt := ((dl.neg.sub ((hasDerivAt_id z).add (((hasDerivAt_id z).pow 2).div_const 2))).const_mul (2*R/C))
    have dT : deriv T z = 2*R/C * (z^2/(1-z)) := by
      rw [show deriv T z = _ from dt.deriv]
      simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
      field_simp [hC.ne', zz.ne']
      ring
    rw [dT]
    refine ⟨mul_pos kt (div_pos (sq_pos_of_pos hz.1) zz),?_⟩
    have root : Real.sqrt (R/r z) = 1 / z := by
      have ha : R/r z = (1/z)^2 := by dsimp [r]; field_simp [hR.ne',hz.1.ne']
      rw [ha,Real.sqrt_sq (one_div_pos.mpr hz.1).le]
    rw [root]
    convert ((hasDerivAt_id z).pow 2).const_mul R using 1
    dsimp
    field_simp [hC.ne',hz.1.ne',zz.ne']
    simp only [id_eq]
    ring
  · have hsub : Tendsto (fun z : ℝ => 1-z) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · have hh : Continuous (fun z : ℝ => 1-z) := by fun_prop
        simpa using (hh.continuousAt.continuousWithinAt (x := (1:ℝ)) (s := Iio 1)).tendsto
      · filter_upwards [show ∀ᶠ z : ℝ in 𝓝[<] (1:ℝ), z < 1 from self_mem_nhdsWithin] with z hz
        exact sub_pos.mpr hz
    have hl := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)
    have hp : Continuous (fun z : ℝ => -(z+z^2/2)) := by fun_prop
    have hr := hl.atTop_add (hp.continuousAt.continuousWithinAt (x := (1:ℝ)) (s := Iio 1))
    simpa only [T,Function.comp_def,sub_eq_add_neg] using hr.const_mul_atTop kt

/-- Shown for: the outward-relative null branch of the same analytic
outward member, C,R>0 and every z=√(r/R)>0. The time primitive is smooth
through z=1 and its derivative is strictly positive. DERIVED within this
member on HC, HP and the local SR null calibration (UNTRACED/IMPORT). -/
theorem analytic_outer_null_ray {C R : ℝ} (hC : 0 < C) (hR : 0 < R) :
    let T := fun z : ℝ => (2*R/C) * (z^2/2-z+Real.log (1+z))
    let r := fun z : ℝ => R*z^2
    (∀ z, 0 < z → 0 < deriv T z ∧ HasDerivAt r
      ((C * Real.sqrt (R/r z) + C) * deriv T z) z) ∧
    T 1 = (2*R/C) * (Real.log 2 - 1/2) ∧ r 1 = R ∧ StrictMonoOn T (Ioi 0) := by
  intro T r
  have kt : 0 < 2*R/C := by positivity
  have dt (z : ℝ) (hz : 0 < z) : HasDerivAt T (2*R/C * (z^2/(1+z))) z := by
    have zz : 0 < 1+z := by positivity
    have dl := (Real.hasDerivAt_log zz.ne').comp z ((hasDerivAt_id z).const_add 1)
    have ht := (((((hasDerivAt_id z).pow 2).div_const 2).sub (hasDerivAt_id z)).add dl).const_mul (2*R/C)
    convert ht using 1
    dsimp
    field_simp [hC.ne',zz.ne']
    simp only [id_eq]
    ring
  refine ⟨?_,?_,by simp [r],?_⟩
  · intro z hz
    rw [(dt z hz).deriv]
    refine ⟨mul_pos kt (div_pos (sq_pos_of_pos hz) (by positivity)),?_⟩
    have root : Real.sqrt (R/r z) = 1 / z := by
      have ha : R/r z = (1/z)^2 := by dsimp [r]; field_simp [hR.ne',hz.ne']
      rw [ha,Real.sqrt_sq (one_div_pos.mpr hz).le]
    rw [root]
    convert ((hasDerivAt_id z).pow 2).const_mul R using 1
    dsimp
    field_simp [hC.ne',hz.ne',show (1+z:ℝ) ≠ 0 by positivity]
    simp only [id_eq]
    ring
  · norm_num [T]
    ring_nf
    simp
  · apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
      (fun z hz => (dt z hz).continuousAt.continuousWithinAt)
    rw [isOpen_Ioi.interior_eq]
    intro z hz
    rw [(dt z hz).deriv]
    exact mul_pos kt (div_pos (sq_pos_of_pos hz) (add_pos one_pos hz))

/-- DERIVED pointwise radial clock bound. Shown for: v>c≥0, where c=C/a,
signed radial fraction u and nonnegative clock rate s with s²+u²≤1.
Transverse speed is allowed by the inequality. Interpreting this clock bound
physically uses the local SR IMPORT and its UNTRACED extension beyond Z. -/
theorem causal_clock_bound {v c u s : ℝ} (hc : 0≤c) (hv : c<v) (hs : 0≤ s)
    (hclock : s^2+u^2≤1) : s*Real.sqrt (v^2-c^2) ≤ v+c*u := by
  have hu := (abs_le.mp ((sq_le_one_iff_abs_le_one u).mp (by linarith [sq_nonneg s]))).1
  have hdr : 0 ≤ v+c*u := by nlinarith [mul_nonneg hc (show 0≤u+1 by linarith)]
  have hg : 0 < v^2-c^2 := by nlinarith [mul_pos (sub_pos.mpr hv) (by linarith : 0<v+c)]
  apply (sq_le_sq₀ (mul_nonneg hs (Real.sqrt_nonneg _)) hdr).mp
  rw [mul_pow,Real.sq_sqrt hg.le]
  nlinarith [sq_nonneg (v*u+c), mul_nonneg hg.le (show 0≤1-u^2-s^2 by linarith)]

/-- DERIVED by differentiating τ+2K√(R−r). Shown for: continuous endpoints
and a differentiable interior path below R. The endpoint r(e)=R is allowed. -/
theorem integrate_clock_bound {b e R K : ℝ} {r τ w s : ℝ → ℝ} (hbe : b≤e)
    (hr : ContinuousOn r (Icc b e)) (hτ : ContinuousOn τ (Icc b e))
    (hi : ∀ t ∈ Ioo b e, r t<R)
    (hd : ∀ t ∈ Ioo b e, HasDerivAt r (w t) t ∧ HasDerivAt τ (s t) t)
    (hm : ∀ t ∈ Ioo b e, s t*Real.sqrt (R-r t) ≤ K*w t) :
    τ e - τ b ≤ 2*K*(Real.sqrt (R-r b)-Real.sqrt (R-r e)) := by
  let f := fun t : ℝ => τ t + (2*K)*Real.sqrt (R-r t)
  have ha : AntitoneOn f (Icc b e) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
      (hτ.add (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.sub hr))))
      (f' := fun t => s t + (2*K) * ((1/(2*Real.sqrt (R-r t))) * (-w t)))
    · intro t ht
      rw [interior_Icc] at ht
      have h := (Real.hasDerivAt_sqrt (sub_pos.mpr (hi t ht)).ne').comp t
        ((hasDerivAt_const t R).sub (hd t ht).1)
      have hh := (hd t ht).2.add (h.const_mul (2*K))
      convert hh.hasDerivWithinAt using 1
      simp
    · intro t ht
      rw [interior_Icc] at ht
      have h := hm t ht
      have hp := Real.sqrt_pos.2 (sub_pos.mpr (hi t ht))
      field_simp
      linarith
  have val := ha (left_mem_Icc.mpr hbe) (right_mem_Icc.mpr hbe) hbe
  dsimp [f] at val
  linarith

/-- DERIVED for all causal controls on a stationary interior with the displayed
lower bound on v²−c². Shown for: any finite segment, with arbitrary radial or
transverse motion satisfying s²+u²≤1. No arrival event is required. -/
theorem causal_proper_budget {b e R α : ℝ} {r τ s u v c : ℝ → ℝ} (hbe : b≤e)
    (hα : 0<α) (hr : ContinuousOn r (Icc b e)) (hτ : ContinuousOn τ (Icc b e))
    (hi : ∀ t ∈ Ioo b e, r t<R)
    (hd : ∀ t ∈ Ioo b e, HasDerivAt r (v t + c t*u t) t ∧ HasDerivAt τ (s t) t)
    (hc : ∀ t ∈ Ioo b e, 0≤c t ∧ c t<v t ∧ 0≤ s t ∧ (s t)^2+(u t)^2≤1)
    (hg : ∀ t ∈ Ioo b e, α*(R-r t) ≤ (v t)^2-(c t)^2) :
    τ e-τ b ≤ 2*(1/Real.sqrt α)*(Real.sqrt (R-r b)-Real.sqrt (R-r e)) := by
  refine integrate_clock_bound hbe hr hτ hi hd (fun t ht => ?_)
  obtain ⟨hcz,hv,hs,hsu⟩ := hc t ht
  have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hg t ht)) hs
  rw [Real.sqrt_mul hα.le] at h
  have h' := h.trans (causal_clock_bound hcz hv hs hsu)
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (Real.sqrt_pos.2 hα)]
  linarith

/-- DERIVED from the simple interior zero of g=v²−c². Shown for: an inward
neighborhood of R whenever g(R)=0 and g'(R)<0; a valid coefficient is −g'(R)/2.
Together with causal_proper_budget this gives the finite tail budget for every
smooth regular round member with this orientation. -/
theorem regular_gap_budget {g : ℝ → ℝ} {R d : ℝ} (hz : g R=0)
    (hd : HasDerivAt g d R) (hn : d<0) :
    0< -d/2 ∧ ∀ᶠ x in 𝓝[<] R, (-d/2)*(R-x) ≤ g x := by
  refine ⟨by linarith, ?_⟩
  have lh := (hd.hasDerivWithinAt (s := Iio R)).limsup_slope_le'
    (notMem_Iio.mpr le_rfl) (show d<d/2 by linarith)
  filter_upwards [lh,self_mem_nhdsWithin] with x hs hx
  rw [slope_def_field,hz,sub_zero] at hs
  have h := (div_lt_iff_of_neg (sub_neg.mpr hx)).mp hs
  linarith

/-- DERIVED for the reversed analytic field with a=1 and v=C√(R/r).
Shown for: C,R>0, general causal controls on 0<r<R, and any finite interval.
Its uniform endpoint-free upper bound is 2√R√(R−r(b))/C. -/
theorem reversed_proper_budget {C R b e : ℝ} {r τ s u : ℝ → ℝ}
    (hC : 0<C) (hR : 0<R) (hbe : b≤e)
    (hr : ContinuousOn r (Icc b e)) (hτ : ContinuousOn τ (Icc b e))
    (hi : ∀ t ∈ Ioo b e, 0<r t ∧ r t<R)
    (hd : ∀ t ∈ Ioo b e, HasDerivAt r (C*Real.sqrt (R/r t) + C*u t) t ∧
      HasDerivAt τ (s t) t)
    (hc : ∀ t ∈ Ioo b e, 0≤ s t ∧ (s t)^2+(u t)^2≤1) :
    τ e-τ b ≤ (2*Real.sqrt R/C)*(Real.sqrt (R-r b)-Real.sqrt (R-r e)) := by
  let α := C^2/R
  have hp : 0<α := div_pos (sq_pos_of_pos hC) hR
  have hg (t : ℝ) (ht : t ∈ Ioo b e) : α*(R-r t) ≤ (C*Real.sqrt (R/r t))^2-C^2 := by
    obtain ⟨hz,hl⟩ := hi t ht
    rw [mul_pow,Real.sq_sqrt (div_pos hR hz).le]
    calc
      _ ≤ (C^2/r t)*(R-r t) := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (sq_nonneg C) hz hl.le) (sub_nonneg.mpr hl.le)
      _ = _ := by field_simp
  have hmin (t : ℝ) (ht : t ∈ Ioo b e) : C < C*Real.sqrt (R/r t) := by
    have hdiv : 1<R/r t := (one_lt_div (hi t ht).1).mpr (hi t ht).2
    simpa using (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt zero_le_one hdiv) hC)
  have h := causal_proper_budget hbe hp hr hτ (fun t ht => (hi t ht).2) hd
    (fun t ht => ⟨hC.le,hmin t ht,hc t ht⟩) hg
  have hcoef : 2*(1/Real.sqrt α)=2*Real.sqrt R/C := by
    rw [show α=C^2/R by rfl,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hC.le]
    field_simp
  rwa [hcoef] at h

/-- DERIVED. Shown for: any causal trajectory defined for all T≥b in the
reversed analytic interior. Its accumulated proper time has a finite real
limit even if no endpoint event is specified; the displayed bound is uniform
in both the control and the duration. -/
theorem reversed_proper_limit {C R b : ℝ} {r τ s u : ℝ → ℝ}
    (hC : 0<C) (hR : 0<R)
    (hr : ContinuousOn r (Ici b)) (hτ : ContinuousOn τ (Ici b))
    (hi : ∀ t>b, 0<r t ∧ r t<R)
    (hd : ∀ t>b, HasDerivAt r (C*Real.sqrt (R/r t) + C*u t) t ∧
      HasDerivAt τ (s t) t)
    (hc : ∀ t>b, 0≤ s t ∧ (s t)^2+(u t)^2≤1) :
    ∃ D : ℝ, 0≤D ∧ D ≤ (2*Real.sqrt R/C)*Real.sqrt (R-r b) ∧
      Tendsto (fun t => τ t-τ b) atTop (𝓝 D) := by
  let f := fun t : ℝ => τ (max b t)-τ b
  let B := (2*Real.sqrt R/C)*Real.sqrt (R-r b)
  have mono : MonotoneOn τ (Ici b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici b) hτ (f' := s)
    · intro t ht
      rw [interior_Ici] at ht
      exact (hd t ht).2.hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hc t ht).1
  have hf : Monotone f := fun x y hxy => sub_le_sub_right
    (mono (show max b x ∈ Ici b from le_max_left b x)
      (show max b y ∈ Ici b from le_max_left b y) (max_le_max_left _ hxy)) _
  have hu (t : ℝ) : f t ≤ B := by
    let e := max b t
    have hbe : b≤e := le_max_left .. 
    have hs : Icc b e ⊆ Ici b := fun _ h => h.1
    have hh := reversed_proper_budget hC hR hbe (hr.mono hs) (hτ.mono hs)
      (fun x hx => hi x hx.1) (fun x hx => hd x hx.1) (fun x hx => hc x hx.1)
    exact hh.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _))
      (by positivity))
  have hb : BddAbove (Set.range f) := ⟨B,fun _ ⟨t,ht⟩ => ht ▸ hu t⟩
  refine ⟨⨆ t, f t, ?_, ciSup_le hu, ?_⟩
  · have h := le_ciSup hb b
    simpa [f] using h
  · apply (tendsto_atTop_ciSup hf hb).congr'
    filter_upwards [eventually_ge_atTop b] with t ht
    simp [f,max_eq_right ht]

/-- DERIVED at every positive radial ruler, with c=C/a and F=1−(v/c)². -/
theorem share_gap_identity {v c : ℝ} (hc : c≠0) :
    v^2-c^2 = -(c^2)*(1-(v/c)^2) := by field_simp; ring

/-- DERIVED from the oriented regular zero itself. Shown for: F(R)=0,
F'(R)≠0, F<0 immediately to the left and differentiable c=C/a with c(R)>0.
The proper-budget coefficient is c(R)² F'(R)/2; no extra linear-growth law
is required. The left-hand sign forces the sign of the derivative. -/
theorem share_regular_gap {F c : ℝ → ℝ} {R d dc : ℝ} (hz : F R=0)
    (hd : HasDerivAt F d R) (hreg : d≠0) (hs : ∀ᶠ x in 𝓝[<] R, F x<0)
    (hc : HasDerivAt c dc R) (hp : 0<c R) :
    0 < (c R)^2*d/2 ∧
    ∀ᶠ x in 𝓝[<] R, ((c R)^2*d/2)*(R-x) ≤ -((c x)^2)*F x := by
  have hnonneg : 0≤d := ge_of_tendsto
    (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE R)) (by
      filter_upwards [hs,self_mem_nhdsWithin] with x hfx hx
      rw [slope_def_field,hz,sub_zero]
      exact (div_pos_of_neg_of_neg hfx (sub_neg.mpr hx)).le)
  have hpos := lt_of_le_of_ne hnonneg (Ne.symm hreg)
  have deriv : HasDerivAt (fun x => -((c x)^2)*F x) (-((c R)^2)*d) R := by
    convert ((hc.pow 2).neg.mul hd) using 1
    simp [hz]
  have h := regular_gap_budget (g := fun x => -((c x)^2)*F x)
    (by simp [hz]) deriv (mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hp)) hpos)
  simpa using h

def timelikeT (C R z : ℝ) := (R/C)*((Real.log (1+z)-2*z)-Real.log (1-z))
def timelikeTau (C R z : ℝ) := (R/C)*(Real.arcsin z - z*Real.sqrt (1-z^2))

/-- DERIVED for the reversed analytic member with r=Rz², u=−z. Shown for:
0<z<1, C,R>0. The time derivative is positive and the clock rate is positive
at each such mark. The final identity attains the universal pointwise bound. -/
theorem timelike_witness {C R z : ℝ} (hC : 0<C) (hR : 0<R) (hz : 0<z) (hz1 : z<1) :
    let D := (R/C)*2*z^2/(1-z^2)
    let s := Real.sqrt (1-z^2)
    let r := R*z^2
    let v := C*Real.sqrt (R/r)
    0<D ∧ 0<s ∧ s^2+(-z)^2=1 ∧
    HasDerivAt (timelikeT C R) D z ∧ HasDerivAt (timelikeTau C R) (s*D) z ∧
    HasDerivAt (fun y : ℝ => R*y^2) ((v+C*(-z))*D) z ∧
    s*Real.sqrt (v^2-C^2)=v+C*(-z) := by
  intro D s r v
  have hg : 0<1-z^2 := by nlinarith [mul_pos (sub_pos.mpr hz1) (by linarith : 0<1+z)]
  have hp : 0<s := Real.sqrt_pos.2 hg
  have hs : s^2=1-z^2 := Real.sq_sqrt hg.le
  have hav : v=C/z := by
    have e : R/r=1/z^2 := by dsimp [r]; field_simp
    rw [show v=C*Real.sqrt (R/r) by rfl,e,Real.sqrt_div zero_le_one,Real.sqrt_one,Real.sqrt_sq hz.le]
    ring
  refine ⟨by dsimp [D]; positivity, hp, by rw [hs]; ring, ?_, ?_, ?_, ?_⟩
  · have h := (((((hasDerivAt_id z).const_add 1).log (by dsimp; linarith)).sub
        ((hasDerivAt_id z).const_mul 2)).sub
      (((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z)).log (by dsimp; linarith))).const_mul (R/C)
    convert h using 1 <;> try rfl
    dsimp [D]
    have hm : 1-z≠0 := by linarith
    have hplus : 1+z≠0 := by linarith
    field_simp
    ring
  · have hroot := (Real.hasDerivAt_sqrt hg.ne').comp z
      ((hasDerivAt_const z (1:ℝ)).sub ((hasDerivAt_id z).pow 2))
    have h := ((Real.hasDerivAt_arcsin (by linarith : z≠-1) hz1.ne).sub
      ((hasDerivAt_id z).mul hroot)).const_mul (R/C)
    convert h using 1 <;> try rfl
    change s*D = (R/C)*(1/s - (1*s + z*((1/(2*s))*(0-2*z^(2-1)*1))))
    unfold D
    rw [← hs]
    field_simp
    norm_num
    nlinarith only [hs]
  · rw [hav]
    have h := ((hasDerivAt_id z).pow 2).const_mul R
    convert h using 1 <;> try rfl
    dsimp [D]
    field_simp
    ring
  · rw [hav]
    have h : (C/z)^2-C^2 = (C/z)^2*(1-z^2) := by field_simp
    rw [h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (div_pos hC hz).le]
    change s*(C/z*s)=C/z+C*(-z)
    rw [show s*(C/z*s)=C/z*s^2 by ring,hs]
    field_simp
    ring

/-- DERIVED limits of this strictly timelike curve. Shown for: C,R>0.
The radius tends to R and the family time to infinity while the clock tends
to the exact finite value πR/(2C). For a start at z₀>0 subtract τ(z₀). -/
theorem timelike_witness_limits {C R : ℝ} (hC : 0<C) (hR : 0<R) :
    Tendsto (fun z : ℝ => R*z^2) (𝓝[<] 1) (𝓝 R) ∧
    Tendsto (timelikeT C R) (𝓝[<] 1) atTop ∧
    Tendsto (timelikeTau C R) (𝓝[<] 1) (𝓝 (Real.pi*R/(2*C))) := by
  have hidx : Tendsto (fun z : ℝ => z) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  refine ⟨by simpa using (hidx.pow 2).const_mul R, ?_, ?_⟩
  · have hm : Tendsto (fun z : ℝ => 1-z) (𝓝[<] 1) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hidx, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (show 1-z ∈ Ioi (0:ℝ) from sub_pos.mpr (show z<1 from hz))
    have hl := Real.tendsto_log_nhdsGT_zero.comp hm
    have hcont := (Real.continuousAt_log (by norm_num : (1:ℝ)+1≠0)).tendsto.comp
      ((tendsto_const_nhds (x := (1:ℝ))).add hidx)
    unfold timelikeT
    simpa only [sub_eq_add_neg,Function.comp_def] using
      ((hcont.sub (hidx.const_mul 2)).add_atTop (tendsto_neg_atBot_atTop.comp hl)).const_mul_atTop
        (div_pos hR hC)
  · have ht : Continuous (timelikeTau C R) := by unfold timelikeTau; fun_prop
    have e : timelikeTau C R 1=Real.pi*R/(2*C) := by
      simp [timelikeTau,Real.arcsin_one]; ring
    rw [← e]
    exact ht.continuousAt.continuousWithinAt

end OutwardRadial

section Moving
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- DERIVED for differentiable round zero radii in one fixed time-dependent
grid; the zero condition is UNTRACED as a physical clock identification.
Shown for: any differentiable function of (T,r) (no condition on the radial
derivative is needed; where P_r ≠ 0, the sign of P along the path at the hit
is the sign of P_r(dr − dz)).
The undivided equations also show what must hold for tangency. -/
theorem relative_zero_motion (P : ℝ × ℝ → ℝ) (z r : ℝ → ℝ) (T dt dr dz : ℝ)
    (hP : DifferentiableAt ℝ P (T,z T)) (h0 : ∀ᶠ t in 𝓝 T, P (t,z t)=0)
    (hz : HasDerivAt z dz T) (hr : HasDerivAt r dr T) (hit : r T=z T)
    (ht : fderiv ℝ P (T,z T) (1,0)=dt) :
    let pr := fderiv ℝ P (T,z T) (0,1)
    dt + pr*dz = 0 ∧ HasDerivAt (fun t => P (t,r t)) (pr*(dr-dz)) T := by
  intro pr
  let L := fderiv ℝ P (T,z T)
  have ev (a : ℝ) : L (1,a) = dt + pr*a := by
    rw [show ((1,a):ℝ × ℝ) = (1,0)+a • (0,1) by ext <;> simp, map_add,map_smul,ht]
    change dt+a*pr=dt+pr*a
    ring
  have zz := hP.hasFDerivAt.comp_hasDerivAt T ((hasDerivAt_id T).prodMk hz)
  have eq : L (1,dz)=0 := zz.unique ((hasDerivAt_const T 0).congr_of_eventuallyEq h0)
  have d : HasFDerivAt P L (T,r T) := by rw [hit]; exact hP.hasFDerivAt
  have h := d.comp_hasDerivAt T ((hasDerivAt_id T).prodMk hr)
  rw [ev] at eq
  refine ⟨eq,?_⟩
  have calcDeriv : pr*(dr-dz) = L (1,dr) := by rw [ev,mul_sub]; linarith
  rw [calcDeriv]
  exact h

/-- An actual crossing of a moving sphere on an inward comoving path.
Shown for: every unit direction e, centre c, R,C>0, each positive k(T) (no
smoothness of k is used here; it enters `moving_sphere_history`'s AllMoments
membership).
Use changing_round_seed for its regional amounts. At T=0 the family's
direction is inward (dF(V)<0). HC here means smoothness in the evolving
grid (UNTRACED); the path has w=0 and dτ=dT. Source transport as a physical
amount and an observer's own causal boundary remain NU-8 and NU-9.
At the event every radial path whose grid velocity exceeds −C − 1/(k(0)RC)
passes from negative to positive share, among them the outward-relative light
path (grid velocity 0 there), which then moves outward on the side F > 0
(CHECK-PAST-ZERO-5B, CHECK B4a and B4b; v2 (c1) to (c9)). Where k(0)RC² < 1
every path with the speed bound passes. -/
theorem moving_round_crossing {C R : ℝ} (hC : 0<C) (hR : 0<R)
    (c e : E) (he : ‖e‖=1) (k : ℝ → ℝ) (hk : ∀ T,0<k T) :
    let r := fun T : ℝ => R-C*T+T^2/2
    let z := fun T : ℝ => (r T)^2+(((C-T)/C)^2-1)/k T
    let γ := fun T => c + r T • e
    let V := fun T => shellVelocity c C (k T) (z T)
    let F := fun T x => share C Euclidean (V T x)
    F 0 (γ 0)=0 ∧ fderiv ℝ (F 0) (γ 0) (V 0 (γ 0)) < 0 ∧
      ∀ T, 0<r T → T<C →
        HasDerivAt γ (V T (γ T)) T ∧ F T (γ T)=1-((C-T)/C)^2 ∧
        (F T (γ T)<0 ↔ T<0) ∧ (0<F T (γ T) ↔ 0<T) := by
  intro r z γ V F
  have rad (T) (hr : 0<r T) : ‖γ T-c‖=r T := by simp [γ,norm_smul,he,abs_of_pos hr]
  have raw (T) (hr : 0<r T) :
      k T*(‖γ T-c‖^2-z T) = 1-((C-T)/C)^2 := by
    rw [rad T hr]
    dsimp only [z]
    field_simp [(hk T).ne',hC.ne']; ring
  have vel (T) (hr : 0<r T) (ht : T<C) : V T (γ T) = (T-C) • e := by
    change (-C * Real.sqrt ((1-k T*(‖γ T-c‖^2-z T))/‖γ T-c‖^2)) • (γ T-c) = _
    rw [raw T hr,rad T hr,sub_sub_cancel,Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (div_nonneg (sub_nonneg.mpr ht.le) hC.le),Real.sqrt_sq hr.le]
    simp only [γ,add_sub_cancel_left,smul_smul]
    congr 1
    field_simp [hr.ne',hC.ne']; ring
  have small (T) (hr : 0<r T) (ht : T<C) : γ T ∈ shellDomain c (k T) (z T) :=
    ⟨by rw [rad T hr]; positivity, by rw [raw T hr]; linarith [sq_pos_of_pos (div_pos (sub_pos.mpr ht) hC)]⟩
  have piece (T) (hr : 0<r T) (ht : T<C) := (positive_round_seed (z:=z T) hC one_pos (hk T) c).2.2.2 (γ T) (small T hr ht)
  have r0 : r 0=R := by simp [r]
  have h0 := piece 0 (r0 ▸ hR) hC
  have h0val : F 0 (γ 0)=1-((C-0)/C)^2 := h0.1.trans (raw 0 (r0 ▸ hR))
  refine ⟨by simpa [hC.ne'] using h0val,?_,?_⟩
  · change fderiv ℝ (fun x => share C Euclidean (V 0 x)) (γ 0) (V 0 (γ 0)) < 0
    rw [h0.2.1,vel 0 (r0 ▸ hR) hC]
    simp [γ,r0,Euclidean,real_inner_smul_right,he,
      smul_eq_mul]
    nlinarith [mul_pos (mul_pos (hk 0) hC) hR]
  · intro T hr ht
    obtain ⟨hF,_⟩ := piece T hr ht
    have qq := (raw T hr)
    have eq : F T (γ T)=1-((C-T)/C)^2 := hF.trans qq
    have hq := div_pos (sub_pos.mpr ht) hC
    refine ⟨?_,eq,?_,?_⟩
    · rw [vel T hr ht]
      have d := (((hasDerivAt_id T).const_mul C).const_sub R).add (((hasDerivAt_id T).pow 2).div_const 2)
      convert (d.smul_const e).const_add c using 1
      · rfl
      · congr 1; simp; ring
    · rw [eq,sub_neg,one_lt_sq_iff_one_lt_abs,abs_of_pos hq,lt_div_iff₀ hC]
      constructor <;> intro h <;> linarith
    · rw [eq,sub_pos,sq_lt_one_iff_abs_lt_one,abs_of_pos hq,div_lt_iff₀ hC]
      constructor <;> intro h <;> linarith

end Moving

section SourceHistories
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- DERIVED for smooth positive k at all T, arbitrary centre and positive R,C,G.
This is the same comoving trajectory and squared radius as moving_round_crossing.
The squared radius of the share-zero moves at the event T = 0 even when k is
constant. A nonconstant
k changes the density on each fixed positive-volume test region. Both the grid
and the family-cut source interpretation are physical UNTRACED premises. -/
theorem moving_sphere_history {R C G : ℝ} (hR : 0<R) (hC : 0<C) (hG : 0<G)
    (c : E) (k : ℝ → ℝ) (hk : ∀ t,0<k t) (rk : ContDiff ℝ ∞ k) :
    let r := fun T : ℝ => R-C*T+T^2/2
    let z := fun T : ℝ => (r T)^2+(((C-T)/C)^2-1)/k T
    AllMoments true C G {p : ℝ × E | p.2 ∈ shellDomain c (k p.1) (z p.1)}
        (fun T => shellAmount C G (k T)) (fun _ => Euclidean)
        (fun p => shellVelocity c C (k p.1) (z p.1) p.2) ∧
      z 0=R^2 ∧ HasDerivAt z (-2*R*C-2/(C*k 0)) 0 ∧ deriv z 0 < 0 := by
  intro r z
  have rz : ContDiff ℝ ∞ z := by
    dsimp [z,r]
    fun_prop (disch := intro x; exact (hk x).ne')
  have dr := (((hasDerivAt_id (0:ℝ)).const_mul C).const_sub R).add
    (((hasDerivAt_id (0:ℝ)).pow 2).div_const 2)
  have dn := ((((hasDerivAt_id (0:ℝ)).const_sub C).div_const C).pow 2).sub_const 1
  have dz : HasDerivAt z (-2*R*C-2/(C*k 0)) 0 := by
    convert (dr.pow 2).add (dn.div (rk.contDiffAt.differentiableAt (by simp)).hasDerivAt (hk 0).ne') using 1
    · rfl
    · simp [hC.ne']; field_simp [(hk 0).ne',hC.ne']; ring
  refine ⟨changing_round_seed hC hG c k z hk rk rz,by simp [z,r,hC.ne'],dz,?_⟩
  rw [dz.deriv]
  have hp := div_pos (by norm_num : (0:ℝ)<2) (mul_pos hC (hk 0))
  nlinarith [mul_pos hR hC]

/-- DERIVED for every positive-volume mark and d>0. The positive density
in the example changes strictly with time, including on a fixed cut region
common to the moments compared. Arbitrary zero histories in changing_round_seed
can therefore be compared with exactly this same nonstationary source. -/
theorem increasing_source {C G k₀ a : ℝ} (hC : 0<C) (hG : 0<G) (hk : 0<k₀)
    (ha : 0<a) (hd : 0<Module.finrank ℝ E) (B : Set E) (hb : 0<volume.real B) :
    StrictMono (fun T => shellAmount C G (k₀*Real.exp (a*T)) B) := by
  intro i j hij
  have hdim : (0:ℝ)<Module.finrank ℝ E := by exact_mod_cast hd
  dsimp only [shellAmount]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_left hij ha)) hk) hdim) hb) (sq_pos_of_pos hC)) (by positivity)

example {R C G k₀ a : ℝ} (hR : 0<R) (hC : 0<C) (hG : 0<G) (hk : 0<k₀)
    (c : E) :
    let k := fun t : ℝ => k₀*Real.exp (a*t)
    let r := fun t : ℝ => R-C*t+t^2/2
    let z := fun t : ℝ => (r t)^2+(((C-t)/C)^2-1)/k t
    deriv z 0 < 0 := by
  intro k r z
  exact (moving_sphere_history hR hC hG c k (fun _ => mul_pos hk (Real.exp_pos _))
    (by dsimp [k]; fun_prop)).2.2.2

end SourceHistories

/-! ### S. Orientation at a stationary candidate hit -/

/-- DERIVED from the on-zero contracted spatial law (UNTRACED). Shown for: every regular zero of that equation. -/
theorem regular_zero_of_R {C : ℝ} (hC : C ≠ 0) (s : E → Ruler E) (v : E → E) (x : E)
    (hR : defect (fun y => share C (s y) (v y)) (beta s v) x (v x) = 0)
    (h0 : share C (s x) (v x) = 0)
    (hreg : fderiv ℝ (fun y => share C (s y) (v y)) x ≠ 0) :
    fderiv ℝ (fun y => share C (s y) (v y)) x (v x) ≠ 0 ∧
      beta s v x = (C^2 / fderiv ℝ (fun y => share C (s y) (v y)) x (v x)) •
        fderiv ℝ (fun y => share C (s y) (v y)) x := by
  set dF := fderiv ℝ (fun y => share C (s y) (v y)) x with hdF
  have hC2 : C^2 ≠ 0 := pow_ne_zero 2 hC
  have hbv : beta s v x (v x) = C^2 := by
    have h0' : 1 - s x (v x) (v x) / C^2 = 0 := h0
    have : s x (v x) (v x) / C^2 = 1 := by linarith
    exact (div_eq_one_iff_eq hC2).mp this
  have key : dF (v x) • beta s v x = C^2 • dF := by
    have h := hR
    simp only [defect] at h
    rw [show share C (s x) (v x) = 0 from h0, zero_smul, zero_sub, hbv, ← hdF] at h
    exact neg_add_eq_zero.mp h
  have hne : dF (v x) ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at key
    exact hreg ((smul_eq_zero.mp key.symm).resolve_left hC2)
  refine ⟨hne, ?_⟩
  have := congrArg (fun q => (dF (v x))⁻¹ • q) key
  simp only [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
  rw [this, div_eq_inv_mul]
/-- DERIVED at every regular zero with the contracted spatial law, a positive speed scale and invertible ruler.
Shown for: each regular zero with the contracted equation. -/
theorem zero_velocity {C : ℝ} (hC : C ≠ 0) (s : E → Ruler E) (v : E → E) (x : E) :
    let F := fun y => share C (s y) (v y)
    let p := fderiv ℝ F x
    defect F (beta s v) x (v x) = 0 → F x = 0 → p ≠ 0 →
      (p (v x))^2 = C^2 * p ((s x).symm p) ∧
      v x = (C^2 / p (v x)) • (s x).symm p := by
  intro F p hR h0 hp
  obtain ⟨hn, hb⟩ := regular_zero_of_R hC s v x hR h0 hp
  change s x (v x) = (C^2 / p (v x)) • p at hb
  have hv : v x = (C^2 / p (v x)) • (s x).symm p := by
    apply (s x).injective
    simpa only [map_smul, ContinuousLinearEquiv.apply_symm_apply] using hb
  refine ⟨?_, hv⟩
  have eq := congrArg p hv
  rw [map_smul, smul_eq_mul] at eq
  field_simp [show p (v x) ≠ 0 from hn] at eq
  nlinarith only [eq]

section StationaryBarrier
variable [FiniteDimensional ℝ E]
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

/-- Shown for: a regular real C² level F=0, and a C¹ real function H vanishing
on that level near x. DERIVED (implicit-function theorem and mean-value bound,
mathematical IMPORTS). hν witnesses regularity. No physics premise. -/
private theorem bound_by_regular_level {x ν : E} {F H : E → ℝ} (hx : F x = 0)
    (hν : fderiv ℝ F x ν ≠ 0) (hF : ContDiffAt ℝ 2 F x) (hH : ContDiffAt ℝ 1 H x)
    (hZ : ∀ᶠ y in 𝓝 x, F y = 0 → H y = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y in 𝓝 x, |H y| ≤ K * |F y| := by
  let d := fderiv ℝ F x
  have hd : d.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro t
    refine ⟨(t / d ν) • ν, ?_⟩
    change d ((t / d ν) • ν) = t
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hν]
  let e := (hF.hasStrictFDerivAt_fderiv (by norm_num)).implicitFunctionDataOfComplemented
    F d hd d.ker_closedComplemented_of_finiteDimensional_range
  let u := e.rightFun x
  let Q : ℝ × d.ker → E := e.implicitFunction.uncurry
  have hQ : ContDiffAt ℝ 2 Q (F x,u) := by
    apply e.contDiffAt_implicitFunction hF _ (by norm_num)
    exact (Classical.choose d.ker_closedComplemented_of_finiteDimensional_range).contDiff.contDiffAt.comp x
      (contDiffAt_id.sub contDiffAt_const)
  have Qx : Q (F x,u) = x := e.implicitFunction_apply_image.self_of_nhds
  have hhQ : ContDiffAt ℝ 1 H (Q (F x,u)) := by rw [Qx]; exact hH
  have hHQ := hhQ.comp (F x,u)
    (hQ.of_le (by norm_num) : ContDiffAt ℝ 1 Q (F x,u))
  obtain ⟨K,T,hT,hLip⟩ := hHQ.exists_lipschitzOnWith
  have his : ∀ᶠ z : ℝ × d.ker in 𝓝 (F x,u), F (Q z) = z.1 := e.leftFun_implicitFunction
  have hQZ : ∀ᶠ z in 𝓝 (F x,u), F (Q z) = 0 → H (Q z) = 0 :=
    hQ.continuousAt.tendsto (by rw [Qx]; exact hZ)
  have econt : ContinuousAt e.prodFun x := e.hasStrictFDerivAt.continuousAt
  have e0 : Tendsto (fun y => ((F x), e.rightFun y)) (𝓝 x) (𝓝 (F x,u)) :=
    tendsto_const_nhds.prodMk_nhds econt.snd.tendsto
  refine ⟨K,K.coe_nonneg,?_⟩
  filter_upwards [e.implicitFunction_apply_image, econt.tendsto hT, e0 hT, e0 his, e0 hQZ]
    with y hy ht ht0 hf hh
  have hz := hh (hf.trans hx)
  have hl := hLip.dist_le_mul _ ht _ ht0
  change dist (H (Q (e.prodFun y))) (H (Q (F x,e.rightFun y))) ≤
    K * dist (F y,e.rightFun y) (F x,e.rightFun y) at hl
  change H (Q (F x,e.rightFun y)) = 0 at hz
  rw [show Q (e.prodFun y) = y from hy,hz,Prod.dist_eq,dist_self,max_eq_left dist_nonneg, hx] at hl
  simpa only [Real.dist_eq,sub_zero] using hl

/-- Shown for: symmetric positive rulers and a nonzero covector p. DERIVED
by applying positivity to (C / √q) σ⁻¹p − w. hspeed is HP (UNTRACED
past Z). hC, hsym and hpos are HC (UNTRACED there). -/
private theorem support_speed {C : ℝ} (hC : 0 < C) (s : Ruler E) (p : Cov E)
    (hsym : ∀ u w, s u w = s w u) (hpos : ∀ u, 0 ≤ s u u)
    (hq : 0 < p (s.symm p)) {w : E} (hspeed : s w w ≤ C^2) :
    p w ≤ C * Real.sqrt (p (s.symm p)) := by
  let n := s.symm p
  let r := Real.sqrt (p n)
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have hr2 : r^2 = p n := Real.sq_sqrt hq.le
  have hn : s n = p := s.apply_symm_apply _
  have hh := hpos (C • n - r • w)
  simp only [map_sub, map_smul, sub_apply,smul_apply,smul_eq_mul, hsym w n, hn] at hh
  by_contra! bad
  nlinarith only [hh, mul_lt_mul_of_pos_left bad (mul_pos hC hr),
    mul_le_mul_of_nonneg_left hspeed (sq_nonneg r),
    congrArg (fun m : ℝ => C^2 * m) hr2]

/-- Shown for: every stationary C² HC patch with symmetric positive rulers,
in arbitrary finite dimension, near a zero with dF(V)<0. DERIVED on HC and
the on-zero contracted equation hZ (both UNTRACED past Z). The derivative
bound holds simultaneously for every HP velocity w. The constant and the
neighborhood come from the fields themselves. -/
theorem stationary_speed_collar {C : ℝ} (hC : 0 < C) {D : Set E} (hD : IsOpen D)
    (s : E → Ruler E) (v : E → E)
    (hs : ContDiffOn ℝ 2 (fun y => (s y).toContinuousLinearMap) D)
    (hv : ContDiffOn ℝ 2 v D) (hsym : ∀ y ∈ D, ∀ i j, s y i j = s y j i)
    (hpos : ∀ y ∈ D, ∀ i ≠ 0, 0 < s y i i) {x : E} (hx : x ∈ D) :
    let F := fun y => share C (s y) (v y)
    (∀ y ∈ D, F y = 0 → defect F (beta s v) y (v y) = 0) → F x = 0 →
    fderiv ℝ F x (v x) < 0 →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y ∧
      ∀ w, s y w w ≤ C^2 → fderiv ℝ F y (v y + w) ≤ K * |F y| := by
  intro F hZ hx0 hin
  let p := fderiv ℝ F
  let q := fun y => p y ((s y).symm (p y))
  let m := fun y => p y (v y)
  let H := fun y => m y + C * Real.sqrt (q y)
  have Freg (y : E) (hy : y ∈ D) : ContDiffAt ℝ 2 F y := by
    have sv := (hs.contDiffAt (hD.mem_nhds hy)).clm_apply (hv.contDiffAt (hD.mem_nhds hy))
    exact contDiffAt_const.sub ((sv.clm_apply (hv.contDiffAt (hD.mem_nhds hy))).div_const _)
  have hp : ContDiffAt ℝ 1 p x := (Freg x hx).fderiv_right (by norm_num)
  have hi : ContDiffAt ℝ 1 (fun y => (s y).symm.toContinuousLinearMap) x := by
    have hh := (contDiffAt_map_inverse (n := 1) (s x)).comp x
      ((hs.contDiffAt (hD.mem_nhds hx)).of_le (show 1 ≤ (2 : WithTop ℕ∞) by norm_num))
    simpa only [Function.comp_def,ContinuousLinearMap.inverse_equiv] using hh
  have hq := hp.clm_apply (hi.clm_apply hp)
  have hm := hp.clm_apply ((hv.contDiffAt (hD.mem_nhds hx)).of_le
    (show 1 ≤ (2 : WithTop ℕ∞) by norm_num))
  have hq0 : 0 < q x := by
    have hn : (s x).symm (p x) ≠ 0 := by
      intro hz
      have he := congrArg (s x) hz
      simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero] at he
      exact hin.ne (by change p x (v x) = 0; rw [he]; rfl)
    simpa only [ContinuousLinearEquiv.apply_symm_apply,q] using
      hpos x hx ((s x).symm (p x)) hn
  have hH : ContDiffAt ℝ 1 H x := hm.add (contDiffAt_const.mul (hq.sqrt hq0.ne'))
  have hmneg : ∀ᶠ y in 𝓝 x, m y < 0 := hm.continuousAt.eventually_lt continuousAt_const hin
  have hzH : ∀ᶠ y in 𝓝 x, F y = 0 → H y = 0 := by
    filter_upwards [hD.eventually_mem hx,hmneg] with y hy hmy hFy
    have hpne : p y ≠ 0 := by
      intro hh
      exact hmy.ne (by simp [m,hh])
    have hsq : (m y)^2 = C^2 * q y :=
      (zero_velocity hC.ne' s v y (hZ y hy hFy) hFy hpne).1
    have hqn : 0 ≤ q y := nonneg_of_mul_nonneg_right (hsq ▸ sq_nonneg _) (sq_pos_of_pos hC)
    change m y + C * √(q y) = 0
    have he : (m y)^2 = (C * √(q y))^2 := by rw [mul_pow, Real.sq_sqrt hqn, hsq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
    · exact False.elim (hmy.not_ge (he ▸ mul_nonneg hC.le (Real.sqrt_nonneg _)))
    · linarith
  obtain ⟨K,hK,near⟩ := bound_by_regular_level (ν := v x) hx0 hin.ne (Freg x hx) hH hzH
  refine ⟨K,hK,?_⟩
  have hqp : ∀ᶠ y in 𝓝 x, 0 < q y := continuousAt_const.eventually_lt hq.continuousAt hq0
  filter_upwards [hD.eventually_mem hx, near, hqp] with y hy hbound hqy
  refine ⟨(Freg y hy).differentiableAt (by norm_num),?_⟩
  intro w hw
  have hnn (i : E) : 0 ≤ s y i i := by
    by_cases h : i = 0
    · simp [h]
    · exact (hpos y hy i h).le
  have hw' := support_speed hC (s y) (p y) (hsym y hy) hnn hqy hw
  exact (by simpa only [map_add, H, m, q, p] using add_le_add_right hw' (p y (v y)) :
    fderiv ℝ F y (v y + w) ≤ H y) |>.trans ((le_abs_self _).trans hbound)

/-- Shown for: arbitrary stationary regular inward zeros, arbitrary finite
dimension, and every continuous trace with HP velocity at each interior
time. DERIVED first-arrival obstruction from HC, on-zero R and HP
(UNTRACED as physics). hneg describes approach from F<0; hin is the
incoming orientation at the proposed hit. No prescribed collar, estimate,
alignment at F<0, radial shape or regional density is required.
Applied to (σ, −V) with the path run backwards, the same theorem gives: at a
stationary regular zero where the family moves outward, no path with the speed
bound goes from that zero into F < 0 (CHECK-PAST-ZERO-5B, CHECK B2). So a path
crosses a stationary regular zero only in the direction of the family's motion
at that place; and since R_V = 0 gives dF(V) ≠ 0 at every regular zero
(`regular_zero_of_R`), the direction is one on each connected set of regular
zeros. (The last clause is written: continuity of dF(V) on D.) -/
theorem stationary_no_first_return {C : ℝ} (hC : 0 < C) {D : Set E} (hD : IsOpen D)
    (s : E → Ruler E) (v : E → E)
    (hs : ContDiffOn ℝ 2 (fun y => (s y).toContinuousLinearMap) D)
    (hv : ContDiffOn ℝ 2 v D) (hsym : ∀ y ∈ D, ∀ i j, s y i j = s y j i)
    (hpos : ∀ y ∈ D, ∀ i ≠ 0, 0 < s y i i) {a b : ℝ} (hab : a < b)
    (γ : ℝ → E) (hγ : ContinuousOn γ (Icc a b)) (hx : γ b ∈ D) :
    let F := fun y => share C (s y) (v y)
    (∀ y ∈ D, F y = 0 → defect F (beta s v) y (v y) = 0) →
    (∀ t ∈ Ioo a b, F (γ t) < 0) → fderiv ℝ F (γ b) (v (γ b)) < 0 →
    (∀ t ∈ Ioo a b, ∃ w, s (γ t) w w ≤ C^2 ∧ HasDerivAt γ (v (γ t) + w) t) →
    F (γ b) ≠ 0 := by
  intro F hZ hneg hin hpath hz
  obtain ⟨K,_,hNear⟩ := stationary_speed_collar hC hD s v hs hv hsym hpos hx hZ hz hin
  have htNear := (hγ b (right_mem_Icc.mpr hab.le)).tendsto hNear
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhdsWithin_iff.mp htNear
  obtain ⟨l,hl,hb⟩ := exists_between (max_lt hab (sub_lt_self b hr))
  have hal := (le_max_left _ _).trans_lt hl
  have hbl := (le_max_right _ _).trans_lt hl
  have subI : Icc l b ⊆ Icc a b := Icc_subset_Icc_left hal.le
  have near (t : ℝ) (ht : t ∈ Icc l b) := hrb (show t ∈ Metric.ball b r ∩ Icc a b from
    ⟨by rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]; linarith [ht.1],
      subI ht⟩)
  let g := F ∘ γ
  let f := fun t => Real.exp (K*t) * g t
  have gc : ContinuousOn g (Icc l b) := fun t ht =>
    ((near t ht).1.continuousAt.comp_continuousWithinAt ((hγ.mono subI) t ht))
  have fc : ContinuousOn f (Icc l b) :=
    (show Continuous (fun t : ℝ => Real.exp (K*t)) by fun_prop).continuousOn.mul gc
  have fd (t : ℝ) (ht : t ∈ Ioo l b) : ∃ z : ℝ, HasDerivAt f z t ∧ z ≤ 0 := by
    have htab : t ∈ Ioo a b := ⟨hal.trans ht.1,ht.2⟩
    obtain ⟨w,hw,hd⟩ := hpath t htab
    have d := (near t (Ioo_subset_Icc_self ht)).1.hasFDerivAt.comp_hasDerivAt t hd
    have bound := (near t (Ioo_subset_Icc_self ht)).2 w hw
    rw [abs_of_neg (hneg t htab)] at bound
    have ef := (((hasDerivAt_id t).const_mul K).exp).mul d
    refine ⟨_,ef,?_⟩
    change Real.exp (K*t)*(K*1)*g t + Real.exp (K*t) * fderiv ℝ F (γ t) (v (γ t)+w) ≤ 0
    change fderiv ℝ F (γ t) (v (γ t)+w) ≤ K * -(g t) at bound
    nlinarith only [mul_le_mul_of_nonneg_left bound (Real.exp_pos (K*t)).le]
  have anti : AntitoneOn f (Icc l b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc l b) fc <;> rw [interior_Icc]
    · intro t ht
      obtain ⟨z,hz',_⟩ := fd t ht
      exact hz'.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨z,hz',hle⟩ := fd t ht
      exact hz'.deriv ▸ hle
  have hf := anti (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb.le
  have h0 : f b = 0 := by simp [f,g,hz]
  exact (mul_neg_of_pos_of_neg (Real.exp_pos (K*l)) (hneg l ⟨hal,hb⟩)).not_ge (h0 ▸ hf)

/-- Shown for: stationary unit ruler and V(x)=1+x on the line. EXPLANATION
member with C=1. Every HP path on the x>0 side misses x=0 at finite time.
The field has its other zero at x=−2, outside the tested approach. -/
example {a b : ℝ} (hab : a < b) (γ : ℝ → ℝ) (hc : ContinuousOn γ (Icc a b))
    (hside : ∀ t ∈ Ioo a b, 0 < γ t)
    (hpath : ∀ t ∈ Ioo a b, ∃ w : ℝ, w^2 ≤ 1 ∧ HasDerivAt γ (1+γ t+w) t) :
    γ b ≠ 0 := by
  let s : ℝ → Ruler ℝ := fun _ => Euclidean
  let v := fun x : ℝ => 1+x
  let F := fun x => share 1 (s x) (v x)
  have se (y i j : ℝ) : s y i j = j*i := by simp [s,Euclidean]
  have fe (y : ℝ) : F y = 1-(1+y)^2 := by simp [F,share,se,v,sq]; ring
  have hR (y : ℝ) (_ : y ∈ (univ : Set ℝ)) (hy : F y = 0) :
      defect F (beta s v) y (v y) = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    simp only [defect,hy,zero_smul,zero_sub,add_apply,neg_apply,smul_apply,smul_eq_mul,zero_apply]
    have lin (p : Cov ℝ) (r : ℝ) : p r = r * p 1 := by
      simpa using p.map_smul r (1 : ℝ)
    rw [lin (fderiv ℝ F y) (v y), lin (beta s v y) z, lin (fderiv ℝ F y) z,
      lin (beta s v y) (v y)]
    ring
  intro hzero
  have d0 := (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).const_sub 1
  have df : HasDerivAt F (-2) 0 := by
    rw [show F = _ from funext fe]
    convert d0 using 1 <;> norm_num
  apply stationary_no_first_return (C := 1) one_pos isOpen_univ s v
    (by change ContDiffOn ℝ 2 (fun _ : ℝ => (Euclidean : Ruler ℝ).toContinuousLinearMap) univ
        exact contDiffOn_const) (by dsimp [v]; fun_prop)
    (fun y _ i j => by rw [se y i j,se y j i]; ring)
    (fun y _ i hi => by rw [se y i i]; exact mul_self_pos.mpr hi) hab γ hc (mem_univ _)
    hR (fun t ht => by change F (γ t) < 0; rw [fe]; nlinarith [hside t ht, sq_nonneg (γ t)])
  · change fderiv ℝ F (γ b) (v (γ b)) < 0
    rw [hzero, fderiv_eq_smul_deriv, df.deriv]
    norm_num [v]
  · intro t ht
    obtain ⟨w,hw,hd⟩ := hpath t ht
    exact ⟨w,by rw [se (γ t) w w]; simpa only [sq,one_mul] using hw,hd⟩
  · change F (γ b) = 0
    norm_num [hzero,fe]

end StationaryBarrier

/-! ### T. Corrections beside the original statements -/
structure Setting where
  G : ℝ
  c : ℝ
  M : ℝ
  hG : 0 < G
  hc : 0 < c
  hM : 0 < M
/-- LEANX, Scale.lean 158. The share in the inner product of the family at a place. -/
noncomputable def fallerF (C : ℝ) (v : E) : ℝ := 1 - ‖v‖ ^ 2 / C ^ 2
noncomputable def gam (κ w : ℝ) : ℝ := 1 / Real.sqrt (1 - κ * w ^ 2)
/-- LEANX, Motion.lean 527. Energy factor in the local comparison. -/
noncomputable def energyFactor (C : ℝ) (u : E) : ℝ := gam (1 / C ^ 2) ‖u‖
def properStep (C : ℝ) (s : E → E → ℝ) (v dx : E) (dT : ℝ) : ℝ :=
  Real.sqrt ((C^2 * dT^2 - s (dx - dT • v) (dx - dT • v)) / C^2)

/-- DERIVED from the family line element, BRIDGE F2/F3. Evaluating it on a
member's tangent gives its own clock and inverts a balance in its reference units.
Shown for: every nonnegative comoving time step and invertible ruler with C≠0. -/
theorem native_clock {C : ℝ} (hc : C ≠ 0) (s : Ruler E) (v : E) (N m : ℝ) :
    (∀ t : ℝ, 0 ≤ t → properStep C (fun u z => s u z) v (t • v) t = t) ∧
    (properStep C (fun u z => s u z) v v 1 * m = N ↔ m = N) := by
  constructor
  · intro t ht
    simp [properStep, hc, Real.sqrt_sq ht]
  · simp [properStep, hc]

/-- Retained round-one statement. Shown for: positive exterior clocks and subluminal speeds. The third conjunct is arithmetic only. -/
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
  have hc := S.hc.ne'
  have hh : 0 < fallerF S.c u := sub_pos.mpr ((div_lt_one (sq_pos_of_pos S.hc)).mpr hu)
  have eq : 1 - 1/S.c^2*‖u‖^2 = fallerF S.c u := by unfold fallerF; ring
  have eγ : energyFactor S.c u = 1 / Real.sqrt (fallerF S.c u) := by unfold energyFactor gam; rw [eq]
  have hg0 : energyFactor S.c u ≠ 0 := eγ ▸ one_div_ne_zero (Real.sqrt_pos.mpr hh).ne'
  have hF : energyFactor S.c u ^ 2 * fallerF S.c u = 1 := by
    rw [eγ,div_pow,Real.sq_sqrt hh.le]; field_simp [hh.ne']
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

/-- CHECK1 correction. Shown for: every platform with positive rate, every
subluminal passing velocity, and every native family ruler. The local boost
is BRIDGE C1 (IMPORT L2). Reading the full balance on T is UNTRACED, NU-8
(the author's msg_1397 'Yes' is a HINT for the time it uses).
The squared family-time interval on a member gives its native clock factor. -/
theorem two_readings_native (S : Setting) (u : E) (hu : ‖u‖^2 < S.c^2)
    (f : ℝ) (hf : 0 < f) (s : Ruler E) (v : E) :
    let γ := energyFactor S.c u
    let e := γ*f
    let F := fallerF S.c u
    let N := S.M/e
    f/γ = e*F ∧ (∀ m : ℝ, f/γ*m = S.M ↔ m=N/F) ∧
    (∀ m : ℝ, properStep S.c (fun i j => s i j) v v 1*m = N ↔ m=N) ∧
    (∀ dT : ℝ, dT + inner ℝ u (dT • u)/(S.c^2*F) = dT/F) := by
  obtain ⟨h₁,h₂,_,h₄⟩ := two_readings S u hu f hf
  exact ⟨h₁,h₂,fun m => (native_clock S.hc.ne' s v _ m).2,h₄⟩

example (S : Setting) (v : ℝ) : ∀ m : ℝ,
    properStep S.c (fun i j : ℝ => Euclidean i j) v v 1 * m = S.M/(energyFactor S.c (0:ℝ)*1)
    ↔ m = S.M/(energyFactor S.c (0:ℝ)*1) :=
  (two_readings_native S 0 (by simpa using sq_pos_of_pos S.hc) 1 one_pos Euclidean v).2.2.1

/-- CHECK1 retained arithmetic. Shown for: positive F. Its two divisions
carry no interpretation of clock comparisons or regional weights. -/
theorem regional_amounts (K G N F : ℝ) (hp : 0 < F) :
    ((K = G*N) ↔ K / Real.sqrt F = G * (N / Real.sqrt F)) ∧
    ((K = G*N) ↔ K / F = G * (N / F)) := by
  have hs := (Real.sqrt_pos.mpr hp).ne'
  constructor <;> constructor <;> intro h <;> field_simp [hp.ne', hs] at * <;> linarith

/-- DERIVED accounting for heterogeneous factors on the same observed events.
Shown for: any measure of entries on any region, integrable signed native and
weighted entries, arbitrary two-cut remainders and any proposed reference
factor. BRIDGE C2 (local IMPORT) supplies each individual weight if applied
physically. Its extension to other entries and cuts is NU-8 (UNTRACED).
The undivided defect has a value even at a platform zero. -/
theorem regional_amounts_general {I : Type*} [MeasurableSpace I] (μ : Measure I)
    (r weight : I → ℝ) (e Aother nativeOther : ℝ)
    (hr : Integrable r μ) (hw : Integrable (fun i => weight i*r i) μ) :
    let A := (∫ i, weight i*r i ∂μ) + Aother
    let N := (∫ i, r i ∂μ) + nativeOther
    A-e*N = (∫ i, (weight i-e)*r i ∂μ) + Aother-e*nativeOther := by
  dsimp only
  simp_rw [sub_mul]
  rw [integral_sub hw (hr.const_mul e),integral_const_mul]
  ring

/-- DERIVED from BRIDGE C2/F2 (IMPORT L2) for rest entries compared on
the same events using their own measure μ; hscale is their shared calibration.
Shown for: arbitrary measured entries, either sign of the remainder and every
region on a T cut. Arest is computed by integration. Aother and nativeOther
are the separately supplied totals of all remaining entries on the two cuts.
NU-8 is precisely the equality on the right, for every cut and every region.
The factors √F and F enter only as a common nonzero divisor of both sides; the
equivalence holds for every nonzero divisor (CHECK-PAST-ZERO-5A, CHECK A2), so
it selects neither weight. -/
theorem regional_amounts_with_remainder {I : Type*} [MeasurableSpace I]
    (μ : Measure I) (f γ r : I → ℝ) {e F : ℝ} (he : 0 < e) (hF : 0 < F)
    (_hi : Integrable r μ) (hscale : ∀ᵐ i ∂μ, γ i * f i = e)
    (Aother nativeOther : ℝ) :
    let A := (∫ i, f i*(γ i*r i) ∂μ) + Aother
    let N := (∫ i, r i ∂μ) + nativeOther
    (A/(e*Real.sqrt F) = N/Real.sqrt F ↔ Aother = e*nativeOther) ∧
    (A/(e*F) = N/F ↔ Aother = e*nativeOther) := by
  have hrest : (∫ i, f i*(γ i*r i) ∂μ) = e*∫ i, r i ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hscale] with i h
    rw [← h]; ring
  dsimp only
  rw [hrest]
  have test (z : ℝ) (hz : z ≠ 0) :
      (e*(∫ i,r i ∂μ)+Aother)/(e*z) = ((∫ i,r i ∂μ)+nativeOther)/z ↔
      Aother = e*nativeOther := by
    field_simp [he.ne', hz]
    constructor <;> intro h <;> linarith
  exact ⟨test _ (Real.sqrt_pos.mpr hF).ne',test _ hF.ne'⟩

example (p q : ℝ) : ((∫ _i : ℝ, 1*(1*(0:ℝ)))+p)/(1*Real.sqrt 1) =
    ((∫ _i : ℝ, (0:ℝ))+q)/Real.sqrt 1 ↔ p=1*q :=
   (regional_amounts_with_remainder (volume : Measure ℝ)
    (fun _ => 1) (fun _ => 1) (fun _ => 0) (e:=1) (F:=1) one_pos one_pos
    (by simp) (by simp) p q).1

/-- Retained round-four statement. Shown for: continuous path levels with
HC symmetric semidefinite rulers, HP relative speed, inward HV alignment
and the indicated drift on the open time interval (UNTRACED past Z). -/
theorem inward_path {a b C : ℝ} (hab : a < b) (g : ℝ → ℝ)
    (hcont : ContinuousOn g (Icc a b)) (hstart : g a < 0)
    (hpath : ∀ t ∈ Ioo a b, ∃ (s : Ruler E) (v w : E) (k drift : ℝ),
      (∀ i j, s i j = s j i) ∧ (∀ i, 0 ≤ s i i) ∧ 0 < k ∧
      C^2 < s v v ∧ s w w ≤ C^2 ∧ drift < k*(s v v-C^2)/2 ∧
      HasDerivAt g (drift-k*s v (v+w)) t) : g b < g a ∧ g b < 0 := by
  have dec : StrictAntiOn g (Icc a b) := strictAntiOn_of_deriv_neg (convex_Icc a b) hcont (by
    rw [interior_Icc]
    intro t ht
    obtain ⟨s,v,w,k,d,hs,hp,hk,_,hw,hd,hg⟩ := hpath t ht
    have hp' := hp (v+w)
    simp only [map_add,add_apply,hs w v] at hp'
    rw [hg.deriv,map_add]
    nlinarith [mul_nonneg hk.le hp',mul_nonneg hk.le (sub_nonneg.mpr hw)])
  have h := dec (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  exact ⟨h,h.trans hstart⟩

/-- DERIVED (CHECK4A A4). Shown for: every semidefinite symmetric ruler and
continuous path level in inward_path, with C positive. Premises before the
barrier conclusion: HC, HP speed, inward HV alignment, future time, initial
negative reading and the displayed strict drift bound, UNTRACED as physics
past Z. Registration would additionally require detector and transport data. -/
theorem inward_path_sharp {a b C : ℝ} (hC : 0 < C) (hab : a < b) (g : ℝ → ℝ)
    (hcont : ContinuousOn g (Icc a b)) (hstart : g a < 0)
    (hpath : ∀ t ∈ Ioo a b, ∃ (s : Ruler E) (v w : E) (k drift : ℝ),
      (∀ i j, s i j = s j i) ∧ (∀ i, 0 ≤ s i i) ∧ 0 < k ∧
      C^2 < s v v ∧ s w w ≤ C^2 ∧
      drift < k*(Real.sqrt (s v v)*(Real.sqrt (s v v) - C)) ∧
      HasDerivAt g (drift-k*s v (v+w)) t) : g b < g a ∧ g b < 0 := by
  have dec : StrictAntiOn g (Icc a b) := strictAntiOn_of_deriv_neg (convex_Icc a b) hcont (by
    rw [interior_Icc]
    intro t ht
    obtain ⟨s,v,w,k,d,hs,hp,hk,hv,hw,hd,hg⟩ := hpath t ht
    rw [hg.deriv]
    set A := s v v with hA
    have hA0 : 0 < A := lt_trans (by positivity) hv
    set r := Real.sqrt A with hr
    have hr0 : 0 < r := Real.sqrt_pos.mpr hA0
    have hrr : r * r = A := Real.mul_self_sqrt hA0.le
    set q := r / C with hq
    have hq0 : 0 < q := div_pos hr0 hC
    have hqC : q * C = r := by rw [hq]; field_simp
    have hp' := hp (v + q • w)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hs w v] at hp'
    have hww : q*q*s w w ≤ q*q*C^2 := mul_le_mul_of_nonneg_left hw (by positivity)
    have hB : -(C*r) ≤ s v w := by
      have h2 : 0 ≤ A + 2*q*s v w + q*q*C^2 := by nlinarith
      have h4 : q * (2*(s v w) + 2*C*r) = A + 2*q*s v w + q*q*C^2 := by
        linear_combination (-(q*C - r)) * hqC + hrr
      have h5 := (mul_nonneg_iff_of_pos_left hq0).mp (h4 ▸ h2)
      linarith
    rw [map_add]
    have h6 : r*(r - C) ≤ A + s v w := by nlinarith [hB, hrr]
    have h7 := mul_le_mul_of_nonneg_left h6 hk.le
    linarith)
  have h := dec (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  exact ⟨h,h.trans hstart⟩

example : (fun t : ℝ => -1-4*t) 1 < (fun t : ℝ => -1-4*t) 0 ∧
    (fun t : ℝ => -1-4*t) 1 < 0 := by
  apply inward_path_sharp (E:=ℝ) (C:=1) one_pos zero_lt_one (fun t : ℝ => -1-4*t) (by fun_prop) (by norm_num)
  intro t ht
  refine ⟨Euclidean,2,0,1,0,fun i j => by change inner ℝ i j = inner ℝ j i; exact real_inner_comm j i,fun i => by change 0 ≤ inner ℝ i i; exact real_inner_self_nonneg,
    one_pos,?_,?_,?_,?_⟩
  all_goals simp [Euclidean]
  norm_num
  simpa using ((hasDerivAt_id t).const_mul 4).const_sub (-1)

/-!
### Premises and law list

The region is tested in the coordinates of the family on the same T cut in all
continuations being compared. A, the observer at infinite distance, keeps its own time. B is the traveller. C in a
formula is the positive limiting speed. No constant is fixed by an observation here.

* UNTRACED, HC (BEYOND 2.2). A positive smooth family ruler and the given split
  continue through Z. `SliceSystem.hs`, `hv`, `pos`, `symm` state the spatial
  assumptions. The clock formula on a stationary exterior is DERIVED conditional
  on the local boost, BRIDGE C1/C6 (IMPORT, special relativity at a place).
* UNTRACED, spatial continuation. `SliceSystem.spatial` tests the contraction
  with V when full=false, the entire alternating form when full=true. The
  Q witnesses satisfy the stronger equation. Its validity as physics goes to
  the author for review, as do the following UNTRACED laws.
* UNTRACED, regional law on a family cut and NU-8. Balance is tested on every
  bounded measurable region in D. LAW (T) on platforms has its own premises,
  H-P (the assistant's reading of the author's hints) and the D12 observation at infinite
  distance (r²·|a| → G𝓜) reported by LAW. Neither transfers a general source to a T cut.
  The examples supply N independently. A central amount M at c enters no
  equation of the system, because every tested region avoids c: one and the
  same family of members meets the system for every real M (CHECK A1), so
  neither its sign nor its relation to L is tested. If an enclosing balance is
  added, the current is the same at every place for every member, so its
  outward total across every sphere about c is 2πL for each member, and the
  balance gives the same M, C²L/(2G), for all of them (written; not in Lean).
  (CHECK-PAST-ZERO-5A, Q13 and section 8.)
* UNTRACED, identification of place labels, rods, clock calibration and grid
  across members. Q's strict differences compare the same marked tangent.
  Spatial analyticity as a physical selection condition is UNTRACED. The real
  analytic identity theorem is mathematics. Q3 adds interior roundness as a
  separate UNTRACED selection condition. CHECK-PAST-ZERO-5A, section 8: "the
  same source" is the same total on the same labelled region; the
  family-measured volume of that region differs by a^d, so the density per the
  family's own volume differs where B ≠ 0 (positive family: ρ/a^d; a1 (a3)).
* F < 1 on D (the seed's family moves relative to the labels everywhere): a
  mathematical hypothesis of the construction, met by both seeds
  (CHECK-PAST-ZERO-5A, section 8).
* UNTRACED, HV orientation, HP future path class and speed bound past Z. Local
  relative speed and the clock root use BRIDGE C1 (IMPORT). R specifies which
  path is timed. Registration also requires propagation to a detector plus
  its response, UNTRACED. No conclusion about reception uses crossing alone.
  For the reversed member's outward-relative light path, transport to every
  finite radius at a finite family time is in Lean (`analytic_outer_null_ray`:
  T finite for every z > 0, r = Rz²); to A at infinite distance only as
  T → ∞. The energy share on arrival and the response are not computed. With
  the family inward at a stationary regular zero no such transport begins (S).
  (CHECK-PAST-ZERO-5B, R-2.)
* HINT msg_629: "an photon leaving will pass thru that location. The reason is one of our premises. During the journey, the causal boundard keep changing. It's like the end of a rainbow."
  This quotation supplies no hypothesis of any declaration. The tested moving
  zero is the zero of the share in specified marks and time.
* DERIVED, on the named hypotheses: the rescaled current, the multiplicity and
  matched collar, the path quadratures and barriers, the residual condition
  on regional amounts and the drift inequality. No additional physical law
  enters their proofs. All square roots and integrals use exact real numbers.

### Appendix D. Open gaps and what would close each

-- GAP: For arbitrary prescribed round exterior data and arbitrary independently
-- prescribed totals, determine existence and classify all extensions, including
-- possible nonround ones, and every exterior that is not round (N bodies of
-- arbitrary shape) (CHECK-PAST-ZERO-5A, Q15). The constructions give
-- sufficient data and an explicit subset of solutions. A general
-- existence/classification theorem must solve the spatial and regional
-- equations with those exterior traces. The task's one-positive-source
-- multiplicity question is decided by the constructed sets.
-- STOP: choosing an interior from equal exterior jets would select one member
-- of these sets without a selection hypothesis.

-- GAP: Identify the moving share-zero in a specified grid with an individual
-- observer's causal surface during transport, and predict that surface from a
-- measured source history. AllMoments has no inter-slice evolution law;
-- changing_round_seed admits independent prescribed zero histories for the
-- same changing source. CHECK-PAST-ZERO-5B, R-12: Every positive smooth source
-- history of the shell class, constant included, admits both a fixed and a
-- moving share-zero: `changing_round_seed` admits every smooth z(T) for one
-- k(T), and the zero of `moving_sphere_history` moves at the event when k is
-- constant (v2 (b4)). The slice equations have no law in T, so the source
-- history does not fix the zero's motion; the zero's motion is not carried by
-- the change of the source. The missing connection is between the physical
-- same-event readings, the moving grid, the source cuts, and that observer's
-- boundary definition. A stationary f²=e_C²F comparison does not provide it.

-- GAP: Determine detector reception after a crossing. To predict it requires
-- the path from the crossing to the instrument, transport and response. The
-- local result provides the crossing event within the reversed account.
-- GAP: For a general complete regional amount, obtain Aother=e*nativeOther
-- on corresponding cuts from the physical accounting of all remaining entries.
-- regional_amounts_with_remainder gives the exact test on the exterior F>0.
-- STOP: using a divisor as a source transport law would replace NU-8.

Comparison premise (BEYOND §9(b)): a single physical continuation selected by
the exterior. The same regional law and the same oriented round data have
multiple smooth extensions in the classes proved here. A native rod at a
common interior mark discriminates the exhibited members. The field equations
are not a premise, an equation to solve, or an empirical discriminator here.
-/

end PastZero.Round5

#print axioms PastZero.Round5.radius_sq_derivative
#print axioms PastZero.Round5.radial_seed
#print axioms PastZero.Round5.radial_div
#print axioms PastZero.Round5.smooth_profiles
#print axioms PastZero.Round5.insideLength_data
#print axioms PastZero.Round5.scaleRuler_apply
#print axioms PastZero.Round5.scaleRuler_J
#print axioms PastZero.Round5.isotropic_profile_regular
#print axioms PastZero.Round5.isotropic_profile_equivariance
#print axioms PastZero.Round5.scaleRuler_separates
#print axioms PastZero.Round5.isotropic_profile_deformation
#print axioms PastZero.Round5.round_profile_continuation
#print axioms PastZero.Round5.round_matched_family
#print axioms PastZero.Round5.positive_round_seed
#print axioms PastZero.Round5.changing_round_seed
#print axioms PastZero.Round5.positive_round_continuations
#print axioms PastZero.Round5.positive_exterior_problem
#print axioms PastZero.Round5.inward_profiles
#print axioms PastZero.Round5.inward_divergence
#print axioms PastZero.Round5.inward_analytic_gradient
#print axioms PastZero.Round5.inward_vacuum_data
#print axioms PastZero.Round5.inward_vacuum_system
#print axioms PastZero.Round5.inward_radial_data
#print axioms PastZero.Round5.inward_regular
#print axioms PastZero.Round5.inward_round
#print axioms PastZero.Round5.inward_matched
#print axioms PastZero.Round5.inward_unique_analytic
#print axioms PastZero.Round5.central_source_transfer
#print axioms PastZero.Round5.inward_central_matched
#print axioms PastZero.Round5.SliceSystem.stationary_allMoments
#print axioms PastZero.Round5.velocity_sign_symmetry
#print axioms PastZero.Round5.opposite_solution
#print axioms PastZero.Round5.outward_family_crossing
#print axioms PastZero.Round5.OutwardRadial.quadrature
#print axioms PastZero.Round5.OutwardRadial.travel_times
#print axioms PastZero.Round5.OutwardRadial.distinguished_rates
#print axioms PastZero.Round5.OutwardRadial.min_speed
#print axioms PastZero.Round5.OutwardRadial.barrier
#print axioms PastZero.Round5.OutwardRadial.zero_lower_bound
#print axioms PastZero.Round5.OutwardRadial.no_finite_arrival
#print axioms PastZero.Round5.OutwardRadial.no_first_hit
#print axioms PastZero.Round5.OutwardRadial.reversed_comoving
#print axioms PastZero.Round5.OutwardRadial.split_rates
#print axioms PastZero.Round5.OutwardRadial.share_zero_iff_min_zero
#print axioms PastZero.Round5.OutwardRadial.positive_speed_crossing
#print axioms PastZero.Round5.OutwardRadial.inner_null_no_first_hit
#print axioms PastZero.Round5.OutwardRadial.analytic_inner_null_ray
#print axioms PastZero.Round5.OutwardRadial.analytic_outer_null_ray
#print axioms PastZero.Round5.OutwardRadial.causal_clock_bound
#print axioms PastZero.Round5.OutwardRadial.integrate_clock_bound
#print axioms PastZero.Round5.OutwardRadial.causal_proper_budget
#print axioms PastZero.Round5.OutwardRadial.regular_gap_budget
#print axioms PastZero.Round5.OutwardRadial.reversed_proper_budget
#print axioms PastZero.Round5.OutwardRadial.reversed_proper_limit
#print axioms PastZero.Round5.OutwardRadial.share_gap_identity
#print axioms PastZero.Round5.OutwardRadial.share_regular_gap
#print axioms PastZero.Round5.OutwardRadial.timelike_witness
#print axioms PastZero.Round5.OutwardRadial.timelike_witness_limits
#print axioms PastZero.Round5.relative_zero_motion
#print axioms PastZero.Round5.moving_round_crossing
#print axioms PastZero.Round5.moving_sphere_history
#print axioms PastZero.Round5.increasing_source
#print axioms PastZero.Round5.regular_zero_of_R
#print axioms PastZero.Round5.zero_velocity
#print axioms PastZero.Round5.bound_by_regular_level
#print axioms PastZero.Round5.support_speed
#print axioms PastZero.Round5.stationary_speed_collar
#print axioms PastZero.Round5.stationary_no_first_return
#print axioms PastZero.Round5.native_clock
#print axioms PastZero.Round5.two_readings
#print axioms PastZero.Round5.two_readings_native
#print axioms PastZero.Round5.regional_amounts
#print axioms PastZero.Round5.regional_amounts_general
#print axioms PastZero.Round5.regional_amounts_with_remainder
#print axioms PastZero.Round5.inward_path
#print axioms PastZero.Round5.inward_path_sharp
