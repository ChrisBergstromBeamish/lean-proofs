import Mathlib

/-!
Round four. Setup (task): “an arbitrary distribution of energy, a real inner product space of places of any finite dimension, every moment, no place singled out, and no approximation of any order.”
HINT msg_1283: “We used frame C to infer what happens at frame A after it crosses”.
A keeps the far time. C names the free family in prose and the speed in formulas.
B is a passing body. Spatial derivatives and regional amounts refer to the same T.
Requires: the exterior split (BRIDGE C6), LAW on its stated domain. Past Z the
split (HC), spatial equation and regional law are hypotheses for review.
Bridge: where F>0 the platform split has f²=e_C²F. Extension: test the free
family's fields at all signs of F. BEYOND §9(b)'s single description across Z
is the comparison premise. No continued field-equation solution enters.
Exports K–P below. Exact reals throughout. Examples are mathematical members.
-/
noncomputable section
open Filter Set MeasureTheory
set_option linter.unusedSectionVars false
open scoped Topology InnerProductSpace ContDiff
namespace PastZero.Round4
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
/-- Family vector in the chosen family's reference units. -/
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

def Qk (k C : ℝ) (s : E → Ruler E) (v : E → E) (x : E) :=
  Q C s v x + (k / C^2) • (s x).symm
    (defect (fun y => share C (s y) (v y)) (beta s v) x (v x))

/-- DERIVED algebra. hC is the nonzero speed domain. CHECK3 §11. -/
theorem forms_agree_iff_R {C : ℝ} (hC : C ≠ 0) (s : E → Ruler E) (v : E → E) (x : E) :
    (∀ k, Qk k C s v x = Q C s v x) ↔
      defect (fun y => share C (s y) (v y)) (beta s v) x (v x) = 0 := by
  constructor
  · intro h
    have h1 := h 1
    simpa [Qk, hC] using h1
  · intro h k
    simp [Qk, h]

/-- DERIVED at h0,hreg, conditional on hR (UNTRACED past Z); hC is the speed domain. -/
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

/-- O/K. DERIVED on hR (HC, UNTRACED past Z); hC is the speed domain.
The converse test for all k is forms_agree_iff_R. -/
theorem hz_forms {C : ℝ} (hC : C ≠ 0) (s : E → Ruler E) (v : E → E) (D : Set E) :
    let F := fun x => share C (s x) (v x)
    let b := beta s v
    ∀ (_hR : ∀ x ∈ D, defect F b x (v x) = 0),
      (∀ k, EqOn (Qk k C s v) (Q C s v) D) ∧
      ∀ x ∈ D, F x = 0 → fderiv ℝ F x ≠ 0 →
        fderiv ℝ F x (v x) ≠ 0 ∧ b x = (C^2 / fderiv ℝ F x (v x)) • fderiv ℝ F x := by
  intro F b h
  exact ⟨fun k x hx => (forms_agree_iff_R hC s v x).2 (h x hx) k,
    fun x hx => regular_zero_of_R hC s v x (h x hx)⟩

/-- K1/O. DERIVED. At a zero, contraction loses no information: the velocity
covector evaluated on the velocity is exactly C². -/
theorem zero_HZ_iff_contracted {C : ℝ} (hc : C ≠ 0) (s : E → Ruler E) (v : E → E) (x : E)
    (hz : share C (s x) (v x) = 0) :
    let F := fun y => share C (s y) (v y)
    HZAt F (beta s v) x ↔ defect F (beta s v) x (v x) = 0 := by
  intro F
  constructor
  · exact fun h => h _
  · intro h u
    have hF : F x = 0 := hz
    have hb : beta s v x (v x) = C^2 := by
      change s x (v x) (v x) = C^2
      unfold share at hz
      field_simp [hc] at hz
      linarith
    have hea (z : E) := DFunLike.congr_fun h z
    simp only [defect, hF, zero_smul, zero_sub, add_apply,
      neg_apply, smul_apply, smul_eq_mul,
      zero_apply, hb] at hea
    apply ContinuousLinearMap.ext
    intro z
    simp only [defect, hF, zero_smul, zero_sub, add_apply,
      neg_apply, smul_apply, smul_eq_mul, zero_apply]
    apply mul_left_cancel₀ (pow_ne_zero 2 hc)
    linear_combination beta s v x u * hea z - beta s v x z * hea u

/-- K1. DERIVED. A smooth rotating velocity of constant norm gives zero
contracted defect everywhere and nonzero full defect everywhere.
The unit orthogonal pair, transverse covector and speed are example data. -/
theorem rotating_defect (s : Ruler E) (a b j : E) (l : Cov E)
    (haa : s a a = 1) (hab : s a b = 0) (hba : s b a = 0) (hbb : s b b = 1)
    (hla : l a = 0) (hlb : l b = 0) (hlj : l j = 1)
    {C v : ℝ} (hv : 0 < v) (hvC : v < C) :
    let V := fun x => (v * Real.cos (l x)) • a + (v * Real.sin (l x)) • b
    let F := fun x => share C s (V x)
    ∀ x, defect F (beta (fun _ => s) V) x (V x) = 0 ∧
      ¬ HZAt F (beta (fun _ => s) V) x := by
  intro V F
  let W := fun x => (v * -Real.sin (l x)) • a + (v * Real.cos (l x)) • b
  have ev (t r u w : ℝ) : s (t • a + r • b) (u • a + w • b) = t*u+r*w := by
    simp [map_add, hab,hba,haa,hbb, smul_eq_mul]
    ring
  have sqV (x : E) : s (V x) (V x) = v^2 := by
    rw [show V x = _ from rfl, ev]
    linear_combination v^2 * Real.sin_sq_add_cos_sq (l x)
  have sqW (x : E) : s (W x) (W x) = v^2 := by
    dsimp only [W]
    rw [ev]
    linear_combination v^2 * Real.sin_sq_add_cos_sq (l x)
  have perp (x : E) : s (W x) (V x) = 0 := by
    dsimp only [W,V]
    rw [ev]
    ring
  have hF : F = fun _ => 1-v^2/C^2 := funext fun x => by simp [F,share,sqV]
  have hv' : 0 < 1-v^2/C^2 := by
    have hC : 0 < C := lt_trans hv hvC
    rw [sub_pos, div_lt_one (sq_pos_of_pos hC)]
    nlinarith [mul_pos (sub_pos.mpr hvC) (add_pos hC hv)]
  have hdb (x : E) : fderiv ℝ (beta (fun _ => s) V) x = l.smulRight (s (W x)) := by
    have hd := ((((Real.hasDerivAt_cos (l x)).const_mul v).smul_const (s a)).add
      (((Real.hasDerivAt_sin (l x)).const_mul v).smul_const (s b)))
    have h := hd.hasFDerivAt.comp x l.hasFDerivAt
    convert h.fderiv using 1
    · congr 1
      funext y
      simp [beta, V]
    · ext t w
      simp [W, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  have kernelV (x : E) : l (V x) = 0 := by simp [V,hla,hlb]
  have kernelW (x : E) : l (W x) = 0 := by simp [W,hla,hlb]
  intro x
  have de (u z : E) : defect F (beta (fun _ => s) V) x u z =
      (1-v^2/C^2) * (l u * s (W x) z - l z * s (W x) u) := by
    simp [defect, hF, curlV, hdb x, ContinuousLinearMap.flip_apply,smul_eq_mul]
  constructor
  · apply ContinuousLinearMap.ext
    intro z
    simp [de,kernelV,perp]
  · intro hh
    have h := DFunLike.congr_fun (hh j) (W x)
    rw [de, hlj, sqW, kernelW] at h
    simp only [one_mul, zero_mul, sub_zero, zero_apply] at h
    exact (mul_pos hv' (sq_pos_of_pos hv)).ne' h

example {ι : Type*} [Fintype ι] [DecidableEq ι] (i k j : ι)
    (hik : i ≠ k) (hij : i ≠ j) (hkj : k ≠ j) {C v : ℝ} (hv : 0 < v) (hvC : v < C) :
    let a := EuclideanSpace.single i (1 : ℝ)
    let b := EuclideanSpace.single k (1 : ℝ)
    let l := EuclideanSpace.proj (𝕜 := ℝ) j
    let V := fun x => (v*Real.cos (l x)) • a + (v*Real.sin (l x)) • b
    let F := fun x => share C Euclidean (V x)
    ∀ x, defect F (beta (fun _ => Euclidean) V) x (V x) = 0 ∧
      ¬ HZAt F (beta (fun _ => Euclidean) V) x := by
  intro a b l
  apply rotating_defect Euclidean a b (EuclideanSpace.single j 1) l <;>
    simp_all [a,b,l,Euclidean, EuclideanSpace.inner_single_left,EuclideanSpace.proj]

section System
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- K1. DEFINITION of the candidate system; its use as the law past Z is UNTRACED (HC, the spatial equation past Z, the regional law on T-slices, NU-8) at T. D is an open patch.
Unknowns s=σ and v=V, or also N if the regional amounts are unsupplied.
F,b,J,Q are derived fields. hC, symm, pos, hs,hv specify the HC domain
(UNTRACED as physics past Z). full selects the spatial HZ class or the R
class. Both are UNTRACED there. balance is the candidate T-slice law:
C² ∫_B div((J/2)Q)=4πG N(B) on every bounded measurable B⊆D.
Exterior data, when given, are restrictions on these same fields in a common
grid, e_C and time cut. A platform shared time also requires a primitive
of b/(C²F) there. Joint time regularity belongs to the evolving chart. -/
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

/-- K2. DERIVED. h and hG fix the source on precisely the tested regions.
A prescribed nonzero amount on a volume-null region excludes every regular
solution there. NU-8 concerns the independent physical reading of N. -/
theorem source_on_regions {C G : ℝ} {D : Set E} {s : E → Ruler E} {v : E → E}
    {N : Set E → ℝ} (h : familyTotals C G D s v N) (hG : G ≠ 0) :
    Regions D fun B => N B =
      C^2 * (∫ x in B, div (fun y => (J (s y)/2) • Q C s v y) x) / (4*Real.pi*G) ∧
      (volume B = 0 → N B = 0) := by
  intro B hB hb hm
  have he := (h.2 B hB hb hm).2
  have hk : 4*Real.pi*G ≠ 0 := by positivity
  have eq := (eq_div_iff hk).2 ((mul_comm (N B) _).trans he.symm)
  exact ⟨eq, fun hz => by rw [eq, setIntegral_measure_zero _ hz]; simp⟩

/-- K2. DERIVED from hR with transverse direction V (hn). All entries of
the defect are determined by the restriction of db to level tangents.
This identifies the quantity transported on the two punctured halves. -/
theorem defect_tangents (F : E → ℝ) (b : E → Cov E) (x V u w : E)
    (hn : fderiv ℝ F x V ≠ 0) (hR : defect F b x V = 0) :
    let p := fderiv ℝ F x
    let P := fun y => y - (p y/p V) • V
    defect F b x u w = F x * curlV b x (P u) (P w) := by
  intro p P
  have h (z) := DFunLike.congr_fun hR z
  simp only [defect,curlV,ContinuousLinearMap.flip_apply,add_apply,sub_apply,
    smul_apply,smul_eq_mul,zero_apply] at h
  dsimp only [P,p]
  simp only [defect,curlV,ContinuousLinearMap.flip_apply,add_apply,sub_apply,
    smul_apply,smul_eq_mul,map_sub,map_smul]
  field_simp [hn]
  linear_combination (p u * p V) * h w - (p w * p V) * h u

/-- K2. DERIVED trace in the regular coordinate r=F. A differentiable
tangent coefficient g=db(Pu,Pw) which vanishes on the exterior r≥0
has zero trace even after division by r. hg is calculus, hext is the
one-sided HZ consequence. -/
theorem tangent_trace_div {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0)
    (hext : ∀ᶠ r in 𝓝[≥] (0:ℝ), g r = 0) :
    Tendsto (fun r => g r / r) (𝓝[≠] 0) (𝓝 0) := by
  have h0 : g 0 = 0 := hext.self_of_nhdsWithin (by simp)
  have eq : g =ᶠ[𝓝[≥] (0:ℝ)] fun _ => 0 := hext
  have hd := hg.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq eq.symm h0.symm
  have hz : deriv g 0 = 0 := hd.derivWithin (uniqueDiffWithinAt_Ici _ ) |>.symm.trans
    ((hasDerivWithinAt_const (0:ℝ) (Ici 0) (0:ℝ)).derivWithin (uniqueDiffWithinAt_Ici _))
  have lim := hg.hasDerivAt.tendsto_slope
  simpa [slope_fun_def_field,h0,hz] using lim

/-- K2. DERIVED pointwise completion of the ruler. Given m=b(V)≠0, the
remaining bilinear data are exactly the restriction to ker b. Positivity
and the differential and regional equations still apply to this block.
hs is symmetry; hm follows near a zero from C≠0 and continuity. -/
theorem ruler_blocks (s : Ruler E) (v : E) (hs : ∀ u w, s u w = s w u)
    (hm : s v v ≠ 0) (u w : E) :
    let b := s v
    let P := fun z => z - (b z / b v) • v
    b (P u) = 0 ∧ s u w = b u * b w / b v + s (P u) (P w) := by
  dsimp only
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
  rw [hs u v]
  constructor <;> field_simp [hm] <;> ring

/-- K2. IMPORT mathematical identity theorem. ha,hb specify analytic
fields on connected D (hc); this extra physical regularity is UNTRACED.
An exterior germ he near x∈D fixes BOTH fields throughout D among existing
analytic candidates, on fixed labels. At most one restriction extends it. -/
theorem analytic_extension_unique {s r : E → Ruler E} {v w : E → E} {D : Set E}
    (hc : IsPreconnected D) {x : E} (hx : x ∈ D)
    (ha : AnalyticOnNhd ℝ (fun y => ((s y).toContinuousLinearMap, v y)) D)
    (hb : AnalyticOnNhd ℝ (fun y => ((r y).toContinuousLinearMap, w y)) D)
    (he : ∀ᶠ y in 𝓝 x, s y = r y ∧ v y = w y) :
    ∀ y ∈ D, s y = r y ∧ v y = w y := by
  have eq := ha.eqOn_of_preconnected_of_eventuallyEq hb hc hx
    (he.mono fun y h => by dsimp only; rw [h.1, h.2])
  intro y hy
  have h := eq hy
  refine ⟨?_, congrArg Prod.snd h⟩
  apply ContinuousLinearEquiv.ext
  funext u
  exact DFunLike.congr_fun (congrArg Prod.fst h) u

/-- K2. DERIVED regular-zero data. hR is UNTRACED past Z; h0,hp
specify a regular zero. With s and dF fixed the sign of dF(V) is the
only pointwise velocity choice. An oriented exterior trace selects it. -/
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

/-- K2, arbitrary finite dimension. DERIVED for the following constructed
class. U is open; n,L are a chosen coordinate direction and differential.
hs,hJ specify the longitudinal ruler a² and volume aD. hF,hb give the two
profiles in r=Lx. hf,hb' are their derivatives; ha is positivity.
Transverse rulers and D can depend on *every* coordinate. N is any regional
input. The conclusion is an equivalence for every such input. -/
theorem longitudinal_system {C G k : ℝ} {U : Set E} (ho : IsOpen U)
    (s : E → Ruler E) (v : E → E) (n : E) (L : Cov E)
    (a f m : ℝ → ℝ) (D : E → ℝ) (N : Set E → ℝ)
    (ha : ∀ x ∈ U, 0 < a (L x))
    (hs : ∀ x ∈ U, s x n = a (L x)^2 • L)
    (hJ : ∀ x ∈ U, J (s x) = a (L x) * D x)
    (hF : ∀ x ∈ U, share C (s x) (v x) = f (L x))
    (hb : ∀ x ∈ U, beta s v x = m (L x) • L)
    (hf : ∀ x ∈ U, HasDerivAt f (k*a (L x)) (L x))
    (hb' : ∀ x ∈ U, DifferentiableAt ℝ m (L x)) :
    (∀ x ∈ U, HZAt (fun y => share C (s y) (v y)) (beta s v) x) ∧
      (familyTotals C G U s v N ↔ currentTotals C G U (fun x => (k*D x/2) • n) N) := by
  let F := fun x => share C (s x) (v x)
  have dF (x) (hx : x ∈ U) : fderiv ℝ F x = (k*a (L x)) • L := by
    have h := (hf x hx).comp_hasFDerivAt x L.hasFDerivAt
    have near : F =ᶠ[𝓝 x] f ∘ L := (ho.eventually_mem hx).mono fun y hy => hF y hy
    exact near.fderiv_eq.trans h.fderiv
  have curl (x) (hx : x ∈ U) (u : E) : curlV (beta s v) x u = 0 := by
    have h := (((hb' x hx).hasDerivAt.comp_hasFDerivAt x L.hasFDerivAt).smul_const L).fderiv
    have near : beta s v =ᶠ[𝓝 x] fun y => m (L y) • L :=
      (ho.eventually_mem hx).mono fun y hy => hb y hy
    have db := near.fderiv_eq.trans h
    ext w
    simp [curlV, db, ContinuousLinearMap.flip_apply, smul_eq_mul]
    ring
  refine ⟨fun x hx u => ?_, ?_⟩
  · ext w
    change defect F (beta s v) x u w = 0
    simp only [defect, curl x hx, dF x hx, hb x hx, smul_zero, zero_sub, add_apply,
      neg_apply, smul_apply, smul_eq_mul]
    ring
  · let X := fun x => (J (s x)/2) • Q C s v x
    let Y := fun x => (k*D x/2) • n
    have near (x) (hx : x ∈ U) : X =ᶠ[𝓝 x] Y := (ho.eventually_mem hx).mono fun y hy => by
      have q : Q C s v y = (k / a (L y)) • n := by
        apply (s y).injective
        change s y ((s y).symm (fderiv ℝ F y - _)) = _
        rw [ContinuousLinearEquiv.apply_symm_apply, curl y hy, smul_zero, sub_zero,
          dF y hy, map_smul, hs y hy, smul_smul]
        congr 1
        field_simp [(ha y hy).ne']
      dsimp only [X,Y]
      rw [q, hJ y hy, smul_smul]
      congr 1
      field_simp [(ha y hy).ne']
    have hd : EqOn (div X) (div Y) U := fun x hx => by simp only [div,(near x hx).fderiv_eq]
    change currentTotals C G U X N ↔ currentTotals C G U Y N
    apply and_congr
    · exact forall_congr' fun x => forall_congr' fun hx => (near x hx).differentiableAt_iff
    · unfold Regions
      apply forall_congr'; intro B
      apply forall_congr'; intro hB
      apply forall_congr'; intro _
      apply forall_congr'; intro hm
      exact and_congr (integrableOn_congr_fun (hd.mono hB) hm)
        (by rw [setIntegral_congr_fun hm (hd.mono hB)])

/-- DERIVED by the trace of a rank-one map. hD is the calculus domain.
This computes the density for the entire longitudinal system. -/
theorem longitudinal_div (k : ℝ) (D : E → ℝ) (n x : E)
    (hD : DifferentiableAt ℝ D x) :
    div (fun y => (k*D y/2) • n) x = k/2 * fderiv ℝ D x n := by
  have h := ((hD.hasFDerivAt.const_mul (k/2)).smul_const n).fderiv
  unfold div
  simp_rw [show ∀ y, k*D y/2 = (k/2)*D y by intro y; ring]
  rw [h]
  exact LinearMap.trace_smulRight _ _

/-! Explicit local realization of longitudinal_system. In an orthonormal
splitting (r,y), dimension d≥2, take σ=diag(a(r)²,D(r,y)²,1,…), L=dr,
n=∂r, F'=ka, V=±C√(1−F)n/a. Then b=±Ca√(1−F)dr and J=aD.
For ANY smooth coordinate density ρ and k≠0 choose
D(r,y)=D₀(y)+8πG/(C²k)∫ from z to r ρ(t,y)dt. D₀>0 gives a positive
patch. F(z)=0 and 1−F>0 there after shrinking. longitudinal_div gives
C² div X=4πGρ exactly. The initial graph here is a coordinate hyperplane,
chosen for existence only. A prescribed exterior need not have this form.
Replacing the transverse block by any positive block with determinant D²
preserves every equation. This last freedom has positive dimension for d≥3.
In d=2 transverse volume is already free through D₀. For intrinsically
curved examples in any d≥2 take transverse block exp(−2r)I; then
D=exp(−(d−1)r), and ∂r D fixes the same source for every a.
Choose k<0 and two positive a agreeing for r≤z, different for r>z.
The longitudinal sectional curvature is −1/a²−a'/a³ (warping radius
exp(−r), twice differentiated in proper distance). This construction uses
a fixed identification of places. diagonal_family proves the coordinate realization in Lean; the curvature
calculation and the general smooth-density integral here are written mathematics. -/

/-- DERIVED, regular flow coordinates r=F. The pullback of b to the swept
loop has radial component A and loop component B. dB and dA are its continuous
partial derivatives ∂rB and ∂uA. Matching the radial endpoint values closes
the loop. hR is the component r(∂rB−∂uA)=B of the contracted defect equation.
The period of B/r has the same value on both sides, fixed by the derivative
of the undivided period through the zero. -/
theorem transverse_period_across_zero (l h a b : ℝ) (hl : l < 0) (hh : 0 < h)
    (A B dA dB : ℝ → ℝ → ℝ)
    (hB : ContinuousOn B.uncurry (Ioo l h ×ˢ uIcc a b))
    (hcB : ContinuousOn dB.uncurry (Ioo l h ×ˢ uIcc a b))
    (hcA : ∀ r ∈ Ioo l h, ContinuousOn (dA r) (uIcc a b))
    (hdB : ∀ r ∈ Ioo l h, ∀ u ∈ uIcc a b, HasDerivAt (fun z => B z u) (dB r u) r)
    (hdA : ∀ r ∈ Ioo l h, ∀ u ∈ uIcc a b, HasDerivAt (A r) (dA r u) u)
    (hclose : ∀ r ∈ Ioo l h, A r b = A r a)
    (hR : ∀ r ∈ Ioo l h, ∀ u ∈ uIcc a b, r*(dB r u-dA r u) = B r u) :
    let P := fun r => ∫ u in a..b, B r u
    ∀ r ∈ Ioo l h, P r = r * deriv P 0 := by
  intro P
  let I := Ioo l h
  let T := uIcc a b
  have h0 : (0:ℝ) ∈ I := ⟨hl,hh⟩
  let D := fun r => ∫ u in a..b, dB r u
  have cs (r : ℝ) (hr : r ∈ I) : ContinuousOn (dB r) T := hcB.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hr,ht⟩)
  have iB (r : ℝ) (hr : r ∈ I) : IntervalIntegrable (dB r) volume a b := (cs r hr).intervalIntegrable
  have hP (r : ℝ) (hr : r ∈ I) : HasDerivAt P (D r) r := by
    let Φ := fun z : ℝ × ℝ => fderiv ℝ (fun w => B w z.2) z.1
    have hcΦ : ContinuousOn Φ (I ×ˢ T) := by
      have hh' : ContinuousOn (fun z : ℝ × ℝ => dB z.1 z.2 • ContinuousLinearMap.id ℝ ℝ) (I ×ˢ T) :=
        hcB.smul continuousOn_const
      apply hh'.congr
      rintro ⟨v,u⟩ hv
      apply ContinuousLinearMap.ext
      intro t
      simp [Φ, fderiv_eq_smul_deriv, (hdB v hv.1 u hv.2).deriv, mul_comm]
    have hder := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (𝕜 := ℝ) (μ := volume) (isOpen_Ioo.mem_nhds hr) hB
      (fun u hu v hv => (hdB v hv u hu).differentiableAt.differentiableWithinAt) hcΦ
    have ci : ContinuousOn (fun t => Φ (r,t)) T := hcΦ.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hr,ht⟩)
    have he := hder.hasDerivAt
    rw [ContinuousLinearMap.intervalIntegral_apply ci.intervalIntegrable] at he
    convert he using 1
    exact intervalIntegral.integral_congr fun t ht => by simp [Φ, (hdB r hr t ht).deriv]
  have heq (r : ℝ) (hr : r ∈ I) : r * D r = P r := by
    have hrad : (∫ u in a..b, dA r u) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (hdA r hr) (hcA r hr).intervalIntegrable, hclose r hr, sub_self]
    calc
      r*D r = r*((∫ u in a..b, dB r u) - ∫ u in a..b, dA r u) := by simp [D, hrad]
      _ = ∫ u in a..b, r*(dB r u-dA r u) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (iB r hr) (hcA r hr).intervalIntegrable]
      _ = P r := intervalIntegral.integral_congr (hR r hr)
  have P0 : P 0 = 0 := by simpa using (heq 0 h0).symm
  have slope0 : Tendsto (fun t => P t / t) (𝓝[≠] 0) (𝓝 (deriv P 0)) := by
    simpa [P0, div_eq_mul_inv, mul_comm] using (hP 0 h0).differentiableAt.hasDerivAt.tendsto_slope_zero
  have side (J : Set ℝ) (ho : IsOpen J) (hp : IsPreconnected J) (hJI : J ⊆ I)
      (hJ' : ∀ t ∈ J, t ≠ 0) (hz : (0:ℝ) ∈ closure J) (r : ℝ) (hr : r ∈ J) :
      P r = r * deriv P 0 := by
    have dz (t : ℝ) (ht : t ∈ J) : HasDerivAt (fun w => P w / w) 0 t := by
      have d := (hP t (hJI ht)).div (hasDerivAt_id t) (hJ' t ht)
      have he : (D t * t - P t * 1) / t^2 = 0 := by rw [mul_one, ← heq t (hJI ht)]; ring
      exact he ▸ d
    have hc (t : ℝ) (ht : t ∈ J) : P t/t = P r/r := ho.is_const_of_deriv_eq_zero hp
      (fun y hy => (dz y hy).differentiableAt.differentiableWithinAt) (fun y hy => (dz y hy).deriv) ht hr
    have : NeBot (𝓝[J] 0) := mem_closure_iff_nhdsWithin_neBot.mp hz
    have hlim := slope0.mono_left (nhdsWithin_mono 0 (show J ⊆ ({0}:Set ℝ)ᶜ from hJ'))
    have hn : ∀ᶠ t in 𝓝[J] (0:ℝ), t ∈ J := self_mem_nhdsWithin
    have equal : deriv P 0 = P r/r := tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds
      (hn.mono fun t ht => hc t ht)
    rw [equal]; field_simp [hJ' r hr]
  intro r hr
  obtain hr' | rfl | hr' := lt_trichotomy r 0
  · apply side (Ioo l 0) isOpen_Ioo (convex_Ioo l 0).isPreconnected (fun y hy => ⟨hy.1,hy.2.trans hh⟩)
      (fun y hy => ne_of_lt hy.2) _ r ⟨hr.1,hr'⟩
    rw [closure_Ioo hl.ne]
    exact ⟨hl.le,le_rfl⟩
  · simp [P0]
  · apply side (Ioo 0 h) isOpen_Ioo (convex_Ioo 0 h).isPreconnected (fun y hy => ⟨hl.trans hy.1,hy.2⟩)
      (fun y hy => ne_of_gt hy.1) _ r ⟨hr',hr.2⟩
    rw [closure_Ioo hh.ne]
    exact ⟨le_rfl,hh.le⟩

/-- DERIVED. Pulling the alternating defect back along any C² chart gives
its value on the pushed-forward directions. The second derivatives of the
chart cancel by symmetry. In a flow chart use F∘H=r and DH(1,0) along V. -/
theorem defect_pullback_chart {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : E → ℝ} {b : E → E →L[ℝ] ℝ} {H : X → E} {z : X}
    (hH : ContDiffAt ℝ 2 H z) (hF : DifferentiableAt ℝ F (H z))
    (hb : DifferentiableAt ℝ b (H z)) (u v : X) :
    let B := fun q => (b (H q)).comp (fderiv ℝ H q)
    (F ∘ H) z * (fderiv ℝ B z u v - fderiv ℝ B z v u) -
      fderiv ℝ (F ∘ H) z u * B z v + B z u * fderiv ℝ (F ∘ H) z v =
      defect F b (H z) (fderiv ℝ H z u) (fderiv ℝ H z v) := by
  intro B
  have dH := (hH.differentiableAt (by norm_num)).hasFDerivAt
  have dB := ((hb.hasFDerivAt.comp z dH).clm_comp
    ((hH.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have h1 : fderiv ℝ B z = _ := dB
  rw [h1, fderiv_comp z hF dH.differentiableAt]
  simp [B, defect, curlV, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, (hH.isSymmSndFDerivAt (by norm_num)).eq u v, smul_eq_mul]

open AffineMap in
/-- DERIVED, regular flow tube. S is any convex transverse patch and each
triangle may have arbitrary vertices there. B and A are the tangential
covector and radial component of the pulled-back one-form; Br and Az
give their mixed partial derivatives. hR is r(Br−Az)=B. The triangle
circulations on different signed slices obey an exact proportionality. -/
theorem triangle_period_transport {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} (hs : Convex ℝ S) {l h : ℝ} (hl : l < 0) (hh : 0 < h)
    (A : ℝ → X → ℝ) (B Br Az : ℝ → X → X →L[ℝ] ℝ)
    (hB : ContinuousOn B.uncurry (Ioo l h ×ˢ S))
    (hBr : ContinuousOn Br.uncurry (Ioo l h ×ˢ S))
    (hAz : ∀ r ∈ Ioo l h, ContinuousOn (Az r) S)
    (hrB : ∀ r ∈ Ioo l h, ∀ z ∈ S, HasDerivAt (fun q => B q z) (Br r z) r)
    (hzA : ∀ r ∈ Ioo l h, ∀ z ∈ S, HasFDerivAt (A r) (Az r z) z)
    (hR : ∀ r ∈ Ioo l h, ∀ z ∈ S, ∀ v, r*(Br r z v - Az r z v) = B r z v)
    {x y z : X} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    let T := fun r => curveIntegral (𝕜 := ℝ) (B r) (Path.segment x y) +
      curveIntegral (𝕜 := ℝ) (B r) (Path.segment y z) -
      curveIntegral (𝕜 := ℝ) (B r) (Path.segment x z)
    ∀ r ∈ Ioo l h, ∀ q ∈ Ioo l h, q * T r = r * T q := by
  intro T
  let I := Ioo l h
  let J := uIcc (0:ℝ) 1
  have lm (u v : X) (hu : u ∈ S) (hv : v ∈ S) (t : ℝ) (ht : t ∈ J) :
      lineMap u v t ∈ S := hs.lineMap_mem hu hv (by simpa [J, uIcc_of_le zero_le_one] using ht)
  let Eseg := fun (form : ℝ → X → X →L[ℝ] ℝ) (u v : X) (r t : ℝ) => form r (lineMap u v t) (v-u)
  let C := fun (form : ℝ → X → X →L[ℝ] ℝ) (r t : ℝ) =>
    Eseg form x y r t + Eseg form y z r t - Eseg form x z r t
  let Aseg := fun (u v : X) (r t : ℝ) => A r (lineMap u v t)
  let apart := fun r t => Aseg x y r t + Aseg y z r t - Aseg x z r t
  have ce (form) (hform : ContinuousOn (Function.uncurry form) (I ×ˢ S)) {u v} (hu : u ∈ S) (hv : v ∈ S) :
      ContinuousOn (Eseg form u v).uncurry (I ×ˢ J) := by
    have hmap : MapsTo (fun j : ℝ × ℝ => (j.1, lineMap u v j.2)) (I ×ˢ J) (I ×ˢ S) :=
      fun j hj => ⟨hj.1,lm u v hu hv j.2 hj.2⟩
    exact (hform.comp (continuous_fst.prodMk (lineMap_continuous.comp continuous_snd)).continuousOn hmap).eval_const (v-u)
  have cc (form) (hform : ContinuousOn (Function.uncurry form) (I ×ˢ S)) :
      ContinuousOn (C form).uncurry (I ×ˢ J) := ((ce form hform hx hy).add (ce form hform hy hz)).sub (ce form hform hx hz)
  have ca (r : ℝ) (hr : r ∈ I) {u v} (hu : u ∈ S) (hv : v ∈ S) :
      ContinuousOn (Eseg Az u v r) J := ((hAz r hr).comp lineMap_continuous.continuousOn (lm u v hu hv)).eval_const _
  have db (r : ℝ) (hr : r ∈ I) (t : ℝ) (ht : t ∈ J) {u v} (hu : u ∈ S) (hv : v ∈ S) :
      HasDerivAt (fun w => Eseg B u v w t) (Eseg Br u v r t) r :=
    ((hrB r hr _ (lm _ _ hu hv _ ht)).clm_apply (hasDerivAt_const _ _)) |>.congr_deriv (by simp [Eseg])
  have da (r : ℝ) (hr : r ∈ I) (t : ℝ) (ht : t ∈ J) {u v} (hu : u ∈ S) (hv : v ∈ S) :
      HasDerivAt (Aseg u v r) (Eseg Az u v r t) t :=
    (hzA r hr _ (lm _ _ hu hv _ ht)).comp_hasDerivAt t hasDerivAt_lineMap
  have eq (r : ℝ) (hr : r ∈ I) (t : ℝ) (ht : t ∈ J) :
      r*(C Br r t-C Az r t) = C B r t := by
    dsimp only [C,Eseg]
    linear_combination (hR r hr _ (lm _ _ hx hy _ ht) (y-x)) +
      (hR r hr _ (lm _ _ hy hz _ ht) (z-y)) - (hR r hr _ (lm _ _ hx hz _ ht) (z-x))
  have hperiod := transverse_period_across_zero l h 0 1 hl hh apart (C B) (C Az) (C Br)
    (cc B hB) (cc Br hBr) (fun r hr => ((ca r hr hx hy).add (ca r hr hy hz)).sub (ca r hr hx hz))
    (fun r hr t ht => ((db r hr t ht hx hy).add (db r hr t ht hy hz)).sub (db r hr t ht hx hz))
    (fun r hr t ht => ((da r hr t ht hx hy).add (da r hr t ht hy hz)).sub (da r hr t ht hx hz))
    (fun r _ => by simp [apart,Aseg]) eq
  let P := fun r => ∫ t in (0:ℝ)..1, C B r t
  have interval (r : ℝ) (hr : r ∈ I) {u v} (hu : u ∈ S) (hv : v ∈ S) :
      IntervalIntegrable (Eseg B u v r) volume 0 1 :=
    ((ce B hB hu hv).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨hr,ht⟩)).intervalIntegrable
  have hTP (r : ℝ) (hr : r ∈ I) : T r = P r := by
    dsimp only [T,P,C]
    rw [intervalIntegral.integral_sub ((interval r hr hx hy).add (interval r hr hy hz)) (interval r hr hx hz),
      intervalIntegral.integral_add (interval r hr hx hy) (interval r hr hy hz)]
    simp [Eseg,curveIntegral_segment]
  intro r hr q hq
  change ∀ w ∈ I, P w = w * deriv P 0 at hperiod
  rw [hTP r hr, hTP q hq, hperiod r hr, hperiod q hq]; ring

/-- K2. DERIVED on an open convex slice hS,hconv. The reference covector
has symmetric derivative hclosed. If htriangle transfers its segment
identities, the new covector also has a symmetric derivative. -/
theorem symmetric_derivative_of_triangle_transfer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsOpen S)
    (hconv : Convex ℝ S) (w₀ w : E → E →L[ℝ] ℝ)
    (h₀ : DifferentiableOn ℝ w₀ S) (hw : DifferentiableOn ℝ w S)
    (hclosed : ∀ x ∈ S, ∀ u v, fderiv ℝ w₀ x u v = fderiv ℝ w₀ x v u)
    (htriangle : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      curveIntegral w₀ (Path.segment a b) + curveIntegral w₀ (Path.segment b c) =
        curveIntegral w₀ (Path.segment a c) →
      curveIntegral w (Path.segment a b) + curveIntegral w (Path.segment b c) =
        curveIntegral w (Path.segment a c)) :
    ∀ x ∈ S, ∀ u v, fderiv ℝ w x u v = fderiv ℝ w x v u := by
  intro x hx
  have add (a b c : E) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :=
    htriangle a ha b hb c hc (hconv.curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric
      (fun y hw => (h₀.differentiableAt (hS.mem_nhds hw)).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy u _ v _ => hclosed y hy u v) ha hb hc)
  let f := fun b => curveIntegral w (Path.segment x b)
  have df (b : E) (hb : b ∈ S) : HasFDerivAt f (w b) b := by
    have src := HasFDerivWithinAt.curveIntegral_segment_source hconv hw.continuousOn hb
    have translated := src.const_add (curveIntegral w (Path.segment x b))
    exact (translated.congr' (fun c hc => (add x b c hx hb hc).symm) hb).hasFDerivAt (hS.mem_nhds hb)
  exact second_derivative_symmetric_of_eventually ((hS.eventually_mem hx).mono df)
    (hw.differentiableAt (hS.mem_nhds hx)).hasFDerivAt

/-- DERIVED, in a regular r=F flow chart over the open convex slice S.
The named derivatives and their continuity are the regularity used. hR is
the mixed component of the contracted equation. At a positive level e the
exterior data supply closed B. At each signed level the first conclusion
gives the transverse derivative symmetry; the second evaluates the full
two-form r db−dr∧b on arbitrary directions (u₀,u),(v₀,v). -/
theorem regular_flow_chart_HZ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} (ho : IsOpen S) (hs : Convex ℝ S) {l h : ℝ} (hl : l < 0) (hh : 0 < h)
    (A : ℝ → X → ℝ) (B Br Az : ℝ → X → X →L[ℝ] ℝ)
    (hB : ContinuousOn B.uncurry (Ioo l h ×ˢ S))
    (hBr : ContinuousOn Br.uncurry (Ioo l h ×ˢ S))
    (hAz : ∀ r ∈ Ioo l h, ContinuousOn (Az r) S)
    (hrB : ∀ r ∈ Ioo l h, ∀ z ∈ S, HasDerivAt (fun q => B q z) (Br r z) r)
    (hzA : ∀ r ∈ Ioo l h, ∀ z ∈ S, HasFDerivAt (A r) (Az r z) z)
    (hzB : ∀ r ∈ Ioo l h, DifferentiableOn ℝ (B r) S)
    (hR : ∀ r ∈ Ioo l h, ∀ z ∈ S, ∀ v, r*(Br r z v - Az r z v) = B r z v)
    {e : ℝ} (he : e ∈ Ioo l h) (hepos : 0 < e)
    (hext : ∀ z ∈ S, ∀ u v, fderiv ℝ (B e) z u v = fderiv ℝ (B e) z v u) :
    ∀ r ∈ Ioo l h, ∀ z ∈ S, ∀ u v : X,
      fderiv ℝ (B r) z u v = fderiv ℝ (B r) z v u ∧
      ∀ u₀ v₀ : ℝ, r * (u₀*Br r z v - v₀*Br r z u + v₀*Az r z u - u₀*Az r z v +
        fderiv ℝ (B r) z u v - fderiv ℝ (B r) z v u) =
        u₀*(A r z*v₀ + B r z v) - v₀*(A r z*u₀ + B r z u) := by
  intro r hr
  have htr {x y z : X} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :=
    triangle_period_transport hs hl hh A B Br Az hB hBr hAz hrB hzA hR hx hy hz r hr e he
  have symm : ∀ z ∈ S, ∀ u v, fderiv ℝ (B r) z u v = fderiv ℝ (B r) z v u := by
    apply symmetric_derivative_of_triangle_transfer ho hs (B e) (B r) (hzB e he) (hzB r hr) hext
    intro x hx y hy z hz heq
    have ht := htr hx hy hz
    dsimp only at ht
    rw [heq, sub_self, mul_zero] at ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hepos.ne')
  intro z hz u v
  refine ⟨symm z hz u v, ?_⟩
  intro u₀ v₀
  rw [symm z hz u v]
  linear_combination u₀ * hR r hr z hz v - v₀ * hR r hr z hz u

end System

/-! In a regular crossing patch set r=F. Take a small transverse disk on
Z and flow along V. Its flow derivative at the disk is invertible because
dF(V)≠0 (regular_zero_of_R). The C² local flow of C² V and the inverse
function theorem first give coordinates (time along V, disk label). Since
the derivative of F along this flow is nonzero, replacing that first
coordinate by F gives a C² chart H. This is the written chart construction.
defect_pullback_chart proves covariance in Lean for any such chart.
Write the pulled-back one-form A dr+B. Then DH(∂r)=V/dF(V), and R=0
is exactly r(∂rB−d_y A)=B. For a loop in the disk, integrating removes
d_y A. Its period I is C¹ across zero and satisfies r I'=I. Hence
I(r)=r I'(0) on both sides. One exterior HZ slice makes every small
triangle period zero. On a convex transverse disk the segment primitive
then gives symmetric d_y B on each slice. regular_flow_chart_HZ proves
this for every pair of directions. Thus HZ is forced near this matched
regular zero *if R=0 holds on both sides*. With only exterior HZ,
continuity supplies the boundary trace. Neither implication selects the
physical equation on an unobserved patch. A global time primitive has
the further period condition on each non-simply-connected component. -/

section DiagonalRulers
variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive lengths in an arbitrary orthonormal basis give a ruler. -/
def diagonalRuler (e : OrthonormalBasis ι ℝ E) (w : ι → ℝ) (hw : ∀ i, 0 < w i) : Ruler E :=
  let u := fun i => Units.mk0 ((w i)^2) (pow_ne_zero _ (hw i).ne')
  (e.toBasis.equiv (e.toBasis.unitsSMul u) (Equiv.refl ι)).toContinuousLinearEquiv.trans Euclidean

/-- K2. DERIVED. The squared lengths are the diagonal coefficients and their
positive square roots multiply to the volume coefficient J. -/
theorem diagonal_ruler_data (e : OrthonormalBasis ι ℝ E) (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    let s := diagonalRuler e w hw
    (∀ i, s (e i) = w i ^ 2 • Euclidean (e i)) ∧ J s = ∏ i, w i ∧
      (∀ u v, s u v = ∑ i, w i ^ 2 * ⟪e i,u⟫_ℝ * ⟪e i,v⟫_ℝ) ∧
      (∀ u v, s u v = s v u) ∧ ∀ u ≠ 0, 0 < s u u := by
  intro s
  let U := fun i => Units.mk0 ((w i)^2) (pow_ne_zero _ (hw i).ne')
  let L := e.toBasis.equiv (e.toBasis.unitsSMul U) (Equiv.refl ι)
  have he (i : ι) : s (e i) = w i^2 • Euclidean (e i) := by
    change Euclidean (L (e.toBasis i)) = _
    rw [show L (e.toBasis i) = (e.toBasis.unitsSMul U) i from e.toBasis.equiv_apply i _ _, Module.Basis.unitsSMul_apply]
    change Euclidean ((w i)^2 • e i) = _
    rw [map_smul]
  have hJ : (s.trans Euclidean.symm).toLinearEquiv.toLinearMap = L.toLinearMap := by
    ext x
    exact Euclidean.symm_apply_apply (L x)
  have hform (u v : E) : s u v = ∑ i, w i ^ 2 * ⟪e i,u⟫_ℝ * ⟪e i,v⟫_ℝ := by
    nth_rw 1 [← e.sum_repr' u]
    simp only [map_sum,map_smul,he, sum_apply,smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    change ⟪e i,u⟫_ℝ * (w i^2 * ⟪e i,v⟫_ℝ) = _
    ring
  refine ⟨he,?_,hform,?_,?_⟩
  · unfold J
    rw [hJ, show LinearMap.det L.toLinearMap = ∏ i, (U i : ℝ) from
      (Module.Basis.det_basis _ _).trans (Module.Basis.det_unitsSMul_self _ _)]
    change Real.sqrt (∏ i, w i^2) = _
    rw [Finset.prod_pow, Real.sqrt_sq (Finset.prod_nonneg fun i _ => (hw i).le)]
  · intro u v
    rw [hform,hform v]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro u hu
    have hn : ∃ i, ⟪e i,u⟫_ℝ ≠ 0 := by
      by_contra! h
      apply hu
      simpa [h] using (e.sum_repr' u).symm
    obtain ⟨i,hi⟩ := hn
    simp_rw [hform u u,mul_assoc,← sq]
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i,Finset.mem_univ i,
      mul_pos (sq_pos_of_pos (hw i)) (sq_pos_of_ne_zero hi)⟩

/-- K2. DERIVED. Giving one transverse direction length D and the longitudinal
direction length a realizes any positive transverse volume in dimensions ≥2. -/
theorem two_lengths (e : OrthonormalBasis ι ℝ E) (i k : ι) (hik : i ≠ k)
    (a D : ℝ) (ha : 0 < a) (hD : 0 < D) :
    ∃ s : Ruler E, s (e i) = a^2 • Euclidean (e i) ∧ s (e k) = D^2 • Euclidean (e k) ∧
      J s = a*D ∧ (∀ u v, s u v = s v u) ∧ ∀ u ≠ 0, 0 < s u u := by
  let w := fun j => (if j = i then a else 1) * (if j = k then D else 1)
  have hw (j) : 0 < w j := by dsimp [w]; split_ifs <;> positivity
  obtain ⟨he,hJ,_,hs,hp⟩ := diagonal_ruler_data e w hw
  exact ⟨_,by simpa [w,hik] using he i, by simpa [w,hik.symm] using he k,
    by rw [hJ]; change (∏ j, (if j = i then a else 1)*(if j = k then D else 1)) = _; rw [Finset.prod_mul_distrib]; simp,hs,hp⟩

/-- Smooth positive length functions in fixed orthonormal axes give a smooth ruler. -/
theorem diagonal_ruler_smooth {D : Set E} (e : OrthonormalBasis ι ℝ E)
    (w : E → ι → ℝ) (hp : ∀ x i, 0 < w x i) (hr : ∀ i, ContDiffOn ℝ 2 (fun x => w x i) D) :
    ContDiffOn ℝ 2 (fun x => (diagonalRuler e (w x) (hp x)).toContinuousLinearMap) D := by
  let B := fun i => (Euclidean (e i)).smulRight (Euclidean (e i))
  have heq : (fun x => (diagonalRuler e (w x) (hp x)).toContinuousLinearMap) =
      fun x => ∑ i, (w x i)^2 • B i := by
    funext x
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change diagonalRuler e (w x) (hp x) u v = _
    rw [(diagonal_ruler_data e (w x) (hp x)).2.2.1 u v]
    simp only [sum_apply,smul_apply, B, ContinuousLinearMap.smulRight_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by change _ = (w x i)^2 * (⟪e i,u⟫_ℝ * ⟪e i,v⟫_ℝ); ring
  rw [heq]
  let _ : IsBoundedSMul ℝ (E →L[ℝ] Cov E) := @NormedSpace.toIsBoundedSMul ℝ (E →L[ℝ] Cov E) _ _ _
  exact ContDiffOn.sum fun i _ => ((hr i).pow 2).smul contDiffOn_const

end DiagonalRulers

section DiagonalFamily
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- K2. DERIVED inverse construction in any orthonormal basis with two axes.
The arbitrary smooth transverse volume d can depend on every place. The
profile equations and regularity specify the construction. The physical
identification of N and the use of HZ past Z are UNTRACED (NU-8, HC). -/
theorem diagonal_family {C G k : ℝ} (hC : 0 < C) (U : Set E) (hU : IsOpen U)
    (e : OrthonormalBasis ι ℝ E) (i t : ι) (hit : i ≠ t)
    (a f : ℝ → ℝ) (d : E → ℝ) (ha : ∀ r, 0 < a r) (hd : ∀ x, 0 < d x)
    (hpos : ∀ r, f r < 1) (hder : ∀ r, HasDerivAt f (k*a r) r)
    (ra : ContDiff ℝ 2 a) (rf : ContDiff ℝ 2 f) (rd : ContDiff ℝ 2 d) :
    let n := e i
    let L := Euclidean n
    ∃ s : E → Ruler E, ∃ v : E → E, (∀ x, share C (s x) (v x) = f (L x)) ∧
      (∀ x, s x n = a (L x)^2 • L ∧ s x (e t) = d x^2 • Euclidean (e t) ∧ J (s x)=a (L x)*d x) ∧
      (∀ x j, s x (e j) = ((if j=i then a (L x) else 1) * (if j=t then d x else 1))^2 • Euclidean (e j)) ∧
      (∀ x, v x = (C * Real.sqrt (1-f (L x)) / a (L x)) • n) ∧
      ∀ N, SliceSystem true C G U N s v ↔ currentTotals C G U (fun x => (k*d x/2) • n) N := by
  intro n L
  let w := fun x j => (if j=i then a (L x) else 1) * (if j=t then d x else 1)
  have wp (x j) : 0 < w x j := by
    have := ha (L x); have := hd x
    dsimp only [w]; split_ifs <;> positivity
  let s := fun x => diagonalRuler e (w x) (wp x)
  let m := fun r => C * a r * Real.sqrt (1-f r)
  let v := fun x => (C * Real.sqrt (1-f (L x)) / a (L x)) • n
  have parts (x : E) : s x n = a (L x)^2 • L ∧ s x (e t) = d x^2 • Euclidean (e t) ∧ J (s x)=a (L x)*d x := by
    obtain ⟨he,hJ,_⟩ := diagonal_ruler_data e (w x) (wp x)
    refine ⟨by simpa [s,n,L,w,hit] using he i, by simpa [s,w,hit.symm] using he t,?_⟩
    change J (diagonalRuler e (w x) (wp x)) = _
    rw [hJ]; dsimp only [w]; rw [Finset.prod_mul_distrib]; simp
  have hL : L n = 1 := e.inner_eq_one i
  have hr : ContDiff ℝ 2 (fun r => Real.sqrt (1-f r)) :=
    (contDiff_const.sub rf).sqrt fun r => (sub_pos.mpr (hpos r)).ne'
  have hF (x : E) : share C (s x) (v x) = f (L x) := by
    simp only [share,v,map_smul,smul_apply,smul_eq_mul,(parts x).1,hL,mul_one]
    field_simp [(ha _).ne',hC.ne']
    linear_combination -Real.sq_sqrt (sub_pos.mpr (hpos (L x))).le
  have hb (x : E) : beta s v x = m (L x) • L := by
    simp only [beta,v,map_smul,(parts x).1,smul_smul]
    congr 1
    dsimp [m]; field_simp [(ha _).ne']
  have hs := diagonal_ruler_smooth (D := U) e w wp (fun j => by
    dsimp [w]; split_ifs <;> fun_prop)
  have hv : ContDiff ℝ 2 v := by
    dsimp only [v]
    exact (((contDiff_const.mul hr).div ra (fun r => (ha r).ne')).comp L.contDiff).smul contDiff_const
  refine ⟨s,v,hF,parts,fun x => (diagonal_ruler_data e (w x) (wp x)).1,fun _ => rfl,fun N => ?_⟩
  obtain ⟨hh,ht⟩ := longitudinal_system (G := G) hU s v n L a f m d N
    (fun x _ => ha _) (fun x _ => (parts x).1) (fun x _ => (parts x).2.2)
    (fun x _ => hF x) (fun x _ => hb x) (fun x _ => hder _)
    (fun x _ => ((contDiff_const.mul ra).mul hr).differentiable (by norm_num) _)
  exact ⟨fun h => ht.mp h.balance, fun h =>
    ⟨hC,hU,fun x _ => (diagonal_ruler_data e (w x) (wp x)).2.2.2.1,
     fun x _ => (diagonal_ruler_data e (w x) (wp x)).2.2.2.2,hs,hv.contDiffOn,
     fun x hx u _ => hh x hx u,ht.mpr h⟩⟩
end DiagonalFamily

section Completion
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma ruler_jac_pos (s : Ruler E) (h : ∀ u w, s u w = s w u)
    (p : ∀ u ≠ 0, 0 < s u u) : 0 < J s := by
  classical
  let A := (s.trans Euclidean.symm).toLinearEquiv
  have ev (u w : E) : ⟪A u, w⟫_ℝ = s u w := InnerProductSpace.toDual_symm_apply
  have ha : A.toLinearMap.IsPositive := by
    refine ⟨fun u w => ?_, fun u => ?_⟩
    · change ⟪A u,w⟫_ℝ = ⟪u,A w⟫_ℝ
      exact (ev u w).trans ((h u w).trans ((ev w u).symm.trans (real_inner_comm u (A w))))
    · change 0 ≤ ⟪A u,u⟫_ℝ
      rw [ev]
      by_cases hu : u = 0
      · simp [hu]
      · exact (p _ hu).le
  have hn := ((LinearMap.posSemidef_toMatrix_iff (stdOrthonormalBasis ℝ E)).mpr ha).det_nonneg
  rw [LinearMap.det_toMatrix] at hn
  have hunit := A.isUnit_det (stdOrthonormalBasis ℝ E).toBasis (stdOrthonormalBasis ℝ E).toBasis
  rw [LinearMap.det_toMatrix] at hunit
  exact Real.sqrt_pos.mpr (lt_of_le_of_ne hn hunit.ne_zero.symm)

/-- K1/K2. DERIVED inverse description in the regular symmetric positive class
(hC,hD,hsym,hpos,hs,hv). The ruler s and the velocity v are given. The witnesses are forced: F is the share, b = σ(V,·), j = J (CHECK-PAST-ZERO-4A, CHECK A1) and X = (J/2)Q, so this restates SliceSystem with its derived quantities named. The inverse description (choose F, b, X, j first, then complete σ) is written linear algebra in the comment below; `ruler_blocks` is its pointwise Lean identity. The last three equalities are pointwise algebraic completion tests.
Full HZ or its contraction past Z and the regional balance retain their
UNTRACED physical status (HC, NU-8). -/
theorem profile_completion_iff (full : Bool) {C G : ℝ} {D : Set E} (N : Set E → ℝ)
    (s : E → Ruler E) (v : E → E) (hC : 0 < C) (hD : IsOpen D)
    (hsym : ∀ x ∈ D, ∀ a b, s x a b = s x b a) (hpos : ∀ x ∈ D, ∀ a ≠ 0, 0 < s x a a)
    (hs : ContDiffOn ℝ 2 (fun x => (s x).toContinuousLinearMap) D) (hv : ContDiffOn ℝ 2 v D) :
    SliceSystem full C G D N s v ↔ ∃ (F : E → ℝ) (b : E → Cov E) (X : E → E) (j : E → ℝ),
      currentTotals C G D X N ∧ ∀ x ∈ D,
      (∀ u, (full = true ∨ u = v x) → defect F b x u = 0) ∧
      b x (v x) = C^2*(1-F x) ∧ 0 < j x ∧ s x (v x) = b x ∧ J (s x) = j x ∧
      s x (X x) = (j x/2) • (fderiv ℝ F x - (C^2)⁻¹ • curlV b x (v x)) := by
  constructor
  · intro h
    exact ⟨fun x => share C (s x) (v x), beta s v, _, _, h.balance, fun x hx =>
      ⟨h.spatial x hx, by simp [beta,share]; field_simp, ruler_jac_pos _ (hsym x hx) (hpos x hx),
       rfl,rfl, by simp [Q]⟩⟩
  · rintro ⟨F,b,X,j,hX,k⟩
    have near (x : E) (hx : x ∈ D) :
        (fun y => share C (s y) (v y)) =ᶠ[𝓝 x] F ∧ beta s v =ᶠ[𝓝 x] b := by
      refine ⟨?_,?_⟩ <;> filter_upwards [hD.mem_nhds hx] with y hy
      · rw [share,(k y hy).2.2.2.1,(k y hy).2.1]; field_simp; ring
      · exact (k y hy).2.2.2.1
    have curl (x : E) (hx : x ∈ D) (u : E) : curlV (beta s v) x u = curlV b x u := by
      simp [curlV,(near x hx).2.fderiv_eq]
    refine ⟨hC,hD,hsym,hpos,hs,hv,fun x hx u hu => ?_,?_⟩
    · simpa only [defect,(near x hx).1.fderiv_eq,(near x hx).1.self_of_nhds,
        (near x hx).2.self_of_nhds,curl x hx] using (k x hx).1 u hu
    let Y := fun x => (J (s x)/2) • Q C s v x
    have eqXY (x : E) (hx : x ∈ D) : X =ᶠ[𝓝 x] Y := by
      filter_upwards [hD.mem_nhds hx] with y hy
      apply (s y).injective
      simp [Y,Q,(k y hy).2.2.2.2.2,(near y hy).1.fderiv_eq,curl y hy,(k y hy).2.2.2.2.1]
    have dd : EqOn (div X) (div Y) D := fun x hx => by simp [div,(eqXY x hx).fderiv_eq]
    refine ⟨fun x hx => (eqXY x hx).differentiableAt_iff.mp (hX.1 x hx),fun B hB hb hm => ?_⟩
    have h := hX.2 B hB hb hm
    exact ⟨(integrableOn_congr_fun (dd.mono hB) hm).mp h.1, (setIntegral_congr_fun hm (dd.mono hB)) ▸ h.2⟩
end Completion

/-! How to use the inverse description. For each moment choose F and b
with sufficient regularity. Choose V in the kernel of the alternating
defect, with b(V)=C²(1−F). In the full class the entire defect vanishes.
Choose a differentiable current X satisfying the prescribed regional totals
and choose j>0. Set a=(j/2)(dF−ι_V db/C²). A positive symmetric σ must
map V to b and X to a. These prescriptions define L:W→E* on W=span{V,X}
exactly when they respect all linear relations of V and X. On W one needs
L(w)(w') symmetric and positive definite. Then K=∩_{w∈W} ker L(w)
complements W: evaluation on W maps W isomorphically onto W*, and K
is the kernel of evaluation on E. Every extension is the specified form
on W plus an arbitrary positive form on K, with zero cross terms. In an
adapted basis its determinant is the product of the block determinants
divided by the square of the basis determinant in orthonormal coordinates.
Keep precisely the choices with this determinant equal to j². For fixed
compatible profiles an empty complement adds no choices; on a one-dimensional
complement the determinant fixes the remaining length. In dimension at
least two on K, reciprocal positive stretches along two axes preserve that
determinant. The fields must still fit together with the stated C² regularity
and any observed exterior data. This pointwise block argument is written
linear algebra; ruler_blocks and profile_completion_iff are the Lean
identities. Smooth determinant-preserving changes supported in the interior
can be made when a smooth adapted basis exists on their support.
Neither the auxiliary profiles nor choices outside the tested domain are
extra distinguishable solutions when they produce the same (σ,V) there.

For comparison with CHECK3 §7(6), a fixed flat source on a line determines
ψ'' and leaves ψ(z), ψ'(z) as integration data. A chosen zero fixes
ψ(z)=C²/2. Orientation of ∇φ fixes its sign. The slope d=ψ'(z) is
still arbitrary and nonzero in local_flat_prescribed_zero. Thus the
zero's label and sign alone were never an exhaustive parameter list even
in the flat one-coordinate class. Once the full exterior F is observed
its regular boundary zero and its one-sided derivative are already given;
an observed oriented velocity also fixes the sign there. -/

section Longitudinal
/-- SPECIFIC to one distance coordinate. The coefficient is expressed in the same place labels in every member. -/
def lineRuler (a : ℝ) (ha : 0 < a) : Ruler ℝ :=
  (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (a^2) (pow_ne_zero _ ha.ne'))).trans Euclidean

private lemma line_eval {a : ℝ} (ha : 0 < a) (v w : ℝ) :
    lineRuler a ha v w = a^2 * v * w := by
  change w * (v * a^2) = _
  ring

private lemma line_vec (p : Cov ℝ) (x : ℝ) : p x = x * p 1 := by
  simpa only [smul_eq_mul, mul_one] using p.map_smul x (1 : ℝ)

private lemma line_J {a : ℝ} (ha : 0 < a) : J (lineRuler a ha) = a := by
  rw [J, LinearMap.det_ring]
  change Real.sqrt (Euclidean.symm (Euclidean (1 * a ^ 2))) = _
  simp [Real.sqrt_sq ha.le]

private lemma line_curl (b : ℝ → Cov ℝ) (x u : ℝ) : curlV b x u = 0 := by
  apply ContinuousLinearMap.ext
  intro z
  simp [curlV, fderiv_eq_smul_deriv, ContinuousLinearMap.flip_apply, line_vec (deriv b x) z,
    line_vec (deriv b x) u, smul_eq_mul]
  ring

private lemma line_HZ (F : ℝ → ℝ) (b : ℝ → Cov ℝ) (x : ℝ) : HZAt F b x := by
  intro u
  apply ContinuousLinearMap.ext
  intro z
  simp [defect, line_curl, fderiv_eq_smul_deriv, line_vec (b x) u, line_vec (b x) z,
    smul_eq_mul]
  ring

/-- The smooth coordinate function, the longitudinal ruler length, the velocity and the share.
The parameters z and p give a zero at any chosen place and a family of smooth extensions. -/
def lineParam (p z x : ℝ) := x - z + p * expNegInvGlue (x - z)
def lineLength (p z x : ℝ) :=
  Real.exp (x - z) * Real.exp (lineParam p z x) * (1 + p * deriv expNegInvGlue (x - z))
def lineVelocity (C p z x : ℝ) :=
  C * Real.exp (lineParam p z x / 2) / lineLength p z x
def lineShare (p z x : ℝ) := 1 - Real.exp (lineParam p z x)

private lemma line_pos {p : ℝ} (hp : 0 ≤ p) (z x : ℝ) : 0 < lineLength p z x := by
  dsimp [lineLength]
  have := expNegInvGlue.monotone.deriv_nonneg (x := x-z)
  positivity

def lineMetric (p z : ℝ) (hp : 0 ≤ p) (x : ℝ) := lineRuler _ (line_pos hp z x)

private lemma line_dparam (p z x : ℝ) :
    HasDerivAt (lineParam p z) (1 + p * deriv expNegInvGlue (x-z)) x := by
  have h := (expNegInvGlue.contDiff (n := 1)).differentiable (by norm_num) (x-z)
  have hd := (hasDerivAt_id x).sub_const z
  change HasDerivAt (fun y => (y-z) + p * expNegInvGlue (y-z)) _ x
  simpa [Function.comp_def, Pi.add_def] using hd.add ((h.hasDerivAt.comp x hd).const_mul p)

private lemma line_share {C p : ℝ} (hC : C ≠ 0) (hp : 0 ≤ p) (z x : ℝ) :
    share C (lineMetric p z hp x) (lineVelocity C p z x) = lineShare p z x := by
  have hlen := (line_pos hp z x).ne'
  have he : Real.exp (lineParam p z x / 2) ^ 2 = Real.exp (lineParam p z x) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  unfold share lineMetric lineVelocity lineShare
  rw [line_eval]
  field_simp
  linear_combination -he

private lemma line_current {C p : ℝ} (hC : C ≠ 0) (hp : 0 ≤ p) (z x : ℝ) :
    (J (lineMetric p z hp x) / 2) • Q C (lineMetric p z hp) (lineVelocity C p z) x =
      -(Real.exp (-(x-z))) / 2 := by
  have hF := ((line_dparam p z x).exp).const_sub 1
  have heq := funext (line_share hC hp z)
  have hp' := (line_pos hp z x).ne'
  have hQ : (lineMetric p z hp x) (Q C (lineMetric p z hp) (lineVelocity C p z) x) 1 =
      -(Real.exp (lineParam p z x) * (1 + p * deriv expNegInvGlue (x-z))) := by
    simp [Q, heq, line_curl, show (fun y => lineShare p z y) = (fun y => 1 - Real.exp (lineParam p z y)) from rfl,
      hF.deriv]
  rw [show J (lineMetric p z hp x) = lineLength p z x from line_J _]
  change (lineLength p z x / 2) * _ = _
  rw [show lineMetric p z hp x = lineRuler _ (line_pos hp z x) from rfl, line_eval, mul_one] at hQ
  have hh : lineLength p z x * (lineLength p z x * Q C (lineMetric p z hp) (lineVelocity C p z) x) =
      lineLength p z x * (-Real.exp (-(x-z))) := by
    calc
      _ = -(Real.exp (lineParam p z x) * (1 + p * deriv expNegInvGlue (x-z))) := by linear_combination hQ
      _ = _ := by rw [lineLength, Real.exp_neg]; field_simp
  linarith only [mul_left_cancel₀ hp' hh]

private lemma line_dglue (x : ℝ) (hx : x ≤ 0) : deriv expNegInvGlue x = 0 := by
  simpa [expNegInvGlue.zero_of_nonpos hx] using
    (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x).deriv

private lemma line_regular {C p : ℝ} (hp : 0 ≤ p) (z : ℝ) :
    ContDiff ℝ ∞ (fun x => (lineMetric p z hp x : ℝ →L[ℝ] Cov ℝ)) ∧
    ContDiff ℝ ∞ (lineVelocity C p z) := by
  have h1 : ContDiff ℝ ∞ (deriv expNegInvGlue) :=
    (contDiff_infty_iff_deriv.mp expNegInvGlue.contDiff).2
  have h2 : ContDiff ℝ ∞ (lineParam p z) := by unfold lineParam; fun_prop
  have h3 : ContDiff ℝ ∞ (lineLength p z) := by unfold lineLength; fun_prop
  constructor
  · have eqc : (fun x => (lineMetric p z hp x : ℝ →L[ℝ] Cov ℝ)) =
        (fun x => lineLength p z x ^ 2 • (Euclidean (E := ℝ)).toContinuousLinearMap) := by
      funext x
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      rw [lineMetric, ContinuousLinearEquiv.coe_coe, line_eval]
      change _ = lineLength p z x ^ 2 * (v * u)
      ring
    rw [eqc]
    let _ : IsBoundedSMul ℝ (ℝ →L[ℝ] Cov ℝ) := @NormedSpace.toIsBoundedSMul ℝ (ℝ →L[ℝ] Cov ℝ) _ _ _
    exact (h3.pow 2).smul contDiff_const
  · exact (contDiff_const.mul ((h2.div_const 2).exp)).div h3 fun x => (line_pos hp z x).ne'


/-- A positive density in the fixed place label. C and G carry the normalization of the regional balance. -/
def lineAmount (C G z : ℝ) (B : Set ℝ) :=
  (C^2 * ∫ x in B, Real.exp (-(x-z)) / 2) / (4 * Real.pi * G)

private lemma line_totals {C G p : ℝ} (hC : C ≠ 0) (hG : 0 < G) (hp : 0 ≤ p) (z : ℝ) :
    familyTotals C G univ (lineMetric p z hp) (lineVelocity C p z) (lineAmount C G z) := by
  unfold familyTotals
  rw [funext (line_current hC hp z)]
  refine ⟨fun x _ => by fun_prop, ?_⟩
  intro B _ hb _
  have dX (x : ℝ) : HasDerivAt (fun y => -(Real.exp (-(y-z))) / 2) (Real.exp (-(x-z))/2) x := by
    simpa using (((((hasDerivAt_id x).sub_const z).neg.exp).neg).div_const 2)
  have hdiv (x : ℝ) : div (fun y => -(Real.exp (-(y-z))) / 2) x = Real.exp (-(x-z))/2 := by
    rw [div]
    have hh : (fderiv ℝ (fun y => -(Real.exp (-(y-z))) / 2) x).toLinearMap =
        (Real.exp (-(x-z)) / 2) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
      ext
      change fderiv ℝ (fun y => -(Real.exp (-(y-z))) / 2) x 1 = _
      rw [fderiv_apply_one_eq_deriv, (dX x).deriv]
      simp
    rw [hh, map_smul, LinearMap.trace_id]
    simp
  rw [show div (fun y => -(Real.exp (-(y-z))) / 2) = _ from funext hdiv]
  exact ⟨(ContinuousOn.integrableOn_compact hb.isCompact_closure (by fun_prop)).mono_set subset_closure,
    by unfold lineAmount; field_simp [Real.pi_ne_zero, hG.ne']⟩

/-- K2. DERIVED membership in the written system for every p≥0 and every zero z.
SPECIFIC to one distance coordinate and its displayed source. The physical use of
HZ past Z is UNTRACED (HC), and identifying this source with an observed amount is
UNTRACED (NU-8). The differential and integral calculations are mathematics.
In one distance coordinate HZ holds for every F and b (`line_HZ`), so the HZ conjunct carries nothing here; the content is the regional balance with one source for every p. -/
theorem longitudinal_members {C G p : ℝ} (hC : 0 < C) (hG : 0 < G) (hp : 0 ≤ p) (z : ℝ) :
    ContDiff ℝ ∞ (fun x => (lineMetric p z hp x : ℝ →L[ℝ] Cov ℝ)) ∧
    ContDiff ℝ ∞ (lineVelocity C p z) ∧
    (∀ x u v, lineMetric p z hp x u v = lineMetric p z hp x v u) ∧
    (∀ x u, u ≠ 0 → 0 < lineMetric p z hp x u u) ∧
    (∀ x, 0 < lineVelocity C p z x) ∧
    (∀ x, share C (lineMetric p z hp x) (lineVelocity C p z x) = lineShare p z x) ∧
    (∀ x, HZAt (fun y => share C (lineMetric p z hp y) (lineVelocity C p z y))
      (beta (lineMetric p z hp) (lineVelocity C p z)) x) ∧
    familyTotals C G univ (lineMetric p z hp) (lineVelocity C p z) (lineAmount C G z) ∧
    lineShare p z z = 0 ∧ HasDerivAt (lineShare p z) (-1) z := by
  obtain ⟨hs,hv⟩ := line_regular (C := C) hp z
  refine ⟨hs,hv, ?_, ?_, ?_, line_share hC.ne' hp z, fun x => line_HZ _ _ _,
    line_totals hC.ne' hG hp z, by simp [lineShare, lineParam], ?_⟩
  · intro x u v
    unfold lineMetric
    rw [line_eval, line_eval]
    ring
  · intro x u hu
    unfold lineMetric
    rw [line_eval, mul_assoc, ← sq]
    exact mul_pos (sq_pos_of_pos (line_pos hp z x)) (sq_pos_of_ne_zero hu)
  · intro x
    exact div_pos (mul_pos hC (Real.exp_pos _)) (line_pos hp z x)
  · change HasDerivAt (fun x => 1 - Real.exp (lineParam p z x)) _ z
    simpa [lineParam, line_dglue 0 le_rfl] using ((line_dparam p z z).exp.const_sub 1)

/-- K2/M. DERIVED for every ordered pair, with labels held fixed. The members
agree through Z. At every label past Z both their shares and their ruler
readings of the same distance vector differ. -/
theorem longitudinal_separation {C p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (z : ℝ) :
    (∀ x ≤ z, lineMetric p z hp x = lineMetric q z (hp.trans hpq.le) x ∧
      lineVelocity C p z x = lineVelocity C q z x ∧ lineShare p z x = lineShare q z x) ∧
    ∀ x > z, lineShare q z x < lineShare p z x ∧ lineShare p z x < 0 ∧
      lineMetric p z hp x 1 1 < lineMetric q z (hp.trans hpq.le) x 1 1 := by
  constructor
  · intro x hx
    have hh := sub_nonpos.mpr hx
    have hL : lineLength p z x = lineLength q z x := by
      simp [lineLength, lineParam, expNegInvGlue.zero_of_nonpos hh, line_dglue _ hh]
    refine ⟨by unfold lineMetric; simp only [hL], ?_, ?_⟩
    · simp [lineVelocity, lineParam, hL, expNegInvGlue.zero_of_nonpos hh]
    · simp [lineShare, lineParam, expNegInvGlue.zero_of_nonpos hh]
  · intro x hx
    have hr := sub_pos.mpr hx
    have hgl := expNegInvGlue.pos_of_pos hr
    have hp0 : 0 < lineParam p z x := add_pos_of_pos_of_nonneg hr (mul_nonneg hp hgl.le)
    have hu : lineParam p z x < lineParam q z x := add_lt_add_right (mul_lt_mul_of_pos_right hpq hgl) _
    have he := Real.exp_lt_exp.mpr hu
    have hd := expNegInvGlue.monotone.deriv_nonneg (x := x-z)
    have hpd : 0 < 1 + p * deriv expNegInvGlue (x-z) := by positivity
    have hd' := add_le_add_left (mul_le_mul_of_nonneg_right hpq.le hd) 1
    have hL : lineLength p z x < lineLength q z x := calc
      _ < (Real.exp (x-z) * Real.exp (lineParam q z x)) * (1+p*deriv expNegInvGlue (x-z)) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left he (Real.exp_pos _)) hpd
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [add_comm] using hd') (by positivity)
    refine ⟨by dsimp [lineShare]; linarith, by simpa [lineShare] using Real.one_lt_exp_iff.mpr hp0, ?_⟩
    simp only [lineMetric, line_eval, mul_one]
    nlinarith [line_pos hp z x, line_pos (hp.trans hpq.le) z x, sq_nonneg (lineLength p z x)]

/-- L2. DERIVED signed longitudinal entry of the diagonal description wherever
the indicated shares are negative. It distinguishes the same-source family on
the stated open far part. Its sign and its chart enter explicitly. -/
theorem longitudinal_diagonal {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (z x : ℝ)
    (hx : z < x) (hx' : 2 ≤ Real.exp (lineParam p z x)) :
    lineMetric q z (hp.trans hpq.le) x 1 1 / lineShare q z x <
      lineMetric p z hp x 1 1 / lineShare p z x := by
  let u := Real.exp (lineParam p z x)
  let v := Real.exp (lineParam q z x)
  let b := deriv expNegInvGlue (x-z)
  have hg := expNegInvGlue.pos_of_pos (sub_pos.mpr hx)
  have hu : 2 ≤ u := hx'
  have hv : u < v := Real.exp_lt_exp.mpr (add_lt_add_right (mul_lt_mul_of_pos_right hpq hg) _)
  have h1 : 0 < u-1 := by linarith
  have h2 : 0 < v-1 := by linarith
  have hk : 0 < u*v-u-v := by nlinarith [mul_nonneg (show 0 ≤ u-2 by linarith) h2.le]
  have ht : u^2/(u-1) < v^2/(v-1) := by
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith [mul_pos (sub_pos.mpr hv) hk]
  have hb : 0 ≤ b := expNegInvGlue.monotone.deriv_nonneg
  have hp1 : 0 < 1+p*b := by positivity
  have hd : (1+p*b)^2 ≤ (1+q*b)^2 := by
    exact pow_le_pow_left₀ hp1.le (by linarith [mul_le_mul_of_nonneg_right hpq.le hb]) 2
  have H : (Real.exp (x-z))^2 * (u^2/(u-1)) * (1+p*b)^2 <
      (Real.exp (x-z))^2 * (v^2/(v-1)) * (1+q*b)^2 := calc
    _ < (Real.exp (x-z))^2 * (v^2/(v-1)) * (1+p*b)^2 :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ht (by positivity)) (sq_pos_of_pos hp1)
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  simp only [lineMetric, line_eval, mul_one]
  change (Real.exp (x-z) * v * (1+q*b))^2 / (1-v) <
    (Real.exp (x-z) * u * (1+p*b))^2 / (1-u)
  rw [show 1-v = -(v-1) by ring, show 1-u = -(u-1) by ring, div_neg, div_neg, neg_lt_neg_iff]
  convert H using 1 <;> ring

/-- Membership at p=0 and comparison with every positive p. -/
example {C G p : ℝ} (hC : 0 < C) (hG : 0 < G) (hp : 0 < p) (z x : ℝ)
    (hx : z < x) (ht : 2 ≤ Real.exp (x-z)) :
    familyTotals C G univ (lineMetric 0 z le_rfl) (lineVelocity C 0 z) (lineAmount C G z) ∧
    familyTotals C G univ (lineMetric p z hp.le) (lineVelocity C p z) (lineAmount C G z) ∧
    lineMetric p z hp.le x 1 1 / lineShare p z x <
      lineMetric 0 z le_rfl x 1 1 / lineShare 0 z x :=
  ⟨(longitudinal_members hC hG le_rfl z).2.2.2.2.2.2.2.1,
   (longitudinal_members hC hG hp.le z).2.2.2.2.2.2.2.1,
   longitudinal_diagonal le_rfl hp z x hx (by simpa [lineParam] using ht)⟩

end Longitudinal

/-- K2. DERIVED same-moment regional balance and HZ at every moment in the
explicit class. Common named hypotheses and scope are those of longitudinal_members. -/
theorem longitudinal_all_moments {C G p : ℝ} (hC : 0 < C) (hG : 0 < G) (hp : 0 ≤ p) (z : ℝ)
    (full : Bool) : AllMoments full C G univ (fun _ => lineAmount C G z)
      (fun k => lineMetric p z hp k.2) (fun k => lineVelocity C p z k.2) := by
  obtain ⟨hs,hv,hsy,hpo,_,_,hhz,hN,_⟩ := longitudinal_members hC hG hp z
  have hs' := (hs.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).comp
    (contDiff_snd (E := ℝ) : ContDiff ℝ 2 (Prod.snd : ℝ × ℝ → ℝ))
  have hv' := (hv.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).comp
    (contDiff_snd (E := ℝ) : ContDiff ℝ 2 (Prod.snd : ℝ × ℝ → ℝ))
  exact ⟨isOpen_univ, hs'.contDiffOn, hv'.contDiffOn, fun T =>
    ⟨hC, isOpen_univ, fun x _ => hsy x, fun x _ => hpo x,
      (hs.of_le (by simp)).contDiffOn, (hv.of_le (by simp)).contDiffOn,
      fun x _ u _ => hhz x u, hN⟩⟩

example {C G : ℝ} (hC : 0 < C) (hG : 0 < G) (z : ℝ) :
    AllMoments true C G univ (fun _ => lineAmount C G z)
      (fun k => lineMetric 0 z le_rfl k.2) (fun k => lineVelocity C 0 z k.2) :=
  longitudinal_all_moments hC hG le_rfl z true

/-- K2/K3. DERIVED. The shape parameter can be any nonnegative C²
function of the family moment. All members have one stationary positive
source, a fixed regular zero and the same exterior, at every moment.
No temporal evolution law has been supplied for the interior shape. -/
theorem varying_longitudinal {C G : ℝ} (hC : 0 < C) (hG : 0 < G)
    (p : ℝ → ℝ) (hp : ∀ t, 0 ≤ p t) (ht : ContDiff ℝ 2 p) (z : ℝ) (full : Bool) :
    AllMoments full C G univ (fun _ => lineAmount C G z)
      (fun k => lineMetric (p k.1) z (hp _) k.2) (fun k => lineVelocity C (p k.1) z k.2) := by
  have hg : ContDiff ℝ 2 (deriv expNegInvGlue) :=
    (contDiff_infty_iff_deriv.mp expNegInvGlue.contDiff).2.of_le (by simp)
  have hpar : ContDiff ℝ 2 (fun k : ℝ × ℝ => lineParam (p k.1) z k.2) := by
    unfold lineParam
    fun_prop (disch := assumption)
  have hlen : ContDiff ℝ 2 (fun k : ℝ × ℝ => lineLength (p k.1) z k.2) := by
    unfold lineLength
    fun_prop (disch := assumption)
  have eqc : (fun k : ℝ × ℝ => (lineMetric (p k.1) z (hp _) k.2 : ℝ →L[ℝ] Cov ℝ)) =
      (fun k => lineLength (p k.1) z k.2 ^ 2 • (Euclidean (E := ℝ)).toContinuousLinearMap) := by
    funext k
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    rw [lineMetric, ContinuousLinearEquiv.coe_coe, line_eval]
    change _ = lineLength (p k.1) z k.2 ^ 2 * (v * u)
    ring
  let _ : IsBoundedSMul ℝ (ℝ →L[ℝ] Cov ℝ) := @NormedSpace.toIsBoundedSMul ℝ (ℝ →L[ℝ] Cov ℝ) _ _ _ 
  refine ⟨isOpen_univ, ?_, ?_, fun t => (longitudinal_all_moments hC hG (hp t) z full).2.2.2 t⟩
  · rw [eqc]
    exact ((hlen.pow 2).smul contDiff_const).contDiffOn
  · exact ((contDiff_const.mul ((hpar.div_const 2).exp)).div hlen
      fun k => (line_pos (hp k.1) z k.2).ne').contDiffOn

example {C G : ℝ} (hC : 0 < C) (hG : 0 < G) (z : ℝ) :
    AllMoments true C G univ (fun _ => lineAmount C G z)
      (fun k => lineMetric (Real.exp k.1) z (Real.exp_pos _).le k.2)
      (fun k => lineVelocity C (Real.exp k.1) z k.2) :=
  varying_longitudinal hC hG Real.exp (fun t => (Real.exp_pos t).le) (by fun_prop) z true

/-- K2. DERIVED. The p=0 crossing supplies existence on every moment for its own
positive source. Among extensions analytic in the fixed spatial labels it is
the unique solution agreeing with its exterior germ on each moment. Physical
analyticity is UNTRACED; regularity of the smooth slice system is weaker. -/
theorem analytic_longitudinal_unique {C G : ℝ} (hC : 0 < C) (hG : 0 < G) (z : ℝ) (full : Bool) :
    let s := lineMetric 0 z le_rfl
    let v := lineVelocity C 0 z
    ∃! sv : ((ℝ × ℝ) → Ruler ℝ) × ((ℝ × ℝ) → ℝ),
      AllMoments full C G univ (fun _ => lineAmount C G z) sv.1 sv.2 ∧
      (∀ T : ℝ, AnalyticOnNhd ℝ (fun y => ((sv.1 (T,y)).toContinuousLinearMap,sv.2 (T,y))) univ) ∧
      (∀ T : ℝ, ∃ x < z, ∀ᶠ y in 𝓝 x, sv.1 (T,y) = s y ∧ sv.2 (T,y) = v y) := by
  intro s v
  have ec : (fun x => (s x).toContinuousLinearMap) =
      fun x => (Real.exp (x-z) * Real.exp (x-z))^2 • (Euclidean (E := ℝ)).toContinuousLinearMap := by
    funext x
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro w
    change lineRuler _ (line_pos (p := 0) le_rfl z x) u w = _
    rw [line_eval]
    change lineLength 0 z x ^ 2 * u * w = (Real.exp (x-z)*Real.exp (x-z))^2 * (w*u)
    simp [lineLength,lineParam]; ring
  have ha : AnalyticOnNhd ℝ (fun y => ((s y).toContinuousLinearMap,v y)) univ := by
    intro y _
    apply AnalyticAt.prod
    · rw [ec]
      let _ : IsBoundedSMul ℝ (ℝ →L[ℝ] Cov ℝ) := @NormedSpace.toIsBoundedSMul ℝ (ℝ →L[ℝ] Cov ℝ) _ _ _
      fun_prop
    · change AnalyticAt ℝ (fun x => C * Real.exp (lineParam 0 z x / 2) / lineLength 0 z x) y
      simp only [lineParam,lineLength,zero_mul,add_zero,mul_one]
      fun_prop (disch := positivity)
  refine ⟨(fun k => s k.2,fun k => v k.2),⟨longitudinal_all_moments hC hG le_rfl z full,
    fun _ => ha,fun _ => ?_⟩,?_⟩
  · obtain ⟨x,hx⟩ := exists_lt z
    exact ⟨x,hx,.of_forall (fun _ => ⟨rfl,rfl⟩)⟩
  · rintro ⟨r,w⟩ ⟨_,hh,he⟩
    have eq (T y : ℝ) : r (T,y) = s y ∧ w (T,y) = v y := by
      obtain ⟨x,_,hx⟩ := he T
      exact analytic_extension_unique isPreconnected_univ (Set.mem_univ x) (hh T) ha hx y trivial
    exact Prod.ext (funext fun ⟨T,y⟩ => (eq T y).1) (funext fun ⟨T,y⟩ => (eq T y).2)

/-- M2. DERIVED mathematical members, SPECIFIC to one distance coordinate.
For any smooth translation z(T) the source translates with the ruler and
velocity. Each time slice is the existing regular longitudinal member. -/
theorem translated_longitudinal {C G p : ℝ} (hC : 0 < C) (hG : 0 < G) (hp : 0 ≤ p)
    (z : ℝ → ℝ) (hz : ContDiff ℝ 2 z) (full : Bool) :
    AllMoments full C G univ (fun t => lineAmount C G (z t))
      (fun k => lineMetric p (z k.1) hp k.2) (fun k => lineVelocity C p (z k.1) k.2) := by
  let shift := fun k : ℝ × ℝ => k.2 - z k.1
  have hs : ContDiff ℝ 2 shift := contDiff_snd.sub (hz.comp contDiff_fst)
  obtain ⟨hr,hv,_⟩ := longitudinal_members hC hG hp 0
  refine ⟨isOpen_univ, ?_, ?_, fun t => (longitudinal_all_moments hC hG hp (z t) full).2.2.2 t⟩
  · have eq (k : ℝ × ℝ) : lineMetric p (z k.1) hp k.2 = lineMetric p 0 hp (shift k) := by
      simp [lineMetric,lineLength,lineParam,shift]
    simpa only [eq, Function.comp_apply, Function.comp_def] using
      ((hr.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).comp hs).contDiffOn (s := univ)
  · have eq (k : ℝ × ℝ) : lineVelocity C p (z k.1) k.2 = lineVelocity C p 0 (shift k) := by
      simp [lineVelocity,lineLength,lineParam,shift]
    simpa only [eq, Function.comp_apply, Function.comp_def] using
      ((hv.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).comp hs).contDiffOn (s := univ)

/-- M2. DERIVED for all origins, C,G>0. The family trajectory z has velocity C.
At z(T) the spatial derivative applied to V is −C, the partial time derivative
is C and the derivative of the share along the trajectory is zero. -/
theorem moving_regular_zero {C G : ℝ} (hC : 0 < C) (hG : 0 < G) (z₀ : ℝ) (full : Bool) :
    let z := fun t => z₀ + C*t
    let s := fun k : ℝ × ℝ => lineMetric 0 (z k.1) le_rfl k.2
    let v := fun k : ℝ × ℝ => lineVelocity C 0 (z k.1) k.2
    let F := fun t x => share C (s (t,x)) (v (t,x))
    AllMoments full C G univ (fun t => lineAmount C G (z t)) s v ∧
    ∀ t, HasDerivAt z (v (t,z t)) t ∧ v (t,z t) = C ∧ F t (z t) = 0 ∧
      fderiv ℝ (F t) (z t) (v (t,z t)) = -C ∧
      HasDerivAt (fun r => F r (z t)) C t ∧ HasDerivAt (fun r => F r (z r)) 0 t := by
  intro z s v F
  refine ⟨translated_longitudinal hC hG le_rfl z (by dsimp [z]; fun_prop) full, ?_⟩
  have hvel (t : ℝ) : v (t,z t) = C := by simp [v,lineVelocity,lineLength,lineParam]
  have val (t x : ℝ) : F t x = 1 - Real.exp (x-z t) := by
    rw [show F t x = lineShare 0 (z t) x from line_share hC.ne' le_rfl (z t) x]
    simp [lineShare,lineParam]
  have hz (t : ℝ) : HasDerivAt z C t := by
    simpa only [id_eq, mul_one, z] using (((hasDerivAt_id t).const_mul C).const_add z₀)
  intro t
  rw [hvel]
  have dx := (((hasDerivAt_id (z t)).sub_const (z t)).exp.const_sub 1)
  have dt := (((hz t).const_sub (z t)).exp.const_sub 1)
  have F0 (r : ℝ) : F r (z r) = 0 := by simp [val]
  refine ⟨hz t,rfl,F0 t,?_,?_,?_⟩
  · have he : HasDerivAt (F t) (-1) (z t) := by
      simpa only [show F t = _ from funext (val t), id_eq, sub_self, Real.exp_zero, mul_one, neg_mul, one_mul] using dx
    simp [fderiv_eq_smul_deriv, he.deriv, smul_eq_mul]
  · simpa only [show (fun r => F r (z t)) = _ from funext (fun r => val r (z t)), sub_self, Real.exp_zero,
      one_mul, neg_neg, Function.comp_def] using dt
  · simp_rw [F0]
    exact hasDerivAt_const t 0

section DiagonalMembers
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def continuedLength (p z r : ℝ) := Real.exp (lineParam p z r) * (1+p*deriv expNegInvGlue (r-z))

/-- K2. DERIVED. One strictly positive nonconstant density gives a family of
regular crossings in every dimension with two axes. Holding anchor fixed leaves the zero z free. The scalar profiles
equal the one-dimensional profiles in longitudinal_separation at L x. -/
theorem diagonal_common_source (e : OrthonormalBasis ι ℝ E) (i t : ι) (hit : i ≠ t)
    {C G : ℝ} (hC : 0 < C) (hG : 0 < G) (anchor z : ℝ) :
    let L := Euclidean (e i)
    let d := fun x => Real.exp (-(L x-anchor))
    let N := fun B : Set E => (C^2 * ∫ x in B, d x/2) / (4*Real.pi*G)
    ∀ p : ℝ, 0 ≤ p → ∃ s : E → Ruler E, ∃ v : E → E,
      SliceSystem true C G univ N s v ∧ (∀ x, share C (s x) (v x) = lineShare p z (L x)) ∧
      (∀ x j, s x (e j) = ((if j=i then continuedLength p z (L x) else 1) *
        (if j=t then d x else 1))^2 • Euclidean (e j)) ∧
      ∀ x, v x = (C * Real.sqrt (1-lineShare p z (L x)) / continuedLength p z (L x)) • e i := by
  intro L d N p hp
  let a := fun r => Real.exp (lineParam p z r) * (1+p*deriv expNegInvGlue (r-z))
  have ha (r) : 0 < a r := by
    have := expNegInvGlue.monotone.deriv_nonneg (x := r-z)
    dsimp [a]; positivity
  have hR : ContDiff ℝ 2 (deriv expNegInvGlue) :=
    (contDiff_infty_iff_deriv.mp expNegInvGlue.contDiff).2.of_le (by simp)
  have hr : ContDiff ℝ 2 (lineParam p z) := by unfold lineParam; fun_prop
  have hd : ContDiff ℝ 2 d := by dsimp [d]; fun_prop
  obtain ⟨s,v,hF,_,hS,hV,hY⟩ := diagonal_family (G := G) (k := -1) hC univ isOpen_univ e i t hit
    a (lineShare p z) d ha (fun _ => Real.exp_pos _)
    (fun r => by dsimp [lineShare]; linarith [Real.exp_pos (lineParam p z r)])
    (fun r => by change HasDerivAt (fun x => 1 - Real.exp (lineParam p z x)) _ r
                 simpa [a] using (line_dparam p z r).exp.const_sub 1)
    (by dsimp [a]; fun_prop) (by unfold lineShare; fun_prop) hd
  refine ⟨s,v,(hY N).mpr ?_,hF,hS,hV⟩
  refine ⟨fun x _ => by fun_prop,fun B _ hb hm => ?_⟩
  have dd (x : E) : div (fun y => (-1*d y/2) • e i) x = d x / 2 := by
    rw [longitudinal_div _ _ _ _ (hd.differentiable (by norm_num) x)]
    have h := ((L.hasFDerivAt (x := x)).sub_const anchor).neg.exp
    change HasFDerivAt (fun y => Real.exp (-(L y-anchor))) (d x • -L) x at h
    have hL : L (e i) = 1 := e.inner_eq_one i
    change -1 / 2 * fderiv ℝ (fun y => Real.exp (-(L y-anchor))) x (e i) = _
    rw [h.fderiv]
    simp [d,hL,smul_eq_mul]; ring
  rw [show div (fun y => (-1*d y/2) • e i) = _ from funext dd]
  exact ⟨(ContinuousOn.integrableOn_compact hb.isCompact_closure (by fun_prop)).mono_set subset_closure,
    by dsimp [N]; field_simp [Real.pi_ne_zero,hG.ne']⟩

/-- K2/L2/M. DERIVED. Smooth higher-dimensional solutions with the same positive
nonconstant source agree in their full ruler and oriented velocity for every
exterior label and on Z. Every ordered pair has different shares at every
far-side label. The common source and place labels are fixed throughout. -/
theorem matched_diagonal_families (e : OrthonormalBasis ι ℝ E) (i t : ι) (hit : i ≠ t)
    {C G : ℝ} (hC : 0 < C) (hG : 0 < G) (anchor z : ℝ) :
    let L := Euclidean (e i)
    let d := fun x => Real.exp (-(L x-anchor))
    let N := fun B : Set E => (C^2 * ∫ x in B, d x/2) / (4*Real.pi*G)
    ∃ (s : NNReal → E → Ruler E) (v : NNReal → E → E),
      (∀ p, SliceSystem true C G univ N (s p) (v p) ∧
        ∀ x, share C (s p x) (v p x) = lineShare p z (L x)) ∧
      ∀ p q, (∀ x, L x ≤ z → s p x = s q x ∧ v p x = v q x) ∧
        (p < q → ∀ x, z < L x → share C (s q x) (v q x) < share C (s p x) (v p x)) := by
  classical
  intro L d N
  choose s v hsys hF hS hV using fun p : NNReal => diagonal_common_source e i t hit hC hG anchor z p p.2
  refine ⟨s,v,fun p => ⟨hsys p,hF p⟩,fun p q => ⟨?_,?_⟩⟩
  · intro x hx
    have hb := expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx)
    have hd := line_dglue _ (sub_nonpos.mpr hx)
    have hp : continuedLength p z (L x) = continuedLength q z (L x) := by simp [continuedLength,lineParam,hb,hd]
    have hf : lineShare p z (L x) = lineShare q z (L x) := by simp [lineShare,lineParam,hb]
    constructor
    · have hlin : (s p x).toLinearEquiv.toLinearMap = (s q x).toLinearEquiv.toLinearMap := by
        apply e.toBasis.ext
        intro j
        change s p x (e j) = s q x (e j)
        simp only [hS,show Euclidean (e i) = L from rfl,hp]
      exact ContinuousLinearEquiv.ext (funext fun u => LinearMap.congr_fun hlin u)
    · rw [hV,hV,show Euclidean (e i) = L from rfl,hf,hp]
  · intro hpq x hx
    rw [hF,hF]
    exact ((longitudinal_separation (C := C) p.2 (show (p : ℝ) < q from hpq) z).2 _ hx).1

end DiagonalMembers

section Orientation
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- K3. DERIVED algebra from the slice definitions for every s,v,N. -/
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
has distinct oriented velocities in a fixed time direction. -/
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

/-- K3. DERIVED from path derivative hpath and the derivative of T↦−T.
For changing V this gives the exact additional equality for the same
field evaluated at forward T. For stationary V it holds identically.
The clock stays future-directed in each family's own parametrization. -/
theorem reversed_path {v : ℝ → E → E} {p : ℝ → E} {T : ℝ}
    (hpath : HasDerivAt p (v (-T) (p (-T))) (-T)) :
    HasDerivAt (fun t => p (-t)) (-v (-T) (p (-T))) T ∧
    (HasDerivAt (fun t => p (-t)) (-v T (p (-T))) T ↔ v (-T) (p (-T)) = v T (p (-T))) := by
  have d : HasDerivAt (fun t => p (-t)) (-v (-T) (p (-T))) T := by
    simpa [Function.comp_def] using hpath.scomp T (hasDerivAt_id T).neg
  exact ⟨d, ⟨fun h => neg_injective (d.unique h), fun h => h ▸ d⟩⟩

example (T : ℝ) : ¬HasDerivAt (fun t : ℝ => (-t)^2) (-(2*T)) T ↔ T ≠ 0 := by
  have d : HasDerivAt (fun t : ℝ => t^2) (2*(-T)) (-T) := by
    simpa using (hasDerivAt_pow 2 (-T))
  rw [(reversed_path (v := fun t (_ : ℝ) => 2*t) d).2]
  exact not_congr ⟨fun h => by linarith, fun h => by rw [h]; ring⟩

end Orientation

/-- K3/M2. DERIVED on an autonomous HC patch: hV is C¹ local velocity,
hd differentiability of F; h0,hreg and hR give a regular transverse zero.
Picard–Lindelöf supplies an actual family path. Both signs occur on it in
every time neighborhood. For evolving F the derivative also has ∂T F. -/
theorem family_path_crosses [FiniteDimensional ℝ E] {C : ℝ} (hc : C ≠ 0)
    (s : E → Ruler E) (v : E → E) (z : E) (t : ℝ) :
    let F := fun x => share C (s x) (v x)
    ContDiffAt ℝ 1 v z → DifferentiableAt ℝ F z → F z = 0 → fderiv ℝ F z ≠ 0 →
    defect F (beta s v) z (v z) = 0 →
    ∃ p : ℝ → E, p t = z ∧ (∀ᶠ u in 𝓝 t, HasDerivAt p (v (p u)) u) ∧
      ∀ I ∈ 𝓝 t, (∃ u ∈ I, F (p u) < 0) ∧ (∃ u ∈ I, 0 < F (p u)) := by
  intro F hV hd h0 hreg hR
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨p,hp,ε,hε,hp'⟩ := hV.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t
  have near := Ioo_mem_nhds (show t-ε<t by linarith) (show t<t+ε by linarith)
  have vel : ∀ᶠ u in 𝓝 t, HasDerivAt p (v (p u)) u  := Filter.mem_of_superset near (fun u hu => hp' u hu)
  have der := (show HasFDerivAt F (fderiv ℝ F z) (p t) by rw [hp]; exact hd.hasFDerivAt).comp_hasDerivAt t
    vel.self_of_nhds
  have ne : deriv (F ∘ p) t ≠ 0 := by
    rw [der.deriv,hp]
    exact (regular_zero_of_R hc s v z hR h0 hreg).1
  refine ⟨p,hp,vel,fun I hI => ⟨?_,?_⟩⟩
  · by_contra! h
    apply ne
    apply IsLocalMin.deriv_eq_zero
    filter_upwards [hI] with u hu
    simpa [Function.comp_apply,hp,h0] using h u hu
  · by_contra! h
    apply ne
    apply IsLocalMax.deriv_eq_zero
    filter_upwards [hI] with u hu
    simpa [Function.comp_apply,hp,h0] using h u hu

/-- DERIVED product rule. hmatch identifies b=Fa near x; hd and ha are the derivative domains. -/
theorem work_ruler_defect (F : E → ℝ) (b a : E → Cov E) (x : E)
    (hd : DifferentiableAt ℝ F x) (ha : DifferentiableAt ℝ a x)
    (hmatch : b =ᶠ[𝓝 x] fun y => F y • a y) (u z : E) :
    defect F b x u z = (F x)^2 * curlV a x u z := by
  have d := (hd.hasFDerivAt.smul ha.hasFDerivAt).fderiv
  rw [defect, curlV, hmatch.fderiv_eq.trans d, hmatch.self_of_nhds]
  simp [curlV, ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring

example (F : E → ℝ) (A : E →L[ℝ] Cov E) (x u z : E) (hd : DifferentiableAt ℝ F x) :
    defect F (fun y => F y • A y) x u z = (F x)^2 * curlV A x u z :=
  work_ruler_defect F _ A x hd A.differentiableAt Filter.EventuallyEq.rfl u z

/-- L1. DERIVED spatial integrability of the platform time on either
sign, with every premise explicit: hU,hconv for a single primitive,
hF,hb for differentiation and hn for the domain of the conversion.
Write W=C²w; the local stationary chart uses t_s=T+W/C². -/
theorem local_clock_primitive_iff {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    (F : E → ℝ) (b : E → Cov E) (hF : DifferentiableOn ℝ F U)
    (hb : DifferentiableOn ℝ b U) (hn : ∀ x ∈ U, F x ≠ 0) :
    (∀ x ∈ U, HZAt F b x) ↔ ∃ W : E → ℝ, ∀ x ∈ U,
      HasFDerivAt W ((F x)⁻¹ • b x) x := by
  let a := fun x => (F x)⁻¹ • b x
  have da (x) (hx : x ∈ U) : DifferentiableAt ℝ a x :=
    (((hF x hx).differentiableAt (hU.mem_nhds hx)).inv (hn x hx)).smul
      ((hb x hx).differentiableAt (hU.mem_nhds hx))
  have matchB (x) (hx : x ∈ U) : b =ᶠ[𝓝 x] fun y => F y • a y := by
    filter_upwards [hU.eventually_mem hx] with y hy
    simp [a, smul_smul, hn y hy]
  have hz (x) (hx : x ∈ U) : HZAt F b x ↔
      ∀ u v, fderiv ℝ a x u v = fderiv ℝ a x v u := by
    have key := work_ruler_defect F b a x ((hF x hx).differentiableAt (hU.mem_nhds hx))
      (da x hx) (matchB x hx)
    constructor
    · intro H u v
      have eq := key u v
      rw [H u,zero_apply] at eq
      simpa [curlV,ContinuousLinearMap.flip_apply, sub_eq_zero] using
        (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ (hn x hx))
    · intro H u
      apply ContinuousLinearMap.ext
      intro v
      rw [key]
      simp [curlV,ContinuousLinearMap.flip_apply,H u v]
  constructor
  · intro H
    exact hconv.exists_forall_hasFDerivAt_of_fderiv_symmetric hU
      (fun x hx => (da x hx).differentiableWithinAt) (fun x hx => (hz x hx).mp (H x hx))
  · rintro ⟨W,hW⟩ x hx
    apply (hz x hx).mpr
    exact second_derivative_symmetric_of_eventually
      ((hU.eventually_mem hx).mono fun y hy => hW y hy) (da x hx).hasFDerivAt

/-! L. BEYOND T6.1 concerns platform f-ratios on f>0. BRIDGE E2/E5
and BEYOND T6.2 use *energy factors* e for a mixed chain. They coincide
with f for platforms. At a family member U=(1,V), e=e_C(F+b(V)/C²)=e_C.
A duration at its endpoint additionally uses f² there (T4.1).
In a changing chart the calibration ξ_A=e_C ∂T is extra data; a global
t_A also needs an exact differential on the side used. R=0 by itself
does not supply that chart. Energies here are carrier-rest energies. -/

/-- L1. EXPLANATION. A link goes from the next observer back to the
previous observer's units, with Γ=e_prev/e_next. Positive factors are
sufficient; nonzero factors are the actual algebraic domain. -/
def relay (start : ℝ) : List ℝ → ℝ
  | [] => 1
  | next :: tail => (start/next) * relay next tail

/-- DERIVED telescope for a specified endpoint after any intermediates,
including a family member at Z. hn,hend are exactly denominator data.
The start is A's factor, normally one. -/
theorem relay_endpoint (start last : ℝ) (middle : List ℝ)
    (hn : ∀ u ∈ middle, u ≠ 0) (hend : last ≠ 0) :
    relay start (middle ++ [last]) = start / last := by
  induction middle generalizing start with
  | nil => simp [relay]
  | cons y ys ih =>
    have hy := hn y (by simp)
    simp only [List.cons_append,relay,ih y (fun u hu => hn u (by simp [hu]))]
    field_simp

/-- L1–3. EXPLANATION. At F≠0 this pair is (dt_A/dτ, h(u,u)) for
endpoint energy eB and marked displacement u. The squared scale f²=eC²F
is defined even at Z. At F=0 a full diagonal platform split would require
division by F. Option models that domain explicitly. -/
def platformValues (C eC eB : ℝ) (s : Ruler E) (v u : E) : Option (ℝ × ℝ) :=
  let F := share C s v
  if F = 0 then none else some (eB/(eC^2*F), s u u + (s v u)^2/(C^2*F))

/-- DERIVED from the split. hc,he are nonzero calibrations. At h0 the
putative longitudinal ruler H and inverse family clock rate cannot solve
their undivided conversion equations. For F≠0 the signed longitudinal
square is σ(V,V)/F and transverse squares are σ(u,u). Reversing V leaves
the reconstruction invariant for a common eB (matched endpoint factors). -/
theorem endpoint_split {C eC : ℝ} (hc : C ≠ 0) (he : eC ≠ 0) (eB : ℝ)
    (s : Ruler E) (v : E) :
    let F := share C s v
    (F = 0 → platformValues C eC eC s v v = none ∧
      (¬∃ H : ℝ, F*H = s v v) ∧ (¬∃ t : ℝ, (eC^2*F)*t = eC)) ∧
    (F ≠ 0 → platformValues C eC eB s v v = some (eB/(eC^2*F), s v v/F) ∧
      ∀ u, s v u = 0 → platformValues C eC eB s v u = some (eB/(eC^2*F), s u u)) ∧
    ∀ u, platformValues C eC eB s (-v) u = platformValues C eC eB s v u := by
  intro F
  have hn : s v v = (1-F)*C^2 := by simp [F,share,hc]
  refine ⟨fun h0 => ⟨by simp [platformValues,show share C s v = 0 from h0], ?_⟩,
    fun hF => ⟨?_,fun u hu => by simp [platformValues,F,hF,hu]⟩, ?_⟩
  · constructor
    · rintro ⟨H,ht⟩
      rw [h0,zero_mul,hn,h0,sub_zero,one_mul] at ht
      exact pow_ne_zero 2 hc ht.symm
    · rintro ⟨t,ht⟩
      simp [h0] at ht
      exact he ht.symm
  · simp only [platformValues,show share C s v ≠ 0 from hF,ite_false,Option.some.injEq, Prod.mk.injEq]
    refine ⟨rfl,?_⟩
    change s v v + (s v v)^2/(C^2*F) = s v v/F
    rw [hn]
    field_simp
    ring
  · intro u
    simp [platformValues,share]
    rfl

/-- DERIVED for a matched family member in the calibrated split. hC,he
give the physical domain. Its energy factor never vanishes, even at Z.
Where F<0, its continued A-duration rate and its longitudinal square are
negative; the native clock has dτ=dT and σ stays positive definite. -/
theorem family_endpoint {C e : ℝ} (hC : C ≠ 0) (he : 0 < e) (s : Ruler E) (v : E) :
    let F := share C s v
    e*(F + s v v / C^2) = e ∧ (F < 0 → e/(e^2*F) < 0 ∧ s v v/F < 0) := by
  intro F
  refine ⟨by simp [F,share], fun hn => ⟨div_neg_of_pos_of_neg he
    (mul_neg_of_pos_of_neg (sq_pos_of_pos he) hn), ?_⟩⟩
  have hv : 0 < s v v := by
    have := (lt_div_iff₀ (sq_pos_of_ne_zero hC)).mp (show 1 < s v v/C^2 by dsimp [F,share] at hn; linarith)
    linarith [sq_pos_of_ne_zero hC]
  exact div_neg_of_pos_of_neg hv hn

example {p e : ℝ} (hp : 0 < p) (he : 0 < e) :
    relay 1 ([p,e] ++ [e]) = 1/e := by
  apply relay_endpoint _ _ _ _ he.ne'
  simp [hp.ne',he.ne']

/-- L2. DERIVED for the matched longitudinal solutions (hC,hp,hpq) and
a common HC calibration e (he). The mixed energy relay has common endpoint
e; projected duration, squared scale and the indicated squared ruler all
separate the two members at the same marked place hx,hfar. -/
theorem matched_conversions {C e p q : ℝ} (hC : 0 < C) (he : 0 < e) (hp : 0 ≤ p)
    (hpq : p < q) (z x : ℝ) (hx : z < x) (hfar : 2 ≤ Real.exp (lineParam p z x)) :
    let F := lineShare p z x
    let H := lineShare q z x
    e^2*H < e^2*F ∧ e/(e^2*F) < e/(e^2*H) ∧
    platformValues C e e (lineMetric p z hp x) (lineVelocity C p z x) 1 ≠
      platformValues C e e (lineMetric q z (hp.trans hpq.le) x) (lineVelocity C q z x) 1 ∧
    lineMetric q z (hp.trans hpq.le) x 1 1 / H < lineMetric p z hp x 1 1 / F := by
  intro F H
  obtain ⟨hlt,hneg,_⟩ := (longitudinal_separation (C := C) hp hpq z).2 x hx
  have hH : H < 0 := hlt.trans hneg
  have hF : F < 0 := hneg
  have cmp : e^2*H < e^2*F := mul_lt_mul_of_pos_left hlt (sq_pos_of_pos he)
  have inv : e/(e^2*F) < e/(e^2*H) := by
    simp only [div_eq_mul_inv]
    exact mul_lt_mul_of_pos_left ((inv_lt_inv_of_neg (mul_neg_of_pos_of_neg (sq_pos_of_pos he) hF)
      (mul_neg_of_pos_of_neg (sq_pos_of_pos he) hH)).2 cmp) he
  refine ⟨cmp,inv,fun eq => inv.ne ?_,longitudinal_diagonal hp hpq z x hx hfar⟩
  simp only [platformValues,line_share hC.ne',show lineShare p z x ≠ 0 from hF.ne,
    show lineShare q z x ≠ 0 from hH.ne,ite_false,Option.some.injEq,Prod.mk.injEq] at eq
  exact eq.1

/-- L2. DERIVED. At each fixed far-side label, the nonnegative continuation
parameter realizes exactly this interval of shares unbounded below.
Every such label admits a parameter tail with exp(lineParam) at least two. -/
theorem longitudinal_share_range (z x : ℝ) (hx : z < x) :
    Set.range (fun p : NNReal => lineShare (p : ℝ) z x) = Iic (1-Real.exp (x-z)) ∧
    ∃ p₀ : NNReal, ∀ p ≥ p₀, 2 ≤ Real.exp (lineParam p z x) := by
  have hg := expNegInvGlue.pos_of_pos (sub_pos.mpr hx)
  have hr : Set.range (fun p : NNReal => lineShare (p : ℝ) z x) = Iic (1-Real.exp (x-z)) := by
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      exact sub_le_sub_left (Real.exp_le_exp.mpr
        (le_add_of_nonneg_right (mul_nonneg p.2 hg.le))) 1
    · intro hy
      change y ≤ 1-Real.exp (x-z) at hy
      have hpos : 0 < 1-y := by linarith [Real.exp_pos (x-z)]
      have hlog : x-z ≤ Real.log (1-y) := (Real.le_log_iff_exp_le hpos).mpr (by linarith)
      let p : NNReal := ⟨(Real.log (1-y)-(x-z)) / expNegInvGlue (x-z),
        div_nonneg (sub_nonneg.mpr hlog) hg.le⟩
      refine ⟨p,?_⟩
      have hparam : lineParam p z x = Real.log (1-y) := by
        change x-z+ ((Real.log (1-y)-(x-z))/expNegInvGlue (x-z)) * expNegInvGlue (x-z) = _
        rw [div_mul_cancel₀ _ hg.ne']; ring
      change 1-Real.exp (lineParam p z x) = y
      rw [hparam,Real.exp_log hpos]; ring
  refine ⟨hr,?_⟩
  have hmem : min (-1) (1-Real.exp (x-z)) ∈ Iic (1-Real.exp (x-z)) := min_le_right (-1 : ℝ) (1-Real.exp (x-z))
  rw [← hr] at hmem
  obtain ⟨p₀,h₀⟩ := hmem
  have htwo : 2 ≤ Real.exp (lineParam p₀ z x) := by
    change 1-Real.exp (lineParam p₀ z x) = _ at h₀
    linarith [min_le_left (-1 : ℝ) (1-Real.exp (x-z))]
  exact ⟨p₀, fun p h => htwo.trans (Real.exp_le_exp.mpr
    (add_le_add_right (mul_le_mul_of_nonneg_right (show (p₀ : ℝ) ≤ p from h) hg.le) _))⟩

/-- L2. DERIVED for every fixed marked x>z. This one positive source and
oriented exterior yield a continuum of distinct triples at *each* such
place. No lower bound on its distance past the regular zero is needed.
hC,he are positive calibrations; the inequalities compare the same unit
displacement, comoving endpoint clock and squared platform scale. -/
theorem conversions_at_every_far_place {C e : ℝ} (hC : 0 < C) (he : 0 < e)
    (z x : ℝ) (hx : z < x) : ∃ p₀ : NNReal, ∀ p ≥ p₀, ∀ q : NNReal, p < q →
    e^2 * lineShare q z x < e^2 * lineShare p z x ∧
    e/(e^2 * lineShare p z x) < e/(e^2 * lineShare q z x) ∧
    lineMetric q z q.2 x 1 1 / lineShare q z x <
      lineMetric p z p.2 x 1 1 / lineShare p z x := by
  obtain ⟨p₀,h⟩ := (longitudinal_share_range z x hx).2
  refine ⟨p₀, fun p hp q hpq => ?_⟩
  have cmp := matched_conversions hC he p.2 (show (p:ℝ) < (q:ℝ) from hpq) z x hx (h p hp)
  exact ⟨cmp.1,cmp.2.1,cmp.2.2.2⟩

/-! L3. Premises first: HC (UNTRACED), a nonzero family calibration,
the split and the requested diagonal A chart (BRIDGE C6, T4.1).
A mixed chain with nonzero e has no missing energy-factor link at Z.
It is the conversion *to a platform at Z*, or the use of A's diagonal
time differential there, that has no value. At Z the squared scale is
zero and the native family clock and rods are regular. At F<0 square
roots of a negative longitudinal square and f² are imaginary when read
as complex lengths and platform clock scales. No root branch is needed
for the signed squares. Away from the pole an additive time origin on
each component remains free. T6.1 alone says nothing about that origin.
-- STOP: assigning a finite platform inverse at F=0 changes its definition.
-/
/-- M. EXPLANATION of local clock and ruler comparisons in fixed labels:
the family's split interval, on a common time vector t and displacement u. -/
def intervalSq (C : ℝ) (s : Ruler E) (v : E) (t : ℝ) (u : E) :=
  -(C*t)^2 + s (u - t • v) (u - t • v)

/-- K3. DERIVED pullback of the interval under reversal of T. With
changing coefficients the reflected configuration samples all inputs at
−T, including σ and the supplied regional source. The sign pair at fixed
future T has distinct mixed terms wherever V≠0 (local_readouts below). -/
theorem time_reflected_interval (C : ℝ) (s : ℝ → Ruler E) (v : ℝ → E) (T t : ℝ) (u : E) :
    intervalSq C (s (-T)) (-v (-T)) t u = intervalSq C (s (-T)) (v (-T)) (-t) u := by
  simp [intervalSq,neg_smul]

/-- DERIVED. hs,hr are symmetric rulers; the calibration, place labels
and time direction are shared. Comparing directional ruler squares and
mixed clock terms separates all pairs at that event (HC for instruments).
In particular a clock comoving with its own family reads its own unit. -/
theorem local_readouts {C : ℝ} (s r : Ruler E) (v w : E)
    (hs : ∀ i j, s i j = s j i) (hr : ∀ i j, r i j = r j i) :
    (∀ t u, intervalSq C s v t u = intervalSq C r w t u) ↔ s = r ∧ v = w := by
  constructor
  · intro h
    have sq (u : E) : s u u = r u u := by simpa [intervalSq] using h 0 u
    have eq : s = r := by
      ext i j
      have cross := sq (i+j)
      simp only [map_add, add_apply, hs j i, hr j i] at cross
      linarith [sq i,sq j]
    subst r
    have cross (u : E) := h 1 u
    have diag := h 1 0
    simp only [intervalSq, mul_one, one_smul, zero_sub, map_neg, neg_apply, neg_neg] at diag
    have hvw : s v = s w := by
      ext u
      specialize cross u
      simp only [intervalSq, mul_one, one_smul, map_sub, sub_apply, hs u v, hs u w] at cross
      linarith
    exact ⟨rfl,s.injective hvw⟩
  · rintro ⟨rfl,rfl⟩; exact fun _ _ => rfl

/-- M2. DERIVED. With identified distance labels and the family moment,
the velocity is singled out by an own-clock test. hpos is the positive
ruler hypothesis of HC. At fixed time increment t, exactly the comoving
displacement attains the proper-clock square of a family member. -/
theorem comoving_clock_iff (C : ℝ) (s : Ruler E) (hpos : ∀ u ≠ 0, 0 < s u u)
    (v u : E) (t : ℝ) : intervalSq C s v t u = -(C*t)^2 ↔ u = t • v := by
  constructor
  · intro h
    by_contra hn
    have pos := hpos _ (sub_ne_zero.mpr hn)
    simp only [intervalSq] at h
    linarith
  · rintro rfl
    simp [intervalSq]

/-- M1. DERIVED topology for actual readouts. ho,hs,hr give open U and
continuous traces on its closure. hu is equality of exterior fields.
Every comparison below includes a specified time direction and grid. -/
theorem exterior_readouts {U : Set E} {A B : E → ℝ} (ho : IsOpen U)
    (hs : ContinuousOn A (closure U)) (hr : ContinuousOn B (closure U))
    (hu : EqOn A B U) :
    EqOn A B (closure U) ∧ EqOn (fderiv ℝ A) (fderiv ℝ B) U := by
  refine ⟨?_,fun x hx => ?_⟩
  · intro x hx
    have := mem_closure_iff_nhdsWithin_neBot.mp hx
    exact tendsto_nhds_unique_of_eventuallyEq ((hs x hx).mono subset_closure)
      ((hr x hx).mono subset_closure) (Filter.mem_of_superset self_mem_nhdsWithin fun y hy => hu hy)
  · have eq : A =ᶠ[𝓝 x] B := (ho.eventually_mem hx).mono fun _ hy => hu hy
    exact eq.fderiv_eq

/-- M3. Premises BEFORE the reception conclusion: HC for the ruler s,
a shared future direction a<b, and a continuous barrier reading g on the
path (hcont). hpath bounds the relative speed (HP/the speed bound σ(w,w) ≤ C² relative to the family,
IMPORT/UNTRACED) and states inward alignment (HV) in the derivative:
g' = drift − k σ(V,V+w). drift includes the motion of the level and is
bounded as displayed. The initial reading is negative. DERIVED under
exactly these premises. For a fixed level with HV, drift=0 suffices.
The drift bound used here is not sharp: for C > 0, drift < k·√σ(V,V)·(√σ(V,V) − C) suffices (Cauchy–Schwarz for the semidefinite s). -/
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

/-- M3 for the explicit oriented pair. Premises BEFORE the conclusion:
hC,hp choose its HC member. Premise: the orientation of this member, V > 0 past z (inward); for the reversed solution (σ, −V) of the same slice system (`opposite_solution`) every such path past z moves toward z (CHECK-PAST-ZERO-4A t5 (d)). The endpoints ha,hab and the interior hside
describe a proposed first return to z. hγ is a continuous trace and htravel
supplies a future path of local relative speed ≤C (UNTRACED physically).
Then the marked place strictly increases, so its endpoint lies past z. -/
theorem longitudinal_signal {C p z a b : ℝ} (hC : 0 < C) (hp : 0 ≤ p)
    (γ : ℝ → ℝ) (hab : a < b) (ha : z < γ a) (hγ : ContinuousOn γ (Icc a b))
    (hside : ∀ t ∈ Ioo a b, z < γ t)
    (htravel : ∀ t ∈ Ioo a b, ∃ w, lineMetric p z hp (γ t) w w ≤ C^2 ∧
      HasDerivAt γ (lineVelocity C p z (γ t) + w) t) : γ a < γ b ∧ z < γ b := by
  have hm : StrictMonoOn γ (Icc a b) := strictMonoOn_of_deriv_pos (convex_Icc a b) hγ (by
    rw [interior_Icc]
    intro t ht
    obtain ⟨w,hw,dt⟩ := htravel t ht
    rw [dt.deriv]
    let x := γ t
    let v := lineVelocity C p z x
    let a₀ := lineLength p z x
    have hlen : 0 < a₀ := line_pos hp z x
    have hv : 0 < v := (longitudinal_members hC (G := 1) one_pos hp z).2.2.2.2.1 x
    have hF : lineShare p z x < 0 := by
      have hg := (expNegInvGlue.pos_of_pos (sub_pos.mpr (hside t ht))).le
      exact sub_neg.mpr (Real.one_lt_exp_iff.mpr (add_pos_of_pos_of_nonneg
        (sub_pos.mpr (hside t ht)) (mul_nonneg hp hg)))
    rw [← line_share hC.ne' hp z x, share, sub_neg, one_lt_div (sq_pos_of_pos hC)] at hF
    simp only [lineMetric,line_eval] at hw hF
    change a₀^2*w*w ≤ C^2 at hw
    change C^2 < a₀^2*v*v at hF
    have sq : w^2 < v^2 := by
      apply lt_of_mul_lt_mul_left (a := a₀^2)
      · nlinarith only [hw,hF]
      · positivity
    change 0 < v+w
    nlinarith [sq_abs w, neg_abs_le w, abs_nonneg w])
  have h := hm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  exact ⟨h,ha.trans h⟩

example {C : ℝ} (s : Ruler E) (v : E) (t : ℝ) :
    intervalSq C s v t (t • v) = -(C*t)^2 := by simp [intervalSq]

/-! M1–3. Premises first for indistinguishability: same exterior fields
and regional readings, matching traces, same instrument calibration,
inputs and detector response, and a barrier satisfying inward_path on
every possible return path in BOTH members if returning signals enter
the experiment. Then all exterior local tests agree and no signal from
a negative starting level reaches level zero. A restricted-data test is
a function of those same readings. K alone supplies no return-path law.
For a globally reversed family HV must be checked anew. A local observer
can compare the direction of motion against marked places, squared rod
lengths in specified directions, clock rates against specified other
trajectories, and regional N on its own cuts. An HZ test uses first
spatial derivatives of F,b in independent directions. A common sign,
zero and source do not determine the ruler. A comparison of bare chart
components across unrelated place labels is not an observation.
-/
section FlatTest
variable [FiniteDimensional ℝ E]
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

/-- G1. DERIVED flat reduction of CHECK2, with V=∇φ by substitution.
ρ is supplied density data (its identification with a family reading is
UNTRACED, NU-8). Wedge-zero expresses linear dependence, including points
where dψ=0. The factor 4πG is the normalization in LAW. -/
def FlatSystem (G : ℝ) (U : Set E) (ρ ψ φ : E → ℝ) : Prop :=
  ContDiffOn ℝ 2 ψ U ∧ ContDiffOn ℝ 2 φ U ∧ ∀ x ∈ U,
    Laplacian.laplacian ψ x = -(4*Real.pi*G*ρ x) ∧
    ‖gradient φ x‖^2 = 2*ψ x ∧ ∀ u z,
    fderiv ℝ ψ x u * fderiv ℝ φ x z = fderiv ℝ ψ x z * fderiv ℝ φ x u

/-- O, SPECIFIC to one distance coordinate. DERIVED by the integral of the
positive speed on the open interval hU,hconv, for the C² positive potential
hψ,hp and its supplied Poisson equation hΔ. Its use for the physical source
on the family's moments is UNTRACED (NU-8); so is the factor 4π as physical
normalization outside three distance coordinates (CHECK3 §8). -/
theorem flat_witness_positive_orientation {U : Set ℝ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (G : ℝ) (ρ ψ : ℝ → ℝ) (hψ : ContDiffOn ℝ 2 ψ U) (hp : ∀ x ∈ U, 0 < ψ x)
    (hΔ : ∀ x ∈ U, Laplacian.laplacian ψ x = -(4 * Real.pi * G * ρ x)) :
    ∃ φ, FlatSystem G U ρ ψ φ ∧ ∀ x ∈ U, deriv φ x = Real.sqrt (2*ψ x) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨ψ, ⟨hψ, hψ, by simp⟩, by simp⟩
  let v := fun x => Real.sqrt (2 * ψ x)
  have hv : ContDiffOn ℝ 1 v U :=
    (contDiffOn_const.mul (hψ.of_le (by norm_num))).sqrt
      (fun x hx => mul_ne_zero (by norm_num) (hp x hx).ne')
  let φ := fun x => ∫ y in z..x, v y
  have dφ (x) (hx : x ∈ U) : HasDerivAt φ (v x) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((hv.continuousOn.mono (hconv.ordConnected.uIcc_subset hz hx)).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter hU hv.continuousOn x hx)
      ((hv.continuousOn x hx).continuousAt (hU.mem_nhds hx))
  refine ⟨φ, ⟨hψ, (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hU).2
    ⟨fun x hx => (dφ x hx).differentiableAt.differentiableWithinAt, by simp,
      hv.congr (fun x hx => (dφ x hx).deriv)⟩, fun x hx => ⟨hΔ x hx, ?_, ?_⟩⟩, fun x hx => (dφ x hx).deriv⟩
  · rw [gradient_eq_deriv', (dφ x hx).deriv, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (mul_nonneg (by norm_num) (hp x hx).le)
  · intro u w
    simp only [fderiv_eq_smul_deriv, smul_eq_mul]
    ring

set_option linter.unusedVariables false in
/-- O, SPECIFIC. CHECK3's statement with hU,hconv,hψ,hp,hr,hΔ as in its
CHECK 3. DERIVED by the positive primitive above; the same integral also
works at critical places. -/
theorem flat_witness_one_coordinate {U : Set ℝ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (G : ℝ) (ρ ψ : ℝ → ℝ) (hψ : ContDiffOn ℝ 2 ψ U) (hp : ∀ x ∈ U, 0 < ψ x)
    (hr : ∀ x ∈ U, gradient ψ x ≠ 0)
    (hΔ : ∀ x ∈ U, Laplacian.laplacian ψ x = -(4 * Real.pi * G * ρ x)) :
    ∃ φ, FlatSystem G U ρ ψ φ := by
  obtain ⟨φ, hφ, _⟩ := flat_witness_positive_orientation hU hconv G ρ ψ hψ hp hΔ
  exact ⟨φ, hφ⟩

/-- O, SPECIFIC to one distance coordinate. EXPLANATION: z and d are
independent initial data with d ≠ 0; C ≠ 0 sets the positive height C²/2.
DERIVED by integrating the supplied continuous source twice and shrinking
to a ball on which ψ > 0 and ψ' ≠ 0. The source may have any sign, hence
this includes every positive continuous source. Its use as density on T
(NU-8) and the normalization 4π outside three dimensions are UNTRACED.
The derivative displayed at z is that of the share on the witness. -/
theorem local_flat_prescribed_zero {U : Set ℝ} (hU : IsOpen U) {z : ℝ} (hz : z ∈ U)
    (ρ : ℝ → ℝ) (hρ : ContinuousOn ρ U) (C G d : ℝ) (hC : C ≠ 0) (hd : d ≠ 0) :
    ∃ (D : Set ℝ) (ψ φ : ℝ → ℝ), IsOpen D ∧ z ∈ D ∧ D ⊆ U ∧
      FlatSystem G D ρ ψ φ ∧ ψ z = C^2 / 2 ∧ deriv ψ z = d ∧
      (∀ x ∈ D, 0 < ψ x ∧ gradient ψ x ≠ 0 ∧ 0 < deriv φ x) ∧
      share C Euclidean (gradient φ z) = 0 ∧
      HasDerivAt (fun x => share C Euclidean (gradient φ x)) (-(2*d)/C^2) z := by
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  let B := Metric.ball z r
  have hb : IsOpen B := Metric.isOpen_ball
  have hzB : z ∈ B := Metric.mem_ball_self hr
  have prim (f : ℝ → ℝ) (hf : ContinuousOn f B) (x) (hx : x ∈ B) :
      HasDerivAt (fun t => ∫ y in z..t, f y) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((hf.mono ((convex_ball z r).ordConnected.uIcc_subset hzB hx)).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter hb hf x hx)
      ((hf x hx).continuousAt (hb.mem_nhds hx))
  let a := fun x => -(4 * Real.pi * G * ρ x)
  have ha : ContinuousOn a B := ((continuousOn_const.mul (hρ.mono hB)).neg)
  let p := fun t => d + ∫ y in z..t, a y
  have dp (x) (hx : x ∈ B) : HasDerivAt p (a x) x := (prim a ha x hx).const_add d
  have hp : ContDiffOn ℝ 1 p B := (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hb).2
    ⟨fun x hx => (dp x hx).differentiableAt.differentiableWithinAt, by simp,
      (contDiffOn_zero.mpr ha).congr (fun x hx => (dp x hx).deriv)⟩
  let ψ := fun t => C^2 / 2 + ∫ y in z..t, p y
  have dψ (x) (hx : x ∈ B) : HasDerivAt ψ (p x) x :=
    (prim p hp.continuousOn x hx).const_add _
  have hψ : ContDiffOn ℝ 2 ψ B := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hb).2
    ⟨fun x hx => (dψ x hx).differentiableAt.differentiableWithinAt, by simp,
      hp.congr (fun x hx => (dψ x hx).deriv)⟩
  have hv : ψ z = C^2 / 2 := by simp [ψ]
  have hs : p z = d := by simp [p]
  have hpos : ∀ᶠ x in 𝓝 z, 0 < ψ x := (dψ z hzB).continuousAt (Ioi_mem_nhds (show 0 < ψ z by rw [hv]; positivity))
  have hne := (dp z hzB).continuousAt.eventually_ne (by simpa [hs] using hd : p z ≠ 0)
  obtain ⟨b, hb', hD⟩ := Metric.mem_nhds_iff.mp
    ((hb.eventually_mem hzB).and (hpos.and hne) : ∀ᶠ x in 𝓝 z, x ∈ B ∧ 0 < ψ x ∧ p x ≠ 0)
  let D := Metric.ball z b
  have hzD : z ∈ D := Metric.mem_ball_self hb'
  have he (x) (hx : x ∈ D) := hD hx
  have rg (x) (hx : x ∈ D) : 0 < ψ x ∧ gradient ψ x ≠ 0 := by
    rw [gradient_eq_deriv', (dψ x (he x hx).1).deriv]
    exact (he x hx).2
  have hDB : D ⊆ B := fun x hx => (he x hx).1
  obtain ⟨φ, sys, hvφ⟩ := flat_witness_positive_orientation Metric.isOpen_ball (convex_ball z b) G
    ρ ψ (hψ.mono hDB) (fun x hx => (rg x hx).1) (by
      intro x hx
      rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
      have eqp : deriv ψ =ᶠ[𝓝 x] p :=
        (hb.eventually_mem (hDB hx)).mono (fun y hy => (dψ y hy).deriv)
      exact eqp.deriv_eq.trans (dp x (hDB hx)).deriv)
  have eqF : (fun x => share C Euclidean (gradient φ x)) =ᶠ[𝓝 z] fun x => 1 - 2*ψ x/C^2 := by
    filter_upwards [Metric.isOpen_ball.eventually_mem hzD] with x hx
    have e := (sys.2.2 x hx).2.1
    simp only [share, Euclidean, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq, e]
  refine ⟨D, ψ, φ, Metric.isOpen_ball, hzD, hDB.trans hB, sys, hv,
    (dψ z hzB).deriv.trans hs, (fun x hx => ⟨(rg x hx).1, (rg x hx).2, by
      rw [hvφ x hx]; exact Real.sqrt_pos.2 (mul_pos (by norm_num) (rg x hx).1)⟩), ?_, ?_⟩
  · have eqz : share C Euclidean (gradient φ z) = 1 - 2*ψ z/C^2 := eqF.self_of_nhds
    rw [eqz, hv]
    field_simp [hC]
    ring
  · have diff := (((dψ z hzB).const_mul 2).div_const (C^2)).const_sub 1
    rw [hs] at diff
    convert diff.congr_of_eventuallyEq eqF using 1
    ring

/-- CHECK3's interval member, used only to check membership. -/
example (G : ℝ) : ∃ φ, FlatSystem G (Ioi (0:ℝ)) (fun _ => 0) id φ := by
  apply flat_witness_one_coordinate isOpen_Ioi (convex_Ioi 0) G _ id (by fun_prop)
    (fun x hx => hx) (fun x _ => by simp [gradient_eq_deriv'])
  intro x _
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real]
  simp [iteratedDeriv_succ]

/-- O membership only. The round-three positive source is one instance of
the arbitrary-source construction, with arbitrary place and slope. -/
example (z C G d : ℝ) (hC : C ≠ 0) (hd : d ≠ 0) :
    ∃ (D : Set ℝ) (ψ φ : ℝ → ℝ), IsOpen D ∧ z ∈ D ∧ FlatSystem G D Real.exp ψ φ ∧
      (∀ x ∈ D, 0 < Real.exp x) ∧ ψ z = C^2/2 ∧ deriv ψ z = d := by
  obtain ⟨D, ψ, φ, hD, hz, _, sys, hv, hs, _⟩ :=
    local_flat_prescribed_zero isOpen_univ (mem_univ z) Real.exp Real.continuous_exp.continuousOn
      C G d hC hd
  exact ⟨D, ψ, φ, hD, hz, sys, fun x _ => Real.exp_pos x, hv, hs⟩

section ExponentialSources
variable {ι : Type*} [Fintype ι]

/-- A finite sum of exponentials of Euclidean linear forms. -/
def expSource (a : ι → E) (c : ι → ℝ) (x : E) : ℝ :=
  ∑ i, c i * Real.exp (inner ℝ (a i) x)

omit [FiniteDimensional ℝ E] in
/-- DERIVED for hc,ha (positive weights and spanning directions), hv nonzero. Their sum has strictly positive midpoint difference on every nontrivial line. -/
theorem expSource_strict_midpoint (a : ι → E) (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (ha : Submodule.span ℝ (Set.range a) = ⊤) (x v : E) (hv : v ≠ 0) :
    2 * expSource a c x < expSource a c (x + v) + expSource a c (x - v) := by
  classical
  have hex : ∃ i, inner ℝ (a i) v ≠ 0 := by
    by_contra! h
    have hle : Submodule.span ℝ (Set.range a) ≤ (innerSL ℝ v).toLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact (real_inner_comm (a i) v).trans (h i)
    have hm := hle (show v ∈ Submodule.span ℝ (Set.range a) by simp [ha])
    have hz : inner ℝ v v = 0 := hm
    simp [hv] at hz
  obtain ⟨i, hi⟩ := hex
  have hterm (j : ι) : 0 ≤ Real.exp (inner ℝ (a j) v) +
      Real.exp (-inner ℝ (a j) v) - 2 := by
    linarith [Real.add_one_le_exp (inner ℝ (a j) v), Real.add_one_le_exp (-inner ℝ (a j) v)]
  have hstrict : 0 < Real.exp (inner ℝ (a i) v) +
      Real.exp (-inner ℝ (a i) v) - 2 := by
    linarith [Real.add_one_lt_exp hi, Real.add_one_le_exp (-inner ℝ (a i) v)]
  have hsum : 0 < ∑ j, c j * Real.exp (inner ℝ (a j) x) *
      (Real.exp (inner ℝ (a j) v) + Real.exp (-inner ℝ (a j) v) - 2) := by
    apply Finset.sum_pos'
    · exact fun j _ => mul_nonneg (mul_nonneg (hc j).le (Real.exp_pos _).le) (hterm j)
    · exact ⟨i, Finset.mem_univ i, mul_pos (mul_pos (hc i) (Real.exp_pos _)) hstrict⟩
  have hid : expSource a c (x + v) + expSource a c (x - v) - 2 * expSource a c x =
      ∑ j, c j * Real.exp (inner ℝ (a j) x) *
        (Real.exp (inner ℝ (a j) v) + Real.exp (-inner ℝ (a j) v) - 2) := by
    simp only [expSource, inner_add_right, sub_eq_add_neg, inner_neg_right, Real.exp_add,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  linarith [hid]

/-- N(a), DERIVED. The open domain and its nonemptiness are mathematical data.
The Poisson and energy identities are the two components of the candidate class used here.
A nowhere-zero source and nonzero coupling force a regular positive patch. -/
theorem flatSystem_regular_positive_patch {G : ℝ} {U : Set E} {ρ ψ φ : E → ℝ}
    (hG : G ≠ 0) (hU : IsOpen U) (hne : U.Nonempty) (hρ : ∀ x ∈ U, ρ x ≠ 0)
    (hsys : FlatSystem G U ρ ψ φ) :
    ∃ x r, 0 < r ∧ Metric.ball x r ⊆ U ∧
      ∀ y ∈ Metric.ball x r, 0 < ψ y ∧ gradient ψ y ≠ 0 := by
  have hex : ∃ x ∈ U, gradient ψ x ≠ 0 := by
    by_contra! h
    obtain ⟨x, hx⟩ := hne
    have hz : fderiv ℝ ψ =ᶠ[𝓝 x] fun _ => 0 :=
      (hU.eventually_mem hx).mono fun y hy => by rw [← toDual_gradient, h y hy, map_zero]
    have hΔ : Laplacian.laplacian ψ x = 0 := by
      simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
        iteratedFDeriv_two_apply, hz.fderiv_eq]
    have hpoisson := (hsys.2.2 x hx).1
    rw [hΔ, eq_neg_iff_add_eq_zero] at hpoisson
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) Real.pi_ne_zero) hG) (hρ x hx))
      (by linarith)
  obtain ⟨x, hx, hreg⟩ := hex
  have hnonneg (y) (hy : y ∈ U) : 0 ≤ ψ y := by
    have := (hsys.2.2 y hy).2.1
    nlinarith [sq_nonneg (‖gradient φ y‖)]
  have hp : 0 < ψ x := by
    apply lt_of_le_of_ne (hnonneg x hx)
    intro hz
    have hmin : IsLocalMin ψ x := (hU.eventually_mem hx).mono fun y hy =>
      (le_of_eq hz.symm).trans (hnonneg y hy)
    exact hreg (by simp [gradient, hmin.fderiv_eq_zero])
  have hψ := hsys.1.contDiffAt (hU.mem_nhds hx)
  have hg : ContinuousAt (gradient ψ) x :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp
      (hψ.fderiv_right (m := 1) (by norm_num)).continuousAt
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    ((hU.eventually_mem hx).and ((continuousAt_const.eventually_lt hψ.continuousAt hp).and (hg.eventually_ne hreg)))
  exact ⟨x, r, hr, fun y hy => (hsub hy).1, fun y hy => (hsub hy).2⟩

/-- N(b), DERIVED. The open convex patch and C² data are mathematical hypotheses.
Positivity, energy and alignment make dφ/√(2ψ) a closed unit covector.
Its local primitive s has unit gradient, and dψ vanishes on its level tangents. -/
theorem flatSystem_unit_coordinate {G : ℝ} {D : Set E} {ρ ψ φ : E → ℝ}
    (hD : IsOpen D) (hconv : Convex ℝ D) (hp : ∀ x ∈ D, 0 < ψ x)
    (hsys : FlatSystem G D ρ ψ φ) :
    ∃ s : E → ℝ, ContDiffOn ℝ 2 s D ∧ ∀ x ∈ D, ‖gradient s x‖ = 1 ∧
      (∀ v, fderiv ℝ s x v = 0 → fderiv ℝ ψ x v = 0) ∧
      gradient φ x = Real.sqrt (2*ψ x) • gradient s x := by
  let k : ℝ → ℝ := fun t => (Real.sqrt (2*t))⁻¹
  let b := fun x => k (ψ x) • fderiv ℝ φ x
  have hk {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ 1 k t := by
    have h : ContDiffAt ℝ 1 (fun u : ℝ => 2*u) t := by fun_prop
    exact (h.sqrt (by positivity)).inv (Real.sqrt_pos.mpr (by positivity)).ne'
  have hb : ContDiffOn ℝ 1 b D := hD.contDiffOn_iff.mpr fun {x} hx =>
    ((hk (hp x hx)).comp x ((hsys.1.contDiffAt (hD.mem_nhds hx)).of_le (by norm_num))).smul
      ((hsys.2.1.contDiffAt (hD.mem_nhds hx)).fderiv_right (by norm_num))
  have hsym (x) (hx : x ∈ D) (u v : E) : fderiv ℝ b x u v = fderiv ℝ b x v u := by
    have hψ := hsys.1.contDiffAt (hD.mem_nhds hx)
    have hφ := hsys.2.1.contDiffAt (hD.mem_nhds hx)
    have dk := ((hk (hp x hx)).differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt
      x (hψ.differentiableAt (by norm_num)).hasFDerivAt
    have db := (dk.smul ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt).fderiv
    change fderiv ℝ ((k ∘ ψ) • fderiv ℝ φ) x u v = fderiv ℝ ((k ∘ ψ) • fderiv ℝ φ) x v u
    simp only [db, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, (hφ.isSymmSndFDerivAt (by norm_num)).eq u v]
    linear_combination (deriv k (ψ x)) * (hsys.2.2 x hx).2.2 u v
  obtain ⟨s, hder⟩ := hconv.exists_forall_hasFDerivAt_of_fderiv_symmetric hD
    (hb.differentiableOn (by norm_num)) hsym
  refine ⟨s, (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hD).mpr
    ⟨fun x hx => (hder x hx).differentiableAt.differentiableWithinAt, by simp,
      hb.congr (fun x hx => (hder x hx).fderiv)⟩, ?_⟩
  intro x hx
  have hsqrt : Real.sqrt (2*ψ x) = ‖gradient φ x‖ := by
    rw [← (hsys.2.2 x hx).2.1, Real.sqrt_sq (norm_nonneg _)]
  have hpos := hp x hx
  have hh : 0 < Real.sqrt (2*ψ x) := Real.sqrt_pos.mpr (by positivity)
  have hscale : 0 < k (ψ x) := inv_pos.mpr hh
  have hdir : gradient φ x = Real.sqrt (2*ψ x) • gradient s x := by
    simp only [gradient, (hder x hx).fderiv, b, k, map_smul, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
  refine ⟨?_, ?_, hdir⟩
  · rw [gradient, (hder x hx).fderiv]
    change ‖(InnerProductSpace.toDual ℝ E).symm (k (ψ x) • fderiv ℝ φ x)‖ = 1
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hscale]
    change (Real.sqrt (2*ψ x))⁻¹ * ‖gradient φ x‖ = 1
    rw [← hsqrt, inv_mul_cancel₀ hh.ne']
  · intro v hv
    rw [(hder x hx).fderiv] at hv
    have hvφ := (mul_eq_zero.mp (show k (ψ x) * fderiv ℝ φ x v = 0 from hv)).resolve_left hscale.ne'
    have hg : gradient φ x ≠ 0 := norm_ne_zero_iff.mp (hsqrt ▸ hh.ne')
    have hd : fderiv ℝ φ x (gradient φ x) ≠ 0 := by
      rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
      exact inner_self_ne_zero.mpr hg
    have hw := (hsys.2.2 x hx).2.2 v (gradient φ x)
    rw [hvφ, mul_zero] at hw
    exact (mul_eq_zero.mp hw).resolve_right hd

set_option maxHeartbeats 800000 in
/-- N(b), DERIVED. On an open C² domain, ds is onto at x and dψ
kills its kernel throughout the patch. In inverse-function coordinates
(s,u), ψ has zero derivative on the connected balls of transverse u. -/
theorem local_factor_of_level_tangents {D : Set E} (hD : IsOpen D) {x : E}
    (hx : x ∈ D) {s ψ : E → ℝ} (hs : ContDiffOn ℝ 2 s D) (hψ : ContDiffOn ℝ 2 ψ D)
    (hunit : ‖gradient s x‖ = 1)
    (htan : ∀ y ∈ D, ∀ v, fderiv ℝ s y v = 0 → fderiv ℝ ψ y v = 0) :
    ∃ (V : Set E) (f : ℝ → ℝ), IsOpen V ∧ x ∈ V ∧ V ⊆ D ∧
      ContDiffAt ℝ 2 f (s x) ∧ EqOn ψ (f ∘ s) V := by
  let d := fderiv ℝ s x
  have hsurj : d.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro t
    refine ⟨t • gradient s x, ?_⟩
    change d (t • gradient s x) = t
    rw [map_smul]
    simp [d, ← toDual_gradient, InnerProductSpace.toDual_apply_apply,
      hunit]
  have hc := hs.contDiffAt (hD.mem_nhds hx)
  let e := (hc.hasStrictFDerivAt_fderiv (by norm_num)).implicitFunctionDataOfComplemented
    s d hsurj d.ker_closedComplemented_of_finiteDimensional_range
  let b := e.rightFun x
  let Q : ℝ × d.ker → E := e.implicitFunction.uncurry
  have hQ : ContDiffAt ℝ 2 Q (s x, b) := by
    apply e.contDiffAt_implicitFunction hc _ (by norm_num)
    exact (Classical.choose d.ker_closedComplemented_of_finiteDimensional_range).contDiff.contDiffAt.comp x
      (contDiffAt_id.sub contDiffAt_const)
  have hQx : Q (s x, b) = x := e.implicitFunction_apply_image.self_of_nhds
  have hxQ : Q (s x, b) ∈ D := by rwa [hQx]
  have h0 := hQ.continuousAt.eventually_mem (hD.mem_nhds hxQ)
  have hid : ∀ᶠ z : ℝ × d.ker in 𝓝 (s x, b), s (Q z) = z.1 := e.leftFun_implicitFunction
  obtain ⟨r, hr, hgood⟩ := Metric.mem_nhds_iff.mp
    ((hQ.eventually (by norm_num)).and (h0.and hid.eventually_nhds))
  let A := Metric.ball (s x) r
  let B := Metric.ball b r
  have hb : b ∈ B := Metric.mem_ball_self hr
  have good (t : ℝ) (ht : t ∈ A) (u : d.ker) (hu : u ∈ B) :=
    hgood (show (t,u) ∈ Metric.ball (s x,b) r by rw [← ball_prod_same]; exact ⟨ht,hu⟩)
  let f := fun t => ψ (Q (t,b))
  have atLevel (t : ℝ) (ht : t ∈ A) (w : d.ker) (hw : w ∈ B) : ψ (Q (t,w)) = f t := by
    let g := fun u : d.ker => Q (t,u)
    have dg (u : d.ker) (hu : u ∈ B) : DifferentiableAt ℝ g u :=
      ((good t ht u hu).1.differentiableAt (by norm_num)).comp u
        (show DifferentiableAt ℝ (fun z : d.ker => (t,z)) u by fun_prop)
    have dgψ (u : d.ker) (hu : u ∈ B) : DifferentiableAt ℝ (ψ ∘ g) u :=
      (((hψ.contDiffAt (hD.mem_nhds (good t ht u hu).2.1)).differentiableAt
        (by norm_num)).comp u (dg u hu))
    apply Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball b r).isPreconnected
      (fun u hu => (dgψ u hu).differentiableWithinAt) _ hw hb
    intro u hu
    have hy := (good t ht u hu).2.1
    have idNear : (s ∘ g) =ᶠ[𝓝 u] fun _ => t :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto (good t ht u hu).2.2
    have de := idNear.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp u ((hs.contDiffAt (hD.mem_nhds hy)).differentiableAt (by norm_num)) (dg u hu),
      fderiv_fun_const] at de
    change fderiv ℝ (ψ ∘ g) u = 0
    refine (fderiv_comp u ((hψ.contDiffAt (hD.mem_nhds hy)).differentiableAt (by norm_num)) (dg u hu)).trans ?_
    apply ContinuousLinearMap.ext
    intro v
    exact htan _ hy _ (DFunLike.congr_fun de v)
  have hf : ContDiffAt ℝ 2 f (s x) := by
    have ht : ContDiffAt ℝ 2 (fun t : ℝ => (t,b)) (s x) := by fun_prop
    have hq' : ContDiffAt ℝ 2 (fun t : ℝ => Q (t,b)) (s x) := hQ.comp (s x) (f := fun t : ℝ => (t,b)) ht
    exact (hψ.contDiffAt (hD.mem_nhds hxQ)).comp (s x) (f := fun t : ℝ => Q (t,b)) hq'
  have hecont : ContinuousAt e.prodFun x := e.hasStrictFDerivAt.continuousAt
  have hball : ∀ᶠ y in 𝓝 x, e.prodFun y ∈ A ×ˢ B := hecont.eventually_mem
    ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨Metric.mem_ball_self hr,hb⟩)
  have near : ∀ᶠ y in 𝓝 x, y ∈ D ∧ ψ y = f (s y) := by
    filter_upwards [hD.eventually_mem hx, e.implicitFunction_apply_image, hball] with y hy hey hyball
    refine ⟨hy, ?_⟩
    exact (congrArg ψ hey).symm.trans (atLevel _ hyball.1 _ hyball.2)
  obtain ⟨r₁, hr₁, h₁⟩ := Metric.mem_nhds_iff.mp near
  exact ⟨_, f, Metric.isOpen_ball, Metric.mem_ball_self hr₁,
    fun y hy => (h₁ hy).1, hf, fun y hy => (h₁ hy).2⟩

/-- N(e), DERIVED. A C² unit coordinate s factors ψ on a regular open patch V.
If the finitely many inner products of its gradient with spanning directions
take only finitely many values on V, the normal is constant there. Translation
through a perpendicular displacement preserves ψ and its Laplacian locally.
Poisson and the strict midpoint inequality then exclude the candidate. -/
theorem finite_normal_projections_exclude
    (hd : 2 ≤ Module.finrank ℝ E) (G : ℝ) (hG : G ≠ 0)
    {V : Set E} (hV : IsOpen V) (hcV : IsPreconnected V) (hne : V.Nonempty)
    (a : ι → E) (c : ι → ℝ) (hc : ∀ i, 0 < c i) (ha : Submodule.span ℝ (range a) = ⊤)
    (s ψ : E → ℝ) (f : ℝ → ℝ) (hs : ContDiffOn ℝ 2 s V)
    (hu : ∀ x ∈ V, ‖gradient s x‖ = 1) (hψ : EqOn ψ (f ∘ s) V)
    (hΔ : ∀ x ∈ V, Laplacian.laplacian ψ x = -(4*Real.pi*G*expSource a c x))
    (hfin : ∀ i, ((fun y => inner ℝ (a i) (gradient s y)) '' V).Finite) : False := by
  obtain ⟨x, hx⟩ := hne
  let n := gradient s x
  have hgn : ContinuousOn (gradient s) V := fun y hy =>
    ((InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp
      ((hs.contDiffAt (hV.mem_nhds hy)).fderiv_right (m := 1) (by norm_num)).continuousAt).continuousWithinAt
  have hn (y : E) (hy : y ∈ V) : gradient s y = n := by
    have hproj (i : ι) : inner ℝ (a i) (gradient s y) = inner ℝ (a i) n := by
      have hp := hcV.image (fun z => inner ℝ (a i) (gradient s z))
        (continuousOn_const.inner hgn)
      have hsub := Set.not_nontrivial_iff.mp (fun h => (hp.infinite_of_nontrivial h) (hfin i))
      exact hsub ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩
    let v := gradient s y - n
    have hker : Submodule.span ℝ (range a) ≤ (innerSL ℝ v).toLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change inner ℝ v (a i) = 0
      rw [real_inner_comm]
      simp [v, inner_sub_right, hproj]
    have hv : inner ℝ v v = 0 := hker (show v ∈ Submodule.span ℝ (range a) by simp [ha])
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hv)
  have affine := hV.exists_eq_add_of_fderiv_eq hcV (hs.differentiableOn (by norm_num))
    (innerSL ℝ n).differentiable.differentiableOn (fun y hy => by
      rw [← toDual_gradient, hn y hy, (innerSL ℝ n).fderiv]
      rfl)
  obtain ⟨b, hb⟩ := affine
  have hn0 : n ≠ 0 := by
    intro hh
    have := hu x hx
    change ‖n‖ = 1 at this
    simp [hh] at this
  let K := (ℝ ∙ n)ᗮ
  have hdim := (ℝ ∙ n).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hn0] at hdim
  have : Nontrivial K := Module.nontrivial_of_finrank_pos (R := ℝ) (by change 0 < Module.finrank ℝ (ℝ ∙ n)ᗮ; omega)
  obtain ⟨w, hw⟩ := exists_ne (0 : K)
  have hw0 : (w : E) ≠ 0 := by simpa [← Subtype.ext_iff] using hw
  have hwperp : inner ℝ n (w : E) = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, x + t • (w : E) ∈ V ∧ x - t • (w : E) ∈ V := by
    have h1 : Continuous (fun t : ℝ => x + t • (w : E)) := by fun_prop
    have h2 : Continuous (fun t : ℝ => x - t • (w : E)) := by fun_prop
    exact (h1.continuousAt.eventually_mem (hV.mem_nhds (by simpa using hx))).and
      (h2.continuousAt.eventually_mem (hV.mem_nhds (by simpa using hx)))
  have posnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨t, ht, hpm⟩ := (Filter.Eventually.and posnear (hnear.filter_mono nhdsWithin_le_nhds)).exists
  let v := t • (w : E)
  have hv0 : v ≠ 0 := smul_ne_zero (ne_of_gt ht) hw0
  have horth : inner ℝ n v = 0 := by simp [v, real_inner_smul_right, hwperp]
  have same (u : E) (hx' : x + u ∈ V) (hor : inner ℝ n u = 0) :
      expSource a c (x + u) = expSource a c x := by
    have nearby : (fun z => ψ (z + u)) =ᶠ[𝓝 x] ψ := by
      filter_upwards [hV.eventually_mem hx, (continuous_add_const u).continuousAt.eventually_mem
        (hV.mem_nhds hx')] with z hz hzu
      rw [hψ hzu, hψ hz, Function.comp_apply, Function.comp_apply, hb hzu, hb hz]
      simp [inner_add_right, hor, innerSL_apply_apply]
    have he := (InnerProductSpace.laplacian_congr_nhds nearby).self_of_nhds
    have htrans : Laplacian.laplacian (fun z => ψ (z + u)) x = Laplacian.laplacian ψ (x + u) := by
      simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_right]
    rw [htrans, hΔ _ hx', hΔ _ hx] at he
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) Real.pi_ne_zero) hG) (neg_inj.mp he)
  have hp := same v hpm.1 horth
  have hm := same (-v) (by simpa [sub_eq_add_neg] using hpm.2) (by simp [horth])
  have hmid := expSource_strict_midpoint a c hc ha x v hv0
  rw [hp, sub_eq_add_neg, hm] at hmid
  linarith

/-- N(c). DERIVED at any C² place from the second derivative of the scalar
composition and the sum of squared components in an orthonormal basis. -/
theorem laplacian_scalar_composition {s : E → ℝ} {f : ℝ → ℝ} {x : E}
    (hs : ContDiffAt ℝ 2 s x) (hf : ContDiffAt ℝ 2 f (s x)) :
    Laplacian.laplacian (f ∘ s) x = deriv (deriv f) (s x) * ‖gradient s x‖^2 +
      deriv f (s x) * Laplacian.laplacian s x := by
  have ds := hs.differentiableAt (by norm_num)
  have eqD : fderiv ℝ (f ∘ s) =ᶠ[𝓝 x] fun y => deriv f (s y) • fderiv ℝ s y := by
    filter_upwards [hs.eventually (by norm_num), hs.continuousAt.tendsto.eventually
      (hf.eventually (by norm_num))] with y hy hfy
    exact ((hfy.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt y
      (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have ddf := ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have dds := ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hh := ((ddf.comp_hasFDerivAt x ds.hasFDerivAt).smul dds).fderiv
  have diag (v : E) : fderiv ℝ (fderiv ℝ (f ∘ s)) x v v =
      deriv (deriv f) (s x) * (inner ℝ (gradient s x) v)^2 +
      deriv f (s x) * fderiv ℝ (fderiv ℝ s) x v v := by
    rw [eqD.fderiv_eq, show fderiv ℝ (fun y => deriv f (s y) • fderiv ℝ s y) x = _ from hh]
    simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.smulRight_apply, ds.hasGradientAt.fderiv_apply]
    ring
  let b := stdOrthonormalBasis ℝ E
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ s) b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis s b,
    ← b.sum_sq_inner_left (gradient s x), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simpa [iteratedFDeriv_two_apply] using diag (b i)
/-- N(c), DERIVED. For every C² unit coordinate on an open patch, the Hessian
annihilates its normal. Its integral curve is a straight line and s increases
exactly by the displacement parameter. The integral curve is the one of the
given mathematical gradient. -/
theorem unit_coordinate_normal_lines {V : Set E} (hV : IsOpen V) {s : E → ℝ}
    (hs : ContDiffOn ℝ 2 s V) (hu : ∀ y ∈ V, ‖gradient s y‖ = 1) {p : E} (hp : p ∈ V) :
    fderiv ℝ (gradient s) p (gradient s p) = 0 ∧
      ∀ᶠ t : ℝ in 𝓝 0, gradient s (p + t • gradient s p) = gradient s p ∧
        s (p + t • gradient s p) = s p + t := by
  let n := gradient s
  have hcn (y) (hy : y ∈ V) : ContDiffAt ℝ 1 n y :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y
      ((hs.contDiffAt (hV.mem_nhds hy)).fderiv_right (by norm_num))
  have zero (y : E) (hy : y ∈ V) : fderiv ℝ n y (n y) = 0 := by
    have hc := hs.contDiffAt (hV.mem_nhds hy)
    have dn := (hcn y hy).differentiableAt (by norm_num)
    have hnorm : (fun z => ‖n z‖^2) =ᶠ[𝓝 y] fun _ => (1:ℝ) :=
      (hV.eventually_mem hy).mono fun z hz => by simp [n, hu z hz]
    have hz := dn.hasFDerivAt.norm_sq.fderiv.symm.trans hnorm.fderiv_eq
    rw [fderiv_fun_const] at hz
    have hd := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.hasFDerivAt.comp y
      ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have eq (u v : E) : inner ℝ (fderiv ℝ n y u) v = fderiv ℝ (fderiv ℝ s) y u v := by
      change inner ℝ (fderiv ℝ ((InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ s) y u) v = _
      have hd' : fderiv ℝ n y = _ := hd.fderiv
      change inner ℝ (fderiv ℝ n y u) v = _
      rw [hd']
      exact DFunLike.congr_fun ((InnerProductSpace.toDual ℝ E).apply_symm_apply _) v
    apply ext_inner_right ℝ
    intro v
    rw [inner_zero_left, eq, (hc.isSymmSndFDerivAt (by norm_num)).eq, ← eq, real_inner_comm]
    have he := DFunLike.congr_fun hz v
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      Pi.zero_apply, zero_apply, two_smul] at he
    linarith
  refine ⟨zero p hp, ?_⟩
  obtain ⟨α, hα0, ε, hε, hα⟩ := (hcn p hp).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hi : (0:ℝ) ∈ Ioo (0-ε) (0+ε) := by constructor <;> linarith
  have hαV := (hα 0 hi).continuousAt.eventually_mem (hV.mem_nhds (show α 0 ∈ V by rwa [hα0]))
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp ((isOpen_Ioo.eventually_mem hi).and hαV)
  let B := Metric.ball (0:ℝ) r
  have h0 : (0:ℝ) ∈ B := Metric.mem_ball_self hr
  have hdn (t : ℝ) (ht : t ∈ B) : HasDerivAt (n ∘ α) 0 t := by
    have := ((hcn _ (hb ht).2).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hα t (hb ht).1)
    rwa [zero _ (hb ht).2] at this
  have hfixed (t) (ht : t ∈ B) : n (α t) = n p := by
    rw [← hα0]
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) r).isPreconnected
      (fun z hz => (hdn z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hdn z hz).deriv) ht h0
  have dalpha (t : ℝ) (ht : t ∈ B) : HasDerivAt α (n p) t := hfixed t ht ▸ hα t (hb ht).1
  have dline (t : ℝ) : HasDerivAt (fun u : ℝ => p + u • n p) (n p) t := by
    simpa using (((hasDerivAt_id t).smul_const (n p)).const_add p)
  have hline : EqOn α (fun t : ℝ => p + t • n p) B :=
    Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball (0:ℝ) r).isPreconnected
      (fun z hz => (dalpha z hz).differentiableAt.differentiableWithinAt)
      (fun z _ => (dline z).differentiableAt.differentiableWithinAt)
      (fun z hz => (dalpha z hz).deriv.trans (dline z).deriv.symm) h0 (by simpa using hα0)
  have dsa (t : ℝ) (ht : t ∈ B) : HasDerivAt (s ∘ α) 1 t := by
    have h := ((hs.contDiffAt (hV.mem_nhds (hb ht).2)).differentiableAt (by norm_num)).hasGradientAt
    have dd := h.hasFDerivAt.comp_hasDerivAt t (hα t (hb ht).1)
    change HasDerivAt (s ∘ α) (inner ℝ (gradient s (α t)) (gradient s (α t))) t at dd
    simpa only [real_inner_self_eq_norm_sq, hu _ (hb ht).2, one_pow] using dd
  have hlevel : EqOn (s ∘ α) (fun t : ℝ => s p + t) B := by
    have dl (t : ℝ) := (hasDerivAt_id t).const_add (s p)
    exact Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball (0:ℝ) r).isPreconnected
      (fun z hz => (dsa z hz).differentiableAt.differentiableWithinAt)
      (fun z _ => (dl z).differentiableAt.differentiableWithinAt)
      (fun z hz => (dsa z hz).deriv.trans (dl z).deriv.symm) h0 (by simp [hα0])
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht
  change n (p+t • n p) = n p ∧ s (p+t • n p) = s p + t
  rw [← (show α t = p + t • n p from hline ht)]
  exact ⟨hfixed t ht, hlevel ht⟩
set_option maxHeartbeats 800000 in
/-- N(c), DERIVED. Around any regular chart place the straight-normal
identities hold jointly in the starting place and the normal displacement.
Continuation uses connected intervals on which the straight line stays in V. -/
theorem unit_coordinate_normal_tube {V : Set E} (hV : IsOpen V) {s : E → ℝ}
    (hs : ContDiffOn ℝ 2 s V) (hu : ∀ y ∈ V, ‖gradient s y‖ = 1) {x : E} (hx : x ∈ V) :
    ∀ᶠ z : E × ℝ in 𝓝 (x, 0), let y := z.1 + z.2 • gradient s z.1
      y ∈ V ∧ gradient s y = gradient s z.1 ∧ s y = s z.1 + z.2 := by
  let n := gradient s
  have hgn : ContinuousOn n V := fun y hy =>
    ((InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp
      ((hs.contDiffAt (hV.mem_nhds hy)).fderiv_right (m := 1) (by norm_num)).continuousAt).continuousWithinAt
  have he : ContinuousAt (fun z : E × ℝ => z.1 + z.2 • n z.1) (x,0) :=
    continuousAt_fst.add (continuousAt_snd.smul ((show ContinuousAt n x from hgn.continuousAt (hV.mem_nhds hx)).comp (f := (Prod.fst : E × ℝ → E)) (g := n) (x := (x,0)) continuousAt_fst))
  obtain ⟨r, hr, hbox⟩ := Metric.mem_nhds_iff.mp
    (he.eventually_mem (hV.mem_nhds (by simpa using hx)))
  let B := Metric.ball (0:ℝ) r
  have : PreconnectedSpace B := Subtype.preconnectedSpace (convex_ball (0:ℝ) r).isPreconnected
  filter_upwards [Metric.ball_mem_nhds (x,(0:ℝ)) hr] with z hz
  rw [← ball_prod_same] at hz
  obtain ⟨q,t⟩ := z
  let L := fun u : ℝ => q + u • n q
  have hL (u : ℝ) (huB : u ∈ B) : L u ∈ V := hbox (by
    rw [← ball_prod_same]
    exact ⟨hz.1,huB⟩ : (q,u) ∈ Metric.ball (x,(0:ℝ)) r)
  let S := {u : B | n (L u) = n q ∧ s (L u) = s q + u}
  have contL : Continuous (fun u : B => L u) := by dsimp [L]; fun_prop
  have hclosed : IsClosed S := (isClosed_eq (hgn.comp_continuous contL (fun u => hL u u.2))
    continuous_const).inter (isClosed_eq (hs.continuousOn.comp_continuous contL (fun u => hL u u.2))
    (continuous_const.add continuous_subtypeVal))
  have hopen : IsOpen S := isOpen_iff_mem_nhds.mpr fun u huS => by
    obtain ⟨hn, hh⟩ := huS
    have ht : Tendsto (fun w : B => (w:ℝ) - u) (𝓝 u) (𝓝 0) := by
      have h : Continuous (fun w : B => (w:ℝ) - u) := by fun_prop
      simpa using (h.tendsto u)
    have hloc := (unit_coordinate_normal_lines hV hs hu (hL u u.2)).2
    filter_upwards [ht hloc] with w hw
    have heq : L u + ((w:ℝ) - u) • n (L u) = L w := by
      rw [hn]
      simp [L, sub_smul, add_assoc]
    change n (L u + ((w:ℝ)-u) • n (L u)) = n (L u) ∧ s (L u + ((w:ℝ)-u) • n (L u)) = s (L u) + ((w:ℝ)-u) at hw
    rw [heq] at hw
    refine ⟨hw.1.trans hn, ?_⟩
    rw [hw.2, hh]
    abel
  have h0B : (0 : ℝ) ∈ B := Metric.mem_ball_self hr
  have h0S : (⟨0,h0B⟩ : B) ∈ S := by simp [S,L]
  have htS := isPreconnected_univ.subset_isClopen (s := (univ : Set B)) ⟨hclosed,hopen⟩
    ⟨⟨0,h0B⟩, trivial, h0S⟩ (show (⟨t,hz.2⟩ : B) ∈ univ from trivial)
  exact ⟨hL t hz.2,htS⟩
/-- N(c). DERIVED from C² at the starting and displaced places (hp,hy)
and persistence of the normal for nearby starting places (hn). Differentiation
gives the transported Hessian, including its eigenvalues on an orthonormal
basis at the starting place. The Laplacian is their sum at the displaced place.
For a unit normal its own direction contributes zero by unit_coordinate_normal_lines. -/
theorem laplacian_along_normal_offset {s : E → ℝ} (p : E) (hp : ContDiffAt ℝ 2 s p) :
    let S := fun q => fderiv ℝ (gradient s) q
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
      (κ : Fin (Module.finrank ℝ E) → ℝ), (∀ i, S p (b i) = κ i • b i) ∧
      ∀ t : ℝ, let y := p+t • gradient s p
        ContDiffAt ℝ 2 s y → ((fun q => gradient s (q+t • gradient s q)) =ᶠ[𝓝 p] gradient s) →
        (∀ v, S y (v+t • S p v) = S p v) ∧
        (∀ i, 1+t*κ i ≠ 0 ∧ S y (b i) = (κ i/(1+t*κ i)) • b i) ∧
        Laplacian.laplacian s y = ∑ i, κ i/(1+t*κ i) := by
  classical
  intro S
  let R := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  have dn (w : E) (h : ContDiffAt ℝ 2 s w) :
      HasFDerivAt (gradient s) (R.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ s) w)) w :=
    R.toContinuousLinearMap.hasFDerivAt.comp w
      ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have pair (w : E) (h : ContDiffAt ℝ 2 s w) (v u : E) :
      inner ℝ (S w v) u = fderiv ℝ (fderiv ℝ s) w v u := by
    change ((InnerProductSpace.toDual ℝ E) (fderiv ℝ (gradient s) w v)) u = _
    rw [(dn w h).fderiv]
    change ((InnerProductSpace.toDual ℝ E) ((InnerProductSpace.toDual ℝ E).symm _)) u = _
    simp
  have symm : (S p).toLinearMap.IsSymmetric := by
    intro u v
    change inner ℝ (S p u) v = inner ℝ u (S p v)
    rw [real_inner_comm (S p v) u, pair p hp, pair p hp, (hp.isSymmSndFDerivAt (by norm_num)).eq]
  let b := symm.eigenvectorBasis rfl
  let κ := symm.eigenvalues rfl
  have eigen (i) : S p (b i) = κ i • b i := symm.apply_eigenvectorBasis rfl i
  refine ⟨b, κ, eigen, ?_⟩
  intro t y hy hn
  have dp := (dn p hp).differentiableAt.hasFDerivAt
  have dy := (dn y hy).differentiableAt.hasFDerivAt
  have dc := dy.comp p ((hasFDerivAt_id p).add (dp.const_smul t))
  have trans (v : E) : S y (v+t • S p v) = S p v := by
    exact DFunLike.congr_fun (dc.fderiv.symm.trans hn.fderiv_eq) v
  have shifted (i) : 1+t*κ i ≠ 0 ∧ S y (b i) = (κ i/(1+t*κ i)) • b i := by
    have h := trans (b i)
    have stretch : b i+t • S p (b i) = (1+t*κ i) • b i := by
      rw [eigen i, smul_smul, add_smul, one_smul]
    rw [stretch, map_smul, eigen i] at h
    have hne : 1+t*κ i ≠ 0 := by
      intro z
      rw [z, zero_smul] at h
      have hκ := (smul_eq_zero.mp h.symm).resolve_right (b.toBasis.ne_zero i)
      simp [hκ] at z
    refine ⟨hne, ?_⟩
    calc
      S y (b i) = (1+t*κ i)⁻¹ • ((1+t*κ i) • S y (b i)) := (inv_smul_smul₀ hne _).symm
      _ = _ := by rw [h, smul_smul]; congr 1; ring
  refine ⟨trans, shifted, ?_⟩
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis s b]
  apply Finset.sum_congr rfl
  intro i _
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← pair y hy, (shifted i).2, real_inner_smul_left, inner_self_eq_one_of_norm_eq_one
    (b.orthonormal.norm_eq_one i), mul_one]
section NormalPolynomials
open Polynomial
open scoped Polynomial
variable {J : Type*} [Fintype J]

/-- N(d). DERIVED on real normal intervals near zero. The finite curvatures
κ and the two common scalar functions A,B are exactly the decomposition h.
Select a second base place only when its curvature sum differs as a rational
function. Clearing products of the factors 1+tκ writes each restriction
in terms of the same two restrictions, with a nonzero polynomial multiplier. -/
theorem normal_restrictions_two_generators {I : Type*} (i₀ : I) (κ : I → J → ℝ)
    (g : I → ℝ → ℝ) (A B : ℝ → ℝ) (h : ∀ i, g i =ᶠ[𝓝 0]
      fun t => A t + B t * ∑ j, κ i j / (1+t*κ i j)) :
    ∃ i₁ : I, ∀ i, ∃ P P₀ P₁ : ℝ[X], P ≠ 0 ∧ ∀ᶠ t in 𝓝 0,
      P.eval t * g i t = P₀.eval t * g i₀ t + P₁.eval t * g i₁ t := by
  classical
  let L (i : I) (j : J) : ℝ[X] := 1 + X * C (κ i j)
  let D (i : I) : ℝ[X] := ∏ j, L i j
  let N (i : I) : ℝ[X] := ∑ j, C (κ i j) * ∏ k ∈ Finset.univ.erase j, L i k
  have d0 (i : I) : (D i).eval 0 = 1 := by simp [D, L, eval_prod]
  have nz (i : I) : D i ≠ 0 := by intro he; simpa [he] using d0 i
  have near (i : I) : ∀ᶠ t in 𝓝 0, (D i).eval t ≠ 0 :=
    (D i).continuous.continuousAt.eventually_ne (by rw [d0]; exact one_ne_zero)
  have val (i : I) : ∀ᶠ t in 𝓝 0, g i t = A t + B t * ((N i).eval t / (D i).eval t) := by
    filter_upwards [near i, h i] with t ht hg
    rw [hg]
    congr 1
    congr 1
    apply (eq_div_iff ht).2
    rw [Finset.sum_mul]
    simp only [N, eval_finsetSum, eval_mul, eval_C, eval_prod]
    apply Finset.sum_congr rfl
    intro j _
    have hj := Finset.prod_erase_mul Finset.univ (fun k : J => (L i k).eval t) (Finset.mem_univ j)
    have hd : (D i).eval t = ∏ k, (L i k).eval t := by simp [D, eval_prod]
    have hLj : (L i j).eval t = 1 + t * κ i j := by simp only [L, eval_add, eval_one, eval_mul, eval_X, eval_C]
    have hLj0 : 1+t*κ i j ≠ 0 := by
      intro z
      apply ht
      rw [hd, ← hj, hLj, z, mul_zero]
    rw [hd, ← hj, hLj]
    rw [mul_comm (∏ k ∈ Finset.univ.erase j, (L i k).eval t) (1+t*κ i j), ← mul_assoc,
      div_mul_cancel₀ _ hLj0]
  let det (i j : I) := N i * D j - N j * D i
  by_cases same : ∀ i, det i i₀ = 0
  · refine ⟨i₀, fun i => ⟨1, 1, 0, one_ne_zero, ?_⟩⟩
    filter_upwards [val i, val i₀, near i, near i₀] with t hi h₀ di d₀
    have eq := congrArg (fun Q : ℝ[X] => Q.eval t) (same i)
    simp [det] at eq
    have he : (N i).eval t / (D i).eval t = (N i₀).eval t / (D i₀).eval t :=
      (div_eq_div_iff di d₀).2 (sub_eq_zero.mp eq)
    simp [hi, h₀, he]
  · push Not at same
    obtain ⟨i₁, hne⟩ := same
    refine ⟨i₁, fun i => ⟨det i₁ i₀ * D i, det i₁ i * D i₀, det i i₀ * D i₁,
      mul_ne_zero hne (nz i), ?_⟩⟩
    filter_upwards [val i, val i₀, val i₁, near i, near i₀, near i₁] with t hi h₀ h₁ di d₀ d₁
    rw [hi, h₀, h₁]
    simp only [det, eval_mul, eval_sub]
    field_simp [di, d₀, d₁]
    ring

end NormalPolynomials
section ExponentialIndependence
open Polynomial
open scoped Polynomial

private lemma poly_times_decaying_exp (p : ℝ[X]) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => p.eval t / Real.exp (a*t)) atTop (𝓝 0) := by
  have h := (p.comp (C a⁻¹ * X)).tendsto_div_exp_atTop.comp
    (tendsto_id.const_mul_atTop ha)
  simpa [Function.comp_def,eval_comp,← mul_assoc,ha.ne'] using h

private lemma poly_zero_of_limit (p : ℝ[X]) (h : Tendsto (fun x : ℝ => p.eval x) atTop (𝓝 0)) :
    p = 0 := by
  by_cases hd : 0 < p.natDegree
  · apply False.elim
    exact not_tendsto_atTop_of_tendsto_nhds h.norm (p.tendsto_norm_atTop
      (natDegree_pos_iff_degree_pos.mp hd) (z := id) (by simpa using (tendsto_abs_atTop_atTop (G := ℝ))))
  · have hp := eq_C_of_natDegree_le_zero (le_of_not_gt hd)
    rw [hp] at h ⊢
    simp only [eval_C] at h
    rw [tendsto_nhds_unique tendsto_const_nhds h, C_0]

/-- N(d). DERIVED mathematics: exponential functions with distinct real
exponents are linearly independent over polynomials on every open interval.
Clearing denominators gives independence over rational functions. -/
theorem independent_exp_polynomial (S : Finset ℝ) (P : ℝ → ℝ[X]) (I : Set ℝ)
    (ho : IsOpen I) (hne : I.Nonempty)
    (hI : ∀ t ∈ I, ∑ a ∈ S, (P a).eval t * Real.exp (a*t) = 0) :
    ∀ a ∈ S, P a = 0 := by
  classical
  let g := fun t : ℝ => ∑ a ∈ S, (P a).eval t * Real.exp (a*t)
  have hg : AnalyticOnNhd ℝ g univ := by
    intro z hz
    exact S.analyticAt_fun_sum fun a _ => ((AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (P a)) z trivial).mul
      (by fun_prop)
  obtain ⟨z,hz⟩ := hne
  have h0 := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z)
    (Filter.mem_of_superset (ho.mem_nhds hz) hI)
  intro a ha
  by_contra hpa
  let T := S.filter (fun t => P t ≠ 0)
  have hn : T.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha,hpa⟩⟩
  let m := T.max' hn
  have hm : m ∈ T := T.max'_mem hn
  have zeroSum (x : ℝ) : ∑ i ∈ T, (P i).eval x * Real.exp (i*x) = 0 := by
    rw [show (∑ i ∈ T, (P i).eval x * Real.exp (i*x)) = g x from
      Finset.sum_filter_of_ne fun i _ hi hpi => by simp [hpi] at hi]
    exact h0 trivial
  let term := fun i (x : ℝ) => (P i).eval x / Real.exp ((m-i)*x)
  have normed (x : ℝ) : ∑ i ∈ T.erase m, term i x + (P m).eval x = 0 := by
    have ht (i : ℝ) : term i x = ((P i).eval x * Real.exp (i*x)) / Real.exp (m*x) := by
      simp [term, sub_mul, Real.exp_sub]; field_simp
    have ha' := congrArg (fun y => y / Real.exp (m*x)) (zeroSum x)
    have he := T.sum_erase_add (fun i => term i x) hm
    rw [show term m x = (P m).eval x by simp [term]] at he
    rw [he, Finset.sum_congr rfl (fun i _ => ht i), ← Finset.sum_div]
    simpa using ha'
  have hL : Tendsto (fun x : ℝ => ∑ i ∈ T.erase m, term i x) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum (T.erase m) (fun i hi => poly_times_decaying_exp (P i)
      (sub_pos.mpr (T.lt_max'_of_mem_erase_max' hn hi))))
  have hpm : P m = 0 := poly_zero_of_limit _ (by
    have := hL.neg
    simpa only [neg_zero] using this.congr (fun x => by linarith only [normed x]))
  exact (Finset.mem_filter.mp hm).2 hpm

/-- N(d). DERIVED. On a nonempty open set a polynomial coefficient on an
exponent absent from the other side is zero. This compares two expansions
without assuming their supports agree. -/
theorem exponential_support (A B : Finset ℝ) (P Q : ℝ → ℝ[X]) (I : Set ℝ)
    (ho : IsOpen I) (hn : I.Nonempty)
    (eq : ∀ t ∈ I, ∑ a ∈ A, (P a).eval t * Real.exp (a*t) =
                   ∑ b ∈ B, (Q b).eval t * Real.exp (b*t)) :
    ∀ a ∈ A, P a ≠ 0 → a ∈ B := by
  classical
  let W (s : Finset ℝ) (p : ℝ → ℝ[X]) (a : ℝ) := if a ∈ s then p a else 0
  have extend (s t : Finset ℝ) (hs : s ⊆ t) (p : ℝ → ℝ[X]) (x : ℝ) :
      ∑ a ∈ t, (W s p a).eval x * Real.exp (a*x) =
      ∑ a ∈ s, (p a).eval x * Real.exp (a*x) := by
    rw [← Finset.sum_subset hs (fun i _ hi => by simp [W,hi])]
    exact Finset.sum_congr rfl fun i hi => by simp [W,hi]
  have h := independent_exp_polynomial (A ∪ B) (fun a => W A P a - W B Q a) I ho hn (by
    intro t ht
    simp only [eval_sub,sub_mul,Finset.sum_sub_distrib]
    rw [extend _ _ Finset.subset_union_left,extend _ _ Finset.subset_union_right,eq t ht,sub_self])
  intro a ha hP
  by_contra hab
  simpa [W,ha,hab,hP] using h a (Finset.mem_union_left _ ha)

/-- N(d). DERIVED. Clearing a nonzero common polynomial denominator leaves
every exponent of a positive exponential sum in the fixed finite exponent
set on the right. Equal exponents are represented by their summed weight. -/
theorem positive_exponents_in_finite_set (A B : Finset ℝ) (c : ℝ → ℝ)
    (hpos : ∀ a ∈ A, 0 < c a) (p : ℝ[X]) (hp : p ≠ 0) (Q : ℝ → ℝ[X]) (I : Set ℝ)
    (ho : IsOpen I) (hn : I.Nonempty)
    (eq : ∀ t ∈ I, p.eval t * (∑ a ∈ A, c a * Real.exp (a*t)) =
      ∑ b ∈ B, (Q b).eval t * Real.exp (b*t)) : A ⊆ B := by
  intro a ha
  apply exponential_support A B (fun a => p * C (c a)) Q I ho hn _ a ha
    (mul_ne_zero hp (C_ne_zero.mpr (hpos a ha).ne'))
  intro t ht
  simpa only [Finset.mul_sum,eval_mul,eval_C,mul_assoc] using eq t ht

end ExponentialIndependence

section GroupExponents
variable {ι : Type*} [Fintype ι]

/-- N(d). DERIVED grouping for the line restrictions of a positive
exponential source. Coincident directional exponents add positive weights. -/
theorem group_positive_exponents (r c : ι → ℝ) (hc : ∀ i, 0 < c i) :
    ∃ w : ℝ → ℝ, (∀ t ∈ Finset.univ.image r, 0 < w t) ∧ (∀ t ∉ Finset.univ.image r, w t = 0) ∧
      ∀ x : ℝ, ∑ i, c i * Real.exp (r i*x) =
        ∑ t ∈ Finset.univ.image r, w t * Real.exp (t*x) := by
  classical
  let w := fun t => ∑ i, if r i = t then c i else 0
  refine ⟨w,?_,?_,?_⟩
  · intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.sum_pos' (fun j _ => by split_ifs <;> simp_all [le_of_lt]) ⟨i,by simp [hc]⟩
  · intro t ht
    simpa [w] using (Finset.sum_eq_zero fun i _ => ite_eq_right (show r i ≠ t from fun he => ht (he ▸ Finset.mem_image_of_mem r (Finset.mem_univ i))))
  · intro x
    simp only [w,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp [ite_mul,Finset.mem_image_of_mem r (Finset.mem_univ i)]
end GroupExponents


/-- N. DERIVED in Lean. CHECK3 §6 gives the written
derivation. hU,hne,hd,hG,hc,ha are mathematical data for this source class.
The Poisson normalization and the physical use of the given density remain
conditional as in FlatSystem. The exclusion requires its alignment equation. -/
theorem no_flatSystem_expSource
    (hd : 2 ≤ Module.finrank ℝ E) (G : ℝ) (hG : G ≠ 0)
    (U : Set E) (hU : IsOpen U) (hne : U.Nonempty)
    (a : ι → E) (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (ha : Submodule.span ℝ (range a) = ⊤) :
    ¬ ∃ ψ φ, FlatSystem G U (expSource a c) ψ φ := by
  classical
  rintro ⟨ψ, φ, hsys⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nonempty ι := by
    by_contra h
    have : IsEmpty ι := not_nonempty_iff.mp h
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have := expSource_strict_midpoint a c hc ha 0 v hv
    simp [expSource] at this
  have hρ (x : E) : 0 < expSource a c x := Finset.sum_pos
    (fun i _ => mul_pos (hc i) (Real.exp_pos _)) Finset.univ_nonempty
  obtain ⟨x, r, hr, hsub, hreg⟩ := flatSystem_regular_positive_patch hG hU hne
    (fun y _ => (hρ y).ne') hsys
  let D := Metric.ball x r
  have hD : IsOpen D := Metric.isOpen_ball
  have hrestricted : FlatSystem G D (expSource a c) ψ φ :=
    ⟨hsys.1.mono hsub, hsys.2.1.mono hsub, fun y hy => hsys.2.2 y (hsub hy)⟩
  obtain ⟨s, hs, hunit⟩ := flatSystem_unit_coordinate hD (convex_ball x r)
    (fun y hy => (hreg y hy).1) hrestricted
  have hxD : x ∈ D := Metric.mem_ball_self hr
  obtain ⟨V, f, hV, hxV, hVD, hf, hfactor⟩ := local_factor_of_level_tangents hD hxD hs
    hrestricted.1 (hunit x hxD).1 (fun y hy => (hunit y hy).2.1)
  let n := gradient s
  have hsV := hs.mono hVD
  have huV (y : E) (hy : y ∈ V) := (hunit y (hVD hy)).1
  let P := {p ∈ V | s p = s x}
  let offset := fun z => (z, s x - s z)
  have hoffset : Tendsto offset (𝓝 x) (𝓝 (x,0)) := by
    have hc : ContinuousAt offset x := continuousAt_id.prodMk (continuousAt_const.sub
      (hsV.contDiffAt (hV.mem_nhds hxV)).continuousAt)
    simpa [offset] using hc.tendsto
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ V ∧ ∃ p ∈ P, n z = n p := by
    filter_upwards [hV.eventually_mem hxV, hoffset (unit_coordinate_normal_tube hV hsV huV hxV)] with z hz h
    let p := z + (s x - s z) • n z
    change p ∈ V ∧ n p = n z ∧ s p = s z + (s x - s z) at h
    exact ⟨hz, p, ⟨h.1, by rw [h.2.2]; ring⟩, h.2.1.symm⟩
  obtain ⟨r', hr', hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hV' : Metric.ball x r' ⊆ V := fun z hz => (hball hz).1
  have hcover (z : E) (hz : z ∈ Metric.ball x r') := (hball hz).2
  have hshape (p : E) (hp : p ∈ P) : ∃ κ : Fin (Module.finrank ℝ E) → ℝ, ∀ᶠ t : ℝ in 𝓝 0,
        -(4*Real.pi*G*expSource a c (p + t • n p)) =
        deriv (deriv f) (s x + t) + deriv f (s x + t) * ∑ j, κ j / (1 + t*κ j) := by
    obtain ⟨b, κ, _, hκ⟩ := laplacian_along_normal_offset p (hsV.contDiffAt (hV.mem_nhds hp.1))
    refine ⟨κ, ?_⟩
    have htr := unit_coordinate_normal_tube hV hsV huV hp.1
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at htr
    obtain ⟨A, hA, I, hI, htr⟩ := htr
    have hfp : ContDiffAt ℝ 2 f (s p) := hp.2 ▸ hf
    have hfnear : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 2 f (s p+t) := by
      have htt : Tendsto (fun t : ℝ => s p+t) (𝓝 0) (𝓝 (s p)) := by
        simpa using (continuous_const_add (s p)).tendsto 0
      exact htt (hfp.eventually (by norm_num))
    filter_upwards [hI, hfnear] with t ht hft
    let y := p+t • n p
    have hloc := htr hA.self_of_nhds ht
    have hy : y ∈ V := hloc.1
    have hsy : s y = s p+t := hloc.2.2
    have hpersist : (fun q => gradient s (q+t • gradient s q)) =ᶠ[𝓝 p] gradient s :=
      hA.mono fun q hq => (htr hq ht).2.1
    have hLap := (hκ t (hsV.contDiffAt (hV.mem_nhds hy)) hpersist).2.2
    have hw : ψ =ᶠ[𝓝 y] f ∘ s := (hV.eventually_mem hy).mono fun q hq => hfactor hq
    have hΔψ := (InnerProductSpace.laplacian_congr_nhds hw).self_of_nhds
    rw [(hrestricted.2.2 y (hVD hy)).1] at hΔψ
    have hcomp : Laplacian.laplacian (f ∘ s) y =
        deriv (deriv f) (s y) + deriv f (s y) * Laplacian.laplacian s y := by
      have hfy : ContDiffAt ℝ 2 f (s y) := hsy ▸ hft
      simpa only [huV y hy, one_pow, mul_one] using laplacian_scalar_composition
        (hsV.contDiffAt (hV.mem_nhds hy)) hfy
    rw [hcomp, hLap, hsy, hp.2] at hΔψ
    exact hΔψ
  have exponents : ∃ H : Finset ℝ, ∀ p ∈ P, ∀ i, inner ℝ (a i) (n p) ∈ H := by
    let g (q : P) (t : ℝ) := expSource a c ((q:E) + t • n q)
    let K := -(4*Real.pi*G)
    have hK : K ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) Real.pi_ne_zero) hG)
    choose κ hk using fun q : P => hshape q q.2
    let A := fun t => deriv (deriv f) (s x+t) / K
    let B := fun t => deriv f (s x+t) / K
    have hsplit (q : P) : g q =ᶠ[𝓝 0] fun t =>
        A t + B t * ∑ j, κ q j / (1+t*κ q j) := by
      filter_upwards [hk q] with t ht
      have he : K * g q t = deriv (deriv f) (s x+t) + deriv f (s x+t) * ∑ j, κ q j / (1+t*κ q j) := by simpa only [K, g, neg_mul] using ht
      dsimp only [A,B]
      field_simp [hK]
      linear_combination he
    let p₀ : P := ⟨x, hxV, rfl⟩
    obtain ⟨p₁, htwo⟩ := normal_restrictions_two_generators p₀ κ g A B hsplit
    let rates (q : P) := fun i => inner ℝ (a i) (n q)
    let S (q : P) := Finset.univ.image (rates q)
    let w (q : P) := fun i => c i * Real.exp (inner ℝ (a i) (q:E))
    choose W hpos hzero hsum using fun q : P => group_positive_exponents (rates q) (w q)
      (fun i => mul_pos (hc i) (Real.exp_pos _))
    have gsum (q : P) (t : ℝ) : g q t = ∑ b' ∈ S q, W q b' * Real.exp (b'*t) := by
      rw [← hsum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [inner_add_right, real_inner_smul_right, Real.exp_add, w, rates]
      ring_nf
    let H := S p₀ ∪ S p₁
    have pad (q : P) (hsubq : S q ⊆ H) (t : ℝ) :
        g q t = ∑ b' ∈ H, W q b' * Real.exp (b'*t) :=
      (gsum q t).trans (Finset.sum_subset hsubq (fun j _ hj => by rw [hzero q j hj, zero_mul]))
    refine ⟨H, ?_⟩
    intro p hp i
    let q : P := ⟨p,hp⟩
    obtain ⟨m,m₀,m₁,hm,heq⟩ := htwo q
    obtain ⟨d, hd', he⟩ := Metric.mem_nhds_iff.mp heq
    let Q := fun b => m₀ * Polynomial.C (W p₀ b) + m₁ * Polynomial.C (W p₁ b)
    apply positive_exponents_in_finite_set (S q) H (W q) (hpos q) m hm Q (Metric.ball 0 d)
      Metric.isOpen_ball ⟨0,Metric.mem_ball_self hd'⟩ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)
    intro t ht
    rw [← gsum, he ht, pad p₀ Finset.subset_union_left, pad p₁ Finset.subset_union_right]
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

  obtain ⟨H, hH⟩ := exponents
  have hsmall := hV'.trans hVD
  apply finite_normal_projections_exclude hd G hG Metric.isOpen_ball (convex_ball x r').isPreconnected
    ⟨x, Metric.mem_ball_self hr'⟩ a c hc ha s ψ f (hs.mono hsmall)
    (fun y hy => (hunit y (hsmall hy)).1) (hfactor.mono hV')
    (fun y hy => (hrestricted.2.2 y (hsmall hy)).1)
  intro i
  apply H.finite_toSet.subset
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨p, hp, hn⟩ := hcover z hz
  change inner ℝ (a i) (n z) ∈ H
  rw [hn]
  exact hH p hp i

/-- Mathematical member of the excluded source class. Positive basis weights and
all dimensions allowed by hd. The preceding theorem gives its exclusion. -/
example (hd : 2 ≤ Module.finrank ℝ E) (G : ℝ) (hG : G ≠ 0)
    (U : Set E) (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ ∃ ψ φ, FlatSystem G U
      (expSource (stdOrthonormalBasis ℝ E) (fun _ => 1)) ψ φ :=
  no_flatSystem_expSource hd G hG U hU hne _ _ (fun _ => zero_lt_one)
    (by simpa using (stdOrthonormalBasis ℝ E).toBasis.span_eq)

end ExponentialSources

/-- N, tube construction. EXPLANATION: U,s,ρ are data with hU,hs regular,
hu the unit normal, hΔ the Laplacian of s, and hA positive remaining height.
DERIVED for every such coordinate in every finite dimension. Identifying
this chosen continuum source with N_T is UNTRACED (NU-8). -/
theorem flat_tube_from_distance {U : Set E} (hU : IsOpen U) (s ρ : E → ℝ)
    (G A : ℝ) (hs : ContDiffOn ℝ 2 s U) (hu : ∀ x ∈ U, ‖gradient s x‖ = 1)
    (hΔ : ∀ x ∈ U, Laplacian.laplacian s x = 4*Real.pi*G*ρ x)
    (hA : ∀ x ∈ U, s x < A) :
    let ψ := fun x => A - s x
    let φ := fun x => -(2/3:ℝ) * (ψ x * Real.sqrt (2*ψ x))
    FlatSystem G U ρ ψ φ ∧ (∀ x ∈ U, gradient φ x = Real.sqrt (2*ψ x) • gradient s x) ∧
      (∀ (C : ℝ), C ≠ 0 → ∀ x ∈ U, share C Euclidean (gradient φ x) = 0 ↔ s x = A-C^2/2) ∧
      ∀ C ε : ℝ, C ≠ 0 → s '' U = Ioo 0 ε →
        ((∃ x ∈ U, share C Euclidean (gradient φ x) = 0) ↔ C^2/2 < A ∧ A < C^2/2+ε) := by
  intro ψ φ
  have hp : ContDiffOn ℝ 2 ψ U := contDiffOn_const.sub hs
  have hq (x) (hx : x ∈ U) : 0 < 2*ψ x := mul_pos (by norm_num) (sub_pos.mpr (hA x hx))
  have hφ : ContDiffOn ℝ 2 φ U := contDiffOn_const.mul
    (hp.mul ((contDiffOn_const.mul hp).sqrt (fun x hx => (hq x hx).ne')))
  have dp (x) (hx : x ∈ U) : fderiv ℝ ψ x = -fderiv ℝ s x := by
    have ds := ((hs.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    simpa using (ds.const_sub A).fderiv
  have dv (x) (hx : x ∈ U) : fderiv ℝ φ x = -Real.sqrt (2*ψ x) • fderiv ℝ ψ x := by
    have d := ((hp.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    have e := ((d.mul ((d.const_mul 2).sqrt (hq x hx).ne')).const_mul (-(2/3:ℝ))).fderiv
    ext u
    rw [show fderiv ℝ φ x = _ from e]
    simp only [smul_apply, add_apply, smul_eq_mul]
    have hsq := Real.sq_sqrt (hq x hx).le
    have hn := (Real.sqrt_pos.2 (hq x hx)).ne'
    field_simp [hn]
    linear_combination (fderiv ℝ ψ x u) * hsq
  have vel (x) (hx : x ∈ U) : gradient φ x = Real.sqrt (2 * ψ x) • gradient s x := by
    simp [gradient, dv x hx, dp x hx]
  have energy (x) (hx : x ∈ U) : ‖gradient φ x‖^2 = 2*ψ x := by
    rw [vel x hx, norm_smul, hu x hx, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hq x hx).le]
  have level (C : ℝ) (hC : C ≠ 0) (x : E) (hx : x ∈ U) :
      share C Euclidean (gradient φ x) = 0 ↔ s x = A-C^2/2 := by
    change 1 - inner ℝ (gradient φ x) (gradient φ x) / C^2 = 0 ↔ _
    rw [real_inner_self_eq_norm_sq, energy x hx]
    dsimp [ψ]
    field_simp [hC]
    constructor <;> intro h <;> linarith
  refine ⟨⟨hp, hφ, fun x hx => ⟨?_, energy x hx, ?_⟩⟩, vel, level, ?_⟩
  · have lap := (contDiffAt_const (c := A)).laplacian_sub (hs.contDiffAt (hU.mem_nhds hx))
    simpa [ψ, Pi.sub_def, hΔ x hx] using lap
  · intro u v
    rw [dv x hx]
    simp only [smul_apply, smul_eq_mul]
    ring
  · intro C ε hC hi
    constructor
    · rintro ⟨x, hx, hF⟩
      have hin : s x ∈ Ioo 0 ε := hi ▸ mem_image_of_mem s hx
      rw [(level C hC x hx).mp hF] at hin
      exact ⟨by linarith [hin.1], by linarith [hin.2]⟩
    · rintro ⟨hlo, hhi⟩
      have hin : A-C^2/2 ∈ Ioo 0 ε := ⟨by linarith, by linarith⟩
      rw [← hi] at hin
      obtain ⟨x, hx, he⟩ := hin
      exact ⟨x, hx, (level C hC x hx).mpr he⟩

/-- Membership of the tube construction for every affine distance coordinate.
The source is zero on this member. -/
example (u : E) (hu : ‖u‖ = 1) (A G : ℝ) :
    let s := ((InnerProductSpace.toDual ℝ E) u : E →L[ℝ] ℝ)
    ∃ φ, FlatSystem G {x | s x < A} (fun _ => 0) (fun x => A-s x) φ := by
  intro s
  have gn (x : E) : gradient s x = u := by simp [gradient, s]
  refine ⟨_, (flat_tube_from_distance (isOpen_lt s.continuous continuous_const) s (fun _ => 0)
    G A s.contDiff.contDiffOn (fun x _ => (gn x).symm ▸ hu) (fun x _ => ?_) (fun _ hx => hx)).1⟩
  have hf : fderiv ℝ (fun x => s x) = fun _ => s := funext fun x => s.fderiv
  simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, hf, iteratedFDeriv_two_apply]

/-- P. On the open patch hU the C² distance coordinate hs has unit gradient
hu. DERIVED by differentiating its squared norm and interchanging the
directions in its second derivative. These are mathematical tube hypotheses.
The second conjunct is `unit_coordinate_normal_lines` (first conjunct), same hypotheses (G2); this statement adds the differentiability of ∇s. -/
theorem unit_normal_derivative {U : Set E} (hU : IsOpen U) {s : E → ℝ}
    (hs : ContDiffOn ℝ 2 s U) (hu : ∀ x ∈ U, ‖gradient s x‖ = 1) {x : E} (hx : x ∈ U) :
    DifferentiableAt ℝ (gradient s) x ∧ fderiv ℝ (gradient s) x (gradient s x) = 0 := by
  let R := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  have h := hs.contDiffAt (hU.mem_nhds hx)
  have hd := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have dn : HasFDerivAt (gradient s)
      (R.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ s) x)) x :=
    R.toContinuousLinearMap.hasFDerivAt.comp x hd.hasFDerivAt
  have eq1 : (fun y => ‖gradient s y‖^2) =ᶠ[𝓝 x] fun _ => (1:ℝ) :=
    (hU.eventually_mem hx).mono fun y hy => by simp [hu y hy]
  have eq0 := dn.norm_sq.fderiv.symm.trans (eq1.fderiv_eq.trans (hasFDerivAt_const (1:ℝ) x).fderiv)
  refine ⟨dn.differentiableAt, ?_⟩
  apply (InnerProductSpace.toDual ℝ E).injective
  ext u
  have dz := DFunLike.congr_fun eq0 u
  simp only [smul_apply, Nat.cast_ofNat, nsmul_eq_mul,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply] at dz
  rw [dn.fderiv]
  simp only [ContinuousLinearMap.comp_apply, map_zero, zero_apply]
  change ((InnerProductSpace.toDual ℝ E) ((InnerProductSpace.toDual ℝ E).symm _)) u = 0
  rw [LinearIsometryEquiv.apply_symm_apply]
  rw [(h.isSymmSndFDerivAt (by norm_num)).eq]
  have hu' : inner ℝ (R (fderiv ℝ (fderiv ℝ s) x u)) (gradient s x) =
      fderiv ℝ (fderiv ℝ s) x u (gradient s x) := by
    change ((InnerProductSpace.toDual ℝ E) ((InnerProductSpace.toDual ℝ E).symm _)) _ = _
    simp
  rw [← hu', real_inner_comm]
  exact (mul_eq_zero.mp dz).resolve_left (by norm_num)

/-- P. DERIVED on any connected open time interval hI,hconn. On an arbitrary
trajectory hγ in the regular tube hU,hs,hu, λ is its signed normal speed,
including either sign of the flat velocity. The coordinate s itself gives
the displacement along the same straight line for every such speed. -/
theorem normal_trajectory_is_line {U : Set E} (hU : IsOpen U) {s : E → ℝ}
    (hs : ContDiffOn ℝ 2 s U) (hu : ∀ x ∈ U, ‖gradient s x‖ = 1)
    {I : Set ℝ} (hI : IsOpen I) (hconn : IsPreconnected I) (γ : ℝ → E) (speed : ℝ → ℝ)
    (him : MapsTo γ I U) (hγ : ∀ t ∈ I, HasDerivAt γ (speed t • gradient s (γ t)) t)
    {a : ℝ} (ha : a ∈ I) : ∀ t ∈ I, HasDerivAt (s ∘ γ) (speed t) t ∧
      gradient s (γ t) = gradient s (γ a) ∧
      γ t = γ a + (s (γ t) - s (γ a)) • gradient s (γ a) := by
  let v := gradient s (γ a)
  have dv (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun t => gradient s (γ t)) 0 t := by
    obtain ⟨hd, hz⟩ := unit_normal_derivative hU hs hu (him ht)
    simpa only [map_smul, hz, smul_zero, Function.comp_def] using
      hd.hasFDerivAt.comp_hasDerivAt t (hγ t ht)
  have veq : EqOn (fun t => gradient s (γ t)) (fun _ => v) I :=
    hI.eqOn_of_deriv_eq hconn (fun t ht => (dv t ht).differentiableAt.differentiableWithinAt)
      (differentiableOn_const _) (fun t ht => by rw [(dv t ht).deriv]; simp) ha rfl
  have ds (t) (ht : t ∈ I) : HasDerivAt (s ∘ γ) (speed t) t := by
    have d := (hs.contDiffAt (hU.mem_nhds (him ht))).differentiableAt (by norm_num)
    simpa only [map_smul, d.hasGradientAt.fderiv_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu _ (him ht), one_pow, smul_eq_mul, mul_one] using d.hasFDerivAt.comp_hasDerivAt t (hγ t ht)
  have line (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun q => γ a + (s (γ q) - s (γ a)) • v) (speed t • v) t :=
    (((ds t ht).sub_const _).smul_const v).const_add _
  have ceq : EqOn γ (fun t => γ a + (s (γ t) - s (γ a)) • v) I :=
    hI.eqOn_of_deriv_eq hconn (fun t ht => (hγ t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (line t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hγ t ht).deriv, (line t ht).deriv]; exact congrArg (speed t • ·) (veq ht)) ha (by simp)
  exact fun t ht => ⟨ds t ht, veq ht, ceq ht⟩

/-- Membership of the normal-trajectory class for every affine level,
unit normal, starting place and differentiable time parameter. -/
example (u p : E) (hu : ‖u‖ = 1) (f : ℝ → ℝ) (hf : Differentiable ℝ f) (a t : ℝ) :
    let s := ((InnerProductSpace.toDual ℝ E) u : E →L[ℝ] ℝ)
    let γ := fun q => p + f q • u
    γ t = γ a + (s (γ t) - s (γ a)) • u := by
  intro s γ
  have gn (x : E) : gradient s x = u := by simp [gradient, s]
  have hγ (q : ℝ) : HasDerivAt γ (deriv f q • gradient s (γ q)) q := by
    rw [gn]; exact ((hf q).hasDerivAt.smul_const u).const_add p
  have h := normal_trajectory_is_line isOpen_univ s.contDiff.contDiffOn
    (fun x _ => (gn x).symm ▸ hu) isOpen_univ isPreconnected_univ γ (deriv f)
    (mapsTo_univ _ _) (fun q _ => hγ q) (mem_univ a) t (mem_univ t)
  simpa only [gn] using h.2.2

/-- P. DERIVED for distinct nearest places hp,hq of K at x, independently
of the differential of either normal chart. The squared distance to K is
bounded above by each squared distance to a member of K, with equality at x.
At a differentiable point those touching functions must have the same
derivative. This also covers meetings at which each branch is regular. -/
theorem distance_not_differentiable_at_two_nearest {K : Set E} {x p q : E}
    (hp : p ∈ K) (hq : q ∈ K) (hpq : p ≠ q)
    (ep : Metric.infDist x K = dist x p) (eq : Metric.infDist x K = dist x q) :
    ¬ DifferentiableAt ℝ (fun y => Metric.infDist y K) x := by
  intro hd
  let f := fun y => (Metric.infDist y K)^2
  have df : DifferentiableAt ℝ f x := hd.pow 2
  have touch (w : E) (hw : w ∈ K) (he : Metric.infDist x K = dist x w) :
      (2:ℕ) • innerSL ℝ (x-w) = fderiv ℝ f x := by
    let g := fun y => ‖y-w‖^2 - f y
    have hm : IsLocalMin g x := Filter.Eventually.of_forall fun y => by
      have hle := Metric.infDist_le_dist_of_mem (x := y) hw
      have hn := Metric.infDist_nonneg (x := y) (s := K)
      change ‖x-w‖^2 - (Metric.infDist x K)^2 ≤ ‖y-w‖^2 - (Metric.infDist y K)^2
      rw [he, ← dist_eq_norm, ← dist_eq_norm]
      nlinarith [sq_le_sq' (by linarith : -(dist y w) ≤ Metric.infDist y K) hle]
    have dg := (((hasFDerivAt_id x).sub_const w).norm_sq.sub df.hasFDerivAt).fderiv
    have hzero : fderiv ℝ g x = 0 := hm.fderiv_eq_zero
    exact sub_eq_zero.mp (by simpa using dg.symm.trans hzero)
  have h := (touch p hp ep).trans (touch q hq eq).symm
  have ht (v : E) : inner ℝ (x-p) v = inner ℝ (x-q) v := by
    have hv := DFunLike.congr_fun h v
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply] at hv
    linarith
  have hs : x-p = x-q := (InnerProductSpace.toDual ℝ E).injective
    (ContinuousLinearMap.ext (fun v => ht v))
  exact hpq (sub_right_injective hs)

/-- Membership of the multiple-nearest-place class. Each individual distance
is smooth at the midpoint of two distinct places. -/
example (p q : E) (h : p ≠ q) :
    ¬ DifferentiableAt ℝ (fun y => Metric.infDist y ({p,q}:Set E)) (midpoint ℝ p q) := by
  let x := midpoint ℝ p q
  have ed : dist x p = dist x q := by simp [x, dist_midpoint_left, dist_midpoint_right]
  have hp : p ∈ ({p,q}:Set E) := by simp
  have hq : q ∈ ({p,q}:Set E) := by simp
  have near : Metric.infDist x ({p,q}:Set E) = dist x p := by
    apply le_antisymm (Metric.infDist_le_dist_of_mem hp)
    apply (Metric.le_infDist ⟨p,hp⟩).mpr
    intro y hy
    rcases (by simpa using hy : y = p ∨ y = q) with rfl | rfl
    · exact le_rfl
    · exact ed.le
  exact distance_not_differentiable_at_two_nearest hp hq h near (near.trans ed)

/-- Mathematical member of N's tube class. A sphere of arbitrary centre and
positive radius has a curved exterior tube in every dimension at least two.
The source, regular zero and its place follow from the squared-distance
derivatives and the stated positive parameters. -/
example (z : E) (hd : 2 ≤ Module.finrank ℝ E) (R ε A C G : ℝ) (hR : 0 < R)
    (hε : ε < A) (hG : 0 < G) (hC : C ≠ 0)
    (hcross : C^2/2 < A ∧ A < C^2/2+ε) :
    let r := fun x : E => ‖x-z‖
    let s := fun x => r x - R
    let U := {x | s x ∈ Ioo 0 ε}
    let ρ := fun x => ((Module.finrank ℝ E:ℝ)-1) / (4*Real.pi*G*r x)
    ∃ φ, FlatSystem G U ρ (fun x => A-s x) φ ∧
      (∀ x ∈ U, 0 < ρ x ∧ Laplacian.laplacian s x = ((Module.finrank ℝ E:ℝ)-1)/r x) ∧
      ∃ x ∈ U, share C Euclidean (gradient φ x) = 0 ∧
        fderiv ℝ (fun y => share C Euclidean (gradient φ y)) x ≠ 0 := by
  intro r s U ρ
  let m : ℝ := Module.finrank ℝ E
  let Q := fun x : E => ‖x-z‖^2
  have dq (x : E) : fderiv ℝ Q x = (2:ℝ) • (InnerProductSpace.toDual ℝ E) (x-z) := by
    have H := (((hasFDerivAt_id x).sub_const z).norm_sq).fderiv
    rw [show fderiv ℝ Q x = _ from H]
    ext v
    simp [InnerProductSpace.toDual_apply_apply, two_smul]
  have lapQ (x : E) : Laplacian.laplacian Q x = 2*m := by
    let b := stdOrthonormalBasis ℝ E
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis Q b]
    let toCov := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
    have hess := ((toCov.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)).const_smul (2:ℝ)).fderiv
    have hh (v : E) : fderiv ℝ (fderiv ℝ Q) x v v = 2 * ‖v‖^2 := by
      rw [show fderiv ℝ Q = fun y => (2:ℝ) • (InnerProductSpace.toDual ℝ E) (y-z) from funext dq]
      rw [show fderiv ℝ (fun y => (2:ℝ) • (InnerProductSpace.toDual ℝ E) (y-z)) x = _ from (by simpa only [toCov, Pi.smul_def, Function.comp_def, id_eq, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv] using hess)]
      simp [smul_eq_mul, InnerProductSpace.toDual_apply_apply]
    simp [iteratedFDeriv_two_apply, hh, b.orthonormal.norm_eq_one, m]
    ring
  have hr (x) (hx : x ∈ U) : 0 < r x := by
    have hw : 0 < r x-R := hx.1
    linarith
  have hrc (x) (hx : x ∈ U) : ContDiffAt ℝ 2 r x :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (norm_ne_zero_iff.mp (hr x hx).ne')
  have eqsq : Q = (fun t : ℝ => t^2) ∘ r := rfl
  have grad (x) (hx : x ∈ U) : ‖gradient r x‖ = 1 := by
    have d := (hrc x hx).differentiableAt (by norm_num)
    have dr := (((hasDerivAt_id (r x)).pow 2).comp_hasFDerivAt x d.hasFDerivAt).fderiv
    have eq := (dq x).symm.trans (show fderiv ℝ Q x = _ from dr)
    have hn := congrArg norm eq
    simp only [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs] at hn
    have hx' := hr x hx
    have hv : ‖x-z‖ = r x := rfl
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, abs_mul,
      abs_of_pos hx', abs_of_pos (by norm_num : (0:ℝ)<2), hv] at hn
    rw [gradient, LinearIsometryEquiv.norm_map]
    nlinarith
  have lr (x) (hx : x ∈ U) : Laplacian.laplacian r x = (m-1)/r x := by
    have hpow : ∀ t : ℝ, deriv (fun u : ℝ => u^2) t = 2*t := by
      intro t; simp
    have hc := laplacian_scalar_composition (f := fun t : ℝ => t^2)
      (hrc x hx) (by fun_prop)
    rw [← eqsq, lapQ, funext hpow, grad x hx] at hc
    have dd : deriv (fun u : ℝ => 2*u) (r x) = 2 := by simp
    rw [dd] at hc
    apply (eq_div_iff (hr x hx).ne').mpr
    nlinarith
  have hc : Continuous s := (continuous_id.sub continuous_const).norm.sub continuous_const
  have ho : IsOpen U := isOpen_Ioo.preimage hc
  have hs : ContDiffOn ℝ 2 s U := ho.contDiffOn_iff.mpr fun {x} hx =>
    (hrc x hx).sub contDiffAt_const
  have dsub (x) (hx : x ∈ U) : fderiv ℝ s x = fderiv ℝ r x := by
    exact (((hrc x hx).differentiableAt (by norm_num)).hasFDerivAt.sub_const R).fderiv
  have unit (x) (hx : x ∈ U) : ‖gradient s x‖ = 1 := by
    simpa only [gradient, dsub x hx] using grad x hx
  have lap (x) (hx : x ∈ U) : Laplacian.laplacian s x = (m-1)/r x := by
    have h := (hrc x hx).laplacian_sub (contDiffAt_const (c := R))
    simpa [Pi.sub_def, s, lr x hx] using h
  have rhoEq (x) (hx : x ∈ U) : Laplacian.laplacian s x = 4*Real.pi*G*ρ x := by
    rw [lap x hx]
    dsimp [ρ,m]
    field_simp [hG.ne', Real.pi_ne_zero, (hr x hx).ne']
  obtain ⟨sys, _, level, _⟩ := flat_tube_from_distance ho s ρ G A hs unit rhoEq
    (fun x hx => (hx.2.trans hε))
  let φ := fun x => -(2/3:ℝ)*((A-s x)*Real.sqrt (2*(A-s x)))
  have dpos : 0 < m-1 := by apply sub_pos.mpr; dsimp [m]; exact_mod_cast (show (1:ℕ) < Module.finrank ℝ E by omega)
  refine ⟨φ, sys, fun x hx => ⟨div_pos dpos (by have := hr x hx; positivity), lap x hx⟩, ?_⟩
  let i : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let u := stdOrthonormalBasis ℝ E i
  have hu : ‖u‖ = 1 := (stdOrthonormalBasis ℝ E).orthonormal.norm_eq_one i
  let a := A-C^2/2
  let x := z + (R+a) • u
  have ha : a ∈ Ioo 0 ε := ⟨by dsimp [a]; linarith [hcross.1], by dsimp [a]; linarith [hcross.2]⟩
  have sx : s x = a := by
    simp [s,r,x,norm_smul,hu,Real.norm_eq_abs,abs_of_pos (add_pos hR ha.1)]
  have hx : x ∈ U := by change s x ∈ Ioo 0 ε; rwa [sx]
  refine ⟨x, hx, (level C hC x hx).mpr sx, ?_⟩
  have eqF : (fun y => share C Euclidean (gradient φ y)) =ᶠ[𝓝 x] fun y => 1-(2/C^2)*(A-s y) :=
    (ho.eventually_mem hx).mono fun y hy => by
      change 1 - inner ℝ _ _ / C^2 = _
      rw [real_inner_self_eq_norm_sq, (sys.2.2 y hy).2.1]; ring
  have ds := ((hs.contDiffAt (ho.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have df := (((ds.const_sub A).const_mul (2/C^2)).const_sub 1).fderiv
  intro h
  have dz : (2/C^2) • fderiv ℝ s x = 0 := by
    rw [eqF.fderiv_eq, show fderiv ℝ (fun y => 1-(2/C^2)*(A-s y)) x = _ from df] at h
    simpa using h
  have hds := (smul_eq_zero.mp dz).resolve_left (by positivity)
  have bad := unit x hx
  simp [gradient,hds] at bad

/-- N, mathematical tube construction. For two C² real coordinates with
orthonormal gradients at x, differentiate the sum of their squares. This
gives the radial gradient and the Laplacian at every positive radius. -/
theorem radius_two_coordinates {u v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (uu : ‖gradient u x‖ = 1) (vv : ‖gradient v x‖ = 1)
    (uv : inner ℝ (gradient u x) (gradient v x) = 0)
    (hp : 0 < u x ^ 2 + v x ^ 2) :
    let q := fun y => Real.sqrt (u y^2+v y^2)
    ContDiffAt ℝ 2 q x ∧ gradient q x = (q x)⁻¹ • (u x • gradient u x + v x • gradient v x) ∧
    ‖gradient q x‖ = 1 ∧ Laplacian.laplacian q x =
      (1+u x*Laplacian.laplacian u x+v x*Laplacian.laplacian v x)/q x := by
  intro q
  let g := fun y => u y^2 + v y^2
  have sq (y : E) : q y^2 = g y := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hq0 : 0 < q x := Real.sqrt_pos.2 hp
  have hq : ContDiffAt ℝ 2 q x := ((hu.pow 2).add (hv.pow 2)).sqrt hp.ne'
  have powd (f : E → ℝ) (h : ContDiffAt ℝ 2 f x) :
      fderiv ℝ (fun y => f y ^2) x = (2*f x) • fderiv ℝ f x := by
    simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Function.comp_def, Pi.pow_apply]
      using (((hasDerivAt_id (f x)).pow 2).comp_hasFDerivAt x
        (h.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have de := powd q hq
  rw [show (fun y => q y^2) = g from funext sq] at de
  have hg := (((hu.pow 2).differentiableAt (by norm_num)).hasFDerivAt.add
    ((hv.pow 2).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have dgrad : (2*q x) • gradient q x = (2*u x) • gradient u x + (2*v x) • gradient v x := by
    simp only [gradient, ← map_smul, ← map_add]
    congr 1
    rw [← de, show fderiv ℝ g x = _ from hg, powd u hu, powd v hv]
  have gradq : gradient q x = (q x)⁻¹ • (u x • gradient u x + v x • gradient v x) := by
    apply (smul_right_injective _ (show 2*q x ≠ 0 by positivity))
    change (2*q x) • gradient q x = (2*q x) • _
    rw [dgrad, smul_smul, mul_assoc, mul_inv_cancel₀ hq0.ne', mul_one, smul_add, smul_smul, smul_smul]
  have len : ‖gradient q x‖ = 1 := by
    rw [gradq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq0)]
    have sqnorm : ‖u x • gradient u x + v x • gradient v x‖ ^2 = q x^2 := by
      rw [sq, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, uv]
      simp [g, norm_smul, uu, vv, Real.norm_eq_abs, sq_abs]
    have eqn : ‖u x • gradient u x + v x • gradient v x‖ = q x := by
      nlinarith [norm_nonneg (u x • gradient u x + v x • gradient v x)]
    rw [eqn, inv_mul_cancel₀ hq0.ne']
  have lapPow (f : E → ℝ) (h : ContDiffAt ℝ 2 f x) (unit : ‖gradient f x‖ = 1) :
      Laplacian.laplacian (fun y => f y^2) x = 2 + (2*f x)*Laplacian.laplacian f x := by
    have pow' : deriv (fun t : ℝ => t^2) = fun t => 2*t := funext fun _ => by simp
    have e := laplacian_scalar_composition (f := fun t : ℝ => t^2) h (by fun_prop)
    simpa [Function.comp_def, pow', unit] using e
  refine ⟨hq, gradq, len, (eq_div_iff hq0.ne').mpr ?_⟩
  have e := lapPow q hq len
  rw [show (fun y => q y^2) = g from funext sq] at e
  have sum := (hu.pow 2).laplacian_add (hv.pow 2)
  rw [show Laplacian.laplacian g x = _ from sum, lapPow u hu uu, lapPow v hv vv] at e
  linarith

/-- N, mathematical tube member with curvature varying along a level. Any
orthonormal triple gives the outer part of a toroidal tube, times the
remaining flat directions. Radius and both points on the level are arbitrary
under the displayed inequalities. This member has axial symmetries. -/
example (b : Fin 3 → E) (hb : Orthonormal ℝ b) (R a h C G : ℝ) (hR : 0 < R)
    (hh : 0 < h) (hha : h < a) (hC : C ≠ 0) (hG : 0 < G) :
    let c := fun i : Fin 3 => (InnerProductSpace.toDual ℝ E) (b i)
    let r := fun x => Real.sqrt ((c 0 x)^2+(c 1 x)^2)
    let q := fun x => Real.sqrt ((r x-R)^2+(c 2 x)^2)
    let A := a + C^2/2
    let U := {x | R < r x ∧ q x < A}
    let ρ := fun x => (1+(r x-R)/r x)/(q x*(4*Real.pi*G))
    ∃ φ, FlatSystem G U ρ (fun x => A-q x) φ ∧ (∀ x ∈ U, 0 < ρ x) ∧
      ∃ p ∈ U, ∃ w ∈ U, q p = a ∧ q w = a ∧ ρ w < ρ p ∧
        share C Euclidean (gradient φ p) = 0 ∧ share C Euclidean (gradient φ w) = 0 := by
  intro c r q A U ρ
  have gn (i : Fin 3) (x : E) : gradient (c i) x = b i := by simp [gradient, c]
  have lc (i : Fin 3) (x : E) : Laplacian.laplacian (fun y => c i y) x = 0 := by
    have hd : fderiv ℝ (fun x => c i x) = fun _ => c i := funext fun _ => (c i).fderiv
    simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      iteratedFDeriv_two_apply, hd]
  have ip (i j : Fin 3) : inner ℝ (b i) (b j) = if i=j then 1 else 0 :=
    orthonormal_iff_ite.mp hb i j
  have rc : Continuous r := by dsimp [r]; fun_prop
  have qc : Continuous q := ((rc.sub continuous_const).pow 2 |>.add ((c 2).continuous.pow 2)).sqrt
  have ho : IsOpen U := (isOpen_lt continuous_const rc).inter (isOpen_lt qc continuous_const)
  have geom (x : E) (hx : x ∈ U) : ContDiffAt ℝ 2 q x ∧ ‖gradient q x‖ = 1 ∧
      Laplacian.laplacian q x = (1+(r x-R)/r x)/q x ∧ 0 < q x := by
    have rx : 0 < r x := hR.trans hx.1
    have rr := radius_two_coordinates (u := c 0) (v := c 1) (x := x)
      (c 0).contDiff.contDiffAt (c 1).contDiff.contDiffAt
      (by rw [gn]; exact hb.norm_eq_one 0) (by rw [gn]; exact hb.norm_eq_one 1)
      (by simp [gn,ip]) (Real.sqrt_pos.mp rx)
    have smooth : ContDiffAt ℝ 2 r x := rr.1
    have reg : ContDiffAt ℝ 2 (fun x => r x-R) x := rr.1.sub contDiffAt_const
    have dg : gradient (fun x => r x-R) x = gradient r x := by
      simp only [gradient, ((smooth.differentiableAt (by norm_num)).hasFDerivAt.sub_const R).fderiv]
    have orth : inner ℝ (gradient r x) (b 2) = 0 := by
      rw [show gradient r x = _ from rr.2.1]
      simp [real_inner_smul_left, inner_add_left, gn, ip]
    have rx' : 0 < r x-R := sub_pos.mpr hx.1
    have qq := radius_two_coordinates (u := fun y => r y-R) (v := c 2) reg
      (c 2).contDiff.contDiffAt (dg ▸ rr.2.2.1) (by rw [gn]; exact hb.norm_eq_one 2)
      (by rwa [dg, gn]) (show 0 < (r x-R)^2+(c 2 x)^2 by positivity)
    have lr : Laplacian.laplacian r x = 1/r x := by simpa [r,lc] using rr.2.2.2
    have lsub := smooth.laplacian_sub (contDiffAt_const (c := R))
    refine ⟨qq.1,qq.2.2.1,?_,Real.sqrt_pos.2 (by positivity)⟩
    rw [show Laplacian.laplacian q x = _ from qq.2.2.2,
      show Laplacian.laplacian (fun y => r y-R) x = _ from lsub]
    simp only [lc, InnerProductSpace.laplacian_const, Pi.zero_apply, sub_zero, mul_zero, add_zero,
      lr, mul_one_div, q]
  have hnorm (i j : Fin 3) : c i (b j) = if i=j then 1 else 0 := ip i j
  have hpq (x) (hx : x ∈ U) : Laplacian.laplacian q x = 4*Real.pi*G*ρ x := by
    rw [(geom x hx).2.2.1]
    dsimp only [ρ]
    field_simp [Real.pi_ne_zero,hG.ne',(geom x hx).2.2.2.ne']
  obtain ⟨sys, _, level, _⟩ := flat_tube_from_distance ho q ρ G A
    (ho.contDiffOn_iff.mpr fun {x} hx => (geom x hx).1) (fun x hx => (geom x hx).2.1)
    hpq (fun x hx => hx.2)
  have ha := hh.trans hha
  have member (k : ℝ) (hk : 0 < k) (hk' : k ≤ a) :
      let w := (R+k) • b 0 + Real.sqrt (a^2-k^2) • b 2
      r w = R+k ∧ q w = a := by
    intro w
    have coords (i : Fin 3) : c i w = (R+k)*(if i=0 then 1 else 0) +
        Real.sqrt (a^2-k^2)*(if i=2 then 1 else 0) := by
      simp [w,hnorm,smul_eq_mul]
    have r' : r w = R+k := by
      norm_num [r,coords,Real.sqrt_sq (add_nonneg hR.le hk.le)]
    refine ⟨r',?_⟩
    have hsq : 0 ≤ a^2-k^2 := by nlinarith
    simp [q, r', coords, Real.sq_sqrt hsq, Real.sqrt_sq ha.le]
  let atR := fun k : ℝ => (R+k) • b 0 + Real.sqrt (a^2-k^2) • b 2
  have mem (k) (hk : 0 < k) (hk' : k ≤ a) : atR k ∈ U := by
    obtain ⟨er,eq⟩ := member k hk hk'
    change R < r (atR k) ∧ q (atR k) < a+C^2/2
    rw [show r (atR k) = _ from er, show q (atR k) = _ from eq]
    constructor <;> nlinarith [sq_pos_of_ne_zero hC]
  have qh := member h hh hha.le
  have qa := member a ha le_rfl
  refine ⟨_,sys, fun x hx => div_pos (add_pos zero_lt_one
    (div_pos (sub_pos.mpr hx.1) (hR.trans hx.1))) (mul_pos (geom x hx).2.2.2 (by positivity)),
    atR a, mem a ha le_rfl, atR h, mem h hh hha.le, qa.2, qh.2, ?_, ?_, ?_⟩
  · dsimp only [ρ]
    rw [show r (atR h) = _ from qh.1, show r (atR a) = _ from qa.1,
      show q (atR h) = _ from qh.2, show q (atR a) = _ from qa.2]
    apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
    apply add_lt_add_right
    apply (div_lt_div_iff₀ (add_pos hR hh) (add_pos hR ha)).mpr
    nlinarith [mul_pos hR (sub_pos.mpr hha)]
  · apply (level C hC _ (mem a ha le_rfl)).mpr
    simpa only [A, add_sub_cancel_right] using (show q (atR a) = a from qa.2)
  · apply (level C hC _ (mem h hh hha.le)).mpr
    simpa only [A, add_sub_cancel_right] using (show q (atR h) = a from qh.2)

end FlatTest

/-- P. DERIVED tangent obstruction. hv is a nonzero principal direction
with hs its eigenvalue κ. At a focal distance hf the normal displacement
has kernel, and its continued curvature equation admits no real value.
Away from it the pole is exactly the reciprocal signed distance to it. -/
theorem focal_normal {S : E →L[ℝ] E} {v : E} {κ t₀ : ℝ} (hv : v ≠ 0)
    (hs : S v = κ • v) (hf : 1+t₀*κ = 0) :
    ¬Function.Injective (fun u => u + t₀ • S u) ∧
    (¬∃ k : ℝ, (1+t₀*κ)*k = κ) ∧
    ∀ t : ℝ, t ≠ t₀ → κ/(1+t*κ) = (t-t₀)⁻¹ := by
  have hk : κ ≠ 0 := by rintro rfl; simp at hf
  refine ⟨fun h => hv (h ?_), ?_, fun t ht => ?_⟩
  · simp only [hs, map_zero, smul_zero, add_zero, smul_smul]
    rw [show v + (t₀*κ) • v = (1+t₀*κ) • v by rw [add_smul,one_smul],hf,zero_smul]
  · rintro ⟨k,h⟩; rw [hf,zero_mul] at h; exact hk h.symm
  · have eq : 1+t*κ = (t-t₀)*κ := by linarith
    rw [eq]
    field_simp [hk,sub_ne_zero.mpr ht]

example (u : ℝ) (hu : u ≠ 0) :
    ¬Function.Injective (fun w : ℝ => w + (-1:ℝ) • (ContinuousLinearMap.id ℝ ℝ) w) :=
  (focal_normal (κ := 1) hu (by simp) (by norm_num)).1

/-- HINT (msg_864, msg_1399). Positive least length in length units.
AN-3 supplies no measured value. -/
structure GrainScale where
  ℓ : ℝ
  positive : 0 < ℓ

/-- P. DERIVED from hs, the assumed separation on one moment (UNTRACED
as physics), and arbitrary covector p. Even the values at EVERY site
leave the continuum derivative at any one site free. This applies to
finite site sets and also to unbounded separated sets. -/
theorem grain_site_derivative (g : GrainScale) (S : Set E) (hs : S.Pairwise fun x y => g.ℓ ≤ dist x y)
    {x : E} (hx : x ∈ S) (p : Cov E) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (∀ y ∈ S, f y = 0) ∧ HasFDerivAt f p x := by
  let χ : ContDiffBump x := ⟨g.ℓ/2, g.ℓ, by linarith [g.positive], by linarith [g.positive]⟩
  refine ⟨fun y => χ y * p (y-x), χ.contDiff.mul (p.contDiff.comp (contDiff_id.sub contDiff_const)), ?_, ?_⟩
  · intro y hy
    by_cases he : y = x
    · simp [he]
    · change χ y * p (y-x) = 0
      rw [χ.zero_of_le_dist (hs hy hx he), zero_mul]
  · have h := (p.hasFDerivAt (x := x)).sub_const (p x)
    have nearby : (fun y => χ y * p (y-x)) =ᶠ[𝓝 x] fun y => p (y-x) := by
      filter_upwards [χ.eventuallyEq_one] with y hy
      change χ y = 1 at hy
      simp [hy]
    exact (by simpa only [map_sub] using h : HasFDerivAt (fun y => p (y-x)) p x).congr_of_eventuallyEq nearby

example (g : GrainScale) (x : E) (p : Cov E) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (∀ y ∈ ({x}:Set E), f y = 0) ∧ HasFDerivAt f p x :=
  grain_site_derivative g {x} (by simp) (by simp) p

/-! ## Appendix D. Open gaps and what is required to close each

Premise and law ledger. DERIVED below denotes a mathematical implication
on its named hypotheses. It does not confer provenance on a physical input.

* K/O/N/P mathematics: real finite-dimensional places, mathematical
  smoothness, Euclidean measure in the common labels, exact derivatives and
  integrals, C>0 and the source normalization when specified. Mathematical
  IMPORTS from Mathlib include the inverse and implicit function theorems,
  Picard–Lindelöf, the Poincaré lemma, analytic continuation, the spectral
  theorem, and calculus of integrals. Each domain occurs in its statement.
  Smooth site bumps and exact real arithmetic have no physical parameters
  beyond those displayed. Member choices are EXPLANATION as physics.
* UNTRACED to the three objects: A3.1–A3.4 and SA-4 (GRPROMPT §4,
  BRIDGE §§2–3). The exterior split uses BRIDGE C1/C6, special relativity
  at a place (IMPORT). The still work step is DERIVED in BRIDGE D1–D3
  within that class. Shared exterior time requires b=C²F dw, §3.4(ii).
  For an arbitrary distribution existence of such exterior rulers and a
  single-valued w is NU-1. Exterior full HZ is DERIVED on that domain.
* Regional LAW (T) is conditional on H-P, the proposed mathematical
  reading of the author's point-amount hints (UNTRACED as a physical
  premise), and D12, OBSERVED as labelled in LAW §2 step 5. The raw
  primary measurement is not supplied for remeasurement in this round.
  Its 4π normalization outside three distance coordinates is UNTRACED.
  The balance in SliceSystem on T cuts and its identification of N_T
  as a measured source have status UNTRACED, NU-8. The source is in the
  named family's units. G≠0 fixes it on every tested region once the
  fields are given. A nonzero amount on a volume-null set excludes a
  member of this *regular continuum* class by source_on_regions.
* UNTRACED past Z: the existence of the regular positive family split
  (HC), and the choice of the contracted equation or full HZ. BEYOND's
  HC is stationary. AllMoments is the explicitly time-dependent test
  class of this request; its slice equations supply no law for ∂Tσ,∂TV.
  The split chart, a common time origin and the energy calibration of a
  changing description require their own evidence (BRIDGE D7, P-09).
  Analyticity when imposed as physics is UNTRACED. Analyticity enters N only as mathematics: an exponential polynomial is analytic, and the identity theorem extends its zero from an interval to the line (`independent_exp_polynomial`). It is a property of the given source class, not the physical hypothesis used for uniqueness in K. The smooth class and
  analytic class have demonstrably different uniqueness conclusions.
* L/M: BEYOND T6.1 on positive platform links, T6.2 and BRIDGE E2/E5
  for mixed calibrated energy links, T4.1 for the signed duration rate,
  BRIDGE C6 for rulers. DERIVED on the split, calibration, and local
  SR IMPORT above, past Z with HC (UNTRACED); f² = e_C²F and A's diagonal time need ξ_A = e_C∂_T on a description that does not depend on T, so they do not apply to AllMoments members that depend on T. Define e via −g(ξ_A,U)/C² with ξ_A=e_C∂T in this
  chart. No physical conserved e for every changing path is assumed.
  HP for free trajectories and signals, HV for inward alignment, and
  the instrument calibration/registration conditions are UNTRACED or
  the local SR IMPORT as named in inward_path. Geometry on a T-slice
  alone supplies no emission, outward transmission, or registration.
* HINT msg_1243: “They just are. Time symmetry I suppose.” HINT msg_623:
  “Objects can (and do) move beyond their event horizon our causal boundary.”
  WORDS3 msg_183, msg_1405 and msg_1406 guide the chain test. These hints
  carry no step. HINT msg_1399: “Remember that the universe is granular.
  The math will break if we try to do this over a consinious universe.”
  Same-moment ℓ-separation is UNTRACED as physics; AN-3 has no value for ℓ.

Each item below lists the outstanding statement, why it matters, what is
available here, and what would close it. Physical statements without defined
inputs are logged here instead of being postulated as Lean theorems.

-- GAP: Given an arbitrary *specified* physical exterior and independently
observed totals N_T, characterize compatibility solely in those data and
construct all globally matching continuations. This determines whether a
particular measured arrangement has members. profile_completion_iff is an
exact inverse description, and diagonal_family gives local constructions.
One still needs matched exterior h,w,oriented V, the transport of N onto
the same T cuts, and existence for the resulting boundary/region problem.
Without prescribing the exterior, the local smooth-density construction
after longitudinal_div works in every dimension with two axes. On the
line local_flat_prescribed_zero handles arbitrary continuous densities.
A null-volume charge needs a newly derived singular or granular formulation.

-- GAP: Derive two-sided R=0 or the required full HZ for the physical
family from the objects and regional observations. This determines the
candidate form and the shared time. Regular-flow transport establishes
full HZ on matched transverse flow tubes *conditional on* two-sided R.
At disconnected components, critical sets or nonzero periods a global
primitive still needs compatibility data. A form coefficient k cannot be
selected from equality of Q_k when the coefficient of k is zero.
-- STOP: selecting a physical member or k from a vanishing difference
would choose data the equations leave free.

-- GAP: Relate the observer's own surface to this Z for a specified
arbitrary distribution, and fix A's global time/registration if it exists.
This is needed to identify the hint about A.L as a statement about this
particular zero. BEYOND §9 and T1.2 distinguish the observer's own
surface and the zero of the platform rate. Where their identification
is established the signed conversion here applies. A place marker,
calibration, the rulers on its side, the clock primitive and its additive
constant on each component, plus an actual emission/path/detector account
are the required observations. The same local equations hold on all places.

-- GAP: Determine the evolution and path or response of an arbitrary
changing arrangement including whether data past Z alter an exterior
measurement. The regional tests are per moment. Their explicit changing
members and the conditional barriers give no universally fixed evolution.
For actual motions one needs the family trajectory and source transport,
and a return/registration law for the stated observers. Under HC at a
moving zero the crossing derivative is ∂T F + dF(V). A regular spatial
zero alone fixes only its second term.

-- GAP: Give the mathematical data of the grain at meeting normals:
which sites are linked, their distances, directions and volume weights,
which regional amounts and boundary data belong to those sites, and how
incoming directions, clocks and rulers determine readings at a common
site. A focal eigenvalue annihilates a nonzero normal-chart direction;
no finite curvature satisfies the undivided equation there. Distinct
nearest feet can also meet before any branch is focal. grain_site_derivative
shows that even *all* separated site samples allow an arbitrary continuum
derivative at the marked site. Neither a continuum pole nor a minimum
spacing constructs a discrete derivative or chooses an outgoing branch.
Closure requires a derivation or site observations supplying these data.
-- STOP: choosing an outgoing normal at a meeting from ℓ alone would
add a selection rule.

Proof gate G1–G10. K uses the inverse, crossing, transport and uniqueness
results; L uses the calibrated primitive, relay and signed endpoint; M uses
the local interval and the path tests; O uses the corrected forms and
one-coordinate existence; N uses its normal-coordinate and exponential
lemmas; P uses straight normals, focal obstruction, distance and site tests.
The regional/spatial definitions and the existing midpoint and product
identities are reused from round three, and the corrected CHECKLEAN3
regular-zero and all-k equivalence are retained. No other project import
is needed. G3/G4/G5: the system quantifies over every dimension and every
input total; the regular-crossing and continuum results have their open
domains stated. Dimensional and source subfamilies below provide the
existence/non-uniqueness tests the task specifies. G6/G7/G9: the inverse
is an equivalence; signed, regular and analytic uniqueness statements name
their domains. Each auxiliary step supports one of the requested claims.
G8/G10 audit of this file, counting named supporting lemmas: 91 named
statements, 61 general (including reused statements), 30 specific to
the requested member constructions or the one-coordinate class. The 30
are rotating_defect, the twelve private line_* lemmas, the eight statements
from longitudinal_members through moving_regular_zero that concern the
explicit longitudinal family, diagonal_common_source, matched_diagonal_families,
matched_conversions, longitudinal_share_range, conversions_at_every_far_place,
longitudinal_signal, and the three one-coordinate flat existence statements.
N's exclusion covers the entire stated class of positive spanning exponential
sums in every dimension at least two; it is not a universal source exclusion.
The 19 anonymous examples are membership checks. They include the spherical
tube in d≥2 and the outer toroidal tube using three orthonormal directions.
The toroidal member has two distinct positive densities on the very same
zero surface. Neither member proves a global trivial isometry group.
`unit_normal_derivative`'s second conjunct is `unit_coordinate_normal_lines`' first conjunct under the same hypotheses (G2); `flat_witness_one_coordinate` is `flat_witness_positive_orientation` with one unused hypothesis (G2; kept as the task's named carrier); the toroidal member needs dimension three or more.
No measured numbers, approximations or additional physical case studies.

Comparison premise, BEYOND §9(b): imposing a single physical description
on both sides of the platform zero. The matched families share the
specified exterior and solve the same regional problem. At an exterior
regular zero only the diagonal inverse fails there. Beyond it the
conditional family interval and factor calculations still have values.
An oriented crossing, local rod/clock comparisons and source measurements
on identified cuts would test the continuations. No continued GR solution
or spatial field equation occurs in this test.
-/

end PastZero.Round4


#print axioms PastZero.Round4.forms_agree_iff_R
#print axioms PastZero.Round4.regular_zero_of_R
#print axioms PastZero.Round4.hz_forms
#print axioms PastZero.Round4.zero_HZ_iff_contracted
#print axioms PastZero.Round4.rotating_defect
#print axioms PastZero.Round4.source_on_regions
#print axioms PastZero.Round4.defect_tangents
#print axioms PastZero.Round4.tangent_trace_div
#print axioms PastZero.Round4.ruler_blocks
#print axioms PastZero.Round4.analytic_extension_unique
#print axioms PastZero.Round4.zero_velocity
#print axioms PastZero.Round4.longitudinal_system
#print axioms PastZero.Round4.longitudinal_div
#print axioms PastZero.Round4.transverse_period_across_zero
#print axioms PastZero.Round4.defect_pullback_chart
#print axioms PastZero.Round4.triangle_period_transport
#print axioms PastZero.Round4.symmetric_derivative_of_triangle_transfer
#print axioms PastZero.Round4.regular_flow_chart_HZ
#print axioms PastZero.Round4.diagonal_ruler_data
#print axioms PastZero.Round4.two_lengths
#print axioms PastZero.Round4.diagonal_ruler_smooth
#print axioms PastZero.Round4.diagonal_family
#print axioms PastZero.Round4.ruler_jac_pos
#print axioms PastZero.Round4.profile_completion_iff
#print axioms PastZero.Round4.line_eval
#print axioms PastZero.Round4.line_vec
#print axioms PastZero.Round4.line_J
#print axioms PastZero.Round4.line_curl
#print axioms PastZero.Round4.line_HZ
#print axioms PastZero.Round4.line_pos
#print axioms PastZero.Round4.line_dparam
#print axioms PastZero.Round4.line_share
#print axioms PastZero.Round4.line_current
#print axioms PastZero.Round4.line_dglue
#print axioms PastZero.Round4.line_regular
#print axioms PastZero.Round4.line_totals
#print axioms PastZero.Round4.longitudinal_members
#print axioms PastZero.Round4.longitudinal_separation
#print axioms PastZero.Round4.longitudinal_diagonal
#print axioms PastZero.Round4.longitudinal_all_moments
#print axioms PastZero.Round4.varying_longitudinal
#print axioms PastZero.Round4.analytic_longitudinal_unique
#print axioms PastZero.Round4.translated_longitudinal
#print axioms PastZero.Round4.moving_regular_zero
#print axioms PastZero.Round4.diagonal_common_source
#print axioms PastZero.Round4.matched_diagonal_families
#print axioms PastZero.Round4.velocity_sign_symmetry
#print axioms PastZero.Round4.opposite_solution
#print axioms PastZero.Round4.reversed_path
#print axioms PastZero.Round4.family_path_crosses
#print axioms PastZero.Round4.work_ruler_defect
#print axioms PastZero.Round4.local_clock_primitive_iff
#print axioms PastZero.Round4.relay_endpoint
#print axioms PastZero.Round4.endpoint_split
#print axioms PastZero.Round4.family_endpoint
#print axioms PastZero.Round4.matched_conversions
#print axioms PastZero.Round4.longitudinal_share_range
#print axioms PastZero.Round4.conversions_at_every_far_place
#print axioms PastZero.Round4.time_reflected_interval
#print axioms PastZero.Round4.local_readouts
#print axioms PastZero.Round4.comoving_clock_iff
#print axioms PastZero.Round4.exterior_readouts
#print axioms PastZero.Round4.inward_path
#print axioms PastZero.Round4.longitudinal_signal
#print axioms PastZero.Round4.flat_witness_positive_orientation
#print axioms PastZero.Round4.flat_witness_one_coordinate
#print axioms PastZero.Round4.local_flat_prescribed_zero
#print axioms PastZero.Round4.expSource_strict_midpoint
#print axioms PastZero.Round4.flatSystem_regular_positive_patch
#print axioms PastZero.Round4.flatSystem_unit_coordinate
#print axioms PastZero.Round4.local_factor_of_level_tangents
#print axioms PastZero.Round4.finite_normal_projections_exclude
#print axioms PastZero.Round4.laplacian_scalar_composition
#print axioms PastZero.Round4.unit_coordinate_normal_lines
#print axioms PastZero.Round4.unit_coordinate_normal_tube
#print axioms PastZero.Round4.laplacian_along_normal_offset
#print axioms PastZero.Round4.normal_restrictions_two_generators
#print axioms PastZero.Round4.poly_times_decaying_exp
#print axioms PastZero.Round4.poly_zero_of_limit
#print axioms PastZero.Round4.independent_exp_polynomial
#print axioms PastZero.Round4.exponential_support
#print axioms PastZero.Round4.positive_exponents_in_finite_set
#print axioms PastZero.Round4.group_positive_exponents
#print axioms PastZero.Round4.no_flatSystem_expSource
#print axioms PastZero.Round4.flat_tube_from_distance
#print axioms PastZero.Round4.unit_normal_derivative
#print axioms PastZero.Round4.normal_trajectory_is_line
#print axioms PastZero.Round4.distance_not_differentiable_at_two_nearest
#print axioms PastZero.Round4.radius_two_coordinates
#print axioms PastZero.Round4.focal_normal
#print axioms PastZero.Round4.grain_site_derivative
