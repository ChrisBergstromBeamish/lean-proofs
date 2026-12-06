import Mathlib

/-!
Setup (task): “an arbitrary distribution of energy, a real inner product space of places of any finite dimension, every moment, no place singled out, and no approximation of any order.”
A keeps the far time, P uses a platform, C names a free family, B the passing body
or ray. In formulas C is the speed. Every T below belongs to one family with a
common e_C > 0. At fixed places its rate equals A's for e_C = 1 (I).
HINT (msg_1283) “We used frame C to infer what happens at frame A after it crosses”.
Arbitrary regional amounts, places and moments. Smooth densities enter only the
flat witness test. Spatial HZ below is the identity used by CHECK1.
Copy sources are ROUND1/ROUND2. CHECK1/CHECK2 corrections apply to the four
replays named in the task. Their algebraic restatements carry no new physics.
Requires the split, clock step and LAW on their stated domains. The replayed
lemmas are the bridge to F–J. Examples check class membership only.

GAP (placed copy, 5 December 2026). Codex's draft declared, in section ExponentialSources
after `expSource_strict_midpoint`, two theorems that are not in this placed copy:
`expSource_flat_has_constant_segment`, proved by `sorry`, and `no_flatSystem_expSource`,
which used it, with one `example` that used the second. The exclusion is proved with no
admitted step in round four (`PastZero.Round4.no_flatSystem_expSource`, Proofs/General/PastZero4.lean).

(1) `expSource_flat_has_constant_segment (hd : 2 ≤ Module.finrank ℝ E) (G : ℝ) (hG : G ≠ 0)
(U : Set E) (hU : IsOpen U) (hne : U.Nonempty) (a : ι → E) (c : ι → ℝ) (hc : ∀ i, 0 < c i)
(ha : Submodule.span ℝ (Set.range a) = ⊤) (ψ φ : E → ℝ) (hsys : FlatSystem G U (expSource a c) ψ φ) :
∃ x v : E, v ≠ 0 ∧ expSource a c (x + v) = expSource a c x ∧ expSource a c (x - v) = expSource a c x`.
Codex's words, its docstring: "DERIVED in mathematics below; Lean obligation (G3). hd,hU,hne,hG,hc,ha name the
dimension, local domain, nonzero coupling and positive spanning source. hsys is the
witness under test. On a regular level patch write ψ=f(s), where s is signed Euclidean distance and
the normal rays are p+s n(p). The flatness and energy identities give this
representation by the submersion theorem: locally φ=F(ψ) and
‖∇ψ‖²=2ψ/F′(ψ)². A regular patch exists because Δψ is nowhere zero.
Energy makes ψ positive at that regular point. Integrating dψ/‖∇ψ‖ gives a C²
coordinate s with unit gradient. Differentiating its unit norm gives
D²s ∇s=0, so the normals are straight. The tangent displacement I+sS
sends the shape operator S to S(I+sS)⁻¹ (differentiate the unchanged
unit normal with respect to the base point). The chain rule then gives
Δψ(p+s n)=f″(s)+f′(s)∑ⱼ κⱼ(p)/(1+sκⱼ(p)). Thus the restricted sources
span at most two dimensions over the rational functions of s, working with
one-sided germs. Choose a basis from at most two of these exponential sums.
Distinct real exponentials are independent over the rational functions:
clear denominators, analytically continue the finite sum, and successively
compare the largest exponential as s tends to infinity. Positivity prevents
cancellation of equal exponents. Each inner product ⟨aᵢ,n(p)⟩ belongs to the
finite exponent set of the basis. Continuity makes each constant across a
connected level patch. Spanning then makes n constant, so ψ and Δψ depend
on the single Euclidean normal coordinate there. Dimension at least two
gives a nontrivial tangent segment on which the source is constant."
Codex's words, its proof: "GAP: formalize the normal-displacement Jacobian and rational independence argument above."
The check's label for it (CHECK-PAST-ZERO-3, #19): "GAP (Lean), admitted. The written derivation in this docstring holds (CHECK-PAST-ZERO-3, section 6); the steps not in Lean are listed there."

(2) `no_flatSystem_expSource` (the same hypotheses up to `ha`) : `¬ ∃ ψ φ, FlatSystem G U (expSource a c) ψ φ`,
proved from (1) and `expSource_strict_midpoint`. Codex's words, its docstring: "DERIVED conditional on the analytic bridge above. Under hd,hG,hU,hne,hc,ha a positive spanning sum of exponentials admits no flat Poisson
and energy pair on any nonempty open set. Either sign of G is allowed. The argument is local: a smooth cutoff equal
to one on a smaller ball can localize the input to finite total (use a nonnegative
compactly supported cutoff)." The check's correction (CHECK-PAST-ZERO-3, #20): "admits no flat Poisson and energy pair" → "admits no flat witness: no Poisson, energy and alignment (dψ∧dφ = 0) triple".
-/
noncomputable section
open Filter Set MeasureTheory
set_option linter.unusedSectionVars false
open scoped Topology InnerProductSpace ContDiff
namespace PastZero.Round3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev Cov (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev Ruler (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E ≃L[ℝ] Cov E
def Euclidean [FiniteDimensional ℝ E] : Ruler E :=
  (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv
def share (C : ℝ) (s : Ruler E) (v : E) := 1 - s v v / C^2
def beta (s : E → Ruler E) (v : E → E) (x : E) := s x (v x)
def raiseH (C : ℝ) (s : Ruler E) (v : E) (p : Cov E) :=
  s.symm p - (p v / C^2) • v
/-- The exterior derivative of the velocity covector contracted with the velocity. -/
def curlV (b : E → Cov E) (x v : E) : Cov E :=
  fderiv ℝ b x v - (fderiv ℝ b x).flip v

/-- DERIVED in the exterior HZ class (Document 6 §3.4(ii)).
ht is its time differential. hd and hw are the differentiation hypotheses. -/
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

/-- DERIVED algebra. For nonzero share the conclusion is equivalent to ht.
shared_time_curl supplies ht in exterior_iff. -/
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

example (s : Ruler E) (p : Cov E) :
    (share 1 s 0)⁻¹ • raiseH 1 s 0 p = s.symm (p - ((1:ℝ)^2)⁻¹ • 0) :=
  flux_cancel one_ne_zero s 0 p 0 (by simp [share]) (by simp)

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
/-- DERIVED from f=e√F. he,hp specify positive rates, hd differentiability,
and hq the exterior algebra supplied by the shared time. -/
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

/-- DERIVED for spatial fields on open U (ho), positive share (hp) and hd,hw
regularity. ht is HZ in Document 6 §3.4(ii) with one single-valued w
(zero periods), obtained from the split in that class. All derivatives here
are on the same moment. LAW uses H-P and D12. -/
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
end Regional

/-- The spatial equation of HZ with no division. On a fixed spatial moment
the defect below is the covector obtained by inserting u into F db − dF ∧ b. -/
def defect (F : E → ℝ) (b : E → Cov E) (x u : E) : Cov E :=
  F x • curlV b x u - (fderiv ℝ F x u) • b x + (b x u) • fderiv ℝ F x

def HZAt (F : E → ℝ) (b : E → Cov E) (x : E) := ∀ u, defect F b x u = 0

def Qk (k C : ℝ) (s : E → Ruler E) (v : E → E) (x : E) :=
  Q C s v x + (k / C^2) • (s x).symm
    (defect (fun y => share C (s y) (v y)) (beta s v) x (v x))

/-- F1. Q_k − Q = (k/C²)σ⁻¹R with R = ι_V(F db − dF∧b), so the forms agree for every k exactly where R = 0 (definition of Q_k); HZ gives R = 0. At a regular zero, R = 0 alone gives dF(V) ≠ 0 and b = (C²/dF(V))·dF. HZ on D: DERIVED on the platforms' side in the class of Document 6, 3.4 (ii) (`exterior_hz`); UNTRACED past Z (part of HC, BEYOND 2.2). -/
theorem hz_forms (C : ℝ) (s : E → Ruler E) (v : E → E) (D : Set E) :
    let F := fun x => share C (s x) (v x)
    let b := beta s v
    ∀ (_hZ : ∀ x ∈ D, HZAt F b x),
      (∀ k, EqOn (Qk k C s v) (Q C s v) D) ∧
      ∀ x ∈ D, F x = 0 → fderiv ℝ F x ≠ 0 → ∃ r : ℝ, b x = r • fderiv ℝ F x := by
  intro F b hZ
  refine ⟨fun k x hx => ?_, fun x hx h0 hreg => ?_⟩
  · change Q C s v x + (k / C^2) • (s x).symm (defect F b x (v x)) = _
    simp [hZ x hx (v x)]
  · obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ F x u ≠ 0 := by
      by_contra! hn
      exact hreg (ContinuousLinearMap.ext hn)
    refine ⟨b x u / fderiv ℝ F x u, ?_⟩
    ext z
    have h := DFunLike.congr_fun (hZ x hx u) z
    simp [defect, h0, smul_eq_mul] at h
    simp only [smul_apply, smul_eq_mul]
    field_simp [hu]
    linarith

/-- DERIVED for every exterior shared differential ht and its calculus domain
hd,hw. Taking a derivative produces the HZ equation used in F1. -/
theorem exterior_hz {C : ℝ} (F w : E → ℝ) (b : E → Cov E) (x : E)
    (hd : DifferentiableAt ℝ F x) (hw : ContDiffAt ℝ 2 w x)
    (ht : b =ᶠ[𝓝 x] fun y => (C^2 * F y) • fderiv ℝ w y) : HZAt F b x := by
  intro u
  ext z
  have h := shared_time_curl F w b x hd hw ht u z
  simp [defect, smul_eq_mul, h]
  ring

/-- F2. DERIVED topology. hext gives the exterior defect, hcont its
one-sided continuous trace, hx an approached place. Physical trace
regularity is UNTRACED unless it follows from supplied C¹ fields. -/
theorem hz_trace {F : E → ℝ} {b : E → Cov E} {U : Set E} {x : E}
    (hext : ∀ y ∈ U, HZAt F b y) (hx : x ∈ closure U)
    (hcont : ∀ u, ContinuousWithinAt (fun y => defect F b y u) U x) : HZAt F b x := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  intro u
  exact tendsto_nhds_unique_of_eventuallyEq (hcont u) tendsto_const_nhds
    (Filter.mem_of_superset self_mem_nhdsWithin (fun y hy => hext y hy u))

/-- DERIVED counterclass to unique continuation by continuity. Each
continuous F and each nonzero direction w give two continuous extensions of
the same exterior data that differ at EVERY negative-share point. -/
theorem continuous_extensions (F : E → ℝ) (hF : Continuous F) (w : E) (hw : w ≠ 0) :
    let d := fun x => max (-(F x)) 0 • w
    Continuous d ∧ (∀ x, 0 ≤ F x → d x = 0) ∧ ∀ x, F x < 0 → d x ≠ 0 := by
  refine ⟨(hF.neg.max continuous_const).smul continuous_const, ?_, ?_⟩
  · intro x hx
    simp [max_eq_right (neg_nonpos.mpr hx)]
  · intro x hx
    exact smul_ne_zero (lt_of_lt_of_le (neg_pos.mpr hx) (le_max_left _ _)).ne' hw

example (s : Ruler E) (x : E) (k : ℝ) : Qk k 1 (fun _ => s) (fun _ => 0) x =
    Q 1 (fun _ => s) (fun _ => 0) x := by
  apply (hz_forms 1 (fun _ => s) (fun _ => 0) univ ?_).1 k (mem_univ x)
  intro y _
  apply exterior_hz (C := 1) _ (fun _ => 0) _ _ (by simp [share]) contDiffAt_const
  exact Filter.Eventually.of_forall fun z => by simp [beta]

example (w : ℝ) (hw : w ≠ 0) : ∀ x : ℝ, x < 0 → max (-x) 0 • w ≠ 0 :=
  (continuous_extensions id continuous_id w hw).2.2

/-! On C¹ fields the defect has continuous traces. A negative point of a
continuous F has a neighborhood disjoint from {F>0}. Even with HZ imposed,
arbitrary continuous candidate laws can differ there by continuous_extensions.
The conclusion Qk=Q fixes the value in CHECK1's class. Every k works.
-- STOP: deducing that k must equal zero when R=0 loses all parameter information.
Continuity of F,b alone does not assert continuity of their first derivatives.

The same lack of propagation occurs for actual smooth fields in dimension
at least two. Take orthonormal directions e,n, r=⟪e,x⟫, flat rulers and
V=m(r)(cos θ(r)e + sin θ(r)n). Choose positive smooth m crossing C at a
regular level, and θ supported strictly inside an interval with m>C,
with sin θ nonzero somewhere. Then F=1−m²/C², exterior b=m dr has
a shared primitive for b/(C²F) on each exterior interval. On the negative
interval HZ would require (b(n)/F)'=0, by evaluating on e,n. Its zero
value outside the support and its nonzero value inside exclude constancy.
Thus even smooth matching of every boundary derivative permits an interior
HZ defect. On open zero plateaus full stationary spacetime Frobenius also
tests b∧db=0 (Beyond.family_hz_iff_pair). F1 uses its spatial consequence.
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

/-- G1, DERIVED from hφ,he on open U, hψ differentiability, hc nonzero.
For a flat gradient velocity HZ tests alignment, at every share. -/
theorem flat_hz_iff {C : ℝ} (hc : C ≠ 0) {U : Set E} (ho : IsOpen U)
    (ψ φ : E → ℝ) (hφ : ContDiffOn ℝ 2 φ U) (hψ : DifferentiableOn ℝ ψ U)
    (he : ∀ y ∈ U, ‖gradient φ y‖^2 = 2*ψ y) {x : E} (hx : x ∈ U) :
    HZAt (fun y => share C Euclidean (gradient φ y)) (beta (fun _ => Euclidean) (gradient φ)) x ↔
    ∀ u z, fderiv ℝ ψ x u * fderiv ℝ φ x z = fderiv ℝ ψ x z * fderiv ℝ φ x u := by
  let b := beta (fun _ => Euclidean) (gradient φ)
  let F := fun y => share C Euclidean (gradient φ y)
  have hb : b = fderiv ℝ φ := funext fun _ => toDual_gradient
  have hdd := ((hφ x hx).contDiffAt (ho.mem_nhds hx)).isSymmSndFDerivAt (by norm_num)
  have hF : F =ᶠ[𝓝 x] fun y => 1 - (2 / C^2)*ψ y :=
    (ho.eventually_mem hx).mono fun y hy => by
      change 1 - inner ℝ _ _ / C^2 = _
      rw [real_inner_self_eq_norm_sq, he y hy]
      ring
  have hd := ((hasFDerivAt_const (1:ℝ) x).sub
    (((hψ x hx).differentiableAt (ho.mem_nhds hx)).hasFDerivAt.const_mul (2/C^2))).fderiv
  have df : fderiv ℝ F x = 0 - (2/C^2) • fderiv ℝ ψ x := hF.fderiv_eq.trans hd
  have e (u z : E) : defect F b x u z = (2/C^2) *
      (fderiv ℝ ψ x u * fderiv ℝ φ x z - fderiv ℝ ψ x z * fderiv ℝ φ x u) := by
    simp [defect, curlV, hb, df, ContinuousLinearMap.flip_apply,
      hdd.eq u z, smul_eq_mul]
    ring
  constructor
  · intro h u z
    have hz : defect F b x u z = 0 := DFunLike.congr_fun (h u) z
    rw [e] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))
  · intro h u
    ext z
    change defect F b x u z = 0
    rw [e, h u z, sub_self, mul_zero]

def alignedScale (ψ : E → ℝ) (x : E) := Real.sqrt (2 * ψ x) / ‖gradient ψ x‖

def alignedForm (ψ : E → ℝ) (x : E) := alignedScale ψ x • fderiv ℝ ψ x

/-- DERIVED. h,hp,hr give the regular positive calculus domain. -/
theorem aligned_derivatives {ψ : E → ℝ} {x : E} (h : ContDiffAt ℝ 2 ψ x)
    (hp : 0 < ψ x) (hr : gradient ψ x ≠ 0) :
    DifferentiableAt ℝ (alignedForm ψ) x ∧
      ((∀ u v, fderiv ℝ (alignedForm ψ) x u v = fderiv ℝ (alignedForm ψ) x v u) ↔
        ∀ t, fderiv ℝ ψ x t = 0 → fderiv ℝ (fun y => ‖gradient ψ y‖) x t = 0) := by
  let n := fun y => ‖gradient ψ y‖
  let k := alignedScale ψ
  let p := fderiv ℝ ψ x
  have hd := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg : DifferentiableAt ℝ (gradient ψ) x :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt.comp x hd
  have hn : DifferentiableAt ℝ n x := hg.norm ℝ hr
  have hn0 : n x ≠ 0 := norm_ne_zero_iff.mpr hr
  have h2 : 0 < 2 * ψ x := by positivity
  have hs := (((h.differentiableAt (by norm_num)).hasFDerivAt.const_mul 2).sqrt h2.ne')
  have hk : DifferentiableAt ℝ k x := by
    change DifferentiableAt ℝ (fun y => Real.sqrt (2 * ψ y) / n y) x
    simpa only [div_eq_mul_inv, Function.comp_apply] using
      hs.differentiableAt.fun_mul ((hasDerivAt_inv hn0).differentiableAt.comp x hn)
  have hk0 : k x ≠ 0 := div_ne_zero (Real.sqrt_pos.mpr h2).ne' hn0
  have hkn : (fun y => k y * n y) =ᶠ[𝓝 x] fun y => Real.sqrt (2 * ψ y) :=
    (hn.continuousAt.eventually_ne hn0).mono fun y hy => div_mul_cancel₀ _ hy
  have hprod := ((hk.hasFDerivAt.mul hn.hasFDerivAt).fderiv.symm.trans hkn.fderiv_eq).trans hs.fderiv
  have tangent (t : E) (ht : p t = 0) : fderiv ℝ k x t = 0 ↔ fderiv ℝ n x t = 0 := by
    have eq := DFunLike.congr_fun hprod t
    simp only [add_apply, smul_apply, smul_eq_mul] at eq
    change _ = _ * (2 * p t) at eq
    rw [ht] at eq
    constructor
    · intro he
      rw [he] at eq
      exact (mul_eq_zero.mp (show k x * fderiv ℝ n x t = 0 by linarith)).resolve_left hk0
    · intro he
      rw [he] at eq
      exact (mul_eq_zero.mp (show n x * fderiv ℝ k x t = 0 by linarith)).resolve_left hn0
  have hw := hk.hasFDerivAt.smul hd.hasFDerivAt
  refine ⟨hw.differentiableAt, ?_⟩
  have alt (u v : E) : fderiv ℝ (alignedForm ψ) x u v = fderiv ℝ (alignedForm ψ) x v u ↔
      fderiv ℝ k x u * p v = fderiv ℝ k x v * p u := by
    change fderiv ℝ (k • fderiv ℝ ψ) x u v = fderiv ℝ (k • fderiv ℝ ψ) x v u ↔ _
    simp [hw.fderiv, p, smul_eq_mul,
      (h.isSymmSndFDerivAt (by norm_num)).eq u v]
  constructor
  · intro he t ht
    apply (tangent t ht).mp
    have hh := (alt t (gradient ψ x)).mp (he _ _)
    rw [show p t = 0 from ht, mul_zero] at hh
    apply (mul_eq_zero.mp hh).resolve_right
    exact ((h.differentiableAt (by norm_num)).hasGradientAt.fderiv_apply).trans_ne
      (inner_self_ne_zero.mpr hr)
  · intro ht u v
    apply (alt u v).mpr
    have hz : p (p v • u - p u • v) = 0 := by simp [smul_eq_mul, mul_comm]
    have he := (tangent _ hz).mpr (ht _ hz)
    simpa [map_sub, smul_eq_mul, sub_eq_zero, mul_comm] using he

/-- DERIVED on the open convex domain hU,hconv, with regular positive C² data hψ,hp,hr. -/
theorem aligned_eikonal_iff {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    (ψ : E → ℝ) (hψ : ContDiffOn ℝ 2 ψ U) (hp : ∀ x ∈ U, 0 < ψ x)
    (hr : ∀ x ∈ U, gradient ψ x ≠ 0) :
    (∃ φ : E → ℝ, ∀ x ∈ U, HasFDerivAt φ (alignedForm ψ x) x ∧
      ‖gradient φ x‖ ^ 2 = 2 * ψ x) ↔
    ∀ x ∈ U, ∀ t, fderiv ℝ ψ x t = 0 → fderiv ℝ (fun y => ‖gradient ψ y‖) x t = 0 := by
  have hd (x : E) (hx : x ∈ U) := aligned_derivatives (hψ.contDiffAt (hU.mem_nhds hx))
    (hp x hx) (hr x hx)
  constructor
  · rintro ⟨φ, hφ⟩ x hx
    exact (hd x hx).2.mp (second_derivative_symmetric_of_eventually
      ((hU.eventually_mem hx).mono fun y hy => (hφ y hy).1) (hd x hx).1.hasFDerivAt)
  · intro ht
    obtain ⟨φ, hφ⟩ := hconv.exists_forall_hasFDerivAt_of_fderiv_symmetric hU
      (fun x hx => (hd x hx).1.differentiableWithinAt) (fun x hx => (hd x hx).2.mpr (ht x hx))
    refine ⟨φ, fun x hx => ⟨hφ x hx, ?_⟩⟩
    have hpos := hp x hx
    have hn0 := norm_ne_zero_iff.mpr (hr x hx)
    rw [gradient, (hφ x hx).fderiv, alignedForm, map_smul, norm_smul]
    change (‖alignedScale ψ x‖ * ‖gradient ψ x‖) ^ 2 = _
    rw [alignedScale, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    rw [div_mul_cancel₀ _ hn0, Real.sq_sqrt (show 0 ≤ 2 * ψ x by positivity)]
/-- DERIVED algebra. hr gives the normal, hs the speed, hw the zero wedge. -/
theorem aligned_sign_at {ψ φ : E → ℝ} {x : E} (hr : gradient ψ x ≠ 0)
    (hs : ‖gradient φ x‖ ^ 2 = 2 * ψ x) (hw : ∀ u v, fderiv ℝ φ x u * fderiv ℝ ψ x v =
      fderiv ℝ φ x v * fderiv ℝ ψ x u) :
    fderiv ℝ φ x = alignedForm ψ x ∨ fderiv ℝ φ x = -alignedForm ψ x := by
  let w := gradient ψ x
  have hq : fderiv ℝ ψ x w ≠ 0 := by
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
    exact inner_self_ne_zero.mpr hr
  let a := fderiv ℝ φ x w / fderiv ℝ ψ x w
  have he : fderiv ℝ φ x = a • fderiv ℝ ψ x := by
    ext v
    simp only [a, smul_apply, smul_eq_mul]
    field_simp [hq]
    exact hw v w
  have hg : gradient φ x = a • gradient ψ x := by simp only [gradient, he, map_smul]
  have abs_a : |a| = alignedScale ψ x := by
    apply (eq_div_iff (norm_ne_zero_iff.mpr hr)).mpr
    rw [← Real.norm_eq_abs, ← norm_smul, ← hg, ← hs, Real.sqrt_sq (norm_nonneg _)]
  rcases (abs_eq (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp abs_a with h | h
  · exact Or.inl (by rw [he, h, alignedForm, alignedScale])
  · exact Or.inr (by rw [he, h, neg_smul, alignedForm, alignedScale])

/-- DERIVED for either orientation. hU,hx,hψ,hφ,hp,hr give the regular domain.
hs and hw are the two flat witness requirements whose consequences are tested. -/
theorem unsigned_aligned_tangent {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (ψ φ : E → ℝ) (hψ : ContDiffOn ℝ 2 ψ U) (hφ : ContDiffOn ℝ 1 φ U)
    (hp : ∀ y ∈ U, 0 < ψ y) (hr : ∀ y ∈ U, gradient ψ y ≠ 0)
    (hs : ∀ y ∈ U, ‖gradient φ y‖ ^ 2 = 2 * ψ y)
    (hw : ∀ y ∈ U, ∀ u v, fderiv ℝ φ y u * fderiv ℝ ψ y v = fderiv ℝ φ y v * fderiv ℝ ψ y u) :
    ∀ t, fderiv ℝ ψ x t = 0 → fderiv ℝ (fun y => ‖gradient ψ y‖) x t = 0 := by
  let P := fderiv ℝ φ
  let Q := alignedForm ψ
  have hc := hφ.contDiffAt (hU.mem_nhds hx)
  have hP : ContinuousAt P x := (hc.fderiv_right (m := 0) (by norm_num)).continuousAt
  obtain ⟨hd, hcrit⟩ := aligned_derivatives (hψ.contDiffAt (hU.mem_nhds hx)) (hp x hx) (hr x hx)
  have hQ : ContinuousAt Q x := hd.continuousAt
  have hpn : P x ≠ 0 := by
    intro hz
    have hg : gradient φ x = 0 := by simp [gradient, show fderiv ℝ φ x = 0 from hz]
    have hh := hs x hx
    rw [hg, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hh
    linarith [hp x hx]
  have hsep : P x ≠ -P x := fun eq => hpn (by
    ext v
    have hv : P x v = -(P x v) := DFunLike.congr_fun eq v
    change P x v = 0
    linarith)
  have near : ∀ᶠ y in 𝓝 x, P y = Q y ∨ P y = -Q y :=
    (hU.eventually_mem hx).mono fun y hy => aligned_sign_at (hr y hy) (hs y hy) (hw y hy)
  have dφ : ∀ᶠ y in 𝓝 x, HasFDerivAt φ (P y) y := (hU.eventually_mem hx).mono fun y hy =>
    ((hφ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
  apply hcrit.mp
  rcases near.self_of_nhds with h | h
  · have he : ∀ᶠ y in 𝓝 x, P y + Q y ≠ 0 := (hP.add hQ).eventually_ne (by
      exact (mt add_eq_zero_iff_eq_neg.mp) (by rw [← h]; exact hsep))
    apply second_derivative_symmetric_of_eventually (f := φ) _ hd.hasFDerivAt
    filter_upwards [near, dφ, he] with y hy dy ne
    exact dy.congr_fderiv (hy.resolve_right (fun z => ne (by rw [z, neg_add_cancel])))
  · have he : ∀ᶠ y in 𝓝 x, P y - Q y ≠ 0 := (hP.sub hQ).eventually_ne
        (sub_ne_zero.mpr (fun eq => hsep (by rw [← eq] at h; exact h)))
    apply second_derivative_symmetric_of_eventually (f := -φ) _ hd.hasFDerivAt
    filter_upwards [near, dφ, he] with y hy dy ne
    exact dy.neg.congr_fderiv (by rw [hy.resolve_left (fun z => ne (sub_eq_zero.mpr z)), neg_neg])
example : ∃ φ : ℝ → ℝ, ∀ x ∈ Ioi (0 : ℝ), HasFDerivAt φ (alignedForm id x) x ∧
    ‖gradient φ x‖ ^ 2 = 2 * x := by
  have hgrad (x : ℝ) : gradient (id : ℝ → ℝ) x = 1 := by simp [gradient_eq_deriv']
  apply (aligned_eikonal_iff isOpen_Ioi (convex_Ioi (0 : ℝ)) id (by fun_prop) (fun _ hx => hx)
    (fun x _ => by rw [hgrad]; exact one_ne_zero)).mpr
  intro x hx t ht
  simp [hgrad]

/-- G2. DERIVED for open convex U (hU,hconv). The test on b covers critical and zero levels. -/
theorem flatSystem_iff_closed_form {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    (G : ℝ) (ρ ψ : E → ℝ) :
    (∃ φ, FlatSystem G U ρ ψ φ) ↔ ContDiffOn ℝ 2 ψ U ∧
      (∀ x ∈ U, Laplacian.laplacian ψ x = -(4 * Real.pi * G * ρ x)) ∧
      ∃ b : E → E →L[ℝ] ℝ, ContDiffOn ℝ 1 b U ∧ ∀ x ∈ U,
        ‖b x‖ ^ 2 = 2 * ψ x ∧
        (∀ u v, fderiv ℝ ψ x u * b x v = fderiv ℝ ψ x v * b x u) ∧
        ∀ u v, fderiv ℝ b x u v = fderiv ℝ b x v u := by
  constructor
  · rintro ⟨φ, hψ, hφ, h⟩
    refine ⟨hψ, fun x hx => (h x hx).1, fderiv ℝ φ, ?_, fun x hx => ⟨?_, (h x hx).2.2, ?_⟩⟩
    · exact hU.contDiffOn_iff.mpr fun {x} hx =>
        (hφ.contDiffAt (hU.mem_nhds hx)).fderiv_right (by norm_num)
    · simpa only [gradient, LinearIsometryEquiv.norm_map] using (h x hx).2.1
    · exact (hφ.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by norm_num)
  · rintro ⟨hψ, hΔ, b, hb, h⟩
    obtain ⟨φ, hφ⟩ := hconv.exists_forall_hasFDerivAt_of_fderiv_symmetric hU
      (hb.differentiableOn (by norm_num)) (fun x hx => (h x hx).2.2)
    have hc : ContDiffOn ℝ 2 φ U := (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hU).mpr
      ⟨fun x hx => (hφ x hx).differentiableAt.differentiableWithinAt, by simp,
        hb.congr (fun x hx => (hφ x hx).fderiv)⟩
    refine ⟨φ, hψ, hc, fun x hx => ⟨hΔ x hx, ?_, ?_⟩⟩
    · simpa only [gradient, (hφ x hx).fderiv, LinearIsometryEquiv.norm_map] using (h x hx).1
    · simpa only [(hφ x hx).fderiv] using (h x hx).2.1

example : ∃ φ : ℝ → ℝ, FlatSystem 1 univ (fun _ => 0) (fun _ => 1 / 2) φ := by
  apply (flatSystem_iff_closed_form isOpen_univ convex_univ _ _ _).mpr
  refine ⟨contDiffOn_const, by simp [iteratedDeriv_succ], fun _ => ContinuousLinearMap.id ℝ ℝ, contDiffOn_const, ?_⟩
  intro x hx
  simp

/-- DERIVED on the open convex patch hU,hconv. hψ,hp,hr give C², positive, regular ψ. -/
theorem flatSystem_regular_iff {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    (G : ℝ) (ρ ψ : E → ℝ) (hψ : ContDiffOn ℝ 2 ψ U) (hp : ∀ x ∈ U, 0 < ψ x)
    (hr : ∀ x ∈ U, gradient ψ x ≠ 0) :
    (∃ φ, FlatSystem G U ρ ψ φ) ↔
    (∀ x ∈ U, Laplacian.laplacian ψ x = -(4 * Real.pi * G * ρ x)) ∧
      ∀ x ∈ U, ∀ t, fderiv ℝ ψ x t = 0 → fderiv ℝ (fun y => ‖gradient ψ y‖) x t = 0 := by
  constructor
  · rintro ⟨φ, _, hφ, he⟩
    refine ⟨fun x hx => (he x hx).1, fun x hx => ?_⟩
    apply unsigned_aligned_tangent hU hx ψ φ hψ (hφ.of_le (by norm_num)) hp hr
      (fun y hy => (he y hy).2.1)
    intro y hy u v
    simpa only [mul_comm] using (he y hy).2.2 v u
  · rintro ⟨hΔ, ht⟩
    obtain ⟨φ, h⟩ := (aligned_eikonal_iff hU hconv ψ hψ hp hr).mpr ht
    have hc : ContDiffOn ℝ 1 (alignedForm ψ) U := hU.contDiffOn_iff.mpr fun {x} hx => by
      have hcψ := hψ.contDiffAt (hU.mem_nhds hx)
      have hD := hcψ.fderiv_right (m := 1) (by norm_num)
      have hg : ContDiffAt ℝ 1 (gradient ψ) x :=
        (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x hD
      have h2 : ContDiffAt ℝ 1 (fun y => 2 * ψ y) x := contDiffAt_const.mul (hcψ.of_le (by norm_num))
      have hs := h2.sqrt (mul_ne_zero (by norm_num) (hp x hx).ne')
      exact (hs.fun_div (hg.norm ℝ (hr x hx)) (norm_ne_zero_iff.mpr (hr x hx))).fun_smul hD
    have hφ : ContDiffOn ℝ 2 φ U := (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hU).mpr
      ⟨fun x hx => (h x hx).1.differentiableAt.differentiableWithinAt, by simp,
        hc.congr (fun x hx => (h x hx).1.fderiv)⟩
    refine ⟨φ, hψ, hφ, fun x hx => ⟨hΔ x hx, (h x hx).2, fun u v => ?_⟩⟩
    rw [(h x hx).1.fderiv, alignedForm]
    simp only [smul_apply, smul_eq_mul]
    ring

/-- DERIVED. On a real interval the fundamental theorem of calculus gives both analytic inputs. -/
theorem local_primitive_real {U : Set ℝ} {z : ℝ} (hU : IsOpen U) (hz : z ∈ U)
    {f : ℝ → ℝ} (hf : ContinuousOn f U) :
    ∃ (D : Set ℝ) (u : ℝ → ℝ), IsOpen D ∧ z ∈ D ∧ D ⊆ U ∧
      ∀ x ∈ D, HasDerivAt u (f x) x := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  refine ⟨Metric.ball z r, fun x => ∫ y in z..x, f y, Metric.isOpen_ball,
    Metric.mem_ball_self hr, hsub, fun x hx => ?_⟩
  have hi := (convex_ball z r).ordConnected.uIcc_subset (Metric.mem_ball_self hr) hx
  exact intervalIntegral.integral_hasDerivAt_right ((hf.mono (hi.trans hsub)).intervalIntegrable)
    (ContinuousOn.stronglyMeasurableAtFilter hU hf x (hsub hx)) ((hf x (hsub hx)).continuousAt
      (hU.mem_nhds (hsub hx)))

/-! On any regular submersion chart the level coordinates give ∂φ/∂yᵢ=0,
so locally φ=H(ψ). The energy identity gives H′(ψ)²‖∇ψ‖²=2ψ.
The tangent test is equivalent to constancy of ‖∇ψ‖ on each connected
regular level component. A common value on different components needs
an additional equality. On nonconvex domains a global primitive requires
vanishing integrals around all loops. At ψ=0 the energy gives V=0.
At dψ=0 the wedge vanishes identically. In dimension zero, F=1.

Euclidean symmetry of the source is unnecessary. The injective source below
gives a kernel-checked example. In one distance coordinate the condition on the tangents to a level is empty, so every positive regular Poisson solution has such a witness (CHECK 3); there the question of symmetry does not arise. In two or more distance coordinates the answer rests on the written tube construction only (checked: section 7, point 2); with C²/2 < A < C²/2 + ε it also crosses Z inside the tube. In each dimension d≥2 the same conclusion
has a geometric construction on a connected patch. Take an asymmetric
smooth strictly convex body K and its thin outer tube 0<s=dist(·,K)<ε<A.
Put ψ=A−s, φ=−(2√2/3)(A−s)^(3/2). The normal has unit length, so these
satisfy alignment and energy. For positive G take ρ=Δs/(4πG)>0:
the normal displacement has tangent stretches 1+sκᵢ and Δs=Σκᵢ/(1+sκᵢ)
for the strictly positive outward principal curvatures. Rigid motions of
the tube preserve its inner boundary (enclosed volumes differ), hence K.
For an explicit K its support function on the sphere can be taken as
a₀ + Σ i uᵢ² + Σ (uᵢ³−3uᵢ/(d+2)), with distinct axis indices i and a₀
large enough for positive curvature. Distinct quadratic eigenvalues fix
the axes up to signs. Each nonzero odd axis harmonic fixes its sign;
translations contribute only degree one. This construction is a geometric
argument, separate from the formal one-dimensional counterexample. -/

/-- DERIVED membership construction with hG,ha positive. At every real z and every positive height a the injective density exp has a
smooth local Poisson/eikonal pair with regular ψ and dψ∧dφ=0. Every map
preserving this density on the patch fixes every point of the patch.
SPECIFIC: one distance coordinate. There the condition on the tangents to a level is empty, so every positive regular Poisson solution has a flat witness (CHECK 3); the injectivity of eˣ carries nothing about symmetry in two or more distance coordinates. -/
theorem regular_aligned_injective_source (z G a : ℝ) (hG : 0 < G) (ha : 0 < a) :
    let ρ := Real.exp
    let ψ := fun x => a + (4 * Real.pi * G) * (ρ z - ρ x)
    ∃ (D : Set ℝ) (φ : ℝ → ℝ), IsOpen D ∧ z ∈ D ∧ ψ z = a ∧
      ContDiffOn ℝ ∞ ψ D ∧ ContDiffOn ℝ ∞ φ D ∧
      (∀ x ∈ D, 0 < ρ x ∧ 0 < ψ x ∧ fderiv ℝ ψ x ≠ 0 ∧
        Laplacian.laplacian ψ x = -(4 * Real.pi * G) * ρ x ∧
        ‖gradient φ x‖^2 = 2 * ψ x ∧
        ∀ u v, fderiv ℝ ψ x u * fderiv ℝ φ x v = fderiv ℝ ψ x v * fderiv ℝ φ x u) ∧
      ∀ S : ℝ → ℝ, EqOn (ρ ∘ S) ρ D → EqOn S id D := by
  intro ρ ψ
  let κ := 4 * Real.pi * G
  have hk : 0 < κ := by dsimp [κ]; positivity
  have hψ : ContDiff ℝ ∞ ψ := by dsimp [ψ, ρ]; fun_prop
  have dψ (x) : HasDerivAt ψ (-κ * ρ x) x := by
    convert (((Real.hasDerivAt_exp x).const_sub (ρ z)).const_mul κ).const_add a using 1
    ring
  have dψfun : deriv ψ = fun x => -κ * ρ x := funext fun x => (dψ x).deriv
  let U := {x | 0 < ψ x}
  have hU : IsOpen U := isOpen_lt continuous_const hψ.continuous
  have hzψ : ψ z = a := by simp [ψ]
  have hz : z ∈ U := by change 0 < ψ z; rwa [hzψ]
  have hs : ContDiffOn ℝ ∞ (fun x => Real.sqrt (2 * ψ x)) U :=
    (contDiffOn_const.mul hψ.contDiffOn).sqrt (fun x hx => mul_ne_zero (by norm_num) (ne_of_gt hx))
  obtain ⟨D, φ, hD, hzD, hDU, hφ⟩ := local_primitive_real hU hz hs.continuousOn
  refine ⟨D, φ, hD, hzD, hzψ, hψ.contDiffOn, ?_, ?_, ?_⟩
  · exact (contDiffOn_infty_iff_deriv_of_isOpen hD).2
      ⟨fun x hx => (hφ x hx).differentiableAt.differentiableWithinAt,
        (hs.mono hDU).congr fun x hx => (hφ x hx).deriv⟩
  · intro x hx
    have hr : 0 < ρ x := Real.exp_pos _
    have hp : 0 < ψ x := hDU hx
    refine ⟨hr, hp, ?_, ?_, ?_, ?_⟩
    · intro h
      have hd := (dψ x).deriv
      rw [← fderiv_apply_one_eq_deriv, h] at hd
      exact (mul_ne_zero (neg_ne_zero.mpr hk.ne') hr.ne') hd.symm
    · rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one,
        dψfun, ((Real.hasDerivAt_exp x).const_mul (-κ)).deriv]
    · rw [gradient_eq_deriv', (hφ x hx).deriv, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
    · intro u v
      simp only [fderiv_eq_smul_deriv, smul_eq_mul]
      ring
  · exact fun S h x hx => Real.exp_injective (h hx)

/-- Nonempty two-sided HZ class. Every C≠0, positive G and specified z.
The regular Poisson level has both signs nearby since dψ(z)≠0. -/
example (z C G : ℝ) (hC : C ≠ 0) (hG : 0 < G) :
    ∃ (U : Set ℝ) (ψ φ : ℝ → ℝ), IsOpen U ∧ z ∈ U ∧
      FlatSystem G U Real.exp ψ φ ∧ ψ z = C^2/2 ∧ fderiv ℝ ψ z ≠ 0 ∧
      ∀ y ∈ U, HZAt (fun x => share C Euclidean (gradient φ x))
        (beta (fun _ => Euclidean) (gradient φ)) y := by
  obtain ⟨U, φ, ho, hz, hval, hψ, hφ, h, _⟩ :=
    regular_aligned_injective_source z G (C^2/2) hG (by positivity)
  let ψ := fun x => C^2/2 + (4 * Real.pi * G) * (Real.exp z - Real.exp x)
  have hp : ContDiffOn ℝ 2 ψ U := hψ.of_le (by simp)
  have hv : ContDiffOn ℝ 2 φ U := hφ.of_le (by simp)
  have sys : FlatSystem G U Real.exp ψ φ := by
    refine ⟨hp, hv, fun x hx => ?_⟩
    obtain ⟨_, _, _, hd, he, hw⟩ := h x hx
    exact ⟨by simpa only [neg_mul] using hd, he, hw⟩
  refine ⟨U, ψ, φ, ho, hz, sys, hval, (h z hz).2.2.1, fun y hy => ?_⟩
  exact (flat_hz_iff hC ho ψ φ hv (hp.differentiableOn (by norm_num))
    (fun x hx => (sys.2.2 x hx).2.1) hy).mpr (sys.2.2 y hy).2.2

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

end ExponentialSources

/-- DERIVED from hq,hρ,hunb by the harmonic mean-value theorem. Whole-plane source test. The prescribed source is the Laplacian of q in Poisson units.
Any candidate ψ makes ψ+q harmonic, with ψ≥0 by its energy equation. The harmonic
mean-value identity bounds every circle mean of q by the single value ψ(0)+q(0).
SPECIFIC: two distance coordinates, the whole plane. Alignment and HZ are not used: it excludes round two's k = 0 pair on the whole plane as well. -/
theorem no_flatSystem_plane_of_unbounded_circle_means (G : ℝ) (ρ q : ℂ → ℝ)
    (hq : ContDiff ℝ 2 q) (hρ : ∀ z, Laplacian.laplacian q z = 4 * Real.pi * G * ρ z)
    (hunb : ∀ M : ℝ, ∃ R : ℝ, M < Real.circleAverage q 0 R) :
    ¬ ∃ ψ φ, FlatSystem G Set.univ ρ ψ φ := by
  rintro ⟨ψ, φ, hψU, _, hfield⟩
  have hψ := contDiffOn_univ.mp hψU
  have hψq : ContDiff ℝ 2 (ψ + q) := hψ.add hq
  have hΔ (z : ℂ) : Laplacian.laplacian (ψ + q) z = 0 := by
    rw [hψ.contDiffAt.laplacian_add hq.contDiffAt, (hfield z trivial).1, hρ]
    ring
  obtain ⟨R, hR⟩ := hunb ((ψ + q) 0)
  have hharm : InnerProductSpace.HarmonicOnNhd (ψ + q) (Metric.closedBall 0 |R|) := by
    intro z _
    exact ⟨hψq.contDiffAt, Filter.Eventually.of_forall hΔ⟩
  have hle : Real.circleAverage q 0 R ≤ Real.circleAverage (ψ + q) 0 R := by
    apply Real.circleAverage_mono hq.continuous.continuousOn.circleIntegrable'
      hψq.continuous.continuousOn.circleIntegrable'
    intro z _
    have he := (hfield z trivial).2.1
    simp only [Pi.add_apply]
    linarith [sq_nonneg ‖gradient φ z‖]
  rw [hharm.circleAverage_eq] at hle
  exact (not_lt_of_ge hle) hR

/-- For the chosen source normalization, q(z)=‖z‖² yields the constant density 1/(πG). -/
example (G : ℝ) (hG : G ≠ 0) :
    ¬ ∃ ψ φ : ℂ → ℝ, FlatSystem G Set.univ (fun _ => (Real.pi * G)⁻¹) ψ φ := by
  apply no_flatSystem_plane_of_unbounded_circle_means G _ (fun z : ℂ => ‖z‖ ^ 2)
    (contDiff_norm_sq ℝ)
  · intro z
    have hΔ : Laplacian.laplacian (fun p : ℂ => ‖p‖ ^ 2) z = 4 := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
      simp only [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo,
        fderiv_norm_sq]
      rw [((innerSL ℝ (E := ℂ)).hasFDerivAt.const_smul (2 : ℕ)).fderiv]
      change (2 : ℕ) • inner ℝ (1 : ℂ) 1 + (2 : ℕ) • inner ℝ Complex.I Complex.I = 4
      norm_num [real_inner_self_eq_norm_sq]
    rw [hΔ]
    field_simp [hG, Real.pi_ne_zero]
  · intro M
    refine ⟨|M| + 1, ?_⟩
    have hcircle : Real.circleAverage (fun z : ℂ => ‖z‖ ^ 2) 0 (|M| + 1) = (|M| + 1) ^ 2 := by
      apply Real.circleAverage_const_on_circle
      intro z hz
      have hn : ‖z‖ = |M| + 1 := by
        simpa [Metric.mem_sphere, dist_zero_right, abs_of_nonneg (by positivity : 0 ≤ |M| + 1)] using hz
      rw [hn]
    rw [hcircle]
    nlinarith [le_abs_self M, abs_nonneg M, sq_nonneg |M|]

end FlatTest

/-- G3. DERIVED from the supplied exterior BRIDGE C6 ruler update hsplit.
hwork is the BRIDGE A1–A3/C1 calibration F=Γ⁻² for the chosen release
reference. Its instrument interpretation uses local SR (IMPORT). hc,hF
give the domain. The platform velocity covector is determined on
every direction, so HZ tests closedness of h(V,·) on the exterior. -/
theorem work_ruler_covector {C W : ℝ} (hc : C ≠ 0) (s h : Ruler E) (v : E)
    (hF : 0 < share C s v) (hwork : share C s v = (Real.exp (-W/C^2)^2)⁻¹)
    (hsplit : ∀ u z, h u z = s u z + s v u * s v z / (C^2 * share C s v)) :
    h v = (Real.exp (-W/C^2)^2) • s v := by
  ext z
  have hn : s v v = (1-share C s v)*C^2 := by simp [share, hc]
  have hd : h v z = s v z / share C s v := by
    rw [hsplit, hn]
    field_simp [hc, hF.ne']
    ring
  rw [hd, hwork]
  simp [div_eq_mul_inv, smul_eq_mul, mul_comm]

example (s : Ruler E) : s 0 = (Real.exp (-(0:ℝ)/1^2)^2) • s 0 :=
  work_ruler_covector one_ne_zero s s 0 (by simp [share]) (by simp [share]) (by simp)

/-- DERIVED product differentiation of exterior work rulers. hmatch is the
covector identity from BRIDGE, hd,ha are its calculus domain. -/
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

/-! HINT (msg_1228) “We already showed this, it's just f dot dr.”
Exterior matching uses the oriented carrier and its release reference with
Γ=exp(−W/C²). The identity gives b=F h(V,·). Differentiation gives
F db−dF∧b=F² d(h(V,·)), so the actual exterior covector h(V,·)/C²
must have a primitive for one shared time (zero periods globally).
On a two-sided region the matched positive C² σ and V must give the spatial
HZ equation and (C²/2)∫_B div(JQ)=4πG N_T(B) for every bounded measurable B,
with the source in the chosen e_C family's units and the appropriate cut
transport for evolving fields. This places the work rulers in the equations
without imposing flatness or alignment with dF away from its zero.
-/


section Comparison
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- DERIVED on the chosen e_C family's chart. hh,hw are the indicated
derivatives on the graph. -/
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

def along {Y : Type*} (H : ℝ → E → Y) (time : E → ℝ) := fun x => H (time x) x

/-- DERIVED chain rule at the same event. hw supplies the chart slope. -/
theorem split_slice_derivative {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (w : E → ℝ) (dw : Cov E) (t : ℝ) (x : E) (hw : HasFDerivAt w dw x)
    (H : ℝ × E → Y) (hH : DifferentiableAt ℝ H (t - w x, x)) (z : E) :
    fderiv ℝ (fun y => H (t - w y, y)) x z = fderiv ℝ (fun y => H (t - w x, y)) x z -
      dw z • fderiv ℝ H (t - w x, x) (1, 0) := by
  have h₁ := slice_derivative H w dw t 1 1 x z hH (by simpa using hw)
  have h₂ := (hH.hasFDerivAt.comp (f := fun y => (t-w x, y)) x
    (hasFDerivAt_prodMk_right (t-w x) x)).fderiv
  rw [h₁]
  change _ = fderiv ℝ (H ∘ fun y => (t - w x, y)) x z - _
  rw [h₂]
  have hd : (-(dw z / ((1 : ℝ)^2 * 1)), z) = ((0, z) : ℝ × E) - dw z • (1, 0) := by
    ext <;> simp
  rw [hd, map_sub, map_smul]
  rfl

example (t : ℝ) (w : Cov E) (x z : E) :
    fderiv ℝ (fun y => (t-w y, y)) x z = fderiv ℝ (fun y => (t-w x, y)) x z -
      w z • fderiv ℝ (id : ℝ × E → ℝ × E) (t - w x, x) (1, 0) :=
  split_slice_derivative w w t x w.hasFDerivAt id differentiableAt_id z

/-- DERIVED in the chosen e_C family's chart. hw,hF,hb are calculus
hypotheses on the two cuts at a common event. -/
theorem flux_slice_correction (C t : ℝ) (s : ℝ × E → Ruler E) (v : ℝ × E → E)
    (w : E → ℝ) (dw : Cov E) (x : E) (hw : HasFDerivAt w dw x)
    (hF : DifferentiableAt ℝ (fun p => share C (s p) (v p)) (t - w x, x))
    (hb : DifferentiableAt ℝ (fun p => s p (v p)) (t - w x, x)) :
    let g := fun y => (t - w y, y)
    let a := fun y => (t - w x, y)
    let Fₜ := fderiv ℝ (fun p => share C (s p) (v p)) (g x) (1, 0)
    let bₜ := fderiv ℝ (fun p => s p (v p)) (g x) (1, 0)
    Q C (s ∘ g) (v ∘ g) x - Q C (s ∘ a) (v ∘ a) x =
      (s (g x)).symm ((-Fₜ) • dw + (C^2)⁻¹ • (dw (v (g x)) • bₜ - bₜ (v (g x)) • dw)) := by
  intro g a Fₜ bₜ
  let F := fun p => share C (s p) (v p)
  let b := fun p => s p (v p)
  let u := v (g x)
  unfold Q
  change (s (g x)).symm _ - (s (g x)).symm _ = _
  rw [← map_sub]
  congr 1
  ext z
  change ((fderiv ℝ (F ∘ g) x z - (C^2)⁻¹ * ((fderiv ℝ (b ∘ g) x u) z - (fderiv ℝ (b ∘ g) x z) u)) -
    (fderiv ℝ (F ∘ a) x z - (C^2)⁻¹ * ((fderiv ℝ (b ∘ a) x u) z - (fderiv ℝ (b ∘ a) x z) u))) =
      -Fₜ * dw z + (C^2)⁻¹ * (dw u * bₜ z - bₜ u * dw z)
  dsimp only [Function.comp_def, g, a]
  rw [split_slice_derivative w dw t x hw F hF z, split_slice_derivative w dw t x hw b hb u,
    split_slice_derivative w dw t x hw b hb z]
  simp only [sub_apply, smul_apply, smul_eq_mul]
  dsimp only [Fₜ, bₜ, F, b]
  ring

example (C t : ℝ) (s : Ruler E) (v x : E) (w : Cov E) :
    let g := fun y => (t - w y, y)
    let a := fun y => (t - w x, y)
    Q C ((fun _ : ℝ × E => s) ∘ g) ((fun _ => v) ∘ g) x -
      Q C ((fun _ : ℝ × E => s) ∘ a) ((fun _ => v) ∘ a) x = 0 := by
  exact (flux_slice_correction C t (fun _ => s) (fun _ => v) w w x w.hasFDerivAt
    (differentiableAt_const _) (differentiableAt_const _)).trans (by simp)

def workVec (C : ℝ) (s : E → Ruler E) (v : E → E) (x : E) :=
  (C^2/2) • Q C s v x
def current (C : ℝ) (s : E → Ruler E) (v : E → E) (x : E) :=
  (J (s x)/2) • Q C s v x
def curvatureTotal (C : ℝ) (X : E → E) (B : Set E) := C^2 * ∫ x in B, div X x
def admissible (U : Set E) (X : E → E) :=
  (∀ x ∈ U, DifferentiableAt ℝ X x) ∧ Regions U fun B => IntegrableOn (div X) B

/-- B. Conditional transfer, empty beyond `exterior_iff`: with `hClock` and `hTotal` the two laws are equivalent for any numbers. At the event where the graph and the slice meet, `hClock` is Q_S = Q_T; with one time function that holds exactly where ∂_T F = 0 (`shared_flux_time_correction`). `hTotal` compares different events over the same labels: GAP (UNTRACED). -/
theorem evolving_iff {C G : ℝ} (hc : C ≠ 0) (U : Set E) (ho : IsOpen U)
    (s : ℝ → E → Ruler E) (v a : ℝ → E → E) (w : E → ℝ) (t T : ℝ)
    (M N : Set E → ℝ)
    : let ss := along s (fun x => t-w x)
      let vs := along v (fun x => t-w x)
      let as_ := along a (fun x => t-w x)
      ∀ (_hp : ∀ x ∈ U, 0 < share C (ss x) (vs x))
    (_hd : ∀ x ∈ U, DifferentiableAt ℝ (fun y => share C (ss y) (vs y)) x)
    (_hw : ∀ x ∈ U, ContDiffAt ℝ 2 w x)
    (_ht : ∀ x ∈ U, beta ss vs x = (C^2*share C (ss x) (vs x)) • fderiv ℝ w x)
    (_hsReg : admissible U (current C ss vs)) (_hnReg : admissible U (current C (s T) (v T)))
    (_hClock : ∀ x ∈ U, a T x - as_ x = workVec C (s T) (v T) x - workVec C ss vs x)
    (_hTotal : Regions U fun B =>
      curvatureTotal C (current C (s T) (v T)) B - curvatureTotal C (current C ss vs) B =
        4*Real.pi*G*(N B-M B)),
    platformLaw C G U (fun x => Real.sqrt (share C (ss x) (vs x))) ss vs as_ M ↔
      (∀ x ∈ U, a T x = workVec C (s T) (v T) x) ∧ familyTotals C G U (s T) (v T) N := by
  intro ss vs as_ hp hd hw ht hsReg hnReg hClock hTotal
  rw [exterior_iff hc U ho ss vs as_ M w hp hd hw ht]
  change ((∀ x ∈ U, as_ x = workVec C ss vs x) ∧ _) ↔ _
  apply and_congr
  · exact forall_congr' fun x => forall_congr' fun hx =>
      by
        have h := hClock x hx
        constructor <;> intro heq <;> rw [heq] at h
        · exact sub_left_inj.mp h
        · exact sub_right_inj.mp h
  · have transfer (B : Set E) (hB : B ⊆ U) (hb : Bornology.IsBounded B) (hm : MeasurableSet B) :
        curvatureTotal C (current C ss vs) B = 4*Real.pi*G*M B ↔
        curvatureTotal C (current C (s T) (v T)) B = 4*Real.pi*G*N B := by
      have h := hTotal B hB hb hm
      constructor <;> intro e <;> linarith
    constructor
    · intro h
      exact ⟨hnReg.1, fun B hB hb hm => ⟨hnReg.2 B hB hb hm,
        (transfer B hB hb hm).mp (h.2 B hB hb hm).2⟩⟩
    · intro h
      exact ⟨hsReg.1, fun B hB hb hm => ⟨hsReg.2 B hB hb hm,
        (transfer B hB hb hm).mpr (h.2 B hB hb hm).2⟩⟩

example (G t T : ℝ) :
    platformLaw 1 G (univ : Set E) (fun _ => 1) (fun _ => Euclidean)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) ↔
      (∀ x ∈ (univ : Set E), (0:E) = workVec 1 (fun _ => Euclidean) (fun _ => 0) x) ∧
        familyTotals 1 G (univ : Set E) (fun _ => Euclidean) (fun _ => 0) (fun _ => 0) := by
  have hreg : admissible (univ : Set E) (current 1 (fun _ => Euclidean) (fun _ => 0)) := by
    have h0 : current 1 (fun _ : E => Euclidean) (fun _ => 0) = fun _ => 0 := by
      funext x
      simp [current, Q, curlV, share]
    rw [h0]
    have hd : div (fun _ : E => (0:E)) = fun _ => 0 := by ext; simp [div]
    simp [admissible, Regions, hd]
  have h := (evolving_iff (E := E) (G := G) one_ne_zero univ isOpen_univ
      (fun _ _ => Euclidean) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) t T
      (fun _ => 0) (fun _ => 0) (by simp [along, share]) (by simp [along, share])
      (by fun_prop) (by simp [along, beta]) hreg hreg (by intro x _; exact (sub_self _).trans (sub_self _).symm)
      (by intro B _ _ _; simp only [sub_self, mul_zero]; exact sub_self _))
  convert h using 2 <;> ext <;> simp [along, share]
end Comparison

section SharedClock
variable [FiniteDimensional ℝ E]

/-- H. DERIVED for the common e_C family's T. hw,hF,hb,hv specify the calculus
at the meeting point. hshared is the one-time-function class. At the common event (t-w(x),x), C is nonzero and F is positive. The
spacetime derivatives of F, b and V exist there and w has derivative dw at
x. Along a time neighborhood at this fixed x the same dw satisfies
b=C² F dw. Both Q values use the actual spatial derivatives on their cuts. -/
theorem shared_flux_time_correction (C t : ℝ) (s : ℝ × E → Ruler E) (v : ℝ × E → E)
    (w : E → ℝ) (dw : Cov E) (x : E) (hC : C ≠ 0) (hw : HasFDerivAt w dw x)
    (hpos : 0 < share C (s (t - w x, x)) (v (t - w x, x)))
    (hF : DifferentiableAt ℝ (fun p => share C (s p) (v p)) (t - w x, x))
    (hb : DifferentiableAt ℝ (fun p => s p (v p)) (t - w x, x))
    (hv : DifferentiableAt ℝ v (t - w x, x))
    (hshared : ∀ᶠ T in 𝓝 (t - w x), s (T,x) (v (T,x)) =
      (C^2 * share C (s (T,x)) (v (T,x))) • dw) :
    let g := fun y => (t - w y, y)
    let a := fun y => (t - w x, y)
    let p := g x
    let F := fun y => share C (s y) (v y)
    let b := fun y => s y (v y)
    let Fₜ := fderiv ℝ F p (1, 0)
    let Vₜ := fderiv ℝ v p (1, 0)
    let qg := Q C (s ∘ g) (v ∘ g) x
    let qa := Q C (s ∘ a) (v ∘ a) x
    Fₜ = -(F p * b p Vₜ) / C^2 ∧
      qg - qa = (b p Vₜ / C^4) • v p ∧ (qg = qa ↔ Fₜ = 0) ∧
      ∀ A : E, A = (C^2/2) • qg →
        A = (C^2/2) • (qa + (b p Vₜ/C^4) • v p) ∧ (A = (C^2/2) • qa ↔ Fₜ = 0) := by
  intro g a p F b Fₜ Vₜ qg qa
  let T₀ := t - w x
  let timeLine := fun T : ℝ => (T, x)
  let bₜ := fderiv ℝ b p (1, 0)
  have lineDeriv : HasDerivAt timeLine ((1,0) : ℝ × E) T₀ :=
    (hasDerivAt_id T₀).prodMk (hasDerivAt_const T₀ x)
  have dF : HasDerivAt (F ∘ timeLine) Fₜ T₀ :=
    hF.hasFDerivAt.comp_hasDerivAt T₀ lineDeriv
  have db : HasDerivAt (b ∘ timeLine) bₜ T₀ :=
    hb.hasFDerivAt.comp_hasDerivAt T₀ lineDeriv
  have dV : HasDerivAt (v ∘ timeLine) Vₜ T₀ :=
    hv.hasFDerivAt.comp_hasDerivAt T₀ lineDeriv
  have shared : b ∘ timeLine =ᶠ[𝓝 T₀] fun T => (C^2 * F (timeLine T)) • dw := hshared
  have bval : b p = (C^2 * F p) • dw := shared.self_of_nhds
  have btval : bₜ = (C^2 * Fₜ) • dw :=
    (db.congr_of_eventuallyEq shared.symm).unique ((dF.const_mul (C^2)).smul_const dw)
  have normalization (T : ℝ) (h : b (timeLine T) = (C^2 * F (timeLine T)) • dw) :
      F (timeLine T) * (1 + dw (v (timeLine T))) = 1 := by
    have he := DFunLike.congr_fun h (v (timeLine T))
    change b (timeLine T) (v (timeLine T)) = C^2 * F (timeLine T) * dw (v (timeLine T)) at he
    have hdef : F (timeLine T) = 1 - b (timeLine T) (v (timeLine T)) / C^2 := rfl
    rw [he] at hdef
    field_simp [hC] at hdef
    nlinarith [mul_ne_zero hC hC]
  have normAt : F p * (1 + dw (v p)) = 1 := normalization T₀ bval
  have normNear : (fun T => F (timeLine T) * (1 + dw (v (timeLine T)))) =ᶠ[𝓝 T₀] fun _ => 1 :=
    shared.mono fun T h => normalization T h
  have dα := dw.hasFDerivAt.comp_hasDerivAt T₀ dV
  have dz := ((dF.mul (dα.const_add 1)).congr_of_eventuallyEq normNear.symm).unique
    (hasDerivAt_const T₀ (1 : ℝ))
  change Fₜ * (1 + dw (v p)) + F p * dw Vₜ = 0 at dz
  have df : Fₜ = -(F p * b p Vₜ) / C^2 := by
    rw [bval]
    simp only [smul_apply, smul_eq_mul]
    field_simp [hC]
    linear_combination (F p) * dz - Fₜ * normAt
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have delta := flux_slice_correction C t s v w dw x hw hF hb
  change qg - qa = (s p).symm ((-Fₜ) • dw +
    (C^2)⁻¹ • (dw (v p) • bₜ - bₜ (v p) • dw)) at delta
  have dq : qg - qa = (b p Vₜ / C^4) • v p := by
    rw [delta]
    apply (s p).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, map_smul]
    change _ = (b p Vₜ / C^4) • b p
    ext z
    rw [btval, df, bval]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    field_simp [hC]
    ring
  have bzero : v p = 0 → b p Vₜ = 0 := by
    intro he
    change s p (v p) Vₜ = 0
    simp [he]
  have clock : qg = qa ↔ Fₜ = 0 := by
    constructor
    · intro he
      have hz : (b p Vₜ / C^4) • v p = 0 := dq.symm.trans (sub_eq_zero.mpr he)
      rcases smul_eq_zero.mp hz with hz | hz
      · rw [df, (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero 4 hC)]
        simp
      · simp [df, bzero hz]
    · intro he
      have ha : F p * b p Vₜ = 0 := by
        have heq := df.symm.trans he
        exact neg_eq_zero.mp ((div_eq_zero_iff.mp heq).resolve_right (pow_ne_zero 2 hC))
      rw [(mul_eq_zero.mp ha).resolve_left hpos.ne', zero_div, zero_smul] at dq
      exact sub_eq_zero.mp dq
  refine ⟨df, dq, clock, fun A hA => ⟨?_, ?_⟩⟩
  · rw [hA, ← dq, add_sub_cancel]
  · rw [hA, ← clock]
    exact (smul_right_injective E (show C^2/2 ≠ 0 by positivity)).eq_iff

/-- A constant zero vector field and constant w meet the fixed-x hypotheses in any dimension. -/
example (t : ℝ) (s : Ruler E) (x : E) :
    Q 1 (fun _ => s) (fun _ => 0) x = Q 1 (fun _ => s) (fun _ => 0) x ↔
      fderiv ℝ (fun _ : ℝ × E => share 1 s 0) (t - 0, x) (1, 0) = 0 := by
  exact (shared_flux_time_correction 1 t (fun _ => s) (fun _ => 0) (fun _ => 0) 0 x
    one_ne_zero (hasFDerivAt_const _ _) (by simp [share]) (differentiableAt_const _)
    (differentiableAt_const _) (differentiableAt_const _) (by simp)).2.2.1

/-- Membership example, using exact dimensionless chart data. For C=1, w(x)=x and V(T,x)=1+T², a positive ruler with b=F dw
exists on the whole real line. At (1,0) the graph flux minus the slice flux is 4/3. -/
example :
    let v := fun p : ℝ × ℝ => 1 + p.1^2
    let g := fun y : ℝ => (1 - y, y)
    let a := fun y : ℝ => (1 - id (0 : ℝ), y)
    ∃ s : ℝ × ℝ → Ruler ℝ,
      (∀ (p : ℝ × ℝ) (u : ℝ), u ≠ 0 → 0 < s p u u) ∧
      (∀ p, s p (v p) = (share 1 (s p) (v p)) • ContinuousLinearMap.id ℝ ℝ) ∧
      Q 1 (s ∘ g) (v ∘ g) 0 - Q 1 (s ∘ a) (v ∘ a) 0 = 4/3 := by
  intro v g a
  let F := fun p : ℝ × ℝ => (1 + v p)⁻¹
  have vpos (p) : 0 < v p := by dsimp [v]; positivity
  have Fpos (p) : 0 < F p := by dsimp [F]; have := vpos p; positivity
  let s : ℝ × ℝ → Ruler ℝ := fun p =>
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (F p / v p) (div_pos (Fpos p) (vpos p)).ne')).trans Euclidean
  have eval (p : ℝ × ℝ) (u z : ℝ) : s p u z = (F p / v p) * u * z := by
    change z * (F p / v p * u) = _
    ring
  have shareVal (p) : share 1 (s p) (v p) = F p := by
    simp only [share, eval, one_pow, div_one]
    dsimp only [F]
    have hv := vpos p
    have hn : 1 + v p ≠ 0 := by linarith
    field_simp [hv.ne', hn]
    ring
  let α := ContinuousLinearMap.id ℝ ℝ
  have covVal (p) : s p (v p) = F p • α := by
    apply ContinuousLinearMap.ext
    intro z
    change s p (v p) z = F p * z
    rw [eval, div_mul_cancel₀ _ (vpos p).ne']
  refine ⟨s, (fun p u hu => ?_), (fun p => (covVal p).trans (by rw [shareVal])), ?_⟩
  · rw [eval]
    rw [mul_assoc]
    exact mul_pos (div_pos (Fpos p) (vpos p)) (mul_self_pos.mpr hu)
  · let p₀ : ℝ × ℝ := (1 - id 0, 0)
    have hV := (hasFDerivAt_fst (𝕜 := ℝ) (p := p₀)).pow 2 |>.const_add 1
    have hF : DifferentiableAt ℝ F p₀ :=
      (hV.differentiableAt.const_add 1).inv (by have := vpos p₀; linarith)
    have h := shared_flux_time_correction 1 1 s v id α 0 one_ne_zero (hasFDerivAt_id _)
      (by rw [shareVal]; exact Fpos _)
      (by simpa only [shareVal] using hF)
      (by simpa only [covVal] using (hF.smul_const α))
      hV.differentiableAt (Filter.Eventually.of_forall fun T => by simp [covVal, shareVal])
    have vt : (fderiv ℝ v p₀) (1,0) = 2 := by
      rw [show fderiv ℝ v p₀ = _ from hV.fderiv]
      norm_num [p₀]
    have dq := h.2.1
    change Q 1 (s ∘ g) (v ∘ g) 0 - Q 1 (s ∘ a) (v ∘ a) 0 =
        ((s p₀ (v p₀)) ((fderiv ℝ v p₀) (1,0)) / 1^4) • v p₀ at dq
    rw [dq, vt, covVal]
    norm_num [F, v, p₀, α]
end SharedClock

/-- I. DERIVED from BEYOND T4.1 on the chart of the family with he.
At fixed place t_s=e*t_A+c and T=t_s−w(x). The finite differences remove
the choice of time origin and test equality of rates on every interval. -/
theorem family_time {e : ℝ} (he : 0 < e) (w : E → ℝ) (c : ℝ) (x : E) :
    let T := fun a y => e*a + c - w y
    (∀ a b y, T b y - T a x = e*(b-a) - (w y-w x)) ∧
    ((∀ a b, T b x - T a x = b-a) ↔ e = 1) ∧
    ∀ a b, (T b x - T a x)/e = b-a := by
  dsimp only
  refine ⟨by intros; ring, ⟨fun h => ?_, ?_⟩, fun a b => ?_⟩
  · have := h 0 1
    linarith
  · rintro rfl
    intros
    ring
  · field_simp [he.ne']
    ring

example (w : E → ℝ) (c : ℝ) (x : E) :
    ∀ a b : ℝ, (1*b+c-w x)-(1*a+c-w x) = b-a :=
  ((family_time one_pos w c x).2.1).mpr rfl

/-! A uses the carrier-rest conversion Arest=e_C rest(T,B) on matched
events (BRIDGE C2/F2). The full conversion still requires
Aother=e_C other(T,B) and transport for different cuts, as in amount_bridge.
N_T is the sum of the two supplied readings. B and H use the T of this same
family. At release at rest at infinite distance γ=1 and f_A=1, so e_C=γf_A=1.
The rate test in I includes every positive e_C. At equal T, e_C Δt_A=Δw.
For two families at one event, (T₂+w₂−c₂)/e₂=(T₁+w₁−c₁)/e₁=t_A.
-/

/-- HINT (msg_864, msg_1399). Positive least length in length units.
AN-3 supplies no measured value. -/
structure GrainScale where
  ℓ : ℝ
  positive : 0 < ℓ

/-- DERIVED. Conjunct (i) restates hs. Conjunct (ii) uses compactness
in a proper metric space. Distinct sites at one moment separated by ℓ
(hs) is UNTRACED as physics. MCS (25) concerns successive configurations. -/
theorem grain_sites {X : Type*} [MetricSpace X] [ProperSpace X] (S : Set X)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hs : S.Pairwise fun x y => ℓ ≤ dist x y) :
    (∀ (T : Type) (p q : T → S) (t : T), dist (p t : X) (q t : X) < ℓ ↔ p t = q t) ∧
      ∀ B : Set X, Bornology.IsBounded B → (S ∩ B).Finite := by
  refine ⟨fun T p q t => ⟨fun h => ?_, fun h => by simpa [h]⟩, fun B hb => ?_⟩
  · by_contra hne
    exact h.not_ge (hs (p t).property (q t).property (fun h => hne (Subtype.ext h)))
  · obtain ⟨K, hK, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded
      (hb.isCompact_closure.totallyBounded.subset (inter_subset_right.trans subset_closure)) ℓ hℓ
    apply hfin.subset
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover hx)
    have he : x = y := by
      by_contra hne
      exact (Metric.mem_ball.mp hxy).not_ge (hs hx.1 (hK hy).1 hne)
    exact he ▸ hy

example (grain : GrainScale) (B : Set ℝ) (hb : Bornology.IsBounded B) :
    (({0, grain.ℓ} : Set ℝ) ∩ B).Finite := by
  apply (grain_sites {0, grain.ℓ} grain.positive ?_).2 B hb
  simp [Set.pairwise_insert, Real.dist_eq, abs_of_pos grain.positive]

/-- J. The conjunction of `grain_sites` (ii) (finiteness, on the separation `hs`, UNTRACED as physics) and the sign algebra of round two's `potential_threshold`, which holds for every two sites; the hypothesis `link` is not used. It relates no site to another. -/
theorem grain_far_side {X : Type*} [MetricSpace X] [ProperSpace X]
    (S : Set X) (grain : GrainScale) (hs : S.Pairwise fun x y => grain.ℓ ≤ dist x y)
    {C : ℝ} (hc : C ≠ 0) (v : S → E) (link : S → S → Prop) :
    (∀ B : Set X, Bornology.IsBounded B → (S ∩ B).Finite) ∧
    ∀ i j, link i j →
      (0 < 1-‖v i‖^2/C^2 ∧ 1-‖v j‖^2/C^2 < 0 ↔
        ‖v i‖^2/2 < C^2/2 ∧ C^2/2 < ‖v j‖^2/2) := by
  refine ⟨(grain_sites S grain.positive hs).2, fun i j _ => ?_⟩
  have hC := sq_pos_of_ne_zero hc
  rw [sub_pos, div_lt_one hC, sub_neg, one_lt_div hC]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

example (grain : GrainScale) (B : Set ℝ) (hb : Bornology.IsBounded B) :
    (({0, grain.ℓ} : Set ℝ) ∩ B).Finite := by
  apply (grain_far_side {0, grain.ℓ} grain ?_ one_ne_zero
    (fun i => (i.val : ℝ)) (fun i j => i ≠ j)).1 B hb
  simp [Set.pairwise_insert, Real.dist_eq, abs_of_pos grain.positive]

/-! ### Appendix D. Open gaps and what would close each

-- GAP: F. The value of the conditional vector on the far side needs the HZ defect
to vanish there or other data determining the vector. Exterior HZ and its
continuous trace give the boundary equation. The smooth turned velocities
in F2 distinguish these two statements. HZ does not assert a regional balance.
-- GAP: G. The arbitrary-source construction of ROUND2 solves the k=0 equation for a
supplied density with freely chosen zero. A physical witness needs the work
rulers and oriented velocity of the exterior family, compatible two-sided
jets satisfying HZ, and the measured regional source on the same cuts.
-- GAP: for an arbitrary distribution. (1) On the platforms' side, d(h(V, ·)) = 0 holds in the class of Document 6, 3.4 (ii); an arrangement outside it has no single time shared with the platforms there (t3 (d): flat rulers, V = Ω(−y, x, 0), d(h(V, ·))(e_x, e_y) = 2C⁴Ω/(C² − Ω²(x² + y²))² ≠ 0). (2) Matching needs the platforms' rulers h on that side for an arbitrary distribution (NU-1) and the source N_T on the family's moments (NU-8). (3) At Z and past it h(V, ·) = b/F has no value; the condition there is on σ and V: F db = dF∧b (R = 0 for the value of the forms).
H. Given the platform clock step at every moment, a=(C²/2)(Q_T+
σ(V,∂_T V)V/C⁴) at each shared event of the chosen e_C family. The regional
transport K_T(B)−K_S(B)=4πG(N_T(B)−M_S(B)) needs a derivation for each
bounded region, including the interaction entries that its boundary cuts.
-- GAP: H. Derive that regional identity from physical transport and the source reading.
P-09, BRIDGE D7/G8 and NU-8 supply neither this transport nor a changing
platform clock law. The graph at each event has t=T+w(x).
J. HINT (msg_1399) “Remember that the universe is granular. The math will break if we try to do this over a consinious universe.”
-- GAP: derive the grain operator (adjacency, weights and volumes), boundary
-- data, transport of velocity along links, and the full regional source
-- conversion. Finiteness and endpoint signs use none of these inputs.
-- STOP: assigning a platform work integral at F=0 changes its domain.
-- STOP: inserting spatial field equations to select σ adds an outside law.

Premise table and law list. Each row names what the result rests on.
| Input | Provenance | Use or outstanding decision |
|---|---|---|
| Split, positive exterior share, one w | DERIVED in Document 6 §3.4(ii) | Exterior HZ; differentiated in F. |
| C¹ fields or continuous defect trace | IMPORT: calculus/topology; UNTRACED as physical matching | Closure in F2. |
| HZ on both sides; compatible regular σ,V | UNTRACED, HC in BEYOND §2.2 | Qk=Q and regular-zero alignment on D. Review. The value of the forms needs only R = 0 (also UNTRACED past Z). |
| A3.1–4, SA-4 | UNTRACED to the objects here, GRPROMPT §4 | Observer accounts and every-moment interpretation. |
| H-P; D12 | UNTRACED formulation of HINT; D12 reported OBSERVED, LAW P10 | LAW (T) DERIVED on these inputs. Normalization outside dimension three UNTRACED. |
| ψ,ρ and Euclidean rulers | flat witness class in CHECK2 | G tests supplied data; identifying ρ with the measurement is UNTRACED (NU-8). |
| Poincaré, submersion, harmonic mean and shape operator | Poincaré on convex sets and the harmonic mean value: proved in Mathlib; charts of a submersion, the parallel-surface Laplacian, independence of exponentials: written only (the `sorry`) | G. The local exponential-source proof has a Lean gap. |
| Work integral and local rod comparison | BRIDGE A,C,D; local SR IMPORT (L2) | G3 derives a compatibility test for the given oriented work rulers. d(h(V, ·)) = 0 holds in the class of row 1 only (t3 (d)). |
| Platform clock step | DERIVED on A3.1–2 in the still class; changing form UNTRACED | H gives the holding vector conditional on the platform step. |
| Single chart t_s=T+w, common e_C | BEYOND T4.1 with HZ, exterior normalization, DERIVED for that class | B,H,I. Family identification in msg_611/1397 is HINT. |
| Native N_T, event transport, cut groupings | UNTRACED, NU-8 and P-09 | Regional transfer in B remains conditional. |
| Least length; distinct sites ℓ apart at a moment | HINT; same-moment separation UNTRACED (CHECK2) | J finiteness uses properness and separation. Review. |
| Observed velocities and links | supplied data; sign relation DERIVED | J. Physical velocity transport, boundary, operator and source are open. |
| a smooth strictly convex body K and its tube; the positive spanning exponential sums | data of a membership construction and of a counterexample class | neither carries physics |

The comparison premise of BEYOND §9(b) is one description on both sides.
A direct test of H is to compare the holding vector and the two reconstructed
Q values at coincident events with measured ∂_T F. No path law for B or for
light enters these theorems. HP for those paths is UNTRACED past Z.
-/
end PastZero.Round3

#print axioms PastZero.Round3.shared_time_curl
#print axioms PastZero.Round3.flux_cancel
#print axioms PastZero.Round3.clock_and_current
#print axioms PastZero.Round3.exterior_iff
#print axioms PastZero.Round3.hz_forms
#print axioms PastZero.Round3.exterior_hz
#print axioms PastZero.Round3.hz_trace
#print axioms PastZero.Round3.continuous_extensions
#print axioms PastZero.Round3.flat_hz_iff
#print axioms PastZero.Round3.aligned_derivatives
#print axioms PastZero.Round3.aligned_eikonal_iff
#print axioms PastZero.Round3.aligned_sign_at
#print axioms PastZero.Round3.unsigned_aligned_tangent
#print axioms PastZero.Round3.flatSystem_iff_closed_form
#print axioms PastZero.Round3.flatSystem_regular_iff
#print axioms PastZero.Round3.local_primitive_real
#print axioms PastZero.Round3.regular_aligned_injective_source
#print axioms PastZero.Round3.expSource_strict_midpoint
#print axioms PastZero.Round3.no_flatSystem_plane_of_unbounded_circle_means
#print axioms PastZero.Round3.work_ruler_covector
#print axioms PastZero.Round3.work_ruler_defect
#print axioms PastZero.Round3.slice_derivative
#print axioms PastZero.Round3.split_slice_derivative
#print axioms PastZero.Round3.flux_slice_correction
#print axioms PastZero.Round3.evolving_iff
#print axioms PastZero.Round3.shared_flux_time_correction
#print axioms PastZero.Round3.family_time
#print axioms PastZero.Round3.grain_sites
#print axioms PastZero.Round3.grain_far_side
