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
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.MetricSpace.Bounded
/-!
HINT (msg_1283) "We used frame C to infer what happens at frame A after it crosses".
A supplies the far time, P uses a platform, C names the family and B the passing body
or ray. In formulas C is the speed. HINT (msg_1397) "1. Yes, because it seems like this is what I previously said." The question answered concerned the native moment T.
Requires A3, SA-4, LAW and BRIDGE on their stated domains. Already proved:
exterior equivalence, slice chain rule, native clock (ROUND1). Exports A–E below. The Round 1 declarations
below keep their original names and statements. Each example only checks membership.

GAP (placed copy, 5 December 2026). Codex's draft declared, after `aligned_closed_iff`,
the theorem `classical_local_analysis [Nontrivial E] : LocalSmoothPoisson E ∧ LocalEikonal E`,
proved by `sorry`. It is not in this placed copy; no other declaration used it. Codex's words,
its docstring: "IMPORT, mathematics: a theorem of analysis not in Mathlib in this form.
Localize the smooth source by a cutoff equal to one near z. Convolve with
the fundamental solution of Δ to obtain the local smooth Poisson solution
(Evans, Partial Differential Equations, §2.2). For the eikonal, launch the
characteristic system X'=P, P'=∇ψ normally from the hyperplane through z
perpendicular to p. Set P(y,0)=√(2ψ(y))p/‖p‖ and S(y,0)=0, S'=‖P‖².
The Hamiltonian ‖P‖²/2−ψ stays zero. For initial tangential variation δ,
∂t(δS−P·δX)=δ(‖P‖²/2−ψ)=0. Together with S'=P·X' this gives dS=P·dX.
The transverse initial P makes the projection locally invertible (Evans §3.2).
For C^k data its inverse and P are C^(k−1), hence the potential is C^k.
The general-dimensional formalizations are isolated here. No subsequent proof uses
this declaration; the two analytic inputs stay visible in theorem signatures."
Codex's words, its proof: "GAP: formalize local Poisson inversion and the noncharacteristic
eikonal theorem in E." The theorems that need the two statements take them as the named
hypotheses hP and hE (`flat_local_existence`, `flat_crossing_totals`, `positive_local_eikonal`);
on ℝ both are proved (`real_local_analysis`).
-/
noncomputable section
open Filter Set MeasureTheory
set_option linter.unusedSectionVars false
open scoped Topology InnerProductSpace
namespace PastZero.Round2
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
hp is the platform domain. `ht` is HZ on U (BEYOND 2.2: on the side of the platforms, the class of Document 6, 3.4 (ii), no term joining the time and a place), with one single-valued w on U (zero periods). It holds by construction for a family built from such a description by B2's split. σ and V are functions of the place only. The conclusion transports both the independently measured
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
end Regional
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

/-- A3.1, SA-4 (UNTRACED as three-object laws). Regional inputs at T include
each contribution once. The second input includes kinetic energy, radiation,
interactions and all other entries outside the carrier-rest account. Both
are in family units. Regional totals allow a grouping cut by the boundary. -/
def N_T (rest other : ℝ → Set E → ℝ) (T : ℝ) (B : Set E) := rest T B + other T B

/-- DERIVED from the pointwise rest-energy reading in BRIDGE C2/F2 (local
SR, IMPORT). hScale is the common exterior normalization. Integrating over
the same carrier-rest entries proves the regional rest conversion used below,
including signs and arbitrary measures. -/
theorem rest_total {I : Type*} [MeasurableSpace I] (μ : Measure I) (e : ℝ)
    (f γ r : I → ℝ) (hScale : ∀ᵐ i ∂μ, γ i * f i = e) :
    (∫ i, f i * (γ i * r i) ∂μ) = e * ∫ i, r i ∂μ := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hScale] with i hi
  rw [← hi]
  ring

example (r : ℝ → ℝ) : (∫ i, (1:ℝ) * (1 * r i)) = 1 * ∫ i, r i :=
  rest_total volume 1 (fun _ => 1) (fun _ => 1) r (by simp)

/-- DERIVED on F2 and the platform conversion A3.2. hRest is F2 composed
with A3.1 over the carrier-rest entries for the same events, with common e.
hF is the exterior clock domain. For differing cuts, transport the rest
entries before applying hRest. The equality computes the
complete discrepancy. Its vanishing is exactly the remaining conversion. -/
theorem amount_bridge (rest other : ℝ → Set E → ℝ) (T : ℝ) (B : Set E)
    {e F : ℝ} (he : 0 < e) (hF : 0 < F) (Arest Aother : ℝ)
    (hRest : Arest = e * rest T B) :
    (Arest + Aother) / (e * Real.sqrt F) =
      (N_T rest other T B + (Aother / e - other T B)) / Real.sqrt F ∧
    ((Arest + Aother) / (e * Real.sqrt F) = N_T rest other T B / Real.sqrt F ↔
      Aother = e * other T B) := by
  subst Arest
  have hs := (Real.sqrt_pos.mpr hF).ne'
  constructor
  · unfold N_T
    field_simp
    ring
  · unfold N_T
    field_simp
    constructor <;> intro h <;> linarith

example (r o : ℝ → Set E → ℝ) (T : ℝ) (B : Set E) (p : ℝ) :
    (r T B + p) / (1 * Real.sqrt 1) =
      (N_T r o T B + (p / 1 - o T B)) / Real.sqrt 1 :=
  (amount_bridge r o T B one_pos one_pos _ p (one_mul _).symm).1

/-- Candidate fixed-T law for every time, with measured source in native units.
UNTRACED as a physical equation for evolving fields (LAW §7, BRIDGE G8). -/
def onSharedTime [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (C G : ℝ) (U : Set E) (s : ℝ → E → Ruler E) (v : ℝ → E → E)
    (N : ℝ → Set E → ℝ) := ∀ T, familyTotals C G U (s T) (v T) (N T)

section Comparison
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Compare either the graph T=t-w(x) of a platform moment, or a constant
T slice. These are independent substitutions into the same space-time fields. -/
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

/-- DERIVED full correction from hw and the two differentiabilities hF,hb. -/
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

/-- The two values tested independently, before imposing either law. -/
def workVec (C : ℝ) (s : E → Ruler E) (v : E → E) (x : E) :=
  (C^2/2) • Q C s v x
def current (C : ℝ) (s : E → Ruler E) (v : E → E) (x : E) :=
  (J (s x)/2) • Q C s v x
def curvatureTotal (C : ℝ) (X : E → E) (B : Set E) := C^2 * ∫ x in B, div X x
def admissible (U : Set E) (X : E → E) :=
  (∀ x ∈ U, DifferentiableAt ℝ X x) ∧ Regions U fun B => IntegrableOn (div X) B

/-- GAP (conditional transfer). With `hClock` and `hTotal` the conclusion follows from `exterior_iff` on the graph by subtraction; what is not assumed is `exterior_iff`'s content only. At the event where the graph and the slice meet, a_T = a_S (one platform, one event), so `hClock` there is Q_T = Q_S: with `ht` at the event, (1 − F)∂_T b + σ(V, ∂_T V)·b/C² = 0; with one time function t_s = T + w(x), σ(V, ∂_T V) = 0, that is ∂_T F = 0 (s2). If the platforms' clock step holds at every platform moment, `hClock` on U is this condition at every event of the slice, not an input that evolution supplies. -/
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
/-- DERIVED dimensional endpoint. In a space with one place every velocity
vanishes and every ruler gives share one. A transverse zero requires a
nonzero spatial direction, independently of which source is proposed. -/
theorem trivial_space_share [Subsingleton E] (C : ℝ) (s : Ruler E) (v : E) :
    share C s v = 1 := by simp [Subsingleton.elim v 0, share]

example : share 1 (Euclidean (E := EuclideanSpace ℝ (Fin 0))) 0 = 1 :=
  trivial_space_share _ _ _


section Flat
open scoped ContDiff
variable [FiniteDimensional ℝ E]
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

/-- DERIVED on the open set ho. hv identifies the gradient and he its energy. Hessian symmetry cancels db. -/
theorem flat_gradient_flux {U : Set E} (ho : IsOpen U) (C : ℝ)
    (φ ψ : E → ℝ) (v : E → E) (hφ : ContDiffOn ℝ 2 φ U)
    (hv : EqOn v (gradient φ) U) (hψ : DifferentiableOn ℝ ψ U)
    (he : ∀ y ∈ U, ψ y = ‖v y‖ ^ 2 / 2) {x : E} (hx : x ∈ U) :
    (∀ u, curlV (beta (fun _ => Euclidean) v) x u = 0) ∧
    Q C (fun _ => Euclidean) v x = (-2 / C^2) • gradient ψ x := by
  have hb : beta (fun _ => Euclidean) v =ᶠ[𝓝 x] fderiv ℝ φ :=
    (ho.eventually_mem hx).mono fun y hy => by
      change (InnerProductSpace.toDual ℝ E) (v y) = _
      rw [hv hy, toDual_gradient]
  have hs := ((hφ x hx).contDiffAt (ho.mem_nhds hx)).isSymmSndFDerivAt (by norm_num)
  have hcurl (u : E) : curlV (beta (fun _ => Euclidean) v) x u = 0 := by
    ext z
    simp [curlV, hb.fderiv_eq, hs.eq u z, ContinuousLinearMap.flip_apply]
  refine ⟨hcurl, ?_⟩
  have hshare : (fun y => share C Euclidean (v y)) =ᶠ[𝓝 x] fun y => 1 + (-2 / C^2) * ψ y :=
    (ho.eventually_mem hx).mono fun y hy => by
      change 1 - inner ℝ (v y) (v y) / C ^ 2 = 1 + (-2 / C^2) * ψ y
      rw [he y hy]
      rw [real_inner_self_eq_norm_sq]
      ring
  have hd := ((hasFDerivAt_const (1 : ℝ) x).add
    (((hψ x hx).differentiableAt (ho.mem_nhds hx)).hasFDerivAt.const_mul (-2 / C^2))).fderiv
  change fderiv ℝ (fun y => 1 + (-2 / C^2) * ψ y) x = _ at hd
  simp only [Q, hcurl, smul_zero, sub_zero, hshare.fderiv_eq, hd, zero_add, map_smul]
  rfl

/-- DERIVED by tracing the derivative of Q; hψ gives the second derivative. -/
theorem flat_gradient_divergence {U : Set E} (ho : IsOpen U) {C : ℝ} (hc : C ≠ 0)
    (φ ψ : E → ℝ) (v : E → E) (hφ : ContDiffOn ℝ 2 φ U)
    (hv : EqOn v (gradient φ) U) (hψ : ContDiffOn ℝ 2 ψ U)
    (he : ∀ y ∈ U, ψ y = ‖v y‖ ^ 2 / 2) {x : E} (hx : x ∈ U) :
    DifferentiableAt ℝ (Q C (fun _ => Euclidean) v) x ∧
    (C^2 / 2) * div (Q C (fun _ => Euclidean) v) x = -Laplacian.laplacian ψ x := by
  have hq : Q C (fun _ => Euclidean) v =ᶠ[𝓝 x] fun y => (-2 / C^2) • gradient ψ y :=
    (ho.eventually_mem hx).mono fun _ hy =>
      (flat_gradient_flux ho C φ ψ v hφ hv (hψ.differentiableOn (by norm_num)) he hy).2
  have hd := (((hψ x hx).contDiffAt (ho.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let R := (Euclidean (E := E)).symm.toContinuousLinearMap
  have hg : HasFDerivAt (gradient ψ) (R.comp (fderiv ℝ (fderiv ℝ ψ) x)) x :=
    R.hasFDerivAt.comp x hd.hasFDerivAt
  refine ⟨hq.differentiableAt_iff.mpr (hg.differentiableAt.const_smul _), ?_⟩
  have ht : div (gradient ψ) x = Laplacian.laplacian ψ x := by
    rw [div, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E),
      InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, hg.fderiv]
    apply Fintype.sum_congr
    intro i
    rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
    change inner ℝ _ (Euclidean.symm _) = _
    rw [real_inner_comm]
    change Euclidean (Euclidean.symm _) _ = _
    rw [Euclidean.apply_symm_apply]
    rfl
  rw [← ht, div, hq.fderiv_eq, fderiv_fun_const_smul hg.differentiableAt]
  change C^2 / 2 * LinearMap.trace ℝ E ((-2 / C^2) • (fderiv ℝ (gradient ψ) x).toLinearMap) = _
  rw [map_smul, smul_eq_mul, div]
  field_simp

variable [MeasurableSpace E] [BorelSpace E]

/-- DERIVED from hp (Poisson) and hn (integrability through bounded regions); the conclusion supplies all regional balances. -/
theorem flat_poisson_totals {U : Set E} (ho : IsOpen U) {C : ℝ} (hc : C ≠ 0) (G : ℝ)
    (φ ψ n : E → ℝ) (v : E → E) (hφ : ContDiffOn ℝ 2 φ U)
    (hv : EqOn v (gradient φ) U) (hψ : ContDiffOn ℝ 2 ψ U)
    (he : ∀ y ∈ U, ψ y = ‖v y‖ ^ 2 / 2)
    (hp : ∀ y ∈ U, -Laplacian.laplacian ψ y = 4 * Real.pi * G * n y)
    (hn : LocallyIntegrable n (volume.restrict U)) :
    familyTotals C G U (fun _ => Euclidean) v (fun B => ∫ y in B, n y) := by
  let q := Q C (fun _ => Euclidean) v
  have hj : J (Euclidean (E := E)) = 1 := by
    unfold J
    simp only [ContinuousLinearEquiv.self_trans_symm]
    change Real.sqrt (LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)) = 1
    simp
  have h (x : E) (hx : x ∈ U) := flat_gradient_divergence ho hc φ ψ v hφ hv hψ he hx
  change currentTotals C G U (fun x => (J Euclidean / 2) • q x) _
  rw [hj]
  refine ⟨fun x hx => (h x hx).1.const_smul _, ?_⟩
  intro B hb hbd hm
  have ha (x : E) (hx : x ∈ B) :
      div (fun y => (1 / 2 : ℝ) • q y) x = (4 * Real.pi * G / C^2) * n x := by
    rw [div, fderiv_fun_const_smul (h x (hb hx)).1]
    change LinearMap.trace ℝ E ((1 / 2 : ℝ) • (fderiv ℝ q x).toLinearMap) = _
    rw [map_smul, smul_eq_mul]
    have heq := (h x (hb hx)).2.trans (hp x (hb hx))
    change (C ^ 2 / 2) * LinearMap.trace ℝ E (fderiv ℝ q x).toLinearMap = _ at heq
    field_simp
    linear_combination 2 * heq
  have hi := (hn.integrableOn_isCompact hbd.isCompact_closure).mono_set subset_closure
  have hi' : IntegrableOn n B := by
    simpa only [IntegrableOn, Measure.restrict_restrict_of_subset hb] using hi
  refine ⟨(integrableOn_congr_fun ha hm).mpr (hi'.const_mul _), ?_⟩
  rw [setIntegral_congr_fun hm ha, integral_const_mul]
  field_simp

example (C : ℝ) (x : E) :
    (∀ u, curlV (beta (fun _ => Euclidean) (fun _ : E => 0)) x u = 0) ∧
    Q C (fun _ => Euclidean) (fun _ : E => 0) x =
      (-2 / C^2) • gradient (fun _ : E => (0 : ℝ)) x :=
  flat_gradient_flux isOpen_univ C (fun _ => 0) (fun _ => 0) (fun _ => 0)
    contDiffOn_const (by intro y _; simp) (differentiableOn_const _) (by simp) (mem_univ x)

example (x : E) : (1:ℝ)^2 / 2 * div (Q 1 (fun _ => Euclidean) (fun _ : E => 0)) x =
    -Laplacian.laplacian (fun _ : E => (0 : ℝ)) x :=
  (flat_gradient_divergence isOpen_univ one_ne_zero (fun _ => 0) (fun _ => 0) (fun _ => 0)
    contDiffOn_const (by intro y _; simp) contDiffOn_const (by simp) (mem_univ x)).2

example (G : ℝ) : familyTotals 1 G (univ : Set E) (fun _ => Euclidean) (fun _ => 0)
    (fun B => ∫ _ in B, (0 : ℝ)) :=
  flat_poisson_totals isOpen_univ one_ne_zero G (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) contDiffOn_const (by intro y _; simp) contDiffOn_const (by simp)
    (by simp) locallyIntegrable_zero


/-- DERIVED. The threshold for each of the three signs, with exact normalization. -/
theorem potential_threshold {C : ℝ} (hC : C ≠ 0) (p : ℝ) :
    (0 < 1 - 2*p/C^2 ↔ p < C^2/2) ∧
    (1 - 2*p/C^2 = 0 ↔ p = C^2/2) ∧
    (1 - 2*p/C^2 < 0 ↔ C^2/2 < p) := by
  have hs : 0 < C^2 := sq_pos_of_ne_zero hC
  constructor
  · rw [sub_pos, div_lt_iff₀ hs]
    constructor <;> intro h <;> linarith
  constructor
  · rw [sub_eq_zero, eq_div_iff hs.ne']
    constructor <;> intro h <;> linarith
  · rw [sub_neg, lt_div_iff₀ hs]
    constructor <;> intro h <;> linarith

example : (1 - 2*(2:ℝ)/2^2 = 0 ↔ (2:ℝ) = 2^2/2) :=
  (potential_threshold (C := 2) (by norm_num) 2).2.1

/-- DERIVED. Fermat's theorem supplies the two strict signs in each neighborhood of a regular level. -/
theorem regular_share_crossing {C : ℝ} (hC : C ≠ 0) (ψ : E → ℝ) (z : E)
    (hz : ψ z = C^2/2) (hreg : fderiv ℝ ψ z ≠ 0) :
    (1 - 2*ψ z/C^2 = 0) ∧ ∀ U ∈ 𝓝 z,
      (∃ x ∈ U, 0 < 1 - 2*ψ x/C^2) ∧ (∃ x ∈ U, 1 - 2*ψ x/C^2 < 0) := by
  refine ⟨(potential_threshold hC _).2.1.mpr hz, fun U hU => ⟨?_, ?_⟩⟩
  · by_contra! hn
    apply hreg
    apply IsLocalMin.fderiv_eq_zero
    filter_upwards [hU] with x hx
    rw [hz]
    exact le_of_not_gt fun h => (not_lt_of_ge (hn x hx)) ((potential_threshold hC _).1.mpr h)
  · by_contra! hn
    apply hreg
    apply IsLocalMax.fderiv_eq_zero
    filter_upwards [hU] with x hx
    rw [hz]
    exact le_of_not_gt fun h => (not_lt_of_ge (hn x hx)) ((potential_threshold hC _).2.2.mpr h)

example : ∀ U ∈ 𝓝 (2 : ℝ),
    (∃ x ∈ U, 0 < 1 - 2*x/2^2) ∧ (∃ x ∈ U, 1 - 2*x/2^2 < 0) := by
  apply (regular_share_crossing (C := 2) (by norm_num) (fun x : ℝ => x) 2 (by norm_num) ?_).2
  intro h
  have h1 := DFunLike.congr_fun h 1
  simp at h1



/-- DERIVED. Shifting the value and adding a covector prescribes the full first jet of a given
local Poisson solution. Its Euclidean Laplacian remains the same throughout the patch. -/
theorem poisson_prescribe_regular_level {U : Set E} (hU : IsOpen U) {z : E} (hz : z ∈ U)
    (u f : E → ℝ) (hu : ContDiffOn ℝ ∞ u U)
    (hΔ : ∀ x ∈ U, Laplacian.laplacian u x = f x)
    {a : ℝ} (ha : 0 < a) (A : Cov E) (hA : A ≠ 0) :
    ∃ (ψ : E → ℝ) (W : Set E), IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ ∞ ψ W ∧
      ψ z = a ∧ fderiv ℝ ψ z = A ∧
      ∀ x ∈ W, 0 < ψ x ∧ fderiv ℝ ψ x ≠ 0 ∧
        Laplacian.laplacian ψ x = f x := by
  let L := A - fderiv ℝ u z
  let b := a - u z - L z
  let ψ := fun x => u x + L x + b
  have hψ : ContDiffOn ℝ ∞ ψ U := (hu.add L.contDiff.contDiffOn).add contDiffOn_const
  have hval : ψ z = a := by dsimp only [ψ, b]; ring
  have hD (x : E) (hx : x ∈ U) : fderiv ℝ ψ x = fderiv ℝ u x + L := by
    have hd := (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    exact ((hd.hasFDerivAt.add L.hasFDerivAt).add_const b).fderiv
  have hDz : fderiv ℝ ψ z = A := by rw [hD z hz]; dsimp only [L]; abel
  have hc := hψ.contDiffAt (hU.mem_nhds hz)
  have hp : ∀ᶠ x in 𝓝 z, 0 < ψ x := hc.continuousAt.eventually (lt_mem_nhds (hval ▸ ha))
  have hDr : ContinuousAt (fderiv ℝ ψ) z :=
    (hc.fderiv_right (m := 0) (by simp)).continuousAt
  have hr : ∀ᶠ x in 𝓝 z, fderiv ℝ ψ x ≠ 0 := hDr.eventually_ne (hDz ▸ hA)
  have hset : {x | x ∈ U ∧ 0 < ψ x ∧ fderiv ℝ ψ x ≠ 0} ∈ 𝓝 z :=
    Filter.Eventually.and (hU.mem_nhds hz) (hp.and hr)
  obtain ⟨W, hWsub, hW, hzW⟩ := mem_nhds_iff.mp hset
  have hWU : W ⊆ U := fun x hx => (hWsub hx).1
  refine ⟨ψ, W, hW, hzW, hWU, hψ.mono hWU, hval, hDz, fun x hx =>
    ⟨(hWsub hx).2.1, (hWsub hx).2.2, ?_⟩⟩
  have heq : fderiv ℝ ψ =ᶠ[𝓝 x] fun y => fderiv ℝ u y + L :=
    (hU.eventually_mem (hWU hx)).mono fun y hy => hD y hy
  have hdd : fderiv ℝ (fderiv ℝ ψ) x = fderiv ℝ (fderiv ℝ u) x :=
    heq.fderiv_eq.trans (fderiv_add_const L)
  rw [← hΔ x (hWU hx)]
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo, hdd]

example : ∃ (ψ : ℝ → ℝ) (W : Set ℝ), IsOpen W ∧ (0:ℝ) ∈ W ∧ W ⊆ univ ∧
    ContDiffOn ℝ ∞ ψ W ∧ ψ 0 = 1 ∧ fderiv ℝ ψ 0 = ContinuousLinearMap.id ℝ ℝ ∧
    ∀ x ∈ W, 0 < ψ x ∧ fderiv ℝ ψ x ≠ 0 ∧
      Laplacian.laplacian ψ x = 0 := by
  apply poisson_prescribe_regular_level isOpen_univ (mem_univ 0) (fun _ => 0) (fun _ => 0)
    contDiffOn_const (by simp) one_pos (ContinuousLinearMap.id ℝ ℝ)
  intro h
  have h1 := DFunLike.congr_fun h 1
  simp at h1

/-- DERIVED. Initial characteristic velocity of either orientation at a regular positive level.
The identity is required at the designated point only. -/
theorem eikonal_transverse_initial_data (A : Cov E) (hA : A ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∃ v : E, ‖v‖^2 = 2*a ∧ 0 < A v ∧ A (-v) < 0 := by
  let g : E := Euclidean.symm A
  have hg : g ≠ 0 := by
    intro h
    apply hA
    calc A = Euclidean g := (Euclidean.apply_symm_apply A).symm
         _ = 0 := by rw [h, map_zero]
  have hn := norm_pos_iff.mpr hg
  have hgg : A g = ‖g‖^2 := by
    calc A g = inner ℝ g g := (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm
         _ = ‖g‖^2 := real_inner_self_eq_norm_sq _
  let k := Real.sqrt (2*a) / ‖g‖
  have hk : 0 < k := div_pos (Real.sqrt_pos.mpr (by positivity)) hn
  have hAv : 0 < A (k • g) := by rw [map_smul, hgg]; exact mul_pos hk (sq_pos_of_pos hn)
  refine ⟨k • g, ?_, hAv, by simpa using neg_lt_zero.mpr hAv⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
  dsimp only [k]
  rw [div_mul_cancel₀ _ hn.ne', Real.sq_sqrt (by positivity)]

example : ∃ v : ℝ, ‖v‖^2 = 2*(3:ℝ) ∧ 0 < v ∧ -v < 0 := by
  apply eikonal_transverse_initial_data (ContinuousLinearMap.id ℝ ℝ) ?_ (by norm_num)
  intro h
  have h1 := DFunLike.congr_fun h 1
  simp at h1




/-- IMPORT (mathematics: a theorem of analysis not in Mathlib). Local smooth solvability of the scalar Poisson equation. Classical analytic input. -/
def LocalSmoothPoisson (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ (U : Set E) (z : E) (g : E → ℝ), IsOpen U → z ∈ U → ContDiffOn ℝ ∞ g U →
    ∃ (D : Set E) (u : E → ℝ), IsOpen D ∧ z ∈ D ∧ D ⊆ U ∧ ContDiffOn ℝ ∞ u D ∧
      ∀ x ∈ D, Laplacian.laplacian u x = g x

/-- IMPORT (mathematics: a theorem of analysis not in Mathlib). Noncharacteristic local eikonal theorem with a prescribed initial velocity at z.
For each finite k≥2 and for k=∞ the scalar potential has the input regularity. -/
def LocalEikonal (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ (k : ℕ∞) (_ : 2 ≤ k) (U : Set E) (z : E) (ψ : E → ℝ) (p : E),
    IsOpen U → z ∈ U → ContDiffOn ℝ k ψ U →
    (∀ x ∈ U, 0 < ψ x) → ‖p‖^2 = 2*ψ z →
    ∃ (D : Set E) (φ : E → ℝ), IsOpen D ∧ z ∈ D ∧ D ⊆ U ∧ ContDiffOn ℝ k φ D ∧
      gradient φ z = p ∧ ∀ x ∈ D, ψ x = ‖gradient φ x‖^2/2

/-- DERIVED under hP and hE. The classical local analysis inputs produce a connected, two-sided flat Poisson/eikonal
patch for any smooth g. The velocity points transversely at the designated crossing. -/
theorem flat_local_existence [Nontrivial E] (hP : LocalSmoothPoisson E)
    (hE : LocalEikonal E) {C : ℝ} (hC : C ≠ 0) (U : Set E) (z : E) (g : E → ℝ)
    (hU : IsOpen U) (hz : z ∈ U) (hg : ContDiffOn ℝ ∞ g U) :
    ∃ (D : Set E) (ψ φ : E → ℝ), IsOpen D ∧ IsConnected D ∧ z ∈ D ∧ D ⊆ U ∧
      ContDiffOn ℝ ∞ ψ D ∧ ContDiffOn ℝ ∞ φ D ∧ ContDiffOn ℝ ∞ (gradient φ) D ∧
      ψ z = C^2/2 ∧ 0 < fderiv ℝ ψ z (gradient φ z) ∧
      (∀ x ∈ D, 0 < ψ x ∧ ψ x = ‖gradient φ x‖^2/2 ∧ Laplacian.laplacian ψ x = g x) ∧
      (1 - 2*ψ z/C^2 = 0) ∧ ∀ N ∈ 𝓝 z,
      (∃ x ∈ N ∩ D, 0 < 1 - 2*ψ x/C^2) ∧ (∃ x ∈ N ∩ D, 1 - 2*ψ x/C^2 < 0) := by
  obtain ⟨V, u, hV, hzV, hVU, hu, hΔ⟩ := hP U z g hU hz hg
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  let A : Cov E := Euclidean w
  have hA : A ≠ 0 := fun h => hw (Euclidean.injective (h.trans Euclidean.map_zero.symm))
  have ha : 0 < C^2/2 := by positivity
  obtain ⟨ψ, W, hW, hzW, hWV, hψ, hzψ, hDψ, hpos⟩ :=
    poisson_prescribe_regular_level hV hzV u g hu hΔ ha A hA
  obtain ⟨p, hp, hAp, _⟩ := eikonal_transverse_initial_data A hA ha
  obtain ⟨O, φ, hO, hzO, hOW, hφ, hpφ, he⟩ :=
    hE ⊤ (by simp) W z ψ p hW hzW hψ (fun x hx => (hpos x hx).1) (hzψ ▸ hp)
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hzO)
  let D := Metric.ball z r
  have hzD : z ∈ D := Metric.mem_ball_self hr
  have hDW : D ⊆ W := hrO.trans hOW
  have hv : ContDiffOn ℝ ∞ (gradient φ) O :=
    Euclidean.symm.contDiff.comp_contDiffOn (hφ.fderiv_of_isOpen hO (by simp))
  have hs := regular_share_crossing hC ψ z hzψ (hDψ ▸ hA)
  refine ⟨D, ψ, φ, Metric.isOpen_ball, (convex_ball z r).isConnected ⟨z, hzD⟩, hzD,
    hDW.trans (hWV.trans hVU), hψ.mono hDW, hφ.mono hrO, hv.mono hrO, hzψ, ?_,
    fun x hx => ⟨(hpos x (hDW hx)).1, he x (hrO hx), (hpos x (hDW hx)).2.2⟩,
    hs.1, fun N hN => hs.2 (N ∩ D) (inter_mem hN (Metric.ball_mem_nhds z hr))⟩
  rwa [hpφ, hDψ]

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

/-- DERIVED by taking two primitives, or integrating the signed square root. -/
theorem real_local_analysis : LocalSmoothPoisson ℝ ∧ LocalEikonal ℝ := by
  constructor
  · intro U z g hU hz hg
    obtain ⟨W, v, hW, hzW, hWU, hv⟩ := local_primitive_real hU hz hg.continuousOn
    have hsv : ContDiffOn ℝ ∞ v W := (contDiffOn_infty_iff_deriv_of_isOpen hW).2
      ⟨fun x hx => (hv x hx).differentiableAt.differentiableWithinAt,
        (hg.mono hWU).congr fun x hx => (hv x hx).deriv⟩
    obtain ⟨D, u, hD, hzD, hDW, hu⟩ := local_primitive_real hW hzW hsv.continuousOn
    refine ⟨D, u, hD, hzD, hDW.trans hWU, (contDiffOn_infty_iff_deriv_of_isOpen hD).2
      ⟨fun x hx => (hu x hx).differentiableAt.differentiableWithinAt,
        (hsv.mono hDW).congr fun x hx => (hu x hx).deriv⟩, fun x hx => ?_⟩
    have hd : deriv u =ᶠ[𝓝 x] v := (hD.eventually_mem hx).mono fun y hy => (hu y hy).deriv
    rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one,
      hd.deriv_eq, (hv x (hDW hx)).deriv]
  · intro k _ U z ψ p hU hz hψ hp hn
    let c := p / Real.sqrt (2*ψ z)
    have hzpos := hp z hz
    have qpos : 0 < Real.sqrt (2*ψ z) := Real.sqrt_pos.mpr (by positivity)
    have hc : c^2 = 1 := by
      dsimp only [c]
      rw [div_pow, Real.sq_sqrt (by positivity), ← hn, Real.norm_eq_abs, sq_abs, div_self]
      simpa only [← sq_abs, ← Real.norm_eq_abs, hn] using (by positivity : 2*ψ z ≠ 0)
    let v := fun x => c * Real.sqrt (2 * ψ x)
    have hsv : ContDiffOn ℝ k v U := contDiffOn_const.mul
      ((contDiffOn_const.mul hψ).sqrt (fun x hx => mul_ne_zero (by norm_num) (hp x hx).ne'))
    obtain ⟨D, φ, hD, hzD, hDU, hφ⟩ := local_primitive_real hU hz hsv.continuousOn
    have hsφ : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) φ D :=
      (contDiffOn_succ_iff_deriv_of_isOpen hD).2
        ⟨fun x hx => (hφ x hx).differentiableAt.differentiableWithinAt, by simp,
          (hsv.mono hDU).congr fun x hx => (hφ x hx).deriv⟩
    refine ⟨D, φ, hD, hzD, hDU, hsφ.of_le (by simp), ?_, fun x hx => ?_⟩
    · rw [gradient_eq_deriv', (hφ z hzD).deriv]
      exact div_mul_cancel₀ _ qpos.ne'
    · rw [gradient_eq_deriv', (hφ x hx).deriv, Real.norm_eq_abs, sq_abs]
      dsimp only [v]
      rw [mul_pow, hc, one_mul, Real.sq_sqrt (by have := hp x (hDU hx); positivity)]
      ring

example : ∃ (D : Set ℝ) (ψ φ : ℝ → ℝ), (0:ℝ) ∈ D ∧
    ψ 0 = 1^2/2 ∧ 0 < fderiv ℝ ψ 0 (gradient φ 0) ∧ ∀ x ∈ D,
    ψ x = ‖gradient φ x‖^2/2 ∧ Laplacian.laplacian ψ x = x + 1 := by
  obtain ⟨D, ψ, φ, _, _, hz, _, _, _, _, hv, ht, hs, _⟩ :=
    flat_local_existence real_local_analysis.1 real_local_analysis.2 one_ne_zero univ
      (0:ℝ) (fun x => x+1) isOpen_univ (mem_univ 0) (by fun_prop)
  exact ⟨D, ψ, φ, hz, hv, ht, fun x hx => (hs x hx).2⟩

/-- DERIVED under hE. A C² potential positive at z admits, under the characteristic existence theorem,
a C² local eikonal with any prescribed initial direction of the given length. -/
theorem positive_local_eikonal (hE : LocalEikonal E) (U : Set E) (z : E) (ψ : E → ℝ)
    (p : E) (hU : IsOpen U) (hz : z ∈ U) (hψ : ContDiffOn ℝ 2 ψ U)
    (hp : 0 < ψ z) (hn : ‖p‖^2 = 2*ψ z) :
    ∃ (D : Set E) (φ : E → ℝ), IsOpen D ∧ z ∈ D ∧ D ⊆ U ∧ ContDiffOn ℝ 2 φ D ∧
      ContDiffOn ℝ 1 (gradient φ) D ∧ gradient φ z = p ∧
      ∀ x ∈ D, 0 < ψ x ∧ ψ x = ‖gradient φ x‖^2/2 := by
  have hpos := (hψ.continuousOn.continuousAt (hU.mem_nhds hz)).eventually (lt_mem_nhds hp)
  have hset : {x | x ∈ U ∧ 0 < ψ x} ∈ 𝓝 z := Filter.Eventually.and (hU.mem_nhds hz) hpos
  obtain ⟨W, hWU, hW, hzW⟩ := mem_nhds_iff.mp hset
  have hw : W ⊆ U := fun x hx => (hWU hx).1
  obtain ⟨D, φ, hD, hzD, hDW, hφ, hdir, he⟩ :=
    hE 2 le_rfl W z ψ p hW hzW (hψ.mono hw) (fun x hx => (hWU hx).2) hn
  refine ⟨D, φ, hD, hzD, hDW.trans hw, hφ, ?_, hdir, fun x hx => ⟨(hWU (hDW hx)).2, he x hx⟩⟩
  exact Euclidean.symm.contDiff.comp_contDiffOn (hφ.fderiv_of_isOpen hD (by norm_num))

example : ∃ (D : Set ℝ) (φ : ℝ → ℝ), IsOpen D ∧ (0:ℝ) ∈ D ∧ D ⊆ univ ∧
    ContDiffOn ℝ 2 φ D ∧ ContDiffOn ℝ 1 (gradient φ) D ∧ gradient φ 0 = -2 ∧
    ∀ x ∈ D, 0 < x+2 ∧ x+2 = ‖gradient φ x‖^2/2 :=
  positive_local_eikonal real_local_analysis.2 univ 0 (fun x : ℝ => x+2) (-2)
    isOpen_univ (mem_univ 0) (by fun_prop) (by norm_num) (by norm_num [Real.norm_eq_abs])


/-! On a patch, prescribing alignment is a further condition. -/
/-- DERIVED by differentiating k dψ and alternating. -/
theorem aligned_closed_iff (k ψ : E → ℝ) (v : E → E) (x : E)
    (hk : DifferentiableAt ℝ k x) (hψ : ContDiffAt ℝ 2 ψ x)
    (hv : v =ᶠ[𝓝 x] fun y => k y • gradient ψ y) :
    (∀ u, curlV (beta (fun _ => Euclidean) v) x u = 0) ↔
      ∀ u z, fderiv ℝ k x u * fderiv ℝ ψ x z = fderiv ℝ k x z * fderiv ℝ ψ x u := by
  have hb : beta (fun _ => Euclidean) v =ᶠ[𝓝 x] fun y => k y • fderiv ℝ ψ y :=
    hv.mono fun y hy => by
      change Euclidean (v y) = k y • fderiv ℝ ψ y
      rw [hy, map_smul]
      exact congrArg (k y • ·) toDual_gradient
  have hd := (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have df := hb.fderiv_eq.trans (hk.hasFDerivAt.smul hd.hasFDerivAt).fderiv
  have eq (u z : E) : curlV (beta (fun _ => Euclidean) v) x u z =
      fderiv ℝ k x u * fderiv ℝ ψ x z - fderiv ℝ k x z * fderiv ℝ ψ x u := by
    simp [curlV, df, ContinuousLinearMap.flip_apply, smul_eq_mul,
      (hψ.isSymmSndFDerivAt (by norm_num)).eq u z]
  constructor
  · intro h u z
    exact sub_eq_zero.mp (by rw [← eq, h u]; rfl)
  · intro h u
    ext z
    simp [eq, h u z]

example (x : E) :
    (∀ u, curlV (beta (fun _ => Euclidean) (fun _ : E => 0)) x u = 0) ↔
      ∀ u z, fderiv ℝ (fun _ : E => (1 : ℝ)) x u * fderiv ℝ (fun _ : E => (1 : ℝ)) x z =
        fderiv ℝ (fun _ : E => (1 : ℝ)) x z * fderiv ℝ (fun _ : E => (1 : ℝ)) x u :=
  aligned_closed_iff (fun _ => 1) (fun _ => 1) (fun _ => 0) x
    (differentiableAt_const _) contDiffAt_const (by simp)


example : LocalSmoothPoisson ℝ ∧ LocalEikonal ℝ := real_local_analysis

example : ∃ (D : Set ℝ) (u : ℝ → ℝ), IsOpen D ∧ (0:ℝ) ∈ D ∧ D ⊆ univ ∧
    ∀ x ∈ D, HasDerivAt u x x :=
  local_primitive_real isOpen_univ (mem_univ 0) continuous_id.continuousOn

example : LocalSmoothPoisson ℝ := real_local_analysis.1

/-- DERIVED using the two named analysis inputs. All regions on the resulting patch satisfy the native equation for the given density. -/
theorem flat_crossing_totals [Nontrivial E] (hP : LocalSmoothPoisson E) (hE : LocalEikonal E)
    {C : ℝ} (hc : C ≠ 0) (G : ℝ) (U : Set E) (z : E) (n : E → ℝ)
    (hU : IsOpen U) (hz : z ∈ U) (hn : ContDiffOn ℝ ∞ n U) :
    ∃ (D : Set E) (ψ φ : E → ℝ), IsOpen D ∧ IsConnected D ∧ z ∈ D ∧ D ⊆ U ∧
      ContDiffOn ℝ ∞ ψ D ∧ ContDiffOn ℝ ∞ φ D ∧ ContDiffOn ℝ ∞ (gradient φ) D ∧
      (∀ x ∈ D, 0 < ψ x ∧ ψ x = ‖gradient φ x‖^2/2 ∧
        -Laplacian.laplacian ψ x = 4*Real.pi*G*n x) ∧
      0 < fderiv ℝ ψ z (gradient φ z) ∧ share C Euclidean (gradient φ z) = 0 ∧
      (∀ N ∈ 𝓝 z, (∃ x ∈ N ∩ D, 0 < share C Euclidean (gradient φ x)) ∧
        (∃ x ∈ N ∩ D, share C Euclidean (gradient φ x) < 0)) ∧
      familyTotals C G D (fun _ => Euclidean) (gradient φ) (fun B => ∫ x in B, n x) := by
  obtain ⟨r, hr, hclosed⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
  have hball : Metric.ball z r ⊆ U := Metric.ball_subset_closedBall.trans hclosed
  let g := fun x => -(4*Real.pi*G*n x)
  have hg : ContDiffOn ℝ ∞ g (Metric.ball z r) := (contDiffOn_const.mul (hn.mono hball)).neg
  obtain ⟨D, ψ, φ, hD, hconn, hzD, hDb, hψ, hφ, hv, _, htr, hd, hzero, hcross⟩ :=
    flat_local_existence hP hE hc _ z g Metric.isOpen_ball (Metric.mem_ball_self hr) hg
  have hi : IntegrableOn n (Metric.closedBall z r) :=
    (hn.continuousOn.mono hclosed).integrableOn_compact (isCompact_closedBall z r)
  have he (x : E) (hx : x ∈ D) := (hd x hx).2.1
  have hp (x : E) (hx : x ∈ D) : -Laplacian.laplacian ψ x = 4*Real.pi*G*n x := by
    rw [(hd x hx).2.2]; exact neg_neg _
  have hF (x : E) (hx : x ∈ D) : share C Euclidean (gradient φ x) = 1 - 2*ψ x/C^2 := by
    change 1 - inner ℝ (gradient φ x) (gradient φ x) / C^2 = _
    rw [real_inner_self_eq_norm_sq, he x hx]; ring
  refine ⟨D, ψ, φ, hD, hconn, hzD, hDb.trans hball, hψ, hφ, hv,
    fun x hx => ⟨(hd x hx).1, he x hx, hp x hx⟩, htr, (hF z hzD).trans hzero, ?_, ?_⟩
  · intro N hN
    obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := hcross N hN
    exact ⟨⟨a, ha, (hF a ha.2).symm ▸ ha'⟩, ⟨b, hb, (hF b hb.2).symm ▸ hb'⟩⟩
  · exact flat_poisson_totals hD hc G φ ψ n _ (hφ.of_le (by simp)) (fun _ _ => rfl)
      (hψ.of_le (by simp)) he hp ((hi.mono_set (hDb.trans Metric.ball_subset_closedBall)).locallyIntegrable)

example : ∃ (D : Set ℝ) (φ : ℝ → ℝ), IsOpen D ∧ (0:ℝ) ∈ D ∧
    share 1 Euclidean (gradient φ 0) = 0 ∧
    (∀ N ∈ 𝓝 (0:ℝ), (∃ x ∈ N ∩ D, 0 < share 1 Euclidean (gradient φ x)) ∧
      (∃ x ∈ N ∩ D, share 1 Euclidean (gradient φ x) < 0)) ∧
    familyTotals 1 1 D (fun _ => Euclidean) (gradient φ) (fun B => ∫ x in B, x+1) := by
  obtain ⟨D, _, φ, hD, _, hz, _, _, _, _, _, _, hzero, hcross, htot⟩ :=
    flat_crossing_totals real_local_analysis.1 real_local_analysis.2 one_ne_zero 1 univ
      (0:ℝ) (fun x => x+1) isOpen_univ (mem_univ 0) (by fun_prop)
  exact ⟨D, φ, hD, hz, hzero, hcross, htot⟩
end Flat
/-- HINT (msg_864, msg_1399). The positive length is a parameter in length units.
GRN-20/25 give the least step. MCS (25), §5.6 bounds r+c|Δt| by (1−η)Qc/E
from below for the stated configurations and energy cap. AN-3, "one registered
vibration", is NOT YET REGISTERED. A purely spatial bound for distinct sites
on a slice is explicitly hs in grain_sites. -/
structure GrainScale where
  ℓ : ℝ
  positive : 0 < ℓ

/-- DERIVED for independent grain readings p and resolved directions n.
The explicit velocity realizes every prescribed nonnegative speed potential.
Each directed step passes from positive to negative share exactly when its
two recorded endpoints straddle the threshold in that order. -/
theorem grain_speeds {I : Type*} {C : ℝ} (hc : C ≠ 0) (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (n : I → E) (hn : ∀ i, ‖n i‖ = 1) (next : I → I) :
    ∃ v : I → E, (∀ i, ‖v i‖^2 = 2*p i) ∧ ∀ i,
      (0 < 1-‖v i‖^2/C^2 ∧ 1-‖v (next i)‖^2/C^2 < 0 ↔
        p i < C^2/2 ∧ C^2/2 < p (next i)) := by
  let v := fun i => Real.sqrt (2*p i) • n i
  have hv (i) : ‖v i‖^2 = 2*p i := by
    simp only [v, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (show 0 ≤ 2*p i from mul_nonneg (by norm_num) (hp i))]
  refine ⟨v, hv, fun i => ?_⟩
  rw [hv, hv]
  exact and_congr (potential_threshold hc _).1 (potential_threshold hc _).2.2

example (p : Bool → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∃ v : Bool → ℝ, ∀ i, ‖v i‖^2 = 2*p i := by
  obtain ⟨v,h,_⟩ := grain_speeds one_ne_zero p hp (fun _ => (1:ℝ)) (by simp) (!·)
  exact ⟨v,h⟩
/-- Conjunct (i) restates `hs`. Conjunct (ii): a separated set has finitely many points in each bounded set of a proper metric space. `hs`, distinct sites at one moment at least ℓ apart, is UNTRACED as physics: MCS (25) bounds successive configurations in the measure r + c|Δt|, not two sites at one moment. -/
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

/-- DERIVED by descent on equal recorded events. A record can include trajectory and time. The event records its time and site. -/
theorem grain_records {R T S V : Type*} (event : R → T × S) (v : R → V) (next : R → S) :
    (∃! d : range event → V × S, ∀ i, d ⟨event i, i, rfl⟩ = (v i, next i)) ↔
      ∀ i j, event i = event j → v i = v j ∧ next i = next j := by
  constructor
  · rintro ⟨d, hd, _⟩ i j hij
    apply Prod.mk.inj
    rw [← hd i, ← hd j]
    exact congrArg d (Subtype.ext hij)
  · intro h
    let d (e : range event) := (v e.property.choose, next e.property.choose)
    have hd i : d ⟨event i, i, rfl⟩ = (v i, next i) :=
      Prod.ext (h _ i (Classical.choose_spec (show event i ∈ range event from ⟨i, rfl⟩))).1
        (h _ i (Classical.choose_spec (show event i ∈ range event from ⟨i, rfl⟩))).2
    refine ⟨d, hd, fun f hf => funext fun ⟨_, i, rfl⟩ => (hf i).trans (hd i).symm⟩

example : ∃! d : range (fun b : Bool => ((), b)) → Bool × Bool,
    ∀ b, d ⟨((), b), b, rfl⟩ = (b, !b) :=
  (grain_records (fun b : Bool => ((), b)) id (!·)).2 fun _ _ h => by cases h; exact ⟨rfl,rfl⟩

/-- DERIVED by antisymmetry using hw,h. Conditional test for any proposed undirected difference operator, with boundary input b. -/
theorem grain_balance {S : Type*} [Fintype S] (w : S → S → ℝ) (u ρ b : S → ℝ)
    {G : ℝ} (hG : G ≠ 0) (hw : ∀ i j, w i j = w j i)
    (h : ∀ i, (∑ j, w i j * (u j - u i)) + b i = G * ρ i) :
    (∑ i, b i) = G * ∑ i, ρ i ∧ ((∑ i, b i) = 0 ↔ (∑ i, ρ i) = 0) := by
  let f := fun i j => w i j * (u j - u i)
  have ha : (∑ i, ∑ j, f i j) = -(∑ i, ∑ j, f i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    dsimp [f]; rw [hw j i]; ring
  have hz : (∑ i, ∑ j, f i j) = 0 := by linarith
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, show (∑ i, ∑ j, w i j * (u j - u i)) = 0 from hz,
    zero_add] at he
  exact ⟨he, by rw [he]; simp [hG]⟩

example (u : Bool → ℝ) : (∑ i, ∑ j, (u j - u i)) = 0 :=
  (grain_balance (fun _ _ => 1) u (fun i => ∑ j, (u j - u i)) (fun _ => 0) one_ne_zero
    (by simp) (by simp)).2.mp (by simp)

def familyMetric (C : ℝ) (s : ℝ × E → Ruler E) (v : ℝ × E → E)
    (p u w : ℝ × E) : ℝ :=
  -(C^2 * u.1 * w.1) + s p (u.2 - u.1 • v p) (w.2 - w.1 • v p)

/-- The affine geodesic equations in the chart, from the full metric energy. -/
def AffineMetricGeodesic (g : (ℝ × E) → (ℝ × E) → (ℝ × E) → ℝ)
    (γ : ℝ → ℝ × E) (I : Set ℝ) : Prop :=
  let L := fun p u => g p u u * (2:ℝ)⁻¹
  ∀ t ∈ I, ∀ z : ℝ × E,
    HasDerivAt (fun a => fderiv ℝ (L (γ a)) (deriv γ a) z)
      (fderiv ℝ (fun p => L p (deriv γ t)) (γ t) z) t

/-- DERIVED from the displayed metric, as an affine Euler–Lagrange identity.
Both components of the variation z are arbitrary. -/
theorem family_geodesic {C : ℝ} (s : ℝ × E → Ruler E) (v : ℝ × E → E)
    (x : ℝ → E) (I : Set ℝ) (hI : IsOpen I)
    (hs : ∀ t ∈ I, DifferentiableAt ℝ (fun p => (s p : E →L[ℝ] Cov E)) (t, x t))
    (hv : ∀ t ∈ I, DifferentiableAt ℝ v (t, x t))
    (hx : ∀ t ∈ I, HasDerivAt x (v (t, x t)) t) :
    AffineMetricGeodesic (familyMetric C s v) (fun t => (t, x t)) I := by
  let γ := fun t => (t, x t)
  have hγ (t) (ht : t ∈ I) : deriv γ t = (1, v (γ t)) :=
    ((hasDerivAt_id t).prodMk (hx t ht)).deriv
  have zeroJet (S : ℝ × E → E →L[ℝ] Cov E) (r : ℝ × E → E) (p)
      (hS : DifferentiableAt ℝ S p) (hr : DifferentiableAt ℝ r p) (h0 : r p = 0) :
      HasFDerivAt (𝕜 := ℝ) (fun y => S y (r y) (r y)) 0 p := by
    convert (hS.hasFDerivAt.clm_apply hr.hasFDerivAt).clm_apply hr.hasFDerivAt using 1
    simp [h0]
  let L := fun p u => familyMetric C s v p u u * (2:ℝ)⁻¹
  have momentum (t) (ht : t ∈ I) (z : ℝ × E) :
      fderiv ℝ (L (γ t)) (deriv γ t) z = -(C^2 * z.1) := by
    rw [hγ t ht]
    let p := γ t
    let u : ℝ × E := (1, v p)
    let r := fun y : ℝ × E => y.2 - y.1 • v p
    have hz := zeroJet (fun _ => (s p : E →L[ℝ] Cov E)) r u (differentiableAt_const _)
      (by dsimp [r]; fun_prop) (by simp [r, u])
    have hτ := hasFDerivAt_fst (𝕜 := ℝ) (p := u)
    have hd := ((((hτ.const_mul (C^2)).mul hτ).neg.add hz).mul_const (2:ℝ)⁻¹).fderiv
    change fderiv ℝ (fun y : ℝ × E => (-(C^2 * y.1 * y.1) + s p (r y) (r y)) * (2:ℝ)⁻¹) u z = _
    calc
      _ = _ := DFunLike.congr_fun hd z
      _ = _ := by simp [u, smul_eq_mul]; ring
  intro t ht z
  change HasDerivAt (fun a => fderiv ℝ (L (γ a)) (deriv γ a) z)
    (fderiv ℝ (fun p => L p (deriv γ t)) (γ t) z) t
  have hbase : fderiv ℝ (fun p => L p (deriv γ t)) (γ t) = 0 := by
    rw [hγ t ht]
    let p := γ t
    let r := fun y => v p - (1:ℝ) • v y
    have hz := zeroJet (fun y => (s y : E →L[ℝ] Cov E)) r p (hs t ht)
      (by simpa [r] using (hv t ht).const_sub (v p)) (by simp [r])
    have hd := (((hasFDerivAt_const (-(C^2 * 1 * 1)) p).add hz).mul_const (2:ℝ)⁻¹).fderiv
    exact hd.trans (by simp)
  rw [hbase]
  exact (hasDerivAt_const t (-(C^2 * z.1))).congr_of_eventuallyEq
    ((hI.eventually_mem ht).mono fun a ha => momentum a ha z)

example : AffineMetricGeodesic (familyMetric 1 (fun _ => Euclidean (E := ℝ))
    (fun p => 2 * p.1)) (fun t : ℝ => (t, t^2)) univ := by
  apply family_geodesic _ _ (fun t => t^2) univ isOpen_univ (fun _ _ => differentiableAt_const _)
    (fun _ _ => by fun_prop)
  intro t _
  simpa using hasDerivAt_pow 2 t

section Selection
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- DERIVED by reversing both the covector field and the contraction vector. -/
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

end Selection
/-!
### Appendix D. Open gaps and what is required to close each

A. SA-4 fixes the local unit. N_T is a regional input at every supplied
family moment, for every share, including zero and negative share. A3.1
specifies completeness and additivity. F2 applies to matched carrier-rest
entries. The unconverted remainder is Aother/e − other(T,B), including
slice transport at the boundary. A3.3's exterior platform reading is
M_A/f_P. Its moving platform-clock balance gives γ M_A/f_P. The native
clock balance gives N_T. To compute this last total from the first requires
the transport of moving content, radiation and interaction shares between
the two sets of events. Unmatched rest entries also require cut transport.
For arbitrary cuts the full difference in reference units is
(Arest/e−rest(T,B))+(Aother/e−other(T,B)). No platform enters N_T at Z.
-- GAP: native conversion of the remaining complete regional account.

B. At fixed T put X=(J/2)Q and K=C²∫ div X. The scalar test is
K_T(B)=4πG N_T(B). The graph test uses S(x)=t−w(x) and M(B)=M_A(B)/e.
Every derivative in Q_S and div X_S differentiates the graph. With
α=dw and a dot denoting ∂_T, the derivative at the event is D_x−α ∂_T.
In particular d_S b=d_x b−α∧ḃ. The graph and constant slice generally
contain different events over the same spatial labels B. The exact transport
needed is K_T−K_S=4πG(N_T−M) on every B and a_T−a_S=(C²/2)(Q_T−Q_S).
At the event where the slice and the platform moment meet, a_T = a_S, so the clock part is Q_T = Q_S there. With the shared time at the event, C²F·σ(Q_S − Q_T) = (1 − F)∂_T b + σ(V, ∂_T V)·b/C². With one time function t_s = T + w(x), Q_S − Q_T = σ(V, ∂_T V)·V/C⁴ and ∂_T F = −F·σ(V, ∂_T V)/C² (s2). So, with the platforms' clock step at every platform moment, the platforms' holding vector at every event of a T-slice is (C²/2)(Q_T + σ(V, ∂_T V)·V/C⁴), free of 1/F, and the T-slice clock step a = (C²/2)Q_T holds exactly where ∂_T F = 0. Whether the platforms' clock step itself takes another form when the arrangement changes is BRIDGE D7 and P-09 (STUB-AT-ONCE). The regional part K_T − K_S = 4πG(N_T − M) compares different events over the same labels and stays a GAP.
Once either law holds, subtracting proves necessity. evolving_iff proves
sufficiency both ways. For a single time function t_s=T+w(x) on a patch,
b/(C²F)=dw must also be independent of T there, with zero periods for a
global w. A graph comparison assumes its shared differential on its domain.
-- GAP: derive these differences and any changing simultaneity map from
-- LAW §7 P-09 and BRIDGE D7/G8, including exchange A5:10 and cut-region transport.
-- STOP: stationary_source (ROUND1) forces constant regional N for still fields.

C. Local existence on one moment permits free harmonic first-jet data.
Prescribed exterior fields, far normalization, global positivity, matching
and evolution cannot be prescribed a second time by this construction.
A supplied ψ may have no regular threshold. Dimension zero gives F=1.
At ψ=0 the speed is zero. Continuation of a smooth potential there requires
its own regularity argument. At a positive noncritical point alignment is
available as initial direction. On a patch the normalized aligned covector
is k dψ, k=±√(2ψ)/‖∇ψ‖. Its closedness is exactly dk∧dψ=0.
Exterior time for an irrotational witness also requires dF∧dφ=0 where
b=C²F dw. Thus a native Poisson witness need not match a given exterior.
Local eikonal existence uses noncharacteristic data. Smooth V has unique
local integral curves. Caustics concern the projection of characteristics
before a single velocity field has been constructed on the larger patch.
-- GAP: global smooth single-valued φ with the required jets, compatible
-- boundary data and projected characteristics admitting a single gradient.
-- GAP: the form past Z. Q + k·σ⁻¹R/C², R = ι_V(F db − dF∧b), is free of 1/F for every k and equals Q where the shared time holds; HZ across Z (F db = dF∧b) fixes it (R = 0). The witness meets HZ only where dF∧dφ = 0.

On the grain, independent resolved data are sites, separation, recorded
events and their velocity/successor labels. Distinct sites at the same time
are at least ℓ apart. Being within ℓ in an arbitrary ambient space is not
transitive and supplies no canonical assignment to a site. At a recorded
event two different resolved successors or velocities obstruct gluing.
`grain_records` contains no length: a single velocity and successor exist exactly when records with one event agree, on the grain or not; that flow lines passing within ℓ of each other give agreeing records at a shared event is not derived.
Bounded separated sets are finite. grain_speeds gives sitewise velocities.
An occupied directed link with opposite endpoint signs passes the threshold
in the resolved sense. A zero reading requires a site at the exact level.
-- GAP: derive the grain's sites, adjacency, weights/volumes, boundary input,
-- source reading, and compatible gradient and trajectory transport there.
-- GAP: AN-3 supplies no registered value or measurement uncertainty for ℓ.
Smoothing a continuum source still uses the continuum Laplacian. grain_balance
is a test for proposed symmetric differences only. With coefficient −4πG
and zero net boundary input it requires zero net source. Both existence on
every bounded grain region and a resolved crossing for every source require
more than separation. No continuum/discrete correspondence is assumed.

D. Along u=(1,V), g(u,·)=−C²dT and g(u,u)=−C². The coefficient at fixed
grid position is −C²+σ(V,V). It is the lapse C that is constant. In the
metric energy, every derivative of σ(dx−VdT,dx−VdT) vanishes at zero
relative velocity to first variation. The full affine Euler–Lagrange
equations follow for every family member, through changing σ,V. For the
metric interpretation assume C>0 and σ symmetric positive definite.
-- GAP: HP for other bodies and for null rays is an independent path question.

E. BRIDGE A1–C10 gives Γ=exp(−W/C²), ruler ratio Γ along the relative
motion and 1 transversely, for each supplied ruler. WORDS2 msg_1228 HINT:
"We already showed this, it's just f dot dr." The missing reconstruction
takes all work intervals and reference/branch and boundary data to one
compatible positive σ(T,x) and oriented V(T,x), matching the measured
exterior. A scalar curvature total is invariant under velocity reversal
even for prescribed σ. Document 7 finds that the spatial equations follow
from neither conservation definition.
-- STOP: inserting space–space field equations would add a physical law.

### BEYOND §§4–8. Premises before any restriction on signals or observers

HC means the physical matching family; its original stationarity is a
separate symmetry in the evolving class. HP means the physical paths of B
and light, HZ means A's time differential is integrable, HV the inward
normal orientation, HM A3.4 at family moments. The shared time reading is
decided. Using A3.4 on that time supplies HM as an interpretation, not a
derivation of momentum conservation from the scalar law. L2 is local SR,
L8 registration. These premises precede every corresponding domain claim.

T2.1 Exterior clock ratios and own surfaces as before; β ordering is round.
T2.2 Native clock and nondegeneracy apply on a supplied regular metric; HC
identifies it with the actual rulers on both sides.
T2.3 D gives the members. For other B need HC, HP, arrival and transverse
crossing; a ray uses a null tangent and affine parameter. L2 for local
energy, T1.3(ii) for A's divergence. A gives the native total as input.
T3.1 A3.4 at A's moments plus the arriving exterior branch of T1.3(ii).
T3.2 HC, HP and a Killing time translation for conserved e_B; regular
paths and L2 for local readings; A3.4 on T (HM) for total momentum.
T3.3 Signed split for F<0 on HC; HZ for A's time, positive e_B for its sign,
symmetry for constancy, HV for the inward component. Transverse motion is allowed.
T3.4 HC, HP, HZ, two monotone branches, a conserved Q, and A3.1 transfers;
HV for no return. Distinguishing the two signs requires Q≠0.
T3.5 Inherits T3.1–4. No causal implication from imaginary lengths to momentum.
T4.1 Pointwise split for F≠0; HZ requires the normalized time form to be
closed locally and to have zero periods globally.
T4.2 T4.1 and positive e_B along the physical path; HC, HP and symmetry
are the cited route to preserving exterior positivity.
T4.3 In addition, finite simple inward crossing with e_B bounded below
by a positive value nearby yields the two logarithmic divergences.
T4.4 HC, HP, HZ, branch ranges and monotonicity; HV for the global no-return
argument. Two above both endpoints, one strictly between, zero below both.
T4.5 Independent constants for the two primitives. T4.3 for the leading
pole, more regularity for smooth finite parts, analytic data for the complex
choice, T4.6 for absence of a received reading. A common residue needs proof.
T4.6(a) Exterior ray to A, relative-motion factor and L8. (b) HC, HP and
HV on a separating regular level along the route. For an evolving level
use ∂_T φ + dφ(V+w), including forward invariance at a boundary start.
T5.1 SA-4/F2 at the body's event, separate arrival and exterior γ=e_B/f
for the speed limit. A ray carries no proper-time clock.
T5.2 HC, HP, regular connecting null ray, timelike receiver and registration
criterion. The factor 1/(2e_B) belongs to the radial case.
T5.3 T1.2–3 and both parts of T4.6, including the boundary-start condition.
T5.4 SA-4 and T1.2 for platforms; D on a member's domain, HC for physical coverage.
T5.5 T5.4, own-surface and registration definitions. The explicit round
locations require the joined round rulers and their specified amount convention.
T6.1 Telescoping of positive platform clock ratios, joined links and L8.
T6.2 Common normalization and nonzero factors for telescoping; HC, HZ and
T4.1 for A's time, positivity for the sign. F2 transports carrier-rest
energies. Converting all other readings still needs A's remainder.
T6.3 T2.3, T4.5, T6.1–2. N_T is defined in native units; its value from
relay readings and its transport between different slices remain open.
T6.4 T4.6(b) and T6.2, hence HC, HP, HV and the inward condition throughout
an evolving chain, including all relay emissions.

### Premise and law ledger

HINT — msg_611/1397 select T (T is msg_611's 'A's time carried inward' at fixed places for the family with e_C = 1; for e_C ≠ 1, T runs at e_C times A's time at a fixed place and the factor is carried in N = M_A/e_C; T's moments differ from A's moments by w(x)); msg_1228/1229 direct the ruler reconstruction;
msg_864/1399 locate the grain. RULINGS msg_1243 names the observer.
UNTRACED — A3.1–4, SA-4 as three-object laws in this packet. A uses A3.1–3
and SA-4; B's physical reading also uses LAW (T); D's mathematical result
uses only the displayed family metric; interpreting own instruments uses SA-4.
IMPORT — BRIDGE C1/C2/C4/C8, local SR (L2), for F2's rest-energy conversion.
UNTRACED — H-P is LAW §2 step 3's formulation of the point-amount hints.
D12 is the far-field calibration reported by LAW §2 step 5 as OBSERVED.
Its primary raw observation is absent here. The dimension-independent
calculation uses LAW's supplied coefficient exactly.
DERIVED — CLOCKSTEP on A3.1–2; LAW (T) on H-P and its calibration; B2 split
on the stated exterior shared differential. Conditional identities in this
file require only their written data. No GR field equation enters.
EXPLANATION — openness, smoothness, symmetry, positivity, integrability
and orientation data delimit the mathematical classes. Poisson and eikonal
existence use the explicit analysis inputs. Neither selects physical rulers.
UNTRACED — evolving physical source/metric transport, selection of the
physical family, HP beyond its derived exterior class, HZ, HV, and grain
operators. HM's time convention is fixed; A3.4 supplies its physical law.
BEYOND retains L1/L5, L2, L6, L8, L9/L10, L11 wherever its corresponding
regional law, instrument, joined ruler, registration, path, or boundary
interpretation enters. These physical premises remain on the review list.
G8: six round-one theorems replayed. Twenty-three new general proofs, two real-line
calculus proofs for the requested class witnesses, one admitted analysis obligation.
The examples are satisfiability checks. No worked physical source or toy calculation.
The comparison premise is a single description laid over both sides.
An independently located origin and a received signal test the joint
physical HC/HP/HV restriction in T4.6; the scalar witness alone makes
no such registration prediction.
-/
end PastZero.Round2

#print axioms PastZero.Round2.shared_time_curl
#print axioms PastZero.Round2.flux_cancel
#print axioms PastZero.Round2.clock_and_current
#print axioms PastZero.Round2.exterior_iff
#print axioms PastZero.Round2.slice_derivative
#print axioms PastZero.Round2.native_clock
#print axioms PastZero.Round2.rest_total
#print axioms PastZero.Round2.amount_bridge
#print axioms PastZero.Round2.split_slice_derivative
#print axioms PastZero.Round2.flux_slice_correction
#print axioms PastZero.Round2.evolving_iff
#print axioms PastZero.Round2.trivial_space_share
#print axioms PastZero.Round2.flat_gradient_flux
#print axioms PastZero.Round2.flat_gradient_divergence
#print axioms PastZero.Round2.flat_poisson_totals
#print axioms PastZero.Round2.potential_threshold
#print axioms PastZero.Round2.regular_share_crossing
#print axioms PastZero.Round2.poisson_prescribe_regular_level
#print axioms PastZero.Round2.eikonal_transverse_initial_data
#print axioms PastZero.Round2.flat_local_existence
#print axioms PastZero.Round2.local_primitive_real
#print axioms PastZero.Round2.real_local_analysis
#print axioms PastZero.Round2.positive_local_eikonal
#print axioms PastZero.Round2.aligned_closed_iff
#print axioms PastZero.Round2.flat_crossing_totals
#print axioms PastZero.Round2.grain_speeds
#print axioms PastZero.Round2.grain_sites
#print axioms PastZero.Round2.grain_records
#print axioms PastZero.Round2.grain_balance
#print axioms PastZero.Round2.family_geodesic
#print axioms PastZero.Round2.velocity_sign_symmetry
