import Gemini.A.Lemmas

/-!
# Gemini · A · SameT (contract D.4; update U.10): Appendix D F–J and CS §10

Certified module (no `sorry`, no `axiom`).

The author's setup, in his words (HINT, 28 November 2026; a ruling ID was not supplied): "A
record isn't anything. It's just an observation that collapses the wave function" and "Yes, and
remember that our premise that it collapses everywhere at once and separately in each internal
dimension". The same-T update premise, as the edited CS (new L606–608) states it once: "When the
count moves, every clock and ruler changes at once, and so does the gravitational force that the
count sets: at one value of T … Positions, counts and forces are evaluated at that common T. The
bodies hold all the momentum; clocks and rulers hold none."

Premises: P-CS-M6 (UNTRACED; F_i = −c²∂B/∂x_i, dp_i/dT = F_i, bodies-only momentum),
P-W6-PR6 (HINT: premise 6; its quotation is traced to the gravity paper's premise 6, RP L777,
update U.5), P-CS-ZMF (HINT), P-CS-A1 (IMPORT, local special relativity), P-L1-CE, P-L1-CP (the
conservation laws; wording UNTRACED). P-CS-SAMET names the three premises of U.5 together.
General relativity's premise at this step, the L3 comparison (P-L3-RET, IMPORT): no preferred
global T-slicing exists and all gravitational updates are retarded at speed c, the pattern of
clocks and rulers carrying energy and momentum of its own. Rule 8: under P-CS-SAMET dP/dT = 0
exactly (AD-F1-4, AD-F3-2), and a trial delay leaves dP/dT = K[q(T − τ_d) − q(T)] ≠ 0 while q
changes (AD-G4-1); the burden is on general relativity's premise. The observation that could
decide: the time, at distance d, of the change in gravitational acceleration caused by a known
change at the source, with all momentum counted (AD G.3's split body).
-/

open Real Filter Topology MeasureTheory Set

set_option linter.unusedVariables false

namespace GUT.SameT

variable {n : ℕ}

/-- The same-T update premise (P-CS-SAMET; CS new L606–608; README new §3.2; update U.10) as one
named hypothesis: on the common T slices every body's momentum changes at the force the count
sets at the same T, F_i = −c²∂B/∂x_i evaluated at the configuration x(T). It replaces the
unnamed hypotheses `hp` of the contract's AD_F1_4, AD_F3_2 and AD_G2_1 (see the `_sameT`
theorems). (Placed in `GUT.SameT`, not `GUT.Update1`: the update's namespace grouped its text.) -/
structure SameTUpdate {n : ℕ} (c : ℝ) (B : Config n → ℝ) (x : ℝ → Config n)
    (p : Fin n → ℝ → E3) : Prop where
  hforce : ∀ i T, HasDerivAt (p i)
    (-(c ^ 2) • (InnerProductSpace.toDual ℝ E3).symm (dB B (x T) i)) T

/-! ### Class A -/

/-- AD-F1-1 (AD L13–15; CS L531–534), class A, P-CS-M6: if the gravitational work in every
displacement dx_i is −c²(∂B/∂x_i)·dx_i ("The gravitational work, the integral of f · dr for
that step, is its negative", CS L531), then F_i = −c²∂B/∂x_i. -/
theorem AD_F1_1 (c : ℝ) (Fi : E3) (D : E3 →L[ℝ] ℝ) (hwork : ∀ v, inner ℝ Fi v = -(c ^ 2) * D v) :
    Fi = -(c ^ 2) • (InnerProductSpace.toDual ℝ E3).symm D := by
  apply ext_inner_right ℝ
  intro v
  rw [hwork v, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]

/-- AD-F2-1 (AD L31; CS L554–560), class A, P-CS-A1 (IMPORT): for a constant count 𝓜 > 0 and
|v| < c, P = γ𝓜v = 0 iff v = 0: P = 0 uniquely selects v = 0. -/
theorem AD_F2_1 (M c : ℝ) (v : E3) (hM : 0 < M) (hc : 0 < c) (hv : ‖v‖ < c) :
    ((1 / Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2)) * M) • v = 0 ↔ v = 0 := by
  have hv2 : ‖v‖ ^ 2 / c ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; exact pow_lt_pow_left₀ hv (norm_nonneg v) two_ne_zero
  have hg : 0 < (1 / Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2)) * M :=
    mul_pos (one_div_pos.2 (Real.sqrt_pos.2 (by linarith))) hM
  rw [smul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hg.ne'
    · exact h
  · intro h; right; exact h

/-- AD-F2-2 (AD L37; CS L569), class A, along u (P-CS-A1, IMPORT): from t' = γ(t − u x/c²),
equal t' gives t₂ − t₁ = u(x₂ − x₁)/c² exactly, hence to first order in u/c. -/
theorem AD_F2_2 (γ u c t₁ t₂ x₁ x₂ : ℝ) (hγ : γ ≠ 0) (hc : 0 < c)
    (hsim : γ * (t₂ - u * x₂ / c ^ 2) = γ * (t₁ - u * x₁ / c ^ 2)) :
    t₂ - t₁ = u * (x₂ - x₁) / c ^ 2 := by
  have h := mul_left_cancel₀ hγ hsim
  have : u * (x₂ - x₁) / c ^ 2 = u * x₂ / c ^ 2 - u * x₁ / c ^ 2 := by ring
  rw [this]; linarith

/-- AD-F2-3 (AD L37; CS L569, L576), class A: constant total momentum also holds in inertial
frames with constant v ≠ 0, so choosing same-T updates in the zero-momentum frame is the model's
premise (P-CS-ZMF, the same-T update premise of 10.2), not a consequence of conservation alone;
general relativity's premise at this step is P-L3-RET (comparison). -/
theorem AD_F2_3 (M c : ℝ) (v : E3) (hM : 0 < M) (hc : 0 < c) (hv : 0 < ‖v‖) (hvc : ‖v‖ < c) :
    (∀ T₁ T₂ : ℝ, (fun _ : ℝ => ((1 / Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2)) * M) • v) T₁
        = (fun _ : ℝ => ((1 / Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2)) * M) • v) T₂) ∧
      ((1 / Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2)) * M) • v ≠ 0 := by
  refine ⟨fun _ _ => rfl, ?_⟩
  rw [Ne, AD_F2_1 M c v hM hc hvc]
  exact norm_pos_iff.1 hv

/-- AD-F3-1 (AD L43; CS L578–584), class A (P-CS-A1; P-L1-CE, P-L1-CP): E > 0 and
E² − c²|P|² > 0 give |c²P/E| < c, and the boost with u = c²P/E takes the momentum to zero
(P − (E/c²)u = 0); u is constant when E and P are. -/
theorem AD_F3_1 (E c : ℝ) (P : E3) (hE : 0 < E) (hc : 0 < c) (hinv : 0 < E ^ 2 - c ^ 2 * ‖P‖ ^ 2) :
    ‖(c ^ 2 / E) • P‖ < c ∧ P - (E / c ^ 2) • ((c ^ 2 / E) • P) = 0 := by
  constructor
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hcP : c * ‖P‖ < E := by
      have h1 : (c * ‖P‖) ^ 2 < E ^ 2 := by nlinarith
      exact (pow_lt_pow_iff_left₀ (by positivity) hE.le two_ne_zero).1 h1
    rw [div_mul_eq_mul_div, div_lt_iff₀ hE]
    nlinarith
  · rw [smul_smul, show E / c ^ 2 * (c ^ 2 / E) = 1 by field_simp, one_smul, sub_self]

/-- AD-G1-1 (AD L53; CS L602–611), class A, P-W6-PR6 (HINT): continual net emission across a
closed surface lowers 𝓜_enc(T), which at fixed m and r lowers G𝓜_enc m/r² at the same T. ("this
describes emission energy loss rather than deriving a propagation law from conservation alone",
the source's scope statement.) -/
theorem AD_G1_1 (G m r : ℝ) (M : ℝ → ℝ) (hG : 0 < G) (hm : 0 < m) (hr : 0 < r) (T₁ T₂ : ℝ)
    (hdec : M T₂ < M T₁) : G * M T₂ * m / r ^ 2 < G * M T₁ * m / r ^ 2 := by
  apply div_lt_div_of_pos_right _ (by positivity)
  have := mul_lt_mul_of_pos_left hdec hG
  exact mul_lt_mul_of_pos_right this hm

/-- AD-G1-2 (AD L53; CS L614–626, L348–354), class A: (i) for n ≥ 2 two different force
assignments with zero sum exist (conservation alone does not fix the individual forces); (ii)
ΣF_i = 0 fixes one force when all the others are given. -/
theorem AD_G1_2 (hn : 2 ≤ n) :
    (∃ F F' : Fin n → E3, ∑ i, F i = 0 ∧ ∑ i, F' i = 0 ∧ F ≠ F') ∧
      ∀ F : Fin (n + 1) → E3, ∑ i, F i = 0 → F (Fin.last n) = -∑ i : Fin n, F (Fin.castSucc i) := by
  refine ⟨?_, ?_⟩
  · set i0 : Fin n := ⟨0, by omega⟩
    set i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    set w : E3 := EuclideanSpace.single 0 1
    have hw : w ≠ 0 := by
      intro h; have := congrArg (fun z : E3 => z 0) h; simp [w] at this
    refine ⟨0, Pi.single i0 w - Pi.single i1 w, by simp, ?_, ?_⟩
    · simp [Finset.sum_sub_distrib, Finset.sum_pi_single']
    · intro h
      have := congrFun h i0
      simp [h01] at this
      exact hw this.symm
  · intro F hF
    rw [Fin.sum_univ_castSucc] at hF
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hF

/-- AD-G3-1 (AD L65), class A, P-CS-M5 (UNTRACED), P-AD-SPLIT (preparation): halves m₁/2 at
(0, ±s) and the unsplit body at (d, 0), inverse-square forces: the summed force on the halves
along the line is Gm₁m₂d/(d² + s²)^{3/2} = Kq, K = Gm₁m₂/d², q = (1 + s²/d²)^{−3/2}. -/
theorem AD_G3_1 (G m₁ m₂ d s : ℝ) (hd : 0 < d) (hs : 0 < s) :
    2 * (G * (m₁ / 2) * m₂ * d / (d ^ 2 + s ^ 2) ^ ((3 : ℝ) / 2))
      = (G * m₁ * m₂ / d ^ 2) * (1 + s ^ 2 / d ^ 2) ^ (-(3 : ℝ) / 2) := by
  have hd2 : 0 < d ^ 2 := by positivity
  have hds : 0 < d ^ 2 + s ^ 2 := by positivity
  have h1 : 1 + s ^ 2 / d ^ 2 = (d ^ 2 + s ^ 2) / d ^ 2 := by field_simp
  have h3 : (d ^ 2) ^ ((3 : ℝ) / 2) = d ^ 3 := by
    rw [← Real.rpow_natCast d 2, ← Real.rpow_mul hd.le]; norm_num
  rw [h1, Real.div_rpow hds.le hd2.le, show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring,
    Real.rpow_neg hds.le, Real.rpow_neg hd2.le, h3]
  have hp : 0 < (d ^ 2 + s ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hds _
  field_simp

/-- AD-G3-2 (AD L65), class A, P-W6-PR6 (HINT; bodies-only momentum): the zero sum fixes the
simultaneous reaction on the unsplit body as +Kq; keeping +K while the halves get −Kq would leave
an uncompensated momentum change rate K(1 − q). -/
theorem AD_G3_2 (K q F₀ : ℝ) : (F₀ - K * q = 0 ↔ F₀ = K * q) ∧ K - K * q = K * (1 - q) :=
  ⟨sub_eq_zero, by ring⟩

/-- AD-G4-1 (AD L69), class A, P-W6-PR6: 0 = dP/dT = F₀(T) − Kq(T) fixes F₀(T) = Kq(T) at the same
T; a trial delay τ_d > 0, F₀(T) = Kq(T − τ_d), gives dP/dT = K[q(T − τ_d) − q(T)]. -/
theorem AD_G4_1 (K τd T : ℝ) (q F₀ : ℝ → ℝ) :
    (F₀ T - K * q T = 0 ↔ F₀ T = K * q T) ∧
      K * q (T - τd) - K * q T = K * (q (T - τd) - q T) :=
  ⟨sub_eq_zero, by ring⟩

/-- The uniform-count interior profile of AD L99 (P-AD-UNI): F(s) = F₀ + αs², F₀ = 1 − 3L/(2R),
α = L/(2R³). -/
noncomputable def Fu (L R s : ℝ) : ℝ := 1 - 3 * L / (2 * R) + L / (2 * R ^ 3) * s ^ 2

/-- AD-J3-1 (AD L99), class A, the uniform-count interior profile P-AD-UNI (preparation):
F(s) = F₀ + αs² with F₀ = 1 − 3L/(2R) > 0 and N = √F: the central clock factor has the finite
limit N(0) = √F₀ (limiting redshift 1/√F₀ − 1). -/
theorem AD_J3_1 (L R : ℝ) (hL : 0 < L) (hR : 3 * L / 2 < R) :
    0 < Fu L R 0 ∧ Real.sqrt (Fu L R 0) = Real.sqrt (1 - 3 * L / (2 * R)) := by
  have hR0 : 0 < R := by linarith
  refine ⟨?_, by simp [Fu]⟩
  simp only [Fu]
  have : 3 * L / (2 * R) < 1 := by rw [div_lt_one (by positivity)]; linarith
  nlinarith

/-! ### Class B -/

theorem sum_pi_single_const (u : E3) : ∑ i : Fin n, (Pi.single i u : Config n) = fun _ => u := by
  ext j k
  simp [Finset.sum_apply, Pi.single_apply]

/-- AD-F1-2 (AD L17–21; CS L537–543; RM L73, L147), class B, P-CS-M6: for every n and every
differentiable, translation-invariant B : (Fin n → ℝ³) → ℝ, Σ_i ∂B/∂x_i = 0, hence ΣF_i = 0, at
every strength for which the specified differentiable count and force rule apply (CS L543). -/
theorem AD_F1_2 (B : Config n → ℝ) (hB : Differentiable ℝ B)
    (hinv : ∀ (x : Config n) (u : E3), B (fun i => x i + u) = B x) (x : Config n) :
    ∑ i, dB B x i = 0 := by
  -- the diagonal map u ↦ (u, …, u)
  set diag : E3 →L[ℝ] Config n := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ E3)
  have hdiag : ∀ u, diag u = fun _ => u := fun u => rfl
  have hcomp : HasFDerivAt (fun u : E3 => B (x + diag u)) ((fderiv ℝ B x).comp diag) 0 := by
    have h1 : HasFDerivAt (fun u : E3 => x + diag u) diag 0 :=
      (diag.hasFDerivAt).const_add x
    have h2 : HasFDerivAt B (fderiv ℝ B x) (x + diag 0) := by
      rw [map_zero, add_zero]; exact (hB x).hasFDerivAt
    exact h2.comp 0 h1
  have hconst : (fun u : E3 => B (x + diag u)) = fun _ => B x := by
    funext u; rw [hdiag]; exact hinv x u
  rw [hconst] at hcomp
  have hzero := hcomp.unique (hasFDerivAt_const (B x) 0)
  ext u
  rw [ContinuousLinearMap.sum_apply]
  simp only [dB, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
  rw [← map_sum (fderiv ℝ B x), sum_pi_single_const]
  have := congrArg (fun L => L u) hzero
  simpa [hdiag] using this

/-- AD-F1-3 (AD L21; CS L543), class B, P-CS-M6: for two scalar point counts with isotropic
separation d = |x₁ − x₂| and B = b(d), b differentiable and x₁ ≠ x₂: ∂B/∂x₁ = b'(d)d̂ and
∂B/∂x₂ = −b'(d)d̂, d̂ = (x₁ − x₂)/d, so F₁ = −F₂ along the joining line. -/
theorem AD_F1_3 (b : ℝ → ℝ) (x : Config 2) (hx : x 0 ≠ x 1) (hb : DifferentiableAt ℝ b ‖x 0 - x 1‖) :
    (∀ v, dB (fun y : Config 2 => b ‖y 0 - y 1‖) x 0 v
        = deriv b ‖x 0 - x 1‖ * inner ℝ ((‖x 0 - x 1‖)⁻¹ • (x 0 - x 1)) v) ∧
    (∀ v, dB (fun y : Config 2 => b ‖y 0 - y 1‖) x 1 v
        = -(deriv b ‖x 0 - x 1‖ * inner ℝ ((‖x 0 - x 1‖)⁻¹ • (x 0 - x 1)) v)) := by
  set z := x 0 - x 1 with hz
  have hz0 : z ≠ 0 := sub_ne_zero.2 hx
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  -- the difference map y ↦ y 0 − y 1 is linear
  set Dm : Config 2 →L[ℝ] E3 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => E3) 0 -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => E3) 1
  have hDm : ∀ y, Dm y = y 0 - y 1 := fun y => rfl
  -- derivative of y ↦ ‖y 0 − y 1‖ = √(‖Dm y‖²)
  have hsq : HasFDerivAt (fun y : Config 2 => ‖Dm y‖ ^ 2) ((2 • innerSL ℝ (Dm x)).comp Dm) x := by
    have := (Dm.hasFDerivAt (x := x)).norm_sq
    convert this using 1
    ext v; simp [two_smul]
  have hnorm : HasFDerivAt (fun y : Config 2 => ‖Dm y‖)
      ((1 / (2 * ‖z‖)) • (2 • innerSL ℝ (Dm x)).comp Dm) x := by
    have h := hsq.sqrt (by rw [hDm, ← hz]; positivity)
    have he : (fun y : Config 2 => Real.sqrt (‖Dm y‖ ^ 2)) = fun y => ‖Dm y‖ := by
      funext y; exact Real.sqrt_sq (norm_nonneg _)
    rw [he] at h
    convert h using 2
    rw [hDm, ← hz, Real.sqrt_sq (norm_nonneg _)]
  have hfull : HasFDerivAt (fun y : Config 2 => b ‖y 0 - y 1‖)
      (deriv b ‖z‖ • ((1 / (2 * ‖z‖)) • (2 • innerSL ℝ (Dm x)).comp Dm)) x := by
    have hb' : HasDerivAt b (deriv b ‖z‖) ‖Dm x‖ := by rw [hDm, ← hz]; exact hb.hasDerivAt
    exact hb'.comp_hasFDerivAt x hnorm
  have hfd : fderiv ℝ (fun y : Config 2 => b ‖y 0 - y 1‖) x =
      deriv b ‖z‖ • ((1 / (2 * ‖z‖)) • (2 • innerSL ℝ (Dm x)).comp Dm) := hfull.fderiv
  have hDx : Dm x = z := rfl
  have key : ∀ w, fderiv ℝ (fun y : Config 2 => b ‖y 0 - y 1‖) x w =
      deriv b ‖z‖ * (inner ℝ z (Dm w) / ‖z‖) := by
    intro w
    rw [hfd, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply, hDx]
    simp only [smul_eq_mul, nsmul_eq_mul]
    field_simp
    push_cast; ring
  have hD0 : ∀ v : E3, Dm (Pi.single 0 v) = v := fun v => by simp [hDm]
  have hD1 : ∀ v : E3, Dm (Pi.single 1 v) = -v := fun v => by simp [hDm]
  constructor
  · intro v
    simp only [dB, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
    rw [key, hD0, real_inner_smul_left]
    field_simp
  · intro v
    simp only [dB, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
    rw [key, hD1, real_inner_smul_left, inner_neg_right]
    field_simp

/-- AD-F1-4 (AD L23–27; CS L546–552; RM L73, L149), class B, P-CS-M6, P-W6-PR6: for
differentiable p_i with p_i' = F_i(T) and ΣF_i(T) = 0, P = Σp_i has P' = 0. (The contract's
signature; the U.10 form with the same-T premise as one named hypothesis is `AD_F1_4_sameT`.) -/
theorem AD_F1_4 (p Fo : Fin n → ℝ → E3) (T : ℝ) (hp : ∀ i, HasDerivAt (p i) (Fo i T) T)
    (hsum : ∑ i, Fo i T = 0) : HasDerivAt (fun T => ∑ i, p i T) 0 T := by
  have := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hp i)
  rw [hsum] at this
  exact this

/-- AD-F1-4 in the form of update U.10 (README new §3.2): under the same-T update premise
`SameTUpdate` with a differentiable translation-invariant count B, dP/dT = 0 at every T. -/
theorem AD_F1_4_sameT (c : ℝ) (B : Config n → ℝ) (hB : Differentiable ℝ B)
    (hinv : ∀ (y : Config n) (u : E3), B (fun i => y i + u) = B y) (x : ℝ → Config n)
    (p : Fin n → ℝ → E3) (hS : SameTUpdate c B x p) (T : ℝ) :
    HasDerivAt (fun T => ∑ i, p i T) 0 T := by
  apply AD_F1_4 p (fun i T => -(c ^ 2) • (InnerProductSpace.toDual ℝ E3).symm (dB B (x T) i)) T
    (fun i => hS.hforce i T)
  rw [← Finset.smul_sum, ← map_sum, AD_F1_2 B hB hinv (x T), map_zero, smul_zero]

/-- AD-F3-2 (AD L45–47; CS L587–599), class B, P-CS-M6: integrating
p_i(T) = p_i(T₀) − c²∫_{T₀}^T ∂B/∂x_i ds and summing gives P(T) = P(T₀) for every solution of
the force evolution ("an exact total-momentum invariant", CS L599). -/
theorem AD_F3_2 (c T₀ : ℝ) (x : ℝ → Config n) (B : Config n → ℝ) (p : Fin n → ℝ → E3)
    (hB : ContDiff ℝ 1 B) (hx : Continuous x) (hinv : ∀ y u, B (fun i => y i + u) = B y)
    (hp : ∀ i s, p i s = p i T₀ -
      c ^ 2 • ∫ σ in T₀..s, (InnerProductSpace.toDual ℝ E3).symm (dB B (x σ) i)) (T : ℝ) :
    ∑ i, p i T = ∑ i, p i T₀ := by
  have hBd : Differentiable ℝ B := hB.differentiable (by norm_num)
  have hcont : ∀ i, Continuous fun σ => (InnerProductSpace.toDual ℝ E3).symm (dB B (x σ) i) := by
    intro i
    have h1 : Continuous fun σ => fderiv ℝ B (x σ) := (hB.continuous_fderiv (by norm_num)).comp hx
    have h2 : Continuous fun σ => dB B (x σ) i := by
      unfold dB
      exact h1.clm_comp continuous_const
    exact (InnerProductSpace.toDual ℝ E3).symm.continuous.comp h2
  rw [Finset.sum_congr rfl (fun i _ => hp i T)]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum,
    ← intervalIntegral.integral_finsetSum (fun i _ => (hcont i).intervalIntegrable _ _)]
  have hz : ∀ σ, ∑ i, (InnerProductSpace.toDual ℝ E3).symm (dB B (x σ) i) = 0 := by
    intro σ; rw [← map_sum, AD_F1_2 B hBd hinv (x σ), map_zero]
  simp_rw [hz]
  simp

/-- AD-G2-1 (AD L57; CS L637–651), class B: AD-F3-2 on [T₁, T₂]: P(T₂) − P(T₁) = 0 across any
interval, provided all parts of a changing source (including recoil during splitting or
emission) are included. -/
theorem AD_G2_1 (c T₁ T₂ : ℝ) (x : ℝ → Config n) (B : Config n → ℝ) (p : Fin n → ℝ → E3)
    (hB : ContDiff ℝ 1 B) (hx : Continuous x) (hinv : ∀ y u, B (fun i => y i + u) = B y)
    (hp : ∀ i s, p i s = p i T₁ -
      c ^ 2 • ∫ σ in T₁..s, (InnerProductSpace.toDual ℝ E3).symm (dB B (x σ) i)) :
    ∑ i, p i T₂ - ∑ i, p i T₁ = 0 := by
  rw [AD_F3_2 c T₁ x B p hB hx hinv hp T₂, sub_self]

/-- AD-F3-2 / AD-G2-1 in the form of update U.10: under `SameTUpdate` with a differentiable
translation-invariant count, P(T) = P(T₀) for all T. -/
theorem AD_F3_2_sameT (c : ℝ) (B : Config n → ℝ) (hB : Differentiable ℝ B)
    (hinv : ∀ (y : Config n) (u : E3), B (fun i => y i + u) = B y) (x : ℝ → Config n)
    (p : Fin n → ℝ → E3) (hS : SameTUpdate c B x p) (T₀ T : ℝ) :
    ∑ i, p i T = ∑ i, p i T₀ := by
  have hd : ∀ t, HasDerivAt (fun T => ∑ i, p i T) 0 t :=
    fun t => AD_F1_4_sameT c B hB hinv x p hS t
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) T T₀

/-- AD-G5-1 (AD L73–75), class B, P-CS-M6 (on the point-source class of CS-8-1): for C¹ L_a, x_a
and x ≠ x_a(T), the T-derivative at fixed x of F(x, T) = 1 − ΣL_a(T)/|x − x_a(T)| is
−Σ[L̇_a/R_a + L_a R_a·v_a/R_a³], R_a = x − x_a(T). -/
theorem AD_G5_1 {m : ℕ} (La : Fin m → ℝ → ℝ) (xa : Fin m → ℝ → E3) (dL : Fin m → ℝ) (va : Fin m → E3)
    (x : E3) (T : ℝ) (hL : ∀ a, HasDerivAt (La a) (dL a) T) (hx : ∀ a, HasDerivAt (xa a) (va a) T)
    (hne : ∀ a, x ≠ xa a T) :
    HasDerivAt (fun T => 1 - ∑ a, La a T / ‖x - xa a T‖)
      (-∑ a, (dL a / ‖x - xa a T‖ + La a T * inner ℝ (x - xa a T) (va a) / ‖x - xa a T‖ ^ 3)) T := by
  have hterm : ∀ a, HasDerivAt (fun T => La a T / ‖x - xa a T‖)
      (dL a / ‖x - xa a T‖ + La a T * inner ℝ (x - xa a T) (va a) / ‖x - xa a T‖ ^ 3) T := by
    intro a
    have hz : HasDerivAt (fun T => x - xa a T) (-va a) T := (hx a).const_sub x
    have hz0 : x - xa a T ≠ 0 := sub_ne_zero.2 (hne a)
    have hn : 0 < ‖x - xa a T‖ := norm_pos_iff.2 hz0
    have hsq := hz.norm_sq
    have hnorm : HasDerivAt (fun T => ‖x - xa a T‖)
        (2 * inner ℝ (x - xa a T) (-va a) / (2 * ‖x - xa a T‖)) T := by
      have h := hsq.sqrt (by positivity)
      have he : (fun T => Real.sqrt (‖x - xa a T‖ ^ 2)) = fun T => ‖x - xa a T‖ := by
        funext t; exact Real.sqrt_sq (norm_nonneg _)
      rw [he, Real.sqrt_sq (norm_nonneg _)] at h
      exact h
    have h := (hL a).div hnorm hn.ne'
    convert h using 1
    rw [inner_neg_right]
    field_simp
    ring
  have := (HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => hterm a)).const_sub 1
  simpa using this

/-- AD-G5-2 (AD L77–81), class B, P-CS-M3 (UNTRACED), P-CS-A2 (IMPORT), on L < r₁ < r₂: an
optical report along an outward static exterior radial leg with dℓ = dr/f, dτ_held = f dt and
dℓ/dτ_held = c has dt = dr/(cF), Δt = (1/c)∫ dr/F. The light carries the report; the update
itself is at once (the same-T premise). -/
theorem AD_G5_2 (L c r₁ r₂ : ℝ) (hL : 0 < L) (hc : 0 < c) (h₁ : L < r₁) (h₁₂ : r₁ < r₂) :
    (∀ r, L < r → (1 / Real.sqrt (1 - L / r)) / (c * Real.sqrt (1 - L / r)) = 1 / (c * (1 - L / r))) ∧
      ∫ r in r₁..r₂, 1 / (c * (1 - L / r)) = (1 / c) * ∫ r in r₁..r₂, 1 / (1 - L / r) := by
  refine ⟨fun r hr => ?_, ?_⟩
  · have hpos := Lemmas.one_sub_div_pos hL hr
    have hs : Real.sqrt (1 - L / r) ^ 2 = 1 - L / r := Real.sq_sqrt hpos.le
    have hs0 : 0 < Real.sqrt (1 - L / r) := Real.sqrt_pos.2 hpos
    generalize Real.sqrt (1 - L / r) = S at hs hs0 ⊢
    rw [← hs]; field_simp
  · rw [← intervalIntegral.integral_const_mul]
    congr 1; funext r; rw [one_div_mul_one_div]

/-- The Laplacian of the induced ruler h (AD J1). -/
noncomputable def lapH (h : E3 → Matrix (Fin 3) (Fin 3) ℝ) (u : E3 → ℝ) (x : E3) : ℝ :=
  (1 / Real.sqrt (h x).det) * ∑ i : Fin 3, fderiv ℝ (fun y => Real.sqrt (h y).det *
    ∑ j : Fin 3, (h y)⁻¹ i j * fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)

/-- AD-J1-1 (AD L87–95), class B, under the ruler premise P-AD-RULER (UNTRACED): on an open set
with f > 0 where h = f⁻²nnᵀ + C (transverse C with det 1; `hdet`, `hlong` are its consequences
the source uses): √det h = 1/f, Δ_h f = (f/2)Δ_grid F, and Δ_grid F = 0 ⟹ Δ_h f = 0. The
hypothesis ∇f ≠ 0 (stationary points excluded, D0 L95) is kept as in the source; the proof does
not use it. -/
theorem AD_J1_1 (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ) (U : Set E3) (hU : IsOpen U)
    (hf : ContDiff ℝ 2 f) (hpos : ∀ y ∈ U, 0 < f y) (hgrad : ∀ y ∈ U, fderiv ℝ f y ≠ 0)
    (hdet : ∀ y ∈ U, (h y).det = f y ^ (-(2 : ℤ)))
    (hlong : ∀ y ∈ U, ∀ i, ∑ j, (h y)⁻¹ i j * fderiv ℝ f y (EuclideanSpace.single j 1)
      = f y ^ 2 * fderiv ℝ f y (EuclideanSpace.single i 1)) (x : E3) (hx : x ∈ U) :
    Real.sqrt (h x).det = 1 / f x ∧ lapH h f x = f x / 2 * lap3 (fun y => f y ^ 2) x ∧
      (lap3 (fun y => f y ^ 2) x = 0 → lapH h f x = 0) := by
  have hsd : ∀ y ∈ U, Real.sqrt (h y).det = 1 / f y := by
    intro y hy
    rw [hdet y hy, zpow_neg, zpow_two, Real.sqrt_inv, Real.sqrt_mul_self (hpos y hy).le, one_div]
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  -- f² has ∂_i(f²) = 2 f ∂_i f
  have hsqd : ∀ y i, fderiv ℝ (fun y => f y ^ 2) y (EuclideanSpace.single i 1) =
      2 * f y * fderiv ℝ f y (EuclideanSpace.single i 1) := by
    intro y i
    have := ((hfd y).hasFDerivAt.pow 2).fderiv
    rw [this]
    simp
  -- the inner functions agree near x with ½ ∂_i(f²)
  have hev : ∀ i, (fun y => Real.sqrt (h y).det * ∑ j : Fin 3, (h y)⁻¹ i j *
      fderiv ℝ f y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      (fun y => (1 / 2) * fderiv ℝ (fun y => f y ^ 2) y (EuclideanSpace.single i 1)) := by
    intro i
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [hsd y hy, hlong y hy i, hsqd y i]
    have := (hpos y hy).ne'
    field_simp
  have hdiff2 : ∀ i, DifferentiableAt ℝ
      (fun y => fderiv ℝ (fun y => f y ^ 2) y (EuclideanSpace.single i 1)) x := by
    intro i
    have h2 : ContDiff ℝ 2 (fun y => f y ^ 2) := hf.pow 2
    have h3 : ContDiff ℝ 1 (fderiv ℝ (fun y => f y ^ 2)) := h2.fderiv_right (by norm_num)
    exact ((h3.clm_apply contDiff_const).differentiable (by norm_num)) x
  have hlapH : lapH h f x = f x / 2 * lap3 (fun y => f y ^ 2) x := by
    unfold lapH lap3
    rw [hsd x hx, one_div_one_div]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [(hev i).fderiv_eq, fderiv_const_mul (hdiff2 i)]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  exact ⟨hsd x hx, hlapH, fun h0 => by rw [hlapH, h0, mul_zero]⟩

/-- AD-J3-2 (AD L99–103), class B, P-AD-UNI: along s(ℓ) with ds/dℓ = N(s) = √F(s):
d²s/dℓ² = αs, dN/dℓ = αs, d²N/dℓ² = αN, and K_θφ = (1 − (ds/dℓ)²)/s² = 3L/(2Rs²) − α;
α = L/(2R³). (With CS-9.2-1 these are the orthonormal components of the interior metric.) -/
theorem AD_J3_2 (L R : ℝ) (hL : 0 < L) (hR : 3 * L / 2 < R) (s : ℝ → ℝ) (hs : ContDiff ℝ 2 s)
    (hode : ∀ l, deriv s l = Real.sqrt (Fu L R (s l))) (l : ℝ) (hpos : 0 < s l) :
    deriv (deriv s) l = L / (2 * R ^ 3) * s l ∧
    deriv (fun l => Real.sqrt (Fu L R (s l))) l = L / (2 * R ^ 3) * s l ∧
    deriv (deriv (fun l => Real.sqrt (Fu L R (s l)))) l = L / (2 * R ^ 3) * Real.sqrt (Fu L R (s l)) ∧
    (1 - deriv s l ^ 2) / s l ^ 2 = 3 * L / (2 * R * s l ^ 2) - L / (2 * R ^ 3) := by
  have hR0 : 0 < R := by linarith
  have hF0 : 0 < 1 - 3 * L / (2 * R) := by
    have : 3 * L / (2 * R) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hFpos : ∀ t, 0 < Fu L R t := fun t => by
    simp only [Fu]; have : 0 ≤ L / (2 * R ^ 3) * t ^ 2 := by positivity
    linarith
  have hsd : Differentiable ℝ s := hs.differentiable (by norm_num)
  set α := L / (2 * R ^ 3) with hα
  -- d/dl √(F(s(l))) = α s(l) at every l
  have hN : ∀ t, HasDerivAt (fun l => Real.sqrt (Fu L R (s l))) (α * s t) t := by
    intro t
    have hFd : HasDerivAt (fun l => Fu L R (s l)) (α * (2 * s t * deriv s t)) t := by
      have h0 : HasDerivAt (fun l => s l ^ 2) (↑2 * s t ^ (2 - 1) * deriv s t) t :=
        (hsd t).hasDerivAt.pow 2
      have h2 : HasDerivAt (fun l => 1 - 3 * L / (2 * R) + α * s l ^ 2)
          (α * (↑2 * s t ^ (2 - 1) * deriv s t)) t := (h0.const_mul α).const_add _
      show HasDerivAt (fun l => 1 - 3 * L / (2 * R) + α * s l ^ 2) _ t
      convert h2 using 1
      push_cast; ring
    have h := hFd.sqrt (hFpos (s t)).ne'
    convert h using 1
    rw [hode t]
    have := Real.sqrt_pos.2 (hFpos (s t))
    field_simp
  have hderiv_s : deriv s = fun l => Real.sqrt (Fu L R (s l)) := funext hode
  have hN' : deriv (fun l => Real.sqrt (Fu L R (s l))) = fun t => α * s t :=
    funext fun t => (hN t).deriv
  refine ⟨?_, (hN l).deriv, ?_, ?_⟩
  · rw [hderiv_s]; exact (hN l).deriv
  · rw [hN']
    have := ((hsd l).hasDerivAt.const_mul α).deriv
    rw [this, hode l]
  · rw [hode l, Real.sq_sqrt (hFpos _).le]
    simp only [Fu, hα]
    field_simp
    ring

/-- AD-J3-3 (AD L105–107), class B, P-AD-UNI: R_abcdR^abcd = 4[5α² + (3L/(2Rs²) − α)²] and
s⁴·K → 9L²/R² as s → 0⁺. -/
theorem AD_J3_3 (L R : ℝ) (hL : 0 < L) (hR : 3 * L / 2 < R) :
    Tendsto (fun s => s ^ 4 * (4 * (5 * (L / (2 * R ^ 3)) ^ 2 +
      (3 * L / (2 * R * s ^ 2) - L / (2 * R ^ 3)) ^ 2))) (𝓝[>] 0) (𝓝 (9 * L ^ 2 / R ^ 2)) := by
  have hR0 : 0 < R := by linarith
  set α := L / (2 * R ^ 3)
  set g : ℝ → ℝ := fun s => 4 * (5 * α ^ 2 * s ^ 4 + (3 * L / (2 * R) - α * s ^ 2) ^ 2) with hg
  have hgc : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
    have : Continuous g := by simp only [hg]; fun_prop
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hg0 : g 0 = 9 * L ^ 2 / R ^ 2 := by simp only [hg]; field_simp; ring
  rw [hg0] at hgc
  refine hgc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := (show (0:ℝ) < s from hs).ne'
  simp only [hg]
  field_simp

/-- AD-J3-4 (AD L107), class B, P-AD-UNI: N(0) = √F₀ is finite, the clock gradient αs → 0, and
K_θφ → +∞ as s → 0⁺: a finite central clock limit or vanishing central force does not by itself
remove the angular-curvature divergence of that interior ruler (a tension with W6-11-1, kept and
not chosen). -/
theorem AD_J3_4 (L R : ℝ) (hL : 0 < L) (hR : 3 * L / 2 < R) :
    Tendsto (fun s => Real.sqrt (Fu L R s)) (𝓝[>] 0) (𝓝 (Real.sqrt (Fu L R 0))) ∧
    Tendsto (fun s => L / (2 * R ^ 3) * s) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun s => 3 * L / (2 * R * s ^ 2) - L / (2 * R ^ 3)) (𝓝[>] 0) atTop := by
  have hR0 : 0 < R := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have : Continuous fun s => Real.sqrt (Fu L R s) := by unfold Fu; fun_prop
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · have : Tendsto (fun s : ℝ => L / (2 * R ^ 3) * s) (𝓝 0) (𝓝 (L / (2 * R ^ 3) * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    simpa using this.mono_left nhdsWithin_le_nhds
  · have hsq : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ => s ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := tendsto_id.pow 2
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact pow_pos (show (0:ℝ) < s from hs) 2
    have hinv := (tendsto_inv_nhdsGT_zero.comp hsq).const_mul_atTop
      (show (0 : ℝ) < 3 * L / (2 * R) by positivity)
    refine tendsto_atTop_add_const_right _ (-(L / (2 * R ^ 3))) hinv |>.congr ?_
    intro s
    simp only [Function.comp]
    rw [sub_eq_add_neg]
    congr 1
    field_simp

end GUT.SameT

/-! ### Axiom audit (generated by reports/scripts/add_print_axioms.py; do not edit) -/
#print axioms GUT.SameT.AD_F1_1
#print axioms GUT.SameT.AD_F2_1
#print axioms GUT.SameT.AD_F2_2
#print axioms GUT.SameT.AD_F2_3
#print axioms GUT.SameT.AD_F3_1
#print axioms GUT.SameT.AD_G1_1
#print axioms GUT.SameT.AD_G1_2
#print axioms GUT.SameT.AD_G3_1
#print axioms GUT.SameT.AD_G3_2
#print axioms GUT.SameT.AD_G4_1
#print axioms GUT.SameT.AD_J3_1
#print axioms GUT.SameT.sum_pi_single_const
#print axioms GUT.SameT.AD_F1_2
#print axioms GUT.SameT.AD_F1_3
#print axioms GUT.SameT.AD_F1_4
#print axioms GUT.SameT.AD_F1_4_sameT
#print axioms GUT.SameT.AD_F3_2
#print axioms GUT.SameT.AD_G2_1
#print axioms GUT.SameT.AD_F3_2_sameT
#print axioms GUT.SameT.AD_G5_1
#print axioms GUT.SameT.AD_G5_2
#print axioms GUT.SameT.AD_J1_1
#print axioms GUT.SameT.AD_J3_2
#print axioms GUT.SameT.AD_J3_3
#print axioms GUT.SameT.AD_J3_4
-- end of axiom audit
