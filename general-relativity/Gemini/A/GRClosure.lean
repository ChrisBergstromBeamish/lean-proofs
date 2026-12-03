import Gemini.A.Lemmas

/-!
# Gemini · A · GRClosure (contract D.5): W6 §§4–5 and the context section; Appendix C

Certified module (no `sorry`, no `axiom`). The coordinate claims that need the curvature of a
metric (AC-5-x, AC-7-x, W6-4-3, W6-5-1, E-17's Christoffel symbol, AC-8-2) are in
`Gemini.A.GRCurv`, on the diagonal-metric framework of `Gemini.A.Curv`.

**Whose statements these are.** Appendix C's premises P1–P4 are general relativity's (adopted
within AC, L2, origin GR; P-AC-P1 … P-AC-P4, IMPORT). W6 Section 3 from "To achieve full field
closure", and W6 Sections 4 and 5, are general relativity's, kept as the comparison theory (the
author's decision of 29 November 2026, msg_815; EDITS.md §9; the status note at new W6 L125:
"They are not this model's update law: read as this model's evolution in time, they would be a
second update law, in conflict with the same-T update premise (Curved Space V3, Section 10.2,
point 1)"). So W6-4-x and W6-5-x below are the comparison theory's statements, each with the
premise of general relativity it states (P-GR-EFE: G_μν = (8πG/c⁴)T_μν; P-L1-COV: ∇_μT^μν = 0 in
general relativity's covariant form; P-W6-LIN, P-W6-NEWT; P-L3-SCHW, Birkhoff). The model's own
statements in this module are W6-CX-1 (the author's structural condition, msg_802) and W6-CX-7
(update U.6), whose formal content needs only that the enclosed count does not change.

Rule 8: the package's conservation track reaches the static exterior without G = κT (W6-10-1,
CS-6-3, in `Gemini.A.WorkIntegral`); W6-5-1 shows that conservation and the Bianchi identity do
not force G = κT (E-16).
-/

open Real Filter Topology MeasureTheory Set

set_option linter.unusedVariables false

namespace GUT.GRClosure
open Coord

/-! ### Appendix C §1: the coordinate formulas (P-MATH-COORD, mathematics) -/

/-- AC-1-3 (AC L65–71; RT C2 L165), class A: the Ricci contraction R^α_{μαν} of the coordinate
Riemann formula, for arrays Γ symmetric in the lower pair and dΓ (dΓ m a b c = ∂_m Γ^a_{bc},
symmetric in b c), equals ∂_αΓ^α_{μν} − ∂_νΓ^α_{μα} + Γ^α_{αλ}Γ^λ_{μν} − Γ^α_{νλ}Γ^λ_{μα}. -/
theorem AC_1_3 (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (dΓ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hΓ : ∀ a b c, Γ a b c = Γ a c b) (hdΓ : ∀ m a b c, dΓ m a b c = dΓ m a c b) (μ ν : Fin 4) :
    ∑ a, (dΓ a a ν μ - dΓ ν a a μ + ∑ l, (Γ a a l * Γ l ν μ - Γ a ν l * Γ l a μ))
      = ∑ a, dΓ a a μ ν - ∑ a, dΓ ν a μ a + ∑ a, ∑ l, Γ a a l * Γ l μ ν
        - ∑ a, ∑ l, Γ a ν l * Γ l μ a := by
  have h1 : ∀ a, dΓ a a ν μ - dΓ ν a a μ + ∑ l, (Γ a a l * Γ l ν μ - Γ a ν l * Γ l a μ) =
      dΓ a a μ ν - dΓ ν a μ a + (∑ l, Γ a a l * Γ l μ ν - ∑ l, Γ a ν l * Γ l μ a) := by
    intro a
    rw [hdΓ a a ν μ, hdΓ ν a a μ, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hΓ l ν μ, hΓ l a μ]
  rw [Finset.sum_congr rfl (fun a _ => h1 a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- AC-1-5 (AC L77–79), class A: the first Bianchi identity R^α_{[βμν]} = 0 for the coordinate
formula, with Γ symmetric in the lower indices and symmetric derivative arrays. -/
theorem AC_1_5 (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (dΓ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hΓ : ∀ a b c, Γ a b c = Γ a c b) (hdΓ : ∀ m a b c, dΓ m a b c = dΓ m a c b) (α β μ ν : Fin 4) :
    let R := fun (ρ σ m n : Fin 4) =>
      dΓ m ρ n σ - dΓ n ρ m σ + ∑ l, (Γ ρ m l * Γ l n σ - Γ ρ n l * Γ l m σ)
    R α β μ ν + R α μ ν β + R α ν β μ = 0 := by
  intro R
  simp only [R]
  have hs : ∑ l, (Γ α μ l * Γ l ν β - Γ α ν l * Γ l μ β) +
      ∑ l, (Γ α ν l * Γ l β μ - Γ α β l * Γ l ν μ) +
      ∑ l, (Γ α β l * Γ l μ ν - Γ α μ l * Γ l β ν) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro l _
    rw [hΓ l ν β, hΓ l μ β, hΓ l ν μ]
    ring
  rw [hdΓ μ α ν β, hdΓ ν α μ β, hdΓ β α ν μ]
  linarith [hs]

/-- AC-8-3 (AC L337–339), class A (E-36): differentiating the written first integral
(du/dφ)² + u² = (E² − 1)/L² + (r_s/L²)u + r_s u³, r_s = 2GM/c², gives
u'' + u = GM/(c²L²) + (3GM/c²)u²; the displayed GM/L² equals GM/(c²L²) exactly when c = 1. The
orbit equation is general relativity's (P-AC-P2, IMPORT; the comparison side). -/
theorem AC_8_3 (E L G M c : ℝ) (hL : L ≠ 0) (hc : 0 < c) (hGM : 0 < G * M) :
    (∀ u : ℝ, (Polynomial.derivative (Polynomial.C ((E ^ 2 - 1) / L ^ 2) +
        Polynomial.C (2 * G * M / c ^ 2 / L ^ 2) * Polynomial.X +
        Polynomial.C (2 * G * M / c ^ 2) * Polynomial.X ^ 3)).eval u / 2
      = G * M / (c ^ 2 * L ^ 2) + 3 * G * M / c ^ 2 * u ^ 2) ∧
    (G * M / (c ^ 2 * L ^ 2) = G * M / L ^ 2 ↔ c ^ 2 = 1) := by
  refine ⟨fun u => ?_, ?_⟩
  · simp [Polynomial.derivative_X_pow]
    field_simp
    ring
  · have hc2 : c ^ 2 ≠ 0 := by positivity
    have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
    constructor
    · intro h
      field_simp at h
      have : G * M * (c ^ 2 - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 hGM.ne'
      · linarith
    · intro h; rw [h]; ring

/-- AC-8-4 (AC L341–343), class A, PF (E-09), decided: substituting u₀ = (GM/L²)(1 + e cos φ)
into (3GM/c²)u² gives (3G³M³/(c²L⁴))(1 + 2e cos φ + e² cos² φ); the printed coefficient
3G²M²/(c²L⁴) differs (`AC_8_4_dimension`). (General relativity's orbit equation, comparison.) -/
theorem AC_8_4 (G M c L e φ : ℝ) (hc : 0 < c) (hL : L ≠ 0) :
    3 * G * M / c ^ 2 * (G * M / L ^ 2 * (1 + e * Real.cos φ)) ^ 2
      = 3 * G ^ 3 * M ^ 3 / (c ^ 2 * L ^ 4) * (1 + 2 * e * Real.cos φ + e ^ 2 * Real.cos φ ^ 2) := by
  have : c ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- AC-8-4, the dimensions (exponents of length, time, and the rest-energy-carrying constant M):
G ~ (3, −2, −1), M ~ (0, 0, 1), c ~ (1, −1, 0), L ~ (2, −1, 0). The printed 3G²M²/(c²L⁴) has
(−4, 2, 0); u needs (−1, 0, 0), which 3G³M³/(c²L⁴) has. -/
theorem AC_8_4_dimension :
    (2 * (3 : ℤ) + 2 * 0 - 2 * 1 - 4 * 2, 2 * (-2 : ℤ) - 2 * (-1) - 4 * (-1), 2 * (-1 : ℤ) + 2 * 1) = (-4, 2, 0) ∧
    (3 * (3 : ℤ) - 2 * 1 - 4 * 2, 3 * (-2 : ℤ) - 2 * (-1) - 4 * (-1), 3 * (-1 : ℤ) + 3 * 1) = (-1, 0, 0) := by
  decide

/-- AC-8-6 (AC L385), class A, PF (E-10): the summary table's radicand
(E² − 1)/L² − u² + r_s u³ omits the term (r_s/L²)u of AC-8-2's first integral (for u ≠ 0). -/
theorem AC_8_6 (E L rs u : ℝ) (hL : L ≠ 0) (hrs : rs ≠ 0) (hu : u ≠ 0) :
    (E ^ 2 - 1) / L ^ 2 - u ^ 2 + rs * u ^ 3 ≠ (E ^ 2 - 1) / L ^ 2 + rs / L ^ 2 * u - u ^ 2 + rs * u ^ 3 := by
  intro h
  have : rs / L ^ 2 * u = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · rw [div_eq_zero_iff] at h1
    rcases h1 with h2 | h2
    · exact hrs h2
    · exact pow_ne_zero 2 hL h2
  · exact hu h1

/-- AC-7-3 (AC L305–311, L384), class B, PF (E-08), decided: ∫₀¹ r²/√(1 − r²) dr = π/4. -/
theorem AC_7_3_computed : ∫ r in (0 : ℝ)..1, r ^ 2 / Real.sqrt (1 - r ^ 2) = π / 4 := by
  set F : ℝ → ℝ := fun r => (Real.arcsin r - r * Real.sqrt (1 - r ^ 2)) / 2 with hF
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (x ^ 2 / Real.sqrt (1 - x ^ 2)) x := by
    intro x hx
    have hx1 : x ≠ 1 := hx.2.ne
    have hxm : x ≠ -1 := by linarith [hx.1]
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hs : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.2 hpos
    have ha := Real.hasDerivAt_arcsin hxm hx1
    have hq : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * x)) x := by
      have := (hasDerivAt_pow 2 x).const_sub 1
      convert this using 1; push_cast; ring
    have hsq := hq.sqrt hpos.ne'
    have hprod := (hasDerivAt_id' x).mul hsq
    have h := (ha.sub hprod).div_const 2
    convert h using 1
    have hs2 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hpos.le
    field_simp
    nlinarith [hs2]
  have hcont : ContinuousOn F (Icc 0 1) := by
    have : Continuous F := by
      simp only [hF]
      exact ((Real.continuous_arcsin.sub (continuous_id.mul
        (continuous_const.sub (continuous_id.pow 2)).sqrt)).div_const 2)
    exact this.continuousOn
  have hint : IntervalIntegrable (fun r : ℝ => r ^ 2 / Real.sqrt (1 - r ^ 2)) volume 0 1 := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := F)
    · rw [uIcc_of_le zero_le_one]; exact hcont
    · intro x hx; rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx; exact hd x hx
    · intro x hx; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hd hint]
  simp [hF, Real.arcsin_one]
  ring

/-- AC-7-3 (PF E-08): the written volume a³∫₀¹r²/√(1 − r²)dr∫₀^π sin θ dθ∫₀^{2π}dφ is π²a³, one
hemisphere of the 3-sphere, not the printed 2π²a³ (FLRW, P-AC-FLRW, general relativity's
cosmology, comparison side). -/
theorem AC_7_3_as_printed_fails (a : ℝ) (ha : 0 < a) :
    a ^ 3 * ((∫ r in (0 : ℝ)..1, r ^ 2 / Real.sqrt (1 - r ^ 2)) * (∫ θ in (0 : ℝ)..π, Real.sin θ) *
      (∫ φ in (0 : ℝ)..(2 * π), (1 : ℝ))) ≠ 2 * π ^ 2 * a ^ 3 := by
  rw [AC_7_3_computed, integral_sin]
  simp
  intro h
  have hp := Real.pi_pos
  have : π ^ 2 * a ^ 3 = 0 := by nlinarith
  have : π ^ 2 * a ^ 3 > 0 := by positivity
  linarith

/-! ### W6 §5 (general relativity's, the comparison theory; msg_815) -/

/-- W6-5-3 (W6 L190 → new L194; CS L936), class B. General relativity's statement, kept as the
comparison (msg_815): with a linear coupling G + Λ'g = κT (P-W6-LIN, IMPORT; general relativity's
field equation P-GR-EFE) and Λ' = 0 (E-19, `hΛ`; AC's P2 keeps Λ), G = κT. -/
theorem W6_5_3 (κ Λ' : ℝ) (Gt T g : Matrix (Fin 4) (Fin 4) ℝ) (hlin : Gt + Λ' • g = κ • T) (hΛ : Λ' = 0) :
    Gt = κ • T := by
  rw [hΛ, zero_smul, add_zero] at hlin; exact hlin

/-- W6-5-3 (b), the weak-field anchor P-W6-NEWT (IMPORT): with G₀₀ = (2/c²)∇²Φ_N (`hweak`, a
premise the package does not state, E-19) and Poisson ∇²Φ_N = 4πGρ (P-W6-NPOIS, IMPORT),
κρc² = (2/c²)·4πGρ fixes κ = 8πG/c⁴. General relativity's (comparison). -/
theorem W6_5_3_kappa (G c κ ρ lapΦ : ℝ) (hc : 0 < c) (hρ : ρ ≠ 0)
    (hweak : κ * (ρ * c ^ 2) = 2 / c ^ 2 * lapΦ) (hPois : lapΦ = 4 * π * G * ρ) : κ = 8 * π * G / c ^ 4 := by
  rw [hPois] at hweak
  have hc2 : c ^ 2 ≠ 0 := by positivity
  field_simp at hweak ⊢
  linarith

/-! ### The static source of W6 §§4–5 (general relativity's closure; comparison) -/

noncomputable def staticAB' (A B : ℝ → ℝ) (c : ℝ) : X4 → Matrix (Fin 4) (Fin 4) ℝ := fun x =>
  Matrix.diagonal ![-(A (x 1)) * c ^ 2, B (x 1), x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2]
/-- 𝓜_eff(r) = 4π∫₀^r s²ρ_E/c² ds (W6 L164; UD E-26: ⟨T̂₀₀⟩ read as an energy density ρ_E). -/
noncomputable def Meff (c : ℝ) (ρE : ℝ → ℝ) (r : ℝ) : ℝ := 4 * π * ∫ s in (0 : ℝ)..r, s ^ 2 * ρE s / c ^ 2
noncomputable def Bof (G c : ℝ) (ρE : ℝ → ℝ) (r : ℝ) : ℝ := (1 - 2 * G * Meff c ρE r / (c ^ 2 * r))⁻¹
noncomputable def hA (G c : ℝ) (ρE : ℝ → ℝ) (s : ℝ) : ℝ :=
  G * Meff c ρE s / (s ^ 2 * c ^ 2) * (1 - 2 * G * Meff c ρE s / (s * c ^ 2))⁻¹
/-- W6 L159 as printed: A = exp(+2∫_r^∞ …). -/
noncomputable def Aprinted (G c : ℝ) (ρE : ℝ → ℝ) (r : ℝ) : ℝ := Real.exp (2 * ∫ s in Ioi r, hA G c ρE s)
/-- The sign that the zero-radial-stress rr equation gives (E-04): A = exp(−2∫_r^∞ …). -/
noncomputable def Acorr (G c : ℝ) (ρE : ℝ → ℝ) (r : ℝ) : ℝ := Real.exp (-2 * ∫ s in Ioi r, hA G c ρE s)

/-- Hypotheses shared by W6-4-3 … W6-5-5 (contract D.5): a continuous energy density vanishing
beyond Rb, with 2G𝓜_eff(r) < c²r everywhere (no zero of the clock). -/
structure StaticSource (G c : ℝ) where
  ρE : ℝ → ℝ
  Rb : ℝ
  hcont : Continuous ρE
  hnonneg : ∀ s, 0 ≤ ρE s
  hzero : ∀ s, Rb < s → ρE s = 0
  hreg : ∀ r, 0 < r → 2 * G * Meff c ρE r < c ^ 2 * r

/-- W6-5-4 (W6 L194–196 → new L198–200; CS L938–941), class B, general relativity's (comparison;
msg_815): if ⟨T̂₀₀⟩ = 0 beyond R, 𝓜_eff(r) = 𝓜_eff(R) for every r > R. -/
theorem W6_5_4 (G c : ℝ) (S : StaticSource G c) (r : ℝ) (hr : S.Rb < r) (hRb : 0 ≤ S.Rb) :
    Meff c S.ρE r = Meff c S.ρE S.Rb := by
  unfold Meff
  congr 1
  have hc : Continuous fun s => s ^ 2 * S.ρE s / c ^ 2 :=
    ((continuous_id.pow 2).mul S.hcont).div_const _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := S.Rb) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have hz : ∫ s in S.Rb..r, s ^ 2 * S.ρE s / c ^ 2 = 0 := by
    rw [intervalIntegral.integral_of_le hr.le]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro s hs
    rw [S.hzero s hs.1]; ring
  rw [hz, add_zero]

theorem Meff_nonneg (G c : ℝ) (S : StaticSource G c) (r : ℝ) (hr : 0 ≤ r) : 0 ≤ Meff c S.ρE r := by
  unfold Meff
  have : 0 ≤ ∫ s in (0 : ℝ)..r, s ^ 2 * S.ρE s / c ^ 2 := by
    apply intervalIntegral.integral_nonneg hr
    intro s _
    have := S.hnonneg s
    positivity
  positivity

/-- Beyond the source, ∫_r^∞ hA = −½ ln(1 − k/r), k = 2G𝓜/c², 𝓜 = 𝓜_eff(R_b). -/
theorem integral_hA (G c : ℝ) (hG : 0 < G) (hc : 0 < c) (S : StaticSource G c) (hRb : 0 ≤ S.Rb)
    (r : ℝ) (hr : S.Rb < r) :
    IntegrableOn (hA G c S.ρE) (Ioi r) ∧
    ∫ s in Ioi r, hA G c S.ρE s = -(1 / 2) * Real.log (1 - 2 * G * Meff c S.ρE S.Rb / (c ^ 2 * r)) := by
  set M := Meff c S.ρE S.Rb with hMdef
  set k := 2 * G * M / c ^ 2 with hk
  have hM0 : 0 ≤ M := Meff_nonneg G c S S.Rb hRb
  have hr0 : 0 < r := lt_of_le_of_lt hRb hr
  have hkr : ∀ s, r ≤ s → k < s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hr0 hs
    have := S.hreg s hs0
    rw [W6_5_4 G c S s (lt_of_lt_of_le hr hs) hRb] at this
    rw [hk, div_lt_iff₀ (by positivity)]; linarith
  have hu : ∀ s, r ≤ s → 0 < 1 - k / s := fun s hs => by
    have hs0 : 0 < s := lt_of_lt_of_le hr0 hs
    rw [sub_pos, div_lt_one hs0]; exact hkr s hs
  set Φ : ℝ → ℝ := fun s => (1 / 2) * Real.log (1 - k / s) with hΦ
  have hhA : ∀ s, r < s → hA G c S.ρE s = k / (2 * s ^ 2) / (1 - k / s) := by
    intro s hs
    unfold hA
    rw [W6_5_4 G c S s (lt_trans hr hs) hRb]
    have hs0 : 0 < s := lt_trans hr0 hs
    have h1 := (hu s hs.le).ne'
    have h2 : 1 - 2 * G * M / (s * c ^ 2) = 1 - k / s := by rw [hk]; field_simp
    rw [h2, hk]
    field_simp
    rw [hMdef]
  have hd : ∀ s ∈ Ioi r, HasDerivAt Φ (hA G c S.ρE s) s := by
    intro s hs
    have hs' : r < s := hs
    have hs0 : 0 < s := lt_trans hr0 hs'
    have h := ((Lemmas.hasDerivAt_one_sub_div k s hs0.ne').log (hu s hs'.le).ne').const_mul (1 / 2)
    rw [hhA s hs']
    convert h using 1
    field_simp
  have hcont : ContinuousWithinAt Φ (Ici r) r := by
    have : ContinuousAt Φ r :=
      continuousAt_const.mul ((continuousAt_const.sub (continuousAt_const.div continuousAt_id hr0.ne')).log
        (hu r le_rfl).ne')
    exact this.continuousWithinAt
  have hlim : Tendsto Φ atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => 1 - k / s) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at h1
    have h2 : Tendsto (fun s => 1 / 2 * Real.log (1 - k / s)) atTop (𝓝 (1 / 2 * Real.log 1)) :=
      ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul (1 / 2)
    rw [Real.log_one, mul_zero] at h2
    exact h2
  have hpos : ∀ s ∈ Ioi r, 0 ≤ hA G c S.ρE s := by
    intro s hs
    have hs' : r < s := hs
    rw [hhA s hs']
    have := hu s hs'.le
    have hk0 : 0 ≤ k := by rw [hk]; positivity
    positivity
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hd hpos hlim
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hd hint hlim]
  simp only [hΦ, hk]
  field_simp
  ring

/-- W6-5-5 (W6 L198–203 → new L202–207; CS L944–953), class B, general relativity's (the
comparison theory; msg_815; P-GR-EFE, with the Schwarzschild exterior P-L3-SCHW): on r > R_b,
B = (1 − 2G𝓜/(c²r))⁻¹ as printed; A = 1 − 2G𝓜/(c²r) follows from the corrected sign (E-04), while
the printed sign gives (1 − 2G𝓜/(c²r))⁻¹. The match with the Schwarzschild exterior is an L3
comparison, not a result (rule 8). -/
theorem W6_5_5 (G c : ℝ) (hG : 0 < G) (hc : 0 < c) (S : StaticSource G c) (hRb : 0 ≤ S.Rb) (r : ℝ)
    (hr : S.Rb < r) :
    Bof G c S.ρE r = (1 - 2 * G * Meff c S.ρE S.Rb / (c ^ 2 * r))⁻¹ ∧
    Acorr G c S.ρE r = 1 - 2 * G * Meff c S.ρE S.Rb / (c ^ 2 * r) ∧
    Aprinted G c S.ρE r = (1 - 2 * G * Meff c S.ρE S.Rb / (c ^ 2 * r))⁻¹ := by
  have hr0 : 0 < r := lt_of_le_of_lt hRb hr
  have hpos : 0 < 1 - 2 * G * Meff c S.ρE S.Rb / (c ^ 2 * r) := by
    have := S.hreg r hr0
    rw [W6_5_4 G c S r hr hRb] at this
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hI := (integral_hA G c hG hc S hRb r hr).2
  refine ⟨by unfold Bof; rw [W6_5_4 G c S r hr hRb], ?_, ?_⟩
  · unfold Acorr; rw [hI, show -2 * (-(1 / 2) * Real.log (1 - 2 * G * Meff c S.ρE S.Rb / (c ^ 2 * r))) =
      Real.log (1 - 2 * G * Meff c S.ρE S.Rb / (c ^ 2 * r)) by ring, Real.exp_log hpos]
  · unfold Aprinted; rw [hI, show 2 * (-(1 / 2) * Real.log (1 - 2 * G * Meff c S.ρE S.Rb / (c ^ 2 * r))) =
      -Real.log (1 - 2 * G * Meff c S.ρE S.Rb / (c ^ 2 * r)) by ring, Real.exp_neg, Real.exp_log hpos]

/-- W6-CX-7 (W6 new L217; CS new L986–987), class B (update U.6), the contract's signature
`W6_CX_5`: equal enclosed totals before and after an event inside a closed boundary (`hE`,
P-L1-CE: the enclosed count does not change; the event map is not needed, E-28 closed) give the
same exterior beyond the source, r > max(R_b, R_b'). The exterior functions Bof, Acorr here are
those of W6 §§4–5, general relativity's comparison (msg_815); the model's own exterior is CS-6-3,
for which the same holds by `W6_CX_7_model`. The agreement clause is a comparison, not a result. -/
theorem W6_CX_5 (G c : ℝ) (hG : 0 < G) (hc : 0 < c) (Sb Sa : StaticSource G c) (h0 : 0 ≤ Sb.Rb)
    (h0' : 0 ≤ Sa.Rb) (hE : Meff c Sa.ρE Sa.Rb = Meff c Sb.ρE Sb.Rb) (r : ℝ) (hr : max Sb.Rb Sa.Rb < r) :
    Bof G c Sa.ρE r = Bof G c Sb.ρE r ∧ Acorr G c Sa.ρE r = Acorr G c Sb.ρE r := by
  have hb := W6_5_5 G c hG hc Sb h0 r (lt_of_le_of_lt (le_max_left _ _) hr)
  have ha := W6_5_5 G c hG hc Sa h0' r (lt_of_le_of_lt (le_max_right _ _) hr)
  rw [ha.1, hb.1, ha.2.1, hb.2.1, hE]
  exact ⟨rfl, rfl⟩

/-- W6-CX-7 (update U.6) in the model's own terms: in the framework the enclosed count does not
change (§1, P-L1-CE), and the exterior is fixed by it: two held-frame data (CS §§3–6) with the same
G, c and enclosed count 𝓜 have the same clock factor f = √(1 − 2G𝓜/(c²r)) at every r > L (CS-6-3,
`WorkIntegral.f_eq_sqrt`); the statement uses only that the enclosed count does not change. -/
theorem W6_CX_7_model (L r : ℝ) (fb fa : ℝ → ℝ) (hb : ∀ s, L < s → fb s = Real.sqrt (1 - L / s))
    (ha : ∀ s, L < s → fa s = Real.sqrt (1 - L / s)) (hr : L < r) : fa r = fb r := by
  rw [ha r hr, hb r hr]

/-- W6-4-4 (W6 L166–172 → new L168–174; CS L910–917), class B, PF (E-05), decided; general
relativity's (comparison; msg_815): with the corrected A, c²(ln√A)' = G𝓜_eff/(r²(1 −
2G𝓜_eff/(rc²))); with the printed A the sign is reversed. (The balance with "quantum pressure"
needs E-27, undefined; not stated.) -/
theorem W6_4_4_computed (G c : ℝ) (hG : 0 < G) (hc : 0 < c) (S : StaticSource G c) (r : ℝ) (hr : 0 < r) :
    c ^ 2 * deriv (fun s => Real.log (Real.sqrt (Acorr G c S.ρE s))) r
        = G * Meff c S.ρE r / (r ^ 2 * (1 - 2 * G * Meff c S.ρE r / (r * c ^ 2))) ∧
      c ^ 2 * deriv (fun s => Real.log (Real.sqrt (Aprinted G c S.ρE s))) r
        = -(G * Meff c S.ρE r / (r ^ 2 * (1 - 2 * G * Meff c S.ρE r / (r * c ^ 2)))) := by
  -- the improper integral I(s) = ∫_s^∞ hA has derivative −hA(r) at r
  set R := max r S.Rb + 1 with hR
  have hRr : r < R := by rw [hR]; linarith [le_max_left r S.Rb]
  have hRb : S.Rb < R := by rw [hR]; linarith [le_max_right r S.Rb]
  have hRb0 : 0 ≤ S.Rb ∨ S.Rb < 0 := le_or_gt 0 S.Rb
  -- Meff is a primitive of a continuous function
  have hMc : Continuous (Meff c S.ρE) := by
    unfold Meff
    have hc' : Continuous fun s => s ^ 2 * S.ρE s / c ^ 2 :=
      ((continuous_id.pow 2).mul S.hcont).div_const _
    exact continuous_const.mul (intervalIntegral.continuous_primitive (fun a b => hc'.intervalIntegrable a b) 0)
  have hden : ∀ s, 0 < s → 0 < 1 - 2 * G * Meff c S.ρE s / (s * c ^ 2) := by
    intro s hs
    have := S.hreg s hs
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hAc : ∀ s, 0 < s → ContinuousAt (hA G c S.ρE) s := by
    intro s hs
    unfold hA
    refine ContinuousAt.mul ?_ ?_
    · exact (continuousAt_const.mul hMc.continuousAt).div (continuousAt_id.pow 2 |>.mul continuousAt_const)
        (mul_pos (pow_pos hs 2) (pow_pos hc 2)).ne'
    · exact (continuousAt_const.sub ((continuousAt_const.mul hMc.continuousAt).div
        (continuousAt_id.mul continuousAt_const) (mul_pos hs (pow_pos hc 2)).ne')).inv₀ (hden s hs).ne'
  -- integrability beyond the source, and the split ∫_{Ioi s} = ∫_s^R + ∫_{Ioi R}
  have hRb' : 0 ≤ max S.Rb 0 := le_max_right _ _
  have hintR : IntegrableOn (hA G c S.ρE) (Ioi R) := by
    rcases hRb0 with h0 | h0
    · exact (integral_hA G c hG hc S h0 R hRb).1
    · -- the source is empty: Meff = 0 on (0, ∞), hA = 0 there
      have hz : ∀ s, 0 < s → hA G c S.ρE s = 0 := by
        intro s hs
        have hM : Meff c S.ρE s = 0 := by
          unfold Meff
          have : ∫ t in (0 : ℝ)..s, t ^ 2 * S.ρE t / c ^ 2 = 0 := by
            rw [intervalIntegral.integral_of_le hs.le]
            apply setIntegral_eq_zero_of_forall_eq_zero
            intro t ht; rw [S.hzero t (lt_trans h0 ht.1)]; ring
          rw [this, mul_zero]
        unfold hA; rw [hM]; simp
      have hR0 : 0 < R := by rw [hR]; linarith [le_max_left r S.Rb]
      exact (integrableOn_zero).congr_fun (fun s hs => (hz s (lt_trans hR0 hs)).symm) measurableSet_Ioi
  have hI : ∀ s, 0 < s → s < R → ∫ t in Ioi s, hA G c S.ρE t =
      (∫ t in s..R, hA G c S.ρE t) + ∫ t in Ioi R, hA G c S.ρE t := by
    intro s hs hsR
    have hcon : ContinuousOn (hA G c S.ρE) (uIcc s R) := by
      intro t ht; rw [uIcc_of_le hsR.le] at ht
      exact (hAc t (lt_of_lt_of_le hs ht.1)).continuousWithinAt
    rw [intervalIntegral.integral_interval_add_Ioi' hcon.intervalIntegrable hintR]
  have hderI : HasDerivAt (fun s => ∫ t in Ioi s, hA G c S.ρE t) (-(hA G c S.ρE r)) r := by
    have hev : (fun s => ∫ t in Ioi s, hA G c S.ρE t) =ᶠ[𝓝 r]
        (fun s => (∫ t in s..R, hA G c S.ρE t) + ∫ t in Ioi R, hA G c S.ρE t) := by
      filter_upwards [Ioo_mem_nhds hr hRr] with s hs using hI s hs.1 hs.2
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hcon : ContinuousOn (hA G c S.ρE) (uIcc r R) := by
      intro t ht; rw [uIcc_of_le hRr.le] at ht
      exact (hAc t (lt_of_lt_of_le hr ht.1)).continuousWithinAt
    have hmeas : StronglyMeasurableAtFilter (hA G c S.ρE) (𝓝 r) := by
      have hopen : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
      have hco : ContinuousOn (hA G c S.ρE) (Ioi 0) := fun t ht => (hAc t ht).continuousWithinAt
      exact hco.stronglyMeasurableAtFilter hopen r hr
    have := intervalIntegral.integral_hasDerivAt_left hcon.intervalIntegrable hmeas (hAc r hr)
    simpa using this.add_const (∫ t in Ioi R, hA G c S.ρE t)
  have hlogA : ∀ s, Real.log (Real.sqrt (Acorr G c S.ρE s)) = -(∫ t in Ioi s, hA G c S.ρE t) := by
    intro s
    unfold Acorr
    rw [Real.log_sqrt (Real.exp_pos _).le, Real.log_exp]; ring
  have hlogP : ∀ s, Real.log (Real.sqrt (Aprinted G c S.ρE s)) = ∫ t in Ioi s, hA G c S.ρE t := by
    intro s
    unfold Aprinted
    rw [Real.log_sqrt (Real.exp_pos _).le, Real.log_exp]; ring
  have e1 : (fun s => Real.log (Real.sqrt (Acorr G c S.ρE s))) = fun s => -(∫ t in Ioi s, hA G c S.ρE t) :=
    funext hlogA
  have e2 : (fun s => Real.log (Real.sqrt (Aprinted G c S.ρE s))) = fun s => ∫ t in Ioi s, hA G c S.ρE t :=
    funext hlogP
  have hval : c ^ 2 * hA G c S.ρE r = G * Meff c S.ρE r / (r ^ 2 * (1 - 2 * G * Meff c S.ρE r / (r * c ^ 2))) := by
    unfold hA
    have := (hden r hr).ne'
    field_simp
  have hneg : HasDerivAt (fun s => -(∫ t in Ioi s, hA G c S.ρE t)) (-(-(hA G c S.ρE r))) r := hderI.neg
  rw [e1, e2, hneg.deriv, hderI.deriv]
  constructor
  · rw [neg_neg]; exact hval
  · rw [mul_neg, hval]

/-- W6-4-4 (PF E-05): with the corrected A and 𝓜_eff(r) > 0, c²(ln√A)' ≠ G𝓜_eff/r² (the printed
balance holds only to first order in G/c²). General relativity's (comparison). -/
theorem W6_4_4_as_printed_fails (G c : ℝ) (hG : 0 < G) (hc : 0 < c) (S : StaticSource G c) (r : ℝ)
    (hr : 0 < r) (hM : 0 < Meff c S.ρE r) :
    c ^ 2 * deriv (fun s => Real.log (Real.sqrt (Acorr G c S.ρE s))) r ≠ G * Meff c S.ρE r / r ^ 2 := by
  rw [(W6_4_4_computed G c hG hc S r hr).1]
  have hX : 0 < 2 * G * Meff c S.ρE r / (r * c ^ 2) := by positivity
  have hden : 0 < 1 - 2 * G * Meff c S.ρE r / (r * c ^ 2) := by
    have := S.hreg r hr
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  intro h
  have hGM : 0 < G * Meff c S.ρE r / r ^ 2 := by positivity
  have : G * Meff c S.ρE r / (r ^ 2 * (1 - 2 * G * Meff c S.ρE r / (r * c ^ 2))) =
      G * Meff c S.ρE r / r ^ 2 / (1 - 2 * G * Meff c S.ρE r / (r * c ^ 2)) := by
    rw [div_div]
  rw [this, div_eq_iff hden.ne'] at h
  nlinarith

end GUT.GRClosure

/-! ### Axiom audit (generated by reports/scripts/add_print_axioms.py; do not edit) -/
#print axioms GUT.GRClosure.AC_1_3
#print axioms GUT.GRClosure.AC_1_5
#print axioms GUT.GRClosure.AC_8_3
#print axioms GUT.GRClosure.AC_8_4
#print axioms GUT.GRClosure.AC_8_4_dimension
#print axioms GUT.GRClosure.AC_8_6
#print axioms GUT.GRClosure.AC_7_3_computed
#print axioms GUT.GRClosure.AC_7_3_as_printed_fails
#print axioms GUT.GRClosure.W6_5_3
#print axioms GUT.GRClosure.W6_5_3_kappa
#print axioms GUT.GRClosure.W6_5_4
#print axioms GUT.GRClosure.Meff_nonneg
#print axioms GUT.GRClosure.integral_hA
#print axioms GUT.GRClosure.W6_5_5
#print axioms GUT.GRClosure.W6_CX_5
#print axioms GUT.GRClosure.W6_CX_7_model
#print axioms GUT.GRClosure.W6_4_4_computed
#print axioms GUT.GRClosure.W6_4_4_as_printed_fails
-- end of axiom audit
