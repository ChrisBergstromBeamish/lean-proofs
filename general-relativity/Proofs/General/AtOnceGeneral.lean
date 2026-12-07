import Mathlib

/-!
# General/AtOnceGeneral: Document 5's general statements on the free family, the momentum's units and Theorem T's families

Module `Proofs.General.AtOnceGeneral` (Document 5's general file, `gr-doc5-at-once`). Imports Mathlib
only: every statement is mathematics on its class.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last section prints the axioms of every theorem. No existing file of the root is changed: this file is new (LEAN-WRITER-5G, 6 December 2026, stage 1 of the proof batch, the author's go, msg_1464).

Rule 8 (the premises of general relativity these touch, as the derivations state them as general relativity holds them; IMPORT, comparison side, never a premise here). Free family (DERIVE-FREE-FAMILY section 9, FF-GR): observers in free fall move on the geodesics of the metric; a family of them that does not rotate carries a time, and a chart built on it exists about every event, one for every choice of initial surface, none singled out; the theorems test FF-GR together with H1 through DT-3. Momentum's units (DERIVE-MOMENTUM-UNITS section 11): at every event a body's energy and momentum are the components of one four-vector, read by each observer by projection on its own clock direction and rods, and four-vectors at different events are compared only by carrying one along a path with one connection, so the total momentum of parts at separated places has no meaning independent of a chosen path or system of coordinates; and the class 𝔇 (a change of one body acts on the others only after the time light takes), the premise under test. Theorem T's families (DERIVE-THEOREM-T-FAMILIES section 7): (RS) simultaneity is a choice of description; (F) exchanges between separated parts are carried with a front at the speed of light; (F′) the pattern of clocks and rulers holds energy and momentum of its own. Where each stops holding, and what decides: those sections. The burden is on the premises; agreement with general relativity is never a result.

Placed, each with its proof, from three scratch files of `<scratch root>`
(statements and proofs copied word for word, the definitions with them; one section per file):

* from `derive_free_family\DeriveFreeFamily.lean` (DERIVE-FREE-FAMILY, cards FF-0, FF-1, FF-3, FF-4):
  **`shared_time_one_energy_factor`** (R131), **`free_iff_lamb`** (R123, with the definitions
  `betaRate`, `lawFper`), **`member_leaves_compact`** (R126), **`no_energy_factor_at_crossing`** (R128);
* from `derive_momentum_units\MomentumUnits.lean` (DERIVE-MOMENTUM-UNITS and its check):
  **`reading_as_covector`** (R129), **`regridding_keeps_balance_iff`** (R130, conjunct (i) only, as
  frozen), **`energy_part_iff_affine`** (R122, with its step `relations_iff_linear`),
  **`momentum_map_from_push`** (R127, the checker's);
* from `derive_theorem_t_families\TheoremTFamilies.lean` (DERIVE-THEOREM-T-FAMILIES, cards TF-3, TF-4):
  **`kept_along_every_place_direction_iff`** (R125), **`kept_along_every_event_direction_iff`** (R124),
  with the definition `tiltDeriv`, the steps `exists_test_function`, `tiltDeriv_test`, `sum_at_place`,
  `extract`, `locally_still`, and the members `member_place`, `member_event`.

Witnesses of the deriver's and the checker's files that this module does not need are not placed
(they stay in those files).
-/

open Filter Topology

namespace Proofs.General.AtOnceGeneral

/-! ## From DERIVE-FREE-FAMILY (`derive_free_family\DeriveFreeFamily.lean`) -/

section FreeFamily

/-! ## FF-0. A family that shares a time in a still arrangement has one energy factor -/

/-- **FF-0.** For every normed space of places `E`, every open preconnected set `U` of places, every
function `T` on `ℝ × E` (A's time and the place) whose derivative at every `(t, x)` with `x ∈ U` is
`e(x)·dt − β(x)` (the form `ω = e dT_A − β` of DT-2 (ii), with `e` and `β` functions of the place
alone: a still arrangement), the factor `e` is one constant on `U`.

Placement (LEAN-WRITER-5G, 6 December 2026): register row R131, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 6 (PLACE); placed from `patterns_codex2\derive_free_family\DeriveFreeFamily.lean` line 25; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` be5145d7e140fb8c...). Class: CHECK-FREEZE-5: G3, G4: general in its class, no place singled out (the gate's check B re-read on the text). -/
theorem shared_time_one_energy_factor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (hU : IsOpen U) (hc : IsPreconnected U)
    (T : ℝ × E → ℝ) (e : E → ℝ) (β : E → (E →L[ℝ] ℝ))
    (hT : ∀ t : ℝ, ∀ x ∈ U, HasFDerivAt T
      (e x • ContinuousLinearMap.fst ℝ ℝ E - (β x).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, x)) :
    ∃ e₀ : ℝ, ∀ x ∈ U, e x = e₀ := by
  have hpath : ∀ (x : E) (t : ℝ), HasDerivAt (fun s : ℝ => ((s, x) : ℝ × E)) ((1 : ℝ), (0 : E)) t :=
    fun x t => (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have h1 : ∀ x ∈ U, e x = T (1, x) - T (0, x) := by
    intro x hx
    have hd : ∀ t : ℝ, HasDerivAt (fun s => T (s, x) - e x * s) 0 t := by
      intro t
      have h2 := ((hT t x hx).comp_hasDerivAt t (hpath x t)).sub ((hasDerivAt_id t).const_mul (e x))
      have hv : (e x • ContinuousLinearMap.fst ℝ ℝ E - (β x).comp (ContinuousLinearMap.snd ℝ ℝ E))
          ((1 : ℝ), (0 : E)) - e x * 1 = 0 := by simp
      rw [hv] at h2
      exact h2
    have hdiff : Differentiable ℝ (fun s => T (s, x) - e x * s) := fun t => (hd t).differentiableAt
    have hconst := is_const_of_deriv_eq_zero hdiff (fun t => (hd t).deriv) 1 0
    simp only [mul_one, mul_zero, sub_zero] at hconst
    linarith
  have hg : ∀ x ∈ U, HasFDerivAt (fun y => T (1, y) - T (0, y)) (0 : E →L[ℝ] ℝ) x := by
    intro x hx
    have hp : ∀ s : ℝ, HasFDerivAt (fun y : E => ((s, y) : ℝ × E))
        ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) x :=
      fun s => (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
    have h1' := (hT 1 x hx).comp x (hp 1)
    have h0' := (hT 0 x hx).comp x (hp 0)
    have h10 := h1'.sub h0'
    rw [sub_self] at h10
    exact h10
  obtain ⟨a, ha⟩ := hU.exists_is_const_of_fderiv_eq_zero hc
    (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hg x hx).fderiv)
  exact ⟨a, fun x hx => by rw [h1 x hx]; exact ha x hx⟩

/-! ## FF-1. Law (F) along every member of a family with one energy factor, and the Lamb term -/

/-- The rate along `y` of the covector `β(z) = (e/(C²f²))·h(v, z)` at one place, from the derivative
data there: the derivative `Df` of the clock rate, `Dh y` of the rulers along `y`, `Dv y` of the
velocity field along `y` (the product rule; a definition). -/
noncomputable def betaRate {V : Type*} [AddCommGroup V] [Module ℝ V] (C f e : ℝ)
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Dh : V → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v : V) (Dv : V → V) (Df : V → ℝ)
    (y z : V) : ℝ :=
  (-2 * e * Df y / (C ^ 2 * f ^ 3)) * h v z + e / (C ^ 2 * f ^ 2) * (Dh y v z + h (Dv y) z)

/-- Law (F) of `free_path` (`lawForce`) in the direction `z`, per unit `E/e` of the carrier:
`−(e/f)·Df(z) + (e/(2C²f²))·(Dh z)(v, v)` (a definition). -/
noncomputable def lawFper {V : Type*} [AddCommGroup V] [Module ℝ V] (C f e : ℝ)
    (Dh : V → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v : V) (Df : V → ℝ) (z : V) : ℝ :=
  -(e / f) * Df z + e / (2 * C ^ 2 * f ^ 2) * Dh z v v

/-- **FF-1.** For every real vector space `V` of directions at a place (any number of distance
coordinates), every `C ≠ 0`, clock rate `f ≠ 0`, energy factor `e ≠ 0`, every symmetric rulers `h`,
every derivative data `Dh`, `Dv`, `Df` there, and every velocity `v` with the family's ONE energy
factor at the place and along every direction (`hq`: `h(v,v) = C²f²(1 − f²/e²)`, that is `γf = e`;
`hdq`: its derivative along every `y`):

* (i) `β`'s rate along `z`, applied to `v`, is law (F) in the direction `z`: `Dβ(z)(v) = lawF(z)`;
* (ii) so the rate of `β` along the member, minus law (F), is the Lamb term:
  `Dβ(v)(z) − lawF(z) = Dβ(v)(z) − Dβ(z)(v) = (v ⌟ dβ)(z)`;
* (iii) law (F) holds along the member in every direction exactly when `v ⌟ dβ = 0`.

Read with `p = (E/e)·β` along a member (`free_path`'s `carrierMomentum`), (iii) says: a member of a
family with one `e` is free exactly where `v ⌟ dβ = 0`. Mathematics.

Placement (LEAN-WRITER-5G, 6 December 2026): register row R123, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 7 (PLACE); placed from `patterns_codex2\derive_free_family\DeriveFreeFamily.lean` line 90; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` 9579e74f0ef4a565...). Class: CHECK-FREEZE-5: G3, G4: general in its class, no place singled out (the gate's check B re-read on the text). -/
theorem free_iff_lamb {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C f e : ℝ) (hC : C ≠ 0) (hf : f ≠ 0) (he : e ≠ 0)
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ x y, h x y = h y x)
    (Dh : V → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v : V) (Dv : V → V) (Df : V → ℝ)
    (hq : h v v = C ^ 2 * f ^ 2 * (1 - f ^ 2 / e ^ 2))
    (hdq : ∀ y, Dh y v v + h (Dv y) v + h v (Dv y) =
      C ^ 2 * (2 * f * Df y - 4 * f ^ 3 * Df y / e ^ 2)) :
    (∀ z, betaRate C f e h Dh v Dv Df z v = lawFper C f e Dh v Df z) ∧
    (∀ z, betaRate C f e h Dh v Dv Df v z - lawFper C f e Dh v Df z =
      betaRate C f e h Dh v Dv Df v z - betaRate C f e h Dh v Dv Df z v) ∧
    ((∀ z, betaRate C f e h Dh v Dv Df v z = lawFper C f e Dh v Df z) ↔
      ∀ z, betaRate C f e h Dh v Dv Df v z - betaRate C f e h Dh v Dv Df z v = 0) := by
  have key : ∀ z, betaRate C f e h Dh v Dv Df z v = lawFper C f e Dh v Df z := by
    intro z
    unfold betaRate lawFper
    have h2 := hdq z
    rw [hsym v (Dv z)] at h2
    rw [hq]
    linear_combination (norm := (field_simp; ring)) (e / (2 * C ^ 2 * f ^ 2)) * h2
  refine ⟨key, fun z => by rw [key z], ?_⟩
  constructor
  · intro H z
    rw [H z, key z, sub_self]
  · intro H z
    have := H z
    rw [key z] at this
    linarith


/-! ## FF-3. No family with a shared time has every member entering a compact region where f < e -/

/-- **FF-3.** For every normed space of places `E`, every nonempty compact set `K` of places, every
function `w` (the family's offset, `T_fam = e·T_A − w`) differentiable at every place of `K`, and every
velocity field `v` with `dw(v) > 0` on `K` (for a family with one `e`, `dw(v) = e·h(v,v)/(C²f²)`, which
is positive exactly where the member moves, that is where `f < e`): there is a place `q` of `K` such
that every path through `q` with velocity `v(q)` (the member there) is outside `K` at every moment
just after. So no such family has all its members entering `K` across its boundary. Mathematics.

Placement (LEAN-WRITER-5G, 6 December 2026): register row R126, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 8 (PLACE); placed from `patterns_codex2\derive_free_family\DeriveFreeFamily.lean` line 181; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` 7d5846d9711b1043...). Class: CHECK-FREEZE-5: G3, G4: general in its class, no place singled out (the gate's check B re-read on the text). -/
theorem member_leaves_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (hK : IsCompact K) (hne : K.Nonempty)
    (w : E → ℝ) (dw : E → (E →L[ℝ] ℝ)) (hw : ∀ x ∈ K, HasFDerivAt w (dw x) x)
    (v : E → E) (hpos : ∀ x ∈ K, 0 < dw x (v x)) :
    ∃ q ∈ K, ∀ x : ℝ → E, x 0 = q → HasDerivAt x (v q) 0 →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), x s ∉ K := by
  have hcont : ContinuousOn w K := fun x hx => (hw x hx).continuousAt.continuousWithinAt
  obtain ⟨q, hqK, hmax⟩ := hK.exists_isMaxOn hne hcont
  refine ⟨q, hqK, fun x hx0 hxd => ?_⟩
  have hcomp : HasDerivAt (w ∘ x) (dw q (v q)) 0 :=
    (hw q hqK).comp_hasDerivAt_of_eq 0 hxd hx0.symm
  have hslope := hcomp.tendsto_slope_zero_right
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s⁻¹ • ((w ∘ x) (0 + s) - (w ∘ x) 0) :=
    hslope.eventually (lt_mem_nhds (hpos q hqK))
  have hpos_s : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  filter_upwards [hev, hpos_s] with s hs hs0
  intro hxs
  have hle : w (x s) ≤ w q := hmax hxs
  simp only [smul_eq_mul, zero_add, Function.comp_apply, hx0] at hs
  have h3 : w (x s) - w q = s * (s⁻¹ * (w (x s) - w q)) :=
    (mul_inv_cancel_left₀ hs0.ne' _).symm
  have h4 : 0 < s * (s⁻¹ * (w (x s) - w q)) := mul_pos hs0 hs
  linarith

/-! ## FF-4. A family whose share crosses zero at a place where A's clock rate is positive has no e -/

/-- **FF-4.** For every topological space of places, every clock rate `f_A` of A's platforms
continuous at `z` with `f_A(z) > 0`, and every share `F` continuous at `z` with `F(z) = 0` and
positive somewhere in every neighbourhood of `z` (claim C's crossing gives both signs in every
neighbourhood): (i) no constant `e` gives `f_A = e·√F` at every place near `z` where `F > 0` (the
fixed-grid observers are not A's platforms with one energy factor of the family); (ii) for every
`e`, `W`, `C`: `exp(−W/C²) ≠ e·√(F z)`: no finite value `W` of the integral of f · dr gives the place
of the zero a clock rate `e·√F`. Mathematics.

Placement (LEAN-WRITER-5G, 6 December 2026): register row R128, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 9 (PLACE); placed from `patterns_codex2\derive_free_family\DeriveFreeFamily.lean` line 214; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` 762e86af5501a012...). Class: CHECK-FREEZE-5: G3, G4: general in its class, no place singled out (the gate's check B re-read on the text). -/
theorem no_energy_factor_at_crossing {E : Type*} [TopologicalSpace E]
    (fA F : E → ℝ) (z : E) (hfA : ContinuousAt fA z) (hpos : 0 < fA z)
    (hF : ContinuousAt F z) (hz : F z = 0)
    (hboth : ∀ U ∈ 𝓝 z, ∃ x ∈ U, 0 < F x) :
    (¬ ∃ e : ℝ, ∀ᶠ x in 𝓝[{x | 0 < F x}] z, fA x = e * Real.sqrt (F x)) ∧
    (∀ e W C : ℝ, Real.exp (-(W / C ^ 2)) ≠ e * Real.sqrt (F z)) := by
  constructor
  · rintro ⟨e, he⟩
    have hcl : z ∈ closure {x | 0 < F x} := by
      rw [mem_closure_iff_nhds]
      intro U hU
      obtain ⟨x, hxU, hx⟩ := hboth U hU
      exact ⟨x, hxU, hx⟩
    have : (𝓝[{x | 0 < F x}] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have h1 : Tendsto fA (𝓝[{x | 0 < F x}] z) (𝓝 (fA z)) :=
      hfA.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x => e * Real.sqrt (F x)) (𝓝[{x | 0 < F x}] z)
        (𝓝 (e * Real.sqrt (F z))) :=
      (((Real.continuous_sqrt.tendsto (F z)).comp hF.tendsto).const_mul e).mono_left
        nhdsWithin_le_nhds
    have h3 : Tendsto fA (𝓝[{x | 0 < F x}] z) (𝓝 (e * Real.sqrt (F z))) :=
      h2.congr' (he.mono fun x hx => hx.symm)
    have := tendsto_nhds_unique h1 h3
    rw [hz, Real.sqrt_zero, mul_zero] at this
    linarith
  · intro e W C
    rw [hz, Real.sqrt_zero, mul_zero]
    exact (Real.exp_pos _).ne'

end FreeFamily

/-! ## From DERIVE-MOMENTUM-UNITS (`derive_momentum_units\MomentumUnits.lean`) and its check -/

section MomentumUnits

/-! ## MU-1 and MU-2: the reading as the coefficients of one action element -/

/-- **MU-1 and MU-2 (the reading in one observer's time and grid).** For every two real inner-product
spaces `E` (A's grid of places) and `F` (the rods of the observer on the platform), both complete,
every map `B : E →L F` from a grid step to its reading on the rods (SA-4's `dℓ = B dx`), every clock
rate `f`, every energy `e` and momentum `p` read on the platform, and every tilt `g` of the moments of
the time against the platform's own moments (`dτ = f (dT − ⟪g, dx⟫)`; `g = ∇k` for the time `T_A + k`):
(i) the action element `−e dτ + ⟪p, dℓ⟫` is `−(f e) dT + ⟪B† p + (f e) • g, dx⟫` for every step;
(ii) the energy and the momentum in that time and grid are fixed by it: `E_A = f e` (A3.2's factor,
the same for every tilt) and `P = B† p + (f e) • g` (no factor of `f` on `p`).

Placement (LEAN-WRITER-5G, 6 December 2026): register row R129, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 10 (PLACE); placed from `patterns_codex2\derive_momentum_units\MomentumUnits.lean` line 45; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` 443438259799437a...). Class: CHECK-FREEZE-5: G3, G4: general in its class, no place singled out (the gate's check B re-read on the text). -/
theorem reading_as_covector {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (B : E →L[ℝ] F) (f e : ℝ) (p : F) (g : E) :
    (∀ (dT : ℝ) (dx : E),
      -e * (f * (dT - inner ℝ g dx)) + inner ℝ p (B dx) =
        -(f * e) * dT + inner ℝ (ContinuousLinearMap.adjoint B p + (f * e) • g) dx) ∧
    (∀ (EA : ℝ) (P : E), (∀ (dT : ℝ) (dx : E),
        -e * (f * (dT - inner ℝ g dx)) + inner ℝ p (B dx) = -EA * dT + inner ℝ P dx) →
      EA = f * e ∧ P = ContinuousLinearMap.adjoint B p + (f * e) • g) := by
  have hid : ∀ (dT : ℝ) (dx : E),
      -e * (f * (dT - inner ℝ g dx)) + inner ℝ p (B dx) =
        -(f * e) * dT + inner ℝ (ContinuousLinearMap.adjoint B p + (f * e) • g) dx := by
    intro dT dx
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left]
    ring
  refine ⟨hid, fun EA P hP => ?_⟩
  have hE : EA = f * e := by
    have h1 := hP 1 0
    simp only [inner_zero_right, map_zero, sub_zero, mul_one, add_zero] at h1
    linarith
  refine ⟨hE, ?_⟩
  apply ext_inner_right ℝ
  intro v
  have h2 := hP 0 v
  rw [hid 0 v] at h2
  simp only [mul_zero, zero_add] at h2
  rw [h2]


/-! ## MU-3: the grid in which momenta at N places are summed -/

/-- **MU-3 (the grid), conjunct (i).** For every index type of places, every finite set `S` of
places, every two real vector spaces `V`, `W`, every family of linear maps `A a : V → W` (the change of
the momentum's components at the place `a` under a change of grid; for covectors, the inverse
transpose of the Jacobian there) and every linear map `L`: the total of every family of momenta at the
places of `S` maps by the one map `L` exactly when `A a = L` at every place of `S`.

The proof on file (`derive_momentum_units\MomentumUnits.lean` line 82) proves this with a conjunct (ii)
(every balanced family maps to a balanced family exactly when the maps at the places of `S` are all
equal); the frozen row keeps conjunct (i) only (FROZEN.json `restricted`: "(ii) DUPLICATE of
delayed_law_breaks_momentum (c)"), and its proof here is the proof on file cut to conjunct (i).

Placement (LEAN-WRITER-5G, 6 December 2026): register row R130, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 11 (PLACE); placed from `patterns_codex2\derive_momentum_units\MomentumUnits.lean` line 82, restricted as frozen (conjunct (i) only), its proof cut from the proof on file; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` f3a9b9fca4e2373c...). Class: CHECK-FREEZE-5: G3, G4: general in its class, no place singled out (the gate's check B re-read on the text). -/
theorem regridding_keeps_balance_iff {ι V W : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (S : Finset ι) (A : ι → V →ₗ[ℝ] W) (L : V →ₗ[ℝ] W) :
    (∀ P : ι → V, ∑ a ∈ S, A a (P a) = L (∑ a ∈ S, P a)) ↔ ∀ a ∈ S, A a = L := by
  -- a step: the sum against one place
  have hone : ∀ (M : ι → V →ₗ[ℝ] W) (a : ι), a ∈ S → ∀ v : V,
      ∑ i ∈ S, M i ((Pi.single a v : ι → V) i) = M a v := by
    intro M a ha v
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd ha h
  have hsum : ∀ (a : ι), a ∈ S → ∀ v : V, ∑ i ∈ S, (Pi.single a v : ι → V) i = v := by
    intro a ha v
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd ha h
  refine ⟨fun h a ha => ?_, fun h P => ?_⟩
  · ext v
    have e := h (Pi.single a v)
    rw [hone A a ha v, hsum a ha v] at e
    exact e
  · rw [map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [h a ha]

/-! ## BN-3: the exact class of the energy part of Theorem B′ at N clock rates -/

/-- **A step of BN-3 (linear algebra).** For every finite index type, every two real vector spaces
`W`, `V` and every two families `Q : ι → W`, `g : ι → V`: every linear relation among the `Q i` is a
relation among the `g i` exactly when one linear map carries each `Q i` to `g i`. -/
theorem relations_iff_linear {ι W V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W]
    [Module ℝ W] [AddCommGroup V] [Module ℝ V] (Q : ι → W) (g : ι → V) :
    (∀ δ : ι → ℝ, ∑ i, δ i • Q i = 0 → ∑ i, δ i • g i = 0) ↔
      ∃ Ψ : W →ₗ[ℝ] V, ∀ i, g i = Ψ (Q i) := by
  constructor
  · intro h
    set Am : (ι → ℝ) →ₗ[ℝ] W := Fintype.linearCombination ℝ Q with hAm
    set Gm : (ι → ℝ) →ₗ[ℝ] V := Fintype.linearCombination ℝ g with hGm
    have hker : LinearMap.ker Am ≤ LinearMap.ker Gm := by
      intro δ hδ
      rw [LinearMap.mem_ker, hAm, Fintype.linearCombination_apply] at hδ
      rw [LinearMap.mem_ker, hGm, Fintype.linearCombination_apply]
      exact h δ hδ
    set Ψ₀ : LinearMap.range Am →ₗ[ℝ] V :=
      ((LinearMap.ker Am).liftQ Gm hker).comp Am.quotKerEquivRange.symm.toLinearMap with hΨ₀
    obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_extend Ψ₀
    refine ⟨Ψ, fun i => ?_⟩
    have hQ : Am (Pi.single i 1) = Q i := by
      rw [hAm, Fintype.linearCombination_apply_single, one_smul]
    have hG : Gm (Pi.single i 1) = g i := by
      rw [hGm, Fintype.linearCombination_apply_single, one_smul]
    have hmem : Am (Pi.single i 1) ∈ LinearMap.range Am := LinearMap.mem_range_self Am _
    have e1 : Ψ (Am (Pi.single i 1)) = Ψ₀ ⟨Am (Pi.single i 1), hmem⟩ := by
      rw [← hΨ]
      rfl
    have e2 : Ψ₀ ⟨Am (Pi.single i 1), hmem⟩ = Gm (Pi.single i 1) := by
      rw [hΨ₀, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.quotKerEquivRange_symm_apply_image]
      rfl
    rw [← hQ, e1, e2, hG]
  · rintro ⟨Ψ, hΨ⟩ δ hδ
    calc ∑ i, δ i • g i = ∑ i, δ i • Ψ (Q i) := Finset.sum_congr rfl fun i _ => by rw [hΨ i]
      _ = Ψ (∑ i, δ i • Q i) := by rw [map_sum]; simp [map_smul]
      _ = 0 := by rw [hδ, map_zero]

/-- **BN-3 (the energy part of Theorem B′ at N clock rates, its exact class).** For every finite
index type of the parts of `l`, every real vector space `V` of momenta (covectors on A's grid), every
family `q` (each part's momentum per unit of its energy in A's units, `q_a = h v_a/(f C²)`) and every
family `g` (each part's rate of momentum per unit of its energy, from law (F):
`g_a = −∇ ln f(x_a) + ∂h(v_a, v_a)/(2C²)`): the sum `Σ δ_a g_a` is zero for every redistribution `δ`
of energy among the parts that keeps their energy (`Σ δ_a = 0`, A3.1) and their momentum
(`Σ δ_a q_a = 0`, A3.4) exactly when `g` is affine in `q`: `g_a = Γ₀ + Λ q_a` for one vector `Γ₀`
and one linear map `Λ`.

Placement (LEAN-WRITER-5G, 6 December 2026): register row R122, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 12 (PLACE); placed from `patterns_codex2\derive_momentum_units\MomentumUnits.lean` line 175; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` 43f0d9374fdfcb57...). Class: CHECK-FREEZE-5: G3, G4: general in its class, no place singled out (the gate's check B re-read on the text). -/
theorem energy_part_iff_affine {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V]
    [Module ℝ V] (q g : ι → V) :
    (∀ δ : ι → ℝ, ∑ i, δ i = 0 → ∑ i, δ i • q i = 0 → ∑ i, δ i • g i = 0) ↔
      ∃ (Γ₀ : V) (Λ : V →ₗ[ℝ] V), ∀ i, g i = Γ₀ + Λ (q i) := by
  have key := relations_iff_linear (fun i => ((1 : ℝ), q i)) g
  have hsplit : ∀ δ : ι → ℝ, ∑ i, δ i • ((1 : ℝ), q i) = (∑ i, δ i, ∑ i, δ i • q i) := by
    intro δ
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  constructor
  · intro h
    obtain ⟨Ψ, hΨ⟩ := key.mp (fun δ hδ => by
      rw [hsplit, Prod.mk_eq_zero] at hδ
      exact h δ hδ.1 hδ.2)
    refine ⟨Ψ (1, 0), Ψ.comp (LinearMap.inr ℝ ℝ V), fun i => ?_⟩
    rw [hΨ i, LinearMap.comp_apply, LinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero,
      zero_add]
  · rintro ⟨Γ₀, Λ, hg⟩ δ h1 h2
    calc ∑ i, δ i • g i = ∑ i, (δ i • Γ₀ + δ i • Λ (q i)) :=
          Finset.sum_congr rfl fun i _ => by rw [hg i, smul_add]
      _ = (∑ i, δ i) • Γ₀ + Λ (∑ i, δ i • q i) := by
          rw [Finset.sum_add_distrib, Finset.sum_smul, map_sum]
          simp [map_smul]
      _ = 0 := by rw [h1, h2, zero_smul, map_zero, add_zero]


/-- **Route 1 with no ansatz on the form of the conversion** (the checker's general form of
C-MU1). For every two real normed spaces `V` (the platform's momentum readings) and `W` (the
momentum in A's units), every conversion `M T : V →L W` that has a derivative at `T₀`, every map
`B : V →L W` by which a force read on the platform enters A's units (`F_A = f • B F`), and every push
`F` that acts on a part the platform reads at zero momentum at `T₀`: A4 on the platform with RATE
(`p' = f • F`) and A4 in A's units (`(M p)' = f • B F`) give `M T₀ F = B F`.

Placement (LEAN-WRITER-5G, 6 December 2026): register row R127, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 13 (PLACE); placed from `patterns_codex2\derive_momentum_units\MomentumUnits.lean` line 272; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` 095c14ef4120ed3c...). Class: CHECK-FREEZE-5: G3, G4: general in its class, no place singled out (the gate's check B re-read on the text). -/
theorem momentum_map_from_push {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (M : ℝ → V →L[ℝ] W) (M' : V →L[ℝ] W) (B : V →L[ℝ] W) (p : ℝ → V) (T₀ f : ℝ) (F : V)
    (hp0 : p T₀ = 0) (hp : HasDerivAt p (f • F) T₀) (hM : HasDerivAt M M' T₀)
    (hA : HasDerivAt (fun T => M T (p T)) (f • B F) T₀) (hf : f ≠ 0) :
    M T₀ F = B F := by
  have h := hM.clm_apply hp
  have e := h.unique hA
  simp only [hp0, map_zero, zero_add, map_smul] at e
  exact smul_right_injective W hf e


end MomentumUnits

/-! ## From DERIVE-THEOREM-T-FAMILIES (`derive_theorem_t_families\TheoremTFamilies.lean`) -/

section TheoremTFamilies

open scoped ContDiff
open Metric
open Classical

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The derivative term** (DEFINITION). For the worldlines `x`, the energies `ε` and the
momentum rates `k` of the parts (in the description of a time `T₀`), a test function `η` of the
place, a moment `s` and a direction `u`:
`Σ_a (ε_a(s) ∂_uη(x_a(s)) − η(x_a(s)) ⟪k_a(s), u⟫)`. It is the derivative in `ε` at `ε = 0` of
the parts' total of momenta in the time `T₀ + ε η` at its moment `s`, read along `u`
(derivation, section 5.4). -/
noncomputable def tiltDeriv (x : ι → ℝ → E) (ε : ι → ℝ → ℝ) (k : ι → ℝ → E) (η : E → ℝ)
    (s : ℝ) (u : E) : ℝ :=
  ∑ a, (ε a s * fderiv ℝ η (x a s) u - η (x a s) * inner ℝ (k a s) u)

/-- **Test functions** (mathematics). For every open set `V` of places, every place `z` of `V`,
every finite set `S` of places not holding `z`, every value `b` and every vector `g`: a smooth
function of compact support carried inside `V`, with the value `b` and the gradient `g` at `z`,
and with value and derivative zero at every place of `S`. -/
theorem exists_test_function [FiniteDimensional ℝ E] {V : Set E} (hV : IsOpen V) {z : E}
    (hzV : z ∈ V) (S : Finset E) (hz : z ∉ S) (b : ℝ) (g : E) :
    ∃ η : E → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ V ∧ η z = b ∧
      fderiv ℝ η z = innerSL ℝ g ∧ ∀ y ∈ S, η y = 0 ∧ fderiv ℝ η y = 0 := by
  have hSc : IsOpen ((S : Set E)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (hV.inter hSc) z ⟨hzV, hz⟩
  let c : ContDiffBump z := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let A : E → ℝ := fun y => b + (innerSL ℝ g y - innerSL ℝ g z)
  have hAc : ContDiff ℝ ∞ A :=
    contDiff_const.add ((innerSL ℝ g).contDiff.sub contDiff_const)
  have hA : HasFDerivAt A (innerSL ℝ g) z :=
    ((innerSL ℝ g).hasFDerivAt.sub_const (innerSL ℝ g z)).const_add b
  have hcz : (c : E → ℝ) z = 1 :=
    c.one_of_mem_closedBall (Metric.mem_closedBall_self c.rIn_pos.le)
  -- off the closed ball of radius `r / 2` the function vanishes near every place
  have hfar : ∀ y, y ∉ Metric.ball z r →
      (fun y => A y * (c : E → ℝ) y) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    intro y hy
    have hy' : y ∉ tsupport (c : E → ℝ) := by
      rw [c.tsupport_eq]
      intro h
      apply hy
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at h
      have : c.rOut = r / 2 := rfl
      linarith
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy'] with w hw
    simp [hw]
  refine ⟨fun y => A y * (c : E → ℝ) y, hAc.mul c.contDiff, ?_, ?_, ?_, ?_, ?_⟩
  · show HasCompactSupport (A * (c : E → ℝ))
    exact c.hasCompactSupport.mul_left
  · intro y hy
    have h1 : y ∈ tsupport (c : E → ℝ) := tsupport_mul_subset_right hy
    rw [c.tsupport_eq] at h1
    have : y ∈ Metric.ball z r := by
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at h1
      have : c.rOut = r / 2 := rfl
      linarith
    exact (hrsub this).1
  · simp [A, hcz]
  · have hη : (fun y => A y * (c : E → ℝ) y) =ᶠ[𝓝 z] A := by
      filter_upwards [c.eventuallyEq_one] with w hw
      simp [hw]
    exact (hA.congr_of_eventuallyEq hη).fderiv
  · intro y hy
    have hyb : y ∉ Metric.ball z r := fun h => (hrsub h).2 hy
    have h0 := hfar y hyb
    exact ⟨h0.eq_of_nhds, ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq h0).fderiv⟩

/-- The derivative term at a test function chosen at a place `z` (mathematics): only the parts
at `z` at the moment `s` enter. -/
theorem tiltDeriv_test (x : ι → ℝ → E) (ε : ι → ℝ → ℝ) (k : ι → ℝ → E) (η : E → ℝ) (s : ℝ)
    (z : E) (b : ℝ) (g : E) (hηz : η z = b) (hdz : fderiv ℝ η z = innerSL ℝ g)
    (hoff : ∀ a, x a s ≠ z → η (x a s) = 0 ∧ fderiv ℝ η (x a s) = 0) (u : E) :
    tiltDeriv x ε k η s u =
      ∑ a, if x a s = z then ε a s * inner ℝ g u - b * inner ℝ (k a s) u else 0 := by
  unfold tiltDeriv
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : x a s = z
  · rw [if_pos h, h, hηz, hdz, innerSL_apply_apply]
  · obtain ⟨h1, h2⟩ := hoff a h
    rw [if_neg h, h1, h2]
    simp

/-- At distinct places, the sum over the parts at the place of part `a` is part `a`'s term. -/
theorem sum_at_place (x : ι → ℝ → E) (s : ℝ) (hdist : ∀ a b, a ≠ b → x a s ≠ x b s) (a : ι)
    (F : ι → ℝ) : (∑ b, if x b s = x a s then F b else 0) = F a := by
  classical
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [if_neg (hdist b a hb)]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- **The extraction** (mathematics). If the derivative term is the same at the moments `s`
and `s'` for every test function carried by `V`, and part `a` holds an energy or a momentum rate
at `s`, then some part stands at `s'` at the place of `a` at `s`, with the same energy and the
same momentum rate. -/
theorem extract [FiniteDimensional ℝ E] [Nontrivial E] {V : Set E} (hV : IsOpen V)
    (x : ι → ℝ → E) (ε : ι → ℝ → ℝ) (k : ι → ℝ → E) (hxV : ∀ a t, x a t ∈ V)
    (hdist : ∀ t a b, a ≠ b → x a t ≠ x b t)
    (hkept : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ V →
      ∀ s s' u, tiltDeriv x ε k η s u = tiltDeriv x ε k η s' u)
    (a : ι) (s s' : ℝ) (hne : ¬ (ε a s = 0 ∧ k a s = 0)) :
    ∃ b, x b s' = x a s ∧ ε b s' = ε a s ∧ k b s' = k a s := by
  classical
  let S : Finset E :=
    ((Finset.univ.image fun c => x c s') ∪ (Finset.univ.image fun c => x c s)).erase (x a s)
  have hzS : x a s ∉ S := Finset.notMem_erase _ _
  have hoff : ∀ η : E → ℝ, (∀ y ∈ S, η y = 0 ∧ fderiv ℝ η y = 0) →
      (∀ c, x c s ≠ x a s → η (x c s) = 0 ∧ fderiv ℝ η (x c s) = 0) ∧
      (∀ c, x c s' ≠ x a s → η (x c s') = 0 ∧ fderiv ℝ η (x c s') = 0) := by
    intro η hS
    refine ⟨fun c hc => hS _ ?_, fun c hc => hS _ ?_⟩
    · exact Finset.mem_erase.mpr
        ⟨hc, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))⟩
    · exact Finset.mem_erase.mpr
        ⟨hc, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))⟩
  have key : ∀ (b0 : ℝ) (g u : E),
      ε a s * inner ℝ g u - b0 * inner ℝ (k a s) u =
        ∑ c, if x c s' = x a s then ε c s' * inner ℝ g u - b0 * inner ℝ (k c s') u else 0 := by
    intro b0 g u
    obtain ⟨η, hη, hc, hsupp, hηz, hdz, hS⟩ := exists_test_function hV (hxV a s) S hzS b0 g
    have e1 := tiltDeriv_test x ε k η s (x a s) b0 g hηz hdz ((hoff η hS).1) u
    have e2 := tiltDeriv_test x ε k η s' (x a s) b0 g hηz hdz ((hoff η hS).2) u
    have h := hkept η hη hc hsupp s s' u
    rw [e1, e2, sum_at_place x s (hdist s) a
      (fun c => ε c s * inner ℝ g u - b0 * inner ℝ (k c s) u)] at h
    exact h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvv : inner ℝ v v ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    have : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    positivity
  by_cases hex : ∃ b, x b s' = x a s
  · obtain ⟨b, hb⟩ := hex
    have hsum : ∀ (b0 : ℝ) (g u : E),
        (∑ c, if x c s' = x a s then ε c s' * inner ℝ g u - b0 * inner ℝ (k c s') u else 0) =
          ε b s' * inner ℝ g u - b0 * inner ℝ (k b s') u := by
      intro b0 g u
      have := sum_at_place x s' (hdist s') b
        (fun c => ε c s' * inner ℝ g u - b0 * inner ℝ (k c s') u)
      rw [hb] at this
      exact this
    refine ⟨b, hb, ?_, ?_⟩
    · have h1 := key 0 v v
      rw [hsum] at h1
      simp only [zero_mul, sub_zero] at h1
      exact (mul_right_cancel₀ hvv h1).symm
    · apply ext_inner_right ℝ
      intro u
      have h1 := key 1 0 u
      rw [hsum] at h1
      simp only [inner_zero_left, mul_zero, one_mul, zero_sub, neg_inj] at h1
      exact h1.symm
  · exfalso
    push_neg at hex
    have hsum0 : ∀ (b0 : ℝ) (g u : E),
        (∑ c, if x c s' = x a s then ε c s' * inner ℝ g u - b0 * inner ℝ (k c s') u else 0) =
          0 := by
      intro b0 g u
      exact Finset.sum_eq_zero fun c _ => if_neg (hex c)
    apply hne
    constructor
    · have h1 := key 0 v v
      rw [hsum0] at h1
      simp only [zero_mul, sub_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_right hvv
    · apply ext_inner_right ℝ
      intro u
      have h1 := key 1 0 u
      rw [hsum0] at h1
      simp only [inner_zero_left, mul_zero, one_mul, zero_sub, neg_eq_zero] at h1
      rw [h1, inner_zero_left]

/-- **Local stillness** (mathematics). Under the hypothesis of `extract`, with continuous
worldlines: where part `a` holds an energy or a momentum rate at `s`, it stays at its place, and
its energy and momentum rate stay the same, at every moment near `s`. -/
theorem locally_still [FiniteDimensional ℝ E] [Nontrivial E] {V : Set E} (hV : IsOpen V)
    (x : ι → ℝ → E) (ε : ι → ℝ → ℝ) (k : ι → ℝ → E) (hxV : ∀ a t, x a t ∈ V)
    (hx : ∀ a, Continuous (x a)) (hdist : ∀ t a b, a ≠ b → x a t ≠ x b t)
    (hkept : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ V →
      ∀ s s' u, tiltDeriv x ε k η s u = tiltDeriv x ε k η s' u)
    (a : ι) (s : ℝ) (hne : ¬ (ε a s = 0 ∧ k a s = 0)) :
    ∀ᶠ s' in 𝓝 s, x a s' = x a s ∧ ε a s' = ε a s ∧ k a s' = k a s := by
  have hev : ∀ᶠ s' in 𝓝 s, ∀ b, b ≠ a → x b s' ≠ x a s := by
    rw [Filter.eventually_all]
    intro b
    by_cases hb : b = a
    · exact Filter.Eventually.of_forall fun _ h => absurd hb h
    · exact ((hx b).continuousAt.eventually (eventually_ne_nhds (hdist s b a hb))).mono
        fun _ h _ => h
  filter_upwards [hev] with s' hs'
  obtain ⟨b, hb1, hb2, hb3⟩ := extract hV x ε k hxV hdist hkept a s s' hne
  have hba : b = a := by
    by_contra h
    exact hs' b h hb1
  subst hba
  exact ⟨hb1, hb2, hb3⟩

/-- **Card TF-3 · `kept_along_every_place_direction_iff`** (mathematics; the reading is the
derivation's section 5.4). For every finite set of parts, every finite-dimensional real
inner-product space of places with at least one dimension, every open set `V` of places holding
the parts, every continuous worldlines `x` at distinct places at every moment, and every
continuous energies `ε` and momentum rates `k`: the derivative term is the same at every two
moments for every smooth test function of the place carried by `V` exactly when every part
either holds nothing (`ε_a = 0` and `k_a = 0` at every moment) or stays at one place with its
`ε_a` and `k_a` the same at every moment.

Placement (LEAN-WRITER-5G, 6 December 2026): register row R125, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 14 (PLACE); placed from `patterns_codex2\derive_theorem_t_families\TheoremTFamilies.lean` line 243; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` c09303f854719418...). Class: CHECK-FREEZE-5: G3, G4: general in its class, no place singled out (the gate's check B re-read on the text). -/
theorem kept_along_every_place_direction_iff [FiniteDimensional ℝ E] [Nontrivial E]
    {V : Set E} (hV : IsOpen V) (x : ι → ℝ → E) (ε : ι → ℝ → ℝ) (k : ι → ℝ → E)
    (hxV : ∀ a t, x a t ∈ V) (hx : ∀ a, Continuous (x a)) (hε : ∀ a, Continuous (ε a))
    (hk : ∀ a, Continuous (k a)) (hdist : ∀ t a b, a ≠ b → x a t ≠ x b t) :
    (∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ V →
        ∀ s s' u, tiltDeriv x ε k η s u = tiltDeriv x ε k η s' u) ↔
      ∀ a, (∀ s, ε a s = 0 ∧ k a s = 0) ∨
        ((∀ s s', x a s = x a s') ∧ ∀ s s', ε a s = ε a s' ∧ k a s = k a s') := by
  constructor
  · intro hkept a
    by_cases h0 : ∀ s, ε a s = 0 ∧ k a s = 0
    · exact Or.inl h0
    · obtain ⟨s₀, hs₀⟩ := not_forall.mp h0
      right
      let A : Set ℝ := {s | x a s = x a s₀ ∧ ε a s = ε a s₀ ∧ k a s = k a s₀}
      have hcl : IsClosed A :=
        (isClosed_eq (hx a) continuous_const).inter
          ((isClosed_eq (hε a) continuous_const).inter (isClosed_eq (hk a) continuous_const))
      have hop : IsOpen A := by
        rw [isOpen_iff_mem_nhds]
        intro s hs
        have hne : ¬ (ε a s = 0 ∧ k a s = 0) := by
          rw [hs.2.1, hs.2.2]
          exact hs₀
        filter_upwards [locally_still hV x ε k hxV hx hdist hkept a s hne] with s' hs'
        exact ⟨hs'.1.trans hs.1, hs'.2.1.trans hs.2.1, hs'.2.2.trans hs.2.2⟩
      have hA0 : A ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨s₀, rfl, rfl, rfl⟩
      have huniv : A = Set.univ := (isClopen_iff.mp ⟨hcl, hop⟩).resolve_left hA0
      have hall : ∀ s, s ∈ A := fun s => huniv ▸ Set.mem_univ s
      exact ⟨fun s s' => (hall s).1.trans (hall s').1.symm,
        fun s s' => ⟨(hall s).2.1.trans (hall s').2.1.symm,
          (hall s).2.2.trans (hall s').2.2.symm⟩⟩
  · intro h η _ _ _ s s' u
    unfold tiltDeriv
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases h a with h0 | ⟨hxa, hc⟩
    · rw [(h0 s).1, (h0 s).2, (h0 s').1, (h0 s').2]
      simp
    · rw [hxa s s', (hc s s').1, (hc s s').2]

/-- **Card TF-4 · `kept_along_every_event_direction_iff`** (mathematics; the reading is the
derivation's section 5.5). For every finite set of parts, every finite-dimensional real
inner-product space of places with at least one dimension, every open set `V` holding the parts,
every worldlines at distinct places at every moment and every energies `ε` and momentum rates
`k` (no continuity is used): the derivative term is zero at every moment for every smooth test
function of the place carried by `V` exactly when no part holds an energy or a momentum rate at
any moment.

Placement (LEAN-WRITER-5G, 6 December 2026): register row R124, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 15 (PLACE); placed from `patterns_codex2\derive_theorem_t_families\TheoremTFamilies.lean` line 290; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` ecf5db04a34e6c92...). Class: CHECK-FREEZE-5: G3, G4: general in its class, no place singled out (the gate's check B re-read on the text). -/
theorem kept_along_every_event_direction_iff [FiniteDimensional ℝ E] [Nontrivial E]
    {V : Set E} (hV : IsOpen V) (x : ι → ℝ → E) (ε : ι → ℝ → ℝ) (k : ι → ℝ → E)
    (hxV : ∀ a t, x a t ∈ V) (hdist : ∀ t a b, a ≠ b → x a t ≠ x b t) :
    (∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ V →
        ∀ s u, tiltDeriv x ε k η s u = 0) ↔
      ∀ a s, ε a s = 0 ∧ k a s = 0 := by
  classical
  constructor
  · intro h a s
    let S : Finset E := (Finset.univ.image fun c => x c s).erase (x a s)
    have key : ∀ (b0 : ℝ) (g u : E), ε a s * inner ℝ g u - b0 * inner ℝ (k a s) u = 0 := by
      intro b0 g u
      obtain ⟨η, hη, hc, hsupp, hηz, hdz, hS⟩ :=
        exists_test_function hV (hxV a s) S (Finset.notMem_erase _ _) b0 g
      have e1 := tiltDeriv_test x ε k η s (x a s) b0 g hηz hdz
        (fun c hc' => hS _ (Finset.mem_erase.mpr
          ⟨hc', Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩)) u
      rw [sum_at_place x s (hdist s) a
        (fun c => ε c s * inner ℝ g u - b0 * inner ℝ (k c s) u)] at e1
      rw [← e1]
      exact h η hη hc hsupp s u
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hvv : inner ℝ v v ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      have : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      positivity
    constructor
    · have h1 := key 0 v v
      simp only [zero_mul, sub_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_right hvv
    · apply ext_inner_right ℝ
      intro u
      have h1 := key 1 0 u
      simp only [inner_zero_left, mul_zero, one_mul, zero_sub, neg_eq_zero] at h1
      rw [h1, inner_zero_left]
  · intro h η _ _ _ s u
    unfold tiltDeriv
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [(h a s).1, (h a s).2]
    simp

/-- Instance of `kept_along_every_place_direction_iff` (`Proofs/General/AtOnceGeneral.lean`). **A member of TF-3's class** (witness): parts held at distinct places, each with an energy
the same at every moment and no momentum rate, meet the hypothesis of the left side. -/
theorem member_place [FiniteDimensional ℝ E] [Nontrivial E] (z : ι → E)
    (hz : Function.Injective z) (c : ι → ℝ) :
    ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Set.univ →
      ∀ s s' u,
        tiltDeriv (fun a (_ : ℝ) => z a) (fun a (_ : ℝ) => c a) (fun _ _ => (0 : E)) η s u =
          tiltDeriv (fun a (_ : ℝ) => z a) (fun a (_ : ℝ) => c a) (fun _ _ => (0 : E)) η s' u :=
  (kept_along_every_place_direction_iff isOpen_univ _ _ _ (fun _ _ => Set.mem_univ _)
    (fun _ => continuous_const) (fun _ => continuous_const) (fun _ => continuous_const)
    (fun _ _ _ hab => hz.ne hab)).2 fun _ => Or.inr ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

/-- Instance of `kept_along_every_event_direction_iff` (`Proofs/General/AtOnceGeneral.lean`). **A member of TF-4's class** (witness): parts at distinct places holding no energy and no
momentum rate meet the hypothesis of the left side. -/
theorem member_event [FiniteDimensional ℝ E] [Nontrivial E] (z : ι → E)
    (hz : Function.Injective z) :
    ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Set.univ → ∀ s u,
      tiltDeriv (fun a (_ : ℝ) => z a) (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : E)) η s u = 0 :=
  (kept_along_every_event_direction_iff isOpen_univ _ _ _ (fun _ _ => Set.mem_univ _)
    (fun _ _ _ hab => hz.ne hab)).2 fun _ _ => ⟨rfl, rfl⟩


end TheoremTFamilies

end Proofs.General.AtOnceGeneral

/-! ## The axioms of every theorem of this module -/

#print axioms Proofs.General.AtOnceGeneral.shared_time_one_energy_factor
#print axioms Proofs.General.AtOnceGeneral.free_iff_lamb
#print axioms Proofs.General.AtOnceGeneral.member_leaves_compact
#print axioms Proofs.General.AtOnceGeneral.no_energy_factor_at_crossing
#print axioms Proofs.General.AtOnceGeneral.reading_as_covector
#print axioms Proofs.General.AtOnceGeneral.regridding_keeps_balance_iff
#print axioms Proofs.General.AtOnceGeneral.relations_iff_linear
#print axioms Proofs.General.AtOnceGeneral.energy_part_iff_affine
#print axioms Proofs.General.AtOnceGeneral.momentum_map_from_push
#print axioms Proofs.General.AtOnceGeneral.exists_test_function
#print axioms Proofs.General.AtOnceGeneral.tiltDeriv_test
#print axioms Proofs.General.AtOnceGeneral.sum_at_place
#print axioms Proofs.General.AtOnceGeneral.extract
#print axioms Proofs.General.AtOnceGeneral.locally_still
#print axioms Proofs.General.AtOnceGeneral.kept_along_every_place_direction_iff
#print axioms Proofs.General.AtOnceGeneral.kept_along_every_event_direction_iff
#print axioms Proofs.General.AtOnceGeneral.member_place
#print axioms Proofs.General.AtOnceGeneral.member_event
