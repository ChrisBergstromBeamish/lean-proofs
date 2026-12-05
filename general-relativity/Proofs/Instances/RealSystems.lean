import Mathlib
import Proofs.General.Circumstances
import Proofs.General.RulersAll

/-!
# Instances/RealSystems: the worked examples of "How Far Real Systems Are from the Two Requirements"

Module `Proofs.Instances.RealSystems` (folder `doc9`, Document 12; 4 December 2026). An INSTANCE
file: it imports only Mathlib and general files (`Proofs.General.Circumstances`, which brings
`Proofs.General.Motion`, and `Proofs.General.RulersAll`), and every theorem in it applies a
general theorem to the case's data and discharges its hypotheses. No physical step is proved here.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The general results it is an instance of:

* `fixed_amount_conserved_iff_fdr_zero` (`Proofs/General/Circumstances.lean`), whose general
  derivation is `doc3\derive\CIRC_I_GENERAL.md` and whose physics proof is
  `Proofs/General/Circumstances.md`;
* `free_amount_constant_from_conservation` (`Proofs/General/Motion.lean`), whose derivation is
  `BRIDGE_PROOF.md` steps D1 and D2 and whose physics proof is `Proofs/General/Motion.md`.
* `light_time_coefficient_every_rulers`, `light_turn_enclosure`, `light_turn_enclosure_variable`,
  `light_turn_bound_slope_le_minus_one`, `orbit_turn_remainder_bound` (`Proofs/General/RulersAll.lean`),
  whose general derivation is `doc9\derive\RULERS_ALL.md` sections 2 and 3 (checked in
  `reviews\CHECK-RALL.md`) and whose physics proof, to come, is `Proofs/General/RulersAll.md`.

The case's derivation is `doc9\derive\REAL_SYSTEMS.md` (sections 4 and 8), checked in
`reviews\CHECK-REAL.md` (section 8: the second theorem applies conjunct (i) of
`fixed_amount_conserved_iff_fdr_zero`). The numbers of the real systems (the Sun, Mercury,
Sirius B, the pulsars, S2) are evaluations of these statements by the derivation's scripts; they are
not Lean statements here. The values of the sources enter only the last section,
`mercury_cassini_every_bounded_rulers` (`doc9\derive\RULERS_ALL.md` section 5, checked in
`reviews\CHECK-RALL.md`), each as the exact rational of its printed digits.

Which of Einstein's objects they test: object (2), his one number for the amount of energy, fixed
at infinite distance and held in every observer's law. The premise of general relativity they bear
on: that one number is the amount in every observer's law. There is no difference between inside
and outside L.
-/

open Filter Topology

namespace Proofs.Instances.RealSystems

open Proofs.KnownFalse.HiddenStaticConstant
open Proofs.General.Circumstances
open Proofs.General.Motion

/-- A step (mathematics): the energy factor of the velocity zero is `1`, from
`energyFactor_facts` (`γ² F = 1`, `γ ≥ 1`) with `F = 1` at the velocity zero. -/
lemma energyFactor_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Setting) :
    energyFactor S.c (0 : E) = 1 := by
  have hC : S.c ≠ 0 := S.hc.ne'
  have hu : ‖(0 : E)‖ ^ 2 < S.c ^ 2 := by
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact pow_pos S.hc 2
  obtain ⟨-, hpos, hsq, -⟩ := energyFactor_facts hC (0 : E) hu
  have hF : Proofs.General.Scale.fallerF S.c (0 : E) = 1 := by
    unfold Proofs.General.Scale.fallerF
    simp
  rw [hF, mul_one] at hsq
  have h1 : (energyFactor S.c (0 : E) - 1) * (energyFactor S.c (0 : E) + 1) = 0 := by
    nlinarith
  rcases mul_eq_zero.1 h1 with h | h
  · linarith
  · linarith

/-- Instance of `fixed_amount_conserved_iff_fdr_zero` (`Proofs/General/Circumstances.lean`),
conjunct (iv): the number fixed at infinite distance is the amount in every member's law exactly
when every member's clock rate in A's units is `1`.

The case: the observer on a platform (velocity `0`) at a place `p` of the surface of a round body
every part of which is still, at a moment `T`, with the round instance's clock rate
`f(T, p) = √(1 − L/R)` (Document 9's instance, `doc7\derive\ROUND_STAR.md` 4.2; there is no
difference between inside and outside L). The general theorem is applied with the set of members
`D = {(T, p, 0)}`.

Hypotheses discharged: `hpos` of the general theorem, the clock rate at the member's place is
positive (the square root of a positive number: calculus of the case's function, from `hL` and
`hLR`); `hu`, the member's speed `0` is below `C` (`S.hc`).

Hypotheses of this instance, with their labels: `hL`, `hLR` (`0 < L < R`): the case's data; they
say only that the case's clock rate at its surface is positive and below `1`, and single out no
region: there is no difference between inside and outside L. `hf`: the round instance's clock rate
at the surface, DERIVED in `ROUND_STAR.md` 4.2 for the round class (law (T) on every ball, from H-P,
HINT, and the law at infinite distance, OBSERVED; the clock step, DERIVED from A3.1 and A3.2; the
rulers ds/f), a SPECIFIC case, labelled as the worked example's data.

Conclusion: the one number fixed at infinite distance, `𝓜`, is not the amount in that observer's
law (`¬ ConservedAmong`), and in A's units that observer's law read with it is off by
`𝓜·(√(1 − L/R) − 1)` (the second conjunct is arithmetic of the case). The pair form (iii) of the
general theorem needs a second member and is not used here. Which of Einstein's objects it tests:
object (2), his one number fixed at infinite distance (comparison side). The premise of general
relativity it touches, as a premise: that one number is the amount in every observer's law; for the
observer on a platform at this place it is not (the first conjunct). -/
theorem surface_number_fixed_at_infinity_not_amount {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : Setting) (f : ℝ × E → ℝ) (T : ℝ) (p : E) (L R : ℝ)
    -- the case's data; there is no difference between inside and outside L
    (hL : 0 < L) (hLR : L < R) (hf : f (T, p) = Real.sqrt (1 - L / R)) :
    ¬ ConservedAmong S (obsClock S f) (fun _ => S.M) ({(T, p, (0 : E))} : Set (ℝ × E × E)) ∧
      obsClock S f (T, p, 0) * S.M - S.M = S.M * (Real.sqrt (1 - L / R) - 1) := by
  have hR : 0 < R := lt_trans hL hLR
  have hpos1 : 0 < 1 - L / R := by
    rw [sub_pos, div_lt_one hR]
    exact hLR
  -- the general statement's hypotheses for D = {(T, p, 0)}
  have hpos : ∀ O ∈ ({(T, p, (0 : E))} : Set (ℝ × E × E)), 0 < f (O.1, O.2.1) := by
    intro O hO
    rw [Set.mem_singleton_iff] at hO
    subst hO
    rw [hf]
    exact Real.sqrt_pos.2 hpos1
  have hu : ∀ O ∈ ({(T, p, (0 : E))} : Set (ℝ × E × E)), ‖O.2.2‖ ^ 2 < S.c ^ 2 := by
    intro O hO
    rw [Set.mem_singleton_iff] at hO
    subst hO
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact pow_pos S.hc 2
  -- conjunct (iv) of the general statement
  obtain ⟨-, -, -, hA, -⟩ := fixed_amount_conserved_iff_fdr_zero S f _ hpos hu
  have hobs : obsClock S f (T, p, 0) = Real.sqrt (1 - L / R) := by
    show f (T, p) / energyFactor S.c (0 : E) = _
    rw [energyFactor_zero S, div_one, hf]
  have hlt : Real.sqrt (1 - L / R) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    have : 0 < L / R := div_pos hL hR
    linarith
  refine ⟨fun h => ?_, by rw [hobs]; ring⟩
  have h1 := (hA.1 h) (T, p, 0) (Set.mem_singleton _)
  rw [hobs] at h1
  linarith

/-- Instance of `fixed_amount_conserved_iff_fdr_zero` (`Proofs/General/Circumstances.lean`),
conjunct (i) (`e^I = f_{O′}/f_O`, with `I` the integral of f · dr between the observers, the work
that changes the motion included: `fdrBetween`), and of `free_amount_constant_from_conservation`
(`Proofs/General/Motion.lean`), conjunct (i) (`γ f` the same along the free path).

The case: a body in free motion (a probe) along a path `x` in an arrangement every part of which is
still, its energy factor `γ` along the path, and the observers `O_p`, `O_q` that move with it at two
points `t_p`, `t_q` of the path, read at the turning points of its orbit in the worked examples
(Mercury about the Sun, S2 about the centre of the Galaxy, each as a probe of a round still
arrangement). The statement holds at every two points of the path; the turning points are where the
source's orbit is read.

Hypotheses discharged: of `free_amount_constant_from_conservation`, `ha`, `hcons`, `hentry` are
this instance's own (below); its conclusion (i) at `t_p` and `t_q`, with `hstill`, `hxp`, `hxq`,
`hγp`, `hγq`, gives `γ_p f_p = γ_q f_q`. Of `fixed_amount_conserved_iff_fdr_zero`, with the members
`D = {O_p, O_q}`: `hpos` (the clock rates at the members' places positive: `hfp`, `hfq`) and `hu`
(their speeds below `C`: `hup`, `huq`). Its conjunct (i) then gives `e^I = f_{O_q}/f_{O_p}` in A's
units, and the arithmetic of the case (`f_O = f/γ` and `γ_p f_p = γ_q f_q`, with `γ > 0` from
`energyFactor_facts`, `Proofs/General/Motion.lean`) gives the value.

Hypotheses of this instance, with their labels: `hstill`, the clock rate does not change in A's
time (a SPECIFIC case's data, as the round instance has it; that every part of the arrangement is
still, the class of `free_amount_constant_from_conservation`, is carried by the form of `hentry`,
as in that theorem: a clock rate that does not change in time is not enough for it); `hcons`, A3.1, the complete amount the same at every point of the path (DEFINITION,
axiom A3, item 1); `hentry`, A3.2 with the class and with the body a probe, the derivative of the
complete amount in the probe's rest amount at zero is `γ f` (DEFINITION, axiom A3, item 2, with
the class, as in `free_amount_constant_from_conservation`); `hxp`, `hxq`, `hγp`, `hγq`: the
observers move with the body at those points, `γ` the energy factor of their velocity relative to
the platform there (DEFINITION); `hfp`, `hfq`, `hup`, `huq`: positive clock rates and speeds below
`C` (mathematics: the places where observers can be).

Conclusion: `I(O_p, O_q) = 2(ln f_q − ln f_p)`. Along every path between the two places with the
clock step, a positive clock rate and a continuous integrand, `ln f_q − ln f_p` is the integral of
f · dr between the places divided by `C²` (CS-2, `fdr_integral_eq_log_ratio`,
`Proofs/General/Clock.lean`, a step this statement does not apply), so `I` is twice it
(CIRC_I_GENERAL H4): the integral of f · dr between the observers in free motion is not zero
wherever the clock rates at the two places differ (the logarithm is one to one on positive
numbers). Which of Einstein's objects it tests: object (2). The premise of general relativity it
touches, as a premise: one number is the amount in the laws of both observers that move with the
body; by (v′) of `fixed_amount_conserved_iff_fdr_zero` some number is the amount in both laws
exactly when `I(O_p, O_q) = 0`, which here holds exactly when the clock rates at the two places
agree. -/
theorem turning_points_I_twice_W {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Setting) (f : ℝ × E → ℝ) (fs : E → ℝ) (hstill : ∀ T y, f (T, y) = fs y)
    (x : ℝ → E) (γ : ℝ → ℝ) (M : ℝ → ℝ → ℝ) (I : Set ℝ) (a : ℝ) (ha : a ∈ I)
    (hcons : ∀ t ∈ I, ∀ μ : ℝ, M t μ = M a μ)
    (hentry : ∀ t ∈ I, HasDerivAt (M t) (γ t * fs (x t)) 0)
    (tp tq : ℝ) (htp : tp ∈ I) (htq : tq ∈ I) (Op Oq : ℝ × E × E)
    (hxp : x tp = Op.2.1) (hxq : x tq = Oq.2.1)
    (hγp : γ tp = energyFactor S.c Op.2.2) (hγq : γ tq = energyFactor S.c Oq.2.2)
    (hfp : 0 < f (Op.1, Op.2.1)) (hfq : 0 < f (Oq.1, Oq.2.1))
    (hup : ‖Op.2.2‖ ^ 2 < S.c ^ 2) (huq : ‖Oq.2.2‖ ^ 2 < S.c ^ 2) :
    fdrBetween S f Op Oq = 2 * (Real.log (f (Oq.1, Oq.2.1)) - Real.log (f (Op.1, Op.2.1))) := by
  have hC : S.c ≠ 0 := S.hc.ne'
  -- conjunct (i) of `free_amount_constant_from_conservation` (its `g` and `x′` enter only its (ii))
  have hT := (free_amount_constant_from_conservation S.c fs (0 : E → E →L[ℝ] ℝ) x (fun _ => 0) γ M I
    a ha hcons hentry).1
  have hT1 : energyFactor S.c Op.2.2 * f (Op.1, Op.2.1) =
      energyFactor S.c Oq.2.2 * f (Oq.1, Oq.2.1) := by
    rw [hstill, hstill, ← hγp, ← hγq, ← hxp, ← hxq, hT tp htp, hT tq htq]
  -- conjunct (i) of `fixed_amount_conserved_iff_fdr_zero`, with the members `{O_p, O_q}`
  have hpos : ∀ O ∈ ({Op, Oq} : Set (ℝ × E × E)), 0 < f (O.1, O.2.1) := by
    intro O hO
    rcases hO with rfl | hO
    · exact hfp
    · rw [Set.mem_singleton_iff] at hO; subst hO; exact hfq
  have hu : ∀ O ∈ ({Op, Oq} : Set (ℝ × E × E)), ‖O.2.2‖ ^ 2 < S.c ^ 2 := by
    intro O hO
    rcases hO with rfl | hO
    · exact hup
    · rw [Set.mem_singleton_iff] at hO; subst hO; exact huq
  have hexp := (fixed_amount_conserved_iff_fdr_zero S f {Op, Oq} hpos hu).1.1 Op
    (Set.mem_insert _ _) Oq (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hI : fdrBetween S f Op Oq = Real.log (obsClock S f Oq / obsClock S f Op) := by
    rw [← hexp, Real.log_exp]
  -- the arithmetic of the case
  have hγp0 := (energyFactor_facts hC Op.2.2 hup).2.1
  have hγq0 := (energyFactor_facts hC Oq.2.2 huq).2.1
  have hratio : obsClock S f Oq / obsClock S f Op =
      (f (Oq.1, Oq.2.1) / f (Op.1, Op.2.1)) ^ 2 := by
    unfold obsClock
    have hfp' := hfp.ne'
    have hfq' := hfq.ne'
    have hγp' := hγp0.ne'
    have hγq' := hγq0.ne'
    field_simp
    linear_combination hT1
  rw [hI, hratio, Real.log_pow, Real.log_div hfq.ne' hfp.ne']
  push_cast
  ring

/-! ## Mercury and Cassini, for every rulers whose second coefficient is bounded (Document 12, 3.5 (iv′)) -/

section RulersAllCase

open Real MeasureTheory Set Filter Topology
open Proofs.General.RulersAll

/-- The Sun's `G𝓜` in m³ s⁻² (V4, TDB): `1.327124400418 × 10²⁰`, every printed digit. -/
noncomputable def rallGM : ℝ := 1327124400418 * 10 ^ 8

/-- Mercury's semimajor axis in m: `0.38709927` au (V9), the au `149 597 870 700` m (V5, exact). -/
noncomputable def rallA : ℝ := 38709927 / 10 ^ 8 * 149597870700

/-- Mercury's eccentricity `0.20563593` (V9). -/
noncomputable def rallE : ℝ := 20563593 / 10 ^ 8

/-- The closest approach of the Cassini rays in m: `b_min = 1.6 R_S` (V12, Figure 1 caption), with
`R_S` the photospheric radius `695 658` km (V3). -/
noncomputable def rallBmin : ℝ := 16 / 10 * 695658000

/-- `m = G𝓜/C²`, in m. -/
noncomputable def rallM (C : ℝ) : ℝ := rallGM / C ^ 2

/-- `u = m/s` at Mercury's perihelion, `s = a(1 − e)` (P12). -/
noncomputable def rallUp (C : ℝ) : ℝ := rallM C / (rallA * (1 - rallE))

/-- `u = m/s` at Mercury's aphelion, `s = a(1 + e)` (P12). -/
noncomputable def rallUa (C : ℝ) : ℝ := rallM C / (rallA * (1 + rallE))

/-- `u* = m/b_min`, the bound of `u` over every ray of the Cassini analysis. -/
noncomputable def rallUs (C : ℝ) : ℝ := rallM C / rallBmin

/-- A turn per revolution in radians, per Julian century in arcseconds: `Θ·(36525/87.969)·(648000/π)`
(V10, the sidereal period; P14). -/
noncomputable def rallCentury (Θ : ℝ) : ℝ := Θ * (36525 / (87969 / 1000)) * (648000 / π)

/-- Mercury's turn per century, with the one fixed number, for the rulers `1 − γ₁u + u²k(u)`. -/
noncomputable def rallMercury (C g : ℝ) (k : ℝ → ℝ) : ℝ :=
  rallCentury (orbitTurn (rulersY g k) (orbitE (rulersY g k) (rallUa C)) (rallUa C) (rallUp C))

/-- The family member's (`k = 0`, `Y₀ = 1 − γ₁u`) turn per century. -/
noncomputable def rallFamily (C g : ℝ) : ℝ :=
  rallCentury (orbitTurn (fun u => 1 - g * u) (orbitE (fun u => 1 - g * u) (rallUa C))
    (rallUa C) (rallUp C))

/-- Mercury's miss in its standard uncertainty: `|Θ − 42.9799″|/0.0015″` (V11). -/
noncomputable def rallMercuryMiss (Θc : ℝ) : ℝ := |Θc - 429799 / 10000| / (15 / 10000)

/-- Cassini's miss in its standard uncertainty: `|γ_P − (1 + 2.1 × 10⁻⁵)|/(2.3 × 10⁻⁵)` (V12). -/
noncomputable def rallCassiniMiss (γP : ℝ) : ℝ := |γP - (1 + 21 / 10 ^ 6)| / (23 / 10 ^ 6)

/-- The local coefficient `c = δ/(2β)` of the ray with closest approach `u₀` and inverse `U`, for the
rulers `1 − γ₁u + u²k(u)` with the one fixed number. -/
noncomputable def rallRayCoeff (g : ℝ) (k : ℝ → ℝ) (u0 : ℝ) (U : ℝ → ℝ) : ℝ :=
  (2 * ∫ θ in (0 : ℝ)..(π / 2),
      (1 / (rulersY g k (U (u0 * exp (-lam (rulersY g k) u0) * sin θ))
        - U (u0 * exp (-lam (rulersY g k) u0) * sin θ)) - 1))
    / (2 * (u0 * exp (-lam (rulersY g k) u0)))

/-- The variable's local coefficient `c_var` of the ray with closest approach `u₀` and inverse `V`. -/
noncomputable def rallRayCoeffVar (u0 : ℝ) (V : ℝ → ℝ) : ℝ :=
  (2 * ∫ θ in (0 : ℝ)..(π / 2),
      (sqrt (1 - 2 * V (u0 * sqrt (1 - 2 * u0) * sin θ))
        / (1 - 3 * V (u0 * sqrt (1 - 2 * u0) * sin θ)) - 1))
    / (2 * (u0 * sqrt (1 - 2 * u0)))

/-- A ray of the Cassini analysis: its closest approach at `u₀ ∈ (0, u*]`, with its inverse `U` for the
rulers and `V` for the variable. -/
def RallRay (g : ℝ) (k : ℝ → ℝ) (us u0 : ℝ) (U V : ℝ → ℝ) : Prop :=
  u0 ∈ Ioc 0 us ∧
  (∀ w ∈ Ioo 0 (u0 * exp (-lam (rulersY g k) u0)),
    U w ∈ Ioc 0 u0 ∧ U w * exp (-lam (rulersY g k) (U w)) = w) ∧
  (∀ w ∈ Ioo 0 (u0 * sqrt (1 - 2 * u0)), V w ∈ Ioc 0 u0 ∧ V w * sqrt (1 - 2 * V w) = w)

/-- The reading R-b (P10): `γ_P` lies between the least and the greatest, over the rays used, of
`c − 1` less the comparison side's own part, which lies between `0` and the variable's `c_var − 2`. -/
def RallReadingB (g : ℝ) (k : ℝ → ℝ) (us γP : ℝ) : Prop :=
  (∃ u0 own : ℝ, ∃ U V : ℝ → ℝ, RallRay g k us u0 U V ∧ 0 ≤ own ∧
      own ≤ rallRayCoeffVar u0 V - 2 ∧ rallRayCoeff g k u0 U - 1 - own ≤ γP) ∧
  (∃ u0 own : ℝ, ∃ U V : ℝ → ℝ, RallRay g k us u0 U V ∧ 0 ≤ own ∧
      own ≤ rallRayCoeffVar u0 V - 2 ∧ γP ≤ rallRayCoeff g k u0 U - 1 - own)

/-- The reading R-a (P9): `1 + γ_P` is the light time's coefficient. -/
def RallReadingA (g : ℝ) (k : ℝ → ℝ) (γP : ℝ) : Prop :=
  Tendsto (fun u => (exp (lam (rulersY g k) u) / rulersY g k u - 1) / u) (𝓝[>] 0) (𝓝 (1 + γP))

section IQ

/-- A step (mathematics): `√(1 − 2u) ≤ 1 − u − u²/2` for `0 < u ≤ 1/1000`, since
`(1 − u − u²/2)² = 1 − 2u + u³ + u⁴/4`. -/
lemma rallQ_sqrt_upper (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1 / 1000) :
    Real.sqrt (1 - 2 * u) ≤ 1 - u - u ^ 2 / 2 := by
  have ht : 0 ≤ 1 - u - u ^ 2 / 2 := by nlinarith
  calc Real.sqrt (1 - 2 * u) ≤ Real.sqrt ((1 - u - u ^ 2 / 2) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [pow_pos hu 3, pow_pos hu 4])
    _ = 1 - u - u ^ 2 / 2 := Real.sqrt_sq ht

/-- A step (mathematics): for `0 < u ≤ 1/1000`, `0 ≤ 1 − u(1 − 3u)(2 + 15u/2 + 50u²)`. -/
lemma rallQ_one_sub_c (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1 / 1000) :
    0 ≤ 1 - u * (1 - 3 * u) * (2 + 15 / 2 * u + 50 * u ^ 2) := by
  have hq : 0 ≤ 2 + 15 / 2 * u + 50 * u ^ 2 := by positivity
  have hq3 : 2 + 15 / 2 * u + 50 * u ^ 2 ≤ 3 := by nlinarith
  have hp1 : u * (1 - 3 * u) ≤ 1 / 1000 := by nlinarith
  have := mul_le_mul hp1 hq3 hq (by norm_num : (0 : ℝ) ≤ 1 / 1000)
  nlinarith

/-- A step (mathematics): `Δ_var(u) ≤ 15u/2 + 50u²` for `0 < u ≤ 1/1000` (the exact coefficient of
`u²` is `24.5`; the proof uses `√(1 − 2u) ≤ 1 − u − u²/2` and the polynomial
`u³(25 − 713u/4 + 545u²/4 + 75u³) ≥ 0`). -/
lemma rall_deltaVar_le (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1 / 1000) :
    deltaVar u ≤ 15 / 2 * u + 50 * u ^ 2 := by
  have h12 : 0 < 1 - 2 * u := by linarith
  have h13 : 0 < 1 - 3 * u := by linarith
  have hs0 : 0 < Real.sqrt (1 - 2 * u) := Real.sqrt_pos.2 h12
  have hsup := rallQ_sqrt_upper u hu hu'
  have h1c := rallQ_one_sub_c u hu hu'
  unfold deltaVar
  set s := Real.sqrt (1 - 2 * u) with hs
  have key : s / (1 - 3 * u) - 1 = (s - (1 - 3 * u)) / (1 - 3 * u) := by
    field_simp
  have hden : 0 < (1 - 3 * u) * (u * s) := by positivity
  rw [key, div_div, sub_le_iff_le_add, div_le_iff₀ hden]
  have hts : 0 ≤ (1 - u - u ^ 2 / 2) - s := by linarith
  have hP : 0 ≤ (u * (1 - 3 * u) * (2 + 15 / 2 * u + 50 * u ^ 2) - 1) * (1 - u - u ^ 2 / 2)
      + 1 - 3 * u := by
    have e : (u * (1 - 3 * u) * (2 + 15 / 2 * u + 50 * u ^ 2) - 1) * (1 - u - u ^ 2 / 2)
        + 1 - 3 * u = u ^ 3 * (25 - 713 / 4 * u + 545 / 4 * u ^ 2 + 75 * u ^ 3) := by ring
    rw [e]
    have hb : 0 ≤ 25 - 713 / 4 * u + 545 / 4 * u ^ 2 + 75 * u ^ 3 := by
      nlinarith [pow_pos hu 2, pow_pos hu 3]
    exact mul_nonneg (pow_pos hu 3).le hb
  nlinarith [mul_nonneg h1c hts, hP]

/-- A step (arithmetic of the case's data): `u* = m/b_min` is positive, above `u` at Mercury's
perihelion, below `1/1000`, and between `1476.625/b_min` and `1476.6251/b_min`. -/
lemma rall_rays_facts (C : ℝ) (hC : 0 < C)
    (hm : 1476625 / 1000 ≤ rallM C ∧ rallM C ≤ 14766251 / 10000) :
    0 < rallUs C ∧ rallUp C < rallUs C ∧ rallUs C < 1 / 1000 ∧
    1476625 / 1000 / rallBmin ≤ rallUs C ∧ rallUs C ≤ 14766251 / 10000 / rallBmin := by
  obtain ⟨hm1, hm2⟩ := hm
  have hm0 : 0 < rallM C := lt_of_lt_of_le (by norm_num) hm1
  have hBm : rallBmin = 1113052800 := by unfold rallBmin; norm_num
  have hB : (0 : ℝ) < rallBmin := by rw [hBm]; norm_num
  have hAe : rallBmin < rallA * (1 - rallE) := by rw [hBm]; unfold rallA rallE; norm_num
  have hus : rallUs C = rallM C / rallBmin := rfl
  have hup : rallUp C = rallM C / (rallA * (1 - rallE)) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hus]; exact div_pos hm0 hB
  · rw [hus, hup]; exact div_lt_div_of_pos_left hm0 hB hAe
  · rw [hus, div_lt_iff₀ hB, hBm]; linarith
  · rw [hus]; exact div_le_div_of_nonneg_right hm1 hB.le
  · rw [hus]; exact div_le_div_of_nonneg_right hm2 hB.le

/-- A step (mathematics): the lower end of Cassini's interval, bounded at a slope `g_c` and a
bound `K_L`. For `0 < u_lo ≤ u ≤ u_hi`, `u ≤ 1/1000`, `0 ≤ K ≤ K_L`, `g ≥ g_c` with `1 + g_c > 0`
and the class condition, if `thr + 1 + (15u_hi/2 + 50u_hi²)` is at most `1 + g_c` and at most
`((1 + g_c) − K_L u_hi)/(1 − (1 + g_c)u_lo + K_L u_hi²)` (its numerator positive), then
`thr ≤ min(1 + g, q₋(u)) − 1 − Δ_var(u)`. -/
lemma rallQ_lower (u ulo uhi K KL g gc thr : ℝ) (hu : 0 < u) (hu1 : u ≤ 1 / 1000)
    (hulo0 : 0 < ulo) (hulo : ulo ≤ u) (huhi : u ≤ uhi) (hK : 0 ≤ K) (hKL : K ≤ KL)
    (hg : gc ≤ g) (hgc : 0 < 1 + gc) (hclass : |g| * u + K * u ^ 2 + u < 1)
    (hA : thr + 1 + (15 / 2 * uhi + 50 * uhi ^ 2) ≤ 1 + gc)
    (hNlo : 0 < (1 + gc) - KL * uhi)
    (hq : thr + 1 + (15 / 2 * uhi + 50 * uhi ^ 2) ≤
      ((1 + gc) - KL * uhi) / (1 - (1 + gc) * ulo + KL * uhi ^ 2)) :
    thr ≤ min (1 + g) (qMinus g K u) - 1 - deltaVar u := by
  have hdv := rall_deltaVar_le u hu hu1
  have hdv2 : 15 / 2 * u + 50 * u ^ 2 ≤ 15 / 2 * uhi + 50 * uhi ^ 2 := by
    nlinarith [mul_le_mul huhi huhi hu.le (hu.le.trans huhi)]
  have hKu : K * u ≤ KL * uhi := by
    have hKL0 : 0 ≤ KL := hK.trans hKL
    nlinarith [mul_le_mul hKL huhi hu.le hKL0]
  have hKu2 : K * u ^ 2 ≤ KL * uhi ^ 2 := by
    have hKL0 : 0 ≤ KL := hK.trans hKL
    have hsq : u ^ 2 ≤ uhi ^ 2 := by nlinarith
    nlinarith [mul_le_mul hKL hsq (sq_nonneg u) hKL0]
  have hgu : (1 + gc) * ulo ≤ (1 + g) * u := by
    nlinarith [mul_le_mul (by linarith : 1 + gc ≤ 1 + g) hulo hulo0.le (by linarith)]
  have habs : g ≤ |g| := le_abs_self g
  have hD : 0 < 1 - (1 + g) * u + K * u ^ 2 := by
    have : g * u ≤ |g| * u := mul_le_mul_of_nonneg_right habs hu.le
    nlinarith [mul_nonneg hK (sq_nonneg u)]
  have hDle : 1 - (1 + g) * u + K * u ^ 2 ≤ 1 - (1 + gc) * ulo + KL * uhi ^ 2 := by linarith
  have hNle : (1 + gc) - KL * uhi ≤ (1 + g) - K * u := by linarith
  have hq2 : ((1 + gc) - KL * uhi) / (1 - (1 + gc) * ulo + KL * uhi ^ 2) ≤ qMinus g K u := by
    unfold qMinus
    exact div_le_div₀ (hNlo.le.trans hNle) hNle hD hDle
  have hmin : thr + 1 + (15 / 2 * uhi + 50 * uhi ^ 2) ≤ min (1 + g) (qMinus g K u) :=
    le_min (by linarith) (hq.trans hq2)
  linarith

/-- A step (arithmetic of the case's data): the lower end of Cassini's interval under the reading
R-b, at the two levels: `3591·(2.3 × 10⁻⁵)` above `1 + 2.1 × 10⁻⁵` for `K ≤ 20.4` and every slope from
`1.08264528669595650491`, and `5·(2.3 × 10⁻⁵)` above it for `K ≤ 2.25 × 10⁵` and every slope from
`1.298704007814641556544`. -/
lemma rall_cassini_lower (C : ℝ) (hC : 0 < C)
    (hm : 1476625 / 1000 ≤ rallM C ∧ rallM C ≤ 14766251 / 10000) (K g : ℝ) (hK : 0 ≤ K)
    (hclass : |g| * rallUs C + K * rallUs C ^ 2 + rallUs C < 1) :
    (K ≤ 204 / 10 → 108264528669595650491 / 10 ^ 20 ≤ g →
      1 + 21 / 10 ^ 6 + 3591 * (23 / 10 ^ 6) ≤
        min (1 + g) (qMinus g K (rallUs C)) - 1 - deltaVar (rallUs C)) ∧
    (K ≤ 225000 → 1298704007814641556544 / 10 ^ 21 ≤ g →
      1 + 21 / 10 ^ 6 + 5 * (23 / 10 ^ 6) ≤
        min (1 + g) (qMinus g K (rallUs C)) - 1 - deltaVar (rallUs C)) := by
  obtain ⟨hu0, -, hu1000, hulo, huhi⟩ := rall_rays_facts C hC hm
  have hBm : rallBmin = 1113052800 := by unfold rallBmin; norm_num
  rw [hBm] at hulo huhi
  constructor
  · intro hKL hg
    exact rallQ_lower (rallUs C) (1476625 / 1000 / 1113052800) (14766251 / 10000 / 1113052800)
      K (204 / 10) g (108264528669595650491 / 10 ^ 20) (1 + 21 / 10 ^ 6 + 3591 * (23 / 10 ^ 6))
      hu0 hu1000.le (by norm_num) hulo huhi hK hKL hg (by norm_num) hclass
      (by norm_num) (by norm_num) (by norm_num)
  · intro hKL hg
    exact rallQ_lower (rallUs C) (1476625 / 1000 / 1113052800) (14766251 / 10000 / 1113052800)
      K 225000 g (1298704007814641556544 / 10 ^ 21) (1 + 21 / 10 ^ 6 + 5 * (23 / 10 ^ 6))
      hu0 hu1000.le (by norm_num) hulo huhi hK hKL hg (by norm_num) hclass
      (by norm_num) (by norm_num) (by norm_num)

/-- A step (arithmetic of the case's data): for `0 ≤ K ≤ 2.25 × 10⁵`, `K u*² < 1` and
`(K u*/(1 − K u*²))·e^(u*/(1 − K u*²)) ≤ 1/2`. -/
lemma rall_slope_number (C : ℝ) (hC : 0 < C)
    (hm : 1476625 / 1000 ≤ rallM C ∧ rallM C ≤ 14766251 / 10000) (K : ℝ) (hK : 0 ≤ K)
    (hK' : K ≤ 225000) :
    K * rallUs C ^ 2 < 1 ∧
      K * rallUs C / (1 - K * rallUs C ^ 2) * exp (rallUs C / (1 - K * rallUs C ^ 2)) ≤ 1 / 2 := by
  obtain ⟨hu0, -, -, -, huhi⟩ := rall_rays_facts C hC hm
  have hBm : rallBmin = 1113052800 := by unfold rallBmin; norm_num
  rw [hBm] at huhi
  set u := rallUs C with hu
  have hu1 : u ≤ 1 / 700000 := le_trans huhi (by norm_num)
  have hKu : K * u ≤ 225000 * (1 / 700000) := mul_le_mul hK' hu1 hu0.le (by norm_num)
  have hsq : u ^ 2 ≤ (1 / 700000) ^ 2 := by nlinarith
  have hKu2 : K * u ^ 2 ≤ 225000 * (1 / 700000) ^ 2 :=
    mul_le_mul hK' hsq (sq_nonneg u) (by norm_num)
  have hd : 99 / 100 ≤ 1 - K * u ^ 2 := by nlinarith
  have hdpos : 0 < 1 - K * u ^ 2 := by linarith
  refine ⟨by linarith, ?_⟩
  have hx0 : 0 ≤ u / (1 - K * u ^ 2) := div_nonneg hu0.le hdpos.le
  have hx1 : u / (1 - K * u ^ 2) ≤ 1 / 100 := by
    rw [div_le_iff₀ hdpos]; nlinarith
  have hexp : exp (u / (1 - K * u ^ 2)) ≤ 3 / 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := u / (1 - K * u ^ 2))
      (by rw [abs_le]; constructor <;> linarith)
    have h2 := (abs_le.1 h).2
    nlinarith
  have hy0 : 0 ≤ K * u / (1 - K * u ^ 2) := div_nonneg (mul_nonneg hK hu0.le) hdpos.le
  have hy : K * u / (1 - K * u ^ 2) ≤ 1 / 3 := by
    rw [div_le_iff₀ hdpos]; nlinarith
  calc K * u / (1 - K * u ^ 2) * exp (u / (1 - K * u ^ 2)) ≤ 1 / 3 * (3 / 2) :=
        mul_le_mul hy hexp (exp_pos _).le (by norm_num)
    _ = 1 / 2 := by norm_num

end IQ

section IP

/-- A step (mathematics): for `t ∈ [a, p]` with `0 ≤ a` and `−1 < γ₁ ≤ 13/10`,
`1 − (13/10)p ≤ 1 − γ₁t ≤ 1 + p`. -/
lemma rallP_lin_bounds {a p g t : ℝ} (ha : 0 ≤ a) (hg : -1 < g) (hg' : g ≤ 13 / 10)
    (ht : t ∈ Set.Icc a p) : 1 - 13 / 10 * p ≤ 1 - g * t ∧ 1 - g * t ≤ 1 + p := by
  obtain ⟨hat, htp⟩ := ht
  have ht0 : 0 ≤ t := ha.trans hat
  have h1 : g * t ≤ 13 / 10 * t := mul_le_mul_of_nonneg_right hg' ht0
  have h2 : -1 * t ≤ g * t := mul_le_mul_of_nonneg_right hg.le ht0
  constructor <;> nlinarith

/-- A step (mathematics): for `0 ≤ a ≤ p ≤ 33/10⁹` and `−1 < γ₁ ≤ 13/10`,
`(p − a)/(1 + p) ≤ ∫ₐᵖ dt/(1 − γ₁t) ≤ (p − a)/(1 − (13/10)p)`. -/
lemma rallP_integral_bounds {a p g : ℝ} (ha : 0 ≤ a) (hap : a ≤ p) (hp : p ≤ 33 / 10 ^ 9)
    (hg : -1 < g) (hg' : g ≤ 13 / 10) :
    (p - a) / (1 + p) ≤ ∫ t in a..p, 1 / (1 - g * t) ∧
      ∫ t in a..p, 1 / (1 - g * t) ≤ (p - a) / (1 - 13 / 10 * p) := by
  have hp0 : 0 ≤ p := ha.trans hap
  have hden : 0 < 1 - 13 / 10 * p := by nlinarith
  have hlin : ContinuousOn (fun t : ℝ => 1 - g * t) (Set.uIcc a p) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hcont : ContinuousOn (fun t : ℝ => 1 / (1 - g * t)) (Set.uIcc a p) := by
    refine continuousOn_const.div hlin (fun t ht => ?_)
    rw [Set.uIcc_of_le hap] at ht
    have := (rallP_lin_bounds ha hg hg' ht).1
    exact ne_of_gt (lt_of_lt_of_le hden this)
  have hint : IntervalIntegrable (fun t : ℝ => 1 / (1 - g * t)) MeasureTheory.volume a p :=
    hcont.intervalIntegrable
  constructor
  · have h := intervalIntegral.integral_mono_on hap
      (intervalIntegrable_const (c := 1 / (1 + p))) hint (fun t ht => by
        obtain ⟨h1, h2⟩ := rallP_lin_bounds ha hg hg' ht
        exact one_div_le_one_div_of_le (lt_of_lt_of_le hden h1) h2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    calc (p - a) / (1 + p) = (p - a) * (1 / (1 + p)) := by ring
      _ ≤ _ := h
  · have h := intervalIntegral.integral_mono_on hap hint
      (intervalIntegrable_const (c := 1 / (1 - 13 / 10 * p))) (fun t ht => by
        obtain ⟨h1, h2⟩ := rallP_lin_bounds ha hg hg' ht
        exact one_div_le_one_div_of_le hden h1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    calc _ ≤ (p - a) * (1 / (1 - 13 / 10 * p)) := h
      _ = (p - a) / (1 - 13 / 10 * p) := by ring

/-- A step (mathematics): for `0 ≤ a < p ≤ 33/10⁹` and `−1 < γ₁ ≤ 13/10`,
`Ẽ₀(p) − 1 ≥ (2 − 2/10⁷)(p − a)` and `Ẽ₀(p) ≤ 1 + 1/10⁷`. -/
lemma rallP_E0p_bounds {a p g : ℝ} (ha : 0 ≤ a) (hap : a < p) (hp : p ≤ 33 / 10 ^ 9)
    (hg : -1 < g) (hg' : g ≤ 13 / 10) :
    (2 - 2 / 10 ^ 7) * (p - a) ≤ rmE0p g a p - 1 ∧ rmE0p g a p ≤ 1 + 1 / 10 ^ 7 := by
  obtain ⟨hlo, hhi⟩ := rallP_integral_bounds ha hap.le hp hg hg'
  have hE : rmE0p g a p = Real.exp (2 * ∫ t in a..p, 1 / (1 - g * t)) := rfl
  rw [hE]
  obtain ⟨I, hI⟩ : ∃ I, (∫ t in a..p, 1 / (1 - g * t)) = I := ⟨_, rfl⟩
  rw [hI] at hlo hhi ⊢
  have hpa : 0 < p - a := by linarith
  have hp0 : 0 < p := lt_of_le_of_lt ha hap
  have hden : 0 < 1 - 13 / 10 * p := by nlinarith
  have hI0 : 0 ≤ I := le_trans (div_nonneg hpa.le (by linarith)) hlo
  have hIhi : I ≤ 35 / 10 ^ 9 := by
    refine hhi.trans ?_
    rw [div_le_iff₀ hden]
    nlinarith
  have hIlo : (1 - 1 / 10 ^ 7) * (p - a) ≤ I := by
    refine le_trans ?_ hlo
    rw [le_div_iff₀ (by linarith)]
    have hb : (0 : ℝ) ≤ 1 / 10 ^ 7 - p + p / 10 ^ 7 := by nlinarith
    nlinarith [mul_nonneg hpa.le hb]
  constructor
  · have := Real.add_one_le_exp (2 * I)
    nlinarith
  · have habs : |2 * I| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith
    have h := Real.abs_exp_sub_one_sub_id_le habs
    rw [abs_le] at h
    have hsq : (2 * I) ^ 2 ≤ 2 * I * (70 / 10 ^ 9) := by nlinarith
    nlinarith [h.2]

/-- A step (mathematics): for `0 ≤ a ≤ p ≤ 33/10⁹`, `−1 < γ₁ ≤ 13/10` and `0 ≤ K ≤ 2.2 × 10⁶`:
`y_m ≥ 1 − 1/10⁷`, `y₀m ≥ 1 − 1/10⁷` and `1 − γ₁p ≥ 1 − 1/10⁷`. -/
lemma rallP_ym {a p g K : ℝ} (ha : 0 ≤ a) (hap : a ≤ p) (hp : p ≤ 33 / 10 ^ 9)
    (hg' : g ≤ 13 / 10) (hK' : K ≤ 2200000) :
    1 - 1 / 10 ^ 7 ≤ rmYm g K a p ∧ 1 - 1 / 10 ^ 7 ≤ rmY0m g a p ∧ 1 - 1 / 10 ^ 7 ≤ 1 - g * p := by
  have hp0 : 0 ≤ p := ha.trans hap
  have hga : g * a ≤ 13 / 10 * a := mul_le_mul_of_nonneg_right hg' ha
  have hgp : g * p ≤ 13 / 10 * p := mul_le_mul_of_nonneg_right hg' hp0
  have ha2 : a ^ 2 ≤ (33 / 10 ^ 9) ^ 2 := by nlinarith
  have hp2 : p ^ 2 ≤ (33 / 10 ^ 9) ^ 2 := by nlinarith
  have hKa : K * a ^ 2 ≤ 2200000 * (33 / 10 ^ 9) ^ 2 :=
    mul_le_mul hK' ha2 (sq_nonneg a) (by norm_num)
  have hKp : K * p ^ 2 ≤ 2200000 * (33 / 10 ^ 9) ^ 2 :=
    mul_le_mul hK' hp2 (sq_nonneg p) (by norm_num)
  refine ⟨?_, ?_, by nlinarith⟩
  · unfold rmYm
    exact le_min (by nlinarith) (by nlinarith)
  · unfold rmY0m
    exact le_min (by nlinarith) (by nlinarith)

/-- A step (mathematics): for `0 ≤ a ≤ p ≤ 33/10⁹`, `K ≥ 0` and `y_m, y₀m ≥ 1 − 1/10⁷`,
`0 ≤ ℓ = K(p³ − a³)/(3y_m y₀m) ≤ Kp²·(2/10⁸)`. -/
lemma rallP_ell {a p K ym y0m : ℝ} (ha : 0 ≤ a) (hap : a ≤ p) (hp : p ≤ 33 / 10 ^ 9)
    (hK : 0 ≤ K) (hym : 1 - 1 / 10 ^ 7 ≤ ym) (hy0m : 1 - 1 / 10 ^ 7 ≤ y0m) :
    0 ≤ K * (p ^ 3 - a ^ 3) / (3 * ym * y0m) ∧
      K * (p ^ 3 - a ^ 3) / (3 * ym * y0m) ≤ K * p ^ 2 * (2 / 10 ^ 8) := by
  have hc7 : (0 : ℝ) < 1 - 1 / 10 ^ 7 := by norm_num
  have hym0 : 0 < ym := lt_of_lt_of_le hc7 hym
  have hy0m0 : 0 < y0m := lt_of_lt_of_le hc7 hy0m
  have hp3 : a ^ 3 ≤ p ^ 3 := pow_le_pow_left₀ ha hap 3
  have hp0 : 0 ≤ p := ha.trans hap
  have hden : 0 < 3 * ym * y0m := by positivity
  constructor
  · exact div_nonneg (mul_nonneg hK (by linarith)) hden.le
  · rw [div_le_iff₀ hden]
    have hyy : (1 - 1 / 10 ^ 7) ^ 2 ≤ ym * y0m := by
      rw [sq]; exact mul_le_mul hym hy0m hc7.le hym0.le
    have hP0 : 0 ≤ K * p ^ 2 := by positivity
    have h1 : K * (p ^ 3 - a ^ 3) ≤ K * p ^ 2 * p := by
      have : 0 ≤ K * a ^ 3 := mul_nonneg hK (pow_nonneg ha 3)
      have e : K * p ^ 2 * p = K * p ^ 3 := by ring
      rw [e, mul_sub]
      linarith
    have h2 : K * p ^ 2 * p ≤ K * p ^ 2 * (33 / 10 ^ 9) := mul_le_mul_of_nonneg_left hp hP0
    have h3 : K * p ^ 2 * (33 / 10 ^ 9) ≤ K * p ^ 2 * (2 / 10 ^ 8 * (3 * (1 - 1 / 10 ^ 7) ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (show (33 / 10 ^ 9 : ℝ) ≤ 2 / 10 ^ 8 * (3 * (1 - 1 / 10 ^ 7) ^ 2) by norm_num) hP0
    have h4 : K * p ^ 2 * (2 / 10 ^ 8 * (3 * (1 - 1 / 10 ^ 7) ^ 2))
        ≤ K * p ^ 2 * (2 / 10 ^ 8 * (3 * (ym * y0m))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyy (by norm_num)) (by norm_num)) hP0
    calc K * (p ^ 3 - a ^ 3) ≤ K * p ^ 2 * (2 / 10 ^ 8 * (3 * (ym * y0m))) := by linarith
      _ = K * p ^ 2 * (2 / 10 ^ 8) * (3 * ym * y0m) := by ring

/-- A step (mathematics): for `−1 < γ₁ ≤ 13/10`, `0 < Ẽ₀(p) ≤ 1 + 1/10⁷` and
`1 − γ₁p ≥ 1 − 1/10⁷`: `0 ≤ E₂ = (2 + γ₁)Ẽ₀(p)/(1 − γ₁p)² ≤ 34/10`. -/
lemma rallP_E2 {g p E0 : ℝ} (hg : -1 < g) (hg' : g ≤ 13 / 10) (hE0 : 0 ≤ E0)
    (hE0hi : E0 ≤ 1 + 1 / 10 ^ 7) (hgp : 1 - 1 / 10 ^ 7 ≤ 1 - g * p) :
    0 ≤ (2 + g) * E0 / (1 - g * p) ^ 2 ∧ (2 + g) * E0 / (1 - g * p) ^ 2 ≤ 34 / 10 := by
  have hc7 : (0 : ℝ) < 1 - 1 / 10 ^ 7 := by norm_num
  have hgp0 : 0 < 1 - g * p := lt_of_lt_of_le hc7 hgp
  constructor
  · exact div_nonneg (mul_nonneg (by linarith) hE0) (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    have h1 : (2 + g) * E0 ≤ 33 / 10 * (1 + 1 / 10 ^ 7) :=
      mul_le_mul (by linarith) hE0hi hE0 (by norm_num)
    have h2 : (1 - 1 / 10 ^ 7) ^ 2 ≤ (1 - g * p) ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hgp hgp hc7.le hgp0.le
    have h3 : (34 / 10 : ℝ) * (1 - 1 / 10 ^ 7) ^ 2 ≤ 34 / 10 * (1 - g * p) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    have h4 : (33 / 10 : ℝ) * (1 + 1 / 10 ^ 7) ≤ 34 / 10 * (1 - 1 / 10 ^ 7) ^ 2 := by norm_num
    linarith

/-- A step (mathematics): for `0 ≤ x ≤ 1`, `x ≤ √x`. -/
lemma rallP_le_sqrt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ Real.sqrt x := by
  rw [Real.le_sqrt h0 h0]
  nlinarith

/-- A step (mathematics): the algebra of `R_M` with its quantities as plain numbers. For
`0 < a < p ≤ 33/10⁹` with `a + p ≤ 5(p − a)`, `0 ≤ K ≤ 2.2 × 10⁶`, and numbers `y_m`, `y₀m`, `Ẽ₀(p)`,
`ℓ`, `e^(2ℓ)`, `E₂` within the bounds named, with `E₁`, `D̄`, `ΔΠ`, `Π₀,lo`, `Π_lo` given by their
formulas: `y_m, y₀m > 0`, `D̄ < E₁`, `Π_lo > 0`, and the bracket of `R_M` times `2π` is at most
`2πKp²(1 + (a + p)/(p − a))(1 + 1/10⁵)`. -/
lemma rallP_core (a p K ym y0m E0 ℓ ex E1 E2 D dPi P0 Pl : ℝ) (ha : 0 < a) (hap : a < p)
    (hp : p ≤ 33 / 10 ^ 9) (hr : a + p ≤ 5 * (p - a)) (hK : 0 ≤ K) (hK' : K ≤ 2200000)
    (hym : 1 - 1 / 10 ^ 7 ≤ ym) (hy0m : 1 - 1 / 10 ^ 7 ≤ y0m)
    (hE0lo : (2 - 2 / 10 ^ 7) * (p - a) ≤ E0 - 1) (hE0hi : E0 ≤ 1 + 1 / 10 ^ 7)
    (hℓ0 : 0 ≤ ℓ) (hℓhi : ℓ ≤ K * p ^ 2 * (2 / 10 ^ 8))
    (hex1 : 1 ≤ ex) (hexhi : ex - 1 ≤ 4 * ℓ)
    (hE20 : 0 ≤ E2) (hE2hi : E2 ≤ 34 / 10)
    (hE1 : E1 = (E0 - 1) / (p - a))
    (hD : D = 2 * E0 * ex * K * p ^ 2 / (ym * y0m) + 2 * E0 * (ex - 1) / y0m)
    (hdPi : dPi = (a + p) * (2 * D / ((p - a) * (E1 - D)) + E2 * D / ((E1 - D) * E1)))
    (hP0 : P0 = 1 - (a + p) * E2 / E1) (hPl : Pl = P0 - dPi) :
    0 < ym ∧ 0 < y0m ∧ D < E1 ∧ 0 < Pl ∧
    2 * π * (K * p ^ 2 / (ym * y0m * Real.sqrt Pl)
      + dPi / (y0m * Real.sqrt Pl * Real.sqrt P0 * (Real.sqrt Pl + Real.sqrt P0)))
      ≤ 2 * π * K * p ^ 2 * (1 + (a + p) / (p - a)) * (1 + 1 / 10 ^ 5) := by
  have hpa : 0 < p - a := by linarith
  have hp0 : 0 < p := ha.trans hap
  have hc7 : (0 : ℝ) < 1 - 1 / 10 ^ 7 := by norm_num
  have hc2 : (0 : ℝ) < 1 - 2 / 10 ^ 7 := by norm_num
  have hym0 : 0 < ym := lt_of_lt_of_le hc7 hym
  have hy0m0 : 0 < y0m := lt_of_lt_of_le hc7 hy0m
  have hE0pos : 0 < E0 := by nlinarith
  have hyy : (1 - 1 / 10 ^ 7) ^ 2 ≤ ym * y0m := by
    rw [sq]; exact mul_le_mul hym hy0m hc7.le hym0.le
  -- `P = K p²` and `r = (a + p)/(p − a)`
  have hr1 : 1 ≤ (a + p) / (p - a) := by rw [le_div_iff₀ hpa]; linarith
  have hr5 : (a + p) / (p - a) ≤ 5 := by rw [div_le_iff₀ hpa]; linarith
  obtain ⟨r, hrdef⟩ : ∃ r, (a + p) / (p - a) = r := ⟨_, rfl⟩
  rw [hrdef] at hr1 hr5 ⊢
  have hP0' : 0 ≤ K * p ^ 2 := by positivity
  have hPhi : K * p ^ 2 ≤ 24 / 10 ^ 10 := by
    have hp2 : p ^ 2 ≤ (33 / 10 ^ 9) ^ 2 := by nlinarith
    have := mul_le_mul hK' hp2 (sq_nonneg p) (by norm_num)
    have h' : (2200000 : ℝ) * (33 / 10 ^ 9) ^ 2 ≤ 24 / 10 ^ 10 := by norm_num
    linarith
  have hD' : D = 2 * E0 * ex * (K * p ^ 2) / (ym * y0m) + 2 * E0 * (ex - 1) / y0m := by
    rw [hD]; ring
  have hgoal : 2 * π * K * p ^ 2 * (1 + r) * (1 + 1 / 10 ^ 5)
      = 2 * π * ((K * p ^ 2) * (1 + r) * (1 + 1 / 10 ^ 5)) := by ring
  rw [hgoal]
  obtain ⟨P, hPdef⟩ : ∃ P, K * p ^ 2 = P := ⟨_, rfl⟩
  rw [hPdef] at hP0' hPhi hℓhi hD' ⊢
  clear hD hgoal
  -- `e^(2ℓ)`
  have hexhi' : ex ≤ 1 + 1 / 10 ^ 9 := by
    have : P * (2 / 10 ^ 8) ≤ 24 / 10 ^ 10 * (2 / 10 ^ 8) := mul_le_mul_of_nonneg_right hPhi (by norm_num)
    have h' : (4 : ℝ) * (24 / 10 ^ 10 * (2 / 10 ^ 8)) ≤ 1 / 10 ^ 9 := by norm_num
    linarith
  -- `D̄`
  have hT1 : 2 * E0 * ex * P / (ym * y0m) ≤ (2 + 8 / 10 ^ 7) * P := by
    rw [div_le_iff₀ (by positivity)]
    have hEx : E0 * ex ≤ (1 + 1 / 10 ^ 7) * (1 + 1 / 10 ^ 9) :=
      mul_le_mul hE0hi hexhi' (by linarith) (by norm_num)
    calc 2 * E0 * ex * P = 2 * (E0 * ex) * P := by ring
      _ ≤ 2 * ((1 + 1 / 10 ^ 7) * (1 + 1 / 10 ^ 9)) * P :=
          mul_le_mul_of_nonneg_right (by linarith) hP0'
      _ ≤ (2 + 8 / 10 ^ 7) * (1 - 1 / 10 ^ 7) ^ 2 * P :=
          mul_le_mul_of_nonneg_right (by norm_num) hP0'
      _ = (2 + 8 / 10 ^ 7) * P * (1 - 1 / 10 ^ 7) ^ 2 := by ring
      _ ≤ (2 + 8 / 10 ^ 7) * P * (ym * y0m) :=
          mul_le_mul_of_nonneg_left hyy (by positivity)
  have hT2 : 2 * E0 * (ex - 1) / y0m ≤ 17 / 10 ^ 8 * P := by
    rw [div_le_iff₀ hy0m0]
    have hx1 : ex - 1 ≤ 4 * (P * (2 / 10 ^ 8)) := by linarith
    calc 2 * E0 * (ex - 1) ≤ 2 * (1 + 1 / 10 ^ 7) * (4 * (P * (2 / 10 ^ 8))) :=
          mul_le_mul (by linarith) hx1 (by linarith) (by norm_num)
      _ = (16 / 10 ^ 8 * (1 + 1 / 10 ^ 7)) * P := by ring
      _ ≤ (17 / 10 ^ 8 * (1 - 1 / 10 ^ 7)) * P := mul_le_mul_of_nonneg_right (by norm_num) hP0'
      _ = 17 / 10 ^ 8 * P * (1 - 1 / 10 ^ 7) := by ring
      _ ≤ 17 / 10 ^ 8 * P * y0m := mul_le_mul_of_nonneg_left hy0m (by positivity)
  have hDhi : D ≤ (2 + 1 / 10 ^ 6) * P := by
    have h' : (2 + 8 / 10 ^ 7) * P + 17 / 10 ^ 8 * P ≤ (2 + 1 / 10 ^ 6) * P := by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) hP0'
    rw [hD']
    linarith
  have hD0 : 0 ≤ D := by
    rw [hD']
    apply add_nonneg
    · exact div_nonneg (mul_nonneg (by positivity) hP0') (by positivity)
    · exact div_nonneg (mul_nonneg (by positivity) (by linarith)) hy0m0.le
  have hDsmall : D ≤ 1 / 10 ^ 7 := by
    have : (2 + 1 / 10 ^ 6) * P ≤ (2 + 1 / 10 ^ 6) * (24 / 10 ^ 10) :=
      mul_le_mul_of_nonneg_left hPhi (by norm_num)
    have h' : (2 + 1 / 10 ^ 6 : ℝ) * (24 / 10 ^ 10) ≤ 1 / 10 ^ 7 := by norm_num
    linarith
  -- `E₁`
  have hE1lo : 2 - 2 / 10 ^ 7 ≤ E1 := by rw [hE1, le_div_iff₀ hpa]; exact hE0lo
  have hE1pos : 0 < E1 := lt_of_lt_of_le (by norm_num) hE1lo
  have hE1D : 2 - 3 / 10 ^ 7 ≤ E1 - D := by linarith
  have hE1Dpos : 0 < E1 - D := lt_of_lt_of_le (by norm_num) hE1D
  have hDE1 : D < E1 := by linarith
  -- `ΔΠ`
  have hap66 : a + p ≤ 66 / 10 ^ 9 := by linarith
  have hdPieq : dPi = r * (2 * D / (E1 - D)) + (a + p) * (E2 * D / ((E1 - D) * E1)) := by
    rw [hdPi, ← hrdef]
    have h1 : p - a ≠ 0 := hpa.ne'
    have h2 : E1 - D ≠ 0 := hE1Dpos.ne'
    field_simp
  have hA1 : 2 * D / (E1 - D) ≤ (2 + 14 / 10 ^ 7) * P := by
    rw [div_le_iff₀ hE1Dpos]
    calc 2 * D ≤ 2 * ((2 + 1 / 10 ^ 6) * P) := by linarith
      _ = (2 * (2 + 1 / 10 ^ 6)) * P := by ring
      _ ≤ ((2 + 14 / 10 ^ 7) * (2 - 3 / 10 ^ 7)) * P :=
          mul_le_mul_of_nonneg_right (by norm_num) hP0'
      _ = (2 + 14 / 10 ^ 7) * P * (2 - 3 / 10 ^ 7) := by ring
      _ ≤ (2 + 14 / 10 ^ 7) * P * (E1 - D) := mul_le_mul_of_nonneg_left hE1D (by positivity)
  have hA2 : E2 * D / ((E1 - D) * E1) ≤ 18 / 10 * P := by
    rw [div_le_iff₀ (by positivity)]
    have hden : (2 - 3 / 10 ^ 7) * (2 - 2 / 10 ^ 7) ≤ (E1 - D) * E1 :=
      mul_le_mul hE1D hE1lo (by norm_num) hE1Dpos.le
    calc E2 * D ≤ 34 / 10 * ((2 + 1 / 10 ^ 6) * P) := mul_le_mul hE2hi hDhi hD0 (by norm_num)
      _ = (34 / 10 * (2 + 1 / 10 ^ 6)) * P := by ring
      _ ≤ (18 / 10 * ((2 - 3 / 10 ^ 7) * (2 - 2 / 10 ^ 7))) * P :=
          mul_le_mul_of_nonneg_right (by norm_num) hP0'
      _ = 18 / 10 * P * ((2 - 3 / 10 ^ 7) * (2 - 2 / 10 ^ 7)) := by ring
      _ ≤ 18 / 10 * P * ((E1 - D) * E1) := mul_le_mul_of_nonneg_left hden (by positivity)
  have hA20 : 0 ≤ E2 * D / ((E1 - D) * E1) := by positivity
  have hA10 : 0 ≤ 2 * D / (E1 - D) := by positivity
  have hr0 : 0 ≤ r := by linarith
  have hrP0 : 0 ≤ r * P := mul_nonneg hr0 hP0'
  have hdPi0 : 0 ≤ dPi := by
    rw [hdPieq]
    exact add_nonneg (mul_nonneg hr0 hA10) (mul_nonneg (by linarith) hA20)
  have hdPihi : dPi ≤ r * P * (2 + 2 / 10 ^ 6) := by
    rw [hdPieq]
    have h1 : r * (2 * D / (E1 - D)) ≤ r * ((2 + 14 / 10 ^ 7) * P) :=
      mul_le_mul_of_nonneg_left hA1 hr0
    have h2 : (a + p) * (E2 * D / ((E1 - D) * E1)) ≤ 66 / 10 ^ 9 * (18 / 10 * P) :=
      mul_le_mul hap66 hA2 hA20 (by norm_num)
    have h3 : 66 / 10 ^ 9 * (18 / 10 * P) ≤ (12 / 10 ^ 8) * P := by
      have := mul_le_mul_of_nonneg_right
        (show (66 / 10 ^ 9 * (18 / 10) : ℝ) ≤ 12 / 10 ^ 8 by norm_num) hP0'
      calc 66 / 10 ^ 9 * (18 / 10 * P) = 66 / 10 ^ 9 * (18 / 10) * P := by ring
        _ ≤ _ := this
    have h4 : (12 / 10 ^ 8) * P ≤ (12 / 10 ^ 8) * (r * P) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc P = 1 * P := by ring
        _ ≤ r * P := mul_le_mul_of_nonneg_right hr1 hP0'
    have h5 : r * ((2 + 14 / 10 ^ 7) * P) + (12 / 10 ^ 8) * (r * P)
        ≤ r * P * (2 + 2 / 10 ^ 6) := by
      have h6 : r * ((2 + 14 / 10 ^ 7) * P) + (12 / 10 ^ 8) * (r * P)
          = r * P * (2 + 14 / 10 ^ 7 + 12 / 10 ^ 8) := by ring
      rw [h6]
      exact mul_le_mul_of_nonneg_left (by norm_num) hrP0
    linarith
  have hrP : r * P ≤ 5 * (24 / 10 ^ 10) := mul_le_mul hr5 hPhi hP0' (by norm_num)
  have hdPismall : dPi ≤ 3 / 10 ^ 8 := by
    have : r * P * (2 + 2 / 10 ^ 6) ≤ 5 * (24 / 10 ^ 10) * (2 + 2 / 10 ^ 6) :=
      mul_le_mul_of_nonneg_right hrP (by norm_num)
    have h' : (5 * (24 / 10 ^ 10) * (2 + 2 / 10 ^ 6) : ℝ) ≤ 3 / 10 ^ 8 := by norm_num
    linarith
  -- `Π₀,lo`, `Π_lo`
  have hq0 : 0 ≤ (a + p) * E2 / E1 := div_nonneg (mul_nonneg (by linarith) hE20) hE1pos.le
  have hqhi : (a + p) * E2 / E1 ≤ 12 / 10 ^ 8 := by
    rw [div_le_iff₀ hE1pos]
    have h1 : (a + p) * E2 ≤ 66 / 10 ^ 9 * (34 / 10) := mul_le_mul hap66 hE2hi hE20 (by norm_num)
    have h2 : (12 / 10 ^ 8 : ℝ) * (2 - 2 / 10 ^ 7) ≤ 12 / 10 ^ 8 * E1 :=
      mul_le_mul_of_nonneg_left hE1lo (by norm_num)
    have h3 : (66 / 10 ^ 9 * (34 / 10) : ℝ) ≤ 12 / 10 ^ 8 * (2 - 2 / 10 ^ 7) := by norm_num
    linarith
  have hP0lo : 1 - 2 / 10 ^ 7 ≤ P0 := by rw [hP0]; linarith
  have hP0le : P0 ≤ 1 := by rw [hP0]; linarith
  have hPllo : 1 - 2 / 10 ^ 7 ≤ Pl := by rw [hPl]; linarith
  have hPlle : Pl ≤ 1 := by rw [hPl]; linarith
  have hPlpos : 0 < Pl := lt_of_lt_of_le hc2 hPllo
  have hP0pos : 0 < P0 := lt_of_lt_of_le hc2 hP0lo
  -- square roots
  have hsl : 1 - 2 / 10 ^ 7 ≤ Real.sqrt Pl := hPllo.trans (rallP_le_sqrt hPlpos.le hPlle)
  have hs0 : 1 - 2 / 10 ^ 7 ≤ Real.sqrt P0 := hP0lo.trans (rallP_le_sqrt hP0pos.le hP0le)
  have hslpos : 0 < Real.sqrt Pl := lt_of_lt_of_le hc2 hsl
  have hs0pos : 0 < Real.sqrt P0 := lt_of_lt_of_le hc2 hs0
  refine ⟨hym0, hy0m0, hDE1, hPlpos, ?_⟩
  -- the two terms of `R_M`
  have hB1 : P / (ym * y0m * Real.sqrt Pl) ≤ (1 + 5 / 10 ^ 7) * P := by
    rw [div_le_iff₀ (by positivity)]
    have hden : (1 - 1 / 10 ^ 7) ^ 2 * (1 - 2 / 10 ^ 7) ≤ ym * y0m * Real.sqrt Pl :=
      mul_le_mul hyy hsl hc2.le (by positivity)
    calc P = 1 * P := by ring
      _ ≤ ((1 + 5 / 10 ^ 7) * ((1 - 1 / 10 ^ 7) ^ 2 * (1 - 2 / 10 ^ 7))) * P :=
          mul_le_mul_of_nonneg_right (by norm_num) hP0'
      _ = (1 + 5 / 10 ^ 7) * P * ((1 - 1 / 10 ^ 7) ^ 2 * (1 - 2 / 10 ^ 7)) := by ring
      _ ≤ (1 + 5 / 10 ^ 7) * P * (ym * y0m * Real.sqrt Pl) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
  have hB2 : dPi / (y0m * Real.sqrt Pl * Real.sqrt P0 * (Real.sqrt Pl + Real.sqrt P0))
      ≤ r * P * (1 + 3 / 10 ^ 6) := by
    rw [div_le_iff₀ (by positivity)]
    have hd1 : (1 - 1 / 10 ^ 7) * (1 - 2 / 10 ^ 7) ≤ y0m * Real.sqrt Pl :=
      mul_le_mul hy0m hsl hc2.le hy0m0.le
    have hd2 : (1 - 1 / 10 ^ 7) * (1 - 2 / 10 ^ 7) * (1 - 2 / 10 ^ 7)
        ≤ y0m * Real.sqrt Pl * Real.sqrt P0 :=
      mul_le_mul hd1 hs0 hc2.le (by positivity)
    have hd3 : (1 - 1 / 10 ^ 7) * (1 - 2 / 10 ^ 7) * (1 - 2 / 10 ^ 7) * (2 * (1 - 2 / 10 ^ 7))
        ≤ y0m * Real.sqrt Pl * Real.sqrt P0 * (Real.sqrt Pl + Real.sqrt P0) :=
      mul_le_mul hd2 (by linarith) (by norm_num) (by positivity)
    calc dPi ≤ r * P * (2 + 2 / 10 ^ 6) := hdPihi
      _ ≤ r * P * ((1 + 3 / 10 ^ 6) *
            ((1 - 1 / 10 ^ 7) * (1 - 2 / 10 ^ 7) * (1 - 2 / 10 ^ 7) * (2 * (1 - 2 / 10 ^ 7)))) :=
          mul_le_mul_of_nonneg_left (by norm_num) hrP0
      _ = r * P * (1 + 3 / 10 ^ 6) *
            ((1 - 1 / 10 ^ 7) * (1 - 2 / 10 ^ 7) * (1 - 2 / 10 ^ 7) * (2 * (1 - 2 / 10 ^ 7))) := by
          ring
      _ ≤ r * P * (1 + 3 / 10 ^ 6) *
            (y0m * Real.sqrt Pl * Real.sqrt P0 * (Real.sqrt Pl + Real.sqrt P0)) :=
          mul_le_mul_of_nonneg_left hd3 (by positivity)
  have hsum : P / (ym * y0m * Real.sqrt Pl)
      + dPi / (y0m * Real.sqrt Pl * Real.sqrt P0 * (Real.sqrt Pl + Real.sqrt P0))
      ≤ P * (1 + r) * (1 + 1 / 10 ^ 5) := by
    have h1 : (1 + 5 / 10 ^ 7) * P ≤ (1 + 1 / 10 ^ 5) * P :=
      mul_le_mul_of_nonneg_right (by norm_num) hP0'
    have h2 : r * P * (1 + 3 / 10 ^ 6) ≤ r * P * (1 + 1 / 10 ^ 5) :=
      mul_le_mul_of_nonneg_left (by norm_num) hrP0
    have h3 : (1 + 1 / 10 ^ 5) * P + r * P * (1 + 1 / 10 ^ 5) = P * (1 + r) * (1 + 1 / 10 ^ 5) := by
      ring
    linarith
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- A step (mathematics): the four positivity conditions of `orbit_turn_remainder_bound` and
`R_M ≤ 2πKp²(1 + (a + p)/(p − a))(1 + 1/10⁵)`, for every `0 < a < p ≤ 33/10⁹` with
`a + p ≤ 5(p − a)`, every `−1 < γ₁ ≤ 13/10` and every `0 ≤ K ≤ 2.2 × 10⁶`. -/
lemma rallP_bound (a p g K : ℝ) (ha : 0 < a) (hap : a < p) (hp : p ≤ 33 / 10 ^ 9)
    (hr : a + p ≤ 5 * (p - a)) (hg : -1 < g) (hg' : g ≤ 13 / 10) (hK : 0 ≤ K)
    (hK' : K ≤ 2200000) :
    0 < rmYm g K a p ∧ 0 < rmY0m g a p ∧ rmDbar g K a p < rmE1 g a p ∧ 0 < rmPilo g K a p ∧
    remainderRM g K a p ≤ 2 * π * K * p ^ 2 * (1 + (a + p) / (p - a)) * (1 + 1 / 10 ^ 5) := by
  obtain ⟨hym, hy0m, hgp⟩ := rallP_ym ha.le hap.le hp hg' hK'
  obtain ⟨hE0lo, hE0hi⟩ := rallP_E0p_bounds ha.le hap hp hg hg'
  have hE0nn : 0 ≤ rmE0p g a p := le_of_lt (Real.exp_pos _)
  obtain ⟨hℓ0, hℓhi⟩ := rallP_ell ha.le hap.le hp hK hym hy0m
  obtain ⟨hE20, hE2hi⟩ := rallP_E2 hg hg' hE0nn hE0hi hgp
  have hℓ0' : 0 ≤ rmEll g K a p := hℓ0
  have hex1 : 1 ≤ Real.exp (2 * rmEll g K a p) := Real.one_le_exp (by linarith)
  have hℓsmall : rmEll g K a p ≤ 1 / 10 ^ 10 := by
    have hP : K * p ^ 2 ≤ 2200000 * (33 / 10 ^ 9) ^ 2 := by
      have hp2 : p ^ 2 ≤ (33 / 10 ^ 9) ^ 2 := by nlinarith
      exact mul_le_mul hK' hp2 (sq_nonneg p) (by norm_num)
    have h' : K * p ^ 2 * (2 / 10 ^ 8) ≤ 2200000 * (33 / 10 ^ 9) ^ 2 * (2 / 10 ^ 8) :=
      mul_le_mul_of_nonneg_right hP (by norm_num)
    have h'' : (2200000 : ℝ) * (33 / 10 ^ 9) ^ 2 * (2 / 10 ^ 8) ≤ 1 / 10 ^ 10 := by norm_num
    have hl : rmEll g K a p ≤ K * p ^ 2 * (2 / 10 ^ 8) := hℓhi
    linarith
  have hexhi : Real.exp (2 * rmEll g K a p) - 1 ≤ 4 * rmEll g K a p := by
    have habs : |2 * rmEll g K a p| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have h := Real.abs_exp_sub_one_sub_id_le habs
    rw [abs_le] at h
    have hsq : (2 * rmEll g K a p) ^ 2 ≤ 2 * rmEll g K a p := by nlinarith
    linarith [h.2]
  have key := rallP_core a p K (rmYm g K a p) (rmY0m g a p) (rmE0p g a p) (rmEll g K a p)
    (Real.exp (2 * rmEll g K a p)) (rmE1 g a p) (rmE2 g a p) (rmDbar g K a p) (rmDPi g K a p)
    (rmPi0lo g a p) (rmPilo g K a p) ha hap hp hr hK hK' hym hy0m hE0lo hE0hi hℓ0' hℓhi hex1
    hexhi hE20 hE2hi rfl rfl rfl rfl rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := key
  exact ⟨h1, h2, h3, h4, h5⟩

/-- A step (arithmetic of the case's data): for every `C > 0` with `1476.625 ≤ G𝓜/C² ≤ 1476.6251`
(in m), every `−1 < γ₁ ≤ 13/10` and every `0 ≤ K ≤ 2.2 × 10⁶`, Mercury's `u_a`, `u_p` meet the four
positivity conditions of `orbit_turn_remainder_bound`, and `R_M` per century is at most
`1296000·(36525/87.969)·K·p_hi²·(1 + 1/e)(1 + 1/10⁵)`, `p_hi = 1476.6251/(a(1 − e))`. -/
lemma rall_mercury_remainder (C : ℝ) (hC : 0 < C)
    (hm : 1476625 / 1000 ≤ rallM C ∧ rallM C ≤ 14766251 / 10000)
    (g K : ℝ) (hg : -1 < g) (hg' : g ≤ 13 / 10) (hK : 0 ≤ K) (hK' : K ≤ 2200000) :
    0 < rallUa C ∧ rallUa C < rallUp C ∧
    0 < rmYm g K (rallUa C) (rallUp C) ∧ 0 < rmY0m g (rallUa C) (rallUp C) ∧
    rmDbar g K (rallUa C) (rallUp C) < rmE1 g (rallUa C) (rallUp C) ∧
    0 < rmPilo g K (rallUa C) (rallUp C) ∧
    rallCentury (remainderRM g K (rallUa C) (rallUp C)) ≤
      1296000 * (36525 / (87969 / 1000)) * K * (14766251 / 10000 / (rallA * (1 - rallE))) ^ 2
        * (1 + 1 / rallE) * (1 + 1 / 10 ^ 5) := by
  clear hC
  obtain ⟨hm1, hm2⟩ := hm
  have hA : rallA = 38709927 / 10 ^ 8 * 149597870700 := rfl
  have hE : rallE = 20563593 / 10 ^ 8 := rfl
  have hE0 : 0 < rallE := by rw [hE]; norm_num
  have hE1 : 0 < 1 - rallE := by rw [hE]; norm_num
  have hAm : 0 < rallA * (1 - rallE) := by rw [hA, hE]; norm_num
  have hAp : 0 < rallA * (1 + rallE) := by rw [hA, hE]; norm_num
  have hAlt : rallA * (1 - rallE) < rallA * (1 + rallE) := by rw [hA, hE]; norm_num
  have hm0 : 0 < rallM C := lt_of_lt_of_le (by norm_num) hm1
  have hua : rallUa C = rallM C / (rallA * (1 + rallE)) := rfl
  have hup : rallUp C = rallM C / (rallA * (1 - rallE)) := rfl
  have ha : 0 < rallUa C := by rw [hua]; exact div_pos hm0 hAp
  have hap : rallUa C < rallUp C := by
    rw [hua, hup]; exact div_lt_div_of_pos_left hm0 hAm hAlt
  have hphi : rallUp C ≤ 14766251 / 10000 / (rallA * (1 - rallE)) := by
    rw [hup]; exact div_le_div_of_nonneg_right hm2 hAm.le
  have hp : rallUp C ≤ 33 / 10 ^ 9 := by
    refine hphi.trans ?_
    rw [hA, hE]; norm_num
  have hkey : rallUa C = rallUp C * ((1 - rallE) / (1 + rallE)) := by
    rw [hua, hup]
    have h1 : (1 + rallE) ≠ 0 := by linarith
    have h2 : rallA ≠ 0 := by rw [hA]; norm_num
    field_simp
  have hq0 : 0 ≤ (1 - rallE) / (1 + rallE) := div_nonneg hE1.le (by linarith)
  have hq : (1 - rallE) / (1 + rallE) ≤ 2 / 3 := by rw [hE]; norm_num
  have hp0 : 0 < rallUp C := ha.trans hap
  have hr : rallUa C + rallUp C ≤ 5 * (rallUp C - rallUa C) := by
    rw [hkey]; nlinarith [mul_le_mul_of_nonneg_left hq hp0.le]
  have hratio : (rallUa C + rallUp C) / (rallUp C - rallUa C) = 1 / rallE := by
    rw [div_eq_div_iff (by linarith) hE0.ne', hkey]
    have h1 : (1 + rallE) ≠ 0 := by linarith
    field_simp
    ring
  obtain ⟨h1, h2, h3, h4, h5⟩ := rallP_bound (rallUa C) (rallUp C) g K ha hap hp hr hg hg' hK hK'
  refine ⟨ha, hap, h1, h2, h3, h4, ?_⟩
  rw [hratio] at h5
  have hN : (0 : ℝ) ≤ 36525 / (87969 / 1000) * (648000 / π) := by positivity
  have hfac : 0 ≤ 1 + 1 / rallE := by
    have := one_div_pos.mpr hE0
    linarith
  unfold rallCentury
  calc remainderRM g K (rallUa C) (rallUp C) * (36525 / (87969 / 1000)) * (648000 / π)
      = remainderRM g K (rallUa C) (rallUp C) * (36525 / (87969 / 1000) * (648000 / π)) := by ring
    _ ≤ 2 * π * K * rallUp C ^ 2 * (1 + 1 / rallE) * (1 + 1 / 10 ^ 5)
          * (36525 / (87969 / 1000) * (648000 / π)) := mul_le_mul_of_nonneg_right h5 hN
    _ = 1296000 * (36525 / (87969 / 1000)) * K * rallUp C ^ 2 * (1 + 1 / rallE)
          * (1 + 1 / 10 ^ 5) := by
        field_simp
        ring
    _ ≤ 1296000 * (36525 / (87969 / 1000)) * K * (14766251 / 10000 / (rallA * (1 - rallE))) ^ 2
          * (1 + 1 / rallE) * (1 + 1 / 10 ^ 5) := by
        have hsq : rallUp C ^ 2 ≤ (14766251 / 10000 / (rallA * (1 - rallE))) ^ 2 :=
          pow_le_pow_left₀ hp0.le hphi 2
        have hc : 0 ≤ 1296000 * (36525 / (87969 / 1000)) * K := by positivity
        have := mul_le_mul_of_nonneg_left hsq hc
        have := mul_le_mul_of_nonneg_right this hfac
        exact mul_le_mul_of_nonneg_right this (by norm_num)

end IP

section IR

open Real MeasureTheory Set Filter Topology
open Proofs.General.RulersAll



/-- A step (arithmetic of the case): the bound that `rall_mercury_remainder` gives, as a constant
times `K`. -/
noncomputable def rallR_bound (K : ℝ) : ℝ :=
  1296000 * (36525 / (87969 / 1000)) * K * (14766251 / 10000 / (rallA * (1 - rallE))) ^ 2
    * (1 + 1 / rallE) * (1 + 1 / 10 ^ 5)

/-- A step (arithmetic of the case): the bound grows with `K`. -/
lemma rallR_bound_mono {K KL : ℝ} (h : K ≤ KL) : rallR_bound K ≤ rallR_bound KL := by
  unfold rallR_bound
  have hc : 0 ≤ 1296000 * (36525 / (87969 / 1000) : ℝ) *
      (14766251 / 10000 / (rallA * (1 - rallE))) ^ 2 * (1 + 1 / rallE) * (1 + 1 / 10 ^ 5) := by
    unfold rallA rallE
    positivity
  nlinarith

/-- A step (arithmetic of the case): from the bound `|Θ − Θ₀| ≤ R_M` at Mercury's turning points
(what `orbit_turn_remainder_bound` gives) and the bound of `R_M` per century
(`rall_mercury_remainder`), Mercury's turn per century with the rulers `1 − γ₁u + u²k(u)` is at most
the family member's plus the bound at `K_L ≥ K`. -/
lemma rallR_mercury (C g K KL : ℝ) (k : ℝ → ℝ) (hKL : K ≤ KL)
    (hb : |orbitTurn (rulersY g k) (orbitE (rulersY g k) (rallUa C)) (rallUa C) (rallUp C)
        - orbitTurn (fun u => 1 - g * u) (orbitE (fun u => 1 - g * u) (rallUa C)) (rallUa C)
          (rallUp C)| ≤ remainderRM g K (rallUa C) (rallUp C))
    (hRM : rallCentury (remainderRM g K (rallUa C) (rallUp C)) ≤ rallR_bound K) :
    rallMercury C g k ≤ rallFamily C g + rallR_bound KL := by
  have h2 := (abs_le.1 hb).2
  have hc : 0 < (36525 / (87969 / 1000) : ℝ) * (648000 / π) := by positivity
  have h1 : rallMercury C g k - rallFamily C g =
      (orbitTurn (rulersY g k) (orbitE (rulersY g k) (rallUa C)) (rallUa C) (rallUp C)
        - orbitTurn (fun u => 1 - g * u) (orbitE (fun u => 1 - g * u) (rallUa C)) (rallUa C)
          (rallUp C)) * ((36525 / (87969 / 1000)) * (648000 / π)) := by
    unfold rallMercury rallFamily rallCentury
    ring
  have h3 : rallCentury (remainderRM g K (rallUa C) (rallUp C)) =
      remainderRM g K (rallUa C) (rallUp C) * ((36525 / (87969 / 1000)) * (648000 / π)) := by
    unfold rallCentury
    ring
  have h4 : rallMercury C g k - rallFamily C g ≤ rallCentury (remainderRM g K (rallUa C) (rallUp C)) := by
    rw [h1, h3]
    exact mul_le_mul_of_nonneg_right h2 hc.le
  have h6 := rallR_bound_mono hKL
  linarith

/-- A step (arithmetic of the case): Mercury's miss is at least `n` when its turn per century is at
most `42.9799″ − n·0.0015″`. -/
lemma rallR_mercury_miss {x n : ℝ} (h : x + n * (15 / 10000) ≤ 429799 / 10000) :
    n ≤ rallMercuryMiss x := by
  unfold rallMercuryMiss
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 15 / 10000)]
  have : 429799 / 10000 - x ≤ |x - 429799 / 10000| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

/-- A step (arithmetic of the case): Cassini's miss is at least `n` when `γ_P` lies at least
`n·2.3 × 10⁻⁵` above `1 + 2.1 × 10⁻⁵`. -/
lemma rallR_cassini_miss_low {γP n : ℝ} (h : 1 + 21 / 10 ^ 6 + n * (23 / 10 ^ 6) ≤ γP) :
    n ≤ rallCassiniMiss γP := by
  unfold rallCassiniMiss
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 23 / 10 ^ 6)]
  have := le_abs_self (γP - (1 + 21 / 10 ^ 6))
  linarith

/-- A step (arithmetic of the case): Cassini's miss is at least `n` when `γ_P` lies at least
`n·2.3 × 10⁻⁵` below `1 + 2.1 × 10⁻⁵`. -/
lemma rallR_cassini_miss_high {γP n : ℝ} (h : γP + n * (23 / 10 ^ 6) ≤ 1 + 21 / 10 ^ 6) :
    n ≤ rallCassiniMiss γP := by
  unfold rallCassiniMiss
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 23 / 10 ^ 6)]
  have := neg_abs_le (γP - (1 + 21 / 10 ^ 6))
  linarith

/-- A step (mathematics): `β = u₀·e^(−Λ(u₀)) > 0` for `u₀ > 0`. -/
lemma rallR_beta_pos (g : ℝ) (k : ℝ → ℝ) {u0 : ℝ} (hu0 : 0 < u0) :
    0 < u0 * exp (-lam (rulersY g k) u0) := mul_pos hu0 (exp_pos _)

/-- A step (arithmetic of the case): a bound `2∫ … ≤ 2β·X` on the turn of the ray (what
`light_turn_bound_slope_le_minus_one` gives, with `X = (K u*/(1 − K u*²))·e^(u*/(1 − K u*²))`) is the
bound `c ≤ X` on its local coefficient `c = δ/(2β)`. -/
lemma rallR_coeff_le (g K us u0 : ℝ) (k : ℝ → ℝ) (U : ℝ → ℝ) (hu0 : 0 < u0)
    (hb : 2 * ∫ θ in (0 : ℝ)..(π / 2),
        (1 / (rulersY g k (U (u0 * exp (-lam (rulersY g k) u0) * sin θ))
          - U (u0 * exp (-lam (rulersY g k) u0) * sin θ)) - 1) ≤
      2 * (u0 * exp (-lam (rulersY g k) u0)) * (K * us / (1 - K * us ^ 2))
        * exp (us / (1 - K * us ^ 2))) :
    rallRayCoeff g k u0 U ≤ K * us / (1 - K * us ^ 2) * exp (us / (1 - K * us ^ 2)) := by
  have hβ := rallR_beta_pos g k hu0
  unfold rallRayCoeff
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- A step (arithmetic of the case): a bound `2β·min(1 + γ₁, q₋(u*)) ≤ 2∫ …` on the turn of the ray
(what `light_turn_enclosure` gives) is the bound `min(1 + γ₁, q₋(u*)) ≤ c` on its local coefficient. -/
lemma rallR_coeff_ge (g K us u0 : ℝ) (k : ℝ → ℝ) (U : ℝ → ℝ) (hu0 : 0 < u0)
    (hb : 2 * (u0 * exp (-lam (rulersY g k) u0)) * min (1 + g) (qMinus g K us) ≤
        2 * ∫ θ in (0 : ℝ)..(π / 2),
          (1 / (rulersY g k (U (u0 * exp (-lam (rulersY g k) u0) * sin θ))
            - U (u0 * exp (-lam (rulersY g k) u0) * sin θ)) - 1)) :
    min (1 + g) (qMinus g K us) ≤ rallRayCoeff g k u0 U := by
  have hβ := rallR_beta_pos g k hu0
  unfold rallRayCoeff
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- A step (arithmetic of the case): a bound `2∫ … ≤ 2β·(2 + Δ_var(u*))` on the variable's turn of the
ray (what `light_turn_enclosure_variable` gives) is the bound `c_var ≤ 2 + Δ_var(u*)`. -/
lemma rallR_coeffVar_le (us u0 : ℝ) (V : ℝ → ℝ) (hu0 : 0 < u0) (hu02 : u0 < 1 / 2)
    (hb : 2 * ∫ θ in (0 : ℝ)..(π / 2),
          (sqrt (1 - 2 * V (u0 * sqrt (1 - 2 * u0) * sin θ))
            / (1 - 3 * V (u0 * sqrt (1 - 2 * u0) * sin θ)) - 1) ≤
        2 * (u0 * sqrt (1 - 2 * u0)) * (2 + deltaVar us)) :
    rallRayCoeffVar u0 V ≤ 2 + deltaVar us := by
  have hs : 0 < sqrt (1 - 2 * u0) := Real.sqrt_pos.2 (by linarith)
  have hβ : 0 < u0 * sqrt (1 - 2 * u0) := mul_pos hu0 hs
  unfold rallRayCoeffVar
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- A step (arithmetic of the case): `K·u* < 1` for `K ≤ 225000`, from the bound of `u*`. -/
lemma rallR_Kus_lt (C : ℝ) (hC : 0 < C)
    (hm : 1476625 / 1000 ≤ rallM C ∧ rallM C ≤ 14766251 / 10000) {K : ℝ}
    (hK' : K ≤ 225000) : K * rallUs C < 1 := by
  obtain ⟨hus0, -, -, -, husHi⟩ := rall_rays_facts C hC hm
  have hB : (14766251 / 10000 / rallBmin : ℝ) * 225000 < 1 := by
    unfold rallBmin
    norm_num
  have h1 : K * rallUs C ≤ 225000 * rallUs C := mul_le_mul_of_nonneg_right hK' hus0.le
  have h2 : 225000 * rallUs C ≤ 225000 * (14766251 / 10000 / rallBmin) :=
    mul_le_mul_of_nonneg_left husHi (by norm_num)
  linarith

/-- Instance of `orbit_turn_remainder_bound`, `light_turn_enclosure`, `light_turn_enclosure_variable`, `light_turn_bound_slope_le_minus_one` and `light_time_coefficient_every_rulers` (`Proofs/General/RulersAll.lean`).
Mercury's turn and Cassini's light against the one fixed number held in every observer's law, for
every rulers whose second coefficient is bounded (`doc9\derive\RULERS_ALL.md` section 5 and I1 of its
section 8; `reviews\CHECK-RALL.md` section 8, I12.3; Document 12, 3.5 (iv′)).

The case's data, every printed digit as an exact rational (the definitions above): the Sun's `G𝓜`
(V4; OBSERVED through an ephemeris, IMPORT of its dynamics); the au (V5, DEFINITION); Mercury's `a`
and `e` (V9; OBSERVED through an ephemeris, IMPORT of its dynamics), its turning points read as the
area radii `a(1 ∓ e)`
(P12, HYPOTHESIS: Mercury a probe about the Sun alone, round and still); the sidereal period 87.969 d
and the Julian century (V10; P14, DEFINITION); Mercury's 42.9799″ per century with 0.0015″ (V11; P13,
IMPORT, comparison side, OBSERVED through it); Cassini's `γ_P − 1 = (2.1 ± 2.3) × 10⁻⁵` (V12); the
closest approach of the Cassini rays as the source prints it, `b_min = 1.6 R_S` for the conjunction,
which bounds every ray of the analysis (`reviews\BMIN-2.md`), with `R_S` the photospheric radius
695 658 km (V3). Two readings enter with it, each a HYPOTHESIS (`reviews\CHECK-RALL.md` 2.2 and Q11):
the printed `b` is read as the area radius of each ray's closest approach (`RallRay` asks
`u₀ ≤ u* = G𝓜/(C² b_min)`; the impact parameter `C·J/E` and that area radius differ by a share of
order `u*`, which the nominal data do not cover), and `R_S`, for which the source prints no value, is
read as V3's photospheric radius. `C` is named and its value is not printed: it enters through `hm`,
`1476.625 m ≤ G𝓜/C² ≤ 1476.6251 m`, which the value fixed by the definition of the metre meets
(`G𝓜/C² = 1476.6250385152124531 m`, `RULERS_ALL.md` section 5), and through the four NUMERICAL
hypotheses below, whose `T` are the family's turn at that value of `G𝓜/C²`: they are met by the `C`
of the metre, not by every `C` that `hm` allows (at `G𝓜/C² = 1476.6251 m` the family's turn at each
`g_c` is above its `T` by 1.49 × 10⁻⁶″ to 1.76 × 10⁻⁶″ per century; `reviews\REV-16.md`, part MC2).

The case's quantities are DEFINITIONS that read the integrals of the general file as the case's
observables, through P-paths (`RULERS_ALL.md` section 1; the page's 7.1, items 1 to 3: DERIVED on
`free_path` and `light_path` with the hint R, `path_constant_of_symmetry` and
`free_amount_constant_from_conservation`; a physics proof with no Lean of its own, as the module text
of `Proofs/General/RulersAll.lean` says): `rallMercury` and `rallFamily` as Mercury's turn per
revolution, with `Ẽ` normalized at `u_a` (it is the turn with `E = 1/f² = e^(2Λ)` by
`orbit_turn_rulers_on_orbit` (b), L3 (ii), R2 (ii), for every rulers with `1/Y` integrable on
`(0, u_a)`, which `f = e^(−Λ)` asks there; that theorem is not applied in the proof, the
definition takes the normalized form); `rallRayCoeff` and `rallRayCoeffVar` as a ray's local
coefficient `δ/(2β)`, in the form of `light_turn_representation` (L2 (i)), which reads that integral
as the ray's turn where `Y` is continuous on `(0, u₀]`, as the class of the paths, `free_path`,
asks (for a `k` that is only measurable the entries hold for the integrals as defined);
`RallReadingA` as the light
time's coefficient, in the form of the limit of `(e^Λ/Y − 1)/u` as `u → 0⁺` that L1 (i) is about
(R1, steps 1, 2 and 4). The one fixed number held in every observer's law (Einstein's object (2):
IMPORT, comparison side, the premise under test; P3) enters each of them through `f = e^(−Λ)`. No
physical step is proved here.

Named hypotheses, with their labels:
* `hΘb1`, `hΘb2`, `hΘa1`, `hΘa2`: the family member's turn per century (`k = 0`, `Y₀ = 1 − γ₁u`) is at
  most `T` for every slope `γ₁ ∈ (−1, g_c]`, at four pairs `(g_c, T)`. NUMERICAL: each `T` is the
  family's turn at `g_c` evaluated by `scratch_w4\rall\inst_numbers.py` (the definitions of
  CHECK-RALL's `cra1_numbers.py`, mpmath at 60 digits, the midpoint sum of a periodic analytic
  integrand) at the `C` of the metre, rounded up at 30 significant digits. Outside Lean both parts are
  certified (`reviews\REV-16.md`, part MC2): the turn increases with `γ₁` at every `γ₁ ∈ [−1, 13/10]`
  and every `C` that `hm` allows, since the integrand rises with `γ₁` at every `χ` (a proof on paper;
  the grid checks were CHECK-RALL C-3's `cra4_range.py` and a 41-point grid in `inst_numbers.py`); and
  at the `C` of the metre the turn at `g_c` is below each `T` by 6.4 × 10⁻³⁰″ to 9.9 × 10⁻²⁹″ per
  century (interval arithmetic at 130 digits and the bound of Trefethen and Weideman on the midpoint
  sum of a periodic integrand analytic in a strip, `reviews\rev16_scratch\R16MC2_enclose.py`).
  Neither is in Lean: a certified quadrature is not in Mathlib or in the Lean of this project, and the
  statement is weaker than its derivation by exactly these four hypotheses.
* `RallReadingB` (first conjunct): the reading R-b of Cassini, P10 (HYPOTHESIS, IMPORT of the source's
  analysis): `γ_P` is a positive-weight average, over the rays used, of each ray's `c − 1` less the
  comparison side's own part, which lies between `0` and the variable's `c_var − 2`; such an average
  lies between its least and its greatest term, which is what `RallReadingB` asks. The two ends of the
  link are treated as the source treats them (P11, HYPOTHESIS).
* `RallReadingA` (second conjunct): the reading R-a, P9 (IMPORT, the comparison side's
  parametrization): `1 + γ_P` is the light time's coefficient.
* The class of the rulers: R-b, `k` measurable with `|k| ≤ K` on `(0, u*]` and
  `|γ₁|u* + Ku*² + u* < 1` (the class 𝒴(γ₁, K, u*), `u* = G𝓜/(C² b_min)`); R-a, `k` measurable with
  `|k| ≤ K` across Mercury's orbit, `Y ≥ y > 0` near infinite distance and `u·k(u) → 0` there (the
  bound `Y ≥ y > 0` on some `(0, u₀]` follows from `u·k(u) → 0`, since then `Y → 1`; it is asked
  because L1 states it so).

Hypotheses of the general theorems discharged by arithmetic of the case's data (`rall_mercury_remainder`,
`rall_rays_facts`, `rall_deltaVar_le`, `rall_cassini_lower`, `rall_slope_number`, `rallR_Kus_lt`): the four positivity
conditions of `orbit_turn_remainder_bound` at Mercury's `u_a`, `u_p` for every `γ₁ ∈ (−1, 13/10]` and
`K ≤ 2.2 × 10⁶`, with `R_M` per century at most `1296000·(36525/87.969)·K·p²·(1 + 1/e)·(1 + 10⁻⁵)`;
`1 + γ₁ > K u*` and `1 − (1 + γ₁)u* − Ku*² > 0` of `light_turn_enclosure`; `u* < 1/3` of
`light_turn_enclosure_variable`; `Ku*² < 1` of `light_turn_bound_slope_le_minus_one`; Mercury's orbit
inside `(0, u*]`.

Conclusion. R-b (Cassini read at its rays, closest approach 1.6 R_S): for every slope `γ₁` and every
rulers of the class, the larger of Mercury's miss and Cassini's miss is at least 3591 standard
uncertainties when `K ≤ 20.4`, and at least 5 when `K ≤ 2.25 × 10⁵`. R-a (Cassini read as the light
time's coefficient): at least 3591 when `K ≤ 227`, at least 5 when `K ≤ 2.20 × 10⁶`, with `k` bounded
across Mercury's orbit only. The proof: for `γ₁ ≤ −1` Cassini's miss (R-b:
`light_turn_bound_slope_le_minus_one`; R-a: `γ_P = γ₁` by `light_time_coefficient_every_rulers`); for
`−1 < γ₁ ≤ g_c` Mercury's (`orbit_turn_remainder_bound` and `hΘ`); for `γ₁ ≥ g_c` Cassini's (R-b:
`light_turn_enclosure` and `light_turn_enclosure_variable`; R-a: `γ_P = γ₁`).

Where this says less than its derivation (CHECK-RALL section 3): each `K` is the derivation's threshold
rounded down to three significant digits, as the page displays it (20.474659…, 2.2518679 × 10⁵,
227.779…, 2.2001504 × 10⁶); the nominal data only (the entries at the printed uncertainties and
half-units, 13.2, 2.18 × 10⁵, 161 and 2.20 × 10⁶, and the photosphere's 12.2 and 1.46 × 10⁵ are not
stated here); and the four NUMERICAL hypotheses above. Which of Einstein's objects it tests: object
(2), his one number fixed at infinite distance held in the law of every observer on a platform about
the Sun, with the clock step and the free paths. The premise of general relativity it touches, as a
premise: that one number is the amount of energy in every observer's law. There is no difference between inside and outside L (no hypothesis here singles out a region). A SPECIFIC case (one round
still arrangement; the derivation's worked example W = 1, "Mercury's orbit and the grazing light",
for the author's yes by name). -/
theorem mercury_cassini_every_bounded_rulers (C : ℝ) (hC : 0 < C)
    (hm : 1476625 / 1000 ≤ rallM C ∧ rallM C ≤ 14766251 / 10000)
    (hΘb1 : ∀ g ∈ Ioc (-1) (108264528669595650491 / 10 ^ 20),
      rallFamily C g ≤ 375933319003860761908436051301 / 10 ^ 28)
    (hΘb2 : ∀ g ∈ Ioc (-1) (1298704007814641556544 / 10 ^ 21),
      rallFamily C g ≤ 422365105268348649335303518259 / 10 ^ 28)
    (hΘa1 : ∀ g ∈ Ioc (-1) (1082614029213489069415 / 10 ^ 21),
      rallFamily C g ≤ 375926601659963507082174664307 / 10 ^ 28)
    (hΘa2 : ∀ g ∈ Ioc (-1) (1000141642311355994727 / 10 ^ 21),
      rallFamily C g ≤ 358202993129357043507522682328 / 10 ^ 28) :
    (∀ K g γP : ℝ, ∀ k : ℝ → ℝ, 0 ≤ K → Measurable k → (∀ u ∈ Ioc 0 (rallUs C), |k u| ≤ K) →
      |g| * rallUs C + K * rallUs C ^ 2 + rallUs C < 1 → RallReadingB g k (rallUs C) γP →
      (K ≤ 204 / 10 → 3591 ≤ max (rallMercuryMiss (rallMercury C g k)) (rallCassiniMiss γP)) ∧
      (K ≤ 225000 → 5 ≤ max (rallMercuryMiss (rallMercury C g k)) (rallCassiniMiss γP))) ∧
    (∀ K g γP y u0 : ℝ, ∀ k : ℝ → ℝ, 0 ≤ K → Measurable k →
      (∀ u ∈ Icc (rallUa C) (rallUp C), |k u| ≤ K) → 0 < u0 → 0 < y →
      (∀ u ∈ Ioc 0 u0, y ≤ rulersY g k u) → Tendsto (fun u => u * k u) (𝓝[>] 0) (𝓝 0) →
      RallReadingA g k γP →
      (K ≤ 227 → 3591 ≤ max (rallMercuryMiss (rallMercury C g k)) (rallCassiniMiss γP)) ∧
      (K ≤ 2200000 → 5 ≤ max (rallMercuryMiss (rallMercury C g k)) (rallCassiniMiss γP))) := by
  obtain ⟨hus0, hupus, hus1000, -, -⟩ := rall_rays_facts C hC hm
  have hua0 : 0 < rallUa C :=
    (rall_mercury_remainder C hC hm 0 0 (by norm_num) (by norm_num) le_rfl (by norm_num)).1
  have hus3 : rallUs C < 1 / 3 := by linarith
  -- the numbers of the four entries (arithmetic of the case)
  have nB1 : (375933319003860761908436051301 / 10 ^ 28 : ℝ) + rallR_bound (204 / 10)
      + 3591 * (15 / 10000) ≤ 429799 / 10000 := by
    unfold rallR_bound rallA rallE
    norm_num
  have nB2 : (422365105268348649335303518259 / 10 ^ 28 : ℝ) + rallR_bound 225000
      + 5 * (15 / 10000) ≤ 429799 / 10000 := by
    unfold rallR_bound rallA rallE
    norm_num
  have nA1 : (375926601659963507082174664307 / 10 ^ 28 : ℝ) + rallR_bound 227
      + 3591 * (15 / 10000) ≤ 429799 / 10000 := by
    unfold rallR_bound rallA rallE
    norm_num
  have nA2 : (358202993129357043507522682328 / 10 ^ 28 : ℝ) + rallR_bound 2200000
      + 5 * (15 / 10000) ≤ 429799 / 10000 := by
    unfold rallR_bound rallA rallE
    norm_num
  -- Mercury, for `−1 < γ₁ ≤ g_c`, at each entry
  have merc : ∀ (K KL gc T L g : ℝ) (k : ℝ → ℝ), 0 ≤ K → K ≤ KL → KL ≤ 2200000 →
      Measurable k → (∀ u ∈ Icc (rallUa C) (rallUp C), |k u| ≤ K) → -1 < g → g ≤ gc →
      gc ≤ 13 / 10 → (∀ g ∈ Ioc (-1) gc, rallFamily C g ≤ T) →
      T + rallR_bound KL + L * (15 / 10000) ≤ 429799 / 10000 →
      L ≤ rallMercuryMiss (rallMercury C g k) := by
    intro K KL gc T L g k hK hKL hKL' hk hkK hg hgc hgc' hΘ hn
    obtain ⟨ha, hap, hym, hy0m, hE1, hPi, hRM⟩ :=
      rall_mercury_remainder C hC hm g K hg (hgc.trans hgc') hK (hKL.trans hKL')
    have h1 := rallR_mercury C g K KL k hKL
      (orbit_turn_remainder_bound g K (rallUa C) (rallUp C) k ha hap hg hK hk hkK hym hy0m hE1
        hPi) hRM
    have h2 := hΘ g ⟨hg, hgc⟩
    exact rallR_mercury_miss (by linarith)
  constructor
  · -- the reading R-b
    intro K g γP k hK hk hkK hclass hRB
    unfold RallReadingB at hRB
    have hkK' : ∀ u ∈ Icc (rallUa C) (rallUp C), |k u| ≤ K :=
      fun u hu => hkK u ⟨hua0.trans_le hu.1, hu.2.trans hupus.le⟩
    -- γ₁ ≤ −1: the second part of R-b and `light_turn_bound_slope_le_minus_one`
    have caseA : K ≤ 225000 → g ≤ -1 → (65000 : ℝ) ≤ rallCassiniMiss γP := by
      intro hK' hg
      obtain ⟨hKs, hnum⟩ := rall_slope_number C hC hm K hK hK'
      obtain ⟨u0, own, U, V, hray, hown, -, hγ⟩ := hRB.2
      unfold RallRay at hray
      obtain ⟨⟨hu0, hus⟩, hU, -⟩ := hray
      have hc := rallR_coeff_le g K (rallUs C) u0 k U hu0
        (light_turn_bound_slope_le_minus_one g K (rallUs C) u0 k hu0 hus hk hkK hg hKs U hU)
      exact rallR_cassini_miss_high (by linarith)
    -- γ₁ ≥ g_c: the first part of R-b, `light_turn_enclosure` and `light_turn_enclosure_variable`
    have caseC : K ≤ 225000 → 1 ≤ g →
        min (1 + g) (qMinus g K (rallUs C)) - 1 - deltaVar (rallUs C) ≤ γP := by
      intro hK' hg
      have h1 : K * rallUs C < 1 + g := by
        have := rallR_Kus_lt C hC hm hK'
        linarith
      have h2 : 0 < 1 - (1 + g) * rallUs C - K * rallUs C ^ 2 := by
        have := le_abs_self g
        nlinarith
      obtain ⟨u0, own, U, V, hray, hown, hownv, hγ⟩ := hRB.1
      unfold RallRay at hray
      obtain ⟨⟨hu0, hus⟩, hU, hV⟩ := hray
      have hc := rallR_coeff_ge g K (rallUs C) u0 k U hu0
        (light_turn_enclosure g K (rallUs C) u0 k hu0 hus hk hkK h1 h2 U hU).1
      have hv := rallR_coeffVar_le (rallUs C) u0 V hu0 (by linarith)
        (light_turn_enclosure_variable (rallUs C) u0 hu0 hus hus3 V hV).2
      linarith
    have hlow := rall_cassini_lower C hC hm K g hK hclass
    refine ⟨fun hKL => ?_, fun hKL => ?_⟩
    · rcases le_or_gt g (-1) with hg | hg
      · exact le_max_of_le_right ((by norm_num : (3591 : ℝ) ≤ 65000).trans
          (caseA (by linarith) hg))
      rcases le_or_gt g (108264528669595650491 / 10 ^ 20) with hgc | hgc
      · exact le_max_of_le_left (merc K (204 / 10) _ _ 3591 g k hK hKL (by norm_num) hk hkK' hg
          hgc (by norm_num) hΘb1 nB1)
      · have h1 := hlow.1 hKL hgc.le
        have h2 := caseC (by linarith) (by linarith)
        exact le_max_of_le_right (rallR_cassini_miss_low (by linarith))
    · rcases le_or_gt g (-1) with hg | hg
      · exact le_max_of_le_right ((by norm_num : (5 : ℝ) ≤ 65000).trans (caseA hKL hg))
      rcases le_or_gt g (1298704007814641556544 / 10 ^ 21) with hgc | hgc
      · exact le_max_of_le_left (merc K 225000 _ _ 5 g k hK hKL (by norm_num) hk hkK' hg
          hgc (by norm_num) hΘb2 nB2)
      · have h1 := hlow.2 hKL hgc.le
        have h2 := caseC hKL (by linarith)
        exact le_max_of_le_right (rallR_cassini_miss_low (by linarith))
  · -- the reading R-a: `light_time_coefficient_every_rulers` gives `γ_P = γ₁`
    intro K g γP y u0 k hK hk hkK hu0 hy hY htend hRA
    unfold RallReadingA at hRA
    have hlim := (light_time_coefficient_every_rulers g u0 y k hu0 hy hk hY).1 htend
    have heq : 1 + g = 1 + γP := tendsto_nhds_unique hlim hRA
    have hγ : γP = g := by linarith
    subst hγ
    refine ⟨fun hKL => ?_, fun hKL => ?_⟩
    · rcases le_or_gt γP (-1) with hg | hg
      · exact le_max_of_le_right (rallR_cassini_miss_high (by linarith))
      rcases le_or_gt γP (1082614029213489069415 / 10 ^ 21) with hgc | hgc
      · exact le_max_of_le_left (merc K 227 _ _ 3591 γP k hK hKL (by norm_num) hk hkK hg
          hgc (by norm_num) hΘa1 nA1)
      · exact le_max_of_le_right (rallR_cassini_miss_low (by linarith))
    · rcases le_or_gt γP (-1) with hg | hg
      · exact le_max_of_le_right (rallR_cassini_miss_high (by linarith))
      rcases le_or_gt γP (1000141642311355994727 / 10 ^ 21) with hgc | hgc
      · exact le_max_of_le_left (merc K 2200000 _ _ 5 γP k hK hKL le_rfl hk hkK hg
          hgc (by norm_num) hΘa2 nA2)
      · exact le_max_of_le_right (rallR_cassini_miss_low (by linarith))

/-- Instance of `orbit_turn_remainder_bound`, `light_turn_enclosure`, `light_turn_enclosure_variable`, `light_turn_bound_slope_le_minus_one` and `light_time_coefficient_every_rulers` (`Proofs/General/RulersAll.lean`).
`mercury_cassini_every_bounded_rulers`, above, with each `T` of its four NUMERICAL hypotheses taken
at the upper end of `hm`, so that the four hypotheses hold at every `C` that `hm` allows
(`reviews\REV-16.md`, part MC2, its correction R16-41, added beside the existing statement, whose
name and statement are kept). The case, its data and their labels, the two readings of Cassini, the
class of the rulers, the hypotheses of the general theorems discharged by arithmetic of the case's
data (`rall_mercury_remainder`, `rall_rays_facts`, `rall_deltaVar_le`, `rall_cassini_lower`,
`rall_slope_number`, `rallR_Kus_lt`), the conclusion and the proof are those of
`mercury_cassini_every_bounded_rulers`, word for word, except the four values `T` (in `hΘb1`,
`hΘb2`, `hΘa1`, `hΘa2`, and in the entries `nB1`, `nB2`, `nA1`, `nA2` of the proof, which still
close, by `norm_num` on these values).

`C` is named and its value is not printed: it enters through `hm`,
`1476.625 m ≤ G𝓜/C² ≤ 1476.6251 m`, which the value fixed by the definition of the metre meets
(`G𝓜/C² = 1476.6250385152124531 m`, `RULERS_ALL.md` section 5), and through the four NUMERICAL
hypotheses, whose `T` bound the family's turn at every `G𝓜/C²` that `hm` allows (each `T` is the
turn at `G𝓜/C² = 1476.6251 m`, where it is largest; `reviews\REV-16.md`, part MC2).

NUMERICAL (`hΘb1`, `hΘb2`, `hΘa1`, `hΘa2`): each `T` is the family's turn at `g_c` at
`G𝓜/C² = 1476.6251 m`, the upper end of `hm`, enclosed with a certified bound (interval arithmetic
at 130 digits and the bound of Trefethen and Weideman on the midpoint sum of a periodic integrand
analytic in a strip, `reviews\rev16_scratch\R16MC2_Tupper.py`) and rounded up at 30 significant
digits. Outside Lean (`reviews\REV-16.md`, part MC2, a proof on paper): the integrand rises with `γ₁`
at every `χ`, for every `γ₁ ∈ [−1, 13/10]` and every `C` that `hm` allows, and with `G𝓜/C²` for
`γ₁ > 0`; so each `T` bounds the family's turn for every `γ₁ ∈ (−1, g_c]` and every such `C`. Neither
is in Lean: a certified quadrature is not in Mathlib or in the Lean of this project.

Its special case: each `T` here is above the `T` of the same entry in
`mercury_cassini_every_bounded_rulers`, so each of the four hypotheses here asks less than the
hypothesis of the same name there, and the two conclusions are the same:
`mercury_cassini_every_bounded_rulers` follows from this statement, and is its special case.

Where this says less than its derivation: as `mercury_cassini_every_bounded_rulers` says, with these
four hypotheses in the place of its four. Which of Einstein's objects it tests, and the premise of
general relativity it touches: as there (object (2), his one number fixed at infinite distance held
in the law of every observer on a platform about the Sun, with the clock step and the free paths;
the premise: that one number is the amount of energy in every observer's law).
There is no difference between inside and outside L (no hypothesis here singles out a region).
A SPECIFIC case, as there (one round still arrangement; the derivation's worked example W = 1, "Mercury's orbit and
the grazing light", for the author's yes by name); it adds no worked example. -/
theorem mercury_cassini_every_bounded_rulers_hm (C : ℝ) (hC : 0 < C)
    (hm : 1476625 / 1000 ≤ rallM C ∧ rallM C ≤ 14766251 / 10000)
    (hΘb1 : ∀ g ∈ Ioc (-1) (108264528669595650491 / 10 ^ 20),
      rallFamily C g ≤ 375933334657247063166652836815 / 10 ^ 28)
    (hΘb2 : ∀ g ∈ Ioc (-1) (1298704007814641556544 / 10 ^ 21),
      rallFamily C g ≤ 422365122855095760503744863265 / 10 ^ 28)
    (hΘa1 : ∀ g ∈ Ioc (-1) (1082614029213489069415 / 10 ^ 21),
      rallFamily C g ≤ 375926617313070106645429599966 / 10 ^ 28)
    (hΘa2 : ∀ g ∈ Ioc (-1) (1000141642311355994727 / 10 ^ 21),
      rallFamily C g ≤ 358203008044475026546072136455 / 10 ^ 28) :
    (∀ K g γP : ℝ, ∀ k : ℝ → ℝ, 0 ≤ K → Measurable k → (∀ u ∈ Ioc 0 (rallUs C), |k u| ≤ K) →
      |g| * rallUs C + K * rallUs C ^ 2 + rallUs C < 1 → RallReadingB g k (rallUs C) γP →
      (K ≤ 204 / 10 → 3591 ≤ max (rallMercuryMiss (rallMercury C g k)) (rallCassiniMiss γP)) ∧
      (K ≤ 225000 → 5 ≤ max (rallMercuryMiss (rallMercury C g k)) (rallCassiniMiss γP))) ∧
    (∀ K g γP y u0 : ℝ, ∀ k : ℝ → ℝ, 0 ≤ K → Measurable k →
      (∀ u ∈ Icc (rallUa C) (rallUp C), |k u| ≤ K) → 0 < u0 → 0 < y →
      (∀ u ∈ Ioc 0 u0, y ≤ rulersY g k u) → Tendsto (fun u => u * k u) (𝓝[>] 0) (𝓝 0) →
      RallReadingA g k γP →
      (K ≤ 227 → 3591 ≤ max (rallMercuryMiss (rallMercury C g k)) (rallCassiniMiss γP)) ∧
      (K ≤ 2200000 → 5 ≤ max (rallMercuryMiss (rallMercury C g k)) (rallCassiniMiss γP))) := by
  obtain ⟨hus0, hupus, hus1000, -, -⟩ := rall_rays_facts C hC hm
  have hua0 : 0 < rallUa C :=
    (rall_mercury_remainder C hC hm 0 0 (by norm_num) (by norm_num) le_rfl (by norm_num)).1
  have hus3 : rallUs C < 1 / 3 := by linarith
  -- the numbers of the four entries (arithmetic of the case)
  have nB1 : (375933334657247063166652836815 / 10 ^ 28 : ℝ) + rallR_bound (204 / 10)
      + 3591 * (15 / 10000) ≤ 429799 / 10000 := by
    unfold rallR_bound rallA rallE
    norm_num
  have nB2 : (422365122855095760503744863265 / 10 ^ 28 : ℝ) + rallR_bound 225000
      + 5 * (15 / 10000) ≤ 429799 / 10000 := by
    unfold rallR_bound rallA rallE
    norm_num
  have nA1 : (375926617313070106645429599966 / 10 ^ 28 : ℝ) + rallR_bound 227
      + 3591 * (15 / 10000) ≤ 429799 / 10000 := by
    unfold rallR_bound rallA rallE
    norm_num
  have nA2 : (358203008044475026546072136455 / 10 ^ 28 : ℝ) + rallR_bound 2200000
      + 5 * (15 / 10000) ≤ 429799 / 10000 := by
    unfold rallR_bound rallA rallE
    norm_num
  -- Mercury, for `−1 < γ₁ ≤ g_c`, at each entry
  have merc : ∀ (K KL gc T L g : ℝ) (k : ℝ → ℝ), 0 ≤ K → K ≤ KL → KL ≤ 2200000 →
      Measurable k → (∀ u ∈ Icc (rallUa C) (rallUp C), |k u| ≤ K) → -1 < g → g ≤ gc →
      gc ≤ 13 / 10 → (∀ g ∈ Ioc (-1) gc, rallFamily C g ≤ T) →
      T + rallR_bound KL + L * (15 / 10000) ≤ 429799 / 10000 →
      L ≤ rallMercuryMiss (rallMercury C g k) := by
    intro K KL gc T L g k hK hKL hKL' hk hkK hg hgc hgc' hΘ hn
    obtain ⟨ha, hap, hym, hy0m, hE1, hPi, hRM⟩ :=
      rall_mercury_remainder C hC hm g K hg (hgc.trans hgc') hK (hKL.trans hKL')
    have h1 := rallR_mercury C g K KL k hKL
      (orbit_turn_remainder_bound g K (rallUa C) (rallUp C) k ha hap hg hK hk hkK hym hy0m hE1
        hPi) hRM
    have h2 := hΘ g ⟨hg, hgc⟩
    exact rallR_mercury_miss (by linarith)
  constructor
  · -- the reading R-b
    intro K g γP k hK hk hkK hclass hRB
    unfold RallReadingB at hRB
    have hkK' : ∀ u ∈ Icc (rallUa C) (rallUp C), |k u| ≤ K :=
      fun u hu => hkK u ⟨hua0.trans_le hu.1, hu.2.trans hupus.le⟩
    -- γ₁ ≤ −1: the second part of R-b and `light_turn_bound_slope_le_minus_one`
    have caseA : K ≤ 225000 → g ≤ -1 → (65000 : ℝ) ≤ rallCassiniMiss γP := by
      intro hK' hg
      obtain ⟨hKs, hnum⟩ := rall_slope_number C hC hm K hK hK'
      obtain ⟨u0, own, U, V, hray, hown, -, hγ⟩ := hRB.2
      unfold RallRay at hray
      obtain ⟨⟨hu0, hus⟩, hU, -⟩ := hray
      have hc := rallR_coeff_le g K (rallUs C) u0 k U hu0
        (light_turn_bound_slope_le_minus_one g K (rallUs C) u0 k hu0 hus hk hkK hg hKs U hU)
      exact rallR_cassini_miss_high (by linarith)
    -- γ₁ ≥ g_c: the first part of R-b, `light_turn_enclosure` and `light_turn_enclosure_variable`
    have caseC : K ≤ 225000 → 1 ≤ g →
        min (1 + g) (qMinus g K (rallUs C)) - 1 - deltaVar (rallUs C) ≤ γP := by
      intro hK' hg
      have h1 : K * rallUs C < 1 + g := by
        have := rallR_Kus_lt C hC hm hK'
        linarith
      have h2 : 0 < 1 - (1 + g) * rallUs C - K * rallUs C ^ 2 := by
        have := le_abs_self g
        nlinarith
      obtain ⟨u0, own, U, V, hray, hown, hownv, hγ⟩ := hRB.1
      unfold RallRay at hray
      obtain ⟨⟨hu0, hus⟩, hU, hV⟩ := hray
      have hc := rallR_coeff_ge g K (rallUs C) u0 k U hu0
        (light_turn_enclosure g K (rallUs C) u0 k hu0 hus hk hkK h1 h2 U hU).1
      have hv := rallR_coeffVar_le (rallUs C) u0 V hu0 (by linarith)
        (light_turn_enclosure_variable (rallUs C) u0 hu0 hus hus3 V hV).2
      linarith
    have hlow := rall_cassini_lower C hC hm K g hK hclass
    refine ⟨fun hKL => ?_, fun hKL => ?_⟩
    · rcases le_or_gt g (-1) with hg | hg
      · exact le_max_of_le_right ((by norm_num : (3591 : ℝ) ≤ 65000).trans
          (caseA (by linarith) hg))
      rcases le_or_gt g (108264528669595650491 / 10 ^ 20) with hgc | hgc
      · exact le_max_of_le_left (merc K (204 / 10) _ _ 3591 g k hK hKL (by norm_num) hk hkK' hg
          hgc (by norm_num) hΘb1 nB1)
      · have h1 := hlow.1 hKL hgc.le
        have h2 := caseC (by linarith) (by linarith)
        exact le_max_of_le_right (rallR_cassini_miss_low (by linarith))
    · rcases le_or_gt g (-1) with hg | hg
      · exact le_max_of_le_right ((by norm_num : (5 : ℝ) ≤ 65000).trans (caseA hKL hg))
      rcases le_or_gt g (1298704007814641556544 / 10 ^ 21) with hgc | hgc
      · exact le_max_of_le_left (merc K 225000 _ _ 5 g k hK hKL (by norm_num) hk hkK' hg
          hgc (by norm_num) hΘb2 nB2)
      · have h1 := hlow.2 hKL hgc.le
        have h2 := caseC hKL (by linarith)
        exact le_max_of_le_right (rallR_cassini_miss_low (by linarith))
  · -- the reading R-a: `light_time_coefficient_every_rulers` gives `γ_P = γ₁`
    intro K g γP y u0 k hK hk hkK hu0 hy hY htend hRA
    unfold RallReadingA at hRA
    have hlim := (light_time_coefficient_every_rulers g u0 y k hu0 hy hk hY).1 htend
    have heq : 1 + g = 1 + γP := tendsto_nhds_unique hlim hRA
    have hγ : γP = g := by linarith
    subst hγ
    refine ⟨fun hKL => ?_, fun hKL => ?_⟩
    · rcases le_or_gt γP (-1) with hg | hg
      · exact le_max_of_le_right (rallR_cassini_miss_high (by linarith))
      rcases le_or_gt γP (1082614029213489069415 / 10 ^ 21) with hgc | hgc
      · exact le_max_of_le_left (merc K 227 _ _ 3591 γP k hK hKL (by norm_num) hk hkK hg
          hgc (by norm_num) hΘa1 nA1)
      · exact le_max_of_le_right (rallR_cassini_miss_low (by linarith))
    · rcases le_or_gt γP (-1) with hg | hg
      · exact le_max_of_le_right (rallR_cassini_miss_high (by linarith))
      rcases le_or_gt γP (1000141642311355994727 / 10 ^ 21) with hgc | hgc
      · exact le_max_of_le_left (merc K 2200000 _ _ 5 γP k hK hKL le_rfl hk hkK hg
          hgc (by norm_num) hΘa2 nA2)
      · exact le_max_of_le_right (rallR_cassini_miss_low (by linarith))

end IR

end RulersAllCase

end Proofs.Instances.RealSystems

/-! ## The axioms of every theorem -/

#print axioms Proofs.Instances.RealSystems.energyFactor_zero
#print axioms Proofs.Instances.RealSystems.surface_number_fixed_at_infinity_not_amount
#print axioms Proofs.Instances.RealSystems.turning_points_I_twice_W
#print axioms Proofs.Instances.RealSystems.rall_deltaVar_le
#print axioms Proofs.Instances.RealSystems.rall_rays_facts
#print axioms Proofs.Instances.RealSystems.rall_cassini_lower
#print axioms Proofs.Instances.RealSystems.rall_slope_number
#print axioms Proofs.Instances.RealSystems.rall_mercury_remainder
#print axioms Proofs.Instances.RealSystems.mercury_cassini_every_bounded_rulers
#print axioms Proofs.Instances.RealSystems.mercury_cassini_every_bounded_rulers_hm
