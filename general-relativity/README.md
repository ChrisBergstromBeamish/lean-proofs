# General Relativity: the Lean proofs

**This repository:** DOI (all versions) [10.5281/zenodo.24789758](https://doi.org/10.5281/zenodo.24789758) · v1.0.0, 3 December 2026: [10.5281/zenodo.24789759](https://doi.org/10.5281/zenodo.24789759).

**First release:** version 1.0.0, 29 November 2026, in the repository [general-relativity-lean-proofs](https://github.com/ChrisBergstromBeamish/general-relativity-lean-proofs), DOI [10.5281/zenodo.24670938](https://doi.org/10.5281/zenodo.24670938) (all versions: [10.5281/zenodo.24670937](https://doi.org/10.5281/zenodo.24670937)). Every file of that release is in this folder, unchanged. Proofs written since then are added here as each is checked.

This folder holds the Lean 4 verification of the general-relativity work of *Physics: Particle Reconstruction and General Relativity*. Its documents are published on the site, [chrisbergstrombeamish.github.io/general-relativity](https://chrisbergstrombeamish.github.io/general-relativity/). This folder holds their mathematics, checked by Lean's kernel:

- two proofs that statements general relativity rests on are false;
- the field equations derived from the conservation calculation, and where they part from general relativity's;
- the Lean blocks of the main manuscript *Wave-Function Foundations of Forces, Singularity-Free Gravity, and Spacetime Curvature*, with a short summary of the manuscript and of each of its six appendices.

| Part | Lean | Document | Theorems |
|---|---|---|---|
| PROOF-1: conservation does not imply Einstein's equations | `Proofs/ConservationDoesNotImplyEinstein.lean` | [document](reports/proofs/PROOF_conservation_does_not_imply_einstein.md) | 36 |
| PROOF-2: the hidden static constant | `Proofs/HiddenStaticConstant/`: Basic, WorkedFall, StaticConstant, FunctionPutBack, Schwarzschild, AgreementIsNotConfirmation, Damage | [statement](reports/proofs/PROOF-2_statement_contract.md) and one document per piece in [reports/proofs](reports/proofs) | 64 |
| PROOF-3: the amount of energy, the update and the power n | `Proofs/HiddenStaticConstant/`: InverseSquare, CountFromConservation, CountPower | one document per piece in [reports/proofs](reports/proofs) | 38 |
| FIELD-1: the field equations | `Proofs/FieldEquations/`: OneBody, CurvatureForm, SeveralBodies, Moving, BeyondL | one document per piece in [reports/proofs](reports/proofs) | 112 |
| The main manuscript's blocks, part A | `Gemini/A/` | [report](reports/GEM-2A_report.md) | 323 |
| The main manuscript's blocks, part B | `Gemini/B/` | [report](reports/GEM-2B_report.md) | 194 |
| The main manuscript, short form | | [manuscript](manuscript/Main-Manuscript.md) | |
| Appendices A to F, short form | | [appendices](appendices) | |

The two reports list, claim by claim, what is proved, what is blocked and by which missing definition or computation, and what is not a mathematical claim.

## Added on 28 December 2026

Eight files for the derivation pages of the site's Relativity section. 74 theorems. Each file builds, rests on the three standard axioms only and has been replayed in Lean's kernel checker. Independent review: to come. Most are specific statements about a round, still body or a worked example, written for the page named. The general theorems those pages also cite are listed below.

| Page | Lean | Theorems |
|---|---|---|
| [The Test of Conservation](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/tensors/conservation-test.html) | `Proofs/Derivations/ConservationTest.lean` | 7 |
| [Forces Have to be Instantaneous](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/tensors/instantaneous-forces.html) | `Proofs/Derivations/Instantaneous.lean` | 5 |
| [Schwarzschild's Solution](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/tensors/schwarzschild-solution.html) and [Two High-Redshift Observations](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/tensors/high-redshift.html) | `Proofs/Derivations/SchwarzschildSolution.lean` | 7 |
| [Calculating Events Outside the Causal Boundary](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/tensors/intermediate-frames-derivation.html) and [What Comes After Infinity](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/tensors/after-infinity.html) | `Proofs/Derivations/Crossing.lean` | 12 |
| [General Relativity: Derivation](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/tensors/relativity-derivation.html), step 7 | `Proofs/Derivations/RoundBody.lean` | 4 |
| [General Relativity: Derivation](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/tensors/relativity-derivation.html), steps 3 and 7 | `Proofs/Derivations/EveryReader.lean` | 8 |
| [Moving Bodies](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/tensors/moving-bodies.html) | `Proofs/Derivations/MovingBodies.lean` | 13 |
| [Deriving Relativity from the Schrödinger Wave Function](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/tensors/relativity-from-schrodinger.html) | `Proofs/Derivations/WaveRelativity.lean` | 18 |

## Added on 3, 4, 5 and 7 December 2026

Sixty-four Lean files written since version 1.0.0 of the first release, with 1475 theorems. Each builds, rests on the three standard axioms only and has been replayed in Lean's kernel checker. The physics proof of each is being written in the repository [physics-proofs](https://github.com/ChrisBergstromBeamish/physics-proofs), file by file.

| Part | Lean | Theorems | Independent review |
|---|---|---|---|
| The general counterexamples: general relativity's law of conservation and the Bianchi identity do not give Einstein's equations; general relativity's test passes while the one fixed number is conserved only where the clock rate is 1 | `Proofs/General/DoesNotImply.lean` | 78 | done (REV-8): agree after corrections, applied |
| The clock step from the conservation laws; the integral of f · dr along every path | `Proofs/General/Clock.lean` | 13 | done (REV-10): GENERAL; agree after corrections, applied; the statement the corrections added: to come |
| The complete amount of energy, each entry once, for every division; the law of gravity each observer writes, with one constant G for every observer | `Proofs/General/Source.lean` | 6 | done (REV-9, REV-10): GENERAL; agree after corrections, applied; `complete_amount_measure`: to come |
| The bridge between two places: clock rates, amounts read and rulers from the one integral of f · dr | `Proofs/General/Scale.lean` | 30 | done (REV-9, REV-10): GENERAL; agree after corrections, applied; the statements the corrections added: to come |
| The curvature on M3,1 of every clock rate and every rulers | `Proofs/General/Curvature.lean` | 78 | done (REV-9): GENERAL; agree after corrections, applied |
| The conversion of a length between observers; each observer's own surface at a finite value of the integral of f · dr; the edge of what an observer registers | `Proofs/General/CausalBoundary.lean` | 10 | done (REV-9, REV-10): GENERAL; agree after corrections, applied; the statement the corrections added: to come |
| The work step from the conservation laws; the bridge on the conservation laws and special relativity at a place; observers in any motion; linear and angular momentum | `Proofs/General/Motion.lean` | 15 | the three headlines: done (REV-10): GENERAL; agree after corrections, applied; the rest: to come |
| The curvature between two places: the clock along every straightest path of the rulers | `Proofs/General/CurvatureAlongPaths.lean` | 6 | done (REV-10): GENERAL; agree after corrections, applied |
| Conservation as a condition on the curvature, through every bounded region; the paths of free bodies and of light as the straightest paths of the metric the clock rate and the rulers make | `Proofs/General/FieldEquations.lean` | 39 | done (REV-10): GENERAL; agree after corrections, applied; the statement the corrections added: to come |
| The circumstances in which one fixed number keeps the conservation laws: the f · dr requirement, for observers in any motion | `Proofs/General/Circumstances.lean` | 3 | done (REV-11B): GENERAL; agree after corrections, applied |
| The two counterexamples of the f · dr requirement: a force between places, and relative motion | `Proofs/General/CircumstancesCounterexamples.lean` | 45 | done (REV-11B): GENERAL; agree after corrections, applied |
| Changes act at once: the second circumstance in which one fixed number keeps the conservation laws | `Proofs/General/AtOnce.lean` | 35 | done (REV-11): GENERAL; agree after corrections, applied |
| The time, the cycle and the instrument, in the general case (Document 5, Conservation Requires That Changes Are Instantaneous) | `Proofs/General/AtOnceCycles.lean` | 24 | PROVED, built, kernel-checked, independently reviewed (REV-14, 4 December 2026), its corrections applied; `momentum_every_time_local_balance`, `local_balance_no_exchange`, `periodic_every_time_no_momentum_exchange`, `periodic_every_time_no_exchange`, `causal_response_cycle`: PROVED, REVIEW PENDING: built, kernel-checked, reviewed by REV-17, its corrections to its Lean not yet applied. Added by the corrections, with no second reader yet: `responseMatrix_own_zero_of_instant` |
| The field equations of the conservation laws beside Einstein's, in every still arrangement (Documents 7 and 8) | `Proofs/General/FieldEquationsCompared.lean` | 25 | PROVED, built, kernel-checked, independently reviewed (REV-14, 4 December 2026), its corrections applied; `printed_source_fails_only_space_space`, `fixed_number_on_clock_surfaces_excludes_empty_time_time`: PROVED, built, kernel-checked, independently reviewed (REV-15, 4 December 2026) |
| What the totals of a still solution give every observer on a platform (Documents 3, 8 and 9) | `Proofs/General/StillSolutions.lean` | 8 | PROVED, built, kernel-checked, independently reviewed (REV-13, 4 December 2026), its corrections applied |
| The constant of a free path that a symmetry of the clock rate and the rulers gives (Documents 9 and 12) | `Proofs/General/PathConstant.lean` | 14 | PROVED, built, kernel-checked, independently reviewed (REV-14, 4 December 2026), its corrections applied; `path_constant_converse`, `path_constant_converse_free`: PROVED, built, kernel-checked, independently reviewed (REV-15, 4 December 2026) |
| The step that merges the observers' own surfaces into one, stated exactly (Document 10, One Causal Boundary for Every Observer Holds Exactly Where the Integral of f · dr Between Them Is Zero) | `Proofs/General/Merge.lean` | 7 | PROVED, built, kernel-checked, independently reviewed (REV-14, 4 December 2026), its corrections applied |
| The general statements of the calculation through intermediate observers (Document 11, A's Time Along a Body Has No Bound Where the Clock Rate Is Zero and Runs the Other Way Past It in Every Continued Account of an Observer in Free Motion) | `Proofs/General/Beyond.lean` | 27 | PROVED, built, kernel-checked, independently reviewed (REV-14, 4 December 2026), its corrections applied; `energy_factor_constant_straightest`, `energy_factor_rate_zero`, `energy_factor_constant_of_differentiable`: PROVED, built, kernel-checked, independently reviewed (REV-15, 4 December 2026), its corrections applied; `residue_same_along_zero_set`: PROVED, REVIEW PENDING: built, kernel-checked, reviewed by REV-17, its corrections to its Lean not yet applied. Added by the corrections, with no second reader yet: `family_hz_iff_pair` |
| Past the zero: the law, more than one continuation, and the way back to A, round one (namespace `PastZero.Round1`) (Document 11, its section 3.9) | `Proofs/General/PastZero.lean` | 18 | PROVED, built and kernel-checked, independently checked, every correction of the checks to comments and docstrings applied; `two_readings`, `regional_amounts`: PROVED, REVIEW PENDING, each with its check's correction to its statement not applied |
| Past the zero: the law, more than one continuation, and the way back to A, round two (namespace `PastZero.Round2`) (Document 11, its section 3.9) | `Proofs/General/PastZero2.lean` | 31 | PROVED, built and kernel-checked, independently checked, every correction of the checks to comments and docstrings applied |
| Past the zero: the law, more than one continuation, and the way back to A, round three (namespace `PastZero.Round3`) (Document 11, its section 3.9) | `Proofs/General/PastZero3.lean` | 29 | PROVED, built and kernel-checked, independently checked, every correction of the checks to comments and docstrings applied |
| Past the zero: the law, more than one continuation, and the way back to A, round four (namespace `PastZero.Round4`) (Document 11, its section 3.9) | `Proofs/General/PastZero4.lean` | 76 | PROVED, built and kernel-checked, independently checked, every correction of the checks to comments and docstrings applied; `inward_path`: PROVED, REVIEW PENDING, its check's correction to its statement not applied |
| Past the zero: the law, more than one continuation, and the way back to A, round five (namespace `PastZero.Round5`) (Document 11, its section 3.9) | `Proofs/General/PastZero5.lean` | 74 | PROVED, built and kernel-checked, independently checked, every correction of the checks to comments and docstrings applied; `two_readings`, `regional_amounts`, `inward_path`: PROVED, REVIEW PENDING, each with its check's correction to its statement not applied |
| The light time, the turn of a ray and the turn of a bound orbit, for every rulers whose second coefficient is bounded (Document 12) | `Proofs/General/RulersAll.lean` | 86 | PROVED, REVIEW PENDING: built, kernel-checked, reviewed by REV-16, its corrections to its Lean not yet applied; every step of the file is proved. Added by the corrections, with no second reader yet: `light_turn_enclosure_variable_inverse_exists` |
| Document 5's general statements on the free family, the momentum's units and Theorem T's families (for the index document `gr-doc5-at-once`) | `Proofs/General/AtOnceGeneral.lean` | 18 | PROVED, built, kernel-checked; its statements of record (`energy_part_iff_affine`, `free_iff_lamb`, `kept_along_every_event_direction_iff`, `kept_along_every_place_direction_iff`, `member_leaves_compact`, `momentum_map_from_push`, `no_energy_factor_at_crossing`, `reading_as_covector`, `regridding_keeps_balance_iff`, `shared_time_one_energy_factor`), independently reviewed (REV-LEAN-5G, 6 December 2026), every correction of the review applied |
| Theorem A at N clock rates (for the index document `gr-doc5-at-once`) | `Proofs/General/AtOnceN.lean` | 3 | PROVED, built, kernel-checked; its statement of record (`at_once_at_N_clock_rates`), independently reviewed (REV-LEAN-5G, 6 December 2026), every correction of the review applied |
| The exact decomposition of the share along a stretch of clock surfaces (for the index document `gr-doc10-causal-boundary`) | `Proofs/General/BeyondStretch.lean` | 1 | PROVED, built, kernel-checked; its statement of record (`decomposition_on_stretch`), independently reviewed (REV-LEAN-5G, 6 December 2026), every correction of the review applied |
| The join of each observer's own surface and its registration edge (for the index documents `gr-doc10-causal-boundary`, `unify-gravity`) | `Proofs/General/CausalBoundaryJoin.lean` | 2 | PROVED, built, kernel-checked; its statements of record (`join_of_own_surface_and_registration_edge`, `boundary_from_total_overlap`), independently reviewed (REV-LEAN-5G, 6 December 2026), every correction of the review applied |
| The change of frame in every direction, and the turn angle (2.4) (for the index document `attr-handedness`) | `Proofs/General/ChangeOfFrame.lean` | 48 | PROVED, built, kernel-checked; its statements of record (`change_of_frame_every_direction`, `addVel_line`, `c4_hypotheses_met_every_kappa`, `turn_angle_every_direction`), independently reviewed (REV-LEAN-5G, 6 December 2026), every correction of the review applied |
| The inertia clause in every direction, with the off totals (for the index document `attr-amount-of-energy`) | `Proofs/General/CircumstancesInertia.lean` | 1 | PROVED, built, kernel-checked; its statement of record (`inertia_clause_every_direction`), independently reviewed (REV-LEAN-5G, 6 December 2026), every correction of the review applied |
| A clock rate of Document 6's class needs a density read that is continuous (for the index document `gr-field-equations`) | `Proofs/General/ClockExists.lean` | 7 | PROVED, built, kernel-checked; its statement of record (`clock_class_needs_continuous_density`), independently reviewed (REV-LEAN-7G, 7 December 2026), every correction of the review applied |
| On whose clock the depth of an observer's edge is read, the clock map (for the index document `unify-gravity`) | `Proofs/General/EdgeClock.lean` | 4 | PROVED, built, kernel-checked; its statement of record (`clock_map`), independently reviewed (REV-LEAN-5G, 6 December 2026), every correction of the review applied |
| The meeting of an object with its own surface, at a finite own time (for the index document `gr-doc11-beyond`) | `Proofs/General/MeetingClass.lean` | 6 | PROVED, built, kernel-checked; its statements of record (`passage_time`, `meets_at_finite_own_time`, `meets_before_platforms_inside`, `meets_before_zero`, `level_where_share_rises_of_unbounded`, `crossing_of_negative_derivative`), independently reviewed (REV-LEAN-5G, 6 December 2026), every correction of the review applied |
| The own surface of every observer an outgoing quantum is with, along its path (for the index document `gr-doc11-beyond`) | `Proofs/General/RainbowEdge.lean` | 10 | PROVED, built, kernel-checked; its statements of record (`own_surface_along_quantum_path`, `own_surfaces_same_iff`, `inside_sets_same_iff`), independently reviewed (REV-LEAN-5G, 6 December 2026), every correction of the review applied |
| The turn per revolution bounded from below, for every slope (for the index document `gr-doc12-real-systems`) | `Proofs/General/RulersAllCarriers.lean` | 3 | PROVED, built, kernel-checked; its statements of record (`family_turn_ge_linear`, `orbit_turn_ge_linear_sub_RM`), independently reviewed (REV-LEAN-5G, 6 December 2026), every correction of the review applied |
| The determinant of the joined rods, and their matrix in every orthonormal basis (for the index document `force-gravity-overlap`) | `Proofs/General/ScaleRods.lean` | 3 | PROVED, built, kernel-checked; its statements of record (`joinedRods_det`, `joinedRods_toMatrix`, `joinedRods_heldMetric`), independently reviewed (REV-LEAN-5G, REV-LEAN-6G, 6 and 7 December 2026), every correction of the review applied |
| The outcomes of a change span every direction of the parts' velocities (for the index document `gr-doc5-at-once`) | `Proofs/General/Span.lean` | 36 | PROVED, built, kernel-checked; its statements of record (`span_every_direction`, `span_confined_two_parts`), independently reviewed (REV-LEAN-7G, 7 December 2026), every correction of the review applied |
| The general base: declarations that general files stand on, moved out of files that are not general (`Proofs/FieldEquations/SameClock.lean` (and through it `Proofs/AnyClock.lean`) and `Proofs/FieldEquations/OneBody.lean`) | `Proofs/General/Base.lean` | 1 | done (REV-15, 4 December 2026): GENERAL (mathematics); agree. Its one theorem, `log_ratio_eq_integral`, moved here from `Proofs/FieldEquations/OneBody.lean` with its name and its statement unchanged |
| The author's machine, as an instance of the general results (Document 5, its worked examples (the author's machine)) | `Proofs/Instances/Machine.lean` | 6 | PROVED, built, kernel-checked, independently reviewed (REV-15, 4 December 2026), its corrections applied; `two_surfaces_cycle`: PROVED, REVIEW PENDING: built, kernel-checked, reviewed by REV-17, its corrections to its Lean not yet applied |
| The round exterior as an instance of the general comparison (Documents 7 and 8) | `Proofs/Instances/FieldEquationsCompared.lean` | 27 | PROVED, built, kernel-checked, independently reviewed (REV-15, 4 December 2026), its corrections applied |
| Schwarzschild's solution beside one round still body, as instances of general results (Document 8) | `Proofs/Instances/Schwarzschild.lean` | 31 | PROVED, built, kernel-checked, independently reviewed (REV-15, 4 December 2026), its corrections applied; `round_fixed_number_not_conserved_at_every_place`, `direction2_fixed_number_not_conserved_at_every_place`: PROVED, REVIEW PENDING: built, kernel-checked, reviewed by REV-16, its corrections to its Lean not yet applied |
| One round star that does not turn: an instance file (Document 9, the worked example) (Document 9) | `Proofs/Instances/RoundStar.lean` | 58 | PROVED, built, kernel-checked, independently reviewed (REV-15, 4 December 2026); `roundStar_own_lengths_along_path`: PROVED, REVIEW PENDING: built, kernel-checked, reviewed by REV-16, its corrections to its Lean not yet applied |
| One round arrangement every part of which is still, Document 10's worked example (Document 10) | `Proofs/Instances/OwnSurfaces.lean` | 18 | PROVED, built, kernel-checked, independently reviewed (REV-15, 4 December 2026) |
| Document 11's two worked examples (Document 11) | `Proofs/Instances/BeyondExamples.lean` | 34 | PROVED, built, kernel-checked, independently reviewed (REV-15, 4 December 2026), its corrections applied; `inside_A_own_surface_no_past_Z`: PROVED, REVIEW PENDING: built, kernel-checked, reviewed by REV-16, its corrections to its Lean not yet applied |
| Document 12's worked examples (Document 12) | `Proofs/Instances/RealSystems.lean` | 32 | `surface_number_fixed_at_infinity_not_amount`, `turning_points_I_twice_W`: PROVED, built, kernel-checked, independently reviewed (REV-15, 4 December 2026), its corrections applied; `mercury_cassini_every_bounded_rulers`: PROVED, REVIEW PENDING: built, kernel-checked, reviewed by REV-16, its corrections to its Lean not yet applied. Added by the corrections, with no second reader yet: `mercury_cassini_every_bounded_rulers_hm` |
| First-order identities along curves, and their Fourier transforms (`Proofs/General/AtOnceCycles.lean` (Document 5)) | `Proofs/Math/GL1_Fourier.lean` | 5 | done (REV-17, 4 December 2026): mathematics; agree; every statement and definition the same as the statement fixed before the proof was written |
| A first-order identity along finitely many curves (`Proofs/General/AtOnceCycles.lean` (Document 5)) | `Proofs/Math/GL2_Curves.lean` | 5 | done (REV-17, 4 December 2026): mathematics; agree; every statement and definition the same as the statement fixed before the proof was written |
| Ridge integrals along finitely many periodic curves (`Proofs/General/AtOnceCycles.lean` (Document 5)) | `Proofs/Math/GL3_Periodic.lean` | 6 | done (REV-17, 4 December 2026): mathematics; agree; every statement and definition the same as the statement fixed before the proof was written |
| Kernels of finite order on the real line (`Proofs/General/AtOnceCycles.lean` (Document 5)) | `Proofs/Math/GL5_Kernels.lean` | 7 | done (REV-17, 4 December 2026): mathematics; agree; every statement and definition the same as the statement fixed before the proof was written |
| Linear forms, their wedge product, and a regular zero set (`Proofs/General/Beyond.lean` (Document 11)) | `Proofs/Math/B10_LevelSet.lean` | 5 | done (REV-17, 4 December 2026): mathematics; agree; every statement and definition the same as the statement fixed before the proof was written |
| A general family with a force at every place, as the member of the classes | `Proofs/General/Members.lean` | 15 | done (REV-10): GENERAL; agree after corrections, applied; the statements the corrections added: to come |
| General relativity's test passes for every metric (three continuous derivatives, symmetric, invertible, any open set) | `Proofs/BianchiGeneral.lean` | 86 | done (REV-7): GENERAL |
| Conservation for any arrangement and every moment; one fixed number gives no force; the core of the amount of energy | `Proofs/ConservationGeneral.lean` | 15 | done (REV-7): GENERAL |
| The clock rate at any place from the integral of f · dr, along any path, in any arrangement | `Proofs/AnyClock.lean` | 4 | done (REV-7): GENERAL |
| General relativity's definition of conservation is incorrect | `Proofs/GRConservation.lean` | 79 | done, no statement changed |
| The test passes where the amount of energy is too small, constant and too large | `Proofs/GRConservationLong.lean` | 22 | done, no statement changed |
| The closed-surface test: a clock that no move of the body gives, and the clock of no finite arrangement | `Proofs/GRConservationQuadrupole.lean` | 47 | done, no statement changed |
| The three amounts of energy at r = 12L/7; the test with the source set to zero | `Proofs/GRConservationValues.lean` | 4 | done, no statement changed |
| The corrected derivation: the variable in the place of the constant | `Proofs/EinsteinCorrected.lean` | 5 | done, no statement changed |
| The corrected derivation in eight steps | `Proofs/Spine.lean` | 19 | not recorded here |
| Schwarzschild's form continued inside L: no ruler serves two bodies | `Proofs/HiddenStaticConstant/SchwarzschildRulers.lean` | 2 | done, no statement changed |
| Two clocks agree exactly when the integral of f · dr between them is zero; a clock runs at the far observer's rate exactly when that integral out to infinite distance is zero | `Proofs/FieldEquations/SameClock.lean` | 4 | done, no statement changed |
| The amount of energy of two bodies | `Proofs/FieldEquations/TwoBodyCount.lean` | 13 | checked once |
| The size of a frame of reference | `Proofs/Frames/`: FrameSize, FrameSizeND, GlobalForms | 14 | not recorded here |
| Special relativity at one place, from frame independence and the conservation laws | `Proofs/SR/`: FromConservation, LightInertia | 53 | not recorded here |
| The odds of the collapse in curved space | `Proofs/Odds/`: CurvedOdds, OddsForm | 45 | not recorded here |
| Read speeds and the clock rate, at one place | `Proofs/CausalBoundary/SpeedCeiling.lean` | 6 | not recorded here |

## What the proofs show

**1. "Einstein's field equations follow from the conservation laws alone" is false** (PROOF-1). The zero divergence of the source, ∇·T = 0, together with the Bianchi identity, ∇·G = 0, does not give G = κT, for any constant κ, and with a cosmological term for any Λ. Lean exhibits the counterexample: the source T = 0 and the expanding metric diag(−1, t⁴, t⁴, t⁴), whose Einstein tensor has zero divergence and G₀₀ = 12/t², G₁₁ = G₂₂ = G₃₃ = −8t². Einstein's field equations therefore rest on further premises, which are general relativity's.

**2. The hidden static constant does not keep the amount of energy constant** (PROOF-2 and PROOF-3). The statement is that one number for the amount of energy of the source, fixed far away and the same for every observer, with one metric and one static clock for every observer, is conserved. It is the static constant of Einstein's derivation and of Schwarzschild's solution. Lean proves:
- a reading frozen at one frame's value breaks the conservation of a falling body's energy, in every fall between two different clock rates; in the worked fall it comes to 0.5585 where conservation keeps 0.70711;
- Schwarzschild's continuation inside L does not keep the amount of energy, and the law with the amount each frame reads keeps it on both sides of L;
- on the update premise, the amount each frame reads updated at every step, the power is n = 1; the conservation laws alone do not force n = 1.

**3. Agreement is not confirmation.** For one body at rest outside L both derivations give the same clock, ruler and curvature, because there Schwarzschild's solution already carries the function of the frame (PROOF-2, AgreementIsNotConfirmation).

**4. The field equations, and where they part** (FIELD-1). For one body the clock is F = 1 − L/r with the ruler dℓ = dr/f, and R_μν = 0 comes out as a result. For any arrangement of bodies, F = 1 − Σ L_a/|x − x_a| and ∇²F = 0 off the bodies. Lean proves where this parts from general relativity:
- for two bodies the clock is 1 − q₁ − q₂, against the product of the two rates (1 − q₁)(1 − q₂): a difference of exactly q₁q₂;
- forces taken at the same moment cancel exactly, so momentum is kept, while a force that waited for light breaks the conservation of momentum;
- across L the law gives a finite proper time and an outward acceleration inside;
- inside a round body general relativity's interior equation sets the ruler from one density for every frame;
- general relativity's R₀₀ = 0 holds only for n = 1.

Each document names the premises its results rest on, with a label: OBSERVED (a raw observation), HINT (the author's premise), IMPORT (taken from standard physics), UNTRACED (not yet traced to its source). The update premise is the author's (HINT); the far-away form of Newton's law is OBSERVED; special relativity at one place is IMPORT. General relativity's equations appear only on the comparison side, never as a premise or a check.

## What Lean checks, and what it does not

Lean checks the mathematics. It does not by itself establish empirical truth, and it does not check the translation of prose into mathematics: each document gives its statements, their premises and their labels, so that a reader can check that translation.

## Check it yourself

Every certified theorem rests only on Lean's three standard axioms, `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` and no added axiom. The toolchain and mathlib are pinned (`lean-toolchain`, `lake-manifest.json`). GitHub rebuilds the whole library from a clean machine on every change (`.github/workflows/general-relativity.yml`, at the root of the repository). To rebuild it on your own machine:

```sh
cd general-relativity
lake exe cache get
lake build Gemini Proofs
```

You can ask an AI agent to check these Lean derivations. Point it to this folder, to a part's document and to its Lean module. The full mathematics and physics are in the Lean files. The full appendices will be written once our AI usage resets.

## Physics proofs

Each Lean proof has a physics proof: the same derivation, written the way a physicist would write it. They are in the repository [physics-proofs](https://github.com/ChrisBergstromBeamish/physics-proofs), under [general-relativity](https://github.com/ChrisBergstromBeamish/physics-proofs/tree/main/general-relativity), in the same folders and under the same names as the Lean files. A physics proof is NOT load bearing: the Lean proof carries the result. Some proof names use an older word for the amount of energy; they are renamed in a later release.

## The layout

- `Proofs/`: PROOF-1, PROOF-2, PROOF-3 and FIELD-1. Each of its folders has a README that links every Lean file to its physics proofs.
- `Gemini/`: the main manuscript's blocks, parts A and B. `Gemini/A/Numbers.lean` is generated by `reports/scripts/gen_numbers.py`, one lemma per printed number. The `Targets` modules are not certified: each states a blocked claim as a goal (`def <Name>_goal : Prop`), with the exact missing step, and proves nothing.
- `reports/`: the build notes (`BUILD.md`), the two block reports and the proof documents (`reports/proofs/`).
- `manuscript/` and `appendices/`: the short forms of the main manuscript and of each appendix.

The companion repository [particle-reconstruction-lean-proofs](https://github.com/ChrisBergstromBeamish/particle-reconstruction-lean-proofs) holds the Lean verification of the seven internal spaces.

Licence: Apache 2.0. Author: Chris Bergstrom.

## Requirements, in this folder

Every Lean file here states its results for the whole class its claim is about. An audit of every result against the requirements is under way; results it finds particular are flagged in the README of their folder.

THE NUMBER TEST (the author, 3 December 2026): "We CANNOT use a number. If we are using a number, then the work is not in the general sense." A statement or a step that uses a number is not general: one body, two bodies, one clock, one place, a power n = 1, a value such as r = 12L/7, the measured values of a chosen object. Write N bodies, N places, N clocks, every n, every r. One is allowed where it represents N point masses as one point mass (the author, 3 December 2026); a conversion to one observer's units stays as written. What passes the number test, and what never does (the author, 3 December 2026). It passes: a conversion to one observer's units; one point mass that represents N point masses; a number the mathematics produces (the 2 in L = 2G𝓜/C², an exponent, a factor ½); the number of continuous derivatives a statement needs; one time coordinate and three distance coordinates, a specific case the author allows ("we can have only one time coordinate and three distance coordinates"; Dimensions_Sketch.html shows the results for any number of distance coordinates); a number inside a transitive argument, "if and only iff it is required for the transitive argument", with the transitive argument made explicit and obvious; a specific case "if, and only if it shows that a specific use case that is commonly referenced in textbooks is invalid and names the general case that must be solved instead AND points to the general case"; labels (section numbers, dates, line numbers, names such as O1 and G3). It never passes: an approximation. "First order" and "second order" imply approximations; they are replaced by the general calculation, and flagged as probably an unnecessary argument about a specific case.

The full requirements, with the ten questions every proof and every step has to pass: [REQUIREMENTS.md](../REQUIREMENTS.md).
