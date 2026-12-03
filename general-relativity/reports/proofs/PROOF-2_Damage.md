# PROOF-2, piece 7 — Damage: where the constant does its damage, each place exact

*Lean module `Proofs.HiddenStaticConstant.Damage` · file `Proofs\HiddenStaticConstant\Damage.lean` · certified 29 November 2026: no `sorry`, `admit`, axiom declaration or `native_decide`; every theorem rests on `propext`, `Classical.choice` and `Quot.sound` only · imports Mathlib and `Proofs.HiddenStaticConstant.Basic`.*

PROOF-2 is a Lean proof, in pieces, of the error of the hidden static constant in Einstein's derivation and in Schwarzschild's solution, from the author's paper *Reconciling the Schwarzschild Solution with Conservation of Mass-Energy* and his article *Curved Space from f · dr*, draft v5.1. This piece covers the three places where the paper's Section 6, statement 3, says the two derivations part. The article (section 14): "The static constant does its damage wherever the solution does not already carry the function."

**The counts.** Every count here is a complete count. Where two bodies appear, the potential energy between them is an entry of the count, counted once (the paper's Section 4, "Anything as a point mass"; the file's CS-A22, \(\mathcal M=(E_1+E_2+U_{12})/c^2\)). Where that entry sits is not derived, so it is kept as a free scalar (the author, msg_811: "it's acceptable to show that the math holds with any value of k or f(k)"). The order at which its place matters is stated exactly in T6.2c.

## 1. What it proves

**6.1. One metric continued across \(L\).**
- **T6.1 `continued_minus_one_law`.** Inside \(L\), for every count \(e\), the squared speeds of the continued law and of the one law differ by exactly \(2c^2(L/r-1)\).

**6.2. Deficits that add, against rates that multiply.**
- **T6.2 `deficits_add_vs_rates_multiply`.** \((1-q_1)(1-q_2)-(1-q_1-q_2)=q_1q_2\) for the same two deficits. Each deficit is \(2GM_a/(c^2s_a)\), with \(M_a\) the complete count of its point mass.
- **T6.2a `potential_energy_counted_once`.** Place any shares \(\sigma_1,\sigma_2\) of the potential energy's mass equivalent at the two bodies and the rest at a third place. The counts still add up to \((E_1+E_2+U)/c^2\).
- **T6.2b `potential_energy_twice`.** This is the trap (CS-A22, point 3), at the first order in \(a=G/(c^2d)\). Taking each body's count times the clock rate the other makes at its place holds \(-a\,m_1m_2\) twice, against the pair's count \(m_1+m_2-a\,m_1m_2\).
- **T6.2c `place_of_potential_energy`.** Moving a share \(\sigma\) of that mass equivalent from the distance \(s_1\) to the distance \(s_2\) changes the sum by exactly \((2G\sigma/c^2)(1/s_1-1/s_2)\). Suppose \(|\sigma|\le Gm_1m_2/(c^2d)\), the first-order size of the pair's potential energy, and \(|s_2-s_1|\le d\). Then the change is at most \(q_1q_2/2\), half the product of the two bodies' deficits.
- **T6.3 `fdr_redshift_higher`.** For \(q_1,q_2\gt0\) with \(q_1+q_2\lt1\), the f · dr redshift is the higher.
- **T6.4 `two_body_instances`.** The article's numbers: \(2/3\) against \(11/16\); 22.47 and 20.60 percent; for 0.3 and 0.3, 58.1 and 42.9 percent (exactly \(3/7\) for the second).
- Helper: `one_div_sqrt_eq`.

**6.3. Changes at once, against changes at the speed of light.** `pairForce` is Newton's law between two counts at one moment.
- **`pairForce_antisymm`.** The two forces of one pair at one moment are equal and opposite, for any counts.
- **T6.5 `forces_at_one_moment_add_to_zero`.** Body 1 (count \(m_1\)) sits at the origin. The other body (count \(m_2\)) has come apart with no light into halves of count \(m_2/2\) at \((d,\pm s)\). The forces on the halves add up to \((-Kq,0)\) and the force on body 1 is \((Kq,0)\), with \(K=Gm_1m_2/d^2\) and \(q=(1+s^2/d^2)^{-3/2}\). The sum is zero.
- **T6.5a `three_point_forces_add_to_zero`.** With any counts, the two bodies and the potential energy's point mass at any place, the forces at one moment add up to zero.
- **T6.6 `delayed_force_changes_momentum`.** Put in, instead, the force that waited for light: on body 1, from the body as it was at \((d,0)\). The forces then add up to \((K(1-q),0)\ne0\) for \(s\ne0\), and the momentum of the bodies changes at that rate.
- **T6.6a `delayed_force_with_potential_energy_point`.** The same with the halves' own potential energy as a point mass of free count \(u\) at the midpoint, each half carrying \((m_2-u)/2\). The forces add up to \((G m_1(m_2-u)(1-q)/d^2,\,0)\).
- Helper: `q_eq`, which is \(q=d^3/(d^2+s^2)^{3/2}\).

## 2. The premises, at their labels

- **The conservation of mass-energy and of momentum** (the paper's Section 2; OBSERVED): the complete counts; the sum of the forces is the rate of change of the momentum.
- **Premise 6** (PREMISES of the paper; HINT): forces at one moment \(T\); "The bodies hold all the momentum, and clocks and rulers hold none".
- **Premise 8's one law** (T6.1).
- **The f · dr sum of statement 7**, for given counts (the paper: DERIVED, with the rulers across the force carried over for several bodies: UNTRACED in its premise table).
- **Newton's law between counts** (OBSERVED far away; statement 6 in A's units).
- **The comparison side**: Weyl's product of clock rates (each body's rate taken in his coordinates), the continued law, and the force that waits for light. Each is IMPORT, comparison only.

## 3. What it does not show

- **The \(q_1q_2\) parting at a named place.** T6.2 is exact for the same two deficits. Which counts, with which share of the potential energy, give those deficits at a named place is not derived, and T6.2c shows that this changes the clock at the same second order as \(q_1q_2\), by at most \(q_1q_2/2\). The article states both: "It enters at the same order as the reading of the rulers between two bodies: the product of the two deficits", and "What is not yet understood is how the rulers between two bodies are read". So T6.2 to T6.4 are the exact algebraic parting and the order of the redshifts. They name no place. This is the article's own statement, made exact, not a weakening of it. The observation that could decide is clock rates measured between two bodies.
- **What an instrument registers when a count far away moves.** T6.5 and T6.6 compute forces only. The observations that could decide are whether an instrument takes up energy, or recoils, with no light from the event, and when it registers the change compared with the light.
- **The delayed case with the potential energy elsewhere.** T6.6a places the halves' potential energy at the midpoint only. Other symmetric placements are not worked out.
- It does not use D8.

## 4. Reproduce

```
cd ~/lean\gemini
lake build Proofs.HiddenStaticConstant.Damage
```
The log is `reports/proofs/logs/PROOF-2_Damage_build.log`.
