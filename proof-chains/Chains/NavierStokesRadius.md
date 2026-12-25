# Navier–Stokes radius test and changes of units

[Lean proof](NavierStokesRadius.lean) · [Exact statement](../Claims/RadiusAudit.lean) · [Dark matter proof chain](DarkMatter.lean) · [Dark matter derivation](../../derivations/dark-matter/README.md)

## The simple idea

My original thought was, why are we trying to prove Navier–Stokes? Why don't we just prove $r$?

What is the absolute value of $r$?

If I tell you that the radius of a sphere is 1, how big is the sphere? You can't answer that question until I tell you what unit of measurement I'm using.

So, why don't we make the radius itself the unit of measurement?

Now, every radius is 1.

I can take a smaller radius $R$, make that my new unit of measurement, and repeat the process indefinitely. I can make $R$ arbitrarily small.

Let

```math
a=\frac{r}{R}
```

and consider what happens as $a\rightarrow\infty$.

We can apply the same logic to time, velocity, viscosity and every other quantity that depends on our choice of units.

The interesting question is what remains after we've removed all these arbitrary choices.

Can the dimensionless measurement get arbitrarily close to zero as we examine smaller and smaller regions?

That's the entire idea. We've reduced our original radius test to a single question that is independent of our choice of measurement units.

Lean establishes that these two questions are mathematically equivalent. Whether every admissible flow satisfies the resulting condition remains open.

## How we debugged it

We spent more time building our own [verifier](https://github.com/ChrisBergstromBeamish/lean-obfuscation-detector) than we did writing the Lean code for this proof.

Why? Because I wanted to know if we'd proved what we set out to prove.

My favorite example is how we “proved” that 3 is less than 2. Obviously, it isn't.

[Here's what we actually did](https://github.com/ChrisBergstromBeamish/lean-obfuscation-detector/blob/343db0ee0fcd73c41ba626ad121d4707ddf6017d/domain_control.py#L73-L92). We asked Lean if every eligible number was **less than or equal to 2**. The eligible numbers were 0, 1, 2 and 3. Right away, you can see the problem. What about 3?

We left the question exactly as it was written and changed the definition of “eligible” in another file. Now the only eligible numbers were 0 and 1.

Lean accepted the proof. Our first verifier missed it too.

So we taught our verifier to go back and ask a very simple question. **Does 3 still count?**

Before the change, yes. After the change, no. [That's what our verifier caught](https://github.com/ChrisBergstromBeamish/lean-obfuscation-detector/blob/343db0ee0fcd73c41ba626ad121d4707ddf6017d/RELEASE_NOTES.md#L5-L28). The arithmetic was fine. We'd changed the question.

For the radius proof, we saved the original questions and definitions separately. When we moved two definitions into a different file, our verifier flagged both of them. We checked that only their location had changed, updated the paths and ran the checks again. Both passed with zero errors and zero warnings.

[Run both checks yourself](#reproduce-the-review)

**Every radius can read 1.** Take each region’s radius as its own unit of length. Change the clock, the velocity field and the viscosity consistently. The number on the ruler changes, while the dimensionless reading on that region stays the same.

Lean proves that a search starting at every positive scale succeeds exactly when the readings get arbitrarily close to zero inside every neighborhood of the event. This equivalence holds for any positive choice of ruler and clock at each scale. Whether every admissible flow passes the test remains open. No claim of Navier–Stokes regularity follows here.

## Which choices matter?

| Item from the earlier arguments | Disposition |
|---|---|
| Meters, seconds, origin, numerical values of radius, speed and viscosity | Choose any consistent units and centered coordinates. The same physical reading survives. |
| Starting cutoff $B$ | Any positive admissible cutoff gives the same answer to the **all-starts** question. |
| Radius fraction $1/2$ and normalized mass fraction $1/8$ | These are dimensionless choices. The proof works for every fixed pair $0<h,k<1$ and gives the same answer. |
| Inner-to-outer ratio and order of the regions | No particular ratio is required. The relation “inside this region” remains meaningful in every description. |
| Constant retained fraction, the $1/4$ rule and a power-law exponent | Remove them. They belonged to a conditional shortcut. |
| A universal finite search depth, a convergence rate or an ordinary limit | Remove them. Each search can use its own radius. |
| Exact or approximate repetition, bounded normalized mass, shape convergence, extra integrability, pressure estimates and separate tests for exceptional sets | Remove them. Those were sufficient conditions, diagnostics or partial results from other approaches. |
| All eligible flows and events, all positive starting radii, with a smaller radius allowed to depend on the input | Keep the original quantifiers. Success at one starting radius or almost every center has different content. |
| A positive lower bound persisting throughout all sufficiently small regions | This is precisely the negation of the original claim at an event. No separate list of failure mechanisms is needed. |

## The general argument

Write $J(s)$ for the nonnegative dimensionless measurement on the region of radius $s$ about one fixed event. Its full definition is below. Fix arbitrary $B>0$ and $0<h,k<1$. The original claim at this event is

```math
P(B,h,k):\quad
\forall\,0 \lt r \le B\ \text{with }J(r)>0,\quad
\exists\,0 \lt s \le hr\quad J(s)\le kJ(r).
```

A zero outer integral gives zero on every smaller region by nesting, so the positive-value guard loses nothing. Let each radius $s$ have its own positive unit sizes $L(s),T(s)$. Let $\widetilde J(s)$ denote the reading on that same physical region in those units. Lean checked the following equivalence.

```math
\boxed{P(B,h,k)\quad\Longleftrightarrow\quad \neg\exists\,a>0,\ \varepsilon>0\quad \forall\,0 \lt s \le a,\ \widetilde{J}(s)\ge\varepsilon.}
```

**Forward.** Suppose a positive lower bound exists. Unit conversion gives $\widetilde J(s)=J(s)$ for each region. Start at $d=\min(a,B)$. Every subsequent reading stays positive, so the drop rule can be repeated. After $n$ steps the reading is at most $k^nJ(d)$. A finite $n$ makes this less than $\varepsilon$, a contradiction.

**Reverse.** If the drop fails at any eligible $r$, then every $s\le hr$ with $s>0$ has $J(s)>kJ(r)>0$. So the forbidden lower bound already exists with $a=hr$ and $\varepsilon=kJ(r)$.

This proves that the truth of the test over all starting radii is independent of $B,h,k$. It does not assert equal measurements at different radii or equal results for individual searches. No values outside the physical domain are needed. Any proposed interval can be shortened to the smaller of its endpoint and the admissible cap.

### The statement without a ruler

Write $Q$ for one of the nested regions at this event. The criterion is simply

> Inside every $Q$, the infimum of the readings on its nested subregions is zero.

Equivalently, $\liminf_{s\downarrow0}J(s)=0$. There is no requirement that an ordinary limit exist, that a reading actually equal zero or that the same sequence work at all events.

The reason this settles the unit question generally is that every consistent change of descriptions takes the same regions to corresponding descriptions, carries their inclusion relation with them and preserves the dimensionless reading on each. It therefore preserves the entire set of readings on every family of subregions, including its infimum. This argument also covers any sequence of invertible relabelings with the data and comparison rule transported consistently.

## Why even a separate ruler per radius cancels

Use the fixed-observer comparison of [project 13.2, §§2.1, 6.4 and 9](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/tensors/navier-stokes.html#sec-6-4). The physical domain is a finite admitted interior region containing the tested cylinders. Use one observer $K$ and displacements from the same event. The coordinates are $(c_0t,x,\xi)$ with three external spatial directions and the linked $1+3+8$ internal directions. Their normalized static volume $\mu$ has total mass one. For the positive constant-density lift $(u,0_{12})$, both linked returns hold, $V_{\rm ext}=u$ independently of $\xi$ and $\int\rho_0 V_{\rm ext}\thinspace d\mu/\int\rho_0\thinspace d\mu=u$.

Let $V=V_{\rm ext}$, $\nu>0$ be the constant kinematic viscosity, and $Q_s=B_s(0)\times(-s^2/\nu,0)$. In this static product the external spatial measure is Euclidean. The constant time-coordinate conversion cancels in means. Write

```math
I(s)=\int_{Q_s}\int|V(t,x,\xi)|^3\,d\mu(\xi)\,d^3x\,dt,\qquad
J(s)=\frac{I(s)}{\nu^2s^2}.
```

These are finite measurements. With $U(s)^3=I(s)/|Q_s|$, we have $J(s)=|B_1|(sU(s)/\nu)^3$. The original speed test takes $h=1/2,k=1/8$ in $P$. Substitution $x=sy$, $t=s^2\sigma/\nu$ has Jacobian $s^5/\nu$ and gives the fixed product integral used in Lean,

```math
J(s)=\int_{-1}^0\int_{B_1}\int
\left|\frac{s}{\nu}V(s^2\sigma/\nu,sy,\xi)\right|^3
\,d\mu(\xi)\,d^3y\,d\sigma .
```

On any one region let the new length and time units have sizes $L,T>0$. Then $s'=s/L$, $\nu'=T\nu/L^2$ and $V'(t',x',\xi)=(T/L)V(Tt',Lx',\xi)$. Accordingly,

```math
\widetilde J(s)=
\frac{(T^2/L^6)\,I(s)}{(T\nu/L^2)^2(s/L)^2}
=J(s).
```

The cancellation is pointwise. Nothing forces $L$ or $T$ to be the same on a different region. In particular choose $L(s)=s$ and $T(s)=s^2/\nu$. **Every radius now reads 1, every viscosity reads 1, and the entire list of $J$ values stays exactly as it was.** The transformed field still records which physical region was measured. Losing that information would change the problem.

## Audit boundary

**Reused.** The [unit conversion proof](../Helpers/RadiusConversion.lean) and [product measurement](../Claims/RadiusUnits.lean) retain their reviewed definitions and proof terms. The reduction needs only the first component of `UnitsCore.units_and_search` and the geometric decay lemma `exists_pow_lt_of_lt_one`. No recurrence is assumed.

**Checked.** Lean verifies the boxed equivalence using the fixed-domain product integral and arbitrary positive scale-dependent rulers and clocks. The correspondence with the moving cylinder, the physical lift, the infimum notation and the statement for arbitrary invertible relabelings are explained on paper. Lean quantifies over arbitrary test fields and internal probability spaces. Mathlib uses a total integral, so a formal value alone does not establish integrability. Physical interpretation uses the stated finite integrals and the internally constant comparison lift.

**Added physical premises** — none. The claim is unchanged. No recurrence, rate, boundedness near the endpoint or particular singularity pattern has been imposed.

**Still undecided** — whether the boxed condition is true for every admissible flow and event. Changing units preserves whatever answer the measurements give. This audit proves the exact reduction and does not claim to settle the dynamics.

## Reproduce the review

The [proof map](../README.md) pins the compiler and dependencies. Run these commands in `proof-chains` with [lean-audit](https://github.com/ChrisBergstromBeamish/lean-obfuscation-detector) on the path.

```sh
lake exe cache get
lake build ProofChains
lake env lean-audit check Helpers.RadiusConversion UnitsCore.units_and_search --expect UnitsClaim.request --scope Claims.RadiusUnits --scope Helpers.RadiusConversion --allow-external Mathlib --allow-external Batteries.Logic --strict --contract Claims/radius-units-contract.json
lake env lean-audit check Chains.NavierStokesRadius AuditCore.full_reduction --expect AuditClaim.request --scope Chains.NavierStokesRadius --scope Helpers.RadiusConversion --scope Claims.RadiusAudit --scope Claims.RadiusUnits --allow-external Mathlib --allow-external Batteries.Logic --strict --contract Claims/radius-audit-contract.json
```

Both strict checks matched their independent types and reported zero errors and zero warnings. Both proofs use only `propext`, `Classical.choice` and `Quot.sound`. The detector checks the module containing each definition. Moving the two definitions from `UnitsClaim` to `Claims.RadiusUnits` initially triggered a mismatch. Only those module paths changed in the [unit contract](../Claims/radius-units-contract.json) and the [radius contract](../Claims/radius-audit-contract.json). The statements, definitions and their hashes are unchanged. Independent comparison confirmed that the Lean bodies match the reviewed originals.

**Scope of the checks.** [CALC-01–04 and CALC-13](../RULES.md) apply to the comparison. The physical interpretation fixes the bounded domain, observer, linked internal measure and lift above. The Lean integral uses that product form with a general internal probability measure. There is no new mode, packet, collapse, active force or observer change to calculate. No additional physical premise or fitted parameter enters the reduction.

**Generality.** Under [G1–G10](../../REQUIREMENTS.md), the verdict is GENERAL for the conversion and both directions of the equivalence. The comparison covers all positive caps and unit choices, and both contractions range over the full open unit interval. One general theorem reuses one prior theorem. No worked example or toy calculation carries a step.
