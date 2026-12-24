# Bare waves and the limits of the prediction

**A bare wave that varies in space or time contributes to the gravitational amount under the model’s free-wave law.** This gives one class of dark sources. It leaves open whether that class accounts for every dark source.

Here **bare** means a wave only in $M^{3,1}$ whose influence on collapse is limited to curvature. At fixed gravity it has no direct signal by definition. An empty internal matter state alone is a weaker condition. See the [light example and empty-state test](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/constraints/16d-constraints.html#c089--empty-internal-state-and-detection).

## Where the energy goes

Hold one time in observer $K$ inside a bounded region strictly within the causal boundary. Each participant in the [joint state](../Shared/FrameDomain.lean) has three spatial directions, time and twelve linked internal directions for charge, spin and colour. Combine coherent amplitudes before taking a squared magnitude. Absorb the positive constant inertia into the field normalization.

The [D1 postulate](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/lean-proofs/schrodinger-derivation.html#D1) uses a quadratic free wave with no added potential. The local energy is the sum of the kinetic and gradient terms. In the [static T03 product geometry](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/tensors/schrodinger.html#sec-5-1), the clock factor $f$ and speed $C$ are positive. The local time rate is $\partial_t q/f$. Converting the local energy to the reference units multiplies it by $f$, giving

$$
e_K = \frac12\left(\frac{|\partial_t q|^2}{f}+
 f\left[C^2\|\nabla_h q\|_h^2+\sum_{a=1}^{12}|d_a q|^2\right]\right).
$$

The three spatial components use physical orthonormal rulers. Each $d_a$ includes the internal speed and inverse length scale. The lift of the external wave is constant on the linked internal fibre, so every $d_a q$ vanishes. Even at a zero crossing, a changing wave can carry kinetic energy. A spatially uniform, stationary offset carries zero energy in this law.

1. [RegionalWave.localEnergy](../Helpers/Density.lean) proves that the remaining sum is nonnegative and is positive exactly where the time rate or a spatial derivative is nonzero. See the [density claim](../Claims/DensityRequest.lean).
2. [RegionalWave.regionalAmount](Regional.lean) pulls any region $R$ back to the joint configurations $W_R$ whose tagged event lies in $R$. Integrate the supplied density against the joint physical measure with curved volume and normalized fibre counted once. See the [regional claim](../Claims/RegionalRequest.lean).

$$
E_R=\int_{W_R} e_K\,d\mu,\qquad
\frac{E_R}{C^2}>0
\quad\Longleftrightarrow\quad
\mu\left(W_R\cap\{\partial_t q\ne0\ \text{or}\ \nabla_h q\ne0\}\right)>0 .
$$

The conclusion needs a measurable preimage and finite integrated energy. For a smooth wave on a connected open spatial region with full volume support, spatial variation gives a nonzero derivative on a neighbourhood. The measure test also covers discrete weights.

**Conservation.** A3.1 counts each energy entry once. A3.2 converts the readings to common units. A3.3 supplies the model’s separate identification of the total amount used by gravity. A region’s contribution is $E_R/C^2$. Identifying this with a regional curvature total additionally uses the placement and stationary box law in its domain. A particular probe can have zero displacement.

With signed totals $B_0,B_1$ for all other entries, the second theorem also proves

$$
\frac{B_1+E_R}{C^2}=\frac{B_0}{C^2}
\quad\Longleftrightarrow\quad B_1-B_0=-E_R.
$$

Energy can be redistributed with the complete total unchanged. This equality separates a wave’s own contribution from a net change in the total reading.

## Independent spectral check

[PacketPlacement.energySupport](PacketSupport.lean) uses the [coherent projection](../Claims/SupportRequest.lean) of the full joint wave onto supplied modes. For nonnegative angular frequencies and integrable spectral energy it proves

$$
\int\omega_j|b_j|^2\,d\sigma(j)>0
\quad\Longleftrightarrow\quad
\sigma\{j:\omega_j>0,\ b_j\ne0\}>0.
$$

No common lower bound on frequency is required. This independent check does not assign the energy a location. The local calculation above provides that information in the stated free sector.

## What a future observation could change

Two distinct questions are often conflated.

**Does this explain every dark source?** Write $B$ for the admitted, varying bare waves above, $G$ for sources contributing to the gravitational amount, and $O$ for sources directly distinguishable at fixed gravity. Define $D=G\setminus O$. The calculation with A3 gives $B\subseteq G$. The curvature-only definition gives $B\cap O=\varnothing$. Hence

$$
B\subseteq D.
$$

For any set $U$ disjoint from $B$, both $D=B$ and $D=B\cup U$ satisfy this inclusion. If $U$ is nonempty, only the first gives equality. Thus the inclusion alone cannot establish that all dark sources are bare waves. This is a logical counterexample to the converse. It supplies no evidence for another physical source. To claim that an alternative fits actual observations, one must check those observations.

**Can the observations so far guarantee all future predictions?** Let $H$ be a stated class of possible histories, $E$ the observed record and $H_E$ the nonempty set of histories in $H$ compatible with $E$. Let $P(h)$ mean that the next specified test agrees with the prediction, using a criterion fixed before the test. Then

$$
E\models_H P\quad\Longleftrightarrow\quad
\forall h\in H_E,\ P(h).
$$

If two histories agree on every recorded result and only one passes the next test, the observation record does not entail the prediction in that class.
[Prediction.untested](../Checks/Prediction.lean) proves a general result in Lean. Let $t$ be an unobserved test, $Y$ the set of possible answers, and $P(h)=p(h(t))$ the test criterion. Allow all histories agreeing with the record, with no further links between tests. Then

$$
(\forall h\in H_E,\ p(h(t)))\quad\Longleftrightarrow\quad
(\forall y\in Y,\ p(y)).
$$

To see why, choose any answer $y$. Change one compatible history at $t$ to give $y$. Every recorded answer stays the same. A prediction guaranteed by the record alone must therefore accept $y$. Conversely, a criterion that accepts every answer always passes.

A theory can rule out the second extension by its assumptions. Its prediction may then follow exactly within the theory. Whether the physical system meets the assumptions is an empirical question. A reliable conflicting measurement can challenge the application, the assumptions or the measurement process while leaving a valid mathematical implication intact. For a probabilistic prediction, disagreement must be assessed against the predicted distribution and the stated test. A rare event need not contradict the prediction.

## Scope and checks

Lean checks the sign, support and compensation results for supplied inputs, and independently checks the unrestricted prediction theorem. The gravitational interpretation, the definition of bare waves and the set inclusion argument are stated separately. The result gives neither a time-dependent curvature law nor an estimate of the abundance of these waves.

- **CALC-01–04, 13** apply to the common bounded slice, linked geometry, physical measure and reference units. The caller supplies physical derivative data and the measure. No additional frame change occurs.
- **CALC-05–06, 08–09, 11** govern standing modes, coherent assembly, energy, admission and joint selection. See C029, C090, C097, C263, C265 and C268–270 in the [constraint review](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/constraints/16d-constraints.html). The proofs do not generate a physical preparation or a selection rule.
- **CALC-12** applies to active forces. No response time or force is calculated here. OBS-119 identifies a downstream gravitational reading without setting a coupling.
- The independent claims are from the reviewed `dark-regional` density and conclusion steps, plus the `dark-placement` support step. See the [proof map](../README.md) for the build and axiom checks. The [premises](../PREMISES.md) distinguish model inputs from deductions.
