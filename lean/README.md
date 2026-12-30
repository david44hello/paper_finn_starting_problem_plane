<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda 0.4.32 checked Lemmas 4, 8 and 9. Comparator checked the five Lean statements below.**

**This is a partial formalization.** Theorem 1, Lemmas 2, 3, 5 and 6, and Proposition 7 have conditional proofs. Six of the nine numbered results depend on the zero-speed Stokes and projection operators. Some steps of this paper’s proof still require extra hypotheses on fixed-scale smoothing, derivative bounds and spatial regularity. Theorem 1 also assumes stationary uniqueness at small speed. A joint construction of all those inputs for the exterior domain remains open in this library.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The library builds with the stated hypotheses and no custom axioms or proof holes | passed |
| nanoda 0.4.32 | The independent kernel verified the proof dependencies of the five compared statements | passed |
| Comparator | The five proved declarations have the types given in the separate Lean statement file | passed |

Lean 4 source: https://github.com/david44hello/paper_finn_starting_problem_plane/tree/main/lean

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_finn_starting_problem_plane/
<!-- LIVE-LINKS-END -->

# Finn’s starting problem in the plane

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_finn_starting_problem_plane).

Dave Goel, [Finn’s (1965) Starting Problem Is Fully Solved in Every Dimension. In the Plane, Slow Flow Past a Body Becomes Steady](https://doi.org/10.5281/zenodo.25770118).

## Compared results

* **Lemma 4.** `Finn.lemma4` proves four bounds in the three parts of the paper. The time bounds hold for j = 0, 1 and |w| ≥ 1/2, with an additional bound for j = 1 and 0 < |w| ≤ 1. For j = 0, 1 and |y| ≥ 2 the supremum over |z| ≤ 2 with |y−z| ≥ 1/2 is inside the time integral. Write W(x) = √|x₁| + |x₂| and take κ(0) = 0, κ(x) = 1/|x| for 0 < |x| < 1/2 and κ(x) = 1/W(x)² for |x| ≥ 1/2. The integral of κ(y−z)/W(z)² over |z| ≥ 2 is at most 1536/W(y) for |y| ≥ 2.
* **Lemma 8.** `Finn.lemma8_projected` proves the estimate with a kernel that gives the Helmholtz projection of the divergence of the translated heat flow. For every positive lag, every displacement and every spatial L² stress, the output is solenoidal and the residual is orthogonal to every solenoidal L² field in the plane. For every admissible speed and L² space-time stress the theorem also gives both integral stages and the weighted L² estimate.
* **Explicit formula for Lemma 8.** `Finn.lemma8_explicit` proves the weighted space-time estimate for the explicit kernel obtained from the Gaussian-regularized inverse curl. At every lag τ > 0 the regularized field K has zero divergence and curl ∂₁K₂ − ∂₂K₁ = exp(−|x|²/(4τ))/(4πτ). Its second derivatives give the matrix action at these lags. For every admissible speed and every L² space-time stress, the iterated velocity integral exists almost everywhere, the velocity divided by W(y) = √|y₁| + |y₂| is in L², and its L² norm is bounded by a uniform constant times the stress norm. A speed is continuous and nondecreasing, zero through time zero, and one from time one onward. In the potential it is extended by one at negative times. The matrix norm is the maximum of the Euclidean column lengths, equivalent to the Frobenius norm in dimension two.
* **General kernel estimate for Lemma 8.** `Finn.lemma8_eLpNorm` also proves the estimate for any jointly measurable operator kernel satisfying ‖L(τ,z)‖ ≤ C/(|z| + √τ)³ for all τ > 0 and z with fixed C ≥ 0, for the same speeds and L² stresses. The operator norm uses maximum Euclidean column length on the stress matrices. The explicit kernel satisfies ‖L(τ,z)‖ ≤ 2816/(|z| + √τ)³ for τ > 0. The weighted estimate has a separate constant.

* **Lemma 9.** [SpaceTimeWeak.lean](Finn/SpaceTimeWeak.lean) proves the near-field and weighted far-field space-time estimate. The fixed reference body K is nonempty, compact and connected, lies in the open unit disk, has connected complement and has a smooth boundary locally given by a regular defining function. The obstacle is aK and the fluid domain is Ω = (aK)ᶜ, with 0 < a ≤ 1/4. The speed is continuous and nondecreasing, zero through time zero and one from time one. On (0,T), T > 0, the velocity, its weak gradient and the stress are square-integrable in space and time. The spatial L² norm of the velocity is essentially bounded in time. Almost every velocity slice has zero boundary trace and zero divergence. The weak momentum equation is tested with smooth solenoidal fields compactly supported in (−∞,T) × Ω and includes the solenoidal L² initial datum with zero normal component. The constant is independent of a, the speed and T. The stress integral here uses the squared Frobenius norm. The proof constructs a weakly continuous representative and proves the energy identity. [EnergyExample.lean](Finn/EnergyExample.lean) gives a nonzero example with finite right-hand side.

The compared names are `Finn.Reference.lemma4`, `Finn.Reference.lemma8_projected`, `Finn.Reference.lemma8_explicit`, `Finn.Reference.lemma8_eLpNorm` and `Finn.Reference.lemma9`. [RegistryChallenge.lean](RegistryChallenge.lean) states the definitions and omits the proofs for comparison. [RegistrySolution.lean](RegistrySolution.lean) repeats those definitions and applies the proved theorems, writing the fields of the energy problem separately in Lemma 9. Comparator checks agreement of the Lean statements. It does not interpret the paper.

## Conditional results and inputs

The [claim map](CLAIM_MAP.tsv) lists all nine statements. The [proof guide](WHAT_TO_READ.md) follows the deductions in [Chain.lean](Finn/Chain.lean). Each hypothesis includes all fields of its type.

* The six conditional results share [ClassicalData.Initial](Finn/StokesPrimary.lean). The supplied maps are a Stokes velocity family and a projection on the fixed exterior. [BaseVelocity](Finn/ClassicalData.lean) lists the body condition, single-domain Stokes estimates, projection bounds, solenoidal projection outputs and integration by parts on zero extensions in the first coordinate. For 1 < q ≤ 2 it includes linearity, measurability, invariance under almost-everywhere changes of input, and the semigroup and projection identities. For q > 2 the projected velocity preserves subtraction and the velocity agrees almost everywhere on solenoidal inputs with the projected action. For 1 < q ≤ 2 preservation of solenoidality is part of the semigroup assumptions. For q > 2 the proof derives it by approximation.
* Initial also assumes L² orthogonality of the scaled projection, the tested zero-speed velocity equation and velocity trace for solenoidal L⁴ data, transverse integration by parts on zero extensions of compact smooth solenoidal data at positive lag, and strong L² continuity at zero on those data. The supplied low-exponent Stokes velocities on solenoidal inputs are continuous on the open exterior. At each scale the projected flow has a bounded linear lift from all L² into a Banach space with C¹ representatives. The lift agrees with the flow at positive lags and is strongly measurable in time on each input. Its norm on L² ∩ L⁴ is bounded by the sum of the two norms times C t^(−3/4) on each finite window, with C allowed to depend on the scale and window. From these inputs the proof obtains interior C¹ regularity, Hilbert-space symmetry, strong approximation from L² intersections and the stress operator.
* [ClassicalData.Primary](Finn/StokesPrimary.lean) adds one assumption for Lemmas 2, 3, 5 and 6 and Proposition 7. At fixed scale on each finite window, the first spatial derivative of the zero-speed velocity maps solenoidal L² data to L⁴ with norm bounded by C t^(−3/4). [StokesDerivative.primary](Finn/StokesDerivative.lean) supplies this bound instead from the spatial L⁸ estimate below, without the time derivative estimate. Theorem 1 uses that implication.
* The proof derives the zero-speed high-exponent and stress composition laws and the mixed-exponent duality formulas. It proves the zero-speed first-column identity for zero extensions with u in Lʳ and its first partial derivative in Lᵠ, where 1 < q ≤ 2 ≤ r < ∞. It constructs a common variable-speed velocity, adjoint and stress action by series and proves composition, duality for 2 ≤ q ≤ r < ∞ with integrable left pairings, and the tested integral formulas. Velocity data are solenoidal with zero normal trace and 1 < q < ∞. Stress data have 2 ≤ q < ∞. On each fixed window 0 < t−s ≤ k the constants depend on k, q and r and the fixed body. They are uniform for 0 < a ≤ 1/4 and Lebesgue measurable speeds with values in [0,1]. The operators use a Borel representative that agrees almost everywhere and preserves every Borel input.
* Lemmas 5 and 6 and Proposition 7 take a lift as in the paper. The proof of Theorem 1 constructs one.
* Lean derives the two strong L² spatial derivative traces, regularity of the projected zero-speed orbits on compact solenoidal tests, the zero-speed stress representation, the reversed adjoint equation and the forced comparison estimate. It derives the forward equation at continuous speeds for solenoidal L⁴ data and the traces against compact smooth solenoidal tests for velocity, projected velocity and divergence forcing, with solenoidal L⁴ velocity data and L² projection and stress data. For strong local convergence, the proof tests against weakly null L² sequences supported on rings. It derives the required solenoidal density in L² and in the zero-trace graph norm.
* The proof of Theorem 1 constructs a linear variational solver for zero initial and boundary data, measurable speeds in [0,1], and body and stress loads square-integrable on every finite initial cylinder. The proof derives both linear representations and joint measurability and energy regularity of the projected orbits with initial L² contraction. It proves global zero-boundary disturbance existence for every admissible L² datum and every admissible background. The background is weakly continuous in L² and uniformly bounded in spatial L⁴. After lifting, it is solenoidal and has local energy regularity. It need not solve a momentum equation.
* At each fixed scale Theorem 1 assumes two [L⁸ estimates](Finn/StokesEight.lean). On arbitrary L⁸ inputs, the projected Stokes velocity is differentiable in time on each input with derivative norm bounded by M/t times the input norm for 0 < t ≤ 2. On solenoidal L⁸ inputs the velocity has a representative on the closed exterior with Lipschitz constant bounded by B t^(−5/8) times the input norm for 0 < t ≤ 1. The proof constructs the L⁸ operators and their point evaluations, proves the semigroup law, the uniform L⁸ bound and the t^(−1/8) sup-norm estimate, constructs the intermediate spaces and derives the spatial Hölder embedding.
* For small physical speed Theorem 1 assumes uniqueness in the finite-Dirichlet class on the original exterior. The proof derives interior smoothness of the nonlinear stationary equation and recovers pressure on the open exterior. It proves the finite Dirichlet integral by averaging the energy identity after the drive reaches its final speed and passing to the steady limit along times with bounded gradients. No boundary pressure estimate is required.

## Reproduce the checks

Install [Elan](https://github.com/leanprover/elan) and Git. The toolchain and Lake manifest pin Lean 4.37.1 and Mathlib. Run these commands in this directory.

```sh
lake exe cache get
./scripts/check.sh
PATH="$(lean --print-prefix)/bin:$PATH" lake --no-cache comparator
```

A successful library check ends with `Library build and source checks passed`. The comparison ends with `Your solution is okay!`. The command adds the toolchain’s bundled nanoda executable to the search path. The five omitted proofs in the challenge file are intentional.

The axiom report concerns Lean's foundational axioms. The hypotheses in a theorem's type must be read separately. The library imports no comparison challenge.

Copyright (C) Dave Goel 2026–now. All rights reserved for original Lean code and documentation.

The adaptation in [FixedPoint.lean](Finn/FixedPoint.lean) retains the [original third-party terms](third_party/formal-papers/LICENSE).
