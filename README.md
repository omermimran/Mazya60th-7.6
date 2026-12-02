# Maz'ya Problem 60 — direct proof formalization

The mathematical specification is *A Fourier-Energy and Capacitary
Characterization of Directional Sobolev Multipliers*, Version 2.

Run `lake build` from this directory to build the project with the pinned
Lean and Mathlib versions. Run `./verify-project.py` with Python 3.11 or
later for a clean build and an axiom audit. The verifier preserves dependency
builds and removes this project's generated build directory. The
[compilation order](BUILD_ORDER.md) records every local import and the
[verification ledger](VERIFICATION.md) records the checked results.

The following tables record the initial implementation plan. See the
verification ledger for newer results.

## New modules and obligations

| File | Proof scripts included | Unproved connection / limitation |
|---|---|---|
| MazyaDirectRestricted | Gram Cauchy–Schwarz, sign splitting, arbitrary restricted absolute L1, weak-L2 from restricted absolute bound | Build Gram vectors and pairing for the weighted Bessel operator. Constant 2 used instead of sqrt(2). |
| MazyaDirectCotlar | Existence of a first doubling index, finite shell sum, local average bound and combination of errors | Instantiate normalized sequence with actual ball masses, prove annular integral and far-field comparison, construct truncations and maximal function. |
| MazyaDirectMaximal | High-part integral bound, weak-L2 transfer from a pointwise split and weak-(1,1) | Construct the modified maximal operator, prove measurable rational-radius supremum, weak-(1,1) by covering and low-part bound. The restricted test gives a slightly shorter high-part estimate than the manuscript's generic weak-L2 argument. |
| MazyaDirectAtomic | Real-mass union bound, restricted Chebyshev, auxiliary distribution bound, atomic exceptional-set assembly | Produce disjoint sets by allocating ball masses; prove cancellation, integral error and signed testing using the actual kernel and Cotlar estimate. |
| MazyaDirectInterpolation | Power integrals and weighted Hardy algebra, last numerical bound | Layer cake, Fubini/Tonelli, functional weighted Cauchy–Schwarz, weak-(1,1) + restricted weak-(2,2) interpolation, duality and final strong-L2 bound. |
| MazyaDirectTarget | Exact definitions for the four finite bounds, restricted testing proposition for integer d and alpha=1, quantitative capacity-to-strong goal; necessity proof script | The three goal propositions are not theorems. Need complete strong sufficiency, duality and equivalences, zero cases, all optimal-constant comparisons and recovery of special case. |

## Mathematical proof dependency ledger

1. Define test space, directional derivative, Bessel energy, capacity, measure and explicit Fourier energy on EuclideanSpace. New target uses positive finite constants for existence rather than potentially ambiguous ratios such as 0/0. Need equivalence to optimal-constant statements and equivalence of Bessel and conventional Sobolev norms. Real coefficients/functions first; complex extension separate.
2. Necessary capacity estimate: previous version checked by user; new EuclideanSpace proof script needs checking. Abstract compact-to-weak and layer cake: existing modules. Instantiate with actual derivatives, scaling, measure regularity and finite energy. Fourier-energy identity for compact measures and duality still open in Lean.
3. Restricted testing theorem: new scripts for portions of Sections 3.1–3.5. Still need actual geometry and kernel representation, covering, cancellation, atomic allocation, atomic approximation in L1, and full interpolation. The actual target is `Mazya60.DirectTarget.RestrictedTestingGoal`, not `cotlar_from_averages` or `atomic_tail_at_multiple`. Restricting to integer d and alpha=1 is enough for d=n-2. The target is a kernel inequality on bounded measurable functions; preliminary integrability and extension to real L2 must be formalized separately. No external T(1) axiom is planned.
4. Differentiated Bessel kernel: reuse previous Bessel, KernelDifference, SpatialKernel, Fourier, HeatIntegrability, HeatSliceFourier files. The ConvolutionEnergy file has not been confirmed compiled in prior conversation. Need exact weighted convolution identification, positivity, self-adjointness, uniform size and Lipschitz bound in the forms expected by target.
5. Scaled cutoff growth, bounded-density truncation, localization and global Sobolev result. Existing Localization is abstract; concrete derivatives, density, overlap and monotone convergence remain. Need uniform C depending only on n and cover A=0.
6. Recover the transverse ball-growth criterion via partial Fourier transform and Schur bound (separate corollary).

## Completion criterion

A future theorem of type `Mazya60.DirectTarget.Problem60Goal` must be proved from Mathlib and completed local lemmas, without assuming `RestrictedTestingGoal`, `QuantitativeGoal`, or any other outstanding analytic statement. Separately prove `QuantitativeGoal`, all the manuscript's quantitative comparisons and its special-case corollary. Inspect the axioms and all assumptions of final theorems. The existing conditional T(1) theorem in MazyaEnergy is retained only as an older proof experiment, not as a dependency of the new route.
